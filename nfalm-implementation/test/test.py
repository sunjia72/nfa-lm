from __future__ import annotations

import json
import sys
import unittest
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Mapping, Tuple

import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

SRC_ROOT = Path(__file__).resolve().parents[1] / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from nfa_fpras.generation import (
    ConstrainedGenerationArtifacts,
    ConstrainedGenerator,
    PreparationConfig,
    prepare_regex_constraint_artifacts,
)
from nfa_fpras.hmm import HMM


BASE_MODEL_PATH = "Qwen/Qwen3.5-2B"
HMM_MODEL_PATH = "Anonymous57936/Qwen3.5-2B-HMM"

HMM_HIDDEN_STATES = 128
HMM_VOCAB_SIZE = 248_077
HMM_EOS_TOKEN_ID = 248_046

MIN_TOTAL_TOKENS = 2
MAX_TOTAL_TOKENS = 20
EPSILON = 0.8
DELTA = 0.36
SAMPLING_TEMPERATURE = 0.7
SAMPLING_TOP_P = 0.9
SAMPLING_TOP_K = 50
CONSTRAINT_BETA = 1.0


@dataclass(frozen=True)
class _ModelBundle:
    tokenizer: Any
    base_model: Any
    hmm_model: HMM


def render_prompt_ids(tokenizer: Any, prompt_text: str) -> List[int]:
    if not getattr(tokenizer, "chat_template", None):
        raise ValueError("benchmark prompt rendering requires a chat template")
    try:
        rendered = tokenizer.apply_chat_template(
            [{"role": "user", "content": prompt_text}],
            tokenize=True,
            add_generation_prompt=True,
            enable_thinking=False,
        )
    except TypeError as error:
        raise ValueError(
            "tokenizer chat template cannot explicitly disable thinking"
        ) from error
    if isinstance(rendered, Mapping):
        if "input_ids" not in rendered:
            raise ValueError("tokenized chat template mapping has no input_ids")
        rendered = rendered["input_ids"]
    if hasattr(rendered, "tolist"):
        rendered = rendered.tolist()
    if not isinstance(rendered, (list, tuple)):
        raise ValueError("tokenized chat template did not return token IDs")
    if rendered and isinstance(rendered[0], (list, tuple)):
        if len(rendered) != 1:
            raise ValueError("tokenized chat template unexpectedly returned a batch")
        rendered = rendered[0]
    if (
        not rendered
        or any(
            isinstance(value, bool)
            or not isinstance(value, int)
            or value < 0
            for value in rendered
        )
    ):
        raise ValueError(
            "tokenized chat template must return nonempty nonnegative integer IDs"
        )
    return [int(value) for value in rendered]


def _load_models() -> _ModelBundle:
    tokenizer = AutoTokenizer.from_pretrained(
        BASE_MODEL_PATH,
        token=False,
    )
    base_model = AutoModelForCausalLM.from_pretrained(
        BASE_MODEL_PATH,
        dtype=torch.bfloat16,
        token=False,
    ).eval()
    hmm_model = HMM.from_pretrained(
        HMM_MODEL_PATH,
        hidden_states=HMM_HIDDEN_STATES,
        vocab_size=HMM_VOCAB_SIZE,
        eos_token_id=HMM_EOS_TOKEN_ID,
        parameter_dtype=torch.float64,
        token=True,
    ).to(dtype=torch.float64).eval()
    return _ModelBundle(tokenizer, base_model, hmm_model)


def _single_token_id(tokenizer: Any, text: str) -> int:
    token_ids = tokenizer.encode(text, add_special_tokens=False)
    if len(token_ids) != 1:
        raise ValueError(f"{text!r} must be one token, got {token_ids}")
    return int(token_ids[0])


def _preparation_config(seed: int) -> PreparationConfig:
    return PreparationConfig(
        n=MAX_TOTAL_TOKENS,
        n_low=MIN_TOTAL_TOKENS,
        epsilon=EPSILON,
        delta=DELTA,
        target_parallelism=1,
        seed=int(seed),
        device="cuda",
    )


def _single_token_phrase_classes(
    tokenizer: Any,
    tracked_token_text: Mapping[str, str],
) -> Tuple[Dict[str, List[int]], Dict[str, int]]:
    tracked_ids = {
        label: _single_token_id(tokenizer, text)
        for label, text in tracked_token_text.items()
    }
    separator_id = _single_token_id(tokenizer, " and")
    if separator_id in tracked_ids.values():
        raise ValueError("the compiler-only separator overlaps a tracked token")
    if len(set(tracked_ids.values())) != len(tracked_ids):
        raise ValueError("tracked token classes must be disjoint")

    token_classes = {
        label: [token_id]
        for label, token_id in tracked_ids.items()
    }
    token_classes["SEP"] = [separator_id]
    return token_classes, tracked_ids


def _generate(
    models: _ModelBundle,
    artifacts: ConstrainedGenerationArtifacts,
    *,
    prompt: str,
    generation_seed: int,
) -> str:
    torch.manual_seed(generation_seed)
    torch.cuda.manual_seed_all(generation_seed)
    generator = ConstrainedGenerator(
        artifacts,
        device="cuda",
        sampling_temperature=SAMPLING_TEMPERATURE,
        sampling_top_p=SAMPLING_TOP_P,
        sampling_top_k=SAMPLING_TOP_K,
        constraint_beta=CONSTRAINT_BETA,
    )
    generated_ids = generator.generate(
        render_prompt_ids(models.tokenizer, prompt),
        max_new_tokens=MAX_TOTAL_TOKENS,
    )
    return models.tokenizer.decode(
        generated_ids,
        skip_special_tokens=True,
        clean_up_tokenization_spaces=False,
    )


def _print_summary(
    *,
    input_prompt: str,
    regex: str,
    output: str,
) -> None:
    print(
        "\n"
        + json.dumps(
            {
                "input_prompt": input_prompt,
                "regex": regex,
                "output": output,
            },
            indent=2,
        )
    )


def _run_hidden_kth_last_constraint(models: _ModelBundle) -> None:
    prompt = (
        "Write one short, natural, coherent English sentence about helping a "
        "child find an exciting book in a quiet public library. Return only "
        "the sentence."
    )
    tracked_text = {"LIBRARIAN": " librarian"}
    regex = r".* LIBRARIAN .{13} $"
    fpras_seed = 77
    generation_seed = 8

    tracked_ids = {
        label: _single_token_id(models.tokenizer, text)
        for label, text in tracked_text.items()
    }
    torch.manual_seed(fpras_seed)
    torch.cuda.manual_seed_all(fpras_seed)
    artifacts = prepare_regex_constraint_artifacts(
        tokenizer=models.tokenizer,
        base_model=models.base_model,
        hmm_model=models.hmm_model,
        regex=regex,
        token_classes={label: [token_id] for label, token_id in tracked_ids.items()},
        config=_preparation_config(fpras_seed),
    )

    generated_text = _generate(
        models,
        artifacts,
        prompt=prompt,
        generation_seed=generation_seed,
    )

    _print_summary(
        input_prompt=prompt,
        regex=regex,
        output=generated_text,
    )


def _run_hidden_positive_even_occurrence_constraint(models: _ModelBundle) -> None:
    prompt = (
        "Write one concise, natural English sentence about a curious pet "
        "confronting its reflection in a mirror. Return only the sentence."
    )
    tracked_text = {
        "CAT": " cat",
        "DOG": " dog",
        "BIRD": " bird",
        "HORSE": " horse",
        "RABBIT": " rabbit",
        "FOX": " fox",
        "BEAR": " bear",
        "LION": " lion",
        "TIGER": " tiger",
        "WOLF": " wolf",
    }
    fpras_seed = 202
    generation_seed = 6
    alternatives = [
        f"NOT_{label}* ({label} NOT_{label}* {label} NOT_{label}*)+"
        for label in tracked_text
    ]
    regex = "(\n  " + "\n| ".join(alternatives) + "\n) $"
    token_classes, tracked_ids = _single_token_phrase_classes(
        models.tokenizer,
        tracked_text,
    )
    complement_labels = {
        f"NOT_{label}": [
            class_name
            for class_name in token_classes
            if class_name != label
        ]
        + ["other"]
        for label in tracked_ids
    }

    torch.manual_seed(fpras_seed)
    torch.cuda.manual_seed_all(fpras_seed)
    artifacts = prepare_regex_constraint_artifacts(
        tokenizer=models.tokenizer,
        base_model=models.base_model,
        hmm_model=models.hmm_model,
        regex=regex,
        token_classes=token_classes,
        config=_preparation_config(fpras_seed),
        label_to_class_names=complement_labels,
    )

    generated_text = _generate(
        models,
        artifacts,
        prompt=prompt,
        generation_seed=generation_seed,
    )

    _print_summary(
        input_prompt=prompt,
        regex=regex,
        output=generated_text,
    )


def _run_hidden_repeat_after_k_constraint(models: _ModelBundle) -> None:
    prompt = (
        "Write one concise, natural English sentence about a pet noticing an "
        "unfamiliar animal outside. Return only the sentence."
    )
    tracked_text = {
        "DOG": " dog",
        "CAT": " cat",
        "BIRD": " bird",
    }
    fpras_seed = 404
    generation_seed = 1
    regex = r".* (DOG .{7} DOG | CAT .{7} CAT | BIRD .{7} BIRD) .* $"
    token_classes, _ = _single_token_phrase_classes(
        models.tokenizer,
        tracked_text,
    )

    torch.manual_seed(fpras_seed)
    torch.cuda.manual_seed_all(fpras_seed)
    artifacts = prepare_regex_constraint_artifacts(
        tokenizer=models.tokenizer,
        base_model=models.base_model,
        hmm_model=models.hmm_model,
        regex=regex,
        token_classes=token_classes,
        config=_preparation_config(fpras_seed),
    )

    generated_text = _generate(
        models,
        artifacts,
        prompt=prompt,
        generation_seed=generation_seed,
    )

    _print_summary(
        input_prompt=prompt,
        regex=regex,
        output=generated_text,
    )


@unittest.skipUnless(
    torch.cuda.is_available(),
    "the end-to-end constrained-generation tests require CUDA",
)
class HiddenConstraintGenerationTests(unittest.TestCase):
    models: _ModelBundle

    @classmethod
    def setUpClass(cls) -> None:
        cls.models = _load_models()

    def test_hidden_kth_last_constraint(self) -> None:
        _run_hidden_kth_last_constraint(self.models)

    def test_hidden_positive_even_occurrence_constraint(self) -> None:
        _run_hidden_positive_even_occurrence_constraint(self.models)

    def test_hidden_repeat_after_k_constraint(self) -> None:
        _run_hidden_repeat_after_k_constraint(self.models)


if __name__ == "__main__":
    unittest.main(verbosity=2)
