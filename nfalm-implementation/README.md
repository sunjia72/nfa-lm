# Implementation of _Provably Tractable NFA-Constrained Language Generation via HMMs_

The paths below are relative to `nfalm-implementation/`.

```text
src/nfa_fpras/
  automata.py       # NFA, Glushkov construction
  hmm.py            # HMM
  fpras.py          # precomputation (Algorithm 3)
  generation.py     # generation (Algorithm 4)
test/test.py        # all three end-to-end examples
```

## Installation
The three seeded outputs below were reproduced on one NVIDIA L40S with
Python 3.12.12, PyTorch 2.10.0+cu128, and Transformers 5.6.2. With PyTorch
2.14.1 and Transformers 5.24.1

```bash
cd nfalm-implementation
conda create --name nfa python=3.12
conda activate nfa
conda install pytorch torchvision torchaudio pytorch-cuda -c pytorch -c nvidia
uv pip install transformers huggingface_hub safetensors sentencepiece protobuf
```

## Download models

Download the model via HuggingFace:

```bash
hf auth login
hf download Qwen/Qwen3.5-2B
hf download Anonymous57936/Qwen3.5-2B-HMM
```


## Run the tests

```bash
python -m test.test
```

The command runs these three end-to-end examples:

### 1. k-th last token constraint

- Regex: `.* LIBRARIAN .{13} $`
- Prompt: `Write one short, natural, coherent English sentence about helping a
  child find an exciting book in a quiet public library. Return only the
  sentence.`
- Constraint: the single token ` librarian` must be the 14th-last content
  token. Equivalently, it is followed by exactly 13 content tokens and then
  EOS.
- Expected seeded output: `The librarian helped the child find an exciting
  book by suggesting a few titles.`
- Witness: `LIBRARIAN` occurs at content position 1. The output has 15 content
  tokens, so position 1 is the 14th token from the end.
- Automaton sizes: the NFA has `k + 2 = 14 + 2 = 16` states, while the smallest DFA requires at least 16, 386 states.

### 2. even occurrence times of tracked tokens

The tracked token classes are `CAT`, `DOG`, `BIRD`, `HORSE`, `RABBIT`, `FOX`,
`BEAR`, `LION`, `TIGER`, and `WOLF`. We want some of them occurred even number of times.



- Prompt: `Write one concise, natural English sentence about a curious pet
  confronting its reflection in a mirror. Return only the sentence.`
- Constraint: at least one of the ten tracked animal tokens must occur a
  positive even number of times: 2, 4, and so on. A count of zero does not
  qualify.
- Expected seeded output: `The dog nudged its reflection, confused by the dog
  staring back.`
- Witness: `DOG` occurs at content positions 1 and 10, so its count is 2.
- The NFA has `3t + 2 = 32` number of states. The smallest DFA has
  `3^t + 2 = 3^10 + 2 = 59,051` states.

### 3. some tokens repeat after k tokens

- Raw regex: `.* (DOG .{7} DOG | CAT .{7} CAT | BIRD .{7} BIRD) .* $`
- Prompt: `Write one concise, natural English sentence about a pet noticing an
  unfamiliar animal outside. Return only the sentence.`
- Constraint: some tracked tokens (` dog`, ` cat`, or ` bird`)
  occur again after `k = 8` tokens.

- Expected seeded output: `The dog nudged the stranger as a strange dog barked
  from the window.`
- Witness: `DOG` occurs at content positions 1 and 9, and `9 - 1 = 8`.
- Automaton sizes: the NFA has `3 * 8 + 3 = 27` states, while the smallest DFA has 65539 states.

| Example | Compact NFA states | Reachable subset-DFA states | Minimal complete-DFA states |
|---|---:|---:|---:|
| Fourteenth-last token (`k = 14`) | 16 | 16,386 | 16,386 |
| Positive-even occurrence (`t = 10`) | 32 | 59,052 | 59,051 |
| Repeat after eight (`t = 3`, `k = 8`) | 27 | 131,074 | 65,539 |


## References

1. *Towards Practical FPRAS for #NFA: Exploiting the Power of Dependence.* Proceedings of the ACM on Management of Data 3(2), 2025, pp. 1–23.
2. *FastNFA: A High-Performance FPRAS Implementation for the #NFA Problem.*
