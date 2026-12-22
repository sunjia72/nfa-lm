# Provably Tractable NFA-Constrained Language Generation via HMMs

This repository formalizes NFA-LM in Lean 4.

## Main theorems

- **Theorem 1 (prefix accuracy).** Fix a length-`n` sequence of positive HMM probability. With probability at least `1 − δ`, every nonempty prefix has an estimated HMM acceptance probability between `1 − ε` and `1 + ε` times its true value.

- **Theorem 2 (distribution preservation).** Let `n ≥ 1` and `0 < ε, δ < 1`. Assume the NFA accepts at least one length-`n` word and the exact normalizer is positive at every prefix of length less than `n` with positive probability under the exact generator. With probability at least `1 − δ` over the random choices of precomputation and prefix estimation, the total variation distance between the approximate and exact constrained generation laws is at most `nε`. The exact generator weights the language model by the true HMM completion scores.

- **Theorem 3 (running time).** The paper gives a bound of `O(|Σ| n² m³ h² ε⁻² log(nmh) log(1/δ))`, where `m` and `h` count NFA and HMM states respectively. See [Running time](#running-time) for the scope of the Lean bound.


## Code and proofs

Start with [`NFALM.generation_guarantees`](NFALM/Analysis/MainResult.lean#L145). This theorem connects the indexed decoder, the adaptive program and the conditional probability experiment. Every supported execution returns an accepted word and satisfies the uniform work bound, including runs on which the accuracy guarantee fails. The individual theorems below state the assumptions needed for each conclusion separately.

[`NFALM.prefix_accuracy`](NFALM/Model/Theorem.lean#L64) formalizes Theorem 1. The experiment [`prefixQueryLaw`](NFALM/Model/Run.lean) runs [`Program.prefixQueries`](NFALM/Model/Program.lean#L436) with one shared precomputation and fresh thinning for each prefix. The proof covers length one, empty languages, zero completion probabilities, and ambiguous accepting runs.

[The main proof](NFALM/Analysis/TheoremProof.lean) bounds the failure probability of one repetition by `3/16`. State corrections, storage overflow, and prefix queries each contribute at most `1/16`. [Amplification](NFALM/Analysis/Amplification.lean) then bounds the probability of losing the strict majority by `δ`.

The proof adjusts the union bound in the appendix for NFAs with empty intermediate layers. The number of prefix lengths can exceed the number of unrolled states, so [LayerBudget](NFALM/Analysis/LayerBudget.lean) counts only tests with positive completion mass. This preserves the stated probability and parameters.

| Proof step | Lean files |
| --- | --- |
| Relate HMM posteriors, suffix mass and accepting paths | [Posterior](NFALM/Analysis/Posterior.lean), [CompleteAtoms](NFALM/Analysis/CompleteAtoms.lean) |
| Couple the sampler to its corrected version | [Oracle](NFALM/Analysis/Oracle.lean), [Coupling](NFALM/Analysis/Coupling.lean) |
| Transfer normalized indicators through thinning and canonical choices | [AtomTransfer](NFALM/Analysis/AtomTransfer.lean), [Canonical](NFALM/Analysis/Canonical.lean), [OnlineTransfer](NFALM/Analysis/OnlineTransfer.lean) |
| Bound the expected sample size by `1 + κ` | [ScheduleTransfer](NFALM/Analysis/ScheduleTransfer.lean), [SampleSupport](NFALM/Analysis/SampleSupport.lean), [RowBound](NFALM/Analysis/RowBound.lean) |
| Bound shared suffix contributions and mixed second moments | [Splicing](NFALM/Analysis/Splicing.lean), [Mixed](NFALM/Analysis/Mixed.lean), [Potential](NFALM/Analysis/Potential.lean), [BlockStep](NFALM/Analysis/BlockStep.lean) |
| Follow canonical paths throughout the corrected run | [PathStep](NFALM/Analysis/PathStep.lean), [PathInvariant](NFALM/Analysis/PathInvariant.lean), [FullHistory](NFALM/Analysis/FullHistory.lean) |
| Recover the block means behind the stored and online medians | [BatchMoment](NFALM/Analysis/BatchMoment.lean), [StateWitness](NFALM/Analysis/StateWitness.lean), [QueryWitness](NFALM/Analysis/QueryWitness.lean) |
| Prove concentration and count only reachable positive-mass tests | [BlockMoments](NFALM/Analysis/BlockMoments.lean), [LayerBudget](NFALM/Analysis/LayerBudget.lean), [Query](NFALM/Analysis/Query.lean) |

## Paper lemmas

The first four results concern one ordinary repetition without the storage cutoff. [PaperEvents](NFALM/Analysis/PaperEvents.lean) transfers the proof from the auxiliary sampler to the events on this uninterrupted run. Write `A` for an inaccurate stored rate, `B` for total stored samples reaching the cutoff, and `C` for the event that neither occurs. The internal tolerance is `κ = ε/(6+ε)`.

| Lemma | Result | Lean proof |
| --- | --- | --- |
| 1 | `Pr(A) ≤ 1/16` | [paper_state_estimates](NFALM/Analysis/PaperEvents.lean#L382) |
| 2 | `Pr(B ∩ Aᶜ) ≤ 1/16` | [paper_sample_overflow](NFALM/Analysis/PaperEvents.lean#L390) |
| 3 | `Pr(Cᶜ ∪ {Δ > 2nκ²}) ≤ 3/16` | [paper_exact_loss](NFALM/Analysis/ExactLoss.lean#L114) |
| 4 | `Pr(C ∩ {some nonterminal prefix fails}) ≤ 1/16` | [paper_fixed_sequence_one_core](NFALM/Analysis/PaperEvents.lean#L436) |
| 5 | Normalized reweighting | [normalized_reweighting](NFALM/Analysis/TotalVariation.lean#L12) |
| 6 | Sequential total variation | [sequential_tv](NFALM/Analysis/TotalVariation.lean#L66) |

[CoreLaw](NFALM/Analysis/CoreLaw.lean) samples the prefix table of one repetition. [MedianMSE](NFALM/Analysis/MedianMSE.lean) and [PrefixMSE](NFALM/Analysis/PrefixMSE.lean) bound its mean squared error under the corrected sampler. [ExactLoss](NFALM/Analysis/ExactLoss.lean#L48) gives the paper’s sum over prefixes of positive probability under the exact generator.

### Distribution preservation

[`NFALM.PaperAudit.generate_distribution`](NFALM/Analysis/Proportional.lean#L169) gives Theorem 2 directly for the conditional word probabilities of the decoder. [Distribution](NFALM/Analysis/Distribution.lean) proves the general bound for arbitrary fallback kernels using [Contamination](NFALM/Analysis/Contamination.lean) and [StoppedTV](NFALM/Analysis/StoppedTV.lean).

1. [ProgramScores](NFALM/Analysis/ProgramScores.lean) identifies the joint distribution of the scores from one shared precomputation and fresh randomness at each nonempty prefix.
2. [Reveal](NFALM/Analysis/Reveal.lean#L202) proves that drawing only the scores the decoder requests gives the same word distribution as drawing the table in advance and then decoding. The table is a probability construction. The decoder evaluates at most `n|Σ|` candidates.
3. [Proportional](NFALM/Analysis/Proportional.lean#L140) fixes that table and proves the decoder’s word probabilities equal the weighted kernel law, including the fixed accepting completion on a zero normalizer. The inner randomness consists only of token draws. [`NFALM.generate_accepts`](NFALM/Analysis/Guarantees.lean#L38) proves acceptance for every supported output of the adaptive program.

## Running time

[`NFALM.indexed_time`](NFALM/Analysis/MainResult.lean#L122) proves Theorem 3 with the printed logarithms for `nmh ≥ 2` and `0 < δ ≤ 1/2`. [`indexed_time_uniform`](NFALM/Analysis/MainResult.lean#L83) uses `(1 + log(nmh))(1 + log(1/δ))` for the full range, accounting for integer ceilings. Both bound every supported execution, including a repetition that overflows and a decoder that takes the fallback branch.

- [ScanCoverage](NFALM/Analysis/ScanCoverage.lean) counts tagged candidates during preprocessing. [PreCost](NFALM/Analysis/PreCost.lean) charges every column of a cache layer on entry. [Incremental](NFALM/Analysis/Incremental.lean) maintains the cutoff counter as rows change.
- [ProductivityTable](NFALM/Analysis/ProductivityTable.lean) builds a shared Boolean table. [CachedQuery](NFALM/Analysis/CachedQuery.lean) updates the NFA frontier and HMM forward vector. [DecoderCost](NFALM/Analysis/DecoderCost.lean) and [TimedLoop](NFALM/Analysis/TimedLoop.lean) bound the queries along the chosen path.
- [Fused](NFALM/Analysis/Fused.lean) fills an indexed weight vector and computes its total in one traversal. [SampledLoop](NFALM/Analysis/SampledLoop.lean) proves the finite token sampler uses at most `|Σ|` Bernoulli trials per step. [FallbackCost](NFALM/Analysis/FallbackCost.lean) computes the backward layers once.
- [`indexedGenerate_eq`](NFALM/Analysis/MainResult.lean#L50) proves that erasing costs recovers the distribution of [`Program.generate`](NFALM/Model/Program.lean#L464) with proportional sampling.

The bound counts indexed operations under unit-cost exact arithmetic and Bernoulli sampling, fixed traversal orders, shared suffixes, cached membership and linear-time rank selection. It excludes language model inference.

## Build

The [toolchain](lean-toolchain) pins Lean 4.35.0.

```sh
lake exe cache get
lake build
```

The formalization only depends on the common axioms `propext`, `Classical.choice` and `Quot.sound` for all theorem statements and paper lemmas.
