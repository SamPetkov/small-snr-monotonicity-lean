# Lean 4 formalization and scripts for noise-induced spectral outliers and SNR non-monotonicity

Companion repository for the preprint *Noise-Induced Spectral Outliers and Non-Monotonicity in SNR
for High-Dimensional Mixture Models* (Samuil Petkov).

<!-- mathematical-illustration -->
## Can reducing the noise make an eigenvalue disappear into the crowd?

An eigenvalue above the main cluster can look like evidence of a signal. Consider a four-class classifier with two tied scores and data drawn from a single Gaussian with mean zero. At high noise levels, the classifier favors points in a 120° wedge. This gives perfectly round noise a preferred direction.

In the high-dimensional limit at 25 samples per dimension, both the Hessian and gradient-covariance blocks show a right outlier at every sufficiently small signal-to-noise ratio and none at sufficiently large ratios. The paper also gives a gradient-covariance counterexample with nonzero mean. The question remains open under the equal weights, orthonormal means and one component per class assumed by Ben Arous, Gheissari, Huang and Jagannath.

![A round cloud of Gaussian points lights up inside a 120-degree wedge at low signal-to-noise ratios. The horizontal weighted second moment rises above the vertical one.](docs/intuition/motion.gif)

The dots illustrate the gradient-covariance weights in Counterexample A and the bars approximate weighted second moments, showing the directional bias without locating the outlier. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Contents

| File | What it is |
|---|---|
| `Proof.lean` | Self-contained Lean 4 formalization (15,936 lines). SHA-256 `f6e75c75b68630c97367b12516d532f8ef390e7010057374d006e5747264316e`, as cited in the paper. |
| `CheckAxioms.lean` | Prints the axioms used by the three main theorems. |
| `scripts/explore.py`, `scripts/scout.py` | Python scripts for the numerical cross-validation in Section 6.2 of the paper (not formally verified). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean 4.27.0 with Mathlib `v4.27.0` (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). |

## Main theorems

All three are in the namespace `SolveAll.SmallSNRMonotonicity`.

- `existsUnique_effectiveBulkLaw` states the existence and uniqueness part of Theorem 1.1 of the
  paper: for every `C`, `k`, mode `M ∈ {H, I}`, weights `p ≥ 0` summing to 1, class map `c`, class
  `α`, `φ > 0`, `β > 0` and every real `(C+k)×(C+k)` matrix `G`, there is a unique probability law
  solving the effective bulk fixed-point equation. Existence and uniqueness are classical
  (Marchenko–Pastur 1967; Silverstein–Bai 1995); the file gives a self-contained proof.
- `disproof_all_four` states Theorem 1.2 in existential form: there are `C, k ≥ 1`, positive
  weights, `c`, `α`, `φ > 0` and a feasible Gram matrix `G` such that, for both `M = H` and
  `M = I`, right outliers exist for all sufficiently small `β`, no small-SNR no-outlier regime
  exists, and there are `β₁ < β₂` with outliers at `β₁` and none at `β₂`. The witness
  (`C = 4`, `k = 1`, `φ = 25`, `G_A`) appears in the proof.
- `disproof_O_I_posDef` states Theorem 1.3 in existential form, for `M = I` only, with `G`
  positive definite and realized with a nonzero class mean. The witness `G_B(ε)`, with a
  non-explicit `ε > 0`, appears in the proof.

These theorems answer negatively the monotonicity and small-SNR sub-questions of the SolveAll
problem *Small-SNR no-outlier regime and monotonicity in SNR*, which poses them for every feasible
Gram matrix. The problem is based on Section 1.3.2 of Ben Arous, Gheissari, Huang and Jagannath
(*Ann. Statist.* 54(4), 2026; arXiv:2502.15655), which states an expectation, not a conjecture, in
a setting with `C = k`, orthonormal means and equal weights. Both witnesses lie outside that
setting, and the question under those assumptions is not settled here.

The file builds its own foundations (complex numbers `Cx`, the exponential `rexp`, Riemann and
improper integrals, Gaussian expectation `gaussExpect`, CDF-based probability laws `ProbLaw`) on
top of Mathlib's real analysis and linear algebra, instead of using Mathlib's `Complex`,
`Real.exp` and measure theory. Section 7 of the paper describes these objects. The explicit
support interval of Theorem 1.1, the concrete witnesses and the large-`β` emptiness for `G_A` are
proved in auxiliary lemmas of the same file (for example `effectiveBulkLaw_support_bounded` and
`counterexampleA_large_beta_empty`); `CheckAxioms.lean` does not print their axioms separately.
Not formalized: Remark 1.4 and Section 6 of the paper (analytic arguments and numerics), and the
Python scripts.

## Note on comments

The docstring of `disproof_all_four` calls the file a refutation of "All Four Claims". (The header
comment, which called the file a "complete resolution", was corrected on 2026-12-09; see below.) The file
answers only the yes/no sub-questions of the SolveAll formulation, negatively; it does not
characterize how outlier existence depends on `β`, and the four "claims" are the four properties of
that formulation, not conjectures of the source paper. The docstring of `scripts/explore.py`
attributes the problem to arXiv:2310.03010 / *Ann. Appl. Probab.* 35(4), 2025; the source is
arXiv:2502.15655 / *Ann. Statist.* 54(4), 2026. The docstring of `scripts/scout.py` says that
monotonicity fails "for ALL phi > 0" in the `C = 2`, `k = 2` model; the paper reports this
numerically only at `φ ∈ {0.01, 0.1, 0.4, 1, 10}`. These docstrings are kept unchanged.

## Checking

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected axiom output for each of the three theorems: `[propext, Classical.choice, Quot.sound]`.
Apart from one occurrence of the word `sorry` in the header comment (which states that none is
used), the file contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
`unsafe` or `opaque`.

This repository is not registered on the Palomar registry.

## AI use

The formalization, scripts and paper were produced by Google Gemini 4 Neon (via Google Antigravity
agents) under the author's direction; Anthropic Claude (Claude Opus 5.5) was used for read-only
audits and for applying the resulting corrections. See the AI-use statement in the paper.

## Changes from the pipeline's original file

Only comment lines of `Proof.lean` were edited (2026-12-09): the header and docstrings were corrected to match the paper. No Lean code changed. The pipeline's original file had SHA-256 `855e4c3d775ad9dc73d934a68c418a8595a458d47dbbc8366e1d6ae2e3367f14`.
