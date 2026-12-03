# mathoverflow-516828

Lean 4 formalization and accompanying paper giving an affirmative answer to
[MathOverflow question 516828](https://mathoverflow.net/questions/516828) (posed by Nate River on
November 10, 2026): for every ambient dimension $n \ge 0$, every non-integer $s \in \mathbb{R}$,
and every subset $E \subseteq \mathbb{R}^n$ with $0 < \mathcal{H}^s(E) < \infty$, two independent
samples from the normalized $s$-dimensional Hausdorff probability measure
$\mu_E = \mathcal{H}^s(E)^{-1}(\mathcal{H}^s\llcorner E)$ satisfy $\mathbb{P}(x + y \in E) = 0$.

## Main results

All declarations live in `Mathoverflow516828.lean` (namespace `Mathoverflow516828`):

- `mathoverflow_516828` and `mathoverflow_516828_measurable`: unconditional and Borel forms of
  $(\mu_E \times \mu_E)(\{(x, y) : x + y \in E\}) = 0$ for all $s \notin \mathbb{Z}$ and
  $0 < \mathcal{H}^s(E) < \infty$.
- `approx_period_hausdorff_zero` and `exact_symmetry_hausdorff_zero`: quantitative rigidity
  $\mathcal{H}^t(H) = 0$ ($t \ge s$) for $\sigma$-finite-$\mathcal{H}^t$ sets of
  $\eta(n, s, t)$-approximate periods (`approxPeriodThreshold`) and exact measure symmetries.
- `sigma_finite_sumset_measure_zero`, `ae_translate_inter_hausdorff_zero`,
  `convolution_mutuallySingular_hausdorff`, and `additive_subsemigroup_hausdorff_zero`: asymmetric
  $\sigma$-finite triple vanishing, convolution mutual singularity, and $\mathcal{H}^s$-nullity of
  $\sigma$-finite additive subsemigroups.
- `bilipschitz_sum_measure_zero`, `sum_diff_midpoint_measure_zero`,
  `iterated_linear_combination_measure_zero`, and `iterated_sum_measure_zero`: bi-Lipschitz,
  difference/midpoint, and $m$-fold invertible linear extensions ($m \ge 2$).
- `selfSimilarCantor_hausdorffMeasure_bounds`, `embeddedCube_sum_prob_eq`, and
  `almost_sure_nonclosure_iff`: compact Cantor non-vacuity for all $n \ge 1$ and $s \in (0, n)$,
  and the sharp dimension dichotomy $s \notin \{0, 1, \ldots, n\}$ with return probability
  $(3/4)^k$ on $[-1, 1]^k \times \{0\}^{n - k}$.

## Repository layout

- `Mathoverflow516828.lean`: self-contained definitions and proofs.
- `Challenge.lean`, `Solution.lean`, `comparator.json`: independent theorem-statement and
  comparator specification.
- `paper/mathoverflow_516828.tex`, `paper/mathoverflow_516828.pdf`: mathematical exposition.
- `formalization.yaml`: formalization metadata (schema v0.4).

## Build and verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
