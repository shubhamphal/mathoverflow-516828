module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow516828

open MeasureTheory Filter Set

/-- Normalized `s`-dimensional Hausdorff measure restricted to `E ⊆ ℝ^n`. -/
noncomputable def normalizedHausdorff {n : ℕ} (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.hausdorffMeasure s E)⁻¹ • (Measure.hausdorffMeasure s).restrict E

/-- A subset `E ⊆ ℝ^n` has `σ`-finite `s`-dimensional Hausdorff measure if it is covered by
countably many sets of finite `s`-dimensional Hausdorff measure. -/
def IsSigmaFiniteHausdorff {n : ℕ} (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)),
    E ⊆ ⋃ i : ℕ, F i ∧ ∀ i : ℕ, Measure.hausdorffMeasure s (F i) ≠ ⊤

/-- Spherical upper `s`-dimensional Hausdorff density of `A ⊆ ℝ^n` at `x ∈ ℝ^n`. -/
noncomputable def upperHausdorffDensity {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  limsup
    (fun r : ℝ =>
      Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) / ENNReal.ofReal ((2 * r) ^ s))
    (nhdsWithin 0 (Ioi 0))

/-- Explicit quantitative symmetric-difference threshold `η(n, s, t) ∈ (0, 1)` governing
`H^t`-rigidity of approximate translation periods of `s`-sets in `ℝ^n` when `s ∈ (0, n) \ ℤ`
and `t ≥ s`. -/
noncomputable def approxPeriodThreshold (n : ℕ) (s t : ℝ) : ℝ :=
  let k : ℕ := Int.toNat ⌊s⌋
  let c0 : ℝ := 2 * (24 : ℝ) ^ t
  let eps0 : ℝ :=
    min (1 / 5)
      (((2 : ℝ) ^ (t + 1) * c0 * (3 * Real.sqrt (n : ℝ)) ^ k) ^ (-(1 / (t - (k : ℝ)))))
  let gamma0 : ℝ := eps0 * (1 + 2 / eps0) ^ (-(k : ℤ))
  let ngrid : ℕ := Nat.ceil (8 * Real.sqrt (n : ℝ) / gamma0)
  let kConst : ℝ :=
    2 * (12 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * ((ngrid ^ n : ℕ) : ℝ) * c0
  let mGrid : ℕ := Nat.ceil ((2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s))) + 1
  1 / (8 * (n : ℝ) * (mGrid : ℝ))

/-- The set of `η`-approximate translation periods of `A ⊆ ℝ^n` for `s`-dimensional Hausdorff
measure, consisting of shifts `h` with `H^s((A + h) Δ A) < η H^s(A)`. -/
def approxPeriodSet {n : ℕ} (s η : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {h : EuclideanSpace ℝ (Fin n) |
    Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) <
      ENNReal.ofReal η * Measure.hausdorffMeasure s A}

/-- The exact measure-theoretic translation symmetry set of `A ⊆ ℝ^n` for `s`-dimensional
Hausdorff measure, consisting of shifts `h` with `H^s((A + h) Δ A) = 0`. -/
def exactSymmetrySet {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {h : EuclideanSpace ℝ (Fin n) |
    Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) = 0}

/-- The compact `n`-dimensional self-similar Cantor cube `C_lam^n ⊆ [0, 1]^n` with contraction
ratio `lam`, formed as the nested intersection over levels `m` of the `2^(n m)` closed cubes of
side `lam^m` indexed by binary digit arrays `Fin m → Fin n → Bool`. -/
def selfSimilarCantor (n : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ m : ℕ, ⋃ w : Fin m → Fin n → Bool,
    {x : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n,
        let c : ℝ :=
          ∑ j : Fin m, if w j i then (1 - lam) * lam ^ j.val else 0
        c ≤ x i ∧ x i ≤ c + lam ^ m}

/-- The compact axis-aligned `k`-dimensional cube `[-1, 1]^k × {0}^(n - k)` isometrically
embedded in `EuclideanSpace ℝ (Fin n)`. -/
def embeddedCube (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) |
    (∀ i : Fin n, i.val < k → -1 ≤ x i ∧ x i ≤ 1) ∧
      (∀ i : Fin n, k ≤ i.val → x i = 0)}

theorem isProbabilityMeasure_normalizedHausdorff {n : ℕ} (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    IsProbabilityMeasure (normalizedHausdorff s E) := by
  sorry

theorem hausdorffMeasure_eq_zero_or_top_of_neg {n : ℕ} {s : ℝ} (hs : s < 0)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.hausdorffMeasure s E = 0 ∨ Measure.hausdorffMeasure s E = ⊤ := by
  sorry

theorem hausdorffMeasure_univ_eq_zero_of_gt_dim {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    Measure.hausdorffMeasure s (univ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  sorry

theorem ae_upperHausdorffDensity_mem_Icc {n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hfin : Measure.hausdorffMeasure s A ≠ ⊤) :
    ∀ᵐ x ∂((Measure.hausdorffMeasure s).restrict A),
      upperHausdorffDensity s A x ∈
        Icc (ENNReal.ofReal ((2 : ℝ) ^ (-s))) (ENNReal.ofReal ((5 : ℝ) ^ s)) := by
  sorry

theorem approxPeriodThreshold_mem_Ioo {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    approxPeriodThreshold n s t ∈ Ioo 0 1 := by
  sorry

theorem approx_period_hausdorff_zero {n : ℕ} {s t : ℝ} (hn : 1 ≤ n)
    (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hsint : ∀ z : ℤ, s ≠ (z : ℝ)) (hst : s ≤ t)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hA0 : Measure.hausdorffMeasure s A ≠ 0) (hAfin : Measure.hausdorffMeasure s A ≠ ⊤)
    (H : Set (EuclideanSpace ℝ (Fin n))) (hHσ : IsSigmaFiniteHausdorff t H)
    (hHsub : H ⊆ approxPeriodSet s (approxPeriodThreshold n s t) A) :
    Measure.hausdorffMeasure t H = 0 := by
  sorry

theorem exact_symmetry_hausdorff_zero {n : ℕ} {s t : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ)) (hst : s ≤ t)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hA0 : Measure.hausdorffMeasure s A ≠ 0) (hAfin : Measure.hausdorffMeasure s A ≠ ⊤)
    (H : Set (EuclideanSpace ℝ (Fin n))) (hHσ : IsSigmaFiniteHausdorff t H)
    (hHsub : H ⊆ exactSymmetrySet s A) :
    Measure.hausdorffMeasure t H = 0 := by
  sorry

theorem sigma_finite_sumset_measure_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : IsSigmaFiniteHausdorff s E₁)
    (h₂ : IsSigmaFiniteHausdorff s E₂)
    (h₃ : IsSigmaFiniteHausdorff s E₃) :
    (((Measure.hausdorffMeasure s).restrict E₁).prod
      ((Measure.hausdorffMeasure s).restrict E₂))
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} = 0 := by
  sorry

theorem ae_translate_inter_hausdorff_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : IsSigmaFiniteHausdorff s E₁)
    (h₂ : IsSigmaFiniteHausdorff s E₂)
    (h₃ : IsSigmaFiniteHausdorff s E₃) :
    ∀ᵐ y ∂((Measure.hausdorffMeasure s).restrict E₂),
      Measure.hausdorffMeasure s (((fun x => x + y) '' E₁) ∩ E₃) = 0 := by
  sorry

theorem convolution_mutuallySingular_hausdorff {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : IsSigmaFiniteHausdorff s E₁)
    (h₂ : IsSigmaFiniteHausdorff s E₂)
    (h₃ : IsSigmaFiniteHausdorff s E₃) :
    Measure.MutuallySingular
      ((((Measure.hausdorffMeasure s).restrict E₁).prod
        ((Measure.hausdorffMeasure s).restrict E₂)).map fun p => p.1 + p.2)
      ((Measure.hausdorffMeasure s).restrict E₃) := by
  sorry

theorem additive_subsemigroup_hausdorff_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hσ : IsSigmaFiniteHausdorff s S) :
    Measure.hausdorffMeasure s S = 0 := by
  sorry

theorem mathoverflow_516828 {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    ((normalizedHausdorff s E).prod (normalizedHausdorff s E))
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E} = 0 := by
  sorry

theorem mathoverflow_516828_measurable {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    ((normalizedHausdorff s E).prod (normalizedHausdorff s E))
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E} = 0 := by
  sorry

theorem bilipschitz_sum_measure_zero {n : ℕ} {s : ℝ} (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : IsSigmaFiniteHausdorff s E₁)
    (h₂ : IsSigmaFiniteHausdorff s E₂)
    (h₃ : IsSigmaFiniteHausdorff s E₃)
    {K₁ L₁ K₂ L₂ : NNReal}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf₁a : AntilipschitzWith K₁ f₁) (hf₁l : LipschitzWith L₁ f₁)
    (hf₂a : AntilipschitzWith K₂ f₂) (hf₂l : LipschitzWith L₂ f₂)
    (v : EuclideanSpace ℝ (Fin n)) :
    (((Measure.hausdorffMeasure s).restrict E₁).prod
      ((Measure.hausdorffMeasure s).restrict E₂))
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          f₁ p.1 + f₂ p.2 + v ∈ E₃} = 0 := by
  sorry

theorem sum_diff_midpoint_measure_zero {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    let μ := normalizedHausdorff s E
    (μ.prod μ) {p | p.1 + p.2 ∈ E} = 0 ∧
      (μ.prod μ) {p | p.1 - p.2 ∈ E} = 0 ∧
      (μ.prod μ) {p | ((1 / 2 : ℝ) • (p.1 + p.2)) ∈ E} = 0 := by
  sorry

theorem iterated_linear_combination_measure_zero {n : ℕ} {s : ℝ}
    (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤)
    {m : ℕ} (hm : 2 ≤ m)
    (T : Fin m → (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    (Measure.pi fun _ : Fin m => normalizedHausdorff s E)
      {x : Fin m → EuclideanSpace ℝ (Fin n) | (∑ i : Fin m, T i (x i)) + v ∈ E} = 0 := by
  sorry

theorem iterated_sum_measure_zero {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤)
    {m : ℕ} (hm : 2 ≤ m) :
    (Measure.pi fun _ : Fin m => normalizedHausdorff s E)
      {x : Fin m → EuclideanSpace ℝ (Fin n) | (∑ i : Fin m, x i) ∈ E} = 0 := by
  sorry

theorem selfSimilarCantor_hausdorffMeasure_bounds {n : ℕ} {s : ℝ}
    (hn : 1 ≤ n) (hs0 : 0 < s) (hsn : s < (n : ℝ)) :
    let lam : ℝ := (2 : ℝ) ^ (-(n : ℝ) / s)
    IsCompact (selfSimilarCantor n lam) ∧
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - (n : ℝ) / s)) ^ s) ≤
        Measure.hausdorffMeasure s (selfSimilarCantor n lam) ∧
      Measure.hausdorffMeasure s (selfSimilarCantor n lam) ≤
        ENNReal.ofReal ((n : ℝ) ^ (s / 2)) ∧
      Measure.hausdorffMeasure s (selfSimilarCantor n lam) ≠ 0 ∧
      Measure.hausdorffMeasure s (selfSimilarCantor n lam) ≠ ⊤ := by
  sorry

theorem embeddedCube_sum_prob_eq {n k : ℕ} (hk : k ≤ n) :
    IsCompact (embeddedCube n k) ∧
      MeasurableSet (embeddedCube n k) ∧
      Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) ≠ 0 ∧
      Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) ≠ ⊤ ∧
      ((normalizedHausdorff (k : ℝ) (embeddedCube n k)).prod
        (normalizedHausdorff (k : ℝ) (embeddedCube n k)))
          {p | p.1 + p.2 ∈ embeddedCube n k} = ((3 : ENNReal) / 4) ^ k := by
  sorry

theorem almost_sure_nonclosure_iff (n : ℕ) (s : ℝ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E →
      Measure.hausdorffMeasure s E ≠ 0 →
      Measure.hausdorffMeasure s E ≠ ⊤ →
      ((normalizedHausdorff s E).prod (normalizedHausdorff s E))
        {p | p.1 + p.2 ∈ E} = 0) ↔
    ¬ ∃ k : ℕ, k ≤ n ∧ s = (k : ℝ) := by
  sorry

end Mathoverflow516828

end
