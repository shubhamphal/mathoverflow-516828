module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Almost-Sure Additive Non-Closure of Sets of Non-Integer Hausdorff Dimension

We resolve MathOverflow question 516828 (posed by Nate River) in the affirmative: for every
ambient dimension `n : ℕ`, every non-integer `s : ℝ`, and every subset
`E ⊆ EuclideanSpace ℝ (Fin n)` with `0 < H^s(E) < ∞`, if `x` and `y` are drawn independently
from the normalized `s`-dimensional Hausdorff probability measure on `E`, then `x + y ∈ E` with
probability `0`.

The proof is completely self-contained and proceeds in four stages:
1. An elementary spherical upper `s`-density sandwich `2^(-s) ≤ Θ^{*s}(A, x) ≤ 5^s` almost
   everywhere for finite-`H^s` Borel sets, proved from the Hausdorff covering definition, outer
   regularity, and Vitali's `5r`-covering lemma.
2. A quantitative approximate-period rigidity theorem with an explicit threshold
   `η = approxPeriodThreshold n s t ∈ (0, 1)`: for non-integer `s ∈ (0, n)` with `k = ⌊s⌋` and
   every `t ≥ s`, every `σ`-finite-`H^t` subset `H` of `{h : H^s((A + h) Δ A) < η H^s(A)}` has
   `H^t(H) = 0`, proved by extracting an affinely independent `(k + 1)`-simplex in `H` at a
   positive-density scale `r` (using `t - k ≥ s - k > 0`) and comparing `A` against an
   `M^(k + 1)`-point simplex-grid average (using `(k + 1) - s > 0`).
3. A double-`L^1`-separability transfer along a countable basis algebra that upgrades approximate
   period rigidity to vanishing product measure `((H^s|_E₁) × (H^s|_E₂)) {(x, y) : x + y ∈ E₃} = 0`
   for arbitrary `σ`-finite-`H^s` triples (without measurability assumptions), mutual singularity
   of convolutions, vanishing measure of `σ`-finite additive subsemigroups, and bi-Lipschitz as
   well as `m`-fold invertible linear extensions.
4. Formal non-vacuity via explicit self-similar Cantor sets `C_{2^(-n/s)}^n` satisfying
   `(1 - 2^(1 - n/s))^s ≤ H^s(C) ≤ n^(s/2)` for all `n ≥ 1` and `s ∈ (0, n)`, together with the
   sharp dimension dichotomy: universal vanishing of `P(x + y ∈ E)` holds if and only if
   `s ∉ {0, 1, ..., n}`, witnessed by compact embedded `k`-cubes of exact additive return
   probability `(3 / 4)^k`.
-/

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

/-! ### Section 1: Basic properties, degenerate dimensions, and outer regularity -/

/-- For every subset `E ⊆ ℝ^n` with `0 < H^s(E) < ∞` (without assuming measurability of `E`),
`normalizedHausdorff s E` is a probability measure. -/
theorem isProbabilityMeasure_normalizedHausdorff {n : ℕ} (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    IsProbabilityMeasure (normalizedHausdorff s E) where
  measure_univ := by
    simp only [normalizedHausdorff, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel h0 hfin

/-- In strictly negative dimension `s < 0`, every subset of `ℝ^n` has `s`-dimensional Hausdorff
measure `0` (when empty) or `⊤` (when nonempty); in particular no set satisfies
`0 < H^s(E) < ∞`. -/
theorem hausdorffMeasure_eq_zero_or_top_of_neg {n : ℕ} {s : ℝ} (hs : s < 0)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.hausdorffMeasure s E = 0 ∨ Measure.hausdorffMeasure s E = ⊤ := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl measure_empty
  · right
    rcases Measure.hausdorffMeasure_zero_or_top hs
        ({x} : Set (EuclideanSpace ℝ (Fin n))) with h0 | htop
    · rw [Measure.hausdorffMeasure_zero_singleton] at h0
      exact absurd h0 one_ne_zero
    · exact top_unique (htop ▸ measure_mono (singleton_subset_iff.mpr hx))

/-- When `s` strictly exceeds the ambient dimension `n`, the entire space `ℝ^n` has
`s`-dimensional Hausdorff measure `0`. -/
theorem hausdorffMeasure_univ_eq_zero_of_gt_dim {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    Measure.hausdorffMeasure s (univ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have hcov : (univ : Set (EuclideanSpace ℝ (Fin n))) =
      ⋃ m : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ) := by
    ext x
    simp only [mem_univ, mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge ‖x‖
  rw [hcov]
  refine measure_iUnion_null fun m => ?_
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  have hs' : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s := hfinrank.symm ▸ hs
  rcases Measure.hausdorffMeasure_zero_or_top hs'
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) with h0 | htop
  · exact h0
  · exfalso
    have hlt :
        Measure.hausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) < ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)).measure_lt_top
    exact hlt.ne htop

private lemma vshift_eq_preimage {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    (fun x => x + h) '' A = (fun y => y - h) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (x + h) - h ∈ A
    simpa using hx
  · intro hy
    exact ⟨y - h, hy, sub_add_cancel y h⟩

private lemma hausdorffMeasure_vshift {n : ℕ} (s : ℝ) (h : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.hausdorffMeasure s ((fun x => x + h) '' A) = Measure.hausdorffMeasure s A :=
  (IsometryEquiv.addRight h).hausdorffMeasure_image s A

private lemma measurableSet_vshift {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    MeasurableSet ((fun x => x + h) '' A) := by
  rw [vshift_eq_preimage]
  exact (measurable_id.sub measurable_const) hA

private lemma symmDiff_vshift_sub_le {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (h₁ h₂ : EuclideanSpace ℝ (Fin n)) :
    Measure.hausdorffMeasure s (symmDiff ((fun x => x + (h₁ - h₂)) '' A) A) ≤
      Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₁) '' A) A) +
        Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₂) '' A) A) := by
  have himg :
      (fun x => x + h₂) '' symmDiff ((fun x => x + (h₁ - h₂)) '' A) A =
        symmDiff ((fun x => x + h₁) '' A) ((fun x => x + h₂) '' A) := by
    ext y
    simp only [vshift_eq_preimage, mem_symmDiff, mem_preimage]
    have heq : y - h₂ - (h₁ - h₂) = y - h₁ := by abel
    rw [heq]
  rw [← hausdorffMeasure_vshift s h₂ (symmDiff ((fun x => x + (h₁ - h₂)) '' A) A), himg]
  calc
    Measure.hausdorffMeasure s
        (symmDiff ((fun x => x + h₁) '' A) ((fun x => x + h₂) '' A)) ≤
        Measure.hausdorffMeasure s
          (symmDiff ((fun x => x + h₁) '' A) A ∪ symmDiff A ((fun x => x + h₂) '' A)) :=
      measure_mono (symmDiff_triangle _ A _)
    _ ≤ Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₁) '' A) A) +
          Measure.hausdorffMeasure s (symmDiff A ((fun x => x + h₂) '' A)) :=
      measure_union_le _ _
    _ = Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₁) '' A) A) +
          Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₂) '' A) A) := by
      rw [symmDiff_comm A]

private lemma sdiff_vshift_neg_eq {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    Measure.hausdorffMeasure s (A \ ((fun x => x + (-u)) '' A)) =
      Measure.hausdorffMeasure s (((fun x => x + u) '' A) \ A) := by
  have himg :
      (fun x => x + u) '' (A \ ((fun x => x + (-u)) '' A)) =
        ((fun x => x + u) '' A) \ A := by
    ext y
    simp only [vshift_eq_preimage, Set.mem_sdiff, mem_preimage, sub_neg_eq_add, sub_add_cancel]
  rw [← hausdorffMeasure_vshift s u (A \ ((fun x => x + (-u)) '' A)), himg]

private lemma sdiff_vshift_neg_add_le {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (u v : EuclideanSpace ℝ (Fin n)) :
    Measure.hausdorffMeasure s (A \ ((fun x => x + (-(u + v))) '' A)) ≤
      Measure.hausdorffMeasure s (A \ ((fun x => x + (-u)) '' A)) +
        Measure.hausdorffMeasure s (A \ ((fun x => x + (-v)) '' A)) := by
  have hsub :
      A \ ((fun x => x + (-(u + v))) '' A) ⊆
        (A \ ((fun x => x + (-u)) '' A)) ∪
          ((fun x => x + (-u)) '' (A \ ((fun x => x + (-v)) '' A))) := by
    intro x hx
    simp only [vshift_eq_preimage, Set.mem_sdiff, mem_union, mem_preimage] at hx ⊢
    simp only [sub_neg_eq_add] at hx ⊢
    by_cases hxu : x + u ∈ A
    · exact Or.inr ⟨hxu, by rw [add_assoc]; simpa only [neg_add_rev, add_comm (-v) (-u)] using hx.2⟩
    · exact Or.inl ⟨hx.1, hxu⟩
  calc
    Measure.hausdorffMeasure s (A \ ((fun x => x + (-(u + v))) '' A)) ≤
        Measure.hausdorffMeasure s (A \ ((fun x => x + (-u)) '' A)) +
          Measure.hausdorffMeasure s
            ((fun x => x + (-u)) '' (A \ ((fun x => x + (-v)) '' A))) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = Measure.hausdorffMeasure s (A \ ((fun x => x + (-u)) '' A)) +
          Measure.hausdorffMeasure s (A \ ((fun x => x + (-v)) '' A)) := by
      rw [hausdorffMeasure_vshift]

private lemma sdiff_vshift_neg_nsmul_le {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    Measure.hausdorffMeasure s (A \ ((fun x => x + (-(m • u))) '' A)) ≤
      (m : ENNReal) * Measure.hausdorffMeasure s (A \ ((fun x => x + (-u)) '' A)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (sdiff_vshift_neg_add_le s A (m • u) u).trans (add_le_add ih le_rfl)

private lemma sdiff_vshift_neg_sum_le {n : ℕ} (s : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) {ι : Type*} (I : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) {c : ENNReal}
    (hf : ∀ i ∈ I, Measure.hausdorffMeasure s (A \ ((fun x => x + (-f i)) '' A)) ≤ c) :
    Measure.hausdorffMeasure s (A \ ((fun x => x + (-∑ i ∈ I, f i)) '' A)) ≤
      (I.card : ENNReal) * c := by
  refine Finset.cons_induction ?_ ?_ I hf
  · intro _
    simp
  · intro a J haJ ih hfa
    rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (_ * c)]
    refine (sdiff_vshift_neg_add_le s A (f a) (∑ i ∈ J, f i)).trans ?_
    exact add_le_add (hfa a (Finset.mem_cons_self a J))
      (ih fun i hi => hfa i (Finset.mem_cons_of_mem hi))

/-- Elementary outer regularity for every finite Borel measure on a metric space: every subset
`S` (measurable or not) is contained in an open set `V` of measure at most `μ S + ε`. -/
private lemma exists_isOpen_superset_measure_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ V : Set X, S ⊆ V ∧ IsOpen V ∧ μ V ≤ μ S + ε := by
  have hreg : ∀ T : Set X, MeasurableSet T →
      (∀ δ : ENNReal, δ ≠ 0 → ∃ V, T ⊆ V ∧ IsOpen V ∧ μ (V \ T) < δ) ∧
        (∀ δ : ENNReal, δ ≠ 0 → ∃ F, F ⊆ T ∧ IsClosed F ∧ μ (T \ F) < δ) := by
    intro T hT
    have hgen : (inferInstance : MeasurableSpace X) =
        MeasurableSpace.generateFrom {U : Set X | IsOpen U} :=
      BorelSpace.measurable_eq
    refine MeasurableSpace.induction_on_inter hgen isPiSystem_isOpen ?_ ?_ ?_ ?_ T hT
    · refine ⟨fun δ hδ => ⟨∅, Subset.rfl, isOpen_empty, by simp [pos_iff_ne_zero.mpr hδ]⟩,
        fun δ hδ => ⟨∅, Subset.rfl, isClosed_empty, by simp [pos_iff_ne_zero.mpr hδ]⟩⟩
    · intro U hU
      refine ⟨fun δ hδ => ⟨U, Subset.rfl, hU, by simp [pos_iff_ne_zero.mpr hδ]⟩, ?_⟩
      intro δ hδ
      rcases U.eq_empty_or_nonempty with rfl | _
      · exact ⟨∅, Subset.rfl, isClosed_empty, by simp [pos_iff_ne_zero.mpr hδ]⟩
      by_cases hUc : Uᶜ.Nonempty
      · let F : ℕ → Set X := fun m => {x : X | (1 : ℝ) / ((m : ℝ) + 1) ≤ Metric.infDist x Uᶜ}
        have hFcl : ∀ m, IsClosed (F m) := fun m =>
          isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
        have hFsub : ∀ m, F m ⊆ U := by
          intro m x hx
          have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hx
          rw [← hU.isClosed_compl.notMem_iff_infDist_pos hUc] at hpos
          exact not_not.mp hpos
        have hanti : Antitone (fun m => U \ F m) := by
          intro m₁ m₂ hm x hx
          have hle : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hm 1)
          exact ⟨hx.1, fun h2 => hx.2 (hle.trans h2)⟩
        have hinter : (⋂ m : ℕ, U \ F m) = ∅ := by
          ext x
          simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
          by_cases hxU : x ∈ U
          · have hpos : 0 < Metric.infDist x Uᶜ :=
              (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (notMem_compl_iff.mpr hxU)
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
            exact ⟨m, fun h => h.2 hm.le⟩
          · exact ⟨0, fun h => hxU h.1⟩
        have htend : Tendsto (fun m => μ (U \ F m)) atTop (nhds 0) := by
          rw [← measure_empty (μ := μ), ← hinter]
          exact tendsto_measure_iInter_atTop
            (fun m => (hU.sdiff (hFcl m)).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
        obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).2 δ (pos_iff_ne_zero.mpr hδ)).exists
        exact ⟨F m, hFsub m, hFcl m, hm⟩
      · have hUuniv : U = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hUc)
        subst hUuniv
        exact ⟨univ, Subset.rfl, isClosed_univ, by simp [pos_iff_ne_zero.mpr hδ]⟩
    · intro A _ ih
      refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
      · obtain ⟨F, hFA, hFcl, hlt⟩ := ih.2 δ hδ
        have heq : Fᶜ \ Aᶜ = A \ F := by
          ext x
          simp only [Set.mem_sdiff, mem_compl_iff, not_not]; exact and_comm
        exact ⟨Fᶜ, compl_subset_compl.mpr hFA, hFcl.isOpen_compl, heq ▸ hlt⟩
      · obtain ⟨V, hAV, hVop, hlt⟩ := ih.1 δ hδ
        have heq : Aᶜ \ Vᶜ = V \ A := by
          ext x
          simp only [Set.mem_sdiff, mem_compl_iff, not_not]; exact and_comm
        exact ⟨Vᶜ, compl_subset_compl.mpr hAV, hVop.isClosed_compl, heq ▸ hlt⟩
    · intro f _ hfm ih
      refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
      · obtain ⟨d, hdpos, hdsum⟩ := ENNReal.exists_pos_sum_of_countable hδ ℕ
        choose V hsub hVop hlt using fun i =>
          (ih i).1 (d i : ENNReal) (ENNReal.coe_ne_zero.mpr (hdpos i).ne')
        refine ⟨⋃ i, V i, iUnion_mono hsub, isOpen_iUnion hVop, ?_⟩
        have hdiff : (⋃ i, V i) \ (⋃ i, f i) ⊆ ⋃ i, V i \ f i := by
          intro x ⟨hxV, hxf⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
          exact mem_iUnion.mpr ⟨i, hi, fun hfi => hxf (mem_iUnion.mpr ⟨i, hfi⟩)⟩
        calc
          μ ((⋃ i, V i) \ (⋃ i, f i)) ≤ ∑' i, μ (V i \ f i) :=
            (measure_mono hdiff).trans (measure_iUnion_le _)
          _ ≤ ∑' i, (d i : ENNReal) := ENNReal.tsum_le_tsum fun i => (hlt i).le
          _ < δ := hdsum
      · have hhalf : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
        have htend :
            Tendsto (fun N : ℕ => μ (⋃ i < N, f i)) atTop (nhds (μ (⋃ i, f i))) := by
          have hunion : (⋃ N : ℕ, ⋃ i < N, f i) = ⋃ i, f i := by
            ext x
            simp only [mem_iUnion, exists_prop]
            exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i + 1, i, Nat.lt_succ_self i, h⟩⟩
          rw [← hunion]
          refine tendsto_measure_iUnion_atTop fun a b hab x hx => ?_
          simp only [mem_iUnion, exists_prop] at hx ⊢
          obtain ⟨i, hi, hfi⟩ := hx
          exact ⟨i, lt_of_lt_of_le hi hab, hfi⟩
        have htail :
            ∃ N : ℕ, μ ((⋃ i, f i) \ (⋃ i < N, f i)) < δ / 2 := by
          by_cases h0 : μ (⋃ i, f i) = 0
          · exact ⟨0, lt_of_le_of_lt (le_trans (measure_mono sdiff_subset) h0.le)
              (pos_iff_ne_zero.mpr hhalf)⟩
          · have hsub_lt : μ (⋃ i, f i) - δ / 2 < μ (⋃ i, f i) :=
              ENNReal.sub_lt_self (measure_ne_top μ _) h0 hhalf
            obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).1 _ hsub_lt).exists
            refine ⟨N, ?_⟩
            have hmeasN : MeasurableSet (⋃ i < N, f i) :=
              MeasurableSet.biUnion (to_countable _) fun i _ => hfm i
            have hsubN : (⋃ i < N, f i) ⊆ ⋃ i, f i :=
              iUnion₂_subset fun i _ => subset_iUnion f i
            rw [measure_sdiff hsubN hmeasN.nullMeasurableSet (measure_ne_top μ _)]
            by_cases hδT : δ = ⊤
            · rw [hδT, ENNReal.top_div_of_ne_top (by norm_num)]
              exact lt_of_le_of_lt tsub_le_self (measure_lt_top μ _)
            · have hhalfT : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδT (by norm_num)
              refine (ENNReal.sub_lt_iff_lt_right (measure_ne_top μ _)
                (measure_mono hsubN)).mpr ?_
              calc
                μ (⋃ i, f i) ≤ μ (⋃ i, f i) - δ / 2 + δ / 2 := le_tsub_add
                _ < μ (⋃ i < N, f i) + δ / 2 := ENNReal.add_lt_add_right hhalfT hN
                _ = δ / 2 + μ (⋃ i < N, f i) := add_comm _ _
        obtain ⟨N, hN⟩ := htail
        obtain ⟨d, hdpos, hdsum⟩ := ENNReal.exists_pos_sum_of_countable hhalf ℕ
        choose F hFsub hFcl hFlt using fun i =>
          (ih i).2 (d i : ENNReal) (ENNReal.coe_ne_zero.mpr (hdpos i).ne')
        let FN : Set X := ⋃ i ∈ Finset.range N, F i
        have hFNcl : IsClosed FN :=
          (Finset.range N).finite_toSet.isClosed_biUnion fun i _ => hFcl i
        have hFNsub : FN ⊆ ⋃ i, f i :=
          iUnion₂_subset fun i _ => (hFsub i).trans (subset_iUnion f i)
        have hdiff : (⋃ i, f i) \ FN ⊆
            ((⋃ i, f i) \ (⋃ i < N, f i)) ∪ ⋃ i, f i \ F i := by
          intro x ⟨hxf, hxFN⟩
          by_cases hxN : x ∈ ⋃ i < N, f i
          · right
            simp only [mem_iUnion, exists_prop] at hxN ⊢
            obtain ⟨i, hi, hfi⟩ := hxN
            exact ⟨i, hfi, fun hFi => hxFN (mem_biUnion (Finset.mem_range.mpr hi) hFi)⟩
          · exact Or.inl ⟨hxf, hxN⟩
        refine ⟨FN, hFNsub, hFNcl, ?_⟩
        calc
          μ ((⋃ i, f i) \ FN) ≤
              μ ((⋃ i, f i) \ (⋃ i < N, f i)) + ∑' i, μ (f i \ F i) :=
            (measure_mono hdiff).trans
              ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
          _ ≤ μ ((⋃ i, f i) \ (⋃ i < N, f i)) + ∑' i, (d i : ENNReal) :=
            add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => (hFlt i).le)
          _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hN hdsum
          _ = δ := ENNReal.add_halves δ
  let T : Set X := toMeasurable μ S
  obtain ⟨V, hTV, hVop, hlt⟩ := (hreg T (measurableSet_toMeasurable μ S)).1 ε hε
  refine ⟨V, (subset_toMeasurable μ S).trans hTV, hVop, ?_⟩
  calc
    μ V ≤ μ T + μ (V \ T) := by
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : x ∈ T
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    _ ≤ μ S + ε := by
      rw [measure_toMeasurable]
      exact add_le_add le_rfl hlt.le

/-- Every finite Borel measure on a second-countable metric space admits a single countable
family of open sets (independent of the measure) that is `Δ`-dense among all measurable sets. -/
private lemma exists_countable_symmDiff_dense (X : Type*) [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    ∃ R : ℕ → Set X, (∀ k : ℕ, MeasurableSet (R k)) ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ] (S : Set X), MeasurableSet S →
        ∀ {ε : ENNReal}, ε ≠ 0 → ∃ k : ℕ, μ (symmDiff S (R k)) < ε := by
  let B : Set (Set X) := TopologicalSpace.countableBasis X
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis X
  have : Countable B := hBc.to_subtype
  have hne : Nonempty (Finset B) := ⟨∅⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset B)
  let R : ℕ → Set X := fun k => ⋃ b ∈ e k, (b : Set X)
  refine ⟨R, fun k => ?_, ?_⟩
  · refine (e k).finite_toSet.measurableSet_biUnion fun b _ => ?_
    exact (TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet
  · intro μ _ S hS ε hε
    have hhalf : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨V, hSV, hVop, hVle⟩ := exists_isOpen_superset_measure_le μ S hhalf
    have hVdiff : μ (V \ S) ≤ ε / 2 := by
      rw [measure_sdiff hSV hS.nullMeasurableSet (measure_ne_top μ S)]
      exact tsub_le_iff_left.mpr hVle
    have hbasis := TopologicalSpace.isBasis_countableBasis X
    let BV : Set B := {b : B | (b : Set X) ⊆ V}
    have hVeq : V = ⋃ b : BV, (b : Set X) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · intro hxV
        obtain ⟨u, huB, hxu, huV⟩ :=
          TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open hbasis hxV hVop
        exact ⟨⟨⟨u, huB⟩, huV⟩, hxu⟩
      · rintro ⟨b, hxb⟩
        exact b.2 hxb
    rcases isEmpty_or_nonempty BV with hempty | hneBV
    · have hVempty : V = ∅ := by
        rw [hVeq]
        exact iUnion_of_empty _
      have hSempty : S = ∅ := subset_empty_iff.mp (hVempty ▸ hSV)
      obtain ⟨k, hk⟩ := he ∅
      refine ⟨k, ?_⟩
      have hRk : R k = ∅ := by simp [R, hk]
      simp [hSempty, hRk, pos_iff_ne_zero.mpr hε]
    · have : Countable BV := Subtype.countable
      obtain ⟨g, hg⟩ := exists_surjective_nat BV
      let W : ℕ → Set X := fun N => ⋃ j ∈ Finset.range N, ((g j : BV) : Set X)
      have hWmono : Monotone W := fun a b hab =>
        biUnion_subset_biUnion_left (Finset.range_mono hab)
      have hWunion : (⋃ N : ℕ, W N) = V := by
        rw [hVeq]
        ext x
        simp only [W, mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨_, j, _, hx⟩
          exact ⟨g j, hx⟩
        · rintro ⟨b, hx⟩
          obtain ⟨j, rfl⟩ := hg b
          exact ⟨j + 1, j, Nat.lt_succ_self j, hx⟩
      have hWsub : ∀ N, W N ⊆ V := fun N => hWunion ▸ subset_iUnion W N
      have hSWunion : (⋃ N : ℕ, S ∩ W N) = S := by
        rw [← inter_iUnion, hWunion, inter_eq_left.mpr hSV]
      have htend : Tendsto (fun N => μ (S ∩ W N)) atTop (nhds (μ S)) := by
        have hmonoSW : Monotone (fun N : ℕ => S ∩ W N) := fun a b hab =>
          inter_subset_inter_right S (hWmono hab)
        have ht := tendsto_measure_iUnion_atTop (μ := μ) hmonoSW
        rw [hSWunion] at ht
        exact ht
      have hexN : ∃ N : ℕ, μ (S \ W N) < ε / 2 := by
        by_cases hS0 : μ S = 0
        · exact ⟨0, lt_of_le_of_lt (le_trans (measure_mono sdiff_subset) hS0.le)
            (pos_iff_ne_zero.mpr hhalf)⟩
        · have hlt : μ S - ε / 2 < μ S :=
            ENNReal.sub_lt_self (measure_ne_top μ S) hS0 hhalf
          obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).1 _ hlt).exists
          refine ⟨N, ?_⟩
          have hWm : MeasurableSet (W N) :=
            (Finset.range N).finite_toSet.measurableSet_biUnion fun j _ =>
              (TopologicalSpace.isOpen_of_mem_countableBasis (g j).1.2).measurableSet
          have hdiff_eq : S \ W N = S \ (S ∩ W N) := by
            ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
          rw [hdiff_eq,
            measure_sdiff inter_subset_left (hS.inter hWm).nullMeasurableSet (measure_ne_top μ _)]
          by_cases hεT : ε = ⊤
          · rw [hεT, ENNReal.top_div_of_ne_top (by norm_num)]
            exact lt_of_le_of_lt tsub_le_self (measure_lt_top μ _)
          · have hhalfT : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεT (by norm_num)
            refine (ENNReal.sub_lt_iff_lt_right (measure_ne_top μ _)
              (measure_mono inter_subset_left)).mpr ?_
            calc
              μ S ≤ μ S - ε / 2 + ε / 2 := le_tsub_add
              _ < μ (S ∩ W N) + ε / 2 := ENNReal.add_lt_add_right hhalfT hN
              _ = ε / 2 + μ (S ∩ W N) := add_comm _ _
      obtain ⟨N, hN⟩ := hexN
      let FN : Finset B := (Finset.range N).image fun j => (g j).1
      obtain ⟨k, hk⟩ := he FN
      have hRk : R k = W N := by
        simp only [R, hk, FN, W, Finset.set_biUnion_finset_image]
      refine ⟨k, ?_⟩
      rw [hRk, Set.symmDiff_def]
      calc
        μ ((S \ W N) ∪ (W N \ S)) ≤ μ (S \ W N) + μ (W N \ S) := measure_union_le _ _
        _ ≤ μ (S \ W N) + μ (V \ S) :=
          add_le_add le_rfl (measure_mono (sdiff_subset_sdiff_left (hWsub N)))
        _ < ε / 2 + ε / 2 := by
          by_cases hεT : ε = ⊤
          · rw [hεT, ENNReal.top_div_of_ne_top (by norm_num), top_add]
            exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (measure_mono sdiff_subset)
              (measure_lt_top μ S), lt_of_le_of_lt (measure_mono sdiff_subset)
              (measure_lt_top μ V)⟩
          · exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) hN hVdiff
        _ = ε := ENNReal.add_halves ε

/-! ### Section 2: Elementary spherical upper `s`-density sandwich -/

private lemma hausdorffMeasure_lower_density_null {n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hfin : Measure.hausdorffMeasure s A ≠ ⊤) :
    Measure.hausdorffMeasure s
      {x ∈ A | upperHausdorffDensity s A x < ENNReal.ofReal ((2 : ℝ) ^ (-s))} = 0 := by
  let L : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun p m =>
    {x ∈ A | ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) →
      Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) ≤
        ENNReal.ofReal
          (((2 : ℝ) ^ (-s) * (1 - 1 / ((p : ℝ) + 2))) * (2 * r) ^ s)}
  have hsub :
      {x ∈ A | upperHausdorffDensity s A x < ENNReal.ofReal ((2 : ℝ) ^ (-s))} ⊆
        ⋃ p : ℕ, ⋃ m : ℕ, L p m := by
    intro x ⟨hxA, hxlt⟩
    have hpos2 : 0 < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos two_pos (-s)
    obtain ⟨p, hp⟩ :
        ∃ p : ℕ, upperHausdorffDensity s A x <
          ENNReal.ofReal ((2 : ℝ) ^ (-s) * (1 - 1 / ((p : ℝ) + 2))) := by
      have htend :
          Tendsto
            (fun p : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-s) * (1 - 1 / ((p : ℝ) + 2))))
            atTop (nhds (ENNReal.ofReal ((2 : ℝ) ^ (-s)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h1 : Tendsto (fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 2)) atTop (nhds 0) :=
          (by
            simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
              one_add_one_eq_two]
          using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun p : ℕ => ((2 : ℝ) ^ (-s)) * (1 - 1 / ((p : ℝ) + 2))) atTop
            (nhds (((2 : ℝ) ^ (-s)) * (1 - 0))) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul ((2 : ℝ) ^ (-s))
        simpa using h2
      exact ((tendsto_order.mp htend).1 _ hxlt).exists
    have hev := eventually_lt_of_limsup_lt hp
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hδev⟩ := hev
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨m, hxA, fun r hr0 hrm => ?_⟩⟩
    have hrlt : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact lt_of_le_of_lt hrm hm
    have hrball : r ∈ Metric.ball (0 : ℝ) δ := by rwa [Metric.mem_ball]
    have hqlt : Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) /
        ENNReal.ofReal ((2 * r) ^ s) <
        ENNReal.ofReal ((2 : ℝ) ^ (-s) * (1 - 1 / ((p : ℝ) + 2))) := hδev ⟨hrball, hr0⟩
    have hq := hqlt.le
    have hden0 : ENNReal.ofReal ((2 * r) ^ s) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) s)).ne'
    have hdenT : ENNReal.ofReal ((2 * r) ^ s) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.div_le_iff hden0 hdenT,
      ← ENNReal.ofReal_mul (by
        refine mul_nonneg hpos2.le ?_
        have : (1 : ℝ) / ((p : ℝ) + 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)] at hq
    exact hq
  have hLnull : ∀ p m : ℕ, Measure.hausdorffMeasure s (L p m) = 0 := by
    intro p m
    set α : ℝ := 1 - 1 / ((p : ℝ) + 2)
    have hα0 : 0 < α := by
      have : (1 : ℝ) / ((p : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hα1 : α < 1 := by
      have : 0 < (1 : ℝ) / ((p : ℝ) + 2) := by positivity
      linarith
    set δ : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hδ0 : 0 < δ := by positivity
    have hδm : δ ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hle_cover :
        ∀ U : ℕ → Set (EuclideanSpace ℝ (Fin n)),
          L p m ⊆ ⋃ j, U j →
          (∀ j, Metric.ediam (U j) ≤ ENNReal.ofReal δ) →
          Measure.hausdorffMeasure s (L p m) ≤
            ENNReal.ofReal α * ∑' j, Metric.ediam (U j) ^ s := by
      intro U hUcov hUdiam
      have hterm :
          ∀ j, Measure.hausdorffMeasure s (L p m ∩ U j) ≤
            ENNReal.ofReal α * Metric.ediam (U j) ^ s := by
        intro j
        by_cases hne : (L p m ∩ U j).Nonempty
        · obtain ⟨x, hxL, hxU⟩ := hne
          by_cases hd0 : Metric.ediam (U j) = 0
          · have hsub1 : L p m ∩ U j ⊆ {x} := by
              intro y ⟨_, hyU⟩
              rw [mem_singleton_iff]
              exact edist_le_zero.mp ((Metric.edist_le_ediam_of_mem hyU hxU).trans hd0.le)
            have : NullSingletonClass
                (Measure.hausdorffMeasure s : Measure (EuclideanSpace ℝ (Fin n))) :=
              Measure.nullSingletonClass_hausdorff (X := EuclideanSpace ℝ (Fin n)) hs
            calc
              Measure.hausdorffMeasure s (L p m ∩ U j) ≤
                  Measure.hausdorffMeasure s ({x} : Set (EuclideanSpace ℝ (Fin n))) :=
                measure_mono hsub1
              _ = 0 := measure_singleton x
              _ ≤ ENNReal.ofReal α * Metric.ediam (U j) ^ s := by positivity
          · have hdT : Metric.ediam (U j) ≠ ⊤ :=
              lt_top_iff_ne_top.mp (lt_of_le_of_lt (hUdiam j) ENNReal.ofReal_lt_top)
            set d : ℝ := (Metric.ediam (U j)).toReal
            have hdpos : 0 < d := ENNReal.toReal_pos hd0 hdT
            have hdle : d ≤ δ :=
              ENNReal.toReal_le_of_le_ofReal hδ0.le (hUdiam j)
            have hball : L p m ∩ U j ⊆ A ∩ Metric.closedBall x d := by
              intro y ⟨hyL, hyU⟩
              refine ⟨hyL.1, Metric.mem_closedBall.mpr ?_⟩
              rw [dist_edist]
              exact ENNReal.toReal_mono hdT (Metric.edist_le_ediam_of_mem hyU hxU)
            have hbound := hxL.2 d hdpos (hdle.trans hδm)
            have halg :
                ((2 : ℝ) ^ (-s) * α) * (2 * d) ^ s = α * d ^ s := by
              rw [Real.mul_rpow two_pos.le hdpos.le]
              have hcancel : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
                rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
              calc
                (2 : ℝ) ^ (-s) * α * ((2 : ℝ) ^ s * d ^ s) =
                    ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ s) * (α * d ^ s) := by ring
                _ = α * d ^ s := by rw [hcancel, one_mul]
            calc
              Measure.hausdorffMeasure s (L p m ∩ U j) ≤
                  Measure.hausdorffMeasure s (A ∩ Metric.closedBall x d) :=
                measure_mono hball
              _ ≤ ENNReal.ofReal (α * d ^ s) := halg ▸ hbound
              _ = ENNReal.ofReal α * Metric.ediam (U j) ^ s := by
                rw [ENNReal.ofReal_mul hα0.le, ← ENNReal.ofReal_rpow_of_pos hdpos,
                  ENNReal.ofReal_toReal hdT]
        · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
          exact bot_le
      have hinter : L p m = ⋃ j, L p m ∩ U j := by
        rw [← inter_iUnion, inter_eq_left.mpr hUcov]
      calc
        Measure.hausdorffMeasure s (L p m) ≤
            ∑' j, Measure.hausdorffMeasure s (L p m ∩ U j) := by
          conv_lhs => rw [hinter]
          exact measure_iUnion_le _
        _ ≤ ∑' j, ENNReal.ofReal α * Metric.ediam (U j) ^ s := ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal α * ∑' j, Metric.ediam (U j) ^ s := ENNReal.tsum_mul_left
    have hle_self :
        Measure.hausdorffMeasure s (L p m) ≤
          ENNReal.ofReal α * Measure.hausdorffMeasure s (L p m) := by
      have hδpos : (0 : ENNReal) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ0
      have hinf :
          Measure.hausdorffMeasure s (L p m) ≤
            ENNReal.ofReal α *
              ⨅ (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : L p m ⊆ ⋃ j, U j)
                (_ : ∀ j, Metric.ediam (U j) ≤ ENNReal.ofReal δ),
                ∑' j, Metric.ediam (U j) ^ s := by
        have hαne : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
        rw [ENNReal.mul_iInf_of_ne hαne ENNReal.ofReal_ne_top]
        refine le_iInf fun U => ?_
        rw [ENNReal.mul_iInf_of_ne hαne ENNReal.ofReal_ne_top]
        refine le_iInf fun h1 => ?_
        rw [ENNReal.mul_iInf_of_ne hαne ENNReal.ofReal_ne_top]
        exact le_iInf fun h2 => hle_cover U h1 h2
      refine hinf.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
      rw [Measure.hausdorffMeasure_apply]
      refine le_iSup_of_le (ENNReal.ofReal δ) (le_iSup_of_le hδpos ?_)
      refine le_iInf fun U => le_iInf fun h1 => le_iInf fun h2 => ?_
      refine iInf₂_le U h1 |>.trans (iInf_le_of_le h2 ?_)
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hne : (U j).Nonempty
      · simp [hne, Metric.ediam]
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simp [ENNReal.zero_rpow_of_pos hs]
    by_contra hne0
    have hLfin : Measure.hausdorffMeasure s (L p m) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono fun _ hx => hx.1)
    have hlt :
        ENNReal.ofReal α * Measure.hausdorffMeasure s (L p m) <
          1 * Measure.hausdorffMeasure s (L p m) :=
      (ENNReal.mul_lt_mul_iff_left hne0 hLfin).mpr
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hα1)
    rw [one_mul] at hlt
    exact (lt_of_le_of_lt hle_self hlt).false
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun p => measure_iUnion_null fun m => hLnull p m

private lemma hausdorffMeasure_upper_density_gt_null {n : ℕ} {s c : ℝ}
    (hs : 0 < s) (hc : 5 < c)
    (A : Set (EuclideanSpace ℝ (Fin n))) (_hA : MeasurableSet A)
    (hfin : Measure.hausdorffMeasure s A ≠ ⊤) :
    Measure.hausdorffMeasure s
      {x ∈ A | ENNReal.ofReal (c ^ s) < upperHausdorffDensity s A x} = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ A | ENNReal.ofReal (c ^ s) < upperHausdorffDensity s A x}
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := (Measure.hausdorffMeasure s).restrict A
  have hμfin : IsFiniteMeasure μ :=
    ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
  have hμB : μ B = Measure.hausdorffMeasure s B := by
    refine le_antisymm (Measure.restrict_le_self B) ?_
    have hBA : B ⊆ B ∩ A := fun x hx => ⟨hx, hx.1⟩
    let M₀ := toMeasurable μ B
    calc
      Measure.hausdorffMeasure s B ≤ Measure.hausdorffMeasure s (M₀ ∩ A) :=
        measure_mono fun x hx => ⟨subset_toMeasurable μ B hx, hx.1⟩
      _ = μ M₀ := (Measure.restrict_apply (measurableSet_toMeasurable μ B)).symm
      _ = μ B := measure_toMeasurable B
  have hc0 : 0 < c := by linarith
  set q : ℝ := (5 / c) ^ s
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by positivity) s
  have hq1 : q < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hc0).mpr hc) hs
  have hB_eps :
      ∀ {ε : ENNReal}, ε ≠ 0 →
        Measure.hausdorffMeasure s B ≤ ENNReal.ofReal q * (Measure.hausdorffMeasure s B + ε) := by
    intro ε hε
    obtain ⟨V, hBV, hVop, hVle⟩ := exists_isOpen_superset_measure_le μ B hε
    rw [hμB] at hVle
    conv_lhs => rw [Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun δ₀ hδ₀ => ?_
    let δ : ℝ := if δ₀ = ⊤ then 1 else min 1 (δ₀.toReal / 2)
    have hδpos : 0 < δ := by
      by_cases htop : δ₀ = ⊤
      · simp [δ, htop]
      · simp only [δ, htop, ↓reduceIte]
        exact lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hδ₀.ne' htop))
    have hδle : ENNReal.ofReal δ ≤ δ₀ := by
      by_cases htop : δ₀ = ⊤
      · simp [htop]
      · have hmin : δ ≤ δ₀.toReal / 2 := by simp only [δ, htop, ↓reduceIte]; exact min_le_right _ _
        calc
          ENNReal.ofReal δ ≤ ENNReal.ofReal (δ₀.toReal / 2) :=
            ENNReal.ofReal_le_ofReal hmin
          _ ≤ ENNReal.ofReal δ₀.toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
          _ = δ₀ := ENNReal.ofReal_toReal htop
    let T : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      {p | p.1 ∈ B ∧ 0 < p.2 ∧ p.2 ≤ δ / 10 ∧ Metric.closedBall p.1 p.2 ⊆ V ∧
        ENNReal.ofReal ((2 * c * p.2) ^ s) ≤ μ (Metric.closedBall p.1 p.2)}
    obtain ⟨u, huT, hudisj, hucov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        T Prod.fst Prod.snd (δ / 10) (fun p hp => hp.2.2.1) 5 (by norm_num)
    have hucount : u.Countable := by
      have hopen_disj : u.PairwiseDisjoint (fun p => Metric.ball p.1 p.2) :=
        hudisj.mono fun p => Metric.ball_subset_closedBall
      have hne_ball : ∀ p ∈ u, (Metric.ball p.1 p.2).Nonempty := fun p hp =>
        Metric.nonempty_ball.mpr (huT hp).2.1
      exact hopen_disj.countable_of_isOpen (fun _ _ => Metric.isOpen_ball) hne_ball
    have hBcov : B ⊆ ⋃ p ∈ u, Metric.closedBall p.1 (5 * p.2) := by
      intro x hxB
      obtain ⟨rV, hrV, hballV⟩ := Metric.isOpen_iff.mp hVop x (hBV hxB)
      have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hxB.2
      rw [Filter.frequently_iff] at hfreq
      set rmax : ℝ := min (δ / 10) (rV / 2)
      have hrmax : 0 < rmax := lt_min (by positivity) (half_pos hrV)
      have hmem_nhds : Ioo 0 rmax ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
        mem_nhdsWithin.mpr ⟨Iio rmax, isOpen_Iio, hrmax, fun y hy => ⟨hy.2, hy.1⟩⟩
      obtain ⟨r, ⟨hr0, hrlt⟩, hrbig⟩ := hfreq hmem_nhds
      have hpT : (x, r) ∈ T := by
        refine ⟨hxB, hr0, hrlt.le.trans (min_le_left _ _), ?_, ?_⟩
        · refine Subset.trans ?_ hballV
          exact Metric.closedBall_subset_ball (lt_of_lt_of_le hrlt
            ((min_le_right _ _).trans (half_le_self hrV.le)))
        · have hden0 : ENNReal.ofReal ((2 * r) ^ s) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) s)).ne'
          have hdenT : ENNReal.ofReal ((2 * r) ^ s) ≠ ⊤ := ENNReal.ofReal_ne_top
          have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hdenT)).mp hrbig
          have hcb : μ (Metric.closedBall x r) =
              Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) := by
            rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_comm]
          rw [hcb]
          refine le_trans ?_ hmul.le
          have hcr : c * (2 * r) = 2 * c * r := by ring
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le s),
            ← Real.mul_rpow hc0.le (by linarith), hcr]
      obtain ⟨b, hbu, hsub_b⟩ := hucov (x, r) hpT
      exact mem_biUnion hbu (hsub_b (Metric.mem_closedBall_self hr0.le))
    have : Countable u := hucount.to_subtype
    have hsum_u :
        (∑' p : u, ENNReal.ofReal ((2 * c * p.1.2) ^ s)) ≤
          Measure.hausdorffMeasure s B + ε := by
      calc
        (∑' p : u, ENNReal.ofReal ((2 * c * p.1.2) ^ s)) ≤
            ∑' p : u, μ (Metric.closedBall p.1.1 p.1.2) :=
          ENNReal.tsum_le_tsum fun p => (huT p.2).2.2.2.2
        _ = μ (⋃ p ∈ u, Metric.closedBall p.1 p.2) := by
          exact (measure_biUnion hucount hudisj
            (fun _ _ => Metric.isClosed_closedBall.measurableSet)).symm
        _ ≤ μ V := measure_mono (iUnion₂_subset fun p hp => (huT hp).2.2.2.1)
        _ ≤ Measure.hausdorffMeasure s B + ε := hVle
    rcases isEmpty_or_nonempty u with hempty | hneu
    · have hBempty : B = ∅ := by
        refine subset_empty_iff.mp (hBcov.trans ?_)
        intro y hy
        obtain ⟨p, hpu, _⟩ := mem_iUnion₂.mp hy
        exact hempty.false ⟨p, hpu⟩
      refine iInf₂_le (fun _ : ℕ => (∅ : Set (EuclideanSpace ℝ (Fin n))))
        (by simp [hBempty]) |>.trans ?_
      refine iInf_le_of_le (fun _ => by simp) ?_
      simp [ENNReal.zero_rpow_of_pos hs]
    · obtain ⟨f, hf⟩ := exists_surjective_nat u
      let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j =>
        if ∀ i < j, f i ≠ f j then Metric.closedBall (f j).1.1 (5 * (f j).1.2) else ∅
      have hUcov : B ⊆ ⋃ j, U j := by
        refine hBcov.trans fun y hy => ?_
        obtain ⟨p, hpu, hyp⟩ := mem_iUnion₂.mp hy
        have hex : ∃ j : ℕ, f j = ⟨p, hpu⟩ := hf ⟨p, hpu⟩
        let j₀ : ℕ := Nat.find hex
        have hj₀ : f j₀ = ⟨p, hpu⟩ := Nat.find_spec hex
        have hmin : ∀ i < j₀, f i ≠ f j₀ := fun i hi h =>
          Nat.find_min hex hi (h.trans hj₀)
        refine mem_iUnion.mpr ⟨j₀, ?_⟩
        simpa only [U, if_pos hmin, hj₀] using hyp
      have hUdiam : ∀ j, Metric.ediam (U j) ≤ δ₀ := by
        intro j
        by_cases hj : ∀ i < j, f i ≠ f j
        · simp only [U, if_pos hj]
          have hrpos : 0 < (f j).1.2 := (huT (f j).2).2.1
          have hrle : (f j).1.2 ≤ δ / 10 := (huT (f j).2).2.2.1
          calc
            Metric.ediam (Metric.closedBall (f j).1.1 (5 * (f j).1.2)) ≤
                2 * ENNReal.ofReal (5 * (f j).1.2) := (Metric.ediam_le fun a ha b hb => by
                rw [edist_dist]
                have h2 : (2 : ENNReal) * ENNReal.ofReal (5 * (f j).1.2) =
                    ENNReal.ofReal (2 * (5 * (f j).1.2)) := by
                  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
                rw [h2]
                exact ENNReal.ofReal_le_ofReal (by
                  linarith [Metric.mem_closedBall.mp ha, Metric.mem_closedBall.mp hb,
                    dist_triangle_right a b (f j).1.1]))
            _ = ENNReal.ofReal (10 * (f j).1.2) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
              congr 1
              ring
            _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
            _ ≤ δ₀ := hδle
        · simp [U, if_neg hj]
      refine (iInf₂_le U hUcov).trans ((iInf_le _ hUdiam).trans ?_)
      have hterm :
          ∀ j, Metric.ediam (U j) ^ s ≤
            ENNReal.ofReal q *
              (if ∀ i < j, f i ≠ f j then ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) else 0) := by
        intro j
        by_cases hj : ∀ i < j, f i ≠ f j
        · simp only [U, if_pos hj]
          have hrpos : 0 < (f j).1.2 := (huT (f j).2).2.1
          have hdiam_le :
              Metric.ediam (Metric.closedBall (f j).1.1 (5 * (f j).1.2)) ≤
                ENNReal.ofReal (10 * (f j).1.2) := by
            calc
              Metric.ediam (Metric.closedBall (f j).1.1 (5 * (f j).1.2)) ≤
                  2 * ENNReal.ofReal (5 * (f j).1.2) := (Metric.ediam_le fun a ha b hb => by
                rw [edist_dist]
                have h2 : (2 : ENNReal) * ENNReal.ofReal (5 * (f j).1.2) =
                    ENNReal.ofReal (2 * (5 * (f j).1.2)) := by
                  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
                rw [h2]
                exact ENNReal.ofReal_le_ofReal (by
                  linarith [Metric.mem_closedBall.mp ha, Metric.mem_closedBall.mp hb,
                    dist_triangle_right a b (f j).1.1]))
              _ = ENNReal.ofReal (10 * (f j).1.2) := by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
                congr 1
                ring
          calc
            Metric.ediam (Metric.closedBall (f j).1.1 (5 * (f j).1.2)) ^ s ≤
                ENNReal.ofReal (10 * (f j).1.2) ^ s :=
              ENNReal.rpow_le_rpow hdiam_le hs.le
            _ = ENNReal.ofReal ((10 * (f j).1.2) ^ s) :=
              ENNReal.ofReal_rpow_of_pos (by linarith)
            _ = ENNReal.ofReal (q * (2 * c * (f j).1.2) ^ s) := by
              congr 1
              simp only [q]
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              have hcne : c ≠ 0 := hc0.ne'
              have hmul_eq : 5 / c * (2 * c * (f j).1.2) = 10 * (f j).1.2 := by
                field_simp; ring
              rw [hmul_eq]
            _ = ENNReal.ofReal q * ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) :=
              ENNReal.ofReal_mul hq0.le
        · simp [U, if_neg hj, ENNReal.zero_rpow_of_pos hs]
      have hdedup :
          (∑' j : ℕ,
            if ∀ i < j, f i ≠ f j then ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) else 0) ≤
          ∑' p : u, ENNReal.ofReal ((2 * c * p.1.2) ^ s) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun J => ?_
        let J' : Finset ℕ := J.filter fun j => ∀ i < j, f i ≠ f j
        have hinj : Set.InjOn f J' := by
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd hab (hb' a hlt)
          · rfl
          · exact absurd hab.symm (ha' b hgt)
        calc
          (∑ j ∈ J,
              if ∀ i < j, f i ≠ f j then ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) else 0) =
              ∑ j ∈ J', ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) :=
            (Finset.sum_filter _ _).symm
          _ = ∑ p ∈ J'.image f, ENNReal.ofReal ((2 * c * p.1.2) ^ s) :=
            (Finset.sum_image (f := fun p : u => ENNReal.ofReal ((2 * c * p.1.2) ^ s)) hinj).symm
          _ ≤ ∑' p : u, ENNReal.ofReal ((2 * c * p.1.2) ^ s) :=
            ENNReal.sum_le_tsum (J'.image f)
      have hterm' :
          ∀ j, (⨆ (_ : (U j).Nonempty), Metric.ediam (U j) ^ s) ≤
            ENNReal.ofReal q *
              (if ∀ i < j, f i ≠ f j then ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) else 0) :=
        fun j => iSup_le fun _ => hterm j
      refine (ENNReal.tsum_le_tsum hterm').trans ?_
      rw [ENNReal.tsum_mul_left]
      have hcomb_u :
          (∑' j : ℕ,
            if ∀ i < j, f i ≠ f j then ENNReal.ofReal ((2 * c * (f j).1.2) ^ s) else 0) ≤
          Measure.hausdorffMeasure s B + ε := hdedup.trans hsum_u
      exact mul_le_mul_of_nonneg_left hcomb_u bot_le
  have hB_self :
      Measure.hausdorffMeasure s B ≤ ENNReal.ofReal q * Measure.hausdorffMeasure s B := by
    have htend :
        Tendsto
          (fun m : ℕ =>
            ENNReal.ofReal q *
              (Measure.hausdorffMeasure s B + (1 : ENNReal) / ((m : ENNReal) + 1)))
          atTop (nhds (ENNReal.ofReal q * Measure.hausdorffMeasure s B)) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ENNReal) / ((m : ENNReal) + 1)) atTop (nhds 0) :=
        (by simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one]
          using ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      have h2 := (tendsto_const_nhds (x := Measure.hausdorffMeasure s B)).add h1
      rw [add_zero] at h2
      exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
    refine ge_of_tendsto htend (Eventually.of_forall fun m => hB_eps ?_)
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by finiteness⟩
  by_contra hne0
  have hBfin : Measure.hausdorffMeasure s B ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun _ hx => hx.1)
  have hlt :
      ENNReal.ofReal q * Measure.hausdorffMeasure s B < 1 * Measure.hausdorffMeasure s B :=
    (ENNReal.mul_lt_mul_iff_left hne0 hBfin).mpr
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hq1)
  rw [one_mul] at hlt
  exact (lt_of_le_of_lt hB_self hlt).false

/-- Elementary spherical upper `s`-density sandwich: for every `s > 0` and every measurable set
`A ⊆ ℝ^n` with `H^s(A) < ∞`, at `H^s`-almost every `x ∈ A` one has
`2^(-s) ≤ upperHausdorffDensity s A x ≤ 5^s`. -/
theorem ae_upperHausdorffDensity_mem_Icc {n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hfin : Measure.hausdorffMeasure s A ≠ ⊤) :
    ∀ᵐ x ∂((Measure.hausdorffMeasure s).restrict A),
      upperHausdorffDensity s A x ∈
        Icc (ENNReal.ofReal ((2 : ℝ) ^ (-s))) (ENNReal.ofReal ((5 : ℝ) ^ s)) := by
  rw [ae_restrict_iff' hA, ae_iff]
  have hsub :
      {x : EuclideanSpace ℝ (Fin n) |
          ¬ (x ∈ A →
            upperHausdorffDensity s A x ∈
              Icc (ENNReal.ofReal ((2 : ℝ) ^ (-s))) (ENNReal.ofReal ((5 : ℝ) ^ s)))} ⊆
        {x ∈ A | upperHausdorffDensity s A x < ENNReal.ofReal ((2 : ℝ) ^ (-s))} ∪
          ⋃ m : ℕ,
            {x ∈ A |
              ENNReal.ofReal ((5 + 1 / ((m : ℝ) + 1)) ^ s) < upperHausdorffDensity s A x} := by
    intro x hx
    change ¬ (x ∈ A → _) at hx
    by_cases hxA : x ∈ A
    · have hnot :
          ¬ (ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperHausdorffDensity s A x ∧
              upperHausdorffDensity s A x ≤ ENNReal.ofReal ((5 : ℝ) ^ s)) :=
        fun h => hx fun _ => h
      by_cases hlo : ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperHausdorffDensity s A x
      · right
        have hhi : ENNReal.ofReal ((5 : ℝ) ^ s) < upperHausdorffDensity s A x :=
          lt_of_not_ge fun h => hnot ⟨hlo, h⟩
        have htend :
            Tendsto (fun m : ℕ => ENNReal.ofReal ((5 + 1 / ((m : ℝ) + 1)) ^ s))
              atTop (nhds (ENNReal.ofReal ((5 : ℝ) ^ s))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          refine (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).tendsto.comp ?_
          simpa using (tendsto_const_nhds (x := (5 : ℝ))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).2 _ hhi).exists
        exact mem_iUnion.mpr ⟨m, hxA, hm⟩
      · exact Or.inl ⟨hxA, lt_of_not_ge hlo⟩
    · exact absurd (fun h => absurd h hxA) hx
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact hausdorffMeasure_lower_density_null hs A hfin
  · refine measure_iUnion_null fun m => ?_
    refine hausdorffMeasure_upper_density_gt_null hs ?_ A hA hfin
    have : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    linarith

private lemma measurable_measure_inter_closedBall {n : ℕ} (s : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (_hA : MeasurableSet A)
    (hfin : Measure.hausdorffMeasure s A ≠ ⊤) (r : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) =>
      Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := (Measure.hausdorffMeasure s).restrict A
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | dist p.2 p.1 ≤ r}
  have hSm : MeasurableSet S :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin n) =>
        Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r)) =
      fun x : EuclideanSpace ℝ (Fin n) =>
        ∫⁻ y, S.indicator (fun _ => (1 : ENNReal)) (x, y) ∂μ := by
    ext x
    have hslice : (fun y => S.indicator (fun _ => (1 : ENNReal)) (x, y)) =
        (Metric.closedBall x r).indicator (fun _ => (1 : ENNReal)) := by
      ext y
      by_cases hy : dist y x ≤ r <;> simp [S, Metric.mem_closedBall, hy]
    rw [hslice, lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_one,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_comm]
  rw [hfun]
  exact (measurable_const.indicator hSm).lintegral_prod_right'

private lemma exists_uniform_upper_density_subset {n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (h0 : Measure.hausdorffMeasure s A ≠ 0) (hfin : Measure.hausdorffMeasure s A ≠ ⊤) :
    ∃ (A' : Set (EuclideanSpace ℝ (Fin n))) (R₀ : ℝ),
      A' ⊆ A ∧ MeasurableSet A' ∧ 0 < R₀ ∧
      ENNReal.ofReal (3 / 4) * Measure.hausdorffMeasure s A ≤ Measure.hausdorffMeasure s A' ∧
      ∀ x ∈ A', ∀ r : ℝ, 0 < r → r ≤ R₀ →
        Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) ≤
          ENNReal.ofReal ((6 : ℝ) ^ s * (2 * r) ^ s) := by
  let G : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
    {x ∈ A | ∀ r : ℝ, 0 < r → r ≤ 1 / ((m : ℝ) + 1) →
      Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) ≤
        ENNReal.ofReal ((6 : ℝ) ^ s * (2 * r) ^ s)}
  have hGm : ∀ m : ℕ, MeasurableSet (G m) := by
    intro m
    let Qm : Set ℚ := {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / ((m : ℝ) + 1)}
    have hGeq :
        G m = A ∩ ⋂ q : Qm,
          {x : EuclideanSpace ℝ (Fin n) |
            Measure.hausdorffMeasure s (A ∩ Metric.closedBall x (q : ℝ)) ≤
              ENNReal.ofReal ((6 : ℝ) ^ s * (2 * (q : ℝ)) ^ s)} := by
      ext x
      simp only [G, mem_inter_iff, mem_iInter]
      refine and_congr_right fun _ => ⟨fun h q => h (q : ℝ) q.2.1 q.2.2, fun h r hr0 hrm => ?_⟩
      by_cases hreq : r = 1 / ((m : ℝ) + 1)
      · have hqrat : ∃ q : ℚ, (q : ℝ) = r :=
          ⟨1 / ((m : ℚ) + 1), by push_cast; exact hreq.symm⟩
        obtain ⟨q, hqr⟩ := hqrat
        have hqmem : q ∈ Qm := ⟨hqr ▸ hr0, hqr ▸ hrm⟩
        simpa [hqr] using h ⟨q, hqmem⟩
      · have hrlt : r < 1 / ((m : ℝ) + 1) := lt_of_le_of_ne hrm hreq
        have hseq :
            ∃ qseq : ℕ → ℚ,
              (∀ k, r < (qseq k : ℝ) ∧ (qseq k : ℝ) < 1 / ((m : ℝ) + 1)) ∧
              Tendsto (fun k => (qseq k : ℝ)) atTop (nhds r) := by
          choose qseq hq1 hq2 using fun k : ℕ =>
            exists_rat_btwn (lt_min hrlt (lt_add_of_pos_right r
              (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)))
          refine ⟨qseq, fun k => ⟨hq1 k, lt_of_lt_of_le (hq2 k) (min_le_left _ _)⟩, ?_⟩
          have htop_t : Tendsto (fun k : ℕ => r + 1 / ((k : ℝ) + 1)) atTop (nhds r) := by
            simpa using (tendsto_const_nhds (x := r)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_t
            (fun k => (hq1 k).le)
            (fun k => (hq2 k).le.trans (min_le_right _ _))
        obtain ⟨qseq, hqb, hqtend⟩ := hseq
        have hright :
            Tendsto
              (fun k => ENNReal.ofReal ((6 : ℝ) ^ s * (2 * (qseq k : ℝ)) ^ s))
              atTop (nhds (ENNReal.ofReal ((6 : ℝ) ^ s * (2 * r) ^ s))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          refine Tendsto.const_mul ((6 : ℝ) ^ s) ?_
          refine (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).tendsto.comp ?_
          exact hqtend.const_mul 2
        refine ge_of_tendsto hright (Eventually.of_forall fun k => ?_)
        have hqk : qseq k ∈ Qm := ⟨lt_trans hr0 (hqb k).1, (hqb k).2.le⟩
        exact (measure_mono (inter_subset_inter_right A
          (Metric.closedBall_subset_closedBall (hqb k).1.le))).trans (h ⟨qseq k, hqk⟩)
    rw [hGeq]
    have : Countable Qm := Subtype.countable
    refine hA.inter (MeasurableSet.iInter fun q => ?_)
    exact measurableSet_le (measurable_measure_inter_closedBall s hA hfin (q : ℝ)) measurable_const
  have hGmono : Monotone G := by
    intro m₁ m₂ hm x hx
    refine ⟨hx.1, fun r hr0 hrm => hx.2 r hr0 (hrm.trans ?_)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hGdiff : Measure.hausdorffMeasure s (A \ ⋃ m, G m) = 0 := by
    have hsub :
        A \ (⋃ m, G m) ⊆
          {x ∈ A | ENNReal.ofReal (((11 : ℝ) / 2) ^ s) < upperHausdorffDensity s A x} := by
      intro x ⟨hxA, hxnot⟩
      refine ⟨hxA, ?_⟩
      have hlt6 : ENNReal.ofReal (((11 : ℝ) / 2) ^ s) < ENNReal.ofReal ((6 : ℝ) ^ s) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) s)).mpr
          (Real.rpow_lt_rpow (by norm_num) (by norm_num) hs)
      refine lt_of_lt_of_le hlt6 (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      obtain ⟨δ, hδ, hδU⟩ := hU
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      have hnotm : x ∉ G m := fun hxm => hxnot (mem_iUnion.mpr ⟨m, hxm⟩)
      have hex : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / ((m : ℝ) + 1) ∧
          ENNReal.ofReal ((6 : ℝ) ^ s * (2 * r) ^ s) <
            Measure.hausdorffMeasure s (A ∩ Metric.closedBall x r) := by
        by_contra hall
        exact hnotm ⟨hxA, fun r hr0 hrm =>
          le_of_not_gt fun hgt => hall ⟨r, hr0, hrm, hgt⟩⟩
      obtain ⟨r, hr0, hrm, hgt⟩ := hex
      have hrU : r ∈ U := by
        refine hδU ⟨?_, hr0⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
        exact lt_of_le_of_lt hrm hm
      refine ⟨r, hrU, ?_⟩
      have hden0 : ENNReal.ofReal ((2 * r) ^ s) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) s)).ne'
      have hdenT : ENNReal.ofReal ((2 * r) ^ s) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hdenT),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) s)]
      exact hgt.le
    exact measure_mono_null hsub
      (hausdorffMeasure_upper_density_gt_null hs (by norm_num) A hA hfin)
  have hGmeas : Measure.hausdorffMeasure s (⋃ m, G m) = Measure.hausdorffMeasure s A := by
    refine le_antisymm (measure_mono (iUnion_subset fun m _ hx => hx.1)) ?_
    calc
      Measure.hausdorffMeasure s A ≤
          Measure.hausdorffMeasure s (⋃ m, G m) +
            Measure.hausdorffMeasure s (A \ ⋃ m, G m) := by
        refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
        by_cases h : x ∈ ⋃ m, G m
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      _ = Measure.hausdorffMeasure s (⋃ m, G m) := by rw [hGdiff, add_zero]
  have htend :
      Tendsto (fun m => Measure.hausdorffMeasure s (G m))
        atTop (nhds (Measure.hausdorffMeasure s A)) := by
    rw [← hGmeas]
    exact tendsto_measure_iUnion_atTop hGmono
  have h34lt :
      ENNReal.ofReal (3 / 4) * Measure.hausdorffMeasure s A <
        1 * Measure.hausdorffMeasure s A :=
    (ENNReal.mul_lt_mul_iff_left h0 hfin).mpr
      (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
  rw [one_mul] at h34lt
  obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).1 _ h34lt).exists
  exact ⟨G m, 1 / ((m : ℝ) + 1), fun _ hx => hx.1, hGm m, by positivity, hm.le, fun _ hx => hx.2⟩

/-! ### Section 3: Quantitative approximate-period rigidity for non-integer dimension -/

/-- For every ambient dimension `n ≥ 1` and all real parameters `s, t : ℝ`, the explicit
approximate-period threshold `approxPeriodThreshold n s t` lies strictly between `0` and `1`
(indeed, in `(0, 1 / 8]`). -/
theorem approxPeriodThreshold_mem_Ioo {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    approxPeriodThreshold n s t ∈ Ioo 0 1 := by
  dsimp only [approxPeriodThreshold]
  set mGrid : ℕ :=
    Nat.ceil
      ((2 *
        (2 * (12 : ℝ) ^ s * ((n : ℝ) + 1) ^ s *
          ((Nat.ceil
            (8 * Real.sqrt (n : ℝ) /
              (min (1 / 5)
                (((2 : ℝ) ^ (t + 1) * (2 * (24 : ℝ) ^ t) *
                  (3 * Real.sqrt (n : ℝ)) ^ Int.toNat ⌊s⌋) ^
                  (-(1 / (t - ((Int.toNat ⌊s⌋ : ℕ) : ℝ))))) *
                (1 +
                  2 /
                    min (1 / 5)
                      (((2 : ℝ) ^ (t + 1) * (2 * (24 : ℝ) ^ t) *
                        (3 * Real.sqrt (n : ℝ)) ^ Int.toNat ⌊s⌋) ^
                        (-(1 / (t - ((Int.toNat ⌊s⌋ : ℕ) : ℝ)))))) ^
                  (-(Int.toNat ⌊s⌋ : ℤ)))) ^ n : ℕ) : ℝ) *
          (2 * (24 : ℝ) ^ t))) ^
        (1 / ((((Int.toNat ⌊s⌋ + 1 : ℕ) : ℝ)) - s))) + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (mGrid : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hden : (8 : ℝ) ≤ 8 * (n : ℝ) * (mGrid : ℝ) := by nlinarith
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Covering lemma for `ε₀ r`-neighborhoods of low-dimensional subspaces: if `σ` is a probability
measure on `ℝ^n` obeying `σ(B̄(z, ρ)) ≤ c₀ (ρ / r)^t` for `ρ ∈ (0, r / 2]` and `W` is a linear
subspace of dimension at most `k`, then the `σ`-mass of `{z ∈ B̄(0, r) : dist(z - v₀, W) < ε₀ r}`
is bounded by `2^t c₀ (3 √n)^k ε₀^(t - k)`. -/
private lemma exists_point_far_from_submodule {n k : ℕ} {t r c₀ ε₀ : ℝ}
    (hn : 1 ≤ n) (_ht0 : 0 < t) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 5)
    (hsmall : (2 : ℝ) ^ t * c₀ * (3 * Real.sqrt (n : ℝ)) ^ k * ε₀ ^ (t - (k : ℝ)) ≤ 1 / 2)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hSsub : S ⊆ Metric.closedBall 0 r)
    (hσS : σ S = 1)
    (hσball : ∀ z : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r / 2 →
      σ (Metric.closedBall z ρ) ≤ ENNReal.ofReal (c₀ * (ρ / r) ^ t))
    (v₀ : EuclideanSpace ℝ (Fin n)) (hv₀ : v₀ ∈ Metric.closedBall 0 r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hWdim : Module.finrank ℝ W ≤ k) :
    ∃ v ∈ S, ∀ w ∈ W, ε₀ * r ≤ ‖(v - v₀) - w‖ := by
  let d : ℕ := Module.finrank ℝ W
  have hdk : d ≤ k := hWdim
  have hdn : d ≤ n := by
    have h := W.finrank_le
    rwa [finrank_euclideanSpace_fin] at h
  let b : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
  let L : ℕ := Nat.ceil (2 * Real.sqrt (n : ℝ) / ε₀)
  have hsqn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hLpos : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hLge : 2 * Real.sqrt (n : ℝ) / ε₀ ≤ (L : ℝ) := Nat.le_ceil _
  have hLle : (L : ℝ) ≤ 3 * Real.sqrt (n : ℝ) / ε₀ := by
    have h1 : (L : ℝ) ≤ 2 * Real.sqrt (n : ℝ) / ε₀ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) / ε₀ := by
      rw [one_le_div hε0]
      linarith
    have h3 : 2 * Real.sqrt (n : ℝ) / ε₀ + Real.sqrt (n : ℝ) / ε₀ =
        3 * Real.sqrt (n : ℝ) / ε₀ := by ring
    linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
  let center : (Fin d → Fin L) → EuclideanSpace ℝ (Fin n) := fun α =>
    v₀ + ↑(∑ i : Fin d,
      (-2 * r + (2 * ((α i).val : ℝ) + 1) * (2 * r / (L : ℝ))) • b i)
  let bad : Set (EuclideanSpace ℝ (Fin n)) :=
    {z ∈ S | ∃ w ∈ W, ‖(z - v₀) - w‖ < ε₀ * r}
  have hcov : bad ⊆ ⋃ α : Fin d → Fin L, Metric.closedBall (center α) (2 * ε₀ * r) := by
    intro z ⟨hzS, w, hwW, hzw⟩
    have hznorm : ‖z - v₀‖ ≤ 2 * r := by
      have hz1 : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hSsub hzS
      have hv1 : ‖v₀‖ ≤ r := by simpa [Metric.mem_closedBall] using hv₀
      calc
        ‖z - v₀‖ ≤ ‖z‖ + ‖v₀‖ := norm_sub_le z v₀
        _ ≤ 2 * r := by linarith
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    let pw : W := W.orthogonalProjectionOnto (z - v₀)
    have hpw_coe : (pw : EuclideanSpace ℝ (Fin n)) = W.starProjection (z - v₀) := rfl
    have hpwnorm : ‖pw‖ ≤ 2 * r := by
      have h1 : ‖(pw : EuclideanSpace ℝ (Fin n))‖ ≤ ‖z - v₀‖ := by
        rw [hpw_coe]
        exact W.norm_starProjection_apply_le (z - v₀)
      exact h1.trans hznorm
    have hpwdist : ‖(z - v₀) - (pw : EuclideanSpace ℝ (Fin n))‖ < ε₀ * r := by
      have horth : (z - v₀) - (pw : EuclideanSpace ℝ (Fin n)) ∈ Wᗮ := by
        rw [hpw_coe]
        exact W.sub_starProjection_mem_orthogonal (z - v₀)
      have hdiffW : (pw : EuclideanSpace ℝ (Fin n)) - w ∈ W := W.sub_mem pw.2 hwW
      have hinner : inner ℝ ((z - v₀) - (pw : EuclideanSpace ℝ (Fin n)))
          ((pw : EuclideanSpace ℝ (Fin n)) - w) = 0 :=
        (W.mem_orthogonal' _).mp horth _ hdiffW
      have hpyth : ‖(z - v₀) - w‖ ^ 2 =
          ‖(z - v₀) - (pw : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
            ‖(pw : EuclideanSpace ℝ (Fin n)) - w‖ ^ 2 := by
        have hsp : (z - v₀) - w =
            ((z - v₀) - (pw : EuclideanSpace ℝ (Fin n))) +
              ((pw : EuclideanSpace ℝ (Fin n)) - w) := by abel
        rw [hsp, norm_add_sq_real, hinner]
        ring
      have hle : ‖(z - v₀) - (pw : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(z - v₀) - w‖ :=
        le_of_sq_le_sq (by linarith [sq_nonneg ‖(pw : EuclideanSpace ℝ (Fin n)) - w‖])
          (norm_nonneg _)
      exact lt_of_le_of_lt hle hzw
    have hcoord_ex :
        ∀ i : Fin d, ∃ a : Fin L,
          |(b.repr pw) i - (-2 * r + (2 * (a.val : ℝ) + 1) * (2 * r / (L : ℝ)))| ≤
            2 * r / (L : ℝ) := by
      intro i
      set ξ : ℝ := (b.repr pw) i
      have hξ : |ξ| ≤ 2 * r := by
        calc
          |ξ| = ‖ξ‖ := (Real.norm_eq_abs ξ).symm
          _ ≤ ‖b.repr pw‖ := PiLp.norm_apply_le (b.repr pw) i
          _ = ‖pw‖ := b.repr.norm_map pw
          _ ≤ 2 * r := hpwnorm
      obtain ⟨hξlo, hξhi⟩ := abs_le.mp hξ
      set step : ℝ := 4 * r / (L : ℝ)
      have hstep : 0 < step := by positivity
      let m : ℕ := min (L - 1) (Nat.floor ((ξ + 2 * r) / step))
      have hmL : m < L := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hLpos zero_lt_one)
      refine ⟨⟨m, hmL⟩, abs_le.mpr ?_⟩
      have hq0 : 0 ≤ (ξ + 2 * r) / step := div_nonneg (by linarith) hstep.le
      have hlo_m : (m : ℝ) * step ≤ ξ + 2 * r := by
        calc
          (m : ℝ) * step ≤ (Nat.floor ((ξ + 2 * r) / step) : ℝ) * step := by
            gcongr
            exact_mod_cast min_le_right _ _
          _ ≤ ((ξ + 2 * r) / step) * step := by
            gcongr
            exact Nat.floor_le hq0
          _ = ξ + 2 * r := div_mul_cancel₀ _ hstep.ne'
      have hhi_m : ξ + 2 * r ≤ ((m : ℝ) + 1) * step := by
        by_cases hcase : Nat.floor ((ξ + 2 * r) / step) ≤ L - 1
        · have hmeq : m = Nat.floor ((ξ + 2 * r) / step) := min_eq_right hcase
          rw [hmeq]
          calc
            ξ + 2 * r = ((ξ + 2 * r) / step) * step := (div_mul_cancel₀ _ hstep.ne').symm
            _ ≤ ((Nat.floor ((ξ + 2 * r) / step) : ℝ) + 1) * step := by
              gcongr
              exact (Nat.lt_floor_add_one _).le
        · have hmeq : m = L - 1 := min_eq_left (le_of_not_ge hcase)
          have hm1 : (m : ℝ) + 1 = (L : ℝ) := by
            rw [hmeq]
            exact_mod_cast Nat.sub_add_cancel hLpos
          rw [hm1]
          have hLstep : (L : ℝ) * step = 4 * r := mul_div_cancel₀ _ (by positivity)
          linarith
      have hstep2 : step = 2 * (2 * r / (L : ℝ)) := by ring
      rw [hstep2] at hlo_m hhi_m
      constructor <;> linarith
    choose α hα using hcoord_ex
    refine mem_iUnion.mpr ⟨α, Metric.mem_closedBall.mpr ?_⟩
    let cw : W := ∑ i : Fin d,
      (-2 * r + (2 * ((α i).val : ℝ) + 1) * (2 * r / (L : ℝ))) • b i
    have hpweq : pw = ∑ i : Fin d, (b.repr pw) i • b i := (b.sum_repr pw).symm
    have hdiff_w :
        ‖(pw : EuclideanSpace ℝ (Fin n)) - (cw : EuclideanSpace ℝ (Fin n))‖ ≤ ε₀ * r := by
      have hsub_norm :
          ‖(pw : EuclideanSpace ℝ (Fin n)) - (cw : EuclideanSpace ℝ (Fin n))‖ = ‖pw - cw‖ :=
        rfl
      rw [hsub_norm]
      have hdiff_sum :
          pw - cw = ∑ i : Fin d,
            ((b.repr pw) i - (-2 * r + (2 * ((α i).val : ℝ) + 1) * (2 * r / (L : ℝ)))) • b i := by
        conv_lhs => rw [hpweq]
        simp only [cw, ← Finset.sum_sub_distrib, sub_smul]
      have hsq : ‖pw - cw‖ ^ 2 ≤ (ε₀ * r) ^ 2 := by
        have hrepr :
            ∀ i : Fin d, (b.repr (pw - cw)) i =
              (b.repr pw) i - (-2 * r + (2 * ((α i).val : ℝ) + 1) * (2 * r / (L : ℝ))) := by
          intro i
          rw [b.repr_apply_apply, hdiff_sum, inner_sum]
          have ho := orthonormal_iff_ite.mp b.orthonormal i
          rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
          · rw [real_inner_smul_right (b i) (b i), ho i, if_pos rfl, mul_one]
          · rw [real_inner_smul_right (b i) (b j), ho j, if_neg hj.symm, mul_zero]
        have hparseval : ‖pw - cw‖ ^ 2 = ∑ i : Fin d, ((b.repr (pw - cw)) i) ^ 2 := by
          rw [← b.repr.norm_map (pw - cw), EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [hparseval]
        have hstep_le : 2 * r / (L : ℝ) ≤ ε₀ * r / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul : 2 * Real.sqrt (n : ℝ) ≤ (L : ℝ) * ε₀ := (div_le_iff₀ hε0).mp hLge
          nlinarith
        calc
          (∑ i : Fin d, ((b.repr (pw - cw)) i) ^ 2) ≤
              ∑ _i : Fin d, (2 * r / (L : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hrepr i]
            have hpos_step : 0 ≤ 2 * r / (L : ℝ) := by positivity
            exact sq_le_sq.mpr (by rw [abs_of_nonneg hpos_step]; exact hα i)
          _ = (d : ℝ) * (2 * r / (L : ℝ)) ^ 2 := by simp
          _ ≤ (n : ℝ) * (ε₀ * r / Real.sqrt (n : ℝ)) ^ 2 := by
            refine mul_le_mul (by exact_mod_cast hdn) ?_ (sq_nonneg _) (by positivity)
            exact pow_le_pow_left₀ (by positivity) hstep_le 2
          _ = (ε₀ * r) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            field_simp
      exact le_of_sq_le_sq hsq (by positivity)
    rw [dist_eq_norm]
    have hsplit :
        z - center α =
          ((z - v₀) - (pw : EuclideanSpace ℝ (Fin n))) +
            ((pw : EuclideanSpace ℝ (Fin n)) - (cw : EuclideanSpace ℝ (Fin n))) := by
      simp only [center, cw]
      abel
    rw [hsplit]
    calc
      ‖((z - v₀) - (pw : EuclideanSpace ℝ (Fin n))) +
          ((pw : EuclideanSpace ℝ (Fin n)) - (cw : EuclideanSpace ℝ (Fin n)))‖ ≤
          ‖(z - v₀) - (pw : EuclideanSpace ℝ (Fin n))‖ +
            ‖(pw : EuclideanSpace ℝ (Fin n)) - (cw : EuclideanSpace ℝ (Fin n))‖ :=
        norm_add_le _ _
      _ ≤ ε₀ * r + ε₀ * r := add_le_add hpwdist.le hdiff_w
      _ = 2 * ε₀ * r := by ring
  have hρpos : 0 < 2 * ε₀ * r := by positivity
  have hρle : 2 * ε₀ * r ≤ r / 2 := by nlinarith
  have hmass : σ bad ≤ ENNReal.ofReal (1 / 2) := by
    calc
      σ bad ≤ ∑ α : Fin d → Fin L, σ (Metric.closedBall (center α) (2 * ε₀ * r)) :=
        (measure_mono hcov).trans (measure_iUnion_fintype_le σ _)
      _ ≤ ∑ _α : Fin d → Fin L, ENNReal.ofReal (c₀ * (2 * ε₀ * r / r) ^ t) :=
        Finset.sum_le_sum fun α _ => hσball (center α) (2 * ε₀ * r) hρpos hρle
      _ = ENNReal.ofReal (((L ^ d : ℕ) : ℝ) * (c₀ * (2 * ε₀) ^ t)) := by
        have hdiv : 2 * ε₀ * r / r = 2 * ε₀ := mul_div_cancel_right₀ _ hr.ne'
        rw [hdiv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_le : ((L ^ d : ℕ) : ℝ) ≤ (3 * Real.sqrt (n : ℝ)) ^ k * ε₀ ^ (-(k : ℝ)) := by
          calc
            ((L ^ d : ℕ) : ℝ) = (L : ℝ) ^ d := Nat.cast_pow L d
            _ ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hL1 hdk
            _ ≤ (3 * Real.sqrt (n : ℝ) / ε₀) ^ k :=
              pow_le_pow_left₀ (by positivity) hLle k
            _ = (3 * Real.sqrt (n : ℝ)) ^ k * (ε₀ ^ k)⁻¹ := by
              rw [div_eq_mul_inv, mul_pow, inv_pow]
            _ = (3 * Real.sqrt (n : ℝ)) ^ k * ε₀ ^ (-(k : ℝ)) := by
              rw [Real.rpow_neg hε0.le, Real.rpow_natCast]
        have h2eps : (2 * ε₀) ^ t = (2 : ℝ) ^ t * ε₀ ^ t :=
          Real.mul_rpow two_pos.le hε0.le
        calc
          ((L ^ d : ℕ) : ℝ) * (c₀ * (2 * ε₀) ^ t) ≤
              ((3 * Real.sqrt (n : ℝ)) ^ k * ε₀ ^ (-(k : ℝ))) *
                (c₀ * ((2 : ℝ) ^ t * ε₀ ^ t)) := by
            rw [← h2eps]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = (2 : ℝ) ^ t * c₀ * (3 * Real.sqrt (n : ℝ)) ^ k *
                (ε₀ ^ (-(k : ℝ)) * ε₀ ^ t) := by ring
          _ = (2 : ℝ) ^ t * c₀ * (3 * Real.sqrt (n : ℝ)) ^ k * ε₀ ^ (t - (k : ℝ)) := by
            rw [← Real.rpow_add hε0, show -(k : ℝ) + t = t - (k : ℝ) by ring]
          _ ≤ 1 / 2 := hsmall
  have hdiff_ne : (S \ bad).Nonempty := by
    by_contra hempty
    have hSbad : S ⊆ bad := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hempty)
    have h1le : (1 : ENNReal) ≤ ENNReal.ofReal (1 / 2) := by
      rw [← hσS]
      exact (measure_mono hSbad).trans hmass
    have hlt : ENNReal.ofReal (1 / 2) < (1 : ENNReal) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact (lt_of_le_of_lt h1le hlt).false
  obtain ⟨v, hvS, hvnot⟩ := hdiff_ne
  exact ⟨v, hvS, fun w hw => le_of_not_gt fun hlt => hvnot ⟨hvS, w, hw, hlt⟩⟩

/-- Inductive extraction of an affinely independent `(k + 1)`-simplex `v₀, v₁, ..., v_{k+1}` in
`S ⊆ B̄(0, r)` such that each edge vector `e_j = v_j - v₀` lies at distance at least `ε₀ r` from
the span of `{e_0, ..., e_{j-1}}`. -/
private lemma exists_well_separated_simplex {n k : ℕ} {t r c₀ ε₀ : ℝ}
    (hn : 1 ≤ n) (_ht0 : 0 < t) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 5)
    (hsmall : (2 : ℝ) ^ t * c₀ * (3 * Real.sqrt (n : ℝ)) ^ k * ε₀ ^ (t - (k : ℝ)) ≤ 1 / 2)
    (σ : Measure (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hSsub : S ⊆ Metric.closedBall 0 r)
    (hσS : σ S = 1)
    (hσball : ∀ z : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r / 2 →
      σ (Metric.closedBall z ρ) ≤ ENNReal.ofReal (c₀ * (ρ / r) ^ t)) :
    ∃ (v₀ : EuclideanSpace ℝ (Fin n)) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)),
      v₀ ∈ S ∧ (∀ j : Fin (k + 1), v j ∈ S) ∧
      ∀ j : Fin (k + 1),
        ∀ w ∈ Submodule.span ℝ ((fun i : Fin (k + 1) => v i - v₀) '' {i | i.val < j.val}),
          ε₀ * r ≤ ‖(v j - v₀) - w‖ := by
  have hSne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, measure_empty] at hσS
    exact zero_ne_one hσS
  obtain ⟨v₀, hv₀⟩ := hSne
  have hind :
      ∀ m : ℕ, m ≤ k + 1 →
        ∃ f : Fin m → EuclideanSpace ℝ (Fin n),
          (∀ j : Fin m, f j ∈ S) ∧
          ∀ j : Fin m,
            ∀ w ∈ Submodule.span ℝ ((fun i : Fin m => f i - v₀) '' {i | i.val < j.val}),
              ε₀ * r ≤ ‖(f j - v₀) - w‖ := by
    intro m hm
    induction m with
    | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
    | succ m ih =>
      obtain ⟨f, hfS, hfsep⟩ := ih (Nat.le_of_succ_le hm)
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range fun i : Fin m => f i - v₀)
      have hWdim : Module.finrank ℝ W ≤ k := by
        calc
          Module.finrank ℝ W ≤ Fintype.card (Fin m) := finrank_range_le_card _
          _ = m := Fintype.card_fin m
          _ ≤ k := Nat.lt_succ_iff.mp hm
      obtain ⟨vm, hvmS, hvmsep⟩ :=
        exists_point_far_from_submodule hn _ht0 hr hc₀ hε0 hε1 hsmall σ S hSsub hσS hσball
          v₀ (hSsub hv₀) W hWdim
      let g : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := fun j =>
        if h : j.val < m then f ⟨j.val, h⟩ else vm
      refine ⟨g, ?_, ?_⟩
      · intro j
        by_cases hj : j.val < m
        · simp only [g, hj, ↓reduceDIte]; exact hfS ⟨j.val, hj⟩
        · simp only [g, hj, ↓reduceDIte]; exact hvmS
      · intro j w hw
        by_cases hj : j.val < m
        · have himg :
              ((fun i : Fin (m + 1) => g i - v₀) '' {i | i.val < j.val}) =
                ((fun i : Fin m => f i - v₀) '' {i | i.val < j.val}) := by
            ext u
            constructor
            · rintro ⟨i, hi, rfl⟩
              have him : i.val < m := lt_trans hi hj
              exact ⟨⟨i.val, him⟩, hi, by simp [g, him]⟩
            · rintro ⟨i, hi, rfl⟩
              exact ⟨i.castSucc, hi, by simp [g, i.isLt]⟩
          rw [himg] at hw
          simp only [g, hj, ↓reduceDIte]
          exact hfsep ⟨j.val, hj⟩ w hw
        · have hjm : j.val = m := by omega
          have himg :
              ((fun i : Fin (m + 1) => g i - v₀) '' {i | i.val < m}) =
                Set.range fun i : Fin m => f i - v₀ := by
            ext u
            constructor
            · rintro ⟨i, hi, rfl⟩
              have him : i.val < m := hi
              exact ⟨⟨i.val, him⟩, by dsimp only [g]; rw [dif_pos him]⟩
            · rintro ⟨i, rfl⟩
              exact ⟨i.castSucc, i.isLt, by simp [g, i.isLt]⟩
          rw [hjm, himg] at hw
          simp only [g, hj, ↓reduceDIte]
          exact hvmsep w hw
  obtain ⟨v, hvS, hvsep⟩ := hind (k + 1) le_rfl
  exact ⟨v₀, v, hv₀, hvS, hvsep⟩

/-- Linear-combination lower bound for a well-separated simplex: if each `‖e_j‖ ≤ 2 r` and each
`e_j` has distance at least `ε₀ r` from `span {e_i : i < j}`, then every linear combination
satisfies `‖∑_j c_j e_j‖ ≥ ε₀ (1 + 2 / ε₀)^(-k) r |c_i|`. -/
private lemma norm_sum_simplex_ge {n k : ℕ} {r ε₀ : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε₀)
    (e : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (henorm : ∀ j : Fin (k + 1), ‖e j‖ ≤ 2 * r)
    (hesep : ∀ j : Fin (k + 1),
      ∀ w ∈ Submodule.span ℝ (e '' {i | i.val < j.val}), ε₀ * r ≤ ‖e j - w‖)
    (c : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    ε₀ * (1 + 2 / ε₀) ^ (-(k : ℤ)) * r * |c i| ≤
      ‖∑ j : Fin (k + 1), c j • e j‖ := by
  have hbase : 1 < 1 + 2 / ε₀ := by
    have : 0 < 2 / ε₀ := by positivity
    linarith
  have hind :
      ∀ m : ℕ, (hm : m ≤ k + 1) →
        ∀ i₀ : Fin (k + 1), i₀.val < m →
          ε₀ * (1 + 2 / ε₀) ^ (-((m - 1 : ℕ) : ℤ)) * r * |c i₀| ≤
            ‖∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < m), c j • e j‖ := by
    intro m hm
    induction m with
    | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i₀ hi₀
      let jm : Fin (k + 1) := ⟨m, hm⟩
      let S₀ : EuclideanSpace ℝ (Fin n) :=
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < m), c j • e j
      have hsplit :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < m + 1), c j • e j) =
            S₀ + c jm • e jm := by
        have hf :
            Finset.univ.filter (fun j : Fin (k + 1) => j.val < m + 1) =
              insert jm (Finset.univ.filter (fun j : Fin (k + 1) => j.val < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self m
            · exact Nat.lt_succ_of_lt hlt
        have hnot : jm ∉ Finset.univ.filter (fun j : Fin (k + 1) => j.val < m) := by
          simp [jm]
        rw [hf, Finset.sum_insert hnot, add_comm]
      rw [hsplit, Nat.add_sub_cancel]
      have htop : ε₀ * r * |c jm| ≤ ‖S₀ + c jm • e jm‖ := by
        by_cases hcz : c jm = 0
        · simp [hcz]
        · have hw : -(c jm)⁻¹ • S₀ ∈ Submodule.span ℝ (e '' {j | j.val < jm.val}) := by
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => ?_)
            have hlt : j.val < m := (Finset.mem_filter.mp hj).2
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hlt, rfl⟩)
          have hsep := hesep jm (-(c jm)⁻¹ • S₀) hw
          have hvec : c jm • (e jm - (-(c jm)⁻¹ • S₀)) = S₀ + c jm • e jm := by
            rw [smul_sub, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hcz, one_smul,
              sub_neg_eq_add, add_comm]
          calc
            ε₀ * r * |c jm| = |c jm| * (ε₀ * r) := mul_comm _ _
            _ ≤ |c jm| * ‖e jm - (-(c jm)⁻¹ • S₀)‖ :=
              mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
            _ = ‖S₀ + c jm • e jm‖ := by rw [← hvec, norm_smul, Real.norm_eq_abs]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi₀ with hlt | heq
      · have hm1 : 1 ≤ m := Nat.one_le_of_lt hlt
        set βprev : ℝ := ε₀ * (1 + 2 / ε₀) ^ (-((m - 1 : ℕ) : ℤ))
        set βcur : ℝ := ε₀ * (1 + 2 / ε₀) ^ (-(m : ℤ))
        have hrel : βprev = (1 + 2 / ε₀) * βcur := by
          simp only [βprev, βcur]
          have hexp : (-((m - 1 : ℕ) : ℤ)) = 1 + (-(m : ℤ)) := by omega
          rw [hexp, zpow_add₀ (by linarith), zpow_one]
          ring
        by_cases hcase : βcur * |c i₀| ≤ ε₀ * |c jm|
        · calc
            βcur * r * |c i₀| = (βcur * |c i₀|) * r := by ring
            _ ≤ (ε₀ * |c jm|) * r := mul_le_mul_of_nonneg_right hcase hr.le
            _ = ε₀ * r * |c jm| := by ring
            _ ≤ ‖S₀ + c jm • e jm‖ := htop
        · have hcm : |c jm| ≤ (βcur / ε₀) * |c i₀| := by
            have h1 : ε₀ * |c jm| ≤ βcur * |c i₀| := le_of_not_ge hcase
            rw [div_mul_eq_mul_div, le_div_iff₀ hε0, mul_comm]
            exact h1
          have hih : βprev * r * |c i₀| ≤ ‖S₀‖ := ih (Nat.le_of_succ_le hm) i₀ hlt
          have htri : ‖S₀‖ - ‖c jm • e jm‖ ≤ ‖S₀ + c jm • e jm‖ := by
            have h := norm_add_le (S₀ + c jm • e jm) (-(c jm • e jm))
            rw [add_neg_cancel_right, norm_neg] at h
            linarith
          have hcm_norm : ‖c jm • e jm‖ ≤ (2 / ε₀) * βcur * r * |c i₀| := by
            rw [norm_smul, Real.norm_eq_abs]
            calc
              |c jm| * ‖e jm‖ ≤ ((βcur / ε₀) * |c i₀|) * (2 * r) :=
                mul_le_mul hcm (henorm jm) (norm_nonneg _) (by positivity)
              _ = (2 / ε₀) * βcur * r * |c i₀| := by ring
          have halg : βprev * r * |c i₀| - (2 / ε₀) * βcur * r * |c i₀| = βcur * r * |c i₀| := by
            rw [hrel]
            ring
          linarith
      · have hij : i₀ = jm := Fin.ext heq
        rw [hij]
        have hzle : (1 + 2 / ε₀) ^ (-(m : ℤ)) ≤ 1 :=
          zpow_le_one_of_nonpos₀ hbase.le (neg_nonpos.mpr (Int.natCast_nonneg m))
        calc
          ε₀ * (1 + 2 / ε₀) ^ (-(m : ℤ)) * r * |c jm| ≤ ε₀ * 1 * r * |c jm| := by gcongr
          _ = ε₀ * r * |c jm| := by ring
          _ ≤ ‖S₀ + c jm • e jm‖ := htop
  have hfull := hind (k + 1) le_rfl i i.isLt
  have hfilt :
      Finset.univ.filter (fun j : Fin (k + 1) => j.val < k + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hfilt, Nat.add_sub_cancel] at hfull
  exact hfull

/-- Cube pigeonhole lemma: if `σ(B̄(0, r)) = 1` in `ℝ^n` (`n ≥ 1`) and `N ≥ 1`, there is a
measurable subset `Q ⊆ B̄(0, r)` with `(N^n)⁻¹ ≤ σ(Q)` and Euclidean diameter at most
`2 √n r / N`. -/
private lemma exists_small_cube_large_measure {n : ℕ} {r : ℝ} (hr : 0 < r)
    (N : ℕ) (hN : 1 ≤ N)
    (σ : Measure (EuclideanSpace ℝ (Fin n))) (hσ : σ (Metric.closedBall 0 r) = 1) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet Q ∧
      (((N ^ n : ℕ) : ENNReal))⁻¹ ≤ σ Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ 2 * Real.sqrt (n : ℝ) * r / (N : ℝ) := by
  have hNpos : 0 < N := hN
  let step : ℝ := 2 * r / (N : ℝ)
  have hstep : 0 < step := by positivity
  let box : (Fin n → Fin N) → Set (EuclideanSpace ℝ (Fin n)) := fun α =>
    {x : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n, -r + ((α i).val : ℝ) * step ≤ x i ∧
        x i ≤ -r + (((α i).val : ℝ) + 1) * step}
  have hbox_cl : ∀ α, IsClosed (box α) := by
    intro α
    have heq : box α = ⋂ i : Fin n,
        {x : EuclideanSpace ℝ (Fin n) |
          -r + ((α i).val : ℝ) * step ≤ x i ∧ x i ≤ -r + (((α i).val : ℝ) + 1) * step} := by
      ext x; simp [box]
    rw [heq]
    refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    · exact isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const
  have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ⋃ α, box α := by
    intro x hx
    have hxnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall] using hx
    have hcoord : ∀ i : Fin n, ∃ a : Fin N,
        -r + (a.val : ℝ) * step ≤ x i ∧ x i ≤ -r + ((a.val : ℝ) + 1) * step := by
      intro i
      have hxi : |x i| ≤ r := by
        calc
          |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x‖ := PiLp.norm_apply_le x i
          _ ≤ r := hxnorm
      obtain ⟨hlo, hhi⟩ := abs_le.mp hxi
      let m : ℕ := min (N - 1) (Nat.floor ((x i + r) / step))
      have hmN : m < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNpos zero_lt_one)
      refine ⟨⟨m, hmN⟩, ?_, ?_⟩
      · have h1 : (m : ℝ) * step ≤ x i + r := by
          calc
            (m : ℝ) * step ≤ (Nat.floor ((x i + r) / step) : ℝ) * step := by
              gcongr
              exact_mod_cast min_le_right _ _
            _ ≤ ((x i + r) / step) * step := by
              gcongr
              exact Nat.floor_le (div_nonneg (by linarith) hstep.le)
            _ = x i + r := div_mul_cancel₀ _ hstep.ne'
        linarith
      · by_cases hc : Nat.floor ((x i + r) / step) ≤ N - 1
        · have hmeq : (m : ℝ) = (Nat.floor ((x i + r) / step) : ℝ) := by
            exact_mod_cast min_eq_right hc
          change -r + ((m : ℝ) + 1) * step ≥ x i
          rw [hmeq]
          have h2 : x i + r ≤ ((Nat.floor ((x i + r) / step) : ℝ) + 1) * step := by
            calc
              x i + r = ((x i + r) / step) * step := (div_mul_cancel₀ _ hstep.ne').symm
              _ ≤ ((Nat.floor ((x i + r) / step) : ℝ) + 1) * step := by
                gcongr
                exact (Nat.lt_floor_add_one _).le
          linarith
        · have hm1 : (m : ℝ) + 1 = (N : ℝ) := by
            have hmeq : m = N - 1 := min_eq_left (le_of_not_ge hc)
            rw [hmeq]
            exact_mod_cast Nat.sub_add_cancel hNpos
          change x i ≤ -r + ((m : ℝ) + 1) * step
          rw [hm1]
          have hNs : (N : ℝ) * step = 2 * r := mul_div_cancel₀ _ (by positivity)
          linarith
    choose α hα using hcoord
    exact mem_iUnion.mpr ⟨α, hα⟩
  have hex : ∃ α : Fin n → Fin N, (((N ^ n : ℕ) : ENNReal))⁻¹ ≤ σ (box α) := by
    by_contra hall
    have hsum : (∑ α : Fin n → Fin N, σ (box α)) < 1 := by
      have hcard : Fintype.card (Fin n → Fin N) = N ^ n := by simp
      have hne0 : ((N ^ n : ℕ) : ENNReal) ≠ 0 := by positivity
      have hneT : ((N ^ n : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      calc
        (∑ α : Fin n → Fin N, σ (box α)) <
            ∑ _α : Fin n → Fin N, (((N ^ n : ℕ) : ENNReal))⁻¹ :=
          ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ =>
            lt_of_not_ge fun h => hall ⟨α, h⟩
        _ = ((N ^ n : ℕ) : ENNReal) * (((N ^ n : ℕ) : ENNReal))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel hne0 hneT
    have h1le : (1 : ENNReal) ≤ ∑ α : Fin n → Fin N, σ (box α) := by
      rw [← hσ]
      exact (measure_mono hcov).trans (measure_iUnion_fintype_le σ _)
    exact (lt_of_le_of_lt h1le hsum).false
  obtain ⟨α, hα⟩ := hex
  refine ⟨box α, (hbox_cl α).measurableSet, hα, fun x hx y hy => ?_⟩
  have hsq : ‖x - y‖ ^ 2 ≤ (2 * Real.sqrt (n : ℝ) * r / (N : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc
      (∑ i : Fin n, ‖(x - y) i‖ ^ 2) ≤ ∑ _i : Fin n, step ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hxi := hx i
        have hyi := hy i
        have habs : |x i - y i| ≤ step := abs_le.mpr ⟨by linarith, by linarith⟩
        change ‖x i - y i‖ ^ 2 ≤ step ^ 2
        rw [Real.norm_eq_abs]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hstep.le]; exact habs)
      _ = (n : ℝ) * (2 * r / (N : ℝ)) ^ 2 := by simp [step]
      _ = (2 * Real.sqrt (n : ℝ) * r / (N : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, show (2 * Real.sqrt (n : ℝ) * r) ^ 2 =
              4 * Real.sqrt (n : ℝ) ^ 2 * r ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Single-ball Tonelli bound for the `M^(k + 1)`-point simplex-grid average. -/
private lemma single_ball_grid_average_le {n k M P : ℕ} {s t r c0 gamma0 R₀ : ℝ}
    (_hs0 : 0 < s) (hst : s ≤ t) (hr0 : 0 < r) (hc0 : 0 < c0)
    (hgamma0 : 0 < gamma0) (hgamma1 : gamma0 ≤ 1 / 5) (hM1 : 1 ≤ M)
    (hrR₀ : ((n : ℝ) + 1) * (M : ℝ) * r ≤ R₀)
    {A A' S Q : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S)
    (hA'ub : ∀ x ∈ A', ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
      Measure.hausdorffMeasure s (A ∩ Metric.closedBall x ρ) ≤
        ENNReal.ofReal ((6 : ℝ) ^ s * (2 * ρ) ^ s))
    {σ : Measure (EuclideanSpace ℝ (Fin n))}
    (hσS_compl : σ Sᶜ = 0)
    (hσfrost : ∀ z : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r / 2 →
      σ (Metric.closedBall z ρ) ≤ ENNReal.ofReal (c0 * (ρ / r) ^ t))
    (hQmass : ((P : ENNReal))⁻¹ ≤ σ Q)
    (hQdiam' : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ gamma0 * r / 4)
    (σQ : Measure (EuclideanSpace ℝ (Fin n))) (hσQ_def : σQ = (σ Q)⁻¹ • σ.restrict Q)
    [IsProbabilityMeasure σQ]
    (p : (Fin (k + 1) → Fin M) → EuclideanSpace ℝ (Fin n))
    (hp_sep : ∀ a₁ a₂, a₁ ≠ a₂ → gamma0 * r ≤ ‖p a₁ - p a₂‖)
    (hw_norm : ∀ a, ∀ h ∈ S, ‖p a + h‖ ≤ (n : ℝ) * (M : ℝ) * r)
    {x : EuclideanSpace ℝ (Fin n)} (hxA' : x ∈ A')
    {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρle : ρ₀ ≤ gamma0 * r / 8) :
    (∑ a : Fin (k + 1) → Fin M,
      ∫⁻ h,
        Measure.hausdorffMeasure s
          (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) ∂σQ) ≤
    ((M ^ (k + 1) : ℕ) : ENNReal) *
      ENNReal.ofReal
        ((6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 *
          (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * (2 * ρ₀) ^ s) := by
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM1
  set cBall : ℝ :=
    (6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ))
  set Rbig : ℝ := ((n : ℝ) + 1) * (M : ℝ) * r
  let μx : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.hausdorffMeasure s).restrict (A ∩ Metric.closedBall x Rbig)
  have hμx_le : μx univ ≤ ENNReal.ofReal ((6 : ℝ) ^ s * (2 * Rbig) ^ s) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hA'ub x hxA' Rbig (by positivity) hrR₀
  have : IsFiniteMeasure μx := ⟨lt_of_le_of_lt hμx_le ENNReal.ofReal_lt_top⟩
  have hρlt_r : ρ₀ < r := by nlinarith
  have hae_S : ∀ᵐ h ∂σQ, h ∈ S := by
    rw [ae_iff]
    change σQ Sᶜ = 0
    rw [hσQ_def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm.compl]
    have h0 : σ (Sᶜ ∩ Q) = 0 := measure_mono_null inter_subset_left hσS_compl
    simp [h0]
  have htonelli :
      ∀ a : Fin (k + 1) → Fin M,
        (∫⁻ h,
          Measure.hausdorffMeasure s
            (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) ∂σQ) ≤
        ∫⁻ z, σQ (Metric.closedBall (z - x - p a) ρ₀) ∂μx := by
    intro a
    let E_a : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {q | dist q.2 (x + p a + q.1) ≤ ρ₀}
    have hEa : MeasurableSet E_a :=
      (isClosed_le (continuous_snd.dist (continuous_const.add continuous_fst))
        continuous_const).measurableSet
    have hlhs :
        (∫⁻ h,
          Measure.hausdorffMeasure s
            (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) ∂σQ) ≤
        ∫⁻ h, ∫⁻ z, E_a.indicator (fun _ => (1 : ENNReal)) (h, z) ∂μx ∂σQ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_S] with h hhS
      have himg :
          (fun y => y + (p a + h)) ''
              (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) ⊆
            (A ∩ Metric.closedBall x Rbig) ∩ Metric.closedBall (x + p a + h) ρ₀ := by
        rintro _ ⟨_, ⟨⟨z, hzA, rfl⟩, hyb⟩, rfl⟩
        change z + -(p a + h) + (p a + h) ∈ _
        have hcancel : z + -(p a + h) + (p a + h) = z := by abel
        rw [hcancel]
        have hzx : ‖z - (x + p a + h)‖ ≤ ρ₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hyb
          have heq : z - (x + p a + h) = z + -(p a + h) - x := by abel
          rwa [heq]
        refine ⟨⟨hzA, Metric.mem_closedBall.mpr ?_⟩,
          Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
        rw [dist_eq_norm]
        have hsplit : z - x = (z - (x + p a + h)) + (p a + h) := by abel
        rw [hsplit]
        calc
          ‖(z - (x + p a + h)) + (p a + h)‖ ≤ ‖z - (x + p a + h)‖ + ‖p a + h‖ :=
            norm_add_le _ _
          _ ≤ ρ₀ + (n : ℝ) * (M : ℝ) * r := add_le_add hzx (hw_norm a h hhS)
          _ ≤ Rbig := by
            simp only [Rbig]
            have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
            nlinarith
      have hval :
          (∫⁻ z, E_a.indicator (fun _ => (1 : ENNReal)) (h, z) ∂μx) =
            μx (Metric.closedBall (x + p a + h) ρ₀) := by
        have hsl :
            (fun z => E_a.indicator (fun _ => (1 : ENNReal)) (h, z)) =
              (Metric.closedBall (x + p a + h) ρ₀).indicator (fun _ => (1 : ENNReal)) := by
          ext z
          by_cases hz : dist z (x + p a + h) ≤ ρ₀ <;> simp [E_a, Metric.mem_closedBall, hz]
        rw [hsl, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        simp
      rw [hval, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
        inter_comm (Metric.closedBall (x + p a + h) ρ₀)]
      calc
        Measure.hausdorffMeasure s
            (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) =
            Measure.hausdorffMeasure s
              ((fun y => y + (p a + h)) ''
                (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀)) :=
          (hausdorffMeasure_vshift s (p a + h) _).symm
        _ ≤ Measure.hausdorffMeasure s
              ((A ∩ Metric.closedBall x Rbig) ∩ Metric.closedBall (x + p a + h) ρ₀) :=
          measure_mono himg
    have hswap :
        (∫⁻ h, ∫⁻ z, E_a.indicator (fun _ => (1 : ENNReal)) (h, z) ∂μx ∂σQ) =
          ∫⁻ z, σQ (Metric.closedBall (z - x - p a) ρ₀) ∂μx := by
      have hfEa : Measurable (Function.uncurry fun (h z : EuclideanSpace ℝ (Fin n)) =>
          E_a.indicator (fun _ => (1 : ENNReal)) (h, z)) :=
        measurable_const.indicator hEa
      rw [lintegral_lintegral_swap hfEa.aemeasurable]
      refine lintegral_congr fun z => ?_
      have hsl :
          (fun h => E_a.indicator (fun _ => (1 : ENNReal)) (h, z)) =
            (Metric.closedBall (z - x - p a) ρ₀).indicator (fun _ => (1 : ENNReal)) := by
        ext h
        have hd : dist z (x + p a + h) = dist h (z - x - p a) := by
          simp only [dist_eq_norm]
          rw [← norm_neg (h - (z - x - p a))]
          congr 1
          abel
        have hmem_iff : (h, z) ∈ E_a ↔ h ∈ Metric.closedBall (z - x - p a) ρ₀ := by
          change dist z (x + p a + h) ≤ ρ₀ ↔ dist h (z - x - p a) ≤ ρ₀
          rw [hd]
        by_cases hh : h ∈ Metric.closedBall (z - x - p a) ρ₀
        · rw [indicator_of_mem (hmem_iff.mpr hh), indicator_of_mem hh]
        · rw [indicator_of_notMem (fun hc => hh (hmem_iff.mp hc)), indicator_of_notMem hh]
      rw [hsl, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      simp
    exact hlhs.trans hswap.le
  have hsum_z :
      ∀ z : EuclideanSpace ℝ (Fin n),
        (∑ a : Fin (k + 1) → Fin M, σQ (Metric.closedBall (z - x - p a) ρ₀)) ≤
          ENNReal.ofReal ((P : ℝ) * c0 * (ρ₀ / r) ^ s) := by
    intro z
    have hρ_half : ρ₀ ≤ r / 2 := by nlinarith
    have hone_a :
        ∀ a : Fin (k + 1) → Fin M,
          σQ (Metric.closedBall (z - x - p a) ρ₀) ≤
            ENNReal.ofReal ((P : ℝ) * c0 * (ρ₀ / r) ^ s) := by
      intro a
      rw [hσQ_def, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
      have hinvQ : (σ Q)⁻¹ ≤ (P : ENNReal) := by
        rw [← inv_inv (P : ENNReal)]
        exact ENNReal.inv_le_inv.mpr hQmass
      have hratio_le : (ρ₀ / r) ^ t ≤ (ρ₀ / r) ^ s :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity)
          ((div_le_one hr0).mpr hρlt_r.le) hst
      calc
        (σ Q)⁻¹ * σ (Metric.closedBall (z - x - p a) ρ₀ ∩ Q) ≤
            (P : ENNReal) * σ (Metric.closedBall (z - x - p a) ρ₀) :=
          mul_le_mul hinvQ (measure_mono inter_subset_left) bot_le bot_le
        _ ≤ (P : ENNReal) * ENNReal.ofReal (c0 * (ρ₀ / r) ^ t) :=
          mul_le_mul_of_nonneg_left (hσfrost _ ρ₀ hρ0 hρ_half) bot_le
        _ ≤ (P : ENNReal) * ENNReal.ofReal (c0 * (ρ₀ / r) ^ s) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hratio_le hc0.le)) bot_le
        _ = ENNReal.ofReal ((P : ℝ) * c0 * (ρ₀ / r) ^ s) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    by_cases hex : ∃ a : Fin (k + 1) → Fin M,
        (Metric.closedBall (z - x - p a) ρ₀ ∩ Q).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hex
      have hother :
          ∀ a : Fin (k + 1) → Fin M, a ≠ a₀ →
            σQ (Metric.closedBall (z - x - p a) ρ₀) = 0 := by
        intro a hne
        rw [hσQ_def, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
        suffices Metric.closedBall (z - x - p a) ρ₀ ∩ Q = ∅ by simp [this]
        refine eq_empty_of_forall_notMem fun h₁ ⟨hh₁b, hh₁Q⟩ => ?_
        obtain ⟨h₀q, hh₀b, hh₀Q⟩ := ha₀
        have hd1 : ‖h₁ - (z - x - p a)‖ ≤ ρ₀ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hh₁b
        have hd0 : ‖h₀q - (z - x - p a₀)‖ ≤ ρ₀ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hh₀b
        have hdq : ‖h₀q - h₁‖ ≤ gamma0 * r / 4 := hQdiam' h₀q hh₀Q h₁ hh₁Q
        have hvec :
            p a - p a₀ =
              (h₁ - (z - x - p a)) - (h₀q - (z - x - p a₀)) + (h₀q - h₁) := by abel
        have hup : ‖p a - p a₀‖ ≤ gamma0 * r / 2 := by
          rw [hvec]
          have h1 :=
            (norm_add_le ((h₁ - (z - x - p a)) - (h₀q - (z - x - p a₀))) (h₀q - h₁)).trans
              (add_le_add (norm_sub_le (h₁ - (z - x - p a)) (h₀q - (z - x - p a₀))) le_rfl)
          linarith
        have hlo : gamma0 * r ≤ ‖p a - p a₀‖ := hp_sep a a₀ hne
        have hgr : 0 < gamma0 * r := by positivity
        linarith
      rw [Finset.sum_eq_single a₀ (fun a _ ha => hother a ha)
        (fun h => absurd (Finset.mem_univ a₀) h)]
      exact hone_a a₀
    · have hall0 :
          ∀ a : Fin (k + 1) → Fin M, σQ (Metric.closedBall (z - x - p a) ρ₀) = 0 := by
        intro a
        have hempty : Metric.closedBall (z - x - p a) ρ₀ ∩ Q = ∅ :=
          not_nonempty_iff_eq_empty.mp fun hne => hex ⟨a, hne⟩
        simp [hσQ_def, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, hempty]
      simp [hall0]
  have hmeas_ball :
      ∀ a : Fin (k + 1) → Fin M,
        Measurable fun z : EuclideanSpace ℝ (Fin n) =>
          σQ (Metric.closedBall (z - x - p a) ρ₀) := by
    intro a
    let T_a : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {q | dist q.2 (q.1 - x - p a) ≤ ρ₀}
    have hTa : MeasurableSet T_a :=
      (isClosed_le
        (continuous_snd.dist ((continuous_fst.sub continuous_const).sub continuous_const))
        continuous_const).measurableSet
    have hfn :
        (fun z => σQ (Metric.closedBall (z - x - p a) ρ₀)) =
          fun z => ∫⁻ h, T_a.indicator (fun _ => (1 : ENNReal)) (z, h) ∂σQ := by
      ext z
      have hsl :
          (fun h => T_a.indicator (fun _ => (1 : ENNReal)) (z, h)) =
            (Metric.closedBall (z - x - p a) ρ₀).indicator (fun _ => (1 : ENNReal)) := by
        ext h
        by_cases hh : h ∈ Metric.closedBall (z - x - p a) ρ₀
        · have hh' : (z, h) ∈ T_a := Metric.mem_closedBall.mp hh
          rw [indicator_of_mem hh', indicator_of_mem hh]
        · have hh' : (z, h) ∉ T_a := fun hc => hh (Metric.mem_closedBall.mpr hc)
          rw [indicator_of_notMem hh', indicator_of_notMem hh]
      rw [hsl, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      simp
    rw [hfn]
    exact (measurable_const.indicator hTa).lintegral_prod_right'
  calc
    (∑ a : Fin (k + 1) → Fin M,
        ∫⁻ h,
          Measure.hausdorffMeasure s
            (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) ∂σQ) ≤
        ∑ a : Fin (k + 1) → Fin M,
          ∫⁻ z, σQ (Metric.closedBall (z - x - p a) ρ₀) ∂μx :=
      Finset.sum_le_sum fun a _ => htonelli a
    _ = ∫⁻ z, (∑ a : Fin (k + 1) → Fin M,
          σQ (Metric.closedBall (z - x - p a) ρ₀)) ∂μx :=
      (lintegral_finsetSum' _ fun a _ => (hmeas_ball a).aemeasurable).symm
    _ ≤ ∫⁻ _z, ENNReal.ofReal ((P : ℝ) * c0 * (ρ₀ / r) ^ s) ∂μx := lintegral_mono hsum_z
    _ = ENNReal.ofReal ((P : ℝ) * c0 * (ρ₀ / r) ^ s) * μx univ := by simp
    _ ≤ ENNReal.ofReal ((P : ℝ) * c0 * (ρ₀ / r) ^ s) *
          ENNReal.ofReal ((6 : ℝ) ^ s * (2 * Rbig) ^ s) :=
      mul_le_mul_of_nonneg_left hμx_le bot_le
    _ = ((M ^ (k + 1) : ℕ) : ENNReal) * ENNReal.ofReal (cBall * (2 * ρ₀) ^ s) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp only [cBall, Rbig]
      have hRmul : (2 * (((n : ℝ) + 1) * (M : ℝ) * r)) ^ s =
          (2 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (M : ℝ) ^ s * r ^ s := by
        rw [show 2 * (((n : ℝ) + 1) * (M : ℝ) * r) =
              ((2 * ((n : ℝ) + 1)) * (M : ℝ)) * r by ring,
          Real.mul_rpow (by positivity) hr0.le,
          Real.mul_rpow (by positivity) hMpos.le,
          Real.mul_rpow two_pos.le (by positivity)]
      have hMpow : ((M ^ (k + 1) : ℕ) : ℝ) * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) =
          (M : ℝ) ^ s := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_add hMpos]
        congr 1
        ring
      have hrr : (ρ₀ / r) ^ s * r ^ s = ρ₀ ^ s := by
        rw [Real.div_rpow hρ0.le hr0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr0 s).ne']
      rw [hRmul, Real.mul_rpow two_pos.le hρ0.le]
      calc
        (P : ℝ) * c0 * (ρ₀ / r) ^ s *
            ((6 : ℝ) ^ s * ((2 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (M : ℝ) ^ s * r ^ s)) =
            (6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 * (M : ℝ) ^ s *
              (2 : ℝ) ^ s * ((ρ₀ / r) ^ s * r ^ s) := by ring
        _ = (6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 *
              (((M ^ (k + 1) : ℕ) : ℝ) * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ))) *
              (2 : ℝ) ^ s * ρ₀ ^ s := by rw [hrr, hMpow]
        _ = ((M ^ (k + 1) : ℕ) : ℝ) *
              ((6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 *
                (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ s * ρ₀ ^ s)) := by ring

/-- Core finite-measure case of quantitative approximate-period rigidity. -/
private lemma approx_period_hausdorff_zero_finite {n : ℕ} {s t : ℝ} (hn : 1 ≤ n)
    (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hsint : ∀ z : ℤ, s ≠ (z : ℝ)) (hst : s ≤ t)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hA0 : Measure.hausdorffMeasure s A ≠ 0) (hAfin : Measure.hausdorffMeasure s A ≠ ⊤)
    (H : Set (EuclideanSpace ℝ (Fin n))) (hH : MeasurableSet H)
    (hHfin : Measure.hausdorffMeasure t H ≠ ⊤)
    (hHsub : H ⊆ approxPeriodSet s (approxPeriodThreshold n s t) A) :
    Measure.hausdorffMeasure t H = 0 := by
  by_contra hH0
  -- Unpack the explicit non-integer parameters k = floor(s), c0, eps0, gamma0, ngrid, kConst, M, η.
  let k : ℕ := Int.toNat ⌊s⌋
  have hfloor0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs0.le
  have hk_cast : (k : ℝ) = (⌊s⌋ : ℝ) := by
    have hk_int : (k : ℤ) = ⌊s⌋ := Int.toNat_of_nonneg hfloor0
    exact_mod_cast hk_int
  have hks : (k : ℝ) < s := by
    rw [hk_cast]
    exact lt_of_le_of_ne (Int.floor_le s) (hsint ⌊s⌋).symm
  have hsk1 : s < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    rw [hk_cast]
    exact Int.lt_floor_add_one s
  have hk1n : k + 1 ≤ n := by
    have hlt : ⌊s⌋ < (n : ℤ) := (Int.floor_lt).mpr hsn
    have hk_int : (k : ℤ) = ⌊s⌋ := Int.toNat_of_nonneg hfloor0
    omega
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have htk : 0 < t - (k : ℝ) := by linarith
  have hk1s : 0 < ((k + 1 : ℕ) : ℝ) - s := by linarith
  let c0 : ℝ := 2 * (24 : ℝ) ^ t
  have hc0 : 0 < c0 := by positivity
  let base : ℝ := (2 : ℝ) ^ (t + 1) * c0 * (3 * Real.sqrt (n : ℝ)) ^ k
  have hbase : 0 < base := by
    have hnsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    positivity
  let eps0 : ℝ := min (1 / 5) (base ^ (-(1 / (t - (k : ℝ)))))
  have heps0 : 0 < eps0 := lt_min (by norm_num) (Real.rpow_pos_of_pos hbase _)
  have heps1 : eps0 ≤ 1 / 5 := min_le_left _ _
  have heps_small :
      (2 : ℝ) ^ t * c0 * (3 * Real.sqrt (n : ℝ)) ^ k * eps0 ^ (t - (k : ℝ)) ≤ 1 / 2 := by
    have hpow : eps0 ^ (t - (k : ℝ)) ≤ base⁻¹ := by
      calc
        eps0 ^ (t - (k : ℝ)) ≤ (base ^ (-(1 / (t - (k : ℝ))))) ^ (t - (k : ℝ)) :=
          Real.rpow_le_rpow heps0.le (min_le_right _ _) htk.le
        _ = base ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_mul hbase.le, neg_mul, one_div_mul_cancel htk.ne']
        _ = base⁻¹ := Real.rpow_neg_one base
    have hbf : (2 : ℝ) ^ t * c0 * (3 * Real.sqrt (n : ℝ)) ^ k = base / 2 := by
      simp only [base]
      rw [Real.rpow_add two_pos, Real.rpow_one]
      ring
    rw [hbf]
    calc
      base / 2 * eps0 ^ (t - (k : ℝ)) ≤ base / 2 * base⁻¹ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 2 := by field_simp
  let gamma0 : ℝ := eps0 * (1 + 2 / eps0) ^ (-(k : ℤ))
  have hgamma0 : 0 < gamma0 := by
    have : 0 < 1 + 2 / eps0 := by positivity
    positivity
  have hgamma_le : gamma0 ≤ eps0 := by
    have hge1 : (1 : ℝ) ≤ 1 + 2 / eps0 := by
      have : 0 < 2 / eps0 := by positivity
      linarith
    have h1 : (1 + 2 / eps0) ^ (-(k : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hge1 (neg_nonpos.mpr (Int.natCast_nonneg k))
    calc
      gamma0 ≤ eps0 * 1 := mul_le_mul_of_nonneg_left h1 heps0.le
      _ = eps0 := mul_one _
  let ngrid : ℕ := Nat.ceil (8 * Real.sqrt (n : ℝ) / gamma0)
  have hnsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hngrid1 : 1 ≤ ngrid := Nat.ceil_pos.mpr (by positivity)
  have hngrid_diam : 2 * Real.sqrt (n : ℝ) / (ngrid : ℝ) ≤ gamma0 / 4 := by
    have hge : 8 * Real.sqrt (n : ℝ) / gamma0 ≤ (ngrid : ℝ) := Nat.le_ceil _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul : 8 * Real.sqrt (n : ℝ) ≤ (ngrid : ℝ) * gamma0 := (div_le_iff₀ hgamma0).mp hge
    linarith
  let P : ℕ := ngrid ^ n
  let kConst : ℝ := 2 * (12 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0
  have hkConst : 0 < kConst := by
    have hPpos : 0 < P := pow_pos hngrid1 n
    positivity
  let M : ℕ := Nat.ceil ((2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s))) + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM1
  have hMdecay : kConst * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) < 1 / 2 := by
    have hMgt : (2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s)) < (M : ℝ) := by
      have hle : (2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s)) ≤
          (Nat.ceil ((2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s))) : ℝ) := Nat.le_ceil _
      have hcast : (M : ℝ) =
          (Nat.ceil ((2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s))) : ℝ) + 1 := by
        change ((Nat.ceil _ + 1 : ℕ) : ℝ) = _
        push_cast
        rfl
      linarith
    have hpow : 2 * kConst < (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - s) := by
      calc
        2 * kConst =
            ((2 * kConst) ^ (1 / (((k + 1 : ℕ) : ℝ) - s))) ^ (((k + 1 : ℕ) : ℝ) - s) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hk1s.ne', Real.rpow_one]
        _ < (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - s) :=
          Real.rpow_lt_rpow (by positivity) hMgt hk1s
    have hinv : (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) = ((M : ℝ) ^ (((k + 1 : ℕ) : ℝ) - s))⁻¹ := by
      rw [show s - ((k + 1 : ℕ) : ℝ) = -(((k + 1 : ℕ) : ℝ) - s) by ring, Real.rpow_neg hMpos.le]
    rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)]
    linarith
  set η : ℝ := approxPeriodThreshold n s t
  have hηeq : η = 1 / (8 * (n : ℝ) * (M : ℝ)) := rfl
  set aReal : ℝ := (Measure.hausdorffMeasure s A).toReal
  have haReal_pos : 0 < aReal := ENNReal.toReal_pos hA0 hAfin
  have haReal_eq : Measure.hausdorffMeasure s A = ENNReal.ofReal aReal :=
    (ENNReal.ofReal_toReal hAfin).symm
  -- Step 1: Pass to uniform upper-density subsets A' ⊆ A and H' ⊆ H, and recenter at h₀ ∈ H'.
  obtain ⟨A', R₀, hA'sub, _, hR₀, hA'mass, hA'ub⟩ :=
    exists_uniform_upper_density_subset hs0 A hA hA0 hAfin
  obtain ⟨H', R₁, hH'sub, hH'm, hR₁, hH'mass, hH'ub⟩ :=
    exists_uniform_upper_density_subset ht0 H hH hH0 hHfin
  have hH'0 : Measure.hausdorffMeasure t H' ≠ 0 := by
    intro hz
    rw [hz] at hH'mass
    have hpos : 0 < ENNReal.ofReal (3 / 4) * Measure.hausdorffMeasure t H :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hH0
    exact (lt_of_lt_of_le hpos hH'mass).false
  have hH'fin : Measure.hausdorffMeasure t H' ≠ ⊤ :=
    ne_top_of_le_ne_top hHfin (measure_mono hH'sub)
  obtain ⟨h₀, hh₀H', hh₀dens⟩ :
      ∃ h₀ ∈ H', ENNReal.ofReal ((2 : ℝ) ^ (-t)) ≤ upperHausdorffDensity t H' h₀ := by
    have hae := ae_upperHausdorffDensity_mem_Icc ht0 H' hH'm hH'fin
    have hne : ∀ᵐ x ∂((Measure.hausdorffMeasure t).restrict H'),
        x ∈ H' ∧ ENNReal.ofReal ((2 : ℝ) ^ (-t)) ≤ upperHausdorffDensity t H' x := by
      filter_upwards [ae_restrict_mem hH'm, hae] with x hx1 hx2 using ⟨hx1, hx2.1⟩
    have : NeZero ((Measure.hausdorffMeasure t).restrict H') :=
      ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hH'0⟩
    exact hne.exists
  let H₀ : Set (EuclideanSpace ℝ (Fin n)) := (fun h => h + (-h₀)) '' H'
  have hH₀m : MeasurableSet H₀ := measurableSet_vshift (-h₀) hH'm
  have hH₀_sdiff :
      ∀ u ∈ H₀, Measure.hausdorffMeasure s (A \ ((fun x => x + (-u)) '' A)) ≤
        ENNReal.ofReal (2 * η * aReal) := by
    rintro _ ⟨h, hhH', rfl⟩
    have hh1 : Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) <
        ENNReal.ofReal η * Measure.hausdorffMeasure s A := hHsub (hH'sub hhH')
    have hh0 : Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₀) '' A) A) <
        ENNReal.ofReal η * Measure.hausdorffMeasure s A := hHsub (hH'sub hh₀H')
    change Measure.hausdorffMeasure s (A \ ((fun x => x + (-(h + -h₀))) '' A)) ≤ _
    rw [sdiff_vshift_neg_eq, ← sub_eq_add_neg h h₀]
    calc
      Measure.hausdorffMeasure s (((fun x => x + (h - h₀)) '' A) \ A) ≤
          Measure.hausdorffMeasure s (symmDiff ((fun x => x + (h - h₀)) '' A) A) :=
        measure_mono (fun _ hx => Or.inl hx)
      _ ≤ Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) +
            Measure.hausdorffMeasure s (symmDiff ((fun x => x + h₀) '' A) A) :=
        symmDiff_vshift_sub_le s A h h₀
      _ ≤ ENNReal.ofReal η * Measure.hausdorffMeasure s A +
            ENNReal.ofReal η * Measure.hausdorffMeasure s A := add_le_add hh1.le hh0.le
      _ = ENNReal.ofReal (2 * η * aReal) := by
        have hη0 : 0 ≤ η := by rw [hηeq]; positivity
        rw [haReal_eq, ← ENNReal.ofReal_mul hη0, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring
  have hH₀_ub :
      ∀ u ∈ H₀, ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₁ →
        Measure.hausdorffMeasure t (H₀ ∩ Metric.closedBall u ρ) ≤
          ENNReal.ofReal ((6 : ℝ) ^ t * (2 * ρ) ^ t) := by
    rintro _ ⟨h, hhH', rfl⟩ ρ hρ0 hρ1
    have himg :
        (fun y => y + h₀) '' (H₀ ∩ Metric.closedBall (h + (-h₀)) ρ) ⊆
          H ∩ Metric.closedBall h ρ := by
      rintro _ ⟨y, ⟨⟨h', hh', rfl⟩, hyb⟩, rfl⟩
      refine ⟨hH'sub (by simpa using hh'), ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hyb ⊢
      have heq : h' + -h₀ + h₀ - h = h' + -h₀ - (h + -h₀) := by abel
      rwa [heq]
    rw [← hausdorffMeasure_vshift t h₀ (H₀ ∩ Metric.closedBall (h + (-h₀)) ρ)]
    exact (measure_mono himg).trans (hH'ub h hhH' ρ hρ0 hρ1)
  -- Pick a positive-density scale r < min(R₀ / ((n + 1) M), R₁).
  set rcap : ℝ := min (R₀ / (((n : ℝ) + 1) * (M : ℝ))) R₁
  have hrcap : 0 < rcap := lt_min (by positivity) hR₁
  obtain ⟨r, hr0, hrcap_lt, hr_lo⟩ :
      ∃ r : ℝ, 0 < r ∧ r < rcap ∧
        ENNReal.ofReal ((1 / 2) * r ^ t) ≤
          Measure.hausdorffMeasure t (H₀ ∩ Metric.closedBall 0 r) := by
    have hlt :
        ENNReal.ofReal ((1 / 2) * (2 : ℝ) ^ (-t)) < upperHausdorffDensity t H' h₀ := by
      refine lt_of_lt_of_le ?_ hh₀dens
      have hp : 0 < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos two_pos (-t)
      exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
    rw [Filter.frequently_iff] at hfreq
    have hmem : Ioo 0 rcap ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio rcap, isOpen_Iio, hrcap, fun y hy => ⟨hy.2, hy.1⟩⟩
    obtain ⟨r, ⟨hr0, hrlt⟩, hrbig⟩ := hfreq hmem
    refine ⟨r, hr0, hrlt, ?_⟩
    have hden0 : ENNReal.ofReal ((2 * r) ^ t) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) t)).ne'
    have hdenT : ENNReal.ofReal ((2 * r) ^ t) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hdenT)).mp hrbig
    have himg :
        (fun y => y + (-h₀)) '' (H' ∩ Metric.closedBall h₀ r) =
          H₀ ∩ Metric.closedBall 0 r := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyH', hyb⟩, rfl⟩
        refine ⟨⟨y, hyH', rfl⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hyb
        simpa [sub_eq_add_neg] using hyb
      · rintro ⟨⟨y, hyH', rfl⟩, hzb⟩
        refine ⟨y, ⟨hyH', ?_⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        rw [Metric.mem_closedBall, dist_zero_right] at hzb
        simpa [sub_eq_add_neg] using hzb
    rw [← himg, hausdorffMeasure_vshift]
    refine le_trans ?_ hmul.le
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow two_pos.le hr0.le]
    have hcancel : (2 : ℝ) ^ (-t) * (2 : ℝ) ^ t = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    calc
      1 / 2 * r ^ t = 1 / 2 * ((2 : ℝ) ^ (-t) * (2 : ℝ) ^ t) * r ^ t := by
        rw [hcancel, mul_one]
      _ = 1 / 2 * (2 : ℝ) ^ (-t) * ((2 : ℝ) ^ t * r ^ t) := by ring
  have hrR₀ : ((n : ℝ) + 1) * (M : ℝ) * r ≤ R₀ := by
    have h := hrcap_lt.le.trans (min_le_left _ _)
    have hpos : 0 < ((n : ℝ) + 1) * (M : ℝ) := by positivity
    have hmul := (le_div_iff₀ hpos).mp h
    linarith
  have hrR₁ : r ≤ R₁ := hrcap_lt.le.trans (min_le_right _ _)
  -- Step 2: Construct the Frostman probability measure σ on S = H₀ ∩ closedBall 0 r.
  let S : Set (EuclideanSpace ℝ (Fin n)) := H₀ ∩ Metric.closedBall 0 r
  have hSm : MeasurableSet S := hH₀m.inter Metric.isClosed_closedBall.measurableSet
  have hS0 : Measure.hausdorffMeasure t S ≠ 0 := by
    have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 / 2) * r ^ t) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (lt_of_lt_of_le hpos hr_lo).ne'
  have hSfin : Measure.hausdorffMeasure t S ≠ ⊤ :=
    ne_top_of_le_ne_top (by
      have heq : Measure.hausdorffMeasure t H₀ = Measure.hausdorffMeasure t H' :=
        hausdorffMeasure_vshift t (-h₀) H'
      exact heq.symm ▸ hH'fin) (measure_mono inter_subset_left)
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.hausdorffMeasure t S)⁻¹ • (Measure.hausdorffMeasure t).restrict S
  have hσS : σ S = 1 := by
    simp only [σ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm, inter_self]
    exact ENNReal.inv_mul_cancel hS0 hSfin
  have hσball0 : σ (Metric.closedBall 0 r) = 1 := by
    simp only [σ, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    have heq : Metric.closedBall 0 r ∩ S = S := inter_eq_right.mpr inter_subset_right
    rw [heq]
    exact ENNReal.inv_mul_cancel hS0 hSfin
  have hσfrost :
      ∀ z : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r / 2 →
        σ (Metric.closedBall z ρ) ≤ ENNReal.ofReal (c0 * (ρ / r) ^ t) := by
    intro z ρ hρ0 hρr
    simp only [σ, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    by_cases hne : (Metric.closedBall z ρ ∩ S).Nonempty
    · obtain ⟨u, huz, huS⟩ := hne
      have hsub : Metric.closedBall z ρ ∩ S ⊆ H₀ ∩ Metric.closedBall u (2 * ρ) := by
        intro y ⟨hyz, hyS⟩
        refine ⟨hyS.1, Metric.mem_closedBall.mpr ?_⟩
        calc
          dist y u ≤ dist y z + dist u z := dist_triangle_right y u z
          _ ≤ ρ + ρ := add_le_add (Metric.mem_closedBall.mp hyz) (Metric.mem_closedBall.mp huz)
          _ = 2 * ρ := by ring
      have h2ρR₁ : 2 * ρ ≤ R₁ := by linarith
      have hub := (measure_mono hsub).trans (hH₀_ub u huS.1 (2 * ρ) (by linarith) h2ρR₁)
      have hinv : (Measure.hausdorffMeasure t S)⁻¹ ≤ (ENNReal.ofReal ((1 / 2) * r ^ t))⁻¹ :=
        ENNReal.inv_le_inv.mpr hr_lo
      have hlo_pos : 0 < (1 / 2) * r ^ t := by positivity
      calc
        (Measure.hausdorffMeasure t S)⁻¹ *
            Measure.hausdorffMeasure t (Metric.closedBall z ρ ∩ S) ≤
            (ENNReal.ofReal ((1 / 2) * r ^ t))⁻¹ *
              ENNReal.ofReal ((6 : ℝ) ^ t * (2 * (2 * ρ)) ^ t) := mul_le_mul' hinv hub
        _ = ENNReal.ofReal (c0 * (ρ / r) ^ t) := by
          rw [← ENNReal.ofReal_inv_of_pos hlo_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hlo_pos.le)]
          congr 1
          simp only [c0]
          have h24 : (6 : ℝ) ^ t * (2 * (2 * ρ)) ^ t = (24 : ℝ) ^ t * ρ ^ t := by
            rw [show 2 * (2 * ρ) = 4 * ρ by ring, Real.mul_rpow (by norm_num) hρ0.le,
              ← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num),
              show (6 : ℝ) * 4 = 24 by norm_num]
          have hinv_lo : ((1 / 2) * r ^ t)⁻¹ = 2 * (r ^ t)⁻¹ := by
            rw [mul_inv, one_div, inv_inv]
          rw [h24, hinv_lo, Real.div_rpow hρ0.le hr0.le, div_eq_mul_inv]
          ring
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty, mul_zero]
      exact bot_le
  -- Step 3: Extract a well-separated (k + 1)-simplex and a high-mass small cube Q.
  obtain ⟨v₀, v, hv₀S, hvS, hvsep⟩ :=
    exists_well_separated_simplex hn ht0 hr0 hc0 heps0 heps1 heps_small σ S
      inter_subset_right hσS hσfrost
  let e : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := fun j => v j - v₀
  have henorm : ∀ j : Fin (k + 1), ‖e j‖ ≤ 2 * r := by
    intro j
    have h1 : ‖v j‖ ≤ r := by simpa [Metric.mem_closedBall] using (hvS j).2
    have h2 : ‖v₀‖ ≤ r := by simpa [Metric.mem_closedBall] using hv₀S.2
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨Q, hQm, hQmass, hQdiam⟩ :=
    exists_small_cube_large_measure hr0 ngrid hngrid1 σ hσball0
  have hQ0 : σ Q ≠ 0 := by
    have hpos : (0 : ENNReal) < ((P : ENNReal))⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top P)
    exact (lt_of_lt_of_le hpos hQmass).ne'
  have hQfin : σ Q ≠ ⊤ := by
    have hle : σ Q ≤ 1 := by
      calc
        σ Q ≤ σ univ := measure_mono (subset_univ Q)
        _ = 1 := by
          simp only [σ, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact ENNReal.inv_mul_cancel hS0 hSfin
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  let σQ : Measure (EuclideanSpace ℝ (Fin n)) := (σ Q)⁻¹ • σ.restrict Q
  have hσQprob : IsProbabilityMeasure σQ :=
    ⟨by
      simp only [σQ, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.inv_mul_cancel hQ0 hQfin⟩
  have hQdiam' : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ gamma0 * r / 4 := by
    intro x hx y hy
    calc
      ‖x - y‖ ≤ (2 * Real.sqrt (n : ℝ) / (ngrid : ℝ)) * r := by
        simpa [mul_div_right_comm] using hQdiam x hx y hy
      _ ≤ (gamma0 / 4) * r := mul_le_mul_of_nonneg_right hngrid_diam hr0.le
      _ = gamma0 * r / 4 := by ring
  -- Step 4: Build the M^(k+1) simplex grid points p_a and verify separation, norm, and A-overlap.
  let p : (Fin (k + 1) → Fin M) → EuclideanSpace ℝ (Fin n) := fun a =>
    ((k + 1) * (M - 1) - ∑ j : Fin (k + 1), (a j).val) • v₀ +
      ∑ j : Fin (k + 1), (a j).val • v j
  have hsum_le : ∀ a : Fin (k + 1) → Fin M,
      (∑ j : Fin (k + 1), (a j).val) ≤ (k + 1) * (M - 1) := by
    intro a
    calc
      (∑ j : Fin (k + 1), (a j).val) ≤ ∑ _j : Fin (k + 1), (M - 1) :=
        Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (a j).isLt
      _ = (k + 1) * (M - 1) := by simp
  have hp_eq : ∀ a : Fin (k + 1) → Fin M,
      p a = (((k + 1) * (M - 1) : ℕ) : ℝ) • v₀ +
        ∑ j : Fin (k + 1), ((a j).val : ℝ) • e j := by
    intro a
    have h1 : p a =
        (((k + 1) * (M - 1) - ∑ j : Fin (k + 1), (a j).val : ℕ) : ℝ) • v₀ +
          ∑ j : Fin (k + 1), ((a j).val : ℝ) • v j := by
      simp only [p, Nat.cast_smul_eq_nsmul]
    rw [h1, Nat.cast_sub (hsum_le a), Nat.cast_sum, sub_smul]
    have h2 :
        (∑ j : Fin (k + 1), ((a j).val : ℝ) • e j) =
          (∑ j : Fin (k + 1), ((a j).val : ℝ) • v j) -
            (∑ j : Fin (k + 1), ((a j).val : ℝ)) • v₀ := by
      simp only [e, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [h2]
    abel
  have hp_sep : ∀ a₁ a₂ : Fin (k + 1) → Fin M, a₁ ≠ a₂ → gamma0 * r ≤ ‖p a₁ - p a₂‖ := by
    intro a₁ a₂ hne
    have hex : ∃ i : Fin (k + 1), a₁ i ≠ a₂ i := Function.ne_iff.mp hne
    obtain ⟨i, hi⟩ := hex
    have hdiff :
        p a₁ - p a₂ = ∑ j : Fin (k + 1), (((a₁ j).val : ℝ) - ((a₂ j).val : ℝ)) • e j := by
      rw [hp_eq a₁, hp_eq a₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    have hci : (1 : ℝ) ≤ |((a₁ i).val : ℝ) - ((a₂ i).val : ℝ)| := by
      have hne_int : ((a₁ i).val : ℤ) ≠ ((a₂ i).val : ℤ) := by
        exact_mod_cast Fin.val_ne_of_ne hi
      have h1 : (1 : ℤ) ≤ |((a₁ i).val : ℤ) - ((a₂ i).val : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hne_int)
      exact_mod_cast h1
    rw [hdiff]
    calc
      gamma0 * r = gamma0 * r * 1 := (mul_one _).symm
      _ ≤ gamma0 * r * |((a₁ i).val : ℝ) - ((a₂ i).val : ℝ)| :=
        mul_le_mul_of_nonneg_left hci (by positivity)
      _ ≤ ‖∑ j : Fin (k + 1), (((a₁ j).val : ℝ) - ((a₂ j).val : ℝ)) • e j‖ :=
        norm_sum_simplex_ge hr0 heps0 e henorm hvsep
          (fun j => ((a₁ j).val : ℝ) - ((a₂ j).val : ℝ)) i
  have hcount_le : (k + 1) * (M - 1) + 1 ≤ n * M := by
    calc
      (k + 1) * (M - 1) + 1 ≤ n * (M - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (M - 1) hk1n) 1
      _ ≤ n * (M - 1) + n := Nat.add_le_add_left hn _
      _ = n * M := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hM1]
  have hw_norm : ∀ (a : Fin (k + 1) → Fin M), ∀ h ∈ S, ‖p a + h‖ ≤ (n : ℝ) * (M : ℝ) * r := by
    intro a h hhS
    have hv₀n : ‖v₀‖ ≤ r := by simpa [Metric.mem_closedBall] using hv₀S.2
    have hhn : ‖h‖ ≤ r := by simpa [Metric.mem_closedBall] using hhS.2
    have hpn : ‖p a‖ ≤ (((k + 1) * (M - 1) : ℕ) : ℝ) * r := by
      calc
        ‖p a‖ ≤ ‖((k + 1) * (M - 1) - ∑ j, (a j).val) • v₀‖ +
            ∑ j : Fin (k + 1), ‖(a j).val • v j‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ (((k + 1) * (M - 1) - ∑ j, (a j).val : ℕ) : ℝ) * r +
            ∑ j : Fin (k + 1), ((a j).val : ℝ) * r := by
          refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
          · exact norm_nsmul_le.trans
              (mul_le_mul_of_nonneg_left hv₀n (Nat.cast_nonneg _))
          · exact norm_nsmul_le.trans
              (mul_le_mul_of_nonneg_left
                (by simpa [Metric.mem_closedBall] using (hvS j).2) (Nat.cast_nonneg _))
        _ = (((k + 1) * (M - 1) : ℕ) : ℝ) * r := by
          rw [← Finset.sum_mul, ← add_mul, ← Nat.cast_sum, Nat.cast_sub (hsum_le a), sub_add_cancel]
    have hcast_le : (((k + 1) * (M - 1) : ℕ) : ℝ) + 1 ≤ (n : ℝ) * (M : ℝ) := by
      exact_mod_cast hcount_le
    calc
      ‖p a + h‖ ≤ ‖p a‖ + ‖h‖ := norm_add_le _ _
      _ ≤ ((((k + 1) * (M - 1) : ℕ) : ℝ) + 1) * r := by linarith
      _ ≤ ((n : ℝ) * (M : ℝ)) * r := mul_le_mul_of_nonneg_right hcast_le hr0.le
      _ = (n : ℝ) * (M : ℝ) * r := rfl
  have hw_overlap :
      ∀ (a : Fin (k + 1) → Fin M), ∀ h ∈ S,
        ENNReal.ofReal ((1 / 2) * aReal) ≤
          Measure.hausdorffMeasure s (A' ∩ ((fun x => x + (-(p a + h))) '' A)) := by
    intro a h hhS
    set c : ENNReal := ENNReal.ofReal (2 * η * aReal)
    have hpa :
        Measure.hausdorffMeasure s (A \ ((fun x => x + (-p a)) '' A)) ≤
          (((k + 1) * (M - 1) : ℕ) : ENNReal) * c := by
      set m₀ : ℕ := (k + 1) * (M - 1) - ∑ j, (a j).val
      have h1 : Measure.hausdorffMeasure s (A \ ((fun x => x + (-(m₀ • v₀))) '' A)) ≤
          (m₀ : ENNReal) * c :=
        (sdiff_vshift_neg_nsmul_le s A v₀ m₀).trans
          (mul_le_mul_of_nonneg_left (hH₀_sdiff v₀ hv₀S.1) bot_le)
      have h2 :
          Measure.hausdorffMeasure s
              (A \ ((fun x => x + (-∑ j : Fin (k + 1), (a j).val • v j)) '' A)) ≤
            ((∑ j : Fin (k + 1), (a j).val : ℕ) : ENNReal) * c := by
        have hstep :
            ∀ J : Finset (Fin (k + 1)),
              Measure.hausdorffMeasure s
                  (A \ ((fun x => x + (-∑ j ∈ J, (a j).val • v j)) '' A)) ≤
                ((∑ j ∈ J, (a j).val : ℕ) : ENNReal) * c := by
          intro J
          refine Finset.cons_induction ?_ ?_ J
          · simp
          · intro j J' hj ih
            rw [Finset.sum_cons, Finset.sum_cons, Nat.cast_add, add_mul]
            refine (sdiff_vshift_neg_add_le s A _ _).trans (add_le_add ?_ ih)
            exact (sdiff_vshift_neg_nsmul_le s A (v j) (a j).val).trans
              (mul_le_mul_of_nonneg_left (hH₀_sdiff (v j) (hvS j).1) bot_le)
        exact hstep Finset.univ
      calc
        Measure.hausdorffMeasure s (A \ ((fun x => x + (-p a)) '' A)) ≤
            (m₀ : ENNReal) * c + ((∑ j, (a j).val : ℕ) : ENNReal) * c :=
          (sdiff_vshift_neg_add_le s A _ _).trans (add_le_add h1 h2)
        _ = (((k + 1) * (M - 1) : ℕ) : ENNReal) * c := by
          rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (hsum_le a)]
    have hbad :
        Measure.hausdorffMeasure s (A \ ((fun x => x + (-(p a + h))) '' A)) ≤
          ENNReal.ofReal ((1 / 4) * aReal) := by
      have hη0 : 0 ≤ η := by rw [hηeq]; positivity
      calc
        Measure.hausdorffMeasure s (A \ ((fun x => x + (-(p a + h))) '' A)) ≤
            (((k + 1) * (M - 1) : ℕ) : ENNReal) * c + 1 * c := by
          rw [one_mul]
          exact (sdiff_vshift_neg_add_le s A (p a) h).trans
            (add_le_add hpa (hH₀_sdiff h hhS.1))
        _ = (((k + 1) * (M - 1) + 1 : ℕ) : ENNReal) * c := by
          rw [← add_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ((n * M : ℕ) : ENNReal) * c :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount_le) bot_le
        _ = ENNReal.ofReal ((1 / 4) * aReal) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          rw [Nat.cast_mul, hηeq]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hm0' : (M : ℝ) ≠ 0 := hMpos.ne'
          field_simp
          ring
    have hcovA' :
        A' ⊆ (A' ∩ ((fun x => x + (-(p a + h))) '' A)) ∪
          (A \ ((fun x => x + (-(p a + h))) '' A)) := fun x hx => by
      by_cases hxw : x ∈ (fun y => y + (-(p a + h))) '' A
      · exact Or.inl ⟨hx, hxw⟩
      · exact Or.inr ⟨hA'sub hx, hxw⟩
    have h34 : ENNReal.ofReal ((3 / 4) * aReal) ≤
        Measure.hausdorffMeasure s (A' ∩ ((fun x => x + (-(p a + h))) '' A)) +
          ENNReal.ofReal ((1 / 4) * aReal) := by
      calc
        ENNReal.ofReal ((3 / 4) * aReal) =
            ENNReal.ofReal (3 / 4) * Measure.hausdorffMeasure s A := by
          rw [haReal_eq, ENNReal.ofReal_mul (by norm_num)]
        _ ≤ Measure.hausdorffMeasure s A' := hA'mass
        _ ≤ Measure.hausdorffMeasure s (A' ∩ ((fun x => x + (-(p a + h))) '' A)) +
              Measure.hausdorffMeasure s (A \ ((fun x => x + (-(p a + h))) '' A)) :=
          (measure_mono hcovA').trans (measure_union_le _ _)
        _ ≤ Measure.hausdorffMeasure s (A' ∩ ((fun x => x + (-(p a + h))) '' A)) +
              ENNReal.ofReal ((1 / 4) * aReal) := add_le_add le_rfl hbad
    have hsplit34 :
        ENNReal.ofReal ((3 / 4) * aReal) =
          ENNReal.ofReal ((1 / 2) * aReal) + ENNReal.ofReal ((1 / 4) * aReal) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [hsplit34] at h34
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h34
  -- Step 5: Choose a fine cover of A' at scale ρmax = gamma0 * r / 8 and apply Tonelli.
  set ρmax : ℝ := gamma0 * r / 8
  have hρmax : 0 < ρmax := by positivity
  have hA'lt : Measure.hausdorffMeasure s A' < ENNReal.ofReal ((3 / 2) * aReal) := by
    calc
      Measure.hausdorffMeasure s A' ≤ Measure.hausdorffMeasure s A := measure_mono hA'sub
      _ = ENNReal.ofReal aReal := haReal_eq
      _ < ENNReal.ofReal ((3 / 2) * aReal) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hinf_lt :
      (⨅ (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A' ⊆ ⋃ j, U j)
        (_ : ∀ j, Metric.ediam (U j) ≤ ENNReal.ofReal ρmax),
        ∑' j, Metric.ediam (U j) ^ s) < ENNReal.ofReal ((3 / 2) * aReal) := by
    refine lt_of_le_of_lt ?_ hA'lt
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup_of_le (ENNReal.ofReal ρmax)
      (le_iSup_of_le (ENNReal.ofReal_pos.mpr hρmax) ?_)
    refine le_iInf fun U => le_iInf fun h1 => le_iInf fun h2 => ?_
    refine (iInf₂_le U h1).trans (iInf_le_of_le h2 (ENNReal.tsum_le_tsum fun j => ?_))
    by_cases hne : (U j).Nonempty
    · simp [hne, Metric.ediam]
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp [ENNReal.zero_rpow_of_pos hs0]
  simp only [iInf_lt_iff] at hinf_lt
  obtain ⟨U, hUcov, hUdiam, hUsum⟩ := hinf_lt
  let d : ℕ → ℝ := fun j => (Metric.ediam (U j)).toReal
  let ρ : ℕ → ℝ := fun j =>
    max (d j) (min ρmax ((1 / 2) * (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s)))
  have hd_le : ∀ j, d j ≤ ρmax := fun j => by
    have hdT : Metric.ediam (U j) ≠ ⊤ :=
      lt_top_iff_ne_top.mp (lt_of_le_of_lt (hUdiam j) ENNReal.ofReal_lt_top)
    exact (ENNReal.toReal_le_of_le_ofReal hρmax.le (hUdiam j))
  have hρ_pos : ∀ j, 0 < ρ j := fun j =>
    lt_of_lt_of_le (lt_min hρmax (by positivity)) (le_max_right _ _)
  have hρ_le : ∀ j, ρ j ≤ ρmax := fun j => max_le (hd_le j) (min_le_left _ _)
  have hρ_sum :
      (∑' j : ℕ, ENNReal.ofReal ((2 * ρ j) ^ s)) ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ s * aReal) := by
    have hpt :
        ∀ j : ℕ, ENNReal.ofReal ((2 * ρ j) ^ s) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) * Metric.ediam (U j) ^ s +
            ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 2)) * aReal) := by
      intro j
      rcases max_choice (d j)
          (min ρmax ((1 / 2) * (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s))) with h1 | h2
      · refine le_trans ?_ le_self_add
        have hρeq : ρ j = d j := h1
        rw [hρeq]
        have hdT : Metric.ediam (U j) ≠ ⊤ :=
          lt_top_iff_ne_top.mp (lt_of_le_of_lt (hUdiam j) ENNReal.ofReal_lt_top)
        rw [Real.mul_rpow two_pos.le ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le s)]
        refine mul_le_mul_right ?_ _
        by_cases hd0 : Metric.ediam (U j) = 0
        · rw [show (Metric.ediam (U j)).toReal = 0 by simp [hd0], hd0,
            ENNReal.zero_rpow_of_pos hs0, Real.zero_rpow hs0.ne', ENNReal.ofReal_zero]
        · rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hd0 hdT),
            ENNReal.ofReal_toReal hdT]
      · refine le_trans ?_ le_add_self
        have hρeq : ρ j = min ρmax ((1 / 2) * (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s)) := h2
        rw [hρeq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle :
            2 * min ρmax ((1 / 2) * (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s)) ≤
              (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s) := by
          have hm := min_le_right ρmax ((1 / 2) * (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s))
          linarith
        calc
          (2 * min ρmax ((1 / 2) * (((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s))) ^ s ≤
              ((((1 / 2 : ℝ) ^ (j + 2)) * aReal) ^ (1 / s)) ^ s :=
            Real.rpow_le_rpow (by positivity) hle hs0.le
          _ = ((1 / 2 : ℝ) ^ (j + 2)) * aReal := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
    have hgeom :
        (∑' j : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 2)) * aReal)) =
          ENNReal.ofReal ((1 / 2) * aReal) := by
      have hrw :
          ∀ j : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 2)) * aReal) =
            (ENNReal.ofReal ((1 / 4) * aReal)) * ((1 / 2 : ENNReal) ^ j) := by
        intro j
        rw [pow_add]
        have hsplit : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ 2 * aReal =
            ((1 / 4) * aReal) * ((1 / 2 : ℝ) ^ j) := by ring
        rw [hsplit, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [hhalf_eq]
      simp_rw [hrw, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ENNReal) - 1 / 2 = 1 / 2 := ENNReal.sub_half ENNReal.one_ne_top
      have hinv2 : ((1 / 2 : ENNReal))⁻¹ = 2 := by
        rw [one_div, inv_inv]
      rw [hsub, hinv2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc
      (∑' j : ℕ, ENNReal.ofReal ((2 * ρ j) ^ s)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) * (∑' j, Metric.ediam (U j) ^ s) +
            ∑' j : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ (j + 2)) * aReal) := by
        refine (ENNReal.tsum_le_tsum hpt).trans ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal ((3 / 2) * aReal) +
            ENNReal.ofReal ((1 / 2) * aReal) := by
        rw [hgeom]
        exact add_le_add (mul_le_mul_of_nonneg_left hUsum.le bot_le) le_rfl
      _ = ENNReal.ofReal (((3 / 2) * (2 : ℝ) ^ s + 1 / 2) * aReal) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le s),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ s * aReal) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ haReal_pos.le)
        have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs0.le
        linarith
  -- Single-ball upper bound averaged over the M^(k+1) simplex grid and σQ.
  let cBall : ℝ :=
    (6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ))
  have hσS_compl : σ Sᶜ = 0 := by
    simp only [σ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hSm.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hsingle :
      ∀ (x : EuclideanSpace ℝ (Fin n)), x ∈ A' →
        ∀ (ρ₀ : ℝ), 0 < ρ₀ → ρ₀ ≤ ρmax →
          (∑ a : Fin (k + 1) → Fin M,
            ∫⁻ h,
              Measure.hausdorffMeasure s
                (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall x ρ₀) ∂σQ) ≤
          ((M ^ (k + 1) : ℕ) : ENNReal) * ENNReal.ofReal (cBall * (2 * ρ₀) ^ s) :=
    fun x hxA' ρ₀ hρ0 hρle =>
      single_ball_grid_average_le hs0 hst hr0 hc0 hgamma0 (hgamma_le.trans heps1) hM1 hrR₀ hSm
        hA'ub hσS_compl hσfrost hQmass hQdiam' σQ rfl p hp_sep hw_norm hxA' hρ0 hρle
  -- Step 6: Sum over all cover pieces j : ℕ and compare lower and upper bounds.
  have hterm_j :
      ∀ j : ℕ,
        ∃ f_j : (Fin (k + 1) → Fin M) → EuclideanSpace ℝ (Fin n) → ENNReal,
          (∀ a, Measurable (f_j a)) ∧
          (∀ a h, Measure.hausdorffMeasure s
              (A' ∩ ((fun y => y + (-(p a + h))) '' A) ∩ U j) ≤ f_j a h) ∧
          (∑ a : Fin (k + 1) → Fin M, ∫⁻ h, f_j a h ∂σQ) ≤
            ((M ^ (k + 1) : ℕ) : ENNReal) * ENNReal.ofReal (cBall * (2 * ρ j) ^ s) := by
    intro j
    by_cases hne : (A' ∩ U j).Nonempty
    · obtain ⟨xj, hxjA', hxjU⟩ := hne
      refine ⟨fun a h =>
        Measure.hausdorffMeasure s
          (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall xj (ρ j)),
        ?_, ?_, hsingle xj hxjA' (ρ j) (hρ_pos j) (hρ_le j)⟩
      · intro a
        have heq :
            (fun h => Measure.hausdorffMeasure s
              (((fun y => y + (-(p a + h))) '' A) ∩ Metric.closedBall xj (ρ j))) =
            fun h => Measure.hausdorffMeasure s
              (A ∩ Metric.closedBall (xj + p a + h) (ρ j)) := by
          ext h
          refine (hausdorffMeasure_vshift s (p a + h) _).symm.trans ?_
          congr 1
          ext z
          simp only [vshift_eq_preimage, mem_inter_iff, mem_preimage, Metric.mem_closedBall,
            dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
          have h2 : z - (p a + h) - xj = z - (xj + p a + h) := by abel
          rw [h2]
        dsimp only
        rw [heq]
        exact (measurable_measure_inter_closedBall s hA hAfin (ρ j)).comp
          (measurable_const.add measurable_id)
      · intro a h
        refine measure_mono fun y ⟨⟨hyA', hyw⟩, hyU⟩ => ⟨hyw, Metric.mem_closedBall.mpr ?_⟩
        have hdT : Metric.ediam (U j) ≠ ⊤ :=
          lt_top_iff_ne_top.mp (lt_of_le_of_lt (hUdiam j) ENNReal.ofReal_lt_top)
        rw [dist_edist]
        exact (ENNReal.toReal_mono hdT (Metric.edist_le_ediam_of_mem hyU hxjU)).trans
          (le_max_left _ _)
    · have hempty : A' ∩ U j = ∅ := not_nonempty_iff_eq_empty.mp hne
      refine ⟨fun _ _ => 0, fun _ => measurable_const, fun a h => ?_, by simp⟩
      have he : A' ∩ ((fun y => y + (-(p a + h))) '' A) ∩ U j = ∅ :=
        subset_empty_iff.mp (fun y ⟨⟨hyA', _⟩, hyU⟩ => hempty.subset ⟨hyA', hyU⟩)
      rw [he, measure_empty]
  choose f hfmeas hfle hfsum using hterm_j
  have hae_S : ∀ᵐ h ∂σQ, h ∈ S := by
    rw [ae_iff]
    change σQ Sᶜ = 0
    rw [show σQ = (σ Q)⁻¹ • σ.restrict Q from rfl, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hSm.compl,
      measure_mono_null inter_subset_left hσS_compl, mul_zero]
  have hlower :
      ((M ^ (k + 1) : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2) * aReal) ≤
        ∑' j : ℕ, ∑ a : Fin (k + 1) → Fin M, ∫⁻ h, f j a h ∂σQ := by
    have hone :
        ∀ a : Fin (k + 1) → Fin M,
          ENNReal.ofReal ((1 / 2) * aReal) ≤ ∑' j : ℕ, ∫⁻ h, f j a h ∂σQ := by
      intro a
      rw [← lintegral_tsum fun j => (hfmeas j a).aemeasurable]
      calc
        ENNReal.ofReal ((1 / 2) * aReal) =
            ∫⁻ _h, ENNReal.ofReal ((1 / 2) * aReal) ∂σQ := by simp
        _ ≤ ∫⁻ h, ∑' j : ℕ, f j a h ∂σQ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_S] with h hhS
          have hcov_w :
              A' ∩ ((fun y => y + (-(p a + h))) '' A) =
                ⋃ j : ℕ, A' ∩ ((fun y => y + (-(p a + h))) '' A) ∩ U j := by
            rw [← inter_iUnion,
              inter_eq_left.mpr (inter_subset_left.trans hUcov)]
          calc
            ENNReal.ofReal ((1 / 2) * aReal) ≤
                Measure.hausdorffMeasure s (A' ∩ ((fun y => y + (-(p a + h))) '' A)) :=
              hw_overlap a h hhS
            _ ≤ ∑' j : ℕ,
                  Measure.hausdorffMeasure s
                    (A' ∩ ((fun y => y + (-(p a + h))) '' A) ∩ U j) := by
              conv_lhs => rw [hcov_w]
              exact measure_iUnion_le _
            _ ≤ ∑' j : ℕ, f j a h := ENNReal.tsum_le_tsum fun j => hfle j a h
    calc
      ((M ^ (k + 1) : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2) * aReal) =
          ∑ _a : Fin (k + 1) → Fin M, ENNReal.ofReal ((1 / 2) * aReal) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ a : Fin (k + 1) → Fin M, ∑' j : ℕ, ∫⁻ h, f j a h ∂σQ :=
        Finset.sum_le_sum fun a _ => hone a
      _ = ∑' j : ℕ, ∑ a : Fin (k + 1) → Fin M, ∫⁻ h, f j a h ∂σQ :=
        by
          rw [← tsum_fintype (L := SummationFilter.unconditional _),
            ENNReal.tsum_comm]
          exact tsum_congr fun _ => tsum_fintype (L := SummationFilter.unconditional _) _
  have hupper :
      (∑' j : ℕ, ∑ a : Fin (k + 1) → Fin M, ∫⁻ h, f j a h ∂σQ) ≤
        ((M ^ (k + 1) : ℕ) : ENNReal) *
          ENNReal.ofReal (kConst * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * aReal) := by
    have hcBall0 : 0 ≤ cBall := by
      have : 0 ≤ (P : ℝ) := Nat.cast_nonneg P
      positivity
    calc
      (∑' j : ℕ, ∑ a : Fin (k + 1) → Fin M, ∫⁻ h, f j a h ∂σQ) ≤
          ∑' j : ℕ, ((M ^ (k + 1) : ℕ) : ENNReal) * ENNReal.ofReal (cBall * (2 * ρ j) ^ s) :=
        ENNReal.tsum_le_tsum hfsum
      _ = ((M ^ (k + 1) : ℕ) : ENNReal) *
            (ENNReal.ofReal cBall * ∑' j : ℕ, ENNReal.ofReal ((2 * ρ j) ^ s)) := by
        simp_rw [ENNReal.ofReal_mul hcBall0, ENNReal.tsum_mul_left]
      _ ≤ ((M ^ (k + 1) : ℕ) : ENNReal) *
            (ENNReal.ofReal cBall * ENNReal.ofReal (2 * (2 : ℝ) ^ s * aReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_right hρ_sum _) bot_le
      _ = ((M ^ (k + 1) : ℕ) : ENNReal) *
            ENNReal.ofReal (kConst * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * aReal) := by
        congr 1
        rw [← ENNReal.ofReal_mul hcBall0]
        congr 1
        simp only [cBall, kConst]
        have h12 : (6 : ℝ) ^ s * (2 : ℝ) ^ s = (12 : ℝ) ^ s := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        calc
          (6 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 *
              (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * (2 * (2 : ℝ) ^ s * aReal) =
              2 * ((6 : ℝ) ^ s * (2 : ℝ) ^ s) * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 *
                (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * aReal := by ring
          _ = 2 * (12 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * (P : ℝ) * c0 *
                (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * aReal := by rw [h12]
  have hcomb := hlower.trans hupper
  have hMk0 : ((M ^ (k + 1) : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast (pow_pos hM1 (k + 1)).ne'
  have hMkT : ((M ^ (k + 1) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hofReal_le := (ENNReal.mul_le_mul_iff_right hMk0 hMkT).mp hcomb
  have hreal_le :
      (1 / 2) * aReal ≤ kConst * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * aReal :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le
  have hstrict :
      kConst * (M : ℝ) ^ (s - ((k + 1 : ℕ) : ℝ)) * aReal < (1 / 2) * aReal :=
    mul_lt_mul_of_pos_right hMdecay haReal_pos
  linarith

private lemma measurableSet_approxPeriodSet {n : ℕ} (s η : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hAfin : Measure.hausdorffMeasure s A ≠ ⊤) :
    MeasurableSet (approxPeriodSet s η A) := by
  let μA : Measure (EuclideanSpace ℝ (Fin n)) := (Measure.hausdorffMeasure s).restrict A
  have : IsFiniteMeasure μA :=
    ⟨by simpa [μA, Measure.restrict_apply MeasurableSet.univ] using hAfin.lt_top⟩
  have hfn :
      (fun h : EuclideanSpace ℝ (Fin n) =>
        Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A)) =
      fun h : EuclideanSpace ℝ (Fin n) =>
        (∫⁻ x, {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.2 + p.1 ∉ A}.indicator (fun _ => (1 : ENNReal)) (h, x) ∂μA) +
        (∫⁻ x, {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.2 - p.1 ∉ A}.indicator (fun _ => (1 : ENNReal)) (h, x) ∂μA) := by
    ext h
    rw [Set.symmDiff_def, measure_union disjoint_sdiff_sdiff (hA.diff (measurableSet_vshift h hA))]
    congr 1
    · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x + h ∉ A} :=
        ((measurable_id.add measurable_const) hA).compl
      have himg :
          (fun x => x + h) '' ({x : EuclideanSpace ℝ (Fin n) | x + h ∉ A} ∩ A) =
            ((fun x => x + h) '' A) \ A := by
        ext z
        constructor
        · rintro ⟨x, ⟨hxnot, hxA⟩, rfl⟩
          exact ⟨⟨x, hxA, rfl⟩, hxnot⟩
        · rintro ⟨⟨x, hxA, rfl⟩, hxnot⟩
          exact ⟨x, ⟨hxnot, hxA⟩, rfl⟩
      have hsl :
          (fun x => {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            p.2 + p.1 ∉ A}.indicator (fun _ => (1 : ENNReal)) (h, x)) =
          {x | x + h ∉ A}.indicator (fun _ => (1 : ENNReal)) := by
        ext x; by_cases hx : x + h ∈ A <;> simp [hx]
      rw [hsl, lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm,
        ← himg, hausdorffMeasure_vshift]
    · have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x - h ∉ A} :=
        ((measurable_id.sub measurable_const) hA).compl
      have hsl :
          (fun x => {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            p.2 - p.1 ∉ A}.indicator (fun _ => (1 : ENNReal)) (h, x)) =
          {x | x - h ∉ A}.indicator (fun _ => (1 : ENNReal)) := by
        ext x; by_cases hx : x - h ∈ A <;> simp [hx]
      rw [hsl, lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm,
        vshift_eq_preimage]
      congr 1
      ext x
      exact and_comm
  have hm1 : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.2 + p.1 ∉ A} :=
    ((measurable_snd.add measurable_fst) hA).compl
  have hm2 : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.2 - p.1 ∉ A} :=
    ((measurable_snd.sub measurable_fst) hA).compl
  have hmeas :
      Measurable fun h : EuclideanSpace ℝ (Fin n) =>
        Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) := by
    rw [hfn]
    exact ((measurable_const.indicator hm1).lintegral_prod_right').add
      ((measurable_const.indicator hm2).lintegral_prod_right')
  exact measurableSet_lt hmeas measurable_const

/-- Quantitative approximate-period rigidity for non-integer Hausdorff dimension: for every
`n ≥ 1`, every non-integer `s ∈ (0, n)`, every `t ≥ s`, and every measurable set `A ⊆ ℝ^n` with
`0 < H^s(A) < ∞`, every subset `H ⊆ approxPeriodSet s (approxPeriodThreshold n s t) A` of
`σ`-finite `t`-dimensional Hausdorff measure (without assuming measurability of `H`) satisfies
`H^t(H) = 0`. -/
theorem approx_period_hausdorff_zero {n : ℕ} {s t : ℝ} (hn : 1 ≤ n)
    (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hsint : ∀ z : ℤ, s ≠ (z : ℝ)) (hst : s ≤ t)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hA0 : Measure.hausdorffMeasure s A ≠ 0) (hAfin : Measure.hausdorffMeasure s A ≠ ⊤)
    (H : Set (EuclideanSpace ℝ (Fin n))) (hHσ : IsSigmaFiniteHausdorff t H)
    (hHsub : H ⊆ approxPeriodSet s (approxPeriodThreshold n s t) A) :
    Measure.hausdorffMeasure t H = 0 := by
  obtain ⟨F, hFcov, hFfin⟩ := hHσ
  set Pset : Set (EuclideanSpace ℝ (Fin n)) :=
    approxPeriodSet s (approxPeriodThreshold n s t) A
  have hPm : MeasurableSet Pset := measurableSet_approxPeriodSet s _ hA hAfin
  have hcov : H ⊆ ⋃ i : ℕ, toMeasurable (Measure.hausdorffMeasure t) (F i) ∩ Pset := by
    intro h hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFcov hh)
    exact mem_iUnion.mpr ⟨i, subset_toMeasurable _ _ hi, hHsub hh⟩
  refine measure_mono_null hcov (measure_iUnion_null fun i => ?_)
  let Hi : Set (EuclideanSpace ℝ (Fin n)) :=
    toMeasurable (Measure.hausdorffMeasure t) (F i) ∩ Pset
  have hHim : MeasurableSet Hi := (measurableSet_toMeasurable _ _).inter hPm
  have hHifin : Measure.hausdorffMeasure t Hi ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [measure_toMeasurable]
    exact hFfin i
  exact approx_period_hausdorff_zero_finite hn hs0 hsn hsint hst A hA hA0 hAfin
    Hi hHim hHifin inter_subset_right

/-- Exact translation-symmetry rigidity: for every `n : ℕ`, every non-integer `s : ℝ`, every
`t ≥ s`, and every measurable set `A ⊆ ℝ^n` with `0 < H^s(A) < ∞`, every `σ`-finite-`H^t` subset
of `exactSymmetrySet s A = {h : H^s((A + h) Δ A) = 0}` has `H^t`-measure `0`. -/
theorem exact_symmetry_hausdorff_zero {n : ℕ} {s t : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ)) (hst : s ≤ t)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (hA0 : Measure.hausdorffMeasure s A ≠ 0) (hAfin : Measure.hausdorffMeasure s A ≠ ⊤)
    (H : Set (EuclideanSpace ℝ (Fin n))) (hHσ : IsSigmaFiniteHausdorff t H)
    (hHsub : H ⊆ exactSymmetrySet s A) :
    Measure.hausdorffMeasure t H = 0 := by
  have hs0 : 0 < s := by
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · rcases hausdorffMeasure_eq_zero_or_top_of_neg hneg A with h0 | htop
      · exact absurd h0 hA0
      · exact absurd htop hAfin
    · exact absurd (Int.cast_zero.symm) (hsint 0)
    · exact hpos
  have hsn : s < (n : ℝ) := by
    rcases lt_trichotomy s (n : ℝ) with hlt | rfl | hgt
    · exact hlt
    · exact absurd (by exact_mod_cast rfl : (n : ℝ) = ((n : ℤ) : ℝ)) (hsint (n : ℤ))
    · exfalso
      exact hA0 (measure_mono_null (subset_univ A) (hausdorffMeasure_univ_eq_zero_of_gt_dim hgt))
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := lt_trans hs0 hsn
    exact_mod_cast (show 0 < n by exact_mod_cast this)
  have hηpos : 0 < approxPeriodThreshold n s t :=
    (approxPeriodThreshold_mem_Ioo hn s t).1
  refine approx_period_hausdorff_zero hn hs0 hsn hsint hst A hA hA0 hAfin H hHσ fun h hh => ?_
  have h0 : Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) = 0 := hHsub hh
  change Measure.hausdorffMeasure s (symmDiff ((fun x => x + h) '' A) A) < _
  rw [h0]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hηpos).ne' hA0

/-! ### Section 4: Double-`L^1`-separability transfer and resolution of MathOverflow 516828 -/

/-- Measurable finite-measure asymmetric triple theorem proved via double-`L^1`-separability
concentration and `approx_period_hausdorff_zero`. -/
private lemma finite_measurable_sumset_measure_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hE₃ : MeasurableSet E₃)
    (hfin₁ : Measure.hausdorffMeasure s E₁ ≠ ⊤)
    (hfin₂ : Measure.hausdorffMeasure s E₂ ≠ ⊤)
    (hfin₃ : Measure.hausdorffMeasure s E₃ ≠ ⊤) :
    (((Measure.hausdorffMeasure s).restrict E₁).prod
      ((Measure.hausdorffMeasure s).restrict E₂))
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} = 0 := by
  by_cases hE₁0 : Measure.hausdorffMeasure s E₁ = 0
  · have hzero : (Measure.hausdorffMeasure s).restrict E₁ = 0 :=
      Measure.restrict_eq_zero.mpr hE₁0
    simp [hzero]
  by_cases hE₂0 : Measure.hausdorffMeasure s E₂ = 0
  · have hzero : (Measure.hausdorffMeasure s).restrict E₂ = 0 :=
      Measure.restrict_eq_zero.mpr hE₂0
    simp [hzero]
  by_cases hE₃0 : Measure.hausdorffMeasure s E₃ = 0
  · let μ₁ := (Measure.hausdorffMeasure s).restrict E₁
    let μ₂ := (Measure.hausdorffMeasure s).restrict E₂
    have : IsFiniteMeasure μ₁ :=
      ⟨by simpa [μ₁, Measure.restrict_apply MeasurableSet.univ] using hfin₁.lt_top⟩
    have : IsFiniteMeasure μ₂ :=
      ⟨by simpa [μ₂, Measure.restrict_apply MeasurableSet.univ] using hfin₂.lt_top⟩
    have hSm : MeasurableSet
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} :=
      (measurable_fst.add measurable_snd) hE₃
    rw [Measure.prod_apply hSm]
    have h0fn :
        (fun x => μ₂ (Prod.mk x ⁻¹' {p | p.1 + p.2 ∈ E₃})) = fun _ => (0 : ENNReal) := by
      ext x
      have hsub_x : Prod.mk x ⁻¹' {p | p.1 + p.2 ∈ E₃} ⊆ (fun y => y + (-x)) '' E₃ :=
        fun y hy => ⟨x + y, hy, by simp [add_comm x y]⟩
      refine le_antisymm ?_ bot_le
      calc
        μ₂ (Prod.mk x ⁻¹' {p | p.1 + p.2 ∈ E₃}) ≤
            Measure.hausdorffMeasure s ((fun y => y + (-x)) '' E₃) :=
          (measure_mono hsub_x).trans (Measure.restrict_le_self _)
        _ = Measure.hausdorffMeasure s E₃ := hausdorffMeasure_vshift s (-x) E₃
        _ = 0 := hE₃0
    rw [h0fn, lintegral_zero]
  -- All three sets have positive finite H^s-measure, forcing n ≥ 1 and 0 < s < n.
  have hs0 : 0 < s := by
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · rcases hausdorffMeasure_eq_zero_or_top_of_neg hneg E₁ with h0 | htop
      · exact absurd h0 hE₁0
      · exact absurd htop hfin₁
    · exact absurd Int.cast_zero.symm (hsint 0)
    · exact hpos
  have hsn : s < (n : ℝ) := by
    rcases lt_trichotomy s (n : ℝ) with hlt | rfl | hgt
    · exact hlt
    · exact absurd (by exact_mod_cast rfl : (n : ℝ) = ((n : ℤ) : ℝ)) (hsint (n : ℤ))
    · exfalso
      exact hE₁0 (measure_mono_null (subset_univ E₁) (hausdorffMeasure_univ_eq_zero_of_gt_dim hgt))
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := lt_trans hs0 hsn
    exact_mod_cast (show 0 < n by exact_mod_cast this)
  by_contra hprod_ne
  let μ₁ := (Measure.hausdorffMeasure s).restrict E₁
  let μ₂ := (Measure.hausdorffMeasure s).restrict E₂
  let μ₃ := (Measure.hausdorffMeasure s).restrict E₃
  have : IsFiniteMeasure μ₁ :=
    ⟨by simpa [μ₁, Measure.restrict_apply MeasurableSet.univ] using hfin₁.lt_top⟩
  have : IsFiniteMeasure μ₂ :=
    ⟨by simpa [μ₂, Measure.restrict_apply MeasurableSet.univ] using hfin₂.lt_top⟩
  have : IsFiniteMeasure μ₃ :=
    ⟨by simpa [μ₃, Measure.restrict_apply MeasurableSet.univ] using hfin₃.lt_top⟩
  let Ssum : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 + p.2 ∈ E₃}
  have hSm : MeasurableSet Ssum := (measurable_fst.add measurable_snd) hE₃
  -- Slice representation: (μ₁ × μ₂)(Ssum) = ∫_{E₂} H^s((E₁ + y) ∩ E₃) dH^s(y).
  let slice : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun y =>
    ((fun x => x + y) '' E₁) ∩ E₃
  have hslice_eq :
      ∀ y, μ₁ {x | x + y ∈ E₃} = Measure.hausdorffMeasure s (slice y) := by
    intro y
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x + y ∈ E₃} :=
      (measurable_id.add measurable_const) hE₃
    rw [Measure.restrict_apply hm, ← hausdorffMeasure_vshift s y ({x | x + y ∈ E₃} ∩ E₁)]
    congr 1
    ext z
    constructor
    · rintro ⟨x, ⟨hx3, hx1⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, hx3⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hx3⟩
      exact ⟨x, ⟨hx3, hx1⟩, rfl⟩
  have hFpos :
      Measure.hausdorffMeasure s
        {y ∈ E₂ | 0 < Measure.hausdorffMeasure s (slice y)} ≠ 0 := by
    intro hnull
    refine hprod_ne ?_
    rw [Measure.prod_apply_symm hSm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)).mpr ?_
    change ∀ᵐ y ∂((Measure.hausdorffMeasure s).restrict E₂), μ₁ {x | (x, y) ∈ Ssum} = 0
    rw [ae_restrict_iff' hE₂, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    change ¬ (y ∈ E₂ → μ₁ {x | (x, y) ∈ Ssum} = 0) at hy
    by_cases hy2 : y ∈ E₂
    · refine ⟨hy2, pos_iff_ne_zero.mpr fun hz => hy fun _ => ?_⟩
      simpa [Ssum, hslice_eq y] using hz
    · exact absurd (fun h => absurd h hy2) hy
  -- Step 1: Pigeonhole m : ℕ so F_m = {y ∈ E₂ : 1/(m+1) ≤ H^s(slice y)} has H^s(F_m) > 0.
  let Fm : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
    {y ∈ E₂ | (1 : ENNReal) / ((m : ENNReal) + 1) ≤ Measure.hausdorffMeasure s (slice y)}
  have hexm : ∃ m : ℕ, Measure.hausdorffMeasure s (Fm m) ≠ 0 := by
    by_contra hall
    refine hFpos (measure_mono_null ?_ (measure_iUnion_null fun m => not_not.mp (hall ⟨m, ·⟩)))
    intro y ⟨hy2, hypos⟩
    obtain ⟨m, hm⟩ :
        ∃ m : ℕ, (1 : ENNReal) / ((m : ENNReal) + 1) ≤ Measure.hausdorffMeasure s (slice y) := by
      have htend : Tendsto (fun m : ℕ => (1 : ENNReal) / ((m : ENNReal) + 1)) atTop (nhds 0) :=
        (by simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one]
          using ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).2 _ hypos).exists
      exact ⟨m, hm.le⟩
    exact mem_iUnion.mpr ⟨m, hy2, hm⟩
  obtain ⟨m, hm0⟩ := hexm
  -- Step 2: First L^1(μ₃)-separability pigeonhole on y ↦ slice y ⊆ E₃.
  set η : ℝ := approxPeriodThreshold n s s
  have hηpos : 0 < η := (approxPeriodThreshold_mem_Ioo hn s s).1
  set ε : ENNReal := ENNReal.ofReal (η / (3 * ((m : ℝ) + 1)))
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hhalf0 : ε / 2 ≠ 0 := (ENNReal.half_pos hε0).ne'
  obtain ⟨R, hRm, hRdense⟩ := exists_countable_symmDiff_dense (EuclideanSpace ℝ (Fin n))
  let Q₁ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    {y ∈ Fm m | μ₃ (symmDiff (slice y) (R k)) < ε / 2}
  have hQ₁cov : Fm m ⊆ ⋃ k : ℕ, Q₁ k := by
    intro y hy
    have hsm : MeasurableSet (slice y) := (measurableSet_vshift y hE₁).inter hE₃
    obtain ⟨k, hk⟩ := hRdense μ₃ (slice y) hsm hhalf0
    exact mem_iUnion.mpr ⟨k, hy, hk⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℕ, Measure.hausdorffMeasure s (Q₁ k) ≠ 0 := by
    by_contra hall
    exact hm0 (measure_mono_null hQ₁cov (measure_iUnion_null fun k => not_not.mp (hall ⟨k, ·⟩)))
  have hQ₁ne : (Q₁ k₁).Nonempty := nonempty_of_measure_ne_zero hk₁
  obtain ⟨ystar, hystar⟩ := hQ₁ne
  let A : Set (EuclideanSpace ℝ (Fin n)) := slice ystar
  have hAm : MeasurableSet A := (measurableSet_vshift ystar hE₁).inter hE₃
  have hAge : (1 : ENNReal) / ((m : ENNReal) + 1) ≤ Measure.hausdorffMeasure s A := hystar.1.2
  have hA0 : Measure.hausdorffMeasure s A ≠ 0 := by
    have hpos : (0 : ENNReal) < (1 : ENNReal) / ((m : ENNReal) + 1) :=
      ENNReal.div_pos one_ne_zero (by finiteness)
    exact (lt_of_lt_of_le hpos hAge).ne'
  have hAfin : Measure.hausdorffMeasure s A ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₃ (measure_mono inter_subset_right)
  have hQ₁_escape :
      ∀ y ∈ Q₁ k₁,
        Measure.hausdorffMeasure s (((fun z => z + (-y)) '' A) \ E₁) < ε := by
    intro y hy
    have himg :
        (fun x => x + y) '' (((fun z => z + (-y)) '' A) \ E₁) = A \ slice y := by
      ext z
      simp only [slice, vshift_eq_preimage, Set.mem_sdiff, mem_inter_iff, mem_preimage]
      have h1 : z - y - -y = z := by abel
      rw [h1]
      constructor
      · rintro ⟨hzA, hnot1⟩
        exact ⟨hzA, fun h => hnot1 h.1⟩
      · rintro ⟨hzA, hnot⟩
        exact ⟨hzA, fun h1' => hnot ⟨h1', hzA.2⟩⟩
    rw [← hausdorffMeasure_vshift s y, himg]
    have hμ₃eq : Measure.hausdorffMeasure s (A \ slice y) = μ₃ (A \ slice y) := by
      have hsub : A \ slice y ⊆ E₃ := sdiff_subset.trans inter_subset_right
      rw [Measure.restrict_apply (hAm.diff ((measurableSet_vshift y hE₁).inter hE₃)),
        inter_eq_left.mpr hsub]
    rw [hμ₃eq]
    calc
      μ₃ (A \ slice y) ≤ μ₃ (symmDiff A (slice y)) := measure_mono (fun _ hx => Or.inl hx)
      _ ≤ μ₃ (symmDiff A (R k₁)) + μ₃ (symmDiff (R k₁) (slice y)) :=
        (measure_mono (symmDiff_triangle A (R k₁) (slice y))).trans (measure_union_le _ _)
      _ = μ₃ (symmDiff A (R k₁)) + μ₃ (symmDiff (slice y) (R k₁)) := by
        rw [symmDiff_comm (R k₁)]
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hystar.2 hy.2
      _ = ε := ENNReal.add_halves ε
  -- Step 3: Second L^1(μ₁)-separability pigeonhole on y ↦ C_y = (A - y) ∩ E₁ ⊆ E₁.
  let Cy : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun y =>
    ((fun z => z + (-y)) '' A) ∩ E₁
  let Q₂ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j =>
    {y ∈ Q₁ k₁ | μ₁ (symmDiff (Cy y) (R j)) < ε / 2}
  have hQ₂cov : Q₁ k₁ ⊆ ⋃ j : ℕ, Q₂ j := by
    intro y hy
    have hcm : MeasurableSet (Cy y) := (measurableSet_vshift (-y) hAm).inter hE₁
    obtain ⟨j, hj⟩ := hRdense μ₁ (Cy y) hcm hhalf0
    exact mem_iUnion.mpr ⟨j, hy, hj⟩
  obtain ⟨j₁, hj₁⟩ : ∃ j : ℕ, Measure.hausdorffMeasure s (Q₂ j) ≠ 0 := by
    by_contra hall
    exact hk₁ (measure_mono_null hQ₂cov (measure_iUnion_null fun j => not_not.mp (hall ⟨j, ·⟩)))
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero hj₁
  -- Form H = {y₀ - y : y ∈ Q₂ j₁}: H^s(H) = H^s(Q₂ j₁) > 0 and H ⊆ approxPeriodSet s η A.
  let H : Set (EuclideanSpace ℝ (Fin n)) := (fun y => y₀ - y) '' Q₂ j₁
  have hHmeas_eq : Measure.hausdorffMeasure s H = Measure.hausdorffMeasure s (Q₂ j₁) := by
    have hiso : Isometry (fun y : EuclideanSpace ℝ (Fin n) => y₀ - y) := fun a b => by
      simp only [edist_dist, dist_eq_norm]
      rw [show (y₀ - a) - (y₀ - b) = -(a - b) by abel, norm_neg]
    exact hiso.hausdorffMeasure_image (Or.inl hs0.le) (Q₂ j₁)
  have hH0 : Measure.hausdorffMeasure s H ≠ 0 := hHmeas_eq.symm ▸ hj₁
  have hHσ : IsSigmaFiniteHausdorff s H := by
    refine ⟨fun _ => H, subset_iUnion (fun _ : ℕ => H) 0, fun _ => ?_⟩
    rw [hHmeas_eq]
    exact ne_top_of_le_ne_top hfin₂ (measure_mono fun y hy => hy.1.1.1)
  have hHsub : H ⊆ approxPeriodSet s η A := by
    rintro _ ⟨y, hy, rfl⟩
    change Measure.hausdorffMeasure s (symmDiff ((fun x => x + (y₀ - y)) '' A) A) <
      ENNReal.ofReal η * Measure.hausdorffMeasure s A
    have hshift :
        (fun z => z + (-y₀)) '' symmDiff ((fun x => x + (y₀ - y)) '' A) A =
          symmDiff ((fun x => x + (-y)) '' A) ((fun x => x + (-y₀)) '' A) := by
      ext z
      simp only [vshift_eq_preimage, mem_symmDiff, mem_preimage]
      have h1 : z - -y₀ - (y₀ - y) = z - -y := by abel
      rw [h1]
    rw [← hausdorffMeasure_vshift s (-y₀), hshift]
    have hdecomp :
        symmDiff ((fun x => x + (-y)) '' A) ((fun x => x + (-y₀)) '' A) ⊆
          (((fun x => x + (-y)) '' A) \ E₁) ∪
            symmDiff (Cy y) (Cy y₀) ∪
            (((fun x => x + (-y₀)) '' A) \ E₁) := by
      intro z hz
      by_cases hz1 : z ∈ E₁
      · left; right
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨h1, hz1⟩, fun hc => h2 hc.1⟩
        · exact Or.inr ⟨⟨h1, hz1⟩, fun hc => h2 hc.1⟩
      · rcases hz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (Or.inl ⟨h1, hz1⟩)
        · exact Or.inr ⟨h1, hz1⟩
    have hmid : Measure.hausdorffMeasure s (symmDiff (Cy y) (Cy y₀)) < ε := by
      have hsub1 : symmDiff (Cy y) (Cy y₀) ⊆ E₁ := by
        rintro z (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.2
      have hcm1 : MeasurableSet (Cy y) := (measurableSet_vshift (-y) hAm).inter hE₁
      have hcm0 : MeasurableSet (Cy y₀) := (measurableSet_vshift (-y₀) hAm).inter hE₁
      have hμ₁eq :
          Measure.hausdorffMeasure s (symmDiff (Cy y) (Cy y₀)) =
            μ₁ (symmDiff (Cy y) (Cy y₀)) := by
        rw [Measure.restrict_apply (hcm1.symmDiff hcm0), inter_eq_left.mpr hsub1]
      rw [hμ₁eq]
      calc
        μ₁ (symmDiff (Cy y) (Cy y₀)) ≤
            μ₁ (symmDiff (Cy y) (R j₁)) + μ₁ (symmDiff (Cy y₀) (R j₁)) := by
          rw [symmDiff_comm (Cy y₀) (R j₁)]
          exact (measure_mono (symmDiff_triangle _ (R j₁) _)).trans (measure_union_le _ _)
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hy.2 hy₀.2
        _ = ε := ENNReal.add_halves ε
    have h3eps : ε + ε + ε ≤ ENNReal.ofReal η * Measure.hausdorffMeasure s A := by
      have h3eq : ε + ε + ε = ENNReal.ofReal η * ((1 : ENNReal) / ((m : ENNReal) + 1)) := by
        have hsum3 : ε + ε + ε = ENNReal.ofReal (η / ((m : ℝ) + 1)) := by
          have h3r : η / (3 * ((m : ℝ) + 1)) + η / (3 * ((m : ℝ) + 1)) +
              η / (3 * ((m : ℝ) + 1)) = η / ((m : ℝ) + 1) := by
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp
            ring
          simp only [ε]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), h3r]
        have hdiv_eq :
            (1 : ENNReal) / ((m : ENNReal) + 1) = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
        rw [hsum3, hdiv_eq, ← ENNReal.ofReal_mul hηpos.le, mul_one_div]
      rw [h3eq]
      exact mul_le_mul_of_nonneg_left hAge bot_le
    calc
      Measure.hausdorffMeasure s
          (symmDiff ((fun x => x + (-y)) '' A) ((fun x => x + (-y₀)) '' A)) ≤
          Measure.hausdorffMeasure s (((fun x => x + (-y)) '' A) \ E₁) +
            Measure.hausdorffMeasure s (symmDiff (Cy y) (Cy y₀)) +
            Measure.hausdorffMeasure s (((fun x => x + (-y₀)) '' A) \ E₁) := by
        refine (measure_mono hdecomp).trans ?_
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ < ε + ε + ε :=
        ENNReal.add_lt_add
          (ENNReal.add_lt_add (hQ₁_escape y hy.1) hmid)
          (hQ₁_escape y₀ hy₀.1)
      _ ≤ ENNReal.ofReal η * Measure.hausdorffMeasure s A := h3eps
  exact hH0 (approx_period_hausdorff_zero hn hs0 hsn hsint le_rfl A hAm hA0 hAfin H hHσ hHsub)

/-- Finite-measure removal of measurability via Borel measurable hulls. -/
private lemma finite_sumset_measure_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (hfin₁ : Measure.hausdorffMeasure s E₁ ≠ ⊤)
    (hfin₂ : Measure.hausdorffMeasure s E₂ ≠ ⊤)
    (hfin₃ : Measure.hausdorffMeasure s E₃ ≠ ⊤) :
    (((Measure.hausdorffMeasure s).restrict E₁).prod
      ((Measure.hausdorffMeasure s).restrict E₂))
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} = 0 := by
  let B₁ := toMeasurable (Measure.hausdorffMeasure s) E₁
  let B₂ := toMeasurable (Measure.hausdorffMeasure s) E₂
  let B₃ := toMeasurable (Measure.hausdorffMeasure s) E₃
  have hBfin₁ : Measure.hausdorffMeasure s B₁ ≠ ⊤ := (measure_toMeasurable E₁).symm ▸ hfin₁
  have hBfin₂ : Measure.hausdorffMeasure s B₂ ≠ ⊤ := (measure_toMeasurable E₂).symm ▸ hfin₂
  have hBfin₃ : Measure.hausdorffMeasure s B₃ ≠ ⊤ := (measure_toMeasurable E₃).symm ▸ hfin₃
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict E₁) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin₁.lt_top⟩
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict E₂) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin₂.lt_top⟩
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict B₁) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hBfin₁.lt_top⟩
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict B₂) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hBfin₂.lt_top⟩
  have hmono_prod :
      ((Measure.hausdorffMeasure s).restrict E₁).prod ((Measure.hausdorffMeasure s).restrict E₂) ≤
        ((Measure.hausdorffMeasure s).restrict B₁).prod
          ((Measure.hausdorffMeasure s).restrict B₂) :=
    Measure.prod_mono
      (Measure.restrict_mono (subset_toMeasurable _ E₁) le_rfl)
      (Measure.restrict_mono (subset_toMeasurable _ E₂) le_rfl)
  have hsub :
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} ⊆
        {p | p.1 + p.2 ∈ B₃} := fun _ hp => subset_toMeasurable _ E₃ hp
  refine le_antisymm ?_ (bot_le)
  calc
    (((Measure.hausdorffMeasure s).restrict E₁).prod
        ((Measure.hausdorffMeasure s).restrict E₂)) {p | p.1 + p.2 ∈ E₃} ≤
        (((Measure.hausdorffMeasure s).restrict B₁).prod
          ((Measure.hausdorffMeasure s).restrict B₂)) {p | p.1 + p.2 ∈ B₃} :=
      (hmono_prod _).trans (measure_mono hsub)
    _ = 0 :=
      finite_measurable_sumset_measure_zero hsint B₁ B₂ B₃
        (measurableSet_toMeasurable _ E₁) (measurableSet_toMeasurable _ E₂)
        (measurableSet_toMeasurable _ E₃) hBfin₁ hBfin₂ hBfin₃

private lemma sigmaFinite_restrict_of_isSigmaFiniteHausdorff {n : ℕ} {s : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsSigmaFiniteHausdorff s E) :
    SigmaFinite ((Measure.hausdorffMeasure s).restrict E) := by
  obtain ⟨F, hFcov, hFfin⟩ := hE
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    toMeasurable (Measure.hausdorffMeasure s) (F i)
  have hUcompl : ((Measure.hausdorffMeasure s).restrict E) (⋃ i, B i)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion fun i =>
      measurableSet_toMeasurable _ (F i)).compl]
    have hempty : (⋃ i, B i)ᶜ ∩ E = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxc, hxE⟩ =>
        hxc (hFcov.trans (iUnion_mono fun i => subset_toMeasurable _ (F i)) hxE)
    rw [hempty, measure_empty]
  refine ⟨⟨{
    set := fun i => B i ∪ (⋃ j, B j)ᶜ
    set_mem := fun _ => trivial
    finite := fun i => by
      calc
        ((Measure.hausdorffMeasure s).restrict E) (B i ∪ (⋃ j, B j)ᶜ) ≤
            ((Measure.hausdorffMeasure s).restrict E) (B i) +
              ((Measure.hausdorffMeasure s).restrict E) (⋃ j, B j)ᶜ := measure_union_le _ _
        _ ≤ Measure.hausdorffMeasure s (B i) + 0 :=
          add_le_add (Measure.restrict_le_self _) hUcompl.le
        _ < ⊤ := by
          rw [add_zero, measure_toMeasurable]
          exact (hFfin i).lt_top
    spanning := by
      ext x
      simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : x ∈ ⋃ j, B j
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨i, Or.inl hi⟩
      · exact ⟨0, Or.inr fun ⟨i, hi⟩ => hx (mem_iUnion.mpr ⟨i, hi⟩)⟩
  }⟩⟩

/-- Asymmetric `σ`-finite sumset theorem: for every ambient dimension `n : ℕ`, every non-integer
`s : ℝ`, and any three subsets `E₁, E₂, E₃ ⊆ ℝ^n` of `σ`-finite `s`-dimensional Hausdorff measure
(without assuming measurability), the product measure `(H^s|_E₁) × (H^s|_E₂)` assigns measure `0`
to `{(x, y) : x + y ∈ E₃}`. -/
theorem sigma_finite_sumset_measure_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : IsSigmaFiniteHausdorff s E₁)
    (h₂ : IsSigmaFiniteHausdorff s E₂)
    (h₃ : IsSigmaFiniteHausdorff s E₃) :
    (((Measure.hausdorffMeasure s).restrict E₁).prod
      ((Measure.hausdorffMeasure s).restrict E₂))
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} = 0 := by
  have : SigmaFinite ((Measure.hausdorffMeasure s).restrict E₁) :=
    sigmaFinite_restrict_of_isSigmaFiniteHausdorff h₁
  have : SigmaFinite ((Measure.hausdorffMeasure s).restrict E₂) :=
    sigmaFinite_restrict_of_isSigmaFiniteHausdorff h₂
  obtain ⟨F₁, hF₁cov, hF₁fin⟩ := h₁
  obtain ⟨F₂, hF₂cov, hF₂fin⟩ := h₂
  obtain ⟨F₃, hF₃cov, hF₃fin⟩ := h₃
  let B₁ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    toMeasurable (Measure.hausdorffMeasure s) (F₁ i)
  let B₂ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j =>
    toMeasurable (Measure.hausdorffMeasure s) (F₂ j)
  let B₃ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun l =>
    toMeasurable (Measure.hausdorffMeasure s) (F₃ l)
  have hB₁fin : ∀ i, Measure.hausdorffMeasure s (B₁ i) ≠ ⊤ := fun i =>
    (measure_toMeasurable (F₁ i)).symm ▸ hF₁fin i
  have hB₂fin : ∀ j, Measure.hausdorffMeasure s (B₂ j) ≠ ⊤ := fun j =>
    (measure_toMeasurable (F₂ j)).symm ▸ hF₂fin j
  have hB₃fin : ∀ l, Measure.hausdorffMeasure s (B₃ l) ≠ ⊤ := fun l =>
    (measure_toMeasurable (F₃ l)).symm ▸ hF₃fin l
  have hcov :
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E₃} ⊆
        (⋃ i, ⋃ j, ⋃ l,
          (B₁ i ×ˢ B₂ j) ∩ {p | p.1 + p.2 ∈ B₃ l}) ∪
        ((⋃ i, B₁ i)ᶜ ×ˢ univ) ∪
        (univ ×ˢ (⋃ j, B₂ j)ᶜ) := by
    intro p hp
    by_cases hp1 : p.1 ∈ ⋃ i, B₁ i
    · by_cases hp2 : p.2 ∈ ⋃ j, B₂ j
      · left; left
        obtain ⟨i, hi⟩ := mem_iUnion.mp hp1
        obtain ⟨j, hj⟩ := mem_iUnion.mp hp2
        obtain ⟨l, hl⟩ := mem_iUnion.mp (hF₃cov hp)
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr
          ⟨l, ⟨hi, hj⟩, subset_toMeasurable _ _ hl⟩⟩⟩
      · exact Or.inr ⟨trivial, hp2⟩
    · exact Or.inl (Or.inr ⟨hp1, trivial⟩)
  have hcompl1 :
      (((Measure.hausdorffMeasure s).restrict E₁).prod
        ((Measure.hausdorffMeasure s).restrict E₂)) ((⋃ i, B₁ i)ᶜ ×ˢ univ) = 0 := by
    rw [Measure.prod_prod]
    have h0 : ((Measure.hausdorffMeasure s).restrict E₁) (⋃ i, B₁ i)ᶜ = 0 := by
      have hsub : E₁ ⊆ ⋃ i, B₁ i :=
        hF₁cov.trans (iUnion_mono fun i => subset_toMeasurable _ (F₁ i))
      rw [Measure.restrict_apply (MeasurableSet.iUnion fun i =>
        measurableSet_toMeasurable _ (F₁ i)).compl]
      have hempty : (⋃ i, B₁ i)ᶜ ∩ E₁ = ∅ :=
        eq_empty_of_forall_notMem fun x ⟨hxc, hxE⟩ => hxc (hsub hxE)
      rw [hempty, measure_empty]
    rw [h0, zero_mul]
  have hcompl2 :
      (((Measure.hausdorffMeasure s).restrict E₁).prod
        ((Measure.hausdorffMeasure s).restrict E₂)) (univ ×ˢ (⋃ j, B₂ j)ᶜ) = 0 := by
    rw [Measure.prod_prod]
    have h0 : ((Measure.hausdorffMeasure s).restrict E₂) (⋃ j, B₂ j)ᶜ = 0 := by
      have hsub : E₂ ⊆ ⋃ j, B₂ j :=
        hF₂cov.trans (iUnion_mono fun j => subset_toMeasurable _ (F₂ j))
      rw [Measure.restrict_apply (MeasurableSet.iUnion fun j =>
        measurableSet_toMeasurable _ (F₂ j)).compl]
      have hempty : (⋃ j, B₂ j)ᶜ ∩ E₂ = ∅ :=
        eq_empty_of_forall_notMem fun x ⟨hxc, hxE⟩ => hxc (hsub hxE)
      rw [hempty, measure_empty]
    rw [h0, mul_zero]
  refine measure_mono_null hcov (measure_union_null (measure_union_null ?_ hcompl1) hcompl2)
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun l => ?_
  have hB₁m : MeasurableSet (B₁ i) := measurableSet_toMeasurable _ (F₁ i)
  have hB₂m : MeasurableSet (B₂ j) := measurableSet_toMeasurable _ (F₂ j)
  have hB₃m : MeasurableSet (B₃ l) := measurableSet_toMeasurable _ (F₃ l)
  have hpiece :
      (((Measure.hausdorffMeasure s).restrict E₁).prod
        ((Measure.hausdorffMeasure s).restrict E₂))
          ((B₁ i ×ˢ B₂ j) ∩ {p | p.1 + p.2 ∈ B₃ l}) ≤
      (((Measure.hausdorffMeasure s).restrict (B₁ i)).prod
        ((Measure.hausdorffMeasure s).restrict (B₂ j)))
          {p | p.1 + p.2 ∈ B₃ l} := by
    have hrestr :
        (((Measure.hausdorffMeasure s).restrict E₁).prod
          ((Measure.hausdorffMeasure s).restrict E₂)).restrict (B₁ i ×ˢ B₂ j) =
        (((Measure.hausdorffMeasure s).restrict E₁).restrict (B₁ i)).prod
          (((Measure.hausdorffMeasure s).restrict E₂).restrict (B₂ j)) :=
      (Measure.prod_restrict (B₁ i) (B₂ j)).symm
    have hSm : MeasurableSet
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ B₃ l} :=
      (measurable_fst.add measurable_snd) hB₃m
    have heq :
        (((Measure.hausdorffMeasure s).restrict E₁).prod
          ((Measure.hausdorffMeasure s).restrict E₂))
            ((B₁ i ×ˢ B₂ j) ∩ {p | p.1 + p.2 ∈ B₃ l}) =
        ((((Measure.hausdorffMeasure s).restrict E₁).restrict (B₁ i)).prod
          (((Measure.hausdorffMeasure s).restrict E₂).restrict (B₂ j)))
            {p | p.1 + p.2 ∈ B₃ l} := by
      rw [← hrestr, Measure.restrict_apply hSm, inter_comm]
    rw [heq]
    have hle1 :
        ((Measure.hausdorffMeasure s).restrict E₁).restrict (B₁ i) ≤
          (Measure.hausdorffMeasure s).restrict (B₁ i) :=
      Measure.restrict_mono Subset.rfl Measure.restrict_le_self
    have hle2 :
        ((Measure.hausdorffMeasure s).restrict E₂).restrict (B₂ j) ≤
          (Measure.hausdorffMeasure s).restrict (B₂ j) :=
      Measure.restrict_mono Subset.rfl Measure.restrict_le_self
    have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict (B₁ i)) :=
      ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using (hB₁fin i).lt_top⟩
    have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict (B₂ j)) :=
      ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using (hB₂fin j).lt_top⟩
    have : IsFiniteMeasure (((Measure.hausdorffMeasure s).restrict E₁).restrict (B₁ i)) :=
      ⟨lt_of_le_of_lt (hle1 univ) (measure_lt_top _ univ)⟩
    have : IsFiniteMeasure (((Measure.hausdorffMeasure s).restrict E₂).restrict (B₂ j)) :=
      ⟨lt_of_le_of_lt (hle2 univ) (measure_lt_top _ univ)⟩
    exact Measure.prod_mono hle1 hle2 _
  exact le_antisymm
    (hpiece.trans (finite_sumset_measure_zero hsint (B₁ i) (B₂ j) (B₃ l)
      (hB₁fin i) (hB₂fin j) (hB₃fin l)).le)
    (bot_le)

private lemma isSigmaFiniteHausdorff_of_ne_top {n : ℕ} {s : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    IsSigmaFiniteHausdorff s E :=
  ⟨fun _ => E, subset_iUnion (fun _ : ℕ => E) 0, fun _ => hfin⟩

/-- Almost-disjointness of translates: for non-integer `s` and any three `σ`-finite-`H^s` sets
`E₁, E₂, E₃ ⊆ ℝ^n`, for `H^s`-almost every `y ∈ E₂` the translated intersection `(E₁ + y) ∩ E₃`
has `H^s`-measure `0`. -/
theorem ae_translate_inter_hausdorff_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (E₁ E₂ E₃ : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : IsSigmaFiniteHausdorff s E₁)
    (h₂ : IsSigmaFiniteHausdorff s E₂)
    (h₃ : IsSigmaFiniteHausdorff s E₃) :
    ∀ᵐ y ∂((Measure.hausdorffMeasure s).restrict E₂),
      Measure.hausdorffMeasure s (((fun x => x + y) '' E₁) ∩ E₃) = 0 := by
  obtain ⟨F₁, hF₁cov, hF₁fin⟩ := h₁
  obtain ⟨F₃, hF₃cov, hF₃fin⟩ := h₃
  let B₁ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    toMeasurable (Measure.hausdorffMeasure s) (F₁ i)
  let B₃ : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun l =>
    toMeasurable (Measure.hausdorffMeasure s) (F₃ l)
  have : SigmaFinite ((Measure.hausdorffMeasure s).restrict E₂) :=
    sigmaFinite_restrict_of_isSigmaFiniteHausdorff h₂
  have hpair :
      ∀ (i l : ℕ),
        ∀ᵐ y ∂((Measure.hausdorffMeasure s).restrict E₂),
          Measure.hausdorffMeasure s (((fun x => x + y) '' B₁ i) ∩ B₃ l) = 0 := by
    intro i l
    have hB₁fin : Measure.hausdorffMeasure s (B₁ i) ≠ ⊤ :=
      (measure_toMeasurable (F₁ i)).symm ▸ hF₁fin i
    have hB₃fin : Measure.hausdorffMeasure s (B₃ l) ≠ ⊤ :=
      (measure_toMeasurable (F₃ l)).symm ▸ hF₃fin l
    have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict (B₁ i)) :=
      ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hB₁fin.lt_top⟩
    have hzero :=
      sigma_finite_sumset_measure_zero hsint (B₁ i) E₂ (B₃ l)
        (isSigmaFiniteHausdorff_of_ne_top hB₁fin) h₂
        (isSigmaFiniteHausdorff_of_ne_top hB₃fin)
    have hSm : MeasurableSet
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ B₃ l} :=
      (measurable_fst.add measurable_snd) (measurableSet_toMeasurable _ (F₃ l))
    rw [Measure.prod_apply_symm hSm] at hzero
    have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)).mp hzero
    filter_upwards [hae] with y hy
    have hslice :
        ((Measure.hausdorffMeasure s).restrict (B₁ i)) {x | x + y ∈ B₃ l} =
          Measure.hausdorffMeasure s (((fun x => x + y) '' B₁ i) ∩ B₃ l) := by
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x + y ∈ B₃ l} :=
        (measurable_id.add measurable_const) (measurableSet_toMeasurable _ (F₃ l))
      rw [Measure.restrict_apply hm, ← hausdorffMeasure_vshift s y]
      congr 1
      ext z
      constructor
      · rintro ⟨x, ⟨h3, h1⟩, rfl⟩; exact ⟨⟨x, h1, rfl⟩, h3⟩
      · rintro ⟨⟨x, h1, rfl⟩, h3⟩; exact ⟨x, ⟨h3, h1⟩, rfl⟩
    rw [← hslice]
    exact hy
  have hall :
      ∀ᵐ y ∂((Measure.hausdorffMeasure s).restrict E₂),
        ∀ i l : ℕ, Measure.hausdorffMeasure s (((fun x => x + y) '' B₁ i) ∩ B₃ l) = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hpair i
  filter_upwards [hall] with y hy
  have hcov :
      ((fun x => x + y) '' E₁) ∩ E₃ ⊆
        ⋃ i : ℕ, ⋃ l : ℕ, ((fun x => x + y) '' B₁ i) ∩ B₃ l := by
    rintro z ⟨⟨x, hx1, rfl⟩, hz3⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF₁cov hx1)
    obtain ⟨l, hl⟩ := mem_iUnion.mp (hF₃cov hz3)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨l, ⟨x, subset_toMeasurable _ _ hi, rfl⟩, subset_toMeasurable _ _ hl⟩⟩
  exact measure_mono_null hcov
    (measure_iUnion_null fun i => measure_iUnion_null fun l => hy i l)

/-- Convolution mutual singularity: for non-integer `s`, any two `σ`-finite-`H^s` sets
`E₁, E₂ ⊆ ℝ^n`, and any `σ`-finite-`H^s` set `E₃ ⊆ ℝ^n`, the additive convolution
`((H^s|_E₁) × (H^s|_E₂)).map (fun p => p.1 + p.2)` and `H^s|_E₃` are mutually singular. -/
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
  obtain ⟨F₃, hF₃cov, hF₃fin⟩ := h₃
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ l : ℕ, toMeasurable (Measure.hausdorffMeasure s) (F₃ l)
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun l => measurableSet_toMeasurable _ (F₃ l)
  have hBσ : IsSigmaFiniteHausdorff s B :=
    ⟨fun l => toMeasurable (Measure.hausdorffMeasure s) (F₃ l), Subset.rfl, fun l =>
      (measure_toMeasurable (F₃ l)).symm ▸ hF₃fin l⟩
  refine ⟨B, hBm, ?_, ?_⟩
  · have hadd_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        p.1 + p.2) := measurable_fst.add measurable_snd
    rw [Measure.map_apply hadd_m hBm]
    exact sigma_finite_sumset_measure_zero hsint E₁ E₂ B h₁ h₂ hBσ
  · rw [Measure.restrict_apply hBm.compl]
    have hEB : E₃ ⊆ B :=
      hF₃cov.trans (iUnion_mono fun l => subset_toMeasurable _ (F₃ l))
    have hempty : Bᶜ ∩ E₃ = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxB, hxE⟩ => hxB (hEB hxE)
    rw [hempty, measure_empty]

/-- Additive subsemigroup rigidity (encompassing arbitrary and `F_σ` additive subgroups as well
as all sets closed under addition): for every `n : ℕ` and every non-integer `s : ℝ`, every subset
`S ⊆ ℝ^n` closed under addition with `σ`-finite `H^s`-measure has `H^s(S) = 0`. -/
theorem additive_subsemigroup_hausdorff_zero {n : ℕ} {s : ℝ}
    (hsint : ∀ z : ℤ, s ≠ (z : ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hσ : IsSigmaFiniteHausdorff s S) :
    Measure.hausdorffMeasure s S = 0 := by
  obtain ⟨F, hFcov, hFfin⟩ := hσ
  have hpiece : ∀ i : ℕ, Measure.hausdorffMeasure s (S ∩ F i) = 0 := by
    intro i
    let Si : Set (EuclideanSpace ℝ (Fin n)) := S ∩ F i
    have hSifin : Measure.hausdorffMeasure s Si ≠ ⊤ :=
      ne_top_of_le_ne_top (hFfin i) (measure_mono inter_subset_right)
    let μi : Measure (EuclideanSpace ℝ (Fin n)) := (Measure.hausdorffMeasure s).restrict Si
    have : IsFiniteMeasure μi :=
      ⟨by simpa [μi, Measure.restrict_apply MeasurableSet.univ] using hSifin.lt_top⟩
    have hz :
        (μi.prod μi) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          p.1 + p.2 ∈ S} = 0 :=
      sigma_finite_sumset_measure_zero hsint Si Si S
        (isSigmaFiniteHausdorff_of_ne_top hSifin)
        (isSigmaFiniteHausdorff_of_ne_top hSifin) ⟨F, hFcov, hFfin⟩
    let T := toMeasurable (μi.prod μi)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ S}
    have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
    have hT0 : (μi.prod μi) T = 0 := (measure_toMeasurable _).trans hz
    rw [Measure.prod_apply hTm] at hT0
    have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hTm)).mp hT0
    let Nset : Set (EuclideanSpace ℝ (Fin n)) := {x | μi (Prod.mk x ⁻¹' T) ≠ 0}
    have hNm : MeasurableSet Nset :=
      (measurableSet_eq_fun (measurable_measure_prodMk_left hTm) measurable_const).compl
    have hN0 : Measure.hausdorffMeasure s (Nset ∩ Si) = 0 := by
      rw [← Measure.restrict_apply hNm]
      exact ae_iff.mp hae
    by_cases hSi0 : Measure.hausdorffMeasure s Si = 0
    · exact hSi0
    · exfalso
      refine hSi0 (measure_mono_null (fun x hx => show x ∈ Nset ∩ Si from ⟨?_, hx⟩) hN0)
      have hslice_m : MeasurableSet (Prod.mk x ⁻¹' T) := measurable_prodMk_left hTm
      change μi (Prod.mk x ⁻¹' T) ≠ 0
      rw [Measure.restrict_apply hslice_m]
      have hsub : Si ⊆ Prod.mk x ⁻¹' T ∩ Si := fun y hy =>
        ⟨subset_toMeasurable _ _ (hadd x hx.1 y hy.1), hy⟩
      have heq : Prod.mk x ⁻¹' T ∩ Si = Si := Subset.antisymm inter_subset_right hsub
      rwa [heq]
  have hScov : S ⊆ ⋃ i : ℕ, S ∩ F i := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFcov hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  exact measure_mono_null hScov (measure_iUnion_null hpiece)

/-- Affirmative resolution of MathOverflow 516828 (unrestricted form, without requiring
measurability of `E`): for every `n : ℕ`, every non-integer `s : ℝ`, and every subset
`E ⊆ EuclideanSpace ℝ (Fin n)` with `0 < H^s(E) < ∞`, if `x` and `y` are sampled independently
from the normalized `s`-Hausdorff probability measure `μ = normalizedHausdorff s E`, then
`(μ × μ) {(x, y) : x + y ∈ E} = 0`. -/
theorem mathoverflow_516828 {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    ((normalizedHausdorff s E).prod (normalizedHausdorff s E))
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E} = 0 := by
  have : IsProbabilityMeasure (normalizedHausdorff s E) :=
    isProbabilityMeasure_normalizedHausdorff s E h0 hfin
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict E) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
  simp only [normalizedHausdorff]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul,
    sigma_finite_sumset_measure_zero hs E E E
      (isSigmaFiniteHausdorff_of_ne_top hfin)
      (isSigmaFiniteHausdorff_of_ne_top hfin)
      (isSigmaFiniteHausdorff_of_ne_top hfin),
    mul_zero, mul_zero]

/-- Explicit measurable-set form of MathOverflow 516828. -/
theorem mathoverflow_516828_measurable {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : MeasurableSet E)
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    ((normalizedHausdorff s E).prod (normalizedHausdorff s E))
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 + p.2 ∈ E} = 0 := by
  have : IsProbabilityMeasure (normalizedHausdorff s E) :=
    isProbabilityMeasure_normalizedHausdorff s E h0 hfin
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict E) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
  simp only [normalizedHausdorff]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul,
    finite_measurable_sumset_measure_zero hs E E E hE hE hE hfin hfin hfin, mul_zero, mul_zero]

/-! ### Section 5: Bi-Lipschitz, invertible linear, AP, and iterated-sum extensions -/

private lemma isSigmaFiniteHausdorff_image_of_lipschitz {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    {K : NNReal} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith K f)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsSigmaFiniteHausdorff s E) :
    IsSigmaFiniteHausdorff s (f '' E) := by
  obtain ⟨F, hFcov, hFfin⟩ := hE
  refine ⟨fun i => f '' F i, ?_, fun i => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFcov hx)
    exact mem_iUnion.mpr ⟨i, x, hi, rfl⟩
  · refine ne_top_of_le_ne_top ?_ (hf.hausdorffMeasure_image_le hs0 (F i))
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.coe_ne_top) (hFfin i)

/-- Bi-Lipschitz shifted sumset theorem: for every `n : ℕ`, every non-integer `s : ℝ`, any three
`σ`-finite-`H^s` sets `E₁, E₂, E₃ ⊆ ℝ^n`, any bi-Lipschitz maps `f₁, f₂ : ℝ^n → ℝ^n`, and any
translation vector `v ∈ ℝ^n`, one has
`((H^s|_E₁) × (H^s|_E₂)) {(x, y) : f₁(x) + f₂(y) + v ∈ E₃} = 0`. -/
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
  rcases lt_trichotomy s 0 with hsneg | rfl | hspos
  · have hE₁0 : Measure.hausdorffMeasure s E₁ = 0 := by
      obtain ⟨F, hFcov, hFfin⟩ := h₁
      refine measure_mono_null hFcov (measure_iUnion_null fun i => ?_)
      exact (hausdorffMeasure_eq_zero_or_top_of_neg hsneg (F i)).resolve_right (hFfin i)
    simp [Measure.restrict_eq_zero.mpr hE₁0]
  · exact absurd Int.cast_zero.symm (hsint 0)
  · have : SigmaFinite ((Measure.hausdorffMeasure s).restrict E₁) :=
      sigmaFinite_restrict_of_isSigmaFiniteHausdorff h₁
    have : SigmaFinite ((Measure.hausdorffMeasure s).restrict E₂) :=
      sigmaFinite_restrict_of_isSigmaFiniteHausdorff h₂
    obtain ⟨F₃, hF₃cov, hF₃fin⟩ := h₃
    let B₃ : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ l : ℕ, toMeasurable (Measure.hausdorffMeasure s) (F₃ l)
    have hB₃m : MeasurableSet B₃ :=
      MeasurableSet.iUnion fun l => measurableSet_toMeasurable _ (F₃ l)
    let G₁ : Set (EuclideanSpace ℝ (Fin n)) := f₁ '' E₁
    let G₂ : Set (EuclideanSpace ℝ (Fin n)) := f₂ '' E₂
    let G₃ : Set (EuclideanSpace ℝ (Fin n)) := (fun z => z + (-v)) '' B₃
    have hG₁ : IsSigmaFiniteHausdorff s G₁ :=
      isSigmaFiniteHausdorff_image_of_lipschitz hspos.le hf₁l h₁
    have hG₂ : IsSigmaFiniteHausdorff s G₂ :=
      isSigmaFiniteHausdorff_image_of_lipschitz hspos.le hf₂l h₂
    have hG₃ : IsSigmaFiniteHausdorff s G₃ :=
      ⟨fun l => (fun z => z + (-v)) '' toMeasurable (Measure.hausdorffMeasure s) (F₃ l),
        by
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨l, hl⟩ := mem_iUnion.mp hz
          exact mem_iUnion.mpr ⟨l, z, hl, rfl⟩,
        fun l => by
          rw [hausdorffMeasure_vshift, measure_toMeasurable]
          exact hF₃fin l⟩
    have hae := ae_translate_inter_hausdorff_zero hsint G₁ G₂ G₃ hG₁ hG₂ hG₃
    let Nbad : Set (EuclideanSpace ℝ (Fin n)) :=
      {w ∈ G₂ | Measure.hausdorffMeasure s (((fun u => u + w) '' G₁) ∩ G₃) ≠ 0}
    have hNnull : Measure.hausdorffMeasure s Nbad = 0 := by
      have h0 : ((Measure.hausdorffMeasure s).restrict G₂)
          {w | Measure.hausdorffMeasure s (((fun u => u + w) '' G₁) ∩ G₃) ≠ 0} = 0 :=
        ae_iff.mp hae
      have hle : Measure.hausdorffMeasure s Nbad ≤
          ((Measure.hausdorffMeasure s).restrict G₂)
            {w | Measure.hausdorffMeasure s (((fun u => u + w) '' G₁) ∩ G₃) ≠ 0} := by
        let Mset := toMeasurable ((Measure.hausdorffMeasure s).restrict G₂)
          {w | Measure.hausdorffMeasure s (((fun u => u + w) '' G₁) ∩ G₃) ≠ 0}
        have hMm : MeasurableSet Mset := measurableSet_toMeasurable _ _
        calc
          Measure.hausdorffMeasure s Nbad ≤ Measure.hausdorffMeasure s (Mset ∩ G₂) :=
            measure_mono fun w hw => ⟨subset_toMeasurable _ _ hw.2, hw.1⟩
          _ = ((Measure.hausdorffMeasure s).restrict G₂) Mset :=
            (Measure.restrict_apply hMm).symm
          _ = ((Measure.hausdorffMeasure s).restrict G₂)
                {w | Measure.hausdorffMeasure s (((fun u => u + w) '' G₁) ∩ G₃) ≠ 0} :=
            measure_toMeasurable _
      exact le_antisymm (hle.trans h0.le) (bot_le)
    have hpreN : Measure.hausdorffMeasure s (f₂ ⁻¹' Nbad) = 0 := by
      refine le_antisymm ?_ (bot_le)
      calc
        Measure.hausdorffMeasure s (f₂ ⁻¹' Nbad) ≤
            (K₂ : ENNReal) ^ s * Measure.hausdorffMeasure s Nbad :=
          hf₂a.hausdorffMeasure_preimage_le hspos.le Nbad
        _ = 0 := by rw [hNnull, mul_zero]
    let Sev : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {p | f₁ p.1 + f₂ p.2 + v ∈ B₃}
    have hSevm : MeasurableSet Sev :=
      (((hf₁l.continuous.measurable.comp measurable_fst).add
        (hf₂l.continuous.measurable.comp measurable_snd)).add measurable_const) hB₃m
    have hsub_ev :
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          f₁ p.1 + f₂ p.2 + v ∈ E₃} ⊆ Sev := fun _ hp =>
      hF₃cov.trans (iUnion_mono fun l => subset_toMeasurable _ (F₃ l)) hp
    refine measure_mono_null hsub_ev ?_
    rw [Measure.prod_apply_symm hSevm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSevm)).mpr ?_
    have hpreN_r : ((Measure.hausdorffMeasure s).restrict E₂) (f₂ ⁻¹' Nbad) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans hpreN.le) (bot_le)
    have hslice0 :
        ∀ y : EuclideanSpace ℝ (Fin n), y ∉ f₂ ⁻¹' Nbad → y ∈ E₂ →
          ((Measure.hausdorffMeasure s).restrict E₁) {x | (x, y) ∈ Sev} = 0 := by
      intro y hynot hyE₂
      have hw0 : Measure.hausdorffMeasure s (((fun u₀ => u₀ + f₂ y) '' G₁) ∩ G₃) = 0 :=
        not_not.mp fun hne => hynot ⟨⟨y, hyE₂, rfl⟩, hne⟩
      have hshift0 :
          Measure.hausdorffMeasure s (G₁ ∩ ((fun z => z + (-f₂ y)) '' G₃)) = 0 := by
        rw [← hausdorffMeasure_vshift s (f₂ y)]
        refine le_antisymm (le_trans (measure_mono ?_) hw0.le) bot_le
        rintro _ ⟨_, ⟨hu1, ⟨z, hz3, rfl⟩⟩, rfl⟩
        exact ⟨⟨z + -f₂ y, hu1, rfl⟩, by simpa [add_assoc] using hz3⟩
      have hsub_x :
          {x | (x, y) ∈ Sev} ∩ E₁ ⊆ f₁ ⁻¹' (G₁ ∩ ((fun z => z + (-f₂ y)) '' G₃)) := by
        intro x ⟨hxS, hxE₁⟩
        have hvec_x : f₁ x + f₂ y + v + (-v) + (-f₂ y) = f₁ x := by abel
        exact ⟨⟨x, hxE₁, rfl⟩, f₁ x + f₂ y + v + (-v),
          ⟨f₁ x + f₂ y + v, hxS, rfl⟩, hvec_x⟩
      have hfx : Measurable (fun x : EuclideanSpace ℝ (Fin n) => f₁ x + f₂ y + v) :=
        (hf₁l.continuous.measurable.add measurable_const).add measurable_const
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | (x, y) ∈ Sev} := hfx hB₃m
      rw [Measure.restrict_apply hm]
      refine le_antisymm ?_ bot_le
      calc
        Measure.hausdorffMeasure s ({x | (x, y) ∈ Sev} ∩ E₁) ≤
            Measure.hausdorffMeasure s (f₁ ⁻¹' (G₁ ∩ ((fun z => z + (-f₂ y)) '' G₃))) :=
          measure_mono hsub_x
        _ ≤ (K₁ : ENNReal) ^ s *
              Measure.hausdorffMeasure s (G₁ ∩ ((fun z => z + (-f₂ y)) '' G₃)) :=
          hf₁a.hausdorffMeasure_preimage_le hspos.le _
        _ = 0 := by rw [hshift0, mul_zero]
    change ∀ᵐ y ∂((Measure.hausdorffMeasure s).restrict E₂),
      ((Measure.hausdorffMeasure s).restrict E₁) ((fun x => (x, y)) ⁻¹' Sev) = 0
    rw [ae_iff]
    have hm_bad :
        MeasurableSet
          {y | ((Measure.hausdorffMeasure s).restrict E₁) ((fun x => (x, y)) ⁻¹' Sev) ≠ 0} :=
      (measurableSet_eq_fun (measurable_measure_prodMk_right hSevm) measurable_const).compl
    rw [Measure.restrict_apply hm_bad]
    refine measure_mono_null (fun y ⟨hyne, hyE₂⟩ => ?_) hpreN
    by_contra hynot
    exact hyne (hslice0 y hynot hyE₂)

/-- Simultaneous vanishing of sum, difference, and three-term arithmetic progression (midpoint)
probabilities for independent samples from any non-integer-dimensional Hausdorff set `E ⊆ ℝ^n`
with `0 < H^s(E) < ∞`. -/
theorem sum_diff_midpoint_measure_zero {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤) :
    let μ := normalizedHausdorff s E
    (μ.prod μ) {p | p.1 + p.2 ∈ E} = 0 ∧
      (μ.prod μ) {p | p.1 - p.2 ∈ E} = 0 ∧
      (μ.prod μ) {p | ((1 / 2 : ℝ) • (p.1 + p.2)) ∈ E} = 0 := by
  have : IsProbabilityMeasure (normalizedHausdorff s E) :=
    isProbabilityMeasure_normalizedHausdorff s E h0 hfin
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict E) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
  have hσ := isSigmaFiniteHausdorff_of_ne_top hfin
  refine ⟨mathoverflow_516828 hs E h0 hfin, ?_, ?_⟩
  · have hraw :=
      bilipschitz_sum_measure_zero hs E E E hσ hσ hσ
        AntilipschitzWith.id LipschitzWith.id
        (isometry_neg.antilipschitz) (isometry_neg.lipschitz) 0
    simp only [id_eq, add_zero, ← sub_eq_add_neg] at hraw
    simp only [normalizedHausdorff]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, hraw, mul_zero, mul_zero]
  · let fhalf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => (1 / 2 : ℝ) • x
    have hfl : LipschitzWith (1 / 2 : NNReal) fhalf := fun a b => by
      simp only [fhalf, edist_dist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      simp
    have hfa : AntilipschitzWith (2 : NNReal) fhalf := fun a b => by
      simp only [fhalf, edist_dist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs, show (2 : NNReal) = (2 : NNReal) from rfl]
      have hcoe : ((2 : NNReal) : ENNReal) = ENNReal.ofReal 2 := by simp
      rw [hcoe, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (a - b)])
    have hraw := bilipschitz_sum_measure_zero hs E E E hσ hσ hσ hfa hfl hfa hfl 0
    have hev :
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          (1 / 2 : ℝ) • (p.1 + p.2) ∈ E} =
        {p | fhalf p.1 + fhalf p.2 + 0 ∈ E} := by
      ext p
      simp [fhalf, smul_add]
    rw [hev]
    simp only [normalizedHausdorff]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, hraw, mul_zero, mul_zero]

/-- Iterated `m`-fold invertible affine combination theorem: for every `n : ℕ`, every non-integer
`s : ℝ`, every subset `E ⊆ ℝ^n` with `0 < H^s(E) < ∞`, every arity `m ≥ 2`, any continuous linear
equivalences `T₀, ..., T_{m-1} : ℝ^n ≃L[ℝ] ℝ^n`, and any shift `v ∈ ℝ^n`, for `m` independent
samples `(x₀, ..., x_{m-1})` from `μ = normalizedHausdorff s E` one has
`μ^⊗m {x : (∑ i, T_i(x_i)) + v ∈ E} = 0`. -/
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
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := normalizedHausdorff s E
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedHausdorff s E h0 hfin
  let B : Set (EuclideanSpace ℝ (Fin n)) := toMeasurable (Measure.hausdorffMeasure s) E
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ E
  have hBfin : Measure.hausdorffMeasure s B ≠ ⊤ := (measure_toMeasurable E).symm ▸ hfin
  have hσE : IsSigmaFiniteHausdorff s E := isSigmaFiniteHausdorff_of_ne_top hfin
  have hσB : IsSigmaFiniteHausdorff s B := isSigmaFiniteHausdorff_of_ne_top hBfin
  have : IsFiniteMeasure ((Measure.hausdorffMeasure s).restrict E) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
  have htwo :
      ∀ (S₁ S₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (w : EuclideanSpace ℝ (Fin n)),
        (μ.prod μ) {p | S₁ p.1 + S₂ p.2 + w ∈ B} = 0 := by
    intro S₁ S₂ w
    have hraw :=
      bilipschitz_sum_measure_zero hs E E B hσE hσE hσB
        S₁.antilipschitz S₁.toContinuousLinearMap.lipschitz S₂.antilipschitz
        S₂.toContinuousLinearMap.lipschitz w
    simp only [μ, normalizedHausdorff]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, hraw, mul_zero, mul_zero]
  have hind :
      ∀ r : ℕ,
        ∀ (Tr : Fin (r + 2) → (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)))
          (w : EuclideanSpace ℝ (Fin n)),
          (Measure.pi fun _ : Fin (r + 2) => μ)
            {x : Fin (r + 2) → EuclideanSpace ℝ (Fin n) |
              (∑ i : Fin (r + 2), Tr i (x i)) + w ∈ B} = 0 := by
    intro r
    induction r with
    | zero =>
      intro Tr w
      let eqv := MeasurableEquiv.piFinTwo fun _ : Fin 2 => EuclideanSpace ℝ (Fin n)
      have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin 2 => μ) (μ.prod μ) :=
        measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
      let Ev2 : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
        {p | Tr 0 p.1 + Tr 1 p.2 + w ∈ B}
      have hEv2m : MeasurableSet Ev2 :=
        ((((Tr 0).continuous.measurable.comp measurable_fst).add
          ((Tr 1).continuous.measurable.comp measurable_snd)).add measurable_const) hBm
      have hpre :
          {x : Fin 2 → EuclideanSpace ℝ (Fin n) | (∑ i : Fin 2, Tr i (x i)) + w ∈ B} =
            eqv ⁻¹' Ev2 := by
        ext x
        simp [Ev2, eqv, Fin.sum_univ_two]
      rw [hpre, hmp.measure_preimage hEv2m.nullMeasurableSet]
      exact htwo (Tr 0) (Tr 1) w
    | succ r ih =>
      intro Tr w
      let eqv :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((r + 2) + 1) => EuclideanSpace ℝ (Fin n)) 0
      have hmp :
          MeasurePreserving eqv
            (Measure.pi fun _ : Fin ((r + 2) + 1) => μ)
            (μ.prod (Measure.pi fun _ : Fin (r + 2) => μ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin ((r + 2) + 1) => μ) 0
      let Ev : Set (EuclideanSpace ℝ (Fin n) × (Fin (r + 2) → EuclideanSpace ℝ (Fin n))) :=
        {p | (∑ j : Fin (r + 2), Tr j.succ (p.2 j)) + (Tr 0 p.1 + w) ∈ B}
      have hEvm : MeasurableSet Ev := by
        have hsum_m :
            Measurable fun p :
                EuclideanSpace ℝ (Fin n) × (Fin (r + 2) → EuclideanSpace ℝ (Fin n)) =>
              ∑ j : Fin (r + 2), Tr j.succ (p.2 j) :=
          Finset.measurable_sum Finset.univ fun j _ =>
            (Tr j.succ).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
        exact (hsum_m.add (((Tr 0).continuous.measurable.comp measurable_fst).add
          measurable_const)) hBm
      have hpre :
          {x : Fin ((r + 2) + 1) → EuclideanSpace ℝ (Fin n) |
            (∑ i : Fin ((r + 2) + 1), Tr i (x i)) + w ∈ B} = eqv ⁻¹' Ev := by
        ext x
        change (∑ i : Fin ((r + 2) + 1), Tr i (x i)) + w ∈ B ↔
          (∑ j : Fin (r + 2), Tr j.succ (x j.succ)) + (Tr 0 (x 0) + w) ∈ B
        rw [Fin.sum_univ_succ]
        have heq :
            Tr 0 (x 0) + (∑ j : Fin (r + 2), Tr j.succ (x j.succ)) + w =
              (∑ j : Fin (r + 2), Tr j.succ (x j.succ)) + (Tr 0 (x 0) + w) := by abel
        rw [heq]
      rw [hpre, hmp.measure_preimage hEvm.nullMeasurableSet, Measure.prod_apply hEvm]
      have h0fn : ∀ x₀, (Measure.pi fun _ : Fin (r + 2) => μ) (Prod.mk x₀ ⁻¹' Ev) = 0 :=
        fun x₀ => ih (fun j => Tr j.succ) (Tr 0 x₀ + w)
      simp [h0fn]
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
  refine measure_mono_null
    (fun x hx => subset_toMeasurable (Measure.hausdorffMeasure s) E hx)
    (hind r T v)

/-- Iterated `m`-fold sum corollary: for every `m ≥ 2` and every non-integer-dimensional subset
`E ⊆ ℝ^n` with `0 < H^s(E) < ∞`, the sum `x₀ + ··· + x_{m-1}` of `m` independent samples from
`normalizedHausdorff s E` lands in `E` with probability `0`. -/
theorem iterated_sum_measure_zero {n : ℕ} {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (h0 : Measure.hausdorffMeasure s E ≠ 0)
    (hfin : Measure.hausdorffMeasure s E ≠ ⊤)
    {m : ℕ} (hm : 2 ≤ m) :
    (Measure.pi fun _ : Fin m => normalizedHausdorff s E)
      {x : Fin m → EuclideanSpace ℝ (Fin n) | (∑ i : Fin m, x i) ∈ E} = 0 := by
  simpa using
    iterated_linear_combination_measure_zero hs E h0 hfin hm
      (fun _ => ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) 0

/-! ### Section 6: Explicit Cantor non-vacuity and sharp integer dimension dichotomy -/

private noncomputable def cantorCorner {n m : ℕ} (lam : ℝ)
    (w : Fin m → Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ j : Fin m, if w j i then (1 - lam) * lam ^ j.val else 0

private def cantorCell {n m : ℕ} (lam : ℝ)
    (w : Fin m → Fin n → Bool) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) |
    ∀ i : Fin n, cantorCorner lam w i ≤ x i ∧ x i ≤ cantorCorner lam w i + lam ^ m}

private lemma cantorCell_prefix_subset {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {m M : ℕ} (hm : m ≤ M) (u : Fin M → Fin n → Bool) :
    cantorCell lam u ⊆ cantorCell lam (fun j : Fin m => u ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    intro x hx i
    exact hx i
  | succ d ih =>
    have hstep :
        cantorCell lam u ⊆
          cantorCell lam (fun j : Fin (m + d) => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
      intro x hx i
      let u' : Fin (m + d) → Fin n → Bool := fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hcorner :
          cantorCorner lam u i =
            cantorCorner lam u' i +
              (if u (Fin.last (m + d)) i then (1 - lam) * lam ^ (m + d) else 0) := by
        change (∑ j : Fin ((m + d) + 1), _) = _
        rw [Fin.sum_univ_castSucc]
        rfl
      obtain ⟨hlo, hhi⟩ := hx i
      change cantorCorner lam u i ≤ x i at hlo
      change x i ≤ cantorCorner lam u i + lam ^ (m + (d + 1)) at hhi
      have hpow_s : lam ^ (m + (d + 1)) = lam ^ (m + d) * lam := by
        rw [← Nat.add_assoc, pow_succ]
      rw [hcorner] at hlo
      rw [hcorner, hpow_s] at hhi
      cases hbit : u (Fin.last (m + d)) i
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, add_zero] at hlo hhi
        refine ⟨hlo, hhi.trans ?_⟩
        have : lam ^ (m + d) * lam ≤ lam ^ (m + d) * 1 :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)
        linarith
      · simp only [hbit, ↓reduceIte] at hlo hhi
        have hpos : 0 ≤ (1 - lam) * lam ^ (m + d) := mul_nonneg (by linarith) (by positivity)
        have htop : (1 - lam) * lam ^ (m + d) + lam ^ (m + d) * lam = lam ^ (m + d) := by ring
        exact ⟨by linarith, by linarith⟩
    exact hstep.trans (ih (Nat.le_add_right m d) (fun j : Fin (m + d) => u ⟨j.val, by omega⟩))

private lemma cantorCell_separated {n m : ℕ} {lam : ℝ} (h0 : 0 < lam) (h2 : lam < 1 / 2)
    {w₁ w₂ : Fin (m + 1) → Fin n → Bool} (hne : w₁ ≠ w₂)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cantorCell lam w₁) (hy : y ∈ cantorCell lam w₂) :
    (1 - 2 * lam) * lam ^ m ≤ dist x y := by
  have h1 : lam < 1 := by linarith
  have hex : ∃ t : ℕ, ∃ ht : t < m + 1, w₁ ⟨t, ht⟩ ≠ w₂ ⟨t, ht⟩ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j.val, j.isLt, hj⟩
  let t₀ : ℕ := Nat.find hex
  obtain ⟨ht₀, hwt₀⟩ := Nat.find_spec hex
  have hprefix :
      ∀ j : Fin t₀,
        w₁ ⟨j.val, lt_trans j.isLt ht₀⟩ = w₂ ⟨j.val, lt_trans j.isLt ht₀⟩ := by
    intro j
    by_contra hnej
    exact Nat.find_min hex j.isLt ⟨lt_trans j.isLt ht₀, hnej⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hwt₀
  have hx' := cantorCell_prefix_subset h0 h1 (Nat.succ_le_of_lt ht₀) w₁ hx i
  have hy' := cantorCell_prefix_subset h0 h1 (Nat.succ_le_of_lt ht₀) w₂ hy i
  set c₀ : ℝ :=
    ∑ j : Fin t₀, if w₁ ⟨j.val, lt_trans j.isLt ht₀⟩ i then (1 - lam) * lam ^ j.val else 0
  have hc1 :
      cantorCorner lam (fun j : Fin (t₀ + 1) => w₁ ⟨j.val, lt_of_lt_of_le j.isLt ht₀⟩) i =
        c₀ + if w₁ ⟨t₀, ht₀⟩ i then (1 - lam) * lam ^ t₀ else 0 := by
    simp [cantorCorner, c₀, Fin.sum_univ_castSucc, Fin.last]
  have hc2 :
      cantorCorner lam (fun j : Fin (t₀ + 1) => w₂ ⟨j.val, lt_of_lt_of_le j.isLt ht₀⟩) i =
        c₀ + if w₂ ⟨t₀, ht₀⟩ i then (1 - lam) * lam ^ t₀ else 0 := by
    simp only [cantorCorner, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hprefix j]
  rw [hc1, pow_succ] at hx'
  rw [hc2, pow_succ] at hy'
  have hgap_t₀ : (1 - 2 * lam) * lam ^ t₀ ≤ |x i - y i| := by
    have hgap0 : 0 < (1 - 2 * lam) * lam ^ t₀ := mul_pos (by linarith) (pow_pos h0 t₀)
    have hstep : (1 - 2 * lam) * lam ^ t₀ = (1 - lam) * lam ^ t₀ - lam ^ t₀ * lam := by ring
    cases hb1 : w₁ ⟨t₀, ht₀⟩ i <;> cases hb2 : w₂ ⟨t₀, ht₀⟩ i
    · exact absurd (hb1.trans hb2.symm) hi
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, add_zero] at hx' hy'
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, add_zero] at hx' hy'
      rw [abs_of_nonneg (by linarith)]
      linarith
    · exact absurd (hb1.trans hb2.symm) hi
  have ht₀m : t₀ ≤ m := Nat.lt_succ_iff.mp ht₀
  have hpow : lam ^ m ≤ lam ^ t₀ := pow_le_pow_of_le_one h0.le h1.le ht₀m
  calc
    (1 - 2 * lam) * lam ^ m ≤ (1 - 2 * lam) * lam ^ t₀ :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    _ ≤ |x i - y i| := hgap_t₀
    _ = ‖(x - y) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    _ = dist x y := (dist_eq_norm x y).symm

private lemma cantorCell_inter_nonempty {n M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (u : Fin M → Fin n → Bool) :
    (selfSimilarCantor n lam ∩ cantorCell lam u).Nonempty := by
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.equiv 2 (Fin n → ℝ) |>.symm fun i => cantorCorner lam u i
  have hxi : ∀ i : Fin n, x i = cantorCorner lam u i := fun _ => rfl
  refine ⟨x, ?_, fun i => ?_⟩
  · change x ∈ ⋂ m : ℕ, ⋃ w : Fin m → Fin n → Bool, cantorCell lam w
    refine mem_iInter.mpr fun m => ?_
    let w : Fin m → Fin n → Bool := fun j i =>
      if h : j.val < M then u ⟨j.val, h⟩ i else false
    refine mem_iUnion.mpr ⟨w, fun i => ?_⟩
    by_cases hmM : m ≤ M
    · have hw_eq :
          cantorCorner lam w i =
            ∑ j : Fin m,
              if u ⟨j.val, lt_of_lt_of_le j.isLt hmM⟩ i then (1 - lam) * lam ^ j.val else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val < M := lt_of_lt_of_le j.isLt hmM
        simp [w, hj]
      have hux : x ∈ cantorCell lam u := fun i' => by
        rw [hxi i']
        exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
      obtain ⟨hpre1, hpre2⟩ := cantorCell_prefix_subset h0 h1 hmM u hux i
      change cantorCorner lam w i ≤ x i ∧ x i ≤ cantorCorner lam w i + lam ^ m
      rw [hw_eq]
      exact ⟨hpre1, hpre2⟩
    · have hMm : M < m := lt_of_not_ge hmM
      have hcw : cantorCorner lam w i = cantorCorner lam u i := by
        have hsplit :
            (∑ j : Fin m, if w j i then (1 - lam) * lam ^ j.val else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < M),
                (if w j i then (1 - lam) * lam ^ j.val else 0) := by
          refine (Finset.sum_filter_of_ne fun j _ hne => ?_).symm
          by_cases hj : j.val < M
          · exact hj
          · exfalso; apply hne; simp [w, hj]
        change (∑ j : Fin m, if w j i then (1 - lam) * lam ^ j.val else 0) = _
        rw [hsplit]
        refine Finset.sum_bij (fun (j : Fin m) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin M))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun b _ => ⟨⟨b.val, lt_trans b.isLt hMm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
          (fun j hj => ?_)
        have hjlt : j.val < M := (Finset.mem_filter.mp hj).2
        simp [w, hjlt]
      rw [hxi i, hcw]
      exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  · rw [hxi i]
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

private lemma cantor_cover_lower_bound {n : ℕ} {s lam : ℝ}
    (hs0 : 0 < s) (hlam_pos : 0 < lam) (hlam_half : lam < 1 / 2)
    (hlam_s : lam ^ s = ((2 ^ n : ℕ) : ℝ)⁻¹)
    (hCcomp : IsCompact (selfSimilarCantor n lam))
    {ε : ℝ} (hε0 : 0 < ε)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (hUcov : selfSimilarCantor n lam ⊆ ⋃ j, U j)
    (hUdiam : ∀ j, Metric.ediam (U j) ≤ ENNReal.ofReal ((1 - 2 * lam) / 4)) :
    ENNReal.ofReal ((1 - 2 * lam) ^ s) ≤
      ENNReal.ofReal (1 + ε) * (∑' j, Metric.ediam (U j) ^ s) + ENNReal.ofReal ε := by
  have hlam1 : lam < 1 := by linarith
  set g : ℝ := 1 - 2 * lam
  have hgpos : 0 < g := by linarith
  -- Inflate each U j to a slightly larger open set V j with diameter < g.
  let dj : ℕ → ℝ := fun j => (Metric.ediam (U j)).toReal
  have hdj_le : ∀ j, dj j ≤ g / 4 := fun j =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hUdiam j)
  let ηj : ℕ → ℝ := fun j =>
    min (g / 4)
      (if dj j = 0 then
        (1 / 2) * (ε * ((1 / 2 : ℝ) ^ (j + 1))) ^ (1 / s)
      else
        (1 / 2) * (((1 + ε) ^ (1 / s) - 1) * dj j))
  have h1eps_gt : 1 < (1 + ε) ^ (1 / s) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hηj_pos : ∀ j, 0 < ηj j := by
    intro j
    refine lt_min (by positivity) ?_
    by_cases h0 : dj j = 0
    · simp only [h0, ↓reduceIte]
      positivity
    · simp only [h0, ↓reduceIte]
      have hdpos : 0 < dj j := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hsub : 0 < (1 + ε) ^ (1 / s) - 1 := by linarith
      positivity
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j =>
    ⋃ u ∈ U j, Metric.ball u (ηj j)
  have hVop : ∀ j, IsOpen (V j) := fun j =>
    isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hUV : ∀ j, U j ⊆ V j := fun j x hx =>
    mem_biUnion hx (Metric.mem_ball_self (hηj_pos j))
  have hVdiam_bound : ∀ j, ∀ x ∈ V j, ∀ y ∈ V j, dist x y ≤ dj j + 2 * ηj j := by
    intro j x hx y hy
    obtain ⟨ux, huxU, huxd⟩ := mem_iUnion₂.mp hx
    obtain ⟨uy, huyU, huyd⟩ := mem_iUnion₂.mp hy
    rw [Metric.mem_ball] at huxd huyd
    have hdT : Metric.ediam (U j) ≠ ⊤ :=
      lt_top_iff_ne_top.mp (lt_of_le_of_lt (hUdiam j) ENNReal.ofReal_lt_top)
    have hdu : dist ux uy ≤ dj j := by
      rw [dist_edist]
      exact ENNReal.toReal_mono hdT (Metric.edist_le_ediam_of_mem huxU huyU)
    have htri : dist x y ≤ dist x ux + dist ux uy + dist uy y :=
      (dist_triangle x uy y).trans (add_le_add (dist_triangle x ux uy) le_rfl)
    rw [dist_comm uy y] at htri
    linarith
  have hDj_pos : ∀ j, 0 < dj j + 2 * ηj j := fun j =>
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by linarith [hηj_pos j])
  have hDj_lt : ∀ j, dj j + 2 * ηj j < g := fun j => by
    have h1 := hdj_le j
    have h2 : ηj j ≤ g / 4 := min_le_left _ _
    linarith
  -- Extract a finite subcover J of C by compactness.
  obtain ⟨J, hJcov⟩ := hCcomp.elim_finite_subcover V hVop
    (hUcov.trans (iUnion_mono hUV))
  -- For each j ∈ J, pick m_j with g * lam^(m_j + 1) ≤ Dj < g * lam^(m_j).
  have hex_mj :
      ∀ j : ℕ, ∃ m : ℕ,
        g * lam ^ (m + 1) ≤ dj j + 2 * ηj j ∧ dj j + 2 * ηj j < g * lam ^ m := by
    intro j
    set Dj : ℝ := dj j + 2 * ηj j
    have hex : ∃ m : ℕ, g * lam ^ (m + 1) ≤ Dj := by
      have ht : Tendsto (fun m : ℕ => g * lam ^ (m + 1)) atTop (nhds 0) := by
        simpa using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam1).comp
            (tendsto_add_atTop_nat 1)).const_mul g
      obtain ⟨m, hm⟩ := ((tendsto_order.mp ht).2 Dj (hDj_pos j)).exists
      exact ⟨m, hm.le⟩
    let m₀ : ℕ := Nat.find hex
    refine ⟨m₀, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
    · rw [hm0, pow_zero, mul_one]
      exact hDj_lt j
    · have hprev := not_le.mp (Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one))
      have hsub1 : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hmpos
      rwa [hsub1] at hprev
  choose mj hmj_lo hmj_hi using hex_mj
  let M : ℕ := J.sup mj + 1
  have hmjM : ∀ j ∈ J, mj j + 1 ≤ M := fun j hj =>
    Nat.succ_le_succ (Finset.le_sup hj)
  -- Each active j ∈ J intersects at most one level-(mj j + 1) Cantor cell, containing at most
  -- 2^(n * (M - (mj j + 1))) level-M binary words.
  have hex_j_of :
      ∀ u : Fin M → Fin n → Bool,
        ∃ j : ℕ, j ∈ J ∧ (V j ∩ cantorCell lam u).Nonempty := by
    intro u
    obtain ⟨x, hxC, hxu⟩ := cantorCell_inter_nonempty hlam_pos hlam1 u
    obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.mp (hJcov hxC)
    exact ⟨j, hjJ, x, hxj, hxu⟩
  choose jOf hjOfJ hjOfNe using hex_j_of
  let touched : ℕ → Finset (Fin M → Fin n → Bool) := fun j =>
    Finset.univ.filter fun u => jOf u = j
  have hcard_touched :
      ∀ j ∈ J, (touched j).card ≤ 2 ^ (n * (M - (mj j + 1))) := by
    intro j hj
    by_cases hne : (touched j).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hju₀ : jOf u₀ = j := (Finset.mem_filter.mp hu₀).2
      obtain ⟨x₀, hx₀V, hx₀C⟩ := hju₀ ▸ hjOfNe u₀
      have hpre_eq :
          ∀ u ∈ touched j,
            (fun t : Fin (mj j + 1) => u ⟨t.val, lt_of_lt_of_le t.isLt (hmjM j hj)⟩) =
            (fun t : Fin (mj j + 1) => u₀ ⟨t.val, lt_of_lt_of_le t.isLt (hmjM j hj)⟩) := by
        intro u hu
        have hju : jOf u = j := (Finset.mem_filter.mp hu).2
        obtain ⟨x, hxV, hxC⟩ := hju ▸ hjOfNe u
        by_contra hneq
        have hsep :=
          cantorCell_separated hlam_pos hlam_half hneq
            (cantorCell_prefix_subset hlam_pos hlam1 (hmjM j hj) u hxC)
            (cantorCell_prefix_subset hlam_pos hlam1 (hmjM j hj) u₀ hx₀C)
        have hdist := hVdiam_bound j x hxV x₀ hx₀V
        have hlt := hmj_hi j
        linarith
      let tailMap :
          (Fin M → Fin n → Bool) → (Fin (M - (mj j + 1)) → Fin n → Bool) :=
        fun u t => u ⟨mj j + 1 + t.val, by have := hmjM j hj; omega⟩
      have hinj : Set.InjOn tailMap (touched j) := by
        intro u₁ hu₁ u₂ hu₂ hteq
        ext t i
        by_cases ht : t.val < mj j + 1
        · have hp := (hpre_eq u₁ hu₁).trans (hpre_eq u₂ hu₂).symm
          exact congrFun (congrFun hp ⟨t.val, ht⟩) i
        · have hsub : t.val - (mj j + 1) < M - (mj j + 1) := by omega
          have hval := congrFun (congrFun hteq ⟨t.val - (mj j + 1), hsub⟩) i
          have htM : t.val < M := t.isLt
          have hidx : (⟨mj j + 1 + (t.val - (mj j + 1)), by omega⟩ : Fin M) = t := by
            apply Fin.ext
            change mj j + 1 + (t.val - (mj j + 1)) = t.val
            omega
          simpa [tailMap, hidx] using hval
      calc
        (touched j).card ≤ Fintype.card (Fin (M - (mj j + 1)) → Fin n → Bool) :=
          Finset.card_le_card_of_injOn tailMap (fun _ _ => Finset.mem_univ _) hinj
        _ = 2 ^ (n * (M - (mj j + 1))) := by
          simp [← pow_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have huniv_sub : (Finset.univ : Finset (Fin M → Fin n → Bool)) ⊆ J.biUnion touched :=
    fun u _ => Finset.mem_biUnion.mpr
      ⟨jOf u, hjOfJ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcount :
      2 ^ (n * M) ≤ ∑ j ∈ J, 2 ^ (n * (M - (mj j + 1))) := by
    have hcu : Fintype.card (Fin M → Fin n → Bool) = 2 ^ (n * M) := by
      simp [← pow_mul]
    calc
      2 ^ (n * M) = (Finset.univ : Finset (Fin M → Fin n → Bool)).card := hcu.symm
      _ ≤ (J.biUnion touched).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ j ∈ J, (touched j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ J, 2 ^ (n * (M - (mj j + 1))) := Finset.sum_le_sum hcard_touched
  have hcount_real :
      g ^ s ≤ ∑ j ∈ J, (dj j + 2 * ηj j) ^ s := by
    have h1le : (1 : ℝ) ≤ ∑ j ∈ J, ((2 : ℝ) ^ n)⁻¹ ^ (mj j + 1) := by
      have hcast : ((2 ^ (n * M) : ℕ) : ℝ) ≤
          ∑ j ∈ J, ((2 ^ (n * (M - (mj j + 1))) : ℕ) : ℝ) := by
        exact_mod_cast hcount
      have hposM : (0 : ℝ) < ((2 ^ (n * M) : ℕ) : ℝ) := by positivity
      rw [← div_self hposM.ne']
      refine (div_le_div_of_nonneg_right hcast hposM.le).trans (le_of_eq ?_)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsplit : n * M = n * (M - (mj j + 1)) + n * (mj j + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hmjM j hj)]
      have hden_eq : ((2 ^ (n * M) : ℕ) : ℝ) =
          ((2 ^ (n * (M - (mj j + 1))) : ℕ) : ℝ) * (((2 : ℝ) ^ n) ^ (mj j + 1)) := by
        rw [hsplit, pow_add, Nat.cast_mul,
          Nat.cast_pow 2 (n * (mj j + 1)), Nat.cast_ofNat, pow_mul (2 : ℝ) n (mj j + 1)]
      rw [hden_eq, inv_pow]
      have hne1 : ((2 ^ (n * (M - (mj j + 1))) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_eq_div_div, div_self hne1, one_div]
    calc
      g ^ s = g ^ s * 1 := (mul_one _).symm
      _ ≤ g ^ s * ∑ j ∈ J, ((2 : ℝ) ^ n)⁻¹ ^ (mj j + 1) :=
        mul_le_mul_of_nonneg_left h1le (by positivity)
      _ = ∑ j ∈ J, (g * lam ^ (mj j + 1)) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.mul_rpow hgpos.le (by positivity)]
        congr 1
        have hl : ((2 : ℝ) ^ n)⁻¹ = lam ^ s := by
          rw [hlam_s, Nat.cast_pow, Nat.cast_ofNat]
        rw [hl, ← Real.rpow_natCast (lam ^ s), ← Real.rpow_mul hlam_pos.le,
          mul_comm s, Real.rpow_mul hlam_pos.le, Real.rpow_natCast]
      _ ≤ ∑ j ∈ J, (dj j + 2 * ηj j) ^ s :=
        Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (by positivity) (hmj_lo j) hs0.le
  -- Bound each (dj j + 2 * ηj j)^s by (1 + ε) * ediam(U j)^s + ε * (1/2)^(j + 1).
  have hDj_s :
      ∀ j : ℕ,
        ENNReal.ofReal ((dj j + 2 * ηj j) ^ s) ≤
          ENNReal.ofReal (1 + ε) * Metric.ediam (U j) ^ s +
            ENNReal.ofReal (ε * ((1 / 2 : ℝ) ^ (j + 1))) := by
    intro j
    by_cases h0 : dj j = 0
    · refine le_trans ?_ le_add_self
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : dj j + 2 * ηj j ≤ (ε * ((1 / 2 : ℝ) ^ (j + 1))) ^ (1 / s) := by
        have hm : ηj j ≤ (1 / 2) * (ε * ((1 / 2 : ℝ) ^ (j + 1))) ^ (1 / s) := by
          have hmr := min_le_right (g / 4)
            (if dj j = 0 then (1 / 2) * (ε * ((1 / 2 : ℝ) ^ (j + 1))) ^ (1 / s)
             else (1 / 2) * (((1 + ε) ^ (1 / s) - 1) * dj j))
          change ηj j ≤ _ at hmr
          rwa [if_pos h0] at hmr
        linarith
      calc
        (dj j + 2 * ηj j) ^ s ≤ ((ε * ((1 / 2 : ℝ) ^ (j + 1))) ^ (1 / s)) ^ s :=
          Real.rpow_le_rpow (hDj_pos j).le hle hs0.le
        _ = ε * ((1 / 2 : ℝ) ^ (j + 1)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
    · refine le_trans ?_ le_self_add
      have hdT : Metric.ediam (U j) ≠ ⊤ :=
        lt_top_iff_ne_top.mp (lt_of_le_of_lt (hUdiam j) ENNReal.ofReal_lt_top)
      have hdpos : 0 < dj j := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hed : Metric.ediam (U j) ^ s = ENNReal.ofReal (dj j ^ s) := by
        rw [← ENNReal.ofReal_rpow_of_pos hdpos]
        simp [dj, ENNReal.ofReal_toReal hdT]
      rw [hed, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : dj j + 2 * ηj j ≤ (1 + ε) ^ (1 / s) * dj j := by
        have hm : ηj j ≤ (1 / 2) * (((1 + ε) ^ (1 / s) - 1) * dj j) := by
          have hmr := min_le_right (g / 4)
            (if dj j = 0 then (1 / 2) * (ε * ((1 / 2 : ℝ) ^ (j + 1))) ^ (1 / s)
             else (1 / 2) * (((1 + ε) ^ (1 / s) - 1) * dj j))
          change ηj j ≤ _ at hmr
          rwa [if_neg h0] at hmr
        linarith
      calc
        (dj j + 2 * ηj j) ^ s ≤ ((1 + ε) ^ (1 / s) * dj j) ^ s :=
          Real.rpow_le_rpow (hDj_pos j).le hle hs0.le
        _ = (1 + ε) * dj j ^ s := by
          rw [Real.mul_rpow (by positivity) hdpos.le,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hgeom_eps :
      (∑' j : ℕ, ENNReal.ofReal (ε * ((1 / 2 : ℝ) ^ (j + 1)))) = ENNReal.ofReal ε := by
    have hterm :
        ∀ j : ℕ, ENNReal.ofReal (ε * ((1 / 2 : ℝ) ^ (j + 1))) =
          ENNReal.ofReal (ε / 2) * ((1 / 2 : ENNReal) ^ j) := by
      intro j
      have hhalf_e : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [pow_succ,
        show ε * ((1 / 2 : ℝ) ^ j * (1 / 2)) = (ε / 2) * ((1 / 2 : ℝ) ^ j) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), hhalf_e]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.sub_half ENNReal.one_ne_top]
    have hinv : ((1 / 2 : ENNReal))⁻¹ = ENNReal.ofReal 2 := by
      rw [one_div, inv_inv, ENNReal.ofReal_ofNat]
    rw [hinv, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    ENNReal.ofReal (g ^ s) ≤ ENNReal.ofReal (∑ j ∈ J, (dj j + 2 * ηj j) ^ s) :=
      ENNReal.ofReal_le_ofReal hcount_real
    _ = ∑ j ∈ J, ENNReal.ofReal ((dj j + 2 * ηj j) ^ s) :=
      ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity
    _ ≤ ∑ j ∈ J,
          (ENNReal.ofReal (1 + ε) * Metric.ediam (U j) ^ s +
            ENNReal.ofReal (ε * ((1 / 2 : ℝ) ^ (j + 1)))) :=
      Finset.sum_le_sum fun j _ => hDj_s j
    _ ≤ ∑' j : ℕ,
          (ENNReal.ofReal (1 + ε) * Metric.ediam (U j) ^ s +
            ENNReal.ofReal (ε * ((1 / 2 : ℝ) ^ (j + 1)))) :=
      ENNReal.sum_le_tsum J
    _ = ENNReal.ofReal (1 + ε) * (∑' j, Metric.ediam (U j) ^ s) + ENNReal.ofReal ε := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hgeom_eps]

/-- Formal non-vacuity: for every ambient dimension `n ≥ 1` and every `s ∈ (0, n)`, the compact
self-similar Cantor cube `C = selfSimilarCantor n (2^(-(n : ℝ) / s))` satisfies the explicit
two-sided Hausdorff measure bounds
`(1 - 2^(1 - n / s))^s ≤ H^s(C) ≤ n^(s / 2)`, hence `0 < H^s(C) < ∞`. -/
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
  intro lam
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos two_pos _
  have hlam_half : lam < 1 / 2 := by
    have hexp : -(n : ℝ) / s < -1 := by
      rw [div_lt_iff₀ hs0]
      linarith
    calc
      lam < (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
      _ = 1 / 2 := by norm_num
  have hlam1 : lam < 1 := by linarith
  have hlam_s : lam ^ s = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    simp only [lam]
    rw [← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hs0.ne', Real.rpow_neg two_pos.le,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  set g : ℝ := 1 - 2 * lam
  have hgpos : 0 < g := by linarith
  have hg_eq : g = 1 - (2 : ℝ) ^ (1 - (n : ℝ) / s) := by
    simp only [g, lam]
    congr 1
    rw [show (1 : ℝ) - (n : ℝ) / s = 1 + (-(n : ℝ) / s) by ring,
      Real.rpow_add two_pos, Real.rpow_one]
  let C : Set (EuclideanSpace ℝ (Fin n)) := selfSimilarCantor n lam
  have hCeq : C = ⋂ m : ℕ, ⋃ w : Fin m → Fin n → Bool, cantorCell lam w := rfl
  -- Part 1: Compactness of C (closed subset of closedBall 0 √n).
  have hCcl : IsClosed C := by
    rw [hCeq]
    refine isClosed_iInter fun m => isClosed_iUnion_of_finite fun w => ?_
    have heq : cantorCell lam w = ⋂ i : Fin n,
        {x : EuclideanSpace ℝ (Fin n) |
          cantorCorner lam w i ≤ x i ∧ x i ≤ cantorCorner lam w i + lam ^ m} := by
      ext x; simp [cantorCell]
    rw [heq]
    refine isClosed_iInter fun i => IsClosed.inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i))
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
  have hCbdd : C ⊆ Metric.closedBall 0 (Real.sqrt (n : ℝ)) := by
    intro x hx
    have hx0 : x ∈ ⋃ w : Fin 0 → Fin n → Bool, cantorCell lam w := mem_iInter.mp hx 0
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx0
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        (∑ i : Fin n, ‖x i‖ ^ 2) ≤ ∑ _i : Fin n, (1 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hw i
          simp only [cantorCorner, Finset.univ_eq_empty, Finset.sum_empty, pow_zero,
            zero_add] at hi
          rw [Real.norm_eq_abs]
          have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos zero_lt_one]; exact habs)
        _ = (n : ℝ) := by simp
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hCcomp : IsCompact C :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ))).of_isClosed_subset
      hCcl hCbdd
  -- Part 2: Upper bound H^s(C) ≤ n^(s / 2) via level-m cube covers.
  have hdiam_cell :
      ∀ (m : ℕ) (w : Fin m → Fin n → Bool),
        Metric.ediam (cantorCell lam w) ≤ ENNReal.ofReal (Real.sqrt (n : ℝ) * lam ^ m) := by
    intro m w
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * lam ^ m) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        (∑ i : Fin n, ‖(x - y) i‖ ^ 2) ≤ ∑ _i : Fin n, (lam ^ m) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hxi := hx i
          have hyi := hy i
          have habs : |x i - y i| ≤ lam ^ m := abs_le.mpr ⟨by linarith, by linarith⟩
          change ‖x i - y i‖ ^ 2 ≤ (lam ^ m) ^ 2
          rw [Real.norm_eq_abs]
          have hlp : 0 ≤ lam ^ m := pow_nonneg hlam_pos.le m
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hlp]; exact habs)
        _ = (n : ℝ) * (lam ^ m) ^ 2 := by simp
    exact le_of_sq_le_sq hsq (by positivity)
  have hub : Measure.hausdorffMeasure s C ≤ ENNReal.ofReal ((n : ℝ) ^ (s / 2)) := by
    have hrtend :
        Tendsto (fun m : ℕ => ENNReal.ofReal (Real.sqrt (n : ℝ) * lam ^ m))
          atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam1).const_mul
        (Real.sqrt (n : ℝ))
    have hstep :=
      Measure.hausdorffMeasure_le_liminf_sum s C
        (fun m : ℕ => ENNReal.ofReal (Real.sqrt (n : ℝ) * lam ^ m)) hrtend
        (fun (m : ℕ) (w : Fin m → Fin n → Bool) => cantorCell lam w)
        (Eventually.of_forall fun m w => hdiam_cell m w)
        (Eventually.of_forall fun m x hx => mem_iInter.mp hx m)
    refine hstep.trans ?_
    have hsum_m :
        ∀ m : ℕ,
          (∑ w : Fin m → Fin n → Bool, Metric.ediam (cantorCell lam w) ^ s) ≤
            ENNReal.ofReal ((n : ℝ) ^ (s / 2)) := by
      intro m
      have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      calc
        (∑ w : Fin m → Fin n → Bool, Metric.ediam (cantorCell lam w) ^ s) ≤
            ∑ _w : Fin m → Fin n → Bool,
              ENNReal.ofReal ((Real.sqrt (n : ℝ) * lam ^ m) ^ s) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
          exact ENNReal.rpow_le_rpow (hdiam_cell m w) hs0.le
        _ = ENNReal.ofReal
              ((((2 ^ (m * n) : ℕ) : ℝ)) * ((Real.sqrt (n : ℝ) * lam ^ m) ^ s)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n m,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((n : ℝ) ^ (s / 2)) := by
          congr 1
          rw [Real.mul_rpow hsqpos.le (by positivity),
            ← Real.rpow_natCast_mul hlam_pos.le, mul_comm (m : ℝ) s,
            Real.rpow_mul hlam_pos.le, Real.rpow_natCast, hlam_s, inv_pow,
            ← Nat.cast_pow, ← pow_mul, mul_comm n m]
          have hcancel :
              ((2 ^ (m * n) : ℕ) : ℝ) * (Real.sqrt (n : ℝ) ^ s * (((2 ^ (m * n) : ℕ) : ℝ))⁻¹) =
                Real.sqrt (n : ℝ) ^ s := by
            have hne : ((2 ^ (m * n) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hcancel, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div]
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨m, hm⟩ := hb.exists
    exact hm.trans (hsum_m m)
  -- Part 3: Lower bound (1 - 2^(1 - n / s))^s ≤ H^s(C) via compactness and finite counting.
  have hlb : ENNReal.ofReal (g ^ s) ≤ Measure.hausdorffMeasure s C := by
    have hcover :
        ∀ (ε : ℝ), 0 < ε → ε < 1 →
          ∀ U : ℕ → Set (EuclideanSpace ℝ (Fin n)),
            C ⊆ ⋃ j, U j →
            (∀ j, Metric.ediam (U j) ≤ ENNReal.ofReal (g / 4)) →
            ENNReal.ofReal (g ^ s) ≤
              ENNReal.ofReal (1 + ε) * (∑' j, Metric.ediam (U j) ^ s) + ENNReal.ofReal ε :=
      fun ε hε0 _ U hUcov hUdiam =>
        cantor_cover_lower_bound hs0 hlam_pos hlam_half hlam_s hCcomp hε0 U hUcov hUdiam
    have heps_all :
        ∀ m : ℕ,
          ENNReal.ofReal (g ^ s) ≤
            ENNReal.ofReal (1 + 1 / ((m : ℝ) + 2)) * Measure.hausdorffMeasure s C +
              ENNReal.ofReal (1 / ((m : ℝ) + 2)) := by
      intro m
      set ε : ℝ := 1 / ((m : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      by_cases htop : Measure.hausdorffMeasure s C = ⊤
      · have hne : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        simp [htop, ENNReal.mul_top hne]
      · have hinf_le :
            (⨅ (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : C ⊆ ⋃ j, U j)
              (_ : ∀ j, Metric.ediam (U j) ≤ ENNReal.ofReal (g / 4)),
              ∑' j, Metric.ediam (U j) ^ s) ≤ Measure.hausdorffMeasure s C := by
          rw [Measure.hausdorffMeasure_apply]
          refine le_iSup_of_le (ENNReal.ofReal (g / 4))
            (le_iSup_of_le (ENNReal.ofReal_pos.mpr (by positivity)) ?_)
          refine le_iInf fun U => le_iInf fun h1 => le_iInf fun h2 => ?_
          refine (iInf₂_le U h1).trans (iInf_le_of_le h2 (ENNReal.tsum_le_tsum fun j => ?_))
          by_cases hne : (U j).Nonempty
          · simp [hne, Metric.ediam]
          · rw [not_nonempty_iff_eq_empty.mp hne]
            simp [ENNReal.zero_rpow_of_pos hs0]
        have hstep :
            ∀ m' : ℕ,
              ENNReal.ofReal (g ^ s) ≤
                ENNReal.ofReal (1 + ε) *
                  (Measure.hausdorffMeasure s C + ENNReal.ofReal (1 / ((m' : ℝ) + 2))) +
                ENNReal.ofReal ε := by
          intro m'
          have hlt' :
              (⨅ (U' : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : C ⊆ ⋃ j, U' j)
                (_ : ∀ j, Metric.ediam (U' j) ≤ ENNReal.ofReal (g / 4)),
                ∑' j, Metric.ediam (U' j) ^ s) <
              Measure.hausdorffMeasure s C + ENNReal.ofReal (1 / ((m' : ℝ) + 2)) :=
            lt_of_le_of_lt hinf_le
              (ENNReal.lt_add_right htop ((ENNReal.ofReal_pos.mpr (by positivity)).ne'))
          simp only [iInf_lt_iff] at hlt'
          obtain ⟨U', hU'cov, hU'diam, hU'lt⟩ := hlt'
          exact (hcover ε hε0 hε1 U' hU'cov hU'diam).trans
            (add_le_add (mul_le_mul_right hU'lt.le _) le_rfl)
        have htend' :
            Tendsto
              (fun m' : ℕ =>
                ENNReal.ofReal (1 + ε) *
                  (Measure.hausdorffMeasure s C + ENNReal.ofReal (1 / ((m' : ℝ) + 2))) +
                ENNReal.ofReal ε)
              atTop
              (nhds
                (ENNReal.ofReal (1 + ε) * Measure.hausdorffMeasure s C + ENNReal.ofReal ε)) := by
          have h0' :
              Tendsto (fun m' : ℕ => ENNReal.ofReal (1 / ((m' : ℝ) + 2))) atTop (nhds 0) := by
            rw [← ENNReal.ofReal_zero]
            exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (by
                simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
                  one_add_one_eq_two]
          using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
          have h1' := (tendsto_const_nhds (x := Measure.hausdorffMeasure s C)).add h0'
          rw [add_zero] at h1'
          have h2' :=
            ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + ε)) h1'
              (Or.inr ENNReal.ofReal_ne_top)
          exact h2'.add tendsto_const_nhds
        exact ge_of_tendsto htend' (Eventually.of_forall hstep)
    have hfinC : Measure.hausdorffMeasure s C ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
    have htend :
        Tendsto
          (fun m : ℕ =>
            ENNReal.ofReal (1 + 1 / ((m : ℝ) + 2)) * Measure.hausdorffMeasure s C +
              ENNReal.ofReal (1 / ((m : ℝ) + 2)))
          atTop (nhds (Measure.hausdorffMeasure s C)) := by
      have h0' : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (nhds 0) :=
        (by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two]
          using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      have h1' :
          Tendsto (fun m : ℕ => ENNReal.ofReal (1 + 1 / ((m : ℝ) + 2))) atTop (nhds 1) := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0'
      have h2' :
          Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 2))) atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0'
      have hmul := ENNReal.Tendsto.mul_const h1' (Or.inr hfinC)
      rw [one_mul] at hmul
      simpa using hmul.add h2'
    exact ge_of_tendsto htend (Eventually.of_forall heps_all)
  have hlo' :
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - (n : ℝ) / s)) ^ s) ≤
        Measure.hausdorffMeasure s C := hg_eq ▸ hlb
  have hne0 : Measure.hausdorffMeasure s C ≠ 0 := by
    have hpos : (0 : ENNReal) < ENNReal.ofReal (g ^ s) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hgpos s)
    exact (lt_of_lt_of_le hpos hlb).ne'
  have hneT : Measure.hausdorffMeasure s C ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  exact ⟨hCcomp, hlo', hub, hne0, hneT⟩

/-- One-dimensional Lebesgue calculation: for `x, y` in `[-1, 1]`, the planar Lebesgue measure of
`{(x, y) ∈ [-1, 1]^2 : x + y ∈ [-1, 1]}` is `3`, so the uniform additive return probability on
`[-1, 1]` is `3 / 4`. -/
private lemma real_Icc_sum_prob_eq :
    let I : Set ℝ := Icc (-1 : ℝ) 1
    let ν : Measure ℝ := ((2 : ENNReal))⁻¹ • volume.restrict I
    (ν.prod ν) {p : ℝ × ℝ | p.1 + p.2 ∈ I} = (3 : ENNReal) / 4 := by
  intro I ν
  have hIvol : (volume : Measure ℝ) I = 2 := by
    rw [Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hIvol]
      exact ENNReal.ofNat_lt_top⟩
  have hSm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ I} :=
    (measurable_fst.add measurable_snd) measurableSet_Icc
  have hraw :
      ((volume.restrict I).prod (volume.restrict I)) {p : ℝ × ℝ | p.1 + p.2 ∈ I} = 3 := by
    rw [Measure.prod_apply_symm hSm]
    have hslice :
        ∀ y ∈ I, (volume.restrict I) {x : ℝ | x + y ∈ I} = ENNReal.ofReal (2 - |y|) := by
      intro y ⟨hylo, hyhi⟩
      have hm : MeasurableSet {x : ℝ | x + y ∈ I} :=
        (measurable_id.add measurable_const) measurableSet_Icc
      rw [Measure.restrict_apply hm]
      by_cases hy0 : 0 ≤ y
      · have heq : {x : ℝ | x + y ∈ I} ∩ I = Icc (-1) (1 - y) := by
          ext x
          simp only [I, mem_inter_iff, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, _⟩
            exact ⟨h3, by linarith⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩
        rw [heq, Real.volume_Icc, abs_of_nonneg hy0]
        congr 1
        ring
      · have hyneg : y < 0 := lt_of_not_ge hy0
        have heq : {x : ℝ | x + y ∈ I} ∩ I = Icc (-1 - y) 1 := by
          ext x
          simp only [I, mem_inter_iff, mem_Icc]
          constructor
          · rintro ⟨⟨h1, _⟩, _, h4⟩
            exact ⟨by linarith, h4⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨by linarith, by linarith⟩, by linarith, h2⟩
        rw [heq, Real.volume_Icc, abs_of_neg hyneg]
        congr 1
        ring
    have hcong :
        (∫⁻ y in I, (volume.restrict I) ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ I})) =
          ∫⁻ y in I, ENNReal.ofReal (2 - |y|) :=
      setLIntegral_congr_fun measurableSet_Icc fun y hy => hslice y hy
    rw [hcong]
    -- Split [-1, 1] into Iio 0 ∩ [-1, 1] = Ico (-1) 0 and Icc 0 1; use reflection y ↦ 1 - y.
    have hsplit_set : I = Ico (-1 : ℝ) 0 ∪ Icc 0 1 := by
      ext y
      simp only [I, mem_Icc, mem_union, mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        by_cases h0 : y < 0
        · exact Or.inl ⟨h1, h0⟩
        · exact Or.inr ⟨le_of_not_gt h0, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Ico (-1 : ℝ) 0) (Icc 0 1) :=
      Set.disjoint_left.mpr fun y hy1 hy2 => (lt_of_lt_of_le hy1.2 hy2.1).false
    rw [hsplit_set, lintegral_union measurableSet_Icc hdisj]
    have hleft :
        (∫⁻ y in Ico (-1 : ℝ) 0, ENNReal.ofReal (2 - |y|)) =
          ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + y) := by
      have hshift :
          (∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (1 + y)) =
            ∫⁻ y in Ico (0 : ℝ) 1, ENNReal.ofReal (1 + y) := by
        have hu : Icc (0 : ℝ) 1 = Ico (0 : ℝ) 1 ∪ {1} := Ico_union_right zero_le_one |>.symm
        rw [hu, lintegral_union (measurableSet_singleton 1)
          (Set.disjoint_singleton_right.mpr fun h => h.2.false)]
        simp
      rw [hshift]
      have hmp : MeasurePreserving (fun y : ℝ => y + (-1)) volume volume :=
        measurePreserving_add_right volume (-1 : ℝ)
      have hpre : (fun y : ℝ => y + (-1)) ⁻¹' Ico (-1 : ℝ) 0 = Ico (0 : ℝ) 1 := by
        ext y
        simp only [mem_preimage, mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hind_eq :
          (∫⁻ y in Ico (-1 : ℝ) 0, ENNReal.ofReal (2 - |y|)) =
            ∫⁻ y, (Ico (-1 : ℝ) 0).indicator (fun z => ENNReal.ofReal (2 - |z|)) (y + (-1)) := by
        rw [← lintegral_indicator measurableSet_Ico]
        exact (hmp.lintegral_comp
          ((ENNReal.continuous_ofReal.comp
            (continuous_const.sub continuous_abs)).measurable.indicator measurableSet_Ico)).symm
      rw [hind_eq, ← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ico (0 : ℝ) 1
      · have hy' : y + (-1) ∈ Ico (-1 : ℝ) 0 := by
          simp only [mem_Ico] at hy ⊢; constructor <;> linarith
        simp only [indicator_of_mem hy, indicator_of_mem hy']
        rw [abs_of_neg hy'.2]
        congr 1
        ring
      · have hy' : y + (-1) ∉ Ico (-1 : ℝ) 0 := fun h => hy (hpre ▸ h)
        simp [indicator_of_notMem hy, indicator_of_notMem hy']
    have hright :
        (∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (2 - |y|)) =
          ∫⁻ y in Icc (0 : ℝ) 1, ENNReal.ofReal (2 - y) :=
      setLIntegral_congr_fun measurableSet_Icc fun y hy => by rw [abs_of_nonneg hy.1]
    have hm_left : Measurable (fun y : ℝ => ENNReal.ofReal (1 + y)) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.add measurable_id)
    rw [hleft, hright, ← lintegral_add_left hm_left]
    have hsum3 :
        (∫⁻ y in Icc (0 : ℝ) 1, (ENNReal.ofReal (1 + y) + ENNReal.ofReal (2 - y))) =
          ∫⁻ _y in Icc (0 : ℝ) 1, (3 : ENNReal) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      rw [← ENNReal.ofReal_add (by linarith [hy.1]) (by linarith [hy.2])]
      norm_num
    rw [hsum3, setLIntegral_const, Real.volume_Icc]
    norm_num
  simp only [ν]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, hraw, ← mul_assoc, ← ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), show (2 : ENNReal) * 2 = 4 by norm_num,
    ENNReal.div_eq_inv_mul]

/-- Exact coordinate-product calculation for the uniform cube measure on `Fin k → ℝ`. -/
private lemma pi_Icc_sum_prob_eq (k : ℕ) :
    let Q : Set (Fin k → ℝ) := univ.pi fun _ : Fin k => Icc (-1 : ℝ) 1
    let μQ : Measure (Fin k → ℝ) := (volume Q)⁻¹ • volume.restrict Q
    (μQ.prod μQ) {p : (Fin k → ℝ) × (Fin k → ℝ) | p.1 + p.2 ∈ Q} =
      ((3 : ENNReal) / 4) ^ k := by
  intro Q μQ
  let I : Set ℝ := Icc (-1 : ℝ) 1
  let ν : Measure ℝ := ((2 : ENNReal))⁻¹ • volume.restrict I
  have hIvol : (volume : Measure ℝ) I = 2 := by rw [Real.volume_Icc]; norm_num
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hIvol]
      exact ENNReal.ofNat_lt_top⟩
  have : IsProbabilityMeasure ν :=
    ⟨by
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, hIvol]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hμQ_eq : μQ = Measure.pi fun _ : Fin k => ν := by
    have hv : (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ : Fin k => volume := rfl
    have hvolQ : (volume : Measure (Fin k → ℝ)) Q = (2 : ENNReal) ^ k := by
      rw [hv, Measure.pi_pi]
      calc
        (∏ _i : Fin k, (volume : Measure ℝ) I) = ∏ _i : Fin k, (2 : ENNReal) :=
          Finset.prod_congr rfl fun _ _ => hIvol
        _ = (2 : ENNReal) ^ k := by simp
    have hrestr :
        (volume : Measure (Fin k → ℝ)).restrict Q =
          Measure.pi fun _ : Fin k => (volume : Measure ℝ).restrict I := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hinter : univ.pi t ∩ Q = univ.pi fun i => t i ∩ I := by
        ext x
        simp only [Q, mem_inter_iff, mem_univ_pi]
        exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
      rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), hinter, hv, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ => (Measure.restrict_apply (ht i)).symm
    symm
    refine Measure.pi_eq fun t ht => ?_
    simp only [μQ, hvolQ, hrestr, Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ν,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.inv_pow]
  rw [hμQ_eq]
  change ((Measure.pi fun _ : Fin k => ν).prod (Measure.pi fun _ : Fin k => ν))
    {p : (Fin k → ℝ) × (Fin k → ℝ) | p.1 + p.2 ∈ univ.pi fun _ : Fin k => I} = _
  clear Q μQ hμQ_eq
  induction k with
  | zero =>
    have huniv :
        {p : (Fin 0 → ℝ) × (Fin 0 → ℝ) |
          p.1 + p.2 ∈ (univ.pi fun _ : Fin 0 => I)} = univ := by
      ext p; simp
    rw [huniv, measure_univ, pow_zero]
  | succ k ih =>
    let μk' : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => ν
    let μs : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ : Fin (k + 1) => ν
    let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp₁ : MeasurePreserving e₁ μs (ν.prod μk') :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0
    let S₁ : Set (ℝ × ℝ) := {q | q.1 + q.2 ∈ I}
    let Sk : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
      {q | q.1 + q.2 ∈ univ.pi fun _ : Fin k => I}
    let Ssucc : Set ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) :=
      {p | p.1 + p.2 ∈ univ.pi fun _ : Fin (k + 1) => I}
    have hS₁m : MeasurableSet S₁ := (measurable_fst.add measurable_snd) measurableSet_Icc
    have hSkm : MeasurableSet Sk :=
      (measurable_fst.add measurable_snd) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    have hSsm : MeasurableSet Ssucc :=
      (measurable_fst.add measurable_snd) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    have hslice_x :
        ∀ x : Fin (k + 1) → ℝ,
          μs (Prod.mk x ⁻¹' Ssucc) =
            ν (Prod.mk (e₁ x).1 ⁻¹' S₁) * μk' (Prod.mk (e₁ x).2 ⁻¹' Sk) := by
      intro x
      have hA : MeasurableSet (Prod.mk (e₁ x).1 ⁻¹' S₁) := measurable_prodMk_left hS₁m
      have hB : MeasurableSet (Prod.mk (e₁ x).2 ⁻¹' Sk) := measurable_prodMk_left hSkm
      have hpre_y :
          Prod.mk x ⁻¹' Ssucc =
            e₁ ⁻¹' ((Prod.mk (e₁ x).1 ⁻¹' S₁) ×ˢ (Prod.mk (e₁ x).2 ⁻¹' Sk)) := by
        ext y
        constructor
        · intro h
          exact ⟨h 0 trivial, fun j _ => h j.succ trivial⟩
        · rintro ⟨h0, hs'⟩ i _
          exact Fin.cases h0 (fun j => hs' j trivial) i
      rw [hpre_y, hmp₁.measure_preimage (hA.prod hB).nullMeasurableSet, Measure.prod_prod]
    change (μs.prod μs) Ssucc = _
    rw [Measure.prod_apply hSsm]
    simp_rw [hslice_x]
    have hf1 : Measurable fun a : ℝ => ν (Prod.mk a ⁻¹' S₁) := measurable_measure_prodMk_left hS₁m
    have hf2 : Measurable fun b : Fin k → ℝ => μk' (Prod.mk b ⁻¹' Sk) :=
      measurable_measure_prodMk_left hSkm
    have hfm : Measurable (fun z : ℝ × (Fin k → ℝ) =>
        ν (Prod.mk z.1 ⁻¹' S₁) * μk' (Prod.mk z.2 ⁻¹' Sk)) :=
      (hf1.comp measurable_fst).mul (hf2.comp measurable_snd)
    have hcomp := hmp₁.lintegral_comp hfm
    rw [hcomp, lintegral_prod _ hfm.aemeasurable]
    simp_rw [lintegral_const_mul _ hf2]
    rw [lintegral_mul_const _ hf1, ← Measure.prod_apply hS₁m, ← Measure.prod_apply hSkm,
      real_Icc_sum_prob_eq, ih, pow_succ']

/-- Exact integer-dimension witness theorem: for every `n : ℕ` and every integer `k ≤ n`, the
compact embedded `k`-cube `E = embeddedCube n k = [-1, 1]^k × {0}^(n - k)` satisfies
`0 < H^k(E) < ∞`, and for independent samples `x, y` from `μ = normalizedHausdorff k E` the
additive return probability is strictly positive and equals `((3 : ENNReal) / 4)^k`. -/
theorem embeddedCube_sum_prob_eq {n k : ℕ} (hk : k ≤ n) :
    IsCompact (embeddedCube n k) ∧
      MeasurableSet (embeddedCube n k) ∧
      Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) ≠ 0 ∧
      Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) ≠ ⊤ ∧
      ((normalizedHausdorff (k : ℝ) (embeddedCube n k)).prod
        (normalizedHausdorff (k : ℝ) (embeddedCube n k)))
          {p | p.1 + p.2 ∈ embeddedCube n k} = ((3 : ENNReal) / 4) ^ k := by
  -- Isometric linear embedding ι : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n).
  let ι : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun y =>
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i =>
      if h : i.val < k then y ⟨i.val, h⟩ else 0
  have hι_apply :
      ∀ (y : EuclideanSpace ℝ (Fin k)) (i : Fin n),
        ι y i = if h : i.val < k then y ⟨i.val, h⟩ else 0 := fun _ _ => rfl
  have hι_add : ∀ y₁ y₂, ι (y₁ + y₂) = ι y₁ + ι y₂ := by
    intro y₁ y₂
    ext i
    simp only [hι_apply, PiLp.add_apply]
    split_ifs <;> simp
  have hι_iso : Isometry ι := by
    refine Isometry.of_dist_eq fun y₁ y₂ => ?_
    simp only [dist_eq_norm, EuclideanSpace.norm_eq]
    congr 1
    have hsplit :
        (∑ i : Fin n, ‖(ι y₁ - ι y₂) i‖ ^ 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), ‖(ι y₁ - ι y₂) i‖ ^ 2 := by
      refine (Finset.sum_filter_of_ne fun i _ hne => ?_).symm
      by_cases hi : i.val < k
      · exact hi
      · exfalso; apply hne; simp [PiLp.sub_apply, hι_apply, hi]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => ?_)
    have hilt : i.val < k := (Finset.mem_filter.mp hi).2
    simp [PiLp.sub_apply, hι_apply, hilt]
  let Qk : Set (EuclideanSpace ℝ (Fin k)) :=
    {y : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, y j ∈ Icc (-1 : ℝ) 1}
  have hι_img : ι '' Qk = embeddedCube n k := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i hi => by simpa [hι_apply, hi] using hy ⟨i.val, hi⟩,
        fun i hi => by have : ¬ i.val < k := not_lt.mpr hi; simp [hι_apply, this]⟩
    · rintro ⟨h1, h2⟩
      let y : EuclideanSpace ℝ (Fin k) :=
        (WithLp.equiv 2 (Fin k → ℝ)).symm fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
      refine ⟨y, fun j => h1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ j.isLt, ?_⟩
      ext i
      by_cases hi : i.val < k
      · simp [hι_apply, hi, y]
      · simp [hι_apply, hi, h2 i (le_of_not_gt hi)]
  -- Qk is compact and has nonempty interior (ball 0 1 ⊆ Qk), so 0 < H^k(Qk) < ∞.
  let e : EuclideanSpace ℝ (Fin k) ≃ₜ (Fin k → ℝ) :=
    (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph
  let Qpi : Set (Fin k → ℝ) := univ.pi fun _ : Fin k => Icc (-1 : ℝ) 1
  have hQeq : Qk = e ⁻¹' Qpi := by
    ext y
    simp only [Qk, Qpi, mem_preimage, mem_univ_pi]
    rfl
  have hQpicomp : IsCompact Qpi := isCompact_univ_pi fun _ => isCompact_Icc
  have hQkcomp : IsCompact Qk := by
    rw [hQeq]
    exact e.symm.isCompact_preimage.mp (by simpa using hQpicomp)
  have hEcomp : IsCompact (embeddedCube n k) := hι_img ▸ hQkcomp.image hι_iso.continuous
  have hEm : MeasurableSet (embeddedCube n k) := hEcomp.isClosed.measurableSet
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) = (k : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  let νk : Measure (EuclideanSpace ℝ (Fin k)) := Measure.hausdorffMeasure (k : ℝ)
  have : Measure.IsAddHaarMeasure νk := by
    change Measure.IsAddHaarMeasure
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin k)))
    rw [← hfinrank]
    exact inferInstance
  have hQk0 : νk Qk ≠ 0 := by
    have hopen_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆ Qk := by
      intro y hy j
      have hlt : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hy
      have hj : |y j| ≤ 1 := by
        calc
          |y j| = ‖y j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖y‖ := PiLp.norm_apply_le y j
          _ ≤ 1 := hlt.le
      exact abs_le.mp hj
    exact (lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos νk (Metric.nonempty_ball.mpr zero_lt_one))
      (measure_mono hopen_sub)).ne'
  have hQkfin : νk Qk ≠ ⊤ := hQkcomp.measure_lt_top.ne
  have hEmeas :
      Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) = νk Qk := by
    rw [← hι_img]
    exact hι_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k)) Qk
  have hE0 : Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) ≠ 0 := hEmeas.symm ▸ hQk0
  have hEfin : Measure.hausdorffMeasure (k : ℝ) (embeddedCube n k) ≠ ⊤ := hEmeas.symm ▸ hQkfin
  -- Identify normalizedHausdorff k (embeddedCube n k) with (normalizedHausdorff k Qk).map ι.
  have hmap_norm :
      normalizedHausdorff (k : ℝ) (embeddedCube n k) =
        (normalizedHausdorff (k : ℝ) Qk).map ι := by
    have hmap_H :
        (νk.restrict Qk).map ι =
          (Measure.hausdorffMeasure (k : ℝ)).restrict (embeddedCube n k) := by
      ext S hSm
      rw [Measure.map_apply hι_iso.continuous.measurable hSm,
        Measure.restrict_apply (hι_iso.continuous.measurable hSm),
        Measure.restrict_apply hSm, ← hι_img,
        ← hι_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k)) (ι ⁻¹' S ∩ Qk)]
      congr 1
      ext x
      constructor
      · rintro ⟨y, ⟨hyS, hyQ⟩, rfl⟩
        exact ⟨hyS, y, hyQ, rfl⟩
      · rintro ⟨hxS, y, hyQ, rfl⟩
        exact ⟨y, ⟨hxS, hyQ⟩, rfl⟩
    simp only [normalizedHausdorff, hEmeas, ← hmap_H]
    rw [Measure.map_smul]; exact hι_iso.continuous.aemeasurable
  -- Push νk forward along the additive homeomorphism e to Fin k → ℝ and invoke Haar uniqueness.
  let νpi : Measure (Fin k → ℝ) := νk.map e
  have hνpi_add : Measure.IsAddLeftInvariant νpi := by
    refine ⟨fun a => ?_⟩
    ext S hSm
    rw [Measure.map_apply (measurable_const_add a) hSm,
      Measure.map_apply e.continuous.measurable ((measurable_const_add a) hSm),
      Measure.map_apply e.continuous.measurable hSm]
    have hpre : e ⁻¹' ((fun z => a + z) ⁻¹' S) = (fun y => e.symm a + y) ⁻¹' (e ⁻¹' S) := by
      ext y
      change e y ∈ (fun z => a + z) ⁻¹' S ↔ e (e.symm a + y) ∈ S
      have hadd : e (e.symm a + y) = a + e y := by
        ext j
        change (e.symm a + y) j = a j + y j
        simp [e]
      rw [hadd]
      rfl
    rw [hpre, measure_preimage_add]
  have : Measure.IsAddLeftInvariant νpi := hνpi_add
  have : IsFiniteMeasureOnCompacts νpi := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply e.continuous.measurable hK.isClosed.measurableSet]
    have hKc : IsCompact (e ⁻¹' K) := e.isCompact_preimage.mpr hK
    exact hKc.measure_lt_top
  have hsmul : νpi = Measure.addHaarScalarFactor νpi volume • (volume : Measure (Fin k → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul νpi volume
  set c : NNReal := Measure.addHaarScalarFactor νpi volume
  have hνpiQ : νpi Qpi = νk Qk := by
    rw [Measure.map_apply e.continuous.measurable hQpicomp.isClosed.measurableSet, ← hQeq]
  have hc0 : (c : ENNReal) ≠ 0 := by
    intro hz
    apply hQk0
    rw [← hνpiQ, hsmul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hz, zero_mul]
  have hcT : (c : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hnorm_pi :
      (normalizedHausdorff (k : ℝ) Qk).map e =
        (volume Qpi)⁻¹ • (volume : Measure (Fin k → ℝ)).restrict Qpi := by
    have hrestr_map : (νk.restrict Qk).map e = νpi.restrict Qpi := by
      ext S hSm
      rw [Measure.map_apply e.continuous.measurable hSm,
        Measure.restrict_apply (e.continuous.measurable hSm),
        Measure.restrict_apply hSm,
        Measure.map_apply e.continuous.measurable (hSm.inter hQpicomp.isClosed.measurableSet),
        preimage_inter, ← hQeq]
    dsimp only [normalizedHausdorff]; rw [Measure.map_smul (hf := e.continuous.aemeasurable)]
    change (νk Qk)⁻¹ • (νk.restrict Qk).map e = _
    have hsmul' : νpi = (c : ENNReal) • (volume : Measure (Fin k → ℝ)) := by
      ext S hSm
      rw [hsmul, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def]
    rw [hrestr_map, ← hνpiQ, hsmul', Measure.smul_apply, smul_eq_mul,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT), Measure.restrict_smul, smul_smul,
      mul_comm (c : ENNReal)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc0 hcT, mul_one]
  -- Pull back the exact (3 / 4)^k return probability along e and ι.
  let μk : Measure (EuclideanSpace ℝ (Fin k)) := normalizedHausdorff (k : ℝ) Qk
  let μpi : Measure (Fin k → ℝ) :=
    (volume Qpi)⁻¹ • (volume : Measure (Fin k → ℝ)).restrict Qpi
  have : IsProbabilityMeasure μk := isProbabilityMeasure_normalizedHausdorff (k : ℝ) Qk hQk0 hQkfin
  have hvolQ : (volume : Measure (Fin k → ℝ)) Qpi = (2 : ENNReal) ^ k := by
    change (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) Qpi = _
    rw [Measure.pi_pi]
    have h1 : (volume : Measure ℝ) (Icc (-1 : ℝ) 1) = 2 := by rw [Real.volume_Icc]; norm_num
    calc
      (∏ _i : Fin k, (volume : Measure ℝ) (Icc (-1 : ℝ) 1)) = ∏ _i : Fin k, (2 : ENNReal) :=
        Finset.prod_congr rfl fun _ _ => h1
      _ = (2 : ENNReal) ^ k := by simp
  have : IsProbabilityMeasure μpi :=
    ⟨by
      simp only [μpi, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, hvolQ]
      exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))⟩
  have hprob_E :
      ((normalizedHausdorff (k : ℝ) (embeddedCube n k)).prod
        (normalizedHausdorff (k : ℝ) (embeddedCube n k)))
          {p | p.1 + p.2 ∈ embeddedCube n k} = ((3 : ENNReal) / 4) ^ k := by
    have hmap_norm' : normalizedHausdorff (k : ℝ) (embeddedCube n k) = μk.map ι := hmap_norm
    have hpm_ι : (μk.map ι).prod (μk.map ι) = (μk.prod μk).map (Prod.map ι ι) :=
      Measure.map_prod_map μk μk hι_iso.continuous.measurable hι_iso.continuous.measurable
    have hSEm :
        MeasurableSet
          {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            p.1 + p.2 ∈ embeddedCube n k} :=
      (measurable_fst.add measurable_snd) hEm
    rw [hmap_norm', hpm_ι,
      Measure.map_apply (hι_iso.continuous.measurable.prodMap hι_iso.continuous.measurable) hSEm]
    have hpre_ι :
        Prod.map ι ι ⁻¹' {p | p.1 + p.2 ∈ embeddedCube n k} =
          {q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) | q.1 + q.2 ∈ Qk} := by
      ext q
      change ι q.1 + ι q.2 ∈ embeddedCube n k ↔ q.1 + q.2 ∈ Qk
      rw [← hι_add, ← hι_img]
      exact ⟨fun ⟨y, hy, heq⟩ => hι_iso.injective heq ▸ hy, fun h => ⟨q.1 + q.2, h, rfl⟩⟩
    rw [hpre_ι]
    have hpre_e :
        {q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) | q.1 + q.2 ∈ Qk} =
          Prod.map e e ⁻¹' {r : (Fin k → ℝ) × (Fin k → ℝ) | r.1 + r.2 ∈ Qpi} := by
      ext q
      change q.1 + q.2 ∈ Qk ↔ e q.1 + e q.2 ∈ Qpi
      rw [hQeq]
      rfl
    have hSpim : MeasurableSet {r : (Fin k → ℝ) × (Fin k → ℝ) | r.1 + r.2 ∈ Qpi} :=
      (measurable_fst.add measurable_snd) hQpicomp.isClosed.measurableSet
    rw [hpre_e,
      ← Measure.map_apply (e.continuous.measurable.prodMap e.continuous.measurable) hSpim,
      ← Measure.map_prod_map μk μk e.continuous.measurable e.continuous.measurable,
      hnorm_pi]
    exact pi_Icc_sum_prob_eq k
  exact ⟨hEcomp, hEm, hE0, hEfin, hprob_E⟩

/-- Complete sharp dimension dichotomy for MathOverflow 516828: for every ambient dimension
`n : ℕ` and every real parameter `s : ℝ`, every measurable set `E ⊆ ℝ^n` with `0 < H^s(E) < ∞`
has zero additive return probability `(μ × μ) {(x, y) : x + y ∈ E} = 0` if and only if
`s ∉ {0, 1, ..., n}`. -/
theorem almost_sure_nonclosure_iff (n : ℕ) (s : ℝ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E →
      Measure.hausdorffMeasure s E ≠ 0 →
      Measure.hausdorffMeasure s E ≠ ⊤ →
      ((normalizedHausdorff s E).prod (normalizedHausdorff s E))
        {p | p.1 + p.2 ∈ E} = 0) ↔
    ¬ ∃ k : ℕ, k ≤ n ∧ s = (k : ℝ) := by
  constructor
  · rintro hall ⟨k, hk, rfl⟩
    obtain ⟨_, hEm, hE0, hEfin, hprob⟩ := embeddedCube_sum_prob_eq hk
    have h0 := hall (embeddedCube n k) hEm hE0 hEfin
    rw [hprob] at h0
    have hpos : ((3 : ENNReal) / 4) ^ k ≠ 0 :=
      pow_ne_zero k (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
    exact hpos h0
  · intro hnot E _ hE0 hEfin
    by_cases hsint : ∀ z : ℤ, s ≠ (z : ℝ)
    · exact mathoverflow_516828 hsint E hE0 hEfin
    · exfalso
      have hexz : ∃ z : ℤ, s = (z : ℝ) := by
        by_contra h
        exact hsint fun z hz => h ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := hexz
      by_cases hz0 : z < 0
      · have hsneg : (z : ℝ) < 0 := by exact_mod_cast hz0
        rcases hausdorffMeasure_eq_zero_or_top_of_neg hsneg E with h0 | htop
        · exact hE0 h0
        · exact hEfin htop
      · have hznn : 0 ≤ z := le_of_not_gt hz0
        let k : ℕ := Int.toNat z
        have hkz : (k : ℤ) = z := Int.toNat_of_nonneg hznn
        have hcast : (z : ℝ) = (k : ℝ) := by exact_mod_cast hkz.symm
        by_cases hkn : k ≤ n
        · exact hnot ⟨k, hkn, hcast⟩
        · have hgt : (n : ℝ) < (z : ℝ) := by
            rw [hcast]
            exact_mod_cast lt_of_not_ge hkn
          exact hE0
            (measure_mono_null (subset_univ E) (hausdorffMeasure_univ_eq_zero_of_gt_dim hgt))

end Mathoverflow516828

end
