/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev

@[expose] public section

/-!
# Nirenberg Difference Quotients and Weak-Derivative Characterization

This module develops Nirenberg's difference-quotient calculus on open sets
`U ⊆ EuclideanSpace ℝ (Fin n)`, following L. C. Evans, *Partial Differential Equations*
(2nd ed., AMS, 2010, §5.8.2, Theorem 3) and D. Gilbarg & N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Springer, 2001, §7.11,
Lemmas 7.23–7.24):

* `diffQuot k h u x := (u (x + h • stdBasis k) - u x) / h`: the `k`-th difference quotient
  of step size `h`.
* Algebraic rules: linearity (`diffQuot_add`, `diffQuot_sub`, `diffQuot_neg`,
  `diffQuot_const_mul`) and the discrete product rule (`diffQuot_mul`, `diffQuot_mul'`).
* Discrete integration by parts: `integral_mul_diffQuot_neg` on `ℝ^n` and
  `setIntegral_mul_diffQuot_neg_on` on open domains `U`.
* Commutation with weak derivatives (`hasWeakPartialDerivOn_diffQuot`) and compactly supported
  `H¹` preservation (`hasH1GradOn_diffQuot_of_compact_support`).
* **Evans §5.8.2, Theorem 3(i) / Gilbarg–Trudinger Lemma 7.23** (`diffQuot_L2_le_weakDeriv`):
  for `u ∈ H¹(U)` and `V ⊂⊂ U` with `0 < |h| < dist(V, Uᶜ)`,
  `∫_V (D_k^h u)² ≤ ∫_U (∂_k u)²`.
* **Evans §5.8.2, Theorem 3(ii) / Gilbarg–Trudinger Lemma 7.24**
  (`exists_weakPartialDerivOn_of_diffQuot_bound`):
  if `u ∈ L²(U)` satisfies uniform `L²(V)` difference-quotient bounds
  `∫_V (D_k^h u)² ≤ C²` for all `0 < |h| < δ`, then `u` admits a weak partial derivative
  `∂_k u ∈ L²(V)` with `∫_V (∂_k u)² ≤ C²` (proved via weak-* compactness
  `WeakDual.isCompact_closedBall` and the Riesz representation `InnerProductSpace.toDual`).
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace TruthMines.Core.Analysis.EllipticRegularity

variable {n : ℕ}

/-! ### 1. Definition and Algebraic Rules -/

/-- The `k`-th Nirenberg difference quotient of step size `h`:
`D_k^h u(x) = (u(x + h e_k) - u(x)) / h`. -/
noncomputable def diffQuot (k : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (u (x + h • stdBasis k) - u x) / h

lemma diffQuot_apply (k : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h u x = (u (x + h • stdBasis k) - u x) / h := rfl

lemma diffQuot_zero_fun (k : Fin n) (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  simp [diffQuot]

lemma diffQuot_add (k : Fin n) (h : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (fun y => u y + v y) x = diffQuot k h u x + diffQuot k h v x := by
  simp only [diffQuot]; ring

lemma diffQuot_sub (k : Fin n) (h : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (fun y => u y - v y) x = diffQuot k h u x - diffQuot k h v x := by
  simp only [diffQuot]; ring

lemma diffQuot_neg (k : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (fun y => -u y) x = -diffQuot k h u x := by
  simp only [diffQuot]; ring

lemma diffQuot_const_mul (k : Fin n) (h c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (fun y => c * u y) x = c * diffQuot k h u x := by
  simp only [diffQuot]; ring

/-- Discrete product rule for difference quotients:
`D_k^h (u v)(x) = u(x + h e_k) D_k^h v(x) + D_k^h u(x) v(x)`. -/
lemma diffQuot_mul (k : Fin n) (h : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (fun y => u y * v y) x =
      u (x + h • stdBasis k) * diffQuot k h v x + diffQuot k h u x * v x := by
  simp only [diffQuot]; ring

/-- Shifted-second-factor form of the discrete product rule:
`D_k^h (u v)(x) = D_k^h u(x) v(x + h e_k) + u(x) D_k^h v(x)`. -/
lemma diffQuot_mul' (k : Fin n) (h : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot k h (fun y => u y * v y) x =
      diffQuot k h u x * v (x + h • stdBasis k) + u x * diffQuot k h v x := by
  simp only [diffQuot]; ring

/-! ### 2. Translation Invariance, `L^p` Membership, and Support Bounds -/

/-- Translation preserves `MemLp` on `ℝ^n`. -/
lemma memLp_comp_add_right_univ {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p volume) (v : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x => u (x + v)) p volume :=
  hu.comp_measurePreserving (measurePreserving_add_right volume v)

/-- If `u ∈ L^p(U)` and `V + v ⊆ U`, then `x ↦ u(x + v)` lies in `L^p(V)`. -/
lemma memLp_comp_add_right {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict U)) {v : EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ x ∈ V, x + v ∈ U) :
    MemLp (fun x => u (x + v)) p (volume.restrict V) := by
  have hu0 : MemLp (U.indicator u) p volume :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hu
  have hshift : MemLp (fun x => U.indicator u (x + v)) p (volume.restrict V) :=
    (memLp_comp_add_right_univ hu0 v).mono_measure Measure.restrict_le_self
  refine hshift.ae_eq ?_
  change ∀ᵐ x ∂volume.restrict V, U.indicator u (x + v) = u (x + v)
  rw [ae_restrict_iff' hV]
  exact Eventually.of_forall fun x hx => indicator_of_mem (hsub x hx) u

/-- If `u ∈ L^p(U)` and `V ⊆ U` with `V + h e_k ⊆ U`, then `D_k^h u ∈ L^p(V)`. -/
lemma memLp_diffQuot {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict U)) {k : Fin n} {h : ℝ}
    (hVU : V ⊆ U) (hshift : ∀ x ∈ V, x + h • stdBasis k ∈ U) :
    MemLp (diffQuot k h u) p (volume.restrict V) := by
  have h1 : MemLp (fun x => u (x + h • stdBasis k)) p (volume.restrict V) :=
    memLp_comp_add_right hU hV hu hshift
  have h2 : MemLp u p (volume.restrict V) :=
    hu.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hsub : MemLp (fun x => h⁻¹ * (u (x + h • stdBasis k) - u x)) p (volume.restrict V) :=
    (h1.sub h2).const_mul h⁻¹
  refine hsub.ae_eq (Eventually.of_forall fun x => ?_)
  simp [diffQuot, div_eq_inv_mul]

/-- If `u ∈ L^p(ℝ^n)`, then `D_k^h u ∈ L^p(ℝ^n)`. -/
lemma memLp_diffQuot_univ {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p volume) (k : Fin n) (h : ℝ) :
    MemLp (diffQuot k h u) p volume := by
  have h1 : MemLp (fun x => u (x + h • stdBasis k)) p volume :=
    memLp_comp_add_right_univ hu (h • stdBasis k)
  have hsub : MemLp (fun x => h⁻¹ * (u (x + h • stdBasis k) - u x)) p volume :=
    (h1.sub hu).const_mul h⁻¹
  refine hsub.ae_eq (Eventually.of_forall fun x => ?_)
  simp [diffQuot, div_eq_inv_mul]

/-- If `u = 0` a.e. outside `K ⊆ U`, then `u =ᵐ[volume] U.indicator u`. -/
lemma ae_eq_indicator_of_ae_zero_outside {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hKU : K ⊆ U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    u =ᵐ[volume] U.indicator u := by
  filter_upwards [hzero] with x hx
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
  · rw [indicator_of_notMem hxU]
    exact hx (fun hxK => hxU (hKU hxK))

lemma memLp_univ_of_ae_zero_outside {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) (hKU : K ⊆ U) {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict U))
    (hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    MemLp u p volume :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hu).ae_eq
    (ae_eq_indicator_of_ae_zero_outside hKU hzero).symm

/-- Translation of a.e. vanishing outside `K`: if `u = 0` a.e. outside `K`, then
`x ↦ u(x + v)` vanishes a.e. outside `(fun y => y - v) '' K`. -/
lemma ae_zero_outside_comp_add_right {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (v : EuclideanSpace ℝ (Fin n))
    (hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    ∀ᵐ x ∂volume, x ∉ (fun y => y - v) '' K → u (x + v) = 0 := by
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) v
  have hcomp : ∀ᵐ x ∂volume, x + v ∉ K → u (x + v) = 0 := hmp.quasiMeasurePreserving.ae hzero
  filter_upwards [hcomp] with x hx hnot
  refine hx fun hmem => hnot ⟨x + v, hmem, add_sub_cancel_right x v⟩

/-- Support bound for difference quotients: if `u = 0` a.e. outside `K`, then `D_k^h u = 0`
a.e. outside `K ∪ (fun y => y - h • stdBasis k) '' K`. -/
lemma ae_zero_outside_diffQuot {K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (k : Fin n) (h : ℝ)
    (hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    ∀ᵐ x ∂volume, x ∉ K ∪ (fun y => y - h • stdBasis k) '' K → diffQuot k h u x = 0 := by
  have hshift := ae_zero_outside_comp_add_right (h • stdBasis k) hzero
  filter_upwards [hzero, hshift] with x hx1 hx2 hnot
  have h1 : x ∉ K := fun hm => hnot (Or.inl hm)
  have h2 : x ∉ (fun y => y - h • stdBasis k) '' K := fun hm => hnot (Or.inr hm)
  simp [diffQuot, hx1 h1, hx2 h2]

/-- The expanded support set `K ∪ (fun y => y - h • stdBasis k) '' K` is compact whenever `K`
is compact. -/
lemma isCompact_diffQuotSupport {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (k : Fin n) (h : ℝ) :
    IsCompact (K ∪ (fun y => y - h • stdBasis k) '' K) :=
  hK.union (hK.image (continuous_id.sub continuous_const))

/-- If `∀ x ∈ K, closedBall x δ ⊆ U` and `|h| ≤ δ`, then the expanded support set lies in `U`. -/
lemma diffQuotSupport_subset {K U : Set (EuclideanSpace ℝ (Fin n))}
    {δ h : ℝ} (hhδ : |h| ≤ δ) (hKδ : ∀ x ∈ K, closedBall x δ ⊆ U) (k : Fin n) :
    K ∪ (fun y => y - h • stdBasis k) '' K ⊆ U := by
  rintro x (hx | ⟨y, hy, rfl⟩)
  · have h0 : (0 : ℝ) ≤ δ := le_trans (abs_nonneg h) hhδ
    exact hKδ x hx (mem_closedBall_self h0)
  · refine hKδ y hy ?_
    rw [mem_closedBall, dist_eq_norm]
    have hnorm : ‖y - h • stdBasis k - y‖ = |h| := by
      have : y - h • stdBasis k - y = (-h) • stdBasis k := by rw [sub_sub_cancel_left, neg_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, norm_stdBasis, mul_one]
    linarith

/-- Margin estimate for the expanded support set: every point in
`K ∪ (fun y => y - h • stdBasis k) '' K` keeps a closed ball of radius `δ - |h|` inside `U`. -/
lemma closedBall_subset_of_diffQuotSupport {K U : Set (EuclideanSpace ℝ (Fin n))}
    {δ h : ℝ} (hKδ : ∀ x ∈ K, closedBall x δ ⊆ U) (k : Fin n) :
    ∀ x ∈ K ∪ (fun y => y - h • stdBasis k) '' K, closedBall x (δ - |h|) ⊆ U := by
  rintro x (hx | ⟨y, hy, rfl⟩) z hz
  · refine hKδ x hx ?_
    rw [mem_closedBall] at hz ⊢
    linarith [abs_nonneg h]
  · refine hKδ y hy ?_
    rw [mem_closedBall] at hz ⊢
    have hdist : dist (y - h • stdBasis k) y = |h| := by
      rw [dist_eq_norm]
      have : y - h • stdBasis k - y = (-h) • stdBasis k := by rw [sub_sub_cancel_left, neg_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, norm_stdBasis, mul_one]
    linarith [dist_triangle z (y - h • stdBasis k) y]

/-! ### 3. Discrete Integration by Parts -/

/-- **Discrete Integration by Parts on `ℝ^n`** (Evans §5.8.2):
for `u, v ∈ L²(ℝ^n)` and `h ≠ 0`,
`∫ u(x) (D_k^{-h} v)(x) dx = - ∫ (D_k^h u)(x) v(x) dx`. -/
theorem integral_mul_diffQuot_neg {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (k : Fin n) {h : ℝ} (hh : h ≠ 0) :
    ∫ x, u x * diffQuot k (-h) v x = - ∫ x, diffQuot k h u x * v x := by
  have hu_sh : MemLp (fun x => u (x + h • stdBasis k)) 2 volume :=
    memLp_comp_add_right_univ hu (h • stdBasis k)
  have hv_sh : MemLp (fun x => v (x + (-h) • stdBasis k)) 2 volume :=
    memLp_comp_add_right_univ hv ((-h) • stdBasis k)
  have hint_uv : Integrable (fun x => u x * v x) volume := hu.integrable_mul hv
  have hint_uv_sh : Integrable (fun x => u x * v (x + (-h) • stdBasis k)) volume :=
    hu.integrable_mul hv_sh
  have hint_ush_v : Integrable (fun x => u (x + h • stdBasis k) * v x) volume :=
    hu_sh.integrable_mul hv
  have hchange : ∫ x, u x * v (x + (-h) • stdBasis k) =
      ∫ x, u (x + h • stdBasis k) * v x := by
    rw [← integral_add_right_eq_self (fun x => u x * v (x + (-h) • stdBasis k)) (h • stdBasis k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hcancel : x + h • stdBasis k + (-h) • stdBasis k = x := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    dsimp only
    rw [hcancel]
  have hLHS : ∫ x, u x * diffQuot k (-h) v x =
      h⁻¹ * ((∫ x, u x * v x) - ∫ x, u x * v (x + (-h) • stdBasis k)) := by
    have hfun : (fun x => u x * diffQuot k (-h) v x) =
        fun x => h⁻¹ * (u x * v x - u x * v (x + (-h) • stdBasis k)) := by
      ext x; simp only [diffQuot]; field_simp [hh]; ring
    rw [hfun, integral_const_mul, integral_sub hint_uv hint_uv_sh]
  have hRHS : ∫ x, diffQuot k h u x * v x =
      h⁻¹ * ((∫ x, u (x + h • stdBasis k) * v x) - ∫ x, u x * v x) := by
    have hfun : (fun x => diffQuot k h u x * v x) =
        fun x => h⁻¹ * (u (x + h • stdBasis k) * v x - u x * v x) := by
      ext x; simp only [diffQuot]; field_simp [hh]
    rw [hfun, integral_const_mul, integral_sub hint_ush_v hint_uv]
  rw [hLHS, hRHS, hchange]
  ring

/-- **Discrete Integration by Parts on an Open Set `U`**:
if `u, v ∈ L²(U)` and `v = 0` a.e. outside a set `K ⊆ U` satisfying `∀ x ∈ K, closedBall x δ ⊆ U`,
then for every `0 < |h| < δ`,
`∫ x in U, u x * D_k^{-h} v x = - ∫ x in U, D_k^h u x * v x`. -/
theorem setIntegral_mul_diffQuot_neg_on {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hv : MemLp v 2 (volume.restrict U))
    {δ h : ℝ} (hh : h ≠ 0) (hhδ : |h| < δ)
    (hKδ : ∀ x ∈ K, closedBall x δ ⊆ U)
    (hv_zero : ∀ᵐ x ∂volume, x ∉ K → v x = 0) (k : Fin n) :
    ∫ x in U, u x * diffQuot k (-h) v x = - ∫ x in U, diffQuot k h u x * v x := by
  have hKU : K ⊆ U := fun x hx => hKδ x hx (mem_closedBall_self (le_trans (abs_nonneg h) hhδ.le))
  have hu0 : MemLp (U.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hu
  have hv0 : MemLp v 2 volume :=
    memLp_univ_of_ae_zero_outside hU.measurableSet hKU hv hv_zero
  have hibp := integral_mul_diffQuot_neg hu0 hv0 k hh
  have hLHS : ∫ x in U, u x * diffQuot k (-h) v x =
      ∫ x, U.indicator u x * diffQuot k (-h) v x := by
    rw [← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U <;> simp [hx]
  have hRHS : ∫ x in U, diffQuot k h u x * v x =
      ∫ x, diffQuot k h (U.indicator u) x * v x := by
    rw [← integral_indicator hU.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hv_zero] with x hxv
    by_cases hxK : x ∈ K
    · have hxU : x ∈ U := hKU hxK
      have hxsU : x + h • stdBasis k ∈ U := by
        refine hKδ x hxK ?_
        rw [mem_closedBall, dist_eq_norm]
        have : x + h • stdBasis k - x = h • stdBasis k := by abel
        rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
        exact hhδ.le
      simp [diffQuot, hxU, hxsU]
    · have hvx : v x = 0 := hxv hxK
      by_cases hxU : x ∈ U <;> simp [hxU, hvx]
  rw [hLHS, hRHS, hibp]

/-! ### 4. Commutation with Weak Derivatives and Compactly Supported `H¹` Preservation -/

/-- Difference quotients commute with weak partial derivatives on shifted open subdomains:
if `HasWeakPartialDerivOn U j u g`, `V` is open, and `V, V + h e_k ⊆ U`, then
`HasWeakPartialDerivOn V j (D_k^h u) (D_k^h g)`. -/
theorem hasWeakPartialDerivOn_diffQuot {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) {j k : Fin n} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : HasWeakPartialDerivOn U j u g) {h : ℝ}
    (hVU : V ⊆ U) (hshift : ∀ x ∈ V, x + h • stdBasis k ∈ U) :
    HasWeakPartialDerivOn V j (diffQuot k h u) (diffQuot k h g) := by
  have h1 : HasWeakPartialDerivOn V j (fun x => u (x + h • stdBasis k))
      (fun x => g (x + h • stdBasis k)) :=
    hw.comp_add_right hV hshift
  have h2 : HasWeakPartialDerivOn V j u g := hw.mono hVU
  have h3 := (h1.sub h2).smul h⁻¹
  have heq1 : (fun x => h⁻¹ * (u (x + h • stdBasis k) - u x)) = diffQuot k h u := by
    ext x; simp [diffQuot, div_eq_inv_mul]
  have heq2 : (fun x => h⁻¹ * (g (x + h • stdBasis k) - g x)) = diffQuot k h g := by
    ext x; simp [diffQuot, div_eq_inv_mul]
  rw [heq1, heq2] at h3
  exact h3

/-- Helper: a function locally integrable on open `U` that vanishes a.e. outside a compact
subset `K ⊆ U` is locally integrable on all of `ℝ^n`. -/
private lemma locallyIntegrable_of_ae_zero_outside {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u U volume)
    (hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    LocallyIntegrable u volume := by
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have hcball : closedBall x (r / 2) ⊆ U :=
      fun z hz => hball (lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hr))
    refine ⟨closedBall x (r / 2), Metric.closedBall_mem_nhds x (half_pos hr), ?_⟩
    exact hu.integrableOn_compact_subset hcball (isCompact_closedBall x (r / 2))
  · have hxK : x ∈ Kᶜ := fun hm => hx (hKU hm)
    refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hxK, ?_⟩
    refine (integrableOn_zero (s := Kᶜ) (μ := volume)).congr ?_
    change ∀ᵐ z ∂volume.restrict Kᶜ, (0 : ℝ) = u z
    rw [ae_restrict_iff' hK.isClosed.isOpen_compl.measurableSet]
    filter_upwards [hzero] with z hz hzc
    exact (hz hzc).symm

/-- If `HasWeakPartialDerivOn U j u g` and both `u, g` vanish a.e. outside a compact set `K ⊆ U`,
then `HasWeakPartialDerivOn Set.univ j u g` holds globally on `ℝ^n`. -/
theorem hasWeakPartialDerivOn_univ_of_ae_zero_outside {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {j : Fin n} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : HasWeakPartialDerivOn U j u g)
    (hu_zero : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hg_zero : ∀ᵐ x ∂volume, x ∉ K → g x = 0) :
    HasWeakPartialDerivOn Set.univ j u g := by
  obtain ⟨W, hW_open, hKW', hWU, hW_comp⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ_test, _, _, hχ_one⟩ :=
    exists_smoothCutoff_of_isCompact_subset_isOpen hW_comp hU hWU
  have hloc_u : LocallyIntegrableOn u Set.univ volume :=
    (locallyIntegrable_of_ae_zero_outside hU hK hKU hw.1 hu_zero).locallyIntegrableOn _
  have hloc_g : LocallyIntegrableOn g Set.univ volume :=
    (locallyIntegrable_of_ae_zero_outside hU hK hKU hw.2.1 hg_zero).locallyIntegrableOn _
  refine ⟨hloc_u, hloc_g, fun φ hφ => ?_⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => χ x * φ x
  have hψ : IsSmoothTestOn U ψ := hχ_test.mul_right_of_contDiff hφ.1
  have hχ_deriv_zero : ∀ x ∈ K, partialDeriv j χ x = 0 := by
    intro x hx
    have heq : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨W, hW_open.mem_nhds (hKW' hx), fun y hy => hχ_one y (subset_closure hy)⟩
    have hfderiv : fderiv ℝ χ x = fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) x :=
      heq.fderiv_eq
    simp [partialDeriv, hfderiv]
  have hψ_eq : ∀ x ∈ K, ψ x = φ x := fun x hx => by
    simp [ψ, hχ_one x (subset_closure (hKW' hx))]
  have hψ_deriv_eq : ∀ x ∈ K, partialDeriv j ψ x = partialDeriv j φ x := fun x hx => by
    have hprod := partialDeriv_mul (k := j) (hχ_test.contDiff_one.differentiable one_ne_zero x)
      (hφ.contDiff_one.differentiable one_ne_zero x)
    change partialDeriv j (fun y => χ y * φ y) x = partialDeriv j φ x
    rw [hprod, hχ_deriv_zero x hx, hχ_one x (subset_closure (hKW' hx))]
    ring
  have hL : ∫ x in Set.univ, u x * partialDeriv j φ x = ∫ x in U, u x * partialDeriv j ψ x := by
    rw [Measure.restrict_univ, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hu_zero] with x hxu
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem (hKU hxK), hψ_deriv_eq x hxK]
    · by_cases hxU : x ∈ U <;> simp [hxU, hxu hxK]
  have hR : ∫ x in Set.univ, g x * φ x = ∫ x in U, g x * ψ x := by
    rw [Measure.restrict_univ, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hg_zero] with x hxg
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem (hKU hxK), hψ_eq x hxK]
    · by_cases hxU : x ∈ U <;> simp [hxU, hxg hxK]
  rw [hL, hR]
  exact hw.2.2 ψ hψ

/-- **Compactly Supported `H¹` Preservation under Difference Quotients**:
if `u ∈ H¹(U)` and both `u` and `∇u` vanish a.e. outside a compact set `K ⊆ U` with
`∀ x ∈ K, closedBall x δ ⊆ U`, then for every `0 < |h| < δ`:
1. `D_k^h u ∈ H¹(U)` with weak gradient `j ↦ D_k^h (gu j)`;
2. `D_k^h u` and every `D_k^h (gu j)` vanish a.e. outside the compact set
   `K' = K ∪ (fun y => y - h • stdBasis k) '' K ⊆ U`. -/
theorem hasH1GradOn_diffQuot_of_compact_support {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasH1GradOn U u gu)
    {δ h : ℝ} (hhδ : |h| < δ) (hKδ : ∀ x ∈ K, closedBall x δ ⊆ U)
    (hu_zero : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hgu_zero : ∀ j : Fin n, ∀ᵐ x ∂volume, x ∉ K → gu j x = 0) (k : Fin n) :
    HasH1GradOn U (diffQuot k h u) (fun j => diffQuot k h (gu j)) ∧
    (∀ᵐ x ∂volume, x ∉ K ∪ (fun y => y - h • stdBasis k) '' K → diffQuot k h u x = 0) ∧
    (∀ j : Fin n, ∀ᵐ x ∂volume,
      x ∉ K ∪ (fun y => y - h • stdBasis k) '' K → diffQuot k h (gu j) x = 0) := by
  have hKU : K ⊆ U := fun x hx => hKδ x hx (mem_closedBall_self (le_trans (abs_nonneg h) hhδ.le))
  have hu_univ : MemLp u 2 volume :=
    memLp_univ_of_ae_zero_outside hU.measurableSet hKU hu.1 hu_zero
  have hgu_univ : ∀ j, MemLp (gu j) 2 volume := fun j =>
    memLp_univ_of_ae_zero_outside hU.measurableSet hKU (hu.2 j).1 (hgu_zero j)
  refine ⟨⟨(memLp_diffQuot_univ hu_univ k h).mono_measure Measure.restrict_le_self,
    fun j => ⟨(memLp_diffQuot_univ (hgu_univ j) k h).mono_measure Measure.restrict_le_self, ?_⟩⟩,
    ae_zero_outside_diffQuot k h hu_zero, fun j => ae_zero_outside_diffQuot k h (hgu_zero j)⟩
  have hw_univ : HasWeakPartialDerivOn Set.univ j u (gu j) :=
    hasWeakPartialDerivOn_univ_of_ae_zero_outside hU hK hKU (hu.2 j).2 hu_zero (hgu_zero j)
  exact (hasWeakPartialDerivOn_diffQuot isOpen_univ hw_univ (subset_univ _)
    (fun _ _ => mem_univ _)).mono (subset_univ _)

/-! ### 5. Evans §5.8.2, Theorem 3(i) / Gilbarg–Trudinger Lemma 7.23 -/

/-- One-dimensional Cauchy–Schwarz inequality on `[0, 1]`:
`(∫ t in (0:ℝ)..1, F t)² ≤ ∫ t in (0:ℝ)..1, (F t)²` for continuous `F : ℝ → ℝ`. -/
private lemma sq_intervalIntegral_zero_one_le {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, F t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (F t) ^ 2 := by
  let m : ℝ := ∫ t in (0 : ℝ)..1, F t
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (F t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hi1 : IntervalIntegrable (fun t => (F t) ^ 2) volume 0 1 :=
    (hF.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => 2 * m * F t) volume 0 1 :=
    (continuous_const.mul hF).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hexp : ∫ t in (0 : ℝ)..1, (F t - m) ^ 2 =
      (∫ t in (0 : ℝ)..1, (F t) ^ 2) - 2 * m * m + m ^ 2 := by
    have hfun : (fun t => (F t - m) ^ 2) = fun t => ((F t) ^ 2 - 2 * m * F t) + m ^ 2 := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [m]
  nlinarith

/-- Auxiliary `L²` convergence of integrals from `L²` convergence of functions:
if `∫_V (f_m - f)² → 0` and all `f_m, f ∈ L²(V)`, then `∫_V f_m² → ∫_V f²`. -/
private lemma tendsto_integral_sq_of_tendsto_integral_sub_sq
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ m, MemLp (F m) 2 (volume.restrict V)) (hf : MemLp f 2 (volume.restrict V))
    (htend : Tendsto (fun m => ∫ x in V, (F m x - f x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x in V, (F m x) ^ 2) atTop (𝓝 (∫ x in V, (f x) ^ 2)) := by
  have hnorm_eq : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 (volume.restrict V)),
      ‖hg.toLp g‖ ^ 2 = ∫ x in V, (g x) ^ 2 := by
    intro g hg
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hdiff_norm : Tendsto (fun m => ‖(hF m).toLp (F m) - hf.toLp f‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun m => ‖(hF m).toLp (F m) - hf.toLp f‖ ^ 2) atTop (𝓝 0) := by
      refine htend.congr fun m => ?_
      have heq : (hF m).toLp (F m) - hf.toLp f = ((hF m).sub hf).toLp (F m - f) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub ((hF m).toLp (F m)) (hf.toLp f),
          (hF m).coeFn_toLp, hf.coeFn_toLp, ((hF m).sub hf).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      rw [heq, hnorm_eq ((hF m).sub hf)]
      rfl
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m => Real.sqrt_sq (norm_nonneg _)
  have hnorm_tend : Tendsto (fun m => ‖(hF m).toLp (F m)‖) atTop (𝓝 ‖hf.toLp f‖) := by
    rw [Metric.tendsto_nhds] at hdiff_norm ⊢
    intro ε hε
    filter_upwards [hdiff_norm ε hε] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) hm
  have hsq_tend : Tendsto (fun m => ‖(hF m).toLp (F m)‖ ^ 2) atTop (𝓝 (‖hf.toLp f‖ ^ 2)) :=
    hnorm_tend.pow 2
  rw [hnorm_eq hf] at hsq_tend
  exact hsq_tend.congr fun m => hnorm_eq (hF m)

/-- **Difference-Quotient `L²` Bound** (Evans §5.8.2, Theorem 3(i); Gilbarg–Trudinger Lemma 7.23):
for an open set `U ⊆ ℝ^n`, a function `u ∈ L²(U)` with weak partial derivative `g = ∂_k u ∈ L²(U)`,
any measurable `V ⊆ U` with `∀ x ∈ V, closedBall x δ ⊆ U`, and any step `0 < |h| < δ`,

`∫ x in V, (D_k^h u x)² ≤ ∫ x in U, (g x)²`. -/
theorem diffQuot_L2_le_weakDeriv {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : MeasurableSet V)
    {k : Fin n} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : HasWeakPartialDerivOn U k u g)
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    {δ h : ℝ} (hh : h ≠ 0) (hhδ : |h| < δ)
    (hVδ : ∀ x ∈ V, closedBall x δ ⊆ U) :
    ∫ x in V, (diffQuot k h u x) ^ 2 ≤ ∫ x in U, (g x) ^ 2 := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg h) hhδ
  have hVU : V ⊆ U := fun x hx => hVδ x hx (mem_closedBall_self hδ_pos.le)
  have hVshift : ∀ x ∈ V, x + h • stdBasis k ∈ U := fun x hx => by
    refine hVδ x hx ?_
    rw [mem_closedBall, dist_eq_norm]
    have : x + h • stdBasis k - x = h • stdBasis k := by abel
    rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
    exact hhδ.le
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := U.indicator u
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := U.indicator g
  have hu₀ : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hu
  have hg₀ : MemLp g₀ 2 volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hg
  have hu₀_loc : LocallyIntegrable u₀ volume := hu₀.locallyIntegrable one_le_two
  have hg₀_loc : LocallyIntegrable g₀ volume := hg₀.locallyIntegrable one_le_two
  -- Step 1: For any `0 < ε < δ - |h|`, the mollified function satisfies the exact bound.
  have hmol_bound : ∀ {ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ - |h|),
      ∫ x in V, (diffQuot k h (mollify (stdMollifier ε hε) u₀) x) ^ 2 ≤
        ∫ x in U, (g x) ^ 2 := by
    intro ε hε hεδ
    let φ := stdMollifier (n := n) ε hε
    let Uε := mollify φ u₀
    let Gε := mollify φ g₀
    have hUε_smooth : ContDiff ℝ (⊤ : ℕ∞) Uε := mollify_contDiff φ hu₀_loc
    have hGε_cont : Continuous Gε := (mollify_contDiff φ hg₀_loc).continuous
    have hUε_mem : MemLp Uε 2 volume := memLp_mollify φ hu₀
    have hDε_mem : MemLp (diffQuot k h Uε) 2 (volume.restrict V) :=
      (memLp_diffQuot_univ hUε_mem k h).mono_measure Measure.restrict_le_self
    -- Pointwise FTC along the segment `t ↦ x + (t * h) • e_k` for `x ∈ V`:
    have hpt : ∀ x ∈ V,
        (diffQuot k h Uε x) ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, (Gε (x + (t * h) • stdBasis k)) ^ 2 := by
      intro x hx
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Uε (x + (s * h) • stdBasis k))
            (h * Gε (x + (t * h) • stdBasis k)) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hball : closedBall (x + (t * h) • stdBasis k) φ.rOut ⊆ U := by
          intro z hz
          refine hVδ x hx ?_
          rw [mem_closedBall] at hz ⊢
          have hdist : dist (x + (t * h) • stdBasis k) x ≤ |h| := by
            rw [dist_eq_norm]
            have : x + (t * h) • stdBasis k - x = (t * h) • stdBasis k := by abel
            rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one, abs_mul,
              abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (abs_nonneg h) ht.2
          have hrOut : φ.rOut = ε := rfl
          linarith [dist_triangle z (x + (t * h) • stdBasis k) x]
        have hpd : partialDeriv k Uε (x + (t * h) • stdBasis k) =
            Gε (x + (t * h) • stdBasis k) :=
          mollify_partialDeriv_eq φ hw hu₀_loc hball
        have hpath : HasDerivAt (fun s : ℝ => x + (s * h) • stdBasis k)
            (h • stdBasis k) t := by
          have h1 : HasDerivAt (fun s : ℝ => s * h) h t := by
            simpa using (hasDerivAt_id t).mul_const h
          simpa using (h1.smul_const (stdBasis k)).const_add x
        have hdiff : HasFDerivAt Uε (fderiv ℝ Uε (x + (t * h) • stdBasis k))
            (x + (t * h) • stdBasis k) :=
          ((hUε_smooth.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
        have hcomp := hdiff.comp_hasDerivAt t hpath
        have hval : (fderiv ℝ Uε (x + (t * h) • stdBasis k)) (h • stdBasis k) =
            h * Gε (x + (t * h) • stdBasis k) := by
          rw [map_smul, smul_eq_mul, ← hpd]; rfl
        rw [hval] at hcomp
        exact hcomp
      have hcont_seg : Continuous (fun t : ℝ => Gε (x + (t * h) • stdBasis k)) :=
        hGε_cont.comp (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul hcont_seg).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_const_mul] at hftc
      simp only [one_mul, zero_mul, zero_smul, add_zero] at hftc
      have hdq : diffQuot k h Uε x = ∫ t in (0 : ℝ)..1, Gε (x + (t * h) • stdBasis k) := by
        rw [diffQuot, ← hftc]; field_simp [hh]
      rw [hdq, ← intervalIntegral.integral_of_le zero_le_one]
      exact sq_intervalIntegral_zero_one_le hcont_seg
    -- Integrate over `x ∈ V` via `lintegral` + Tonelli + `lintegral_mollify_sq_le`:
    have hint_LHS : Integrable (fun x => (diffQuot k h Uε x) ^ 2) (volume.restrict V) :=
      hDε_mem.integrable_sq
    have hint_RHS : Integrable (fun x => (g x) ^ 2) (volume.restrict U) := hg.integrable_sq
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_LHS (Eventually.of_forall fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_RHS (Eventually.of_forall fun _ => sq_nonneg _)]
    have hstep1 : ∫⁻ x in V, ENNReal.ofReal ((diffQuot k h Uε x) ^ 2) ≤
        ∫⁻ x in V, ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) := by
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' hV]
      refine Eventually.of_forall fun x hx => ?_
      have hcont_sq : Continuous (fun t : ℝ => (Gε (x + (t * h) • stdBasis k)) ^ 2) :=
        (hGε_cont.comp (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))).pow 2
      have hint_t : IntegrableOn (fun t : ℝ => (Gε (x + (t * h) • stdBasis k)) ^ 2)
          (Ioc 0 1) volume :=
        hcont_sq.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hpt x hx)
    have hmeas_prod : AEMeasurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) =>
          ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2))
        ((volume.restrict V).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (ENNReal.continuous_ofReal.comp
        ((hGε_cont.comp (continuous_fst.add
          ((continuous_snd.mul continuous_const).smul continuous_const))).pow 2)).measurable.aemeasurable
    have hswap : ∫⁻ x in V, ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) =
        ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in V,
          ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) :=
      lintegral_lintegral_swap hmeas_prod
    have hinner : ∀ t : ℝ,
        ∫⁻ x in V, ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) ≤
          ∫⁻ y in U, ENNReal.ofReal ((g y) ^ 2) := by
      intro t
      calc ∫⁻ x in V, ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2)
          ≤ ∫⁻ x in Set.univ, ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) :=
            lintegral_mono_set (subset_univ V)
        _ = ∫⁻ x, ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) := by
            rw [Measure.restrict_univ]
        _ = ∫⁻ y, ENNReal.ofReal ((Gε y) ^ 2) :=
            lintegral_add_right_eq_self (fun y => ENNReal.ofReal ((Gε y) ^ 2)) ((t * h) • stdBasis k)
        _ ≤ ∫⁻ y, ENNReal.ofReal ((g₀ y) ^ 2) := lintegral_mollify_sq_le φ hg₀
        _ = ∫⁻ y in U, ENNReal.ofReal ((g y) ^ 2) := by
            rw [← lintegral_indicator hU.measurableSet]
            refine lintegral_congr fun y => ?_
            by_cases hy : y ∈ U <;> simp [g₀, hy]
    calc ∫⁻ x in V, ENNReal.ofReal ((diffQuot k h Uε x) ^ 2)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in V,
            ENNReal.ofReal ((Gε (x + (t * h) • stdBasis k)) ^ 2) := by
          rw [← hswap]; exact hstep1
      _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ∫⁻ y in U, ENNReal.ofReal ((g y) ^ 2) :=
          lintegral_mono fun t => hinner t
      _ = ∫⁻ y in U, ENNReal.ofReal ((g y) ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioc]
          simp
  -- Step 2: Take `ε_m = (δ - |h|) / (m + 2) → 0` and pass to the limit using `mollify_tendsto_L2`.
  have hgap : 0 < δ - |h| := sub_pos.mpr hhδ
  let εSeq : ℕ → ℝ := fun m => (δ - |h|) / ((m : ℝ) + 2)
  have hε_pos : ∀ m, 0 < εSeq m := fun m => by positivity
  have hε_lt : ∀ m, εSeq m < δ - |h| := fun m => by
    dsimp only [εSeq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    nlinarith
  let φSeq : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    fun m => stdMollifier (εSeq m) (hε_pos m)
  have hφ_rOut : Tendsto (fun m => (φSeq m).rOut) atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => (δ - |h|) / ((m : ℝ) + 2)) atTop (𝓝 0)
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hmol_L2 : Tendsto (fun m => ∫ x, (mollify (φSeq m) u₀ x - u₀ x) ^ 2) atTop (𝓝 0) :=
    mollify_tendsto_L2 hφ_rOut hu₀
  have hD_mem_u : MemLp (diffQuot k h u) 2 (volume.restrict V) :=
    memLp_diffQuot hU.measurableSet hV hu hVU hVshift
  have hD_mem_m : ∀ m, MemLp (diffQuot k h (mollify (φSeq m) u₀)) 2 (volume.restrict V) := fun m =>
    (memLp_diffQuot_univ (memLp_mollify (φSeq m) hu₀) k h).mono_measure Measure.restrict_le_self
  -- Show `∫_V (D_k^h (U_{ε_m}) - D_k^h u)² ≤ (4 / h²) * ∫ (U_{ε_m} - u₀)² → 0`
  have hsub_tend : Tendsto (fun m => ∫ x in V,
      (diffQuot k h (mollify (φSeq m) u₀) x - diffQuot k h u x) ^ 2) atTop (𝓝 0) := by
    have hle : ∀ m, ∫ x in V, (diffQuot k h (mollify (φSeq m) u₀) x - diffQuot k h u x) ^ 2 ≤
        (4 / h ^ 2) * ∫ x, (mollify (φSeq m) u₀ x - u₀ x) ^ 2 := by
      intro m
      let d := fun x => mollify (φSeq m) u₀ x - u₀ x
      have hd_mem : MemLp d 2 volume := (memLp_mollify (φSeq m) hu₀).sub hu₀
      have hd_sh_mem : MemLp (fun x => d (x + h • stdBasis k)) 2 volume :=
        memLp_comp_add_right_univ hd_mem (h • stdBasis k)
      have hint_lhs : Integrable
          (fun x => (diffQuot k h (mollify (φSeq m) u₀) x - diffQuot k h u x) ^ 2)
          (volume.restrict V) :=
        ((hD_mem_m m).sub hD_mem_u).integrable_sq
      have hint_rhs_V : Integrable
          (fun x => (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2))
          (volume.restrict V) :=
        ((hd_sh_mem.integrable_sq.add hd_mem.integrable_sq).const_mul (2 / h ^ 2)).mono_measure
          Measure.restrict_le_self
      have hint_rhs_univ : Integrable
          (fun x => (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2)) volume :=
        (hd_sh_mem.integrable_sq.add hd_mem.integrable_sq).const_mul (2 / h ^ 2)
      have hpt_sub : ∀ x ∈ V,
          (diffQuot k h (mollify (φSeq m) u₀) x - diffQuot k h u x) ^ 2 ≤
            (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2) := by
        intro x hx
        have h1 : u₀ x = u x := indicator_of_mem (hVU hx) u
        have h2 : u₀ (x + h • stdBasis k) = u (x + h • stdBasis k) :=
          indicator_of_mem (hVshift x hx) u
        have hdiff_eq : diffQuot k h (mollify (φSeq m) u₀) x - diffQuot k h u x =
            (d (x + h • stdBasis k) - d x) / h := by
          simp only [diffQuot, d, h1, h2]; ring
        rw [hdiff_eq, div_pow]
        have hsq : (d (x + h • stdBasis k) - d x) ^ 2 ≤
            2 * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2) := by
          nlinarith [sq_nonneg (d (x + h • stdBasis k) + d x)]
        have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
        calc (d (x + h • stdBasis k) - d x) ^ 2 / h ^ 2
            ≤ (2 * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2)) / h ^ 2 :=
              div_le_div_of_nonneg_right hsq hh2.le
          _ = (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2) := by ring
      have htrans : ∫ x, (d (x + h • stdBasis k)) ^ 2 = ∫ x, (d x) ^ 2 :=
        integral_add_right_eq_self (fun x => (d x) ^ 2) (h • stdBasis k)
      calc ∫ x in V, (diffQuot k h (mollify (φSeq m) u₀) x - diffQuot k h u x) ^ 2
          ≤ ∫ x in V, (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2) :=
            setIntegral_mono_on hint_lhs hint_rhs_V hV hpt_sub
        _ ≤ ∫ x in Set.univ, (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2) :=
            setIntegral_mono_set
              (by simpa [integrableOn_univ] using hint_rhs_univ)
              (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall fun _ _ => mem_univ _)
        _ = ∫ x, (2 / h ^ 2) * ((d (x + h • stdBasis k)) ^ 2 + (d x) ^ 2) := by
            rw [Measure.restrict_univ]
        _ = (2 / h ^ 2) * ((∫ x, (d (x + h • stdBasis k)) ^ 2) + ∫ x, (d x) ^ 2) := by
            rw [integral_const_mul, integral_add hd_sh_mem.integrable_sq hd_mem.integrable_sq]
        _ = (4 / h ^ 2) * ∫ x, (d x) ^ 2 := by rw [htrans]; ring
    exact squeeze_zero (fun m => integral_nonneg fun _ => sq_nonneg _) hle
      (by simpa using hmol_L2.const_mul (4 / h ^ 2))
  have hsq_tend := tendsto_integral_sq_of_tendsto_integral_sub_sq hD_mem_m hD_mem_u hsub_tend
  exact le_of_tendsto hsq_tend (Eventually.of_forall fun m => hmol_bound (hε_pos m) (hε_lt m))

/-- Compactly supported global form of `diffQuot_L2_le_weakDeriv`:
if `u, g ∈ L²(U)` satisfy `HasWeakPartialDerivOn U k u g` and vanish a.e. outside a compact set
`K ⊆ U` with `∀ x ∈ K, closedBall x δ ⊆ U`, then for every `0 < |h| < δ`,
`∫ x in U, (D_k^h u x)² ≤ ∫ x in U, (g x)²`. -/
theorem diffQuot_L2_le_weakDeriv_of_compact_support {U K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K)
    {k : Fin n} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : HasWeakPartialDerivOn U k u g)
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    {δ h : ℝ} (hh : h ≠ 0) (hhδ : |h| < δ)
    (hKδ : ∀ x ∈ K, closedBall x δ ⊆ U)
    (hu_zero : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hg_zero : ∀ᵐ x ∂volume, x ∉ K → g x = 0) :
    ∫ x in U, (diffQuot k h u x) ^ 2 ≤ ∫ x in U, (g x) ^ 2 := by
  have hKU : K ⊆ U := fun x hx => hKδ x hx (mem_closedBall_self (le_trans (abs_nonneg h) hhδ.le))
  have hu_univ : MemLp u 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact memLp_univ_of_ae_zero_outside hU.measurableSet hKU hu hu_zero
  have hg_univ : MemLp g 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact memLp_univ_of_ae_zero_outside hU.measurableSet hKU hg hg_zero
  have hw_univ : HasWeakPartialDerivOn Set.univ k u g :=
    hasWeakPartialDerivOn_univ_of_ae_zero_outside hU hK hKU hw hu_zero hg_zero
  have hbound := diffQuot_L2_le_weakDeriv isOpen_univ hU.measurableSet hw_univ hu_univ hg_univ
    hh (show |h| < |h| + 1 by linarith) (fun _ _ => subset_univ _)
  have hg_eq : ∫ x in Set.univ, (g x) ^ 2 = ∫ x in U, (g x) ^ 2 := by
    rw [Measure.restrict_univ, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hg_zero] with x hxg
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, hxg (fun hxK => hxU (hKU hxK)), zero_pow (by norm_num)]
  rw [← hg_eq]
  exact hbound

/-! ### 6. Evans §5.8.2, Theorem 3(ii) / Gilbarg–Trudinger Lemma 7.24 -/

/-- For a smooth compactly supported test function `φ` on `V`, `D_k^h φ(x) → ∂_k φ(x)` pointwise
as `h → 0` (along `h ≠ 0`), and `|D_k^h φ(x)| ≤ M` uniformly where `M` bounds `|∂_k φ|`. -/
private lemma diffQuot_smoothTest_bound {V : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsSmoothTestOn V φ) (k : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ), h ≠ 0 → ∀ x, |diffQuot k h φ x| ≤ M := by
  obtain ⟨M, hM, hMbd⟩ := (hφ.partialDeriv_test k).exists_bound
  refine ⟨M, hM, fun h hh x => ?_⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (x + (s * h) • stdBasis k))
        (h * partialDeriv k φ (x + (t * h) • stdBasis k)) t := by
    intro t _
    have hpath : HasDerivAt (fun s : ℝ => x + (s * h) • stdBasis k) (h • stdBasis k) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * h) h t := by
        simpa using (hasDerivAt_id t).mul_const h
      simpa using (h1.smul_const (stdBasis k)).const_add x
    have hdiff : HasFDerivAt φ (fderiv ℝ φ (x + (t * h) • stdBasis k))
        (x + (t * h) • stdBasis k) :=
      (hφ.contDiff_one.differentiable one_ne_zero _).hasFDerivAt
    have hcomp := hdiff.comp_hasDerivAt t hpath
    have hval : (fderiv ℝ φ (x + (t * h) • stdBasis k)) (h • stdBasis k) =
        h * partialDeriv k φ (x + (t * h) • stdBasis k) := by
      rw [map_smul, smul_eq_mul]; rfl
    rw [hval] at hcomp
    exact hcomp
  have hcont_seg : Continuous (fun t : ℝ => partialDeriv k φ (x + (t * h) • stdBasis k)) :=
    (hφ.continuous_partialDeriv k).comp
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul hcont_seg).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [one_mul, zero_mul, zero_smul, add_zero] at hftc
  have hdq : diffQuot k h φ x = ∫ t in (0 : ℝ)..1, partialDeriv k φ (x + (t * h) • stdBasis k) := by
    rw [diffQuot, ← hftc]; field_simp [hh]
  rw [hdq, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => partialDeriv k φ (x + (t * h) • stdBasis k)) (C := M)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hMbd _)
  simpa using hbd

private lemma tendsto_diffQuot_smoothTest {V : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsSmoothTestOn V φ) (k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {a : ℕ → ℝ} (ha0 : Tendsto a atTop (𝓝 0))
    (hane : ∀ m, a m ≠ 0) :
    Tendsto (fun m => diffQuot k (a m) φ x) atTop (𝓝 (partialDeriv k φ x)) := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • stdBasis k) (stdBasis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis k)).const_add x
  have hdiff : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.contDiff_one.differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => φ (x + s • stdBasis k)) (partialDeriv k φ x) 0 := by
    have hdiff' : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • stdBasis k) := by simpa using hdiff
    exact hdiff'.comp_hasDerivAt (0 : ℝ) hpath
  have hslope := hline.tendsto_slope_zero
  have ha_nhds : Tendsto a atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall hane⟩
  have hcomp := hslope.comp ha_nhds
  refine hcomp.congr fun m => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, diffQuot, smul_eq_mul,
    div_eq_inv_mul]

/-- **Converse Weak-Derivative Characterization via Difference Quotients**
(Evans §5.8.2, Theorem 3(ii); Gilbarg–Trudinger Lemma 7.24):
let `U, V ⊆ ℝ^n` be open with `∀ x ∈ V, closedBall x δ ⊆ U` (`δ > 0`), and let `u ∈ L²(U)`.
If there exists `C ≥ 0` such that
`∫ x in V, (D_k^h u x)² ≤ C²` for all `0 < |h| < δ`,
then `u` admits a weak partial derivative `g = ∂_k u ∈ L²(V)` satisfying
`∫ x in V, (g x)² ≤ C²`. -/
theorem exists_weakPartialDerivOn_of_diffQuot_bound
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hV : IsOpen V)
    {k : Fin n} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (volume.restrict U))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hVδ : ∀ x ∈ V, closedBall x δ ⊆ U)
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| < δ → ∫ x in V, (diffQuot k h u x) ^ 2 ≤ C ^ 2) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakPartialDerivOn V k u g ∧
      MemLp g 2 (volume.restrict V) ∧
      ∫ x in V, (g x) ^ 2 ≤ C ^ 2 := by
  have hVU : V ⊆ U := fun x hx => hVδ x hx (mem_closedBall_self hδ.le)
  have huV : MemLp u 2 (volume.restrict V) :=
    hu.mono_measure (Measure.restrict_mono hVU le_rfl)
  -- Sequence of step sizes `h_m = δ / (m + 2) → 0`
  let hSeq : ℕ → ℝ := fun m => δ / ((m : ℝ) + 2)
  have hh_pos : ∀ m, 0 < hSeq m := fun m => by positivity
  have hh_ne : ∀ m, hSeq m ≠ 0 := fun m => (hh_pos m).ne'
  have hh_lt : ∀ m, |hSeq m| < δ := fun m => by
    rw [abs_of_pos (hh_pos m)]
    dsimp only [hSeq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    nlinarith
  have hh_tend : Tendsto hSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  -- Difference quotients as a bounded sequence in the Hilbert space `H = L²(V)`
  let H := Lp ℝ 2 (volume.restrict V)
  have hd_mem : ∀ m, MemLp (diffQuot k (hSeq m) u) 2 (volume.restrict V) := fun m =>
    memLp_diffQuot hU.measurableSet hV.measurableSet hu hVU fun x hx => by
      refine hVδ x hx ?_
      rw [mem_closedBall, dist_eq_norm]
      have : x + hSeq m • stdBasis k - x = hSeq m • stdBasis k := by abel
      rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
      exact (hh_lt m).le
  let dSeq : ℕ → H := fun m => (hd_mem m).toLp (diffQuot k (hSeq m) u)
  have hd_norm : ∀ m, ‖dSeq m‖ ≤ C := by
    intro m
    have hsq : ‖dSeq m‖ ^ 2 ≤ C ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : ∫ x in V, inner ℝ ((dSeq m) x) ((dSeq m) x) =
          ∫ x in V, (diffQuot k (hSeq m) u x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(hd_mem m).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [heq]
      exact hbound (hSeq m) (hh_ne m) (hh_lt m)
    nlinarith [norm_nonneg (dSeq m)]
  -- Map `dSeq m` into the weak-* compact closed ball of radius `C` in `WeakDual ℝ H`
  let ΛSeq : ℕ → WeakDual ℝ H :=
    fun m => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (dSeq m))
  let K_w : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C
  have hKw_comp : IsCompact K_w := WeakDual.isCompact_closedBall 0 C
  have hΛ_mem : ∀ m, ΛSeq m ∈ K_w := fun m => by
    show WeakDual.toStrongDual (ΛSeq m) ∈ closedBall (0 : StrongDual ℝ H) C
    rw [mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ H (dSeq m)‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact hd_norm m
  -- Extract a weak-* cluster point `Λ₀ ∈ K_w` via Banach–Alaoglu
  have hle_prin : Filter.map ΛSeq atTop ≤ 𝓟 K_w :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hΛ_mem))
  obtain ⟨Λ₀, hΛ₀_mem, hΛ₀_cl⟩ := hKw_comp.exists_clusterPt hle_prin
  -- Recover the Riesz representative `gLp ∈ L²(V)`
  let gLp : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual Λ₀)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := gLp
  have hg_mem : MemLp g 2 (volume.restrict V) := Lp.memLp gLp
  have hg_norm : ‖gLp‖ ≤ C := by
    have hmem' : ‖WeakDual.toStrongDual Λ₀‖ ≤ C := by
      have h1 : WeakDual.toStrongDual Λ₀ ∈ closedBall (0 : StrongDual ℝ H) C := hΛ₀_mem
      rw [mem_closedBall, dist_zero_right] at h1
      exact h1
    change ‖(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual Λ₀)‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact hmem'
  have hg_L2 : ∫ x in V, (g x) ^ 2 ≤ C ^ 2 := by
    have hsq : ∫ x in V, (g x) ^ 2 = ‖gLp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [g]
      rw [RCLike.inner_apply, conj_trivial, sq]
    rw [hsq]
    nlinarith [norm_nonneg gLp]
  -- Verify `HasWeakPartialDerivOn V k u g`
  refine ⟨g, ⟨locallyIntegrableOn_of_memLp one_le_two huV,
    locallyIntegrableOn_of_memLp one_le_two hg_mem, fun φ hφ => ?_⟩, hg_mem, hg_L2⟩
  let vφ : H := (hφ.memLp_restrict 2).toLp φ
  -- Evaluation at `vφ` maps the cluster point `Λ₀` to a cluster point of `m ↦ ΛSeq m vφ`
  have hcl_eval : ClusterPt (Λ₀ vφ) (Filter.map (fun m => ΛSeq m vφ) atTop) := by
    have h1 := hΛ₀_cl.map (WeakDual.eval_continuous vφ).continuousAt tendsto_map
    rwa [Filter.map_map] at h1
  -- Compute `Λ₀ vφ = ∫_V g * φ`
  have hΛ₀_val : Λ₀ vφ = ∫ x in V, g x * φ x := by
    have h1 : Λ₀ vφ = inner ℝ gLp vφ := by
      change (WeakDual.toStrongDual Λ₀) vφ = inner ℝ gLp vφ
      have : WeakDual.toStrongDual Λ₀ = InnerProductSpace.toDual ℝ H gLp := by
        simp [gLp]
      rw [this, InnerProductSpace.toDual_apply_apply]
    rw [h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ.memLp_restrict 2).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  -- Compute `ΛSeq m vφ = - ∫_V u * D_k^{-h_m} φ` for sufficiently large `m`
  obtain ⟨δφ, hδφ_pos, hδφ_sub⟩ :=
    exists_pos_closedBall_subset_of_isCompact_subset_isOpen hφ.2.1 hV hφ.2.2
  have hΛm_eq : ∀ᶠ m in atTop, ΛSeq m vφ = - ∫ x in V, u x * diffQuot k (-hSeq m) φ x := by
    have hev_lt : ∀ᶠ m in atTop, hSeq m < δφ :=
      hh_tend.eventually (gt_mem_nhds hδφ_pos)
    filter_upwards [hev_lt] with m hm
    have hinner : ΛSeq m vφ = ∫ x in V, diffQuot k (hSeq m) u x * φ x := by
      change (InnerProductSpace.toDual ℝ H (dSeq m)) vφ = _
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hd_mem m).coeFn_toLp, (hφ.memLp_restrict 2).coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    have hibp := setIntegral_mul_diffQuot_neg_on hV huV (hφ.memLp_restrict 2)
      (hh_ne m) (by rwa [abs_of_pos (hh_pos m)]) hδφ_sub
      (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx) k
    linarith
  -- Pass to the limit `∫_V u * D_k^{-h_m} φ → ∫_V u * ∂_k φ` by dominated convergence
  obtain ⟨Mφ, hMφ_nn, hMφ_bd⟩ := diffQuot_smoothTest_bound hφ k
  let Kpad : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.cthickening δφ (tsupport φ)
  have hKpad_comp : IsCompact Kpad := hφ.2.1.cthickening
  have hbound_int : Integrable (Kpad.indicator fun x => Mφ * |u x|) (volume.restrict V) := by
    have hfin : volume Kpad < ⊤ := hKpad_comp.measure_lt_top
    have hind_L2 : MemLp (Kpad.indicator (fun _ : EuclideanSpace ℝ (Fin n) => Mφ)) 2
        (volume.restrict V) := by
      have h1 : MemLp (Kpad.indicator (fun _ : EuclideanSpace ℝ (Fin n) => Mφ)) 2 volume :=
        memLp_indicator_const 2 hKpad_comp.isClosed.measurableSet.nullMeasurableSet Mφ (Or.inr hfin.ne)
      exact h1.mono_measure Measure.restrict_le_self
    have hprod : Integrable
        (fun x => (Kpad.indicator (fun _ => Mφ) x) * |u x|) (volume.restrict V) :=
      hind_L2.integrable_mul huV.abs
    refine hprod.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Kpad <;> simp [hx]
  have hlim_rhs : Tendsto (fun m => ∫ x in V, u x * diffQuot k (-hSeq m) φ x)
      atTop (𝓝 (∫ x in V, u x * partialDeriv k φ x)) := by
    have hev_lt : ∀ᶠ m in atTop, hSeq m < δφ :=
      hh_tend.eventually (gt_mem_nhds hδφ_pos)
    -- Shift to an index tail where `hSeq m < δφ` so the dominating function applies for all `m`
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_lt
    have hshift_tend : Tendsto (fun m => ∫ x in V, u x * diffQuot k (-hSeq (m + N)) φ x)
        atTop (𝓝 (∫ x in V, u x * partialDeriv k φ x)) := by
      refine tendsto_integral_of_dominated_convergence
        (Kpad.indicator fun x => Mφ * |u x|) ?_ hbound_int ?_ ?_
      · intro m
        have hcont_dq : Continuous (diffQuot k (-hSeq (m + N)) φ) :=
          ((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous).div_const _
        exact huV.aestronglyMeasurable.mul hcont_dq.aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hxK : x ∈ Kpad
        · rw [indicator_of_mem hxK, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hMφ_bd (-hSeq (m + N)) (neg_ne_zero.mpr (hh_ne (m + N))) x) (abs_nonneg _)
        · rw [indicator_of_notMem hxK]
          have h1 : x ∉ tsupport φ := fun hm =>
            hxK (Metric.mem_cthickening_iff.mpr (by
              rw [Metric.infEDist_zero_of_mem hm]; exact bot_le))
          have h2 : x + (-hSeq (m + N)) • stdBasis k ∉ tsupport φ := by
            intro hm
            apply hxK
            rw [Metric.mem_cthickening_iff]
            refine le_trans (Metric.infEDist_le_edist_of_mem hm) ?_
            rw [edist_dist, dist_eq_norm]
            have hnorm : ‖x - (x + (-hSeq (m + N)) • stdBasis k)‖ = hSeq (m + N) := by
              have : x - (x + (-hSeq (m + N)) • stdBasis k) = hSeq (m + N) • stdBasis k := by
                rw [sub_add_cancel_left, neg_smul, neg_neg]
              rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos (m + N)),
                norm_stdBasis, mul_one]
            rw [hnorm]
            exact ENNReal.ofReal_le_ofReal (hN (m + N) (Nat.le_add_left N m)).le
          have hdq0 : diffQuot k (-hSeq (m + N)) φ x = 0 := by
            rw [diffQuot, image_eq_zero_of_notMem_tsupport h2,
              image_eq_zero_of_notMem_tsupport h1]
            simp
          simp [hdq0]
      · refine Eventually.of_forall fun x => ?_
        have hneg_tend : Tendsto (fun m => -hSeq (m + N)) atTop (𝓝 0) := by
          simpa using (hh_tend.comp (tendsto_add_atTop_nat N)).neg
        have hdq_tend := tendsto_diffQuot_smoothTest hφ k x hneg_tend
          (fun m => neg_ne_zero.mpr (hh_ne (m + N)))
        exact tendsto_const_nhds.mul hdq_tend
    exact (tendsto_add_atTop_iff_nat N).mp hshift_tend
  have hlim_Λ : Tendsto (fun m => ΛSeq m vφ) atTop (𝓝 (- ∫ x in V, u x * partialDeriv k φ x)) :=
    hlim_rhs.neg.congr' (hΛm_eq.mono fun _ h => h.symm)
  -- Uniqueness of cluster point in `T2Space ℝ`
  have heq : Λ₀ vφ = - ∫ x in V, u x * partialDeriv k φ x :=
    eq_of_nhds_neBot (hcl_eval.mono hlim_Λ)
  rw [hΛ₀_val] at heq
  linarith

end TruthMines.Core.Analysis.EllipticRegularity
