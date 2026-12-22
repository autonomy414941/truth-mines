/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.SUNPathLog
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.Remainders
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Group

/-!
# The quantitative local Federbush logarithmic mean on SU(N)

The local group equation is (0.10) in Bałaban, *Communications in
Mathematical Physics* 109 (1987), 249–301 (DOI 10.1007/BF01215223),
written in the left-translated chart. Equal weights recover the published
equation; probability weights are allowed here. A Banach fixed point gives
existence, uniqueness in a larger chart, and a dimension-free linearization error.

One must keep the small trace-zero chart: in high rank a fixed operator-norm
ball around the identity can contain SU(N) elements with nonzero log trace.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LogMean

open scoped Matrix.Norms.L2Operator Real Matrix BigOperators ContinuousFunctionalCalculus
open NormedSpace Set Matrix

local notation "Mat" => (fun N : ℕ => Matrix (Fin N) (Fin N) ℂ)

private noncomputable def sunOfSkew {N : ℕ} (X : Mat N) (hX : star X = -X)
    (htr : X.trace = 0) (t : ℝ) : SUN N :=
  sunExp ((-Complex.I) • X)
    (by
      change star ((-Complex.I) • X) = (-Complex.I) • X
      rw [star_smul, hX]
      simp)
    (by simp [Matrix.trace_smul,htr]) t

private theorem sunOfSkew_val {N : ℕ} (X : Mat N) (hX : star X = -X)
    (htr : X.trace = 0) (t : ℝ) :
    (sunOfSkew X hX htr t : Mat N) = exp (t • X) := by
  change exp (t • (Complex.I • ((-Complex.I) • X))) = _
  simp [smul_smul]

private theorem continuous_sunOfSkew {N : ℕ} (X : Mat N) (hX : star X = -X)
    (htr : X.trace = 0) : Continuous (sunOfSkew X hX htr) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  change Continuous (fun t : ℝ => (sunOfSkew X hX htr t : Mat N))
  change Continuous (TruthMines.Core.unitaryExp ((-Complex.I) • X))
  have h := TruthMines.Core.continuous_unitaryExpCurve (1 : Mat N) ((-Complex.I) • X)
  convert h using 1
  ext t
  simp [TruthMines.Core.unitaryExpCurve]

private def sunUnitary {N : ℕ} (u : SUN N) : unitary (Mat N) :=
  ⟨(u : Mat N), (Matrix.mem_specialUnitaryGroup_iff.mp u.2).1⟩

private theorem local_constants {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) :
    4*ρ < 1 ∧ 7*ρ < 1 ∧ ρ/(1-ρ) ≤ 2*ρ ∧
    (4*ρ)/(1-4*ρ) ≤ (9/2)*ρ ∧
    (7*ρ)/(1-7*ρ)*(1-4*ρ)⁻¹ ≤ 8*ρ := by
  have h4 : 4*ρ < 1 := by linarith
  have h7 : 7*ρ < 1 := by linarith
  refine ⟨h4,h7,?_,?_,?_⟩
  · apply (div_le_iff₀ (by linarith : 0 < 1-ρ)).2
    calc
      ρ = (2*ρ)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply (div_le_iff₀ (by linarith : 0 < 1-4*ρ)).2
    calc
      4*ρ = ((9/2)*ρ)*(8/9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [← div_eq_mul_inv, div_div]
    apply (div_le_iff₀ (by positivity : 0 < (1-7*ρ)*(1-4*ρ))).2
    calc
      7*ρ = (8*ρ)*(7/8) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          (7/8 : ℝ) ≤ (121/128)*(31/32) := by norm_num
          _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)

private theorem norm_exp_mul_unitary_sub_one_le {A : Type*} [CStarAlgebra A]
    (u : unitary A) {R : ℝ} (hR : R < 1) {x : A} (hx : ‖x‖ ≤ R) :
    ‖exp x * (u : A) - 1‖ ≤ R/(1-R) + ‖(u : A)-1‖ := by
  calc
    _ = ‖(exp x-1) * (u : A) + ((u : A)-1)‖ := by congr 1; noncomm_ring
    _ ≤ ‖(exp x-1) * (u : A)‖ + ‖(u : A)-1‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [CStarRing.norm_mul_coe_unitary _ u]
      exact add_le_add (norm_exp_sub_one_le_geometric hR hx) le_rfl

private theorem correction_le {A : Type*} [CStarAlgebra A] (u p q : unitary A)
    {x y : A} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (hx : ‖x‖ ≤ 4*ρ) (hy : ‖y‖ ≤ 4*ρ) (hu : ‖(u : A)-1‖ ≤ 2*ρ)
    (hp : (p : A) = exp (-x)*(u : A)) (hq : (q : A) = exp (-y)*(u : A)) :
    ‖(x + cfc Complex.log (p : A)) - (y + cfc Complex.log (q : A))‖ ≤
      15*ρ*‖x-y‖ := by
  obtain ⟨hR,hr,_,hRmax,hrmax⟩ := local_constants hρ hsmall
  have hx' : ‖-x‖ ≤ 4*ρ := by simpa using hx
  have hy' : ‖-y‖ ≤ 4*ρ := by simpa using hy
  have hp' : ‖(p : A)-1‖ ≤ 7*ρ := by
    rw [hp]
    linarith [norm_exp_mul_unitary_sub_one_le u hR hx']
  have hq' : ‖(q : A)-1‖ ≤ 7*ρ := by
    rw [hq]
    linarith [norm_exp_mul_unitary_sub_one_le u hR hy']
  have hxy : ‖-x-(-y)‖ = ‖x-y‖ := by rw [show -x-(-y) = -(x-y) by abel, norm_neg]
  have hdiff : ‖(p : A) - (q : A)‖ ≤ (1-4*ρ)⁻¹ * ‖x-y‖ := by
    rw [hp,hq,← sub_mul,CStarRing.norm_mul_coe_unitary _ u]
    simpa only [hxy] using norm_exp_sub_exp_le_geometric hR hx' hy'
  let e := exp (-x) - exp (-y) - (-x-(-y))
  let d := cfc Complex.log (p : A) - cfc Complex.log (q : A) - ((p : A) - (q : A))
  have he : ‖e‖ ≤ ((4*ρ)/(1-4*ρ))*‖x-y‖ := by
    simpa only [e,hxy] using norm_exp_sub_exp_sub_linear_le hR hx' hy'
  have hd : ‖d‖ ≤ 8*ρ*‖x-y‖ := by
    calc
      _ ≤ ((7*ρ)/(1-7*ρ))*‖(p : A)-(q : A)‖ := norm_log_sub_log_sub_linear_le p q hr hp' hq'
      _ ≤ ((7*ρ)/(1-7*ρ))*((1-4*ρ)⁻¹*‖x-y‖) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = ((7*ρ)/(1-7*ρ)*(1-4*ρ)⁻¹)*‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrmax (norm_nonneg _)
  have huv : ‖(-x-(-y))*((u : A)-1)‖ ≤ (2*ρ)*‖x-y‖ := by
    refine (norm_mul_le ..).trans ?_
    rw [hxy, mul_comm (2*ρ)]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have hsplit : (x + cfc Complex.log (p : A)) - (y + cfc Complex.log (q : A)) =
      d + e*(u : A) + (-x-(-y))*((u : A)-1) := by
    dsimp only [d,e]
    rw [hp,hq]
    noncomm_ring
  rw [hsplit]
  calc
    _ ≤ (‖d‖ + ‖e*(u : A)‖) + ‖(-x-(-y))*((u : A)-1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (8*ρ*‖x-y‖ + ((4*ρ)/(1-4*ρ))*‖x-y‖) + (2*ρ)*‖x-y‖ := by
      rw [CStarRing.norm_mul_coe_unitary _ u]
      exact add_le_add (add_le_add hd he) huv
    _ ≤ (8*ρ*‖x-y‖ + ((9/2)*ρ)*‖x-y‖) + (2*ρ)*‖x-y‖ := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRmax (norm_nonneg _))) le_rfl
    _ = ((29/2)*ρ)*‖x-y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hρ) (norm_nonneg _)

private def isSkewTraceless {N : ℕ} (X : Mat N) : Prop :=
  star X = -X ∧ X.trace = 0

private noncomputable def sunExpPair {N : ℕ} (X Y : Mat N)
    (hX : isSkewTraceless X) (hY : isSkewTraceless Y) (t : ℝ) : SUN N :=
  sunOfSkew X hX.1 hX.2 t * sunOfSkew Y hY.1 hY.2 t

private theorem sunExpPair_val {N : ℕ} (X Y : Mat N)
    (hX : isSkewTraceless X) (hY : isSkewTraceless Y) (t : ℝ) :
    (sunExpPair X Y hX hY t : Mat N) = exp (t • X) * exp (t • Y) := by
  change (sunOfSkew X hX.1 hX.2 t : Mat N) * (sunOfSkew Y hY.1 hY.2 t : Mat N) = _
  simp only [sunOfSkew_val]

private theorem continuous_sunExpPair {N : ℕ} (X Y : Mat N)
    (hX : isSkewTraceless X) (hY : isSkewTraceless Y) :
    Continuous (sunExpPair X Y hX hY) :=
  (continuous_sunOfSkew X hX.1 hX.2).mul (continuous_sunOfSkew Y hY.1 hY.2)

private theorem norm_time_smul_le {N : ℕ} (X : Mat N) {r t : ℝ} (hx : ‖X‖ ≤ r)
    (ht : t ∈ Icc 0 1) : ‖t • X‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg X) ht.2).trans hx

private theorem sunExpPair_near {N : ℕ} {X Y : Mat N}
    (hX : isSkewTraceless X) (hY : isSkewTraceless Y) {r s : ℝ} (hr : r < 1) (hs : s < 1)
    (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(sunExpPair X Y hX hY t : Mat N)-1‖ ≤ r/(1-r)+s/(1-s) := by
  let u := sunUnitary (sunOfSkew Y hY.1 hY.2 t)
  have hval : (u : Mat N) = exp (t • Y) := sunOfSkew_val Y hY.1 hY.2 t
  rw [sunExpPair_val, ← hval]
  exact (norm_exp_mul_unitary_sub_one_le u hr (norm_time_smul_le X hx ht)).trans
    (add_le_add le_rfl (by rw [hval]; exact norm_exp_sub_one_le_geometric hs (norm_time_smul_le Y hy ht)))

private theorem expPair_log_isSkewTraceless {N : ℕ} {X Y : Mat N}
    (hX : isSkewTraceless X) (hY : isSkewTraceless Y) {r s : ℝ} (hr : r < 1) (hs : s < 1)
    (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ s) (hrs : r/(1-r)+s/(1-s)<2) :
    isSkewTraceless (cfc Complex.log (exp X * exp Y)) := by
  let V := sunExpPair X Y hX hY
  have hV : ∀ t ∈ Icc 0 1, ‖(V t : Mat N)-1‖ < 2 := fun t ht =>
    (sunExpPair_near hX hY hr hs hx hy ht).trans_lt hrs
  have hzero : V 0 = 1 := by
    apply Subtype.ext
    simp [V,sunExpPair_val]
  have hval : (V 1 : Mat N) = exp X * exp Y := by simp [V,sunExpPair_val]
  have hV1 := hV 1 (by norm_num)
  have ht := trace_cfc_log_eq_zero_of_sun_path V hzero (continuous_sunExpPair X Y hX hY).continuousOn hV
  have hu := star_cfc_log_of_unitary (sunUnitary (V 1)) hV1
  change star (cfc Complex.log ((V 1 : SUN N) : Mat N)) =
    -cfc Complex.log ((V 1 : SUN N) : Mat N) at hu
  change (cfc Complex.log ((V 1 : SUN N) : Mat N)).trace = 0 at ht
  rw [hval] at hu ht
  exact ⟨hu,ht⟩

private theorem isSkewTraceless_neg {N : ℕ} {X : Mat N} (hX : isSkewTraceless X) :
    isSkewTraceless (-X) := by
  rcases hX with ⟨hstar,htr⟩
  exact ⟨by rw [star_neg,hstar], by rw [Matrix.trace_neg,htr,neg_zero]⟩

private theorem isSkewTraceless_add {N : ℕ} {X Y : Mat N}
    (hX : isSkewTraceless X) (hY : isSkewTraceless Y) : isSkewTraceless (X+Y) :=
  ⟨by rw [star_add,hX.1,hY.1,neg_add], by rw [Matrix.trace_add,hX.2,hY.2,add_zero]⟩

private theorem isSkewTraceless_smul_real {N : ℕ} {X : Mat N} (r : ℝ)
    (hX : isSkewTraceless X) : isSkewTraceless (r • X) :=
  ⟨by rw [star_smul, star_trivial, hX.1,smul_neg], by rw [Matrix.trace_smul,hX.2,smul_zero]⟩

private theorem isSkewTraceless_sum {N : ℕ} {ι : Type*} [Fintype ι] (a : ι → Mat N)
    (ha : ∀ i, isSkewTraceless (a i)) : isSkewTraceless (∑ i, a i) := by
  classical
  have h (s : Finset ι) : isSkewTraceless (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp [isSkewTraceless]
    | insert i s hi hs =>
      rw [Finset.sum_insert hi]
      exact isSkewTraceless_add (ha i) hs
  exact h Finset.univ

private theorem isClosed_suBall (N : ℕ) (R : ℝ) :
    IsClosed {x : Mat N | isSkewTraceless x ∧ ‖x‖ ≤ R} := by
  change IsClosed (({x : Mat N | star x = -x} ∩ {x : Mat N | x.trace = 0}) ∩
    {x : Mat N | ‖x‖ ≤ R})
  exact ((isClosed_eq (continuous_star : Continuous (star : Mat N → Mat N)) continuous_neg).inter
    (isClosed_eq
      (continuous_finsetSum _ (fun j _ => (continuous_apply j).comp (continuous_apply j)) :
        Continuous (trace : Mat N → ℂ)) continuous_const)).inter
    (isClosed_le continuous_norm continuous_const)

private noncomputable def residual {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → Mat N) (x : Mat N) :=
  ∑ i, w i • cfc Complex.log (exp (-x) * exp (a i))

private noncomputable def meanIter {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → Mat N) (x : Mat N) := x + residual w a x

private theorem meanIter_norm_sub_le {N : ℕ} {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i = 1) (a : ι → Mat N) (ha : ∀ i, isSkewTraceless (a i))
    (har : ∀ i, ‖a i‖ ≤ ρ) {x y : Mat N} (hx : isSkewTraceless x)
    (hy : isSkewTraceless y) (hxr : ‖x‖ ≤ 4*ρ) (hyr : ‖y‖ ≤ 4*ρ) :
    ‖meanIter w a x - meanIter w a y‖ ≤ 15*ρ*‖x-y‖ := by
  have he (z : Mat N) : meanIter w a z = ∑ i, w i • (z + cfc Complex.log (exp (-z) * exp (a i))) := by
    simp only [meanIter,residual,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hwsum,one_smul]
  rw [he x,he y,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * (15*ρ*‖x-y‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw i)]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      let u := sunUnitary (sunOfSkew (a i) (ha i).1 (ha i).2 1)
      let p := sunUnitary (sunExpPair (-x) (a i) (isSkewTraceless_neg hx) (ha i) 1)
      let q := sunUnitary (sunExpPair (-y) (a i) (isSkewTraceless_neg hy) (ha i) 1)
      have hu : (u : Mat N) = exp (a i) := by
        change (sunOfSkew (a i) (ha i).1 (ha i).2 (1:ℝ) : Mat N) = _
        rw [sunOfSkew_val,one_smul]
      have hp : (p : Mat N) = exp (-x) * (u : Mat N) := by
        change (sunExpPair (-x) (a i) (isSkewTraceless_neg hx) (ha i) (1:ℝ) : Mat N) = _
        rw [sunExpPair_val,one_smul,one_smul,hu]
      have hq : (q : Mat N) = exp (-y) * (u : Mat N) := by
        change (sunExpPair (-y) (a i) (isSkewTraceless_neg hy) (ha i) (1:ℝ) : Mat N) = _
        rw [sunExpPair_val,one_smul,one_smul,hu]
      have hur : ‖(u : Mat N)-1‖ ≤ 2*ρ := by
        rw [hu]
        exact (norm_exp_sub_one_le_geometric (by linarith) (har i)).trans (local_constants hρ hsmall).2.2.1
      simpa only [hp,hq,hu] using correction_le u p q hρ hsmall hxr hyr hur hp hq
    _ = _ := by rw [← Finset.sum_mul,hwsum,one_mul]

private theorem meanIter_atZero {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hsmall : ρ ≤ 1/128) (w : ι → ℝ) (a : ι → Mat N)
    (ha : ∀ i, isSkewTraceless (a i)) (har : ∀ i, ‖a i‖ ≤ ρ) :
    meanIter w a 0 = ∑ i, w i • a i := by
  simp only [meanIter,residual,neg_zero,exp_zero,one_mul,zero_add]
  exact Finset.sum_congr rfl (fun i _ => congrArg (w i • ·) <|
    cfc_log_exp_of_skew (ha i).1 (by linarith [har i,Real.pi_gt_three]))

private theorem norm_weighted_sum_le {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (a : ι → Mat N) {ρ : ℝ} (har : ∀ i, ‖a i‖ ≤ ρ) :
    ‖∑ i, w i • a i‖ ≤ ρ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i*ρ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (har i) (hw i)
    _ = ρ := by rw [← Finset.sum_mul,hwsum,one_mul]

/-- Quantitative local existence and uniqueness for the Federbush equation.
The norm is the actual matrix operator norm. The solution lies in the
trace-zero skew-adjoint chart, and no branch beyond the principal log is used. -/
private theorem existsUnique_federbush_in_chart {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i = 1) (a : ι → Mat N) (ha : ∀ i, isSkewTraceless (a i))
    (har : ∀ i, ‖a i‖ ≤ ρ) :
    ∃ x : Mat N, isSkewTraceless x ∧ ‖x‖ ≤ 2*ρ ∧ ‖x-∑ i, w i • a i‖ ≤ 30*ρ^2 ∧
      residual w a x = 0 ∧
      ∀ y : Mat N, isSkewTraceless y → ‖y‖ ≤ 4*ρ → residual w a y = 0 → y = x := by
  let F := meanIter w a
  let B : Set (Mat N) := {x | isSkewTraceless x ∧ ‖x‖ ≤ 4*ρ}
  have hB0 : (0 : Mat N) ∈ B := by simp [B,isSkewTraceless,hρ]
  have hF0 : F 0 = ∑ i, w i • a i := meanIter_atZero hsmall w a ha har
  have hF0norm : ‖F 0‖ ≤ ρ := by rw [hF0]; exact norm_weighted_sum_le w hw hwsum a har
  have hDist {u v : Mat N} (hu : u ∈ B) (hv : v ∈ B) :
      ‖F u - F v‖ ≤ 15*ρ*‖u-v‖ :=
    meanIter_norm_sub_le hρ hsmall w hw hwsum a ha har hu.1 hv.1 hu.2 hv.2
  have hMax (x : Mat N) (hx : x ∈ B) : ‖F x‖ ≤ 2*ρ := by
    have hx' : ‖x‖ ≤ 4*ρ := hx.2
    have he : ‖F x - F 0‖ ≤ 15*ρ*‖x‖ := by simpa only [sub_zero] using hDist hx hB0
    calc
      _ = ‖(F x-F 0)+F 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x-F 0‖ + ‖F 0‖ := norm_add_le _ _
      _ ≤ 15*ρ*(4*ρ)+ρ := add_le_add
        (he.trans (mul_le_mul_of_nonneg_left hx' (by positivity))) hF0norm
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show 60*ρ ≤ 1 by linarith) hρ]
  have hMaps : MapsTo F B B := by
    intro x hx
    refine ⟨isSkewTraceless_add hx.1 (isSkewTraceless_sum _ (fun i => ?_)), (hMax x hx).trans (by linarith)⟩
    apply isSkewTraceless_smul_real
    obtain ⟨hR,hr,hrho,hrmax,_⟩ := local_constants hρ hsmall
    exact expPair_log_isSkewTraceless (isSkewTraceless_neg hx.1) (ha i) hR (by linarith)
      (by simpa using hx.2) (har i) (by linarith)
  let K : NNReal := ⟨15*ρ, by positivity⟩
  have hKlt : K < 1 := by exact_mod_cast (show (15:ℝ)*ρ < 1 by linarith)
  have hContract : ContractingWith K (hMaps.restrict F B B) := by
    refine ⟨hKlt,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    change dist (F u.1) (F v.1) ≤ (15*ρ)*dist u.1 v.1
    simpa only [dist_eq_norm] using hDist u.2 v.2
  have hComplete : IsComplete B := (isClosed_suBall N (4*ρ)).isComplete
  obtain ⟨x,hx,hFx,-⟩ := ContractingWith.exists_fixedPoint' hComplete hMaps hContract hB0
    (edist_ne_top _ _)
  change F x = x at hFx
  have hX2 : ‖x‖ ≤ 2*ρ := hFx ▸ hMax x hx
  have hErr : ‖x-∑ i, w i • a i‖ ≤ 30*ρ^2 := by
    have he := hDist hx hB0
    rw [hFx,hF0,sub_zero] at he
    calc
      _ ≤ 15*ρ*‖x‖ := he
      _ ≤ 15*ρ*(2*ρ) := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = _ := by ring
  refine ⟨x,hx.1,hX2,hErr,?_,?_⟩
  · change x + residual w a x = x at hFx
    exact add_left_cancel (hFx.trans (add_zero x).symm)
  · intro y hy hYr hRes
    have hFy : F y = y := by change y + residual w a y = y; rw [hRes,add_zero]
    have he := hDist (show y ∈ B from ⟨hy,hYr⟩) hx
    rw [hFy,hFx] at he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hle := mul_le_mul_of_nonneg_right (show 15*ρ ≤ (1/8:ℝ) by linarith) (norm_nonneg (y-x))
    exact le_antisymm (by linarith) (norm_nonneg _)

private theorem sunOfSkew_inv_val {N : ℕ} (X : Mat N)
    (hX : isSkewTraceless X) :
    ((sunOfSkew X hX.1 hX.2 1)⁻¹ : SUN N).1 = exp (-X) := by
  have h : sunOfSkew X hX.1 hX.2 (-1) * sunOfSkew X hX.1 hX.2 1 = 1 := by
    apply Subtype.ext
    change (sunOfSkew X hX.1 hX.2 (-1) : Mat N) * (sunOfSkew X hX.1 hX.2 1 : Mat N) = 1
    simp only [sunOfSkew_val,neg_one_smul,one_smul]
    rw [← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left,neg_add_cancel,exp_zero]
  have h' : (sunOfSkew X hX.1 hX.2 1)⁻¹ = sunOfSkew X hX.1 hX.2 (-1) := by
    calc
      _ = (sunOfSkew X hX.1 hX.2 (-1) * sunOfSkew X hX.1 hX.2 1) *
          (sunOfSkew X hX.1 hX.2 1)⁻¹ := by rw [h,one_mul]
      _ = _ := by group
  rw [h',sunOfSkew_val,neg_one_smul]

/-- The radius-ρ identity-component chart translated by C. This avoids
the nonzero log-trace sectors which occur in large rank arbitrarily near 1
in a uniform matrix operator-norm ball. -/
def sunLogWithin {N : ℕ} (ρ : ℝ) (C U : SUN N) : Prop :=
  ∃ A : Mat N, star A = -A ∧ A.trace = 0 ∧ ‖A‖ ≤ ρ ∧
    ((C⁻¹ * U : SUN N) : Mat N) = exp A

/-- The intrinsic logarithmic residual in the translated identity chart. -/
noncomputable def sunFederbushResidual {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (u : ι → SUN N) (v : SUN N) : Mat N :=
  ∑ i, w i • cfc Complex.log ((v⁻¹ * u i : SUN N) : Mat N)

private theorem group_relative_exp {N : ℕ} {C v u : SUN N} {X A : Mat N}
    (hx : isSkewTraceless X) (ha : isSkewTraceless A)
    (hv : ((C⁻¹ * v : SUN N) : Mat N) = exp X)
    (hu : ((C⁻¹ * u : SUN N) : Mat N) = exp A) :
    ((v⁻¹ * u : SUN N) : Mat N) = exp (-X) * exp A := by
  have hvs : C⁻¹ * v = sunOfSkew X hx.1 hx.2 1 := Subtype.ext (by rw [hv,sunOfSkew_val,one_smul])
  have hus : C⁻¹ * u = sunOfSkew A ha.1 ha.2 1 := Subtype.ext (by rw [hu,sunOfSkew_val,one_smul])
  have h : v⁻¹ * u = (C⁻¹*v)⁻¹ * (C⁻¹*u) := by group
  rw [h,hvs,hus]
  change ((sunOfSkew X hx.1 hx.2 1)⁻¹ : SUN N).1 * (sunOfSkew A ha.1 ha.2 1 : Mat N) = _
  rw [sunOfSkew_inv_val X hx,sunOfSkew_val,one_smul]

/-- A genuine local SU(N)-valued logarithmic mean, unique in the
radius-4ρ translated chart. Its log is within 30ρ² of the weighted
linear mean. -/
theorem existsUnique_sunLogMeanWithin {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) (C : SUN N) (u : ι → SUN N)
    (hcharts : ∀ i, sunLogWithin ρ C (u i)) :
    ∃ v : SUN N, sunLogWithin (2*ρ) C v ∧ sunFederbushResidual w u v = 0 ∧
      ‖cfc Complex.log ((C⁻¹ * v : SUN N) : Mat N) -
        ∑ i, w i • cfc Complex.log ((C⁻¹ * u i : SUN N) : Mat N)‖ ≤ 30*ρ^2 ∧
      (∀ z : SUN N, sunLogWithin (4*ρ) C z → sunFederbushResidual w u z = 0 → z = v) := by
  classical
  unfold sunLogWithin at hcharts
  choose a hstar htr ha hval using hcharts
  have hlie i : isSkewTraceless (a i) := ⟨hstar i,htr i⟩
  obtain ⟨x,hx,hx2,herr,hzero,huniq⟩ := existsUnique_federbush_in_chart hρ hsmall w hw hwsum a hlie ha
  let v := C * sunOfSkew x hx.1 hx.2 1
  have hv : ((C⁻¹ * v : SUN N) : Mat N) = exp x := by
    have h : C⁻¹ * v = sunOfSkew x hx.1 hx.2 1 := by dsimp [v]; group
    rw [h,sunOfSkew_val,one_smul]
  have hargs (z : SUN N) (y : Mat N) (hy : isSkewTraceless y)
      (hz : ((C⁻¹ * z : SUN N) : Mat N) = exp y) :
      sunFederbushResidual w u z = residual w a y := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [group_relative_exp hy (hlie i) hz (hval i)]
  refine ⟨v,⟨x,hx.1,hx.2,hx2,hv⟩,(hargs v x hx hv).trans hzero,?_,?_⟩
  · simp_rw [hv,hval]
    have hlogx := cfc_log_exp_of_skew hx.1 (show ‖x‖ < Real.pi by linarith [Real.pi_gt_three])
    have hloga i := cfc_log_exp_of_skew (hstar i)
      (show ‖a i‖ < Real.pi by linarith [ha i,Real.pi_gt_three])
    simpa only [hlogx,hloga] using herr
  · rintro z ⟨y,hys,hyt,hyn,hyz⟩ hz
    have hy : isSkewTraceless y := ⟨hys,hyt⟩
    have he : y = x := huniq y hy hyn ((hargs z y hy hyz).symm.trans hz)
    have hC : (C⁻¹*z) = (C⁻¹*v) := Subtype.ext (by rw [hyz,hv,he])
    exact mul_left_cancel hC


end TruthMines.Core.MeasureTheory.GaugeTheory.LogMean
