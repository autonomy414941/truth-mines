module

public import TruthMines.Results.WeakNullPatchEnergy.Screen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The rest-screen Hessian and the exact longitudinal derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event} {C K H G : ℝ}

lemma smooth_dt (hY : Attached Y) (hp : p ∈ slab) (Z : Event) :
    ContDiffAt ℝ ∞ (fun z => dt Y z Z) p :=
  ((hY.J_smooth hp).clm_apply contDiffAt_const).fst

lemma smooth_k (hY : Attached Y) (hp : p ∈ slab) :
    ContDiffAt ℝ ∞ (k Y) p := smooth_dt hY hp U

lemma smooth_w (hY : Attached Y) (hp : p ∈ slab) (i : Plane) :
    ContDiffAt ℝ ∞ (w Y i) p := smooth_dt hY hp (ang i)

lemma smooth_frac (hY : Attached Y) (hp : p ∈ slab) (hu : UniformAt g Y K p) (i j : Plane) :
    ContDiffAt ℝ ∞ (frac Y i j) p :=
  ((smooth_w hY hp i).mul (smooth_w hY hp j)).div (smooth_k hY hp) (k_pos hu).ne'

lemma derivative_dt (hY : Attached Y) (hp : p ∈ slab) (X Z : Event) :
    fderiv ℝ (fun z => dt Y z Z) p X = (fderiv ℝ (J Y) p X Z).1 := by
  have h := (((hY.J_smooth hp).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const Z p (𝕜 := ℝ))).fst
  refine (DFunLike.congr_fun h.fderiv X).trans ?_
  simp

lemma frac_derivative (hY : Attached Y) (hp : p ∈ slab) (hu : UniformAt g Y K p) (i j : Plane) :
    fderiv ℝ (frac Y i j) p U =
      tilt Y i p * (fderiv ℝ (J Y) p U (ang j)).1 +
      tilt Y j p * (fderiv ℝ (J Y) p U (ang i)).1 -
      tilt Y i p * tilt Y j p * (fderiv ℝ (J Y) p U U).1 := by
  have hk := k_pos hu
  have he : (fun z => frac Y i j z * k Y z) =ᶠ[𝓝 p] fun z => w Y i z * w Y j z := by
    filter_upwards [(smooth_k hY hp).continuousAt.eventually_ne hk.ne'] with z hz
    exact div_mul_cancel₀ _ hz
  have h1 := ((smooth_frac hY hp hu i j).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((smooth_k hY hp).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((smooth_w hY hp i).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((smooth_w hY hp j).differentiableAt (by simp)).hasFDerivAt
  have h3 := DFunLike.congr_fun
    (h1.fderiv.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans h2.fderiv)) U
  have hd (A : Event) : (fderiv ℝ (J Y) p U A).1 =
      fderiv ℝ (fun z => dt Y z A) p U := (derivative_dt hY hp U A).symm
  simp only [add_apply, smul_apply, smul_eq_mul] at h3
  rw [hd, hd, hd]
  change _ = tilt Y i p * fderiv ℝ (w Y j) p U + tilt Y j p * fderiv ℝ (w Y i) p U -
    tilt Y i p * tilt Y j p * fderiv ℝ (k Y) p U
  unfold tilt
  change w Y i p * w Y j p / k Y p * fderiv ℝ (k Y) p U + _ = _ at h3
  field_simp at h3 ⊢
  linarith only [h3]

/-- The longitudinal derivative occurs as a single divergence.
In particular neither second time derivatives nor derivatives of the tilt
need an integrable majorant. -/
lemma tangent_second (hY : Attached Y) (hp : p ∈ slab) (hu : UniformAt g Y K p) (i j : Plane) :
    (fderiv ℝ (J Y) p (tangent Y p i) (tangent Y p j)).1 =
      fderiv ℝ (w Y i) p (ang j) - fderiv ℝ (frac Y i j) p U := by
  have hs (A B : Event) : fderiv ℝ (J Y) p A B = fderiv ℝ (J Y) p B A :=
    (hY.smooth _ hp).isSymmSndFDerivAt (by simp) A B
  rw [frac_derivative hY hp hu,
    show fderiv ℝ (w Y i) p (ang j) = _ from derivative_dt hY hp (ang j) (ang i)]
  simp only [tangent, map_sub, map_smul, sub_apply, smul_apply, Prod.fst_sub,
    Prod.smul_fst, smul_eq_mul, hs (ang i) (ang j), hs (ang i) U]
  ring

lemma rest_error (hY : Attached Y) (hp : p ∈ slab)
    (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (hcG : ConnectionAt g Y G p) (hG : 0 ≤ G)
    {i j : Plane} (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
    |(fderiv ℝ (w Y i) p (ang j) - fderiv ℝ (frac Y i j) p U) -
      dt Y p (g.Γ p (tangent Y p i) (tangent Y p j))| ≤ G * (K*C)^2 := by
  rw [← tangent_second hY hp hu, abs_sub_comm]
  refine ((abs_v _).trans (hcG (tangent Y p i) (tangent Y p j))).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tangent_bound hu hg hc hk hi) hG)
    (tangent_bound hu hg hc hk hj) (norm_nonneg _)
    (mul_nonneg hG (mul_nonneg (zero_le_one.trans hk) (zero_le_one.trans hc)))


lemma tangent_connection (hr : g.RegularAt p) (hl : g.NullAt p)
    (hu : UniformAt g Y K p) (i j : Plane) :
    dt Y p (g.Γ p (tangent Y p i) (tangent Y p j)) - k Y p * g.Q p i j =
      dt Y p (g.Γ p (ang i) (ang j) - g.Q p i j • U) -
      tilt Y i p * dt Y p (g.Γ p U (ang j)) -
      tilt Y j p * dt Y p (g.Γ p U (ang i)) +
      (g.Γ p U U).2.2 * frac Y i j p := by
  have hq : dt Y p (g.Γ p U U) = (g.Γ p U U).2.2 * k Y p :=
    (congrArg (dt Y p) hl.pregeodesic).trans (dt_smul _ _ _ _)
  have hf : frac Y i j p = tilt Y i p * tilt Y j p * k Y p := by
    rw [mul_assoc, tilt_k hu j, tilt, div_mul_eq_mul_div]
    rfl
  simp only [tangent, map_sub, map_smul, sub_apply, smul_apply, dt_sub, dt_smul, hq,
    hr.torsion (ang i) U, hf]
  unfold k
  ring

def shiftCost (C : ℝ) : ℝ :=
  C + C * (C + C*C) + (C*C + C^2*C) + (C*C + C^2*C) + C*C^2

lemma shiftCost_pos (hc : 1 ≤ C) : 0 < shiftCost C := by
  have := zero_lt_one.trans_le hc
  unfold shiftCost
  positivity

lemma tangent_connection_bound (hr : g.RegularAt p) (hl : g.NullAt p)
    (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K)
    {i j : Plane} (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
    |dt Y p (g.Γ p (tangent Y p i) (tangent Y p j)) - k Y p * g.Q p i j| ≤
      shiftCost C * (k Y p + ell g Y p) := by
  have hA := dt_bound hu hg hc hk (show
      ‖g.Γ p (ang i) (ang j) - g.Q p i j • U‖ ≤ C by simpa [hi, hj] using hg.AA i j)
  have hB (r s : Plane) (hx : ‖r‖ = 1) (hy : ‖s‖ = 1) :=
    tilt_dt_bound hu hg hc hk hx (show ‖g.Γ p U (ang s)‖ ≤ C by simpa [hy] using hg.UA s)
      ((congrArg Prod.fst (hr.torsion U (ang s))).trans (hl.alongU _))
  have hC : |(g.Γ p U U).2.2 * frac Y i j p| ≤ C*C^2 * (k Y p + ell g Y p) := by
    rw [abs_mul, mul_assoc]
    apply mul_le_mul ((abs_u _).trans hg.UU) _ (abs_nonneg _) (zero_le_one.trans hc)
    exact (frac_bound hu hg hc hk hi hj).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (k_pos hu).le) (sq_nonneg _))
  rw [tangent_connection hr hl hu]
  rw [shiftCost, add_mul, add_mul _ (C*C + C^2*C), add_mul _ (C*C + C^2*C)]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans ?_) hC
  exact add_le_add ((abs_sub _ _).trans (add_le_add hA (hB i j hi hj))) (hB j i hj hi)
end TruthMines.Results.WeakNullPatchEnergy

