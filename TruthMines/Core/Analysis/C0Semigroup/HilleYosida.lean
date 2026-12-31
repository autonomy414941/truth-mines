/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.UniformSpace.Cauchy
public import TruthMines.Core.Analysis.C0Semigroup.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hille–Yosida Generation Theorem for `C₀`-Semigroups of Contractions

This module proves the **Hille–Yosida Generation Theorem** (Pazy, Theorem 1.3.1; Engel–Nagel,
Theorem II.3.5; Evans, Chapter 7, §7.4.2) for unbounded linear operators `A : D →ₗ[𝕜] E` on a
subspace domain `D : Submodule 𝕜 E` of a Banach space `E` over `𝕜` (`ℝ` or `ℂ`).

## Main definitions and results

* `singleResolvent` and `opResolvent`: for `r > 0`, the bounded inverse `R(r) : E →L[𝕜] E` of
  `resolventMap A r`, constructed from bijectivity and the resolvent bound
  `r * ‖x‖ ≤ ‖(r I - A) x‖`.
* `isClosed_of_resolvent`: if `r₀ I - A` is bijective with bounded inverse for a single
  `r₀ > 0`, then `(⟨D, A⟩ : E →ₗ.[𝕜] E).IsClosed`.
* `yosidaJ` and `yosidaApprox`: the Yosida approximations `J_r = r R(r)` and
  `A_r = r (J_r - I) ∈ E →L[𝕜] E`, with `‖J_r‖ ≤ 1`, pairwise commutativity, strong convergence
  `J_r x → x` on `E` and `A_r x → A x` on `D` as `r → +∞`.
* `yosidaSemigroup`: the approximating uniformly continuous contraction semigroups
  `T_r(t) = NormedSpace.exp ((t : 𝕜) • A_r)` satisfying `‖T_r(t)‖ ≤ 1` for `t ≥ 0` and the
  difference estimate `‖T_s(t) x - T_r(t) x‖ ≤ t * ‖A_s x - A_r x‖`.
* `hilleYosida_exists_unique`: if `D` is dense in `E` and for every `r > 0`, `r I - A : D → E` is
  bijective with `r * ‖x‖ ≤ ‖(r I - A) x‖`, then `A` is the infinitesimal generator of a unique
  `C₀`-semigroup of contractions `T : C0ContractionSemigroup 𝕜 E` (and `T_r(t) x → T(t) x`
  uniformly on compact intervals `[0, t₀]`).
* `hilleYosida_iff`: full iff characterization of infinitesimal generators of `C₀`-semigroups of
  contractions on Banach spaces.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer (1983), Chapter 1, §1.3 (Theorem 1.3.1, Lemmas
  1.3.2–1.3.4).
* K.-J. Engel & R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  GTM 194, Springer (2000), Chapter II, §3.5.
* L. C. Evans, *Partial Differential Equations* (2nd ed.), GSM 19, AMS (2010), Chapter 7, §7.4.2.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Analysis.C0Semigroup

open Filter Topology MeasureTheory Set
open scoped NNReal

section ResolventConstruction

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E)

/-- Given a single `r > 0` for which `resolventMap A r : D → E` is bijective and satisfies the
a priori bound `r * ‖x‖ ≤ ‖resolventMap A r x‖`, constructs the bounded resolvent operator
`R(r) : E →L[𝕜] E` inverse to `resolventMap A r`. -/
noncomputable def singleResolvent {r : ℝ} (hr : 0 < r)
    (hbij : Function.Bijective (resolventMap A r))
    (hbound : ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖) : E →L[𝕜] E :=
  let e : D ≃ₗ[𝕜] E := LinearEquiv.ofBijective (resolventMap A r) hbij
  let L : E →ₗ[𝕜] E := D.subtype.comp e.symm.toLinearMap
  L.mkContinuous r⁻¹ fun y => by
    have h1 := hbound (e.symm y)
    have heq : resolventMap A r (e.symm y) = y := e.apply_symm_apply y
    rw [heq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr.le)
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h2
    exact h2

theorem singleResolvent_mem {r : ℝ} (hr : 0 < r)
    (hbij : Function.Bijective (resolventMap A r))
    (hbound : ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖) (y : E) :
    singleResolvent A hr hbij hbound y ∈ D :=
  ((LinearEquiv.ofBijective (resolventMap A r) hbij).symm y).2

theorem resolventMap_singleResolvent {r : ℝ} (hr : 0 < r)
    (hbij : Function.Bijective (resolventMap A r))
    (hbound : ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖) (y : E) :
    resolventMap A r ⟨singleResolvent A hr hbij hbound y,
      singleResolvent_mem A hr hbij hbound y⟩ = y :=
  (LinearEquiv.ofBijective (resolventMap A r) hbij).apply_symm_apply y

theorem singleResolvent_resolventMap {r : ℝ} (hr : 0 < r)
    (hbij : Function.Bijective (resolventMap A r))
    (hbound : ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖) (x : D) :
    singleResolvent A hr hbij hbound (resolventMap A r x) = (x : E) :=
  congrArg Subtype.val
    ((LinearEquiv.ofBijective (resolventMap A r) hbij).symm_apply_apply x)

theorem opNorm_singleResolvent_le {r : ℝ} (hr : 0 < r)
    (hbij : Function.Bijective (resolventMap A r))
    (hbound : ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖) :
    ‖singleResolvent A hr hbij hbound‖ ≤ r⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun y => ?_
  have h1 := hbound ⟨singleResolvent A hr hbij hbound y, singleResolvent_mem A hr hbij hbound y⟩
  rw [resolventMap_singleResolvent A hr hbij hbound y] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h2

/-- If `r₀ I - A` is bijective with bounded inverse for a single `r₀ > 0`, then `A` is closed. -/
theorem isClosed_of_resolvent {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbij : Function.Bijective (resolventMap A r₀))
    (hbound : ∀ x : D, r₀ * ‖(x : E)‖ ≤ ‖resolventMap A r₀ x‖) :
    (⟨D, A⟩ : E →ₗ.[𝕜] E).IsClosed := by
  rw [linearPMap_isClosed_iff_seq]
  intro u x y hux huy
  let R₀ := singleResolvent A hr₀ hbij hbound
  have hres_lim : Tendsto (fun n => resolventMap A r₀ (u n)) atTop
      (𝓝 ((r₀ : 𝕜) • x - y)) := by
    simpa [resolventMap_apply] using (hux.const_smul (r₀ : 𝕜)).sub huy
  have hu_lim' : Tendsto (fun n => (u n : E)) atTop (𝓝 (R₀ ((r₀ : 𝕜) • x - y))) := by
    have h1 := (R₀.continuous.tendsto _).comp hres_lim
    refine h1.congr fun n => ?_
    exact singleResolvent_resolventMap A hr₀ hbij hbound (u n)
  have hx_eq : x = R₀ ((r₀ : 𝕜) • x - y) := tendsto_nhds_unique hux hu_lim'
  have hx_mem : x ∈ D := hx_eq ▸ singleResolvent_mem A hr₀ hbij hbound ((r₀ : 𝕜) • x - y)
  refine ⟨hx_mem, ?_⟩
  have hval := resolventMap_singleResolvent A hr₀ hbij hbound ((r₀ : 𝕜) • x - y)
  have hsub : (⟨R₀ ((r₀ : 𝕜) • x - y), singleResolvent_mem A hr₀ hbij hbound _⟩ : D) =
      ⟨x, hx_mem⟩ := Subtype.ext hx_eq.symm
  rw [hsub, resolventMap_apply] at hval
  exact sub_right_inj.mp hval

end ResolventConstruction

section OperatorExponential

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem exp_continuous_op [CompleteSpace E] :
    Continuous (NormedSpace.exp : (E →L[𝕜] E) → (E →L[𝕜] E)) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : E →L[𝕜] E),
    ← NormedSpace.expSeries_radius_eq_top 𝕜 (E →L[𝕜] E)]
  exact NormedSpace.continuousOn_exp (𝕂 := 𝕜)

private theorem exp_add_of_commute_op [CompleteSpace E] {X Y : E →L[𝕜] E} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := 𝕜) h
    ((NormedSpace.expSeries_radius_eq_top 𝕜 (E →L[𝕜] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top 𝕜 (E →L[𝕜] E)).symm ▸ edist_lt_top _ _)

/-- Norm bound `‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖` for bounded linear operators `X : E →L[𝕜] E`. -/
theorem norm_exp_le_real_exp_norm [CompleteSpace E] (X : E →L[𝕜] E) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := 𝕜), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsumm : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ‖X‖ ^ n) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg X) _))] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖X‖)
  calc
    ‖∑' n : ℕ, ((n.factorial : 𝕜)⁻¹) • X ^ n‖
      ≤ ∑' n : ℕ, ‖((n.factorial : 𝕜)⁻¹) • X ^ n‖ :=
        norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := 𝕜) X)
    _ ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ‖X‖ ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_)
          (NormedSpace.norm_expSeries_summable' (𝕂 := 𝕜) X) hsumm
        rw [norm_smul, norm_inv, norm_natCast, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        cases n with
        | zero =>
          rw [pow_zero, pow_zero]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
        | succ m =>
          exact norm_pow_le' X (Nat.succ_pos m)

/-- For a real scalar `c : ℝ`, `NormedSpace.exp ((c : 𝕜) • (1 : E →L[𝕜] E)) = (Real.exp c : 𝕜) • 1`. -/
theorem exp_real_smul_one (c : ℝ) :
    NormedSpace.exp (((c : 𝕜) • (1 : E →L[𝕜] E))) = ((Real.exp c : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
  have h1 : ((c : 𝕜) • (1 : E →L[𝕜] E)) = algebraMap 𝕜 (E →L[𝕜] E) (c : 𝕜) := by
    rw [Algebra.algebraMap_eq_smul_one]
  have h2 : NormedSpace.exp (c : 𝕜) = ((Real.exp c : ℝ) : 𝕜) := by
    have hcomm := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := 𝕜) c
    rw [← Real.exp_eq_exp_ℝ] at hcomm
    simpa [RCLike.algebraMap_eq_ofReal] using hcomm.symm
  rw [h1, ← NormedSpace.algebraMap_exp_comm (𝕂 := 𝕜) (𝔸 := E →L[𝕜] E) (c : 𝕜), h2,
    Algebra.algebraMap_eq_smul_one]

/-- Derivative of `t ↦ NormedSpace.exp ((t : 𝕜) • B)` along `ℝ`. -/
theorem hasDerivAt_exp_real_smul [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (B : E →L[𝕜] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : 𝕜) • B))
      (NormedSpace.exp ((t : 𝕜) • B) * B) t := by
  have h1 : HasDerivAt (fun u : 𝕜 => NormedSpace.exp (u • B))
      (NormedSpace.exp ((t : 𝕜) • B) * B) (t : 𝕜) :=
    hasDerivAt_exp_smul_const B (t : 𝕜)
  have h2 : HasDerivAt (fun s : ℝ => (s : 𝕜)) (1 : 𝕜) t := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
  have hcomp := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
  simpa [Function.comp_def] using hcomp

/-- Derivative of `t ↦ NormedSpace.exp ((t : 𝕜) • B) x` along `ℝ`. -/
theorem hasDerivAt_exp_real_smul_apply [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (B : E →L[𝕜] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : 𝕜) • B) x)
      (NormedSpace.exp ((t : 𝕜) • B) (B x)) t := by
  let heval : (E →L[𝕜] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ
  have h := heval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul B t)
  simpa [heval, Function.comp_def, ContinuousLinearMap.mul_def] using h

end OperatorExponential

section YosidaApproximations

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E)
  (hres : ∀ r : ℝ, 0 < r → Function.Bijective (resolventMap A r))
  (hbound : ∀ r : ℝ, 0 < r → ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖)

/-- The resolvent family `R(r) = (r I - A)⁻¹ : E →L[𝕜] E` for `r > 0` (and `0` for `r ≤ 0`). -/
noncomputable def opResolvent (r : ℝ) : E →L[𝕜] E :=
  if hr : 0 < r then singleResolvent A hr (hres r hr) (hbound r hr) else 0

theorem opResolvent_eq {r : ℝ} (hr : 0 < r) :
    opResolvent A hres hbound r = singleResolvent A hr (hres r hr) (hbound r hr) := by
  simp [opResolvent, hr]

theorem opResolvent_mem {r : ℝ} (hr : 0 < r) (y : E) :
    opResolvent A hres hbound r y ∈ D := by
  rw [opResolvent_eq A hres hbound hr]
  exact singleResolvent_mem A hr (hres r hr) (hbound r hr) y

theorem resolventMap_opResolvent {r : ℝ} (hr : 0 < r) (y : E) :
    resolventMap A r ⟨opResolvent A hres hbound r y, opResolvent_mem A hres hbound hr y⟩ = y := by
  have hsub : (⟨opResolvent A hres hbound r y, opResolvent_mem A hres hbound hr y⟩ : D) =
      ⟨singleResolvent A hr (hres r hr) (hbound r hr) y,
        singleResolvent_mem A hr (hres r hr) (hbound r hr) y⟩ := by
    apply Subtype.ext
    dsimp only
    rw [opResolvent_eq A hres hbound hr]
  rw [hsub]
  exact resolventMap_singleResolvent A hr (hres r hr) (hbound r hr) y

theorem opResolvent_resolventMap {r : ℝ} (hr : 0 < r) (x : D) :
    opResolvent A hres hbound r (resolventMap A r x) = (x : E) := by
  rw [opResolvent_eq A hres hbound hr]
  exact singleResolvent_resolventMap A hr (hres r hr) (hbound r hr) x

theorem opNorm_opResolvent_le {r : ℝ} (hr : 0 < r) :
    ‖opResolvent A hres hbound r‖ ≤ r⁻¹ := by
  rw [opResolvent_eq A hres hbound hr]
  exact opNorm_singleResolvent_le A hr (hres r hr) (hbound r hr)

/-- Resolvent identity `R(r) - R(s) = (s - r) • R(r) ∘L R(s)` for `r, s > 0`. -/
theorem opResolvent_sub {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    opResolvent A hres hbound r - opResolvent A hres hbound s =
      ((s - r : ℝ) : 𝕜) • (opResolvent A hres hbound r).comp (opResolvent A hres hbound s) := by
  ext x
  let y : D := ⟨opResolvent A hres hbound s x, opResolvent_mem A hres hbound hs x⟩
  have hdiff : resolventMap A r y = x - ((s - r : ℝ) : 𝕜) • (y : E) := by
    have hs_eq : resolventMap A s y = x := resolventMap_opResolvent A hres hbound hs x
    rw [resolventMap_apply] at hs_eq ⊢
    have hsr : ((s - r : ℝ) : 𝕜) = (s : 𝕜) - (r : 𝕜) := by push_cast; rfl
    rw [← hs_eq, hsr, sub_smul]
    abel
  have happly := congrArg (opResolvent A hres hbound r) hdiff
  rw [opResolvent_resolventMap A hres hbound hr y, map_sub, map_smul] at happly
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, y] at happly ⊢
  have hsub := congrArg (fun z => opResolvent A hres hbound r x - z) happly
  simpa using hsub

/-- Resolvents commute: `R(r) * R(s) = R(s) * R(r)` for `r, s > 0`. -/
theorem opResolvent_commute {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Commute (opResolvent A hres hbound r) (opResolvent A hres hbound s) := by
  rw [Commute, SemiconjBy]
  by_cases hrs : r = s
  · subst hrs; rfl
  · have h1 := opResolvent_sub A hres hbound hr hs
    have h2 := opResolvent_sub A hres hbound hs hr
    have hneg : opResolvent A hres hbound r - opResolvent A hres hbound s =
        -(opResolvent A hres hbound s - opResolvent A hres hbound r) := by abel
    rw [h1, h2] at hneg
    have hne : ((s - r : ℝ) : 𝕜) ≠ 0 := by
      rw [ne_eq, RCLike.ofReal_eq_zero]
      exact sub_ne_zero.mpr (Ne.symm hrs)
    have hsr : -((r - s : ℝ) : 𝕜) = ((s - r : ℝ) : 𝕜) := by push_cast; ring
    rw [← neg_smul, hsr] at hneg
    exact smul_right_injective (E →L[𝕜] E) hne hneg

/-- The Yosida operator `J_r = r • R(r) : E →L[𝕜] E`. -/
noncomputable def yosidaJ (r : ℝ) : E →L[𝕜] E :=
  (r : 𝕜) • opResolvent A hres hbound r

/-- The Yosida approximation `A_r = r • (J_r - I) : E →L[𝕜] E`. -/
noncomputable def yosidaApprox (r : ℝ) : E →L[𝕜] E :=
  (r : 𝕜) • (yosidaJ A hres hbound r - ContinuousLinearMap.id 𝕜 E)

theorem opNorm_yosidaJ_le {r : ℝ} (hr : 0 < r) :
    ‖yosidaJ A hres hbound r‖ ≤ 1 := by
  rw [yosidaJ, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
  calc
    r * ‖opResolvent A hres hbound r‖ ≤ r * r⁻¹ :=
      mul_le_mul_of_nonneg_left (opNorm_opResolvent_le A hres hbound hr) hr.le
    _ = 1 := mul_inv_cancel₀ hr.ne'

theorem yosidaJ_sub_self {r : ℝ} (hr : 0 < r) (x : D) :
    yosidaJ A hres hbound r (x : E) - (x : E) = opResolvent A hres hbound r (A x) := by
  have h1 : opResolvent A hres hbound r ((r : 𝕜) • (x : E) - A x) = (x : E) :=
    opResolvent_resolventMap A hres hbound hr x
  rw [map_sub, map_smul] at h1
  have h2 : yosidaJ A hres hbound r (x : E) = (r : 𝕜) • opResolvent A hres hbound r (x : E) := rfl
  rw [h2]
  exact sub_eq_of_eq_add' (eq_add_of_sub_eq h1)

theorem yosidaApprox_apply_mem {r : ℝ} (hr : 0 < r) (x : D) :
    yosidaApprox A hres hbound r (x : E) = yosidaJ A hres hbound r (A x) := by
  simp only [yosidaApprox, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
  rw [yosidaJ_sub_self A hres hbound hr x]
  rfl

theorem yosidaApprox_commute {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Commute (yosidaApprox A hres hbound r) (yosidaApprox A hres hbound s) := by
  have hR := opResolvent_commute A hres hbound hr hs
  have hJ : Commute (yosidaJ A hres hbound r) (yosidaJ A hres hbound s) := by
    rw [yosidaJ, yosidaJ]
    exact (hR.smul_left (r : 𝕜)).smul_right (s : 𝕜)
  rw [yosidaApprox, yosidaApprox]
  have hsub : Commute (yosidaJ A hres hbound r - 1) (yosidaJ A hres hbound s - 1) :=
    (hJ.sub_right (Commute.one_right _)).sub_left ((Commute.one_left _).sub_right (Commute.one_right _))
  exact (hsub.smul_left (r : 𝕜)).smul_right (s : 𝕜)

/-- **Pazy, Lemma 1.3.2:** `J_r x → x` as `r → +∞` for every `x : E`, when `D` is dense. -/
theorem tendsto_yosidaJ (hdense : Dense (D : Set E)) (x : E) :
    Tendsto (fun r : ℝ => yosidaJ A hres hbound r x) atTop (𝓝 x) := by
  have hD : ∀ y : D, Tendsto (fun r : ℝ => yosidaJ A hres hbound r (y : E)) atTop (𝓝 (y : E)) := by
    intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun r : ℝ => r⁻¹ * ‖A y‖) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const ‖A y‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
    rw [yosidaJ_sub_self A hres hbound hr y]
    calc
      ‖opResolvent A hres hbound r (A y)‖
        ≤ ‖opResolvent A hres hbound r‖ * ‖A y‖ := (opResolvent A hres hbound r).le_opNorm _
      _ ≤ r⁻¹ * ‖A y‖ :=
          mul_le_mul_of_nonneg_right (opNorm_opResolvent_le A hres hbound hr) (norm_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy_ball, hy_mem⟩ := Metric.dense_iff.mp hdense x (ε / 3) (by positivity)
  have hy_dist : ‖y - x‖ < ε / 3 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hy_lim := Metric.tendsto_nhds.mp (hD ⟨y, hy_mem⟩) (ε / 3) (by positivity)
  filter_upwards [hy_lim, eventually_gt_atTop (0 : ℝ)] with r hr_lim (hr : 0 < r)
  have hsplit : yosidaJ A hres hbound r x - x =
      yosidaJ A hres hbound r (x - y) + (yosidaJ A hres hbound r y - y) + (y - x) := by
    rw [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖yosidaJ A hres hbound r (x - y)‖ < ε / 3 := by
    calc
      ‖yosidaJ A hres hbound r (x - y)‖
        ≤ ‖yosidaJ A hres hbound r‖ * ‖x - y‖ := (yosidaJ A hres hbound r).le_opNorm _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (opNorm_yosidaJ_le A hres hbound hr) (norm_nonneg _)
      _ = ‖y - x‖ := by rw [one_mul, norm_sub_rev]
      _ < ε / 3 := hy_dist
  have h2 : ‖yosidaJ A hres hbound r y - y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hr_lim
  calc
    ‖yosidaJ A hres hbound r (x - y) + (yosidaJ A hres hbound r y - y) + (y - x)‖
      ≤ ‖yosidaJ A hres hbound r (x - y) + (yosidaJ A hres hbound r y - y)‖ + ‖y - x‖ :=
        norm_add_le _ _
    _ ≤ ‖yosidaJ A hres hbound r (x - y)‖ + ‖yosidaJ A hres hbound r y - y‖ + ‖y - x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Pazy, Lemma 1.3.2:** `A_r x → A x` as `r → +∞` for every `x ∈ D`, when `D` is dense. -/
theorem tendsto_yosidaApprox (hdense : Dense (D : Set E)) (x : D) :
    Tendsto (fun r : ℝ => yosidaApprox A hres hbound r (x : E)) atTop (𝓝 (A x)) := by
  refine (tendsto_yosidaJ A hres hbound hdense (A x)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
  exact (yosidaApprox_apply_mem A hres hbound hr x).symm

/-- The approximating semigroup `T_r(t) = exp(t A_r) : E →L[𝕜] E` for `r > 0`, `t : ℝ`. -/
noncomputable def yosidaSemigroup (r : ℝ) (t : ℝ) : E →L[𝕜] E :=
  NormedSpace.exp ((t : 𝕜) • yosidaApprox A hres hbound r)

theorem yosidaSemigroup_zero (r : ℝ) :
    yosidaSemigroup A hres hbound r 0 = 1 := by
  simp [yosidaSemigroup]

theorem yosidaSemigroup_commute {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t u : ℝ) :
    Commute (yosidaSemigroup A hres hbound r t) (yosidaSemigroup A hres hbound s u) := by
  rw [yosidaSemigroup, yosidaSemigroup]
  have hA := yosidaApprox_commute A hres hbound hr hs
  exact ((hA.smul_left (t : 𝕜)).smul_right (u : 𝕜)).exp

theorem yosidaSemigroup_commute_yosidaApprox {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    Commute (yosidaSemigroup A hres hbound r t) (yosidaApprox A hres hbound s) := by
  rw [yosidaSemigroup]
  exact ((yosidaApprox_commute A hres hbound hr hs).smul_left (t : 𝕜)).exp_left

variable [CompleteSpace E]

theorem yosidaSemigroup_add (r s t : ℝ) :
    yosidaSemigroup A hres hbound r (s + t) =
      yosidaSemigroup A hres hbound r s * yosidaSemigroup A hres hbound r t := by
  rw [yosidaSemigroup, yosidaSemigroup, yosidaSemigroup]
  have hadd : ((s + t : ℝ) : 𝕜) • yosidaApprox A hres hbound r =
      (s : 𝕜) • yosidaApprox A hres hbound r + (t : 𝕜) • yosidaApprox A hres hbound r := by
    push_cast
    rw [add_smul]
  rw [hadd]
  refine exp_add_of_commute_op ?_
  exact ((Commute.refl (yosidaApprox A hres hbound r)).smul_left (s : 𝕜)).smul_right (t : 𝕜)

/-- **Contractivity of Yosida semigroups:** `‖T_r(t)‖ ≤ 1` for all `r > 0` and `t ≥ 0`. -/
theorem opNorm_yosidaSemigroup_le_one {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ‖yosidaSemigroup A hres hbound r t‖ ≤ 1 := by
  rw [yosidaSemigroup, yosidaApprox]
  have hsplit : (t : 𝕜) • ((r : 𝕜) • (yosidaJ A hres hbound r - ContinuousLinearMap.id 𝕜 E)) =
      (((t * r : ℝ) : 𝕜) • yosidaJ A hres hbound r) +
        (((-(t * r) : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    have htr : (t : 𝕜) * (r : 𝕜) = ((t * r : ℝ) : 𝕜) := by push_cast; rfl
    have hntr : -((t * r : ℝ) : 𝕜) = ((-(t * r) : ℝ) : 𝕜) := by push_cast; rfl
    rw [htr, sub_eq_add_neg, ← neg_smul, hntr]
    rfl
  rw [hsplit]
  have hcomm : Commute (((t * r : ℝ) : 𝕜) • yosidaJ A hres hbound r)
      (((-(t * r) : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) :=
    (Commute.one_right _).smul_right _
  rw [exp_add_of_commute_op hcomm, exp_real_smul_one, mul_smul_comm, mul_one,
    norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  have hJnorm : ‖((t * r : ℝ) : 𝕜) • yosidaJ A hres hbound r‖ ≤ t * r := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg ht hr.le)]
    calc
      t * r * ‖yosidaJ A hres hbound r‖ ≤ t * r * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_yosidaJ_le A hres hbound hr) (mul_nonneg ht hr.le)
      _ = t * r := mul_one _
  calc
    Real.exp (-(t * r)) * ‖NormedSpace.exp (((t * r : ℝ) : 𝕜) • yosidaJ A hres hbound r)‖
      ≤ Real.exp (-(t * r)) * Real.exp ‖((t * r : ℝ) : 𝕜) • yosidaJ A hres hbound r‖ :=
        mul_le_mul_of_nonneg_left (norm_exp_le_real_exp_norm _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(t * r)) * Real.exp (t * r) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJnorm) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem norm_yosidaSemigroup_apply_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (x : E) :
    ‖yosidaSemigroup A hres hbound r t x‖ ≤ ‖x‖ := by
  calc
    ‖yosidaSemigroup A hres hbound r t x‖
      ≤ ‖yosidaSemigroup A hres hbound r t‖ * ‖x‖ := (yosidaSemigroup A hres hbound r t).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (opNorm_yosidaSemigroup_le_one A hres hbound hr ht)
        (norm_nonneg x)
    _ = ‖x‖ := one_mul _

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- **Pazy, Lemma 1.3.3 (difference estimate):** for `r, s > 0`, `t ≥ 0`, and `x : E`,
`‖T_s(t) x - T_r(t) x‖ ≤ t * ‖A_s x - A_r x‖`. -/
theorem norm_yosidaSemigroup_sub_le {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) (x : E) :
    ‖yosidaSemigroup A hres hbound s t x - yosidaSemigroup A hres hbound r t x‖ ≤
      t * ‖yosidaApprox A hres hbound s x - yosidaApprox A hres hbound r x‖ := by
  let φK : 𝕜 → E →L[𝕜] E := fun z =>
    NormedSpace.exp (((t : 𝕜) - z) • yosidaApprox A hres hbound r) *
      NormedSpace.exp (z • yosidaApprox A hres hbound s)
  let ψK : 𝕜 → E →L[𝕜] E := fun z =>
    NormedSpace.exp (((t : 𝕜) - z) • yosidaApprox A hres hbound r) *
      NormedSpace.exp (z • yosidaApprox A hres hbound s) *
      (yosidaApprox A hres hbound s - yosidaApprox A hres hbound r)
  let φ : ℝ → E →L[𝕜] E := fun u =>
    yosidaSemigroup A hres hbound r (t - u) * yosidaSemigroup A hres hbound s u
  let ψ : ℝ → E →L[𝕜] E := fun u =>
    yosidaSemigroup A hres hbound r (t - u) * yosidaSemigroup A hres hbound s u *
      (yosidaApprox A hres hbound s - yosidaApprox A hres hbound r)
  have hderiv : ∀ u : ℝ, HasDerivAt φ (ψ u) u := by
    intro u
    have h1 : HasDerivAt (fun z : 𝕜 => NormedSpace.exp (((t : 𝕜) - z) • yosidaApprox A hres hbound r))
        (-(NormedSpace.exp (((t : 𝕜) - (u : 𝕜)) • yosidaApprox A hres hbound r) *
          yosidaApprox A hres hbound r)) (u : 𝕜) := by
      have ha := hasDerivAt_exp_smul_const (yosidaApprox A hres hbound r) ((t : 𝕜) - (u : 𝕜))
      have hb := ha.scomp (u : 𝕜) ((hasDerivAt_const (u : 𝕜) (t : 𝕜)).sub (hasDerivAt_id (u : 𝕜)))
      simpa [Function.comp_def] using hb
    have h2 : HasDerivAt (fun z : 𝕜 => NormedSpace.exp (z • yosidaApprox A hres hbound s))
        (NormedSpace.exp ((u : 𝕜) • yosidaApprox A hres hbound s) *
          yosidaApprox A hres hbound s) (u : 𝕜) :=
      hasDerivAt_exp_smul_const (yosidaApprox A hres hbound s) (u : 𝕜)
    have hmulK : HasDerivAt φK (ψK (u : 𝕜)) (u : 𝕜) := by
      refine (h1.mul h2).congr_deriv ?_
      have hcomm : Commute (yosidaApprox A hres hbound r) (yosidaSemigroup A hres hbound s u) :=
        (yosidaSemigroup_commute_yosidaApprox A hres hbound hs hr u).symm
      dsimp only [yosidaSemigroup] at hcomm
      simp only [ψK, sub_eq_add_neg, neg_mul]
      rw [mul_assoc, hcomm.eq, ← mul_assoc, ← mul_assoc, ← mul_neg, ← mul_add]
      congr 1
      abel
    have hofReal : HasDerivAt (fun v : ℝ => (v : 𝕜)) (1 : 𝕜) u := by
      simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
    have hcomp := (hmulK.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hofReal
    have hφ_eq : (fun v : ℝ => φK (v : 𝕜)) = φ := by
      ext v y
      simp [φK, φ, yosidaSemigroup]
    have hψ_eq : ψK (u : 𝕜) = ψ u := by
      simp [ψK, ψ, yosidaSemigroup]
    simpa [Function.comp_def, hφ_eq, hψ_eq] using hcomp
  have hderiv_apply : ∀ u : ℝ, HasDerivAt (fun v => φ v x) (ψ u x) u := by
    intro u
    let heval : (E →L[𝕜] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ
    simpa [heval, Function.comp_def] using heval.hasFDerivAt.comp_hasDerivAt u (hderiv u)
  have hcont_ψ : Continuous (fun u : ℝ => ψ u x) := by
    have hc1 : Continuous (fun u : ℝ => yosidaSemigroup A hres hbound r (t - u)) :=
      exp_continuous_op.comp
        (((RCLike.ofRealCLM (K := 𝕜)).continuous.comp (continuous_const.sub continuous_id)).smul
          continuous_const)
    have hc2 : Continuous (fun u : ℝ => yosidaSemigroup A hres hbound s u) :=
      exp_continuous_op.comp
        ((RCLike.ofRealCLM (K := 𝕜)).continuous.smul continuous_const)
    have hcψ : Continuous ψ := (hc1.mul hc2).mul continuous_const
    exact (ContinuousLinearMap.apply 𝕜 E x).continuous.comp hcψ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun u _ => (hderiv_apply u).continuousAt.continuousWithinAt)
    (fun u _ => hderiv_apply u)
    (hcont_ψ.intervalIntegrable 0 t)
  have hφt : φ t x = yosidaSemigroup A hres hbound s t x := by
    simp [φ, yosidaSemigroup_zero]
  have hφ0 : φ 0 x = yosidaSemigroup A hres hbound r t x := by
    simp [φ, yosidaSemigroup_zero]
  rw [hφt, hφ0] at hftc
  rw [← hftc]
  have hbound_int := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun u : ℝ => ψ u x)
    (C := ‖yosidaApprox A hres hbound s x - yosidaApprox A hres hbound r x‖)
    (fun u hu => by
      rw [Set.uIoc_of_le ht] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
      simp only [ψ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        sub_apply]
      calc
        ‖yosidaSemigroup A hres hbound r (t - u)
            (yosidaSemigroup A hres hbound s u
              (yosidaApprox A hres hbound s x - yosidaApprox A hres hbound r x))‖
          ≤ ‖yosidaSemigroup A hres hbound s u
              (yosidaApprox A hres hbound s x - yosidaApprox A hres hbound r x)‖ :=
            norm_yosidaSemigroup_apply_le A hres hbound hr htu _
        _ ≤ ‖yosidaApprox A hres hbound s x - yosidaApprox A hres hbound r x‖ :=
            norm_yosidaSemigroup_apply_le A hres hbound hs hu0 _)
  rw [sub_zero, abs_of_nonneg ht, mul_comm] at hbound_int
  exact hbound_int

/-- Integral identity for the Yosida semigroup `T_r`:
`T_r(t) x - x = ∫ s in 0..t, T_r(s) (A_r x)`. -/
theorem yosidaSemigroup_sub_self_eq_integral {r t : ℝ} (ht : 0 ≤ t) (x : E) :
    yosidaSemigroup A hres hbound r t x - x =
      ∫ u in (0 : ℝ)..t, yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r x) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => yosidaSemigroup A hres hbound r v x)
      (yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r x)) u :=
    hasDerivAt_exp_real_smul_apply (yosidaApprox A hres hbound r) x
  have hcont : Continuous
      (fun u : ℝ => yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r x)) := by
    have hc : Continuous (fun u : ℝ => yosidaSemigroup A hres hbound r u) :=
      exp_continuous_op.comp
        ((RCLike.ofRealCLM (K := 𝕜)).continuous.smul continuous_const)
    exact (ContinuousLinearMap.apply 𝕜 E _).continuous.comp hc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
    (fun u _ => hderiv u)
    (hcont.intervalIntegrable 0 t)
  simpa [yosidaSemigroup_zero] using hftc.symm

/-- Uniform Cauchy property of `r ↦ T_r(t) x` on every compact interval `[0, t₀]`. -/
theorem yosidaSemigroup_uniform_cauchy (hdense : Dense (D : Set E))
    (x : E) {t₀ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ r s : ℝ, M ≤ r → M ≤ s → ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ‖yosidaSemigroup A hres hbound s t x - yosidaSemigroup A hres hbound r t x‖ < ε := by
  obtain ⟨y, hy_ball, hy_mem⟩ := Metric.dense_iff.mp hdense x (ε / 3) (by positivity)
  have hy_dist : ‖x - y‖ < ε / 3 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_ball
  let t₁ : ℝ := max t₀ 1
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlim := Metric.tendsto_nhds.mp
    (tendsto_yosidaApprox A hres hbound hdense ⟨y, hy_mem⟩) (ε / (6 * t₁)) (by positivity)
  rw [Filter.eventually_atTop] at hlim
  obtain ⟨M₀, hM₀⟩ := hlim
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r s hrM hsM t ht0 htt0
  have hr : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hrM
  have hs : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hsM
  have hr0 : M₀ ≤ r := le_trans (le_max_left _ _) hrM
  have hs0 : M₀ ≤ s := le_trans (le_max_left _ _) hsM
  have hAdiff : ‖yosidaApprox A hres hbound s y - yosidaApprox A hres hbound r y‖ < ε / (3 * t₁) := by
    calc
      ‖yosidaApprox A hres hbound s y - yosidaApprox A hres hbound r y‖
        = dist (yosidaApprox A hres hbound s y) (yosidaApprox A hres hbound r y) :=
          (dist_eq_norm _ _).symm
      _ ≤ dist (yosidaApprox A hres hbound s y) (A ⟨y, hy_mem⟩) +
            dist (A ⟨y, hy_mem⟩) (yosidaApprox A hres hbound r y) := dist_triangle _ _ _
      _ = dist (yosidaApprox A hres hbound s y) (A ⟨y, hy_mem⟩) +
            dist (yosidaApprox A hres hbound r y) (A ⟨y, hy_mem⟩) := by rw [dist_comm (A ⟨y, hy_mem⟩)]
      _ < ε / (6 * t₁) + ε / (6 * t₁) := add_lt_add (hM₀ s hs0) (hM₀ r hr0)
      _ = ε / (3 * t₁) := by ring
  have hsplit : yosidaSemigroup A hres hbound s t x - yosidaSemigroup A hres hbound r t x =
      yosidaSemigroup A hres hbound s t (x - y) +
        (yosidaSemigroup A hres hbound s t y - yosidaSemigroup A hres hbound r t y) +
        yosidaSemigroup A hres hbound r t (y - x) := by
    rw [map_sub, map_sub]
    abel
  rw [hsplit]
  have h1 : ‖yosidaSemigroup A hres hbound s t (x - y)‖ < ε / 3 :=
    lt_of_le_of_lt (norm_yosidaSemigroup_apply_le A hres hbound hs ht0 (x - y)) hy_dist
  have h2 : ‖yosidaSemigroup A hres hbound s t y - yosidaSemigroup A hres hbound r t y‖ < ε / 3 := by
    calc
      ‖yosidaSemigroup A hres hbound s t y - yosidaSemigroup A hres hbound r t y‖
        ≤ t * ‖yosidaApprox A hres hbound s y - yosidaApprox A hres hbound r y‖ :=
          norm_yosidaSemigroup_sub_le A hres hbound hr hs ht0 y
      _ ≤ t₁ * ‖yosidaApprox A hres hbound s y - yosidaApprox A hres hbound r y‖ :=
          mul_le_mul_of_nonneg_right (le_trans htt0 (le_max_left _ _)) (norm_nonneg _)
      _ < t₁ * (ε / (3 * t₁)) := mul_lt_mul_of_pos_left hAdiff ht₁_pos
      _ = ε / 3 := by field_simp [ht₁_pos.ne']
  have h3 : ‖yosidaSemigroup A hres hbound r t (y - x)‖ < ε / 3 := by
    calc
      ‖yosidaSemigroup A hres hbound r t (y - x)‖ ≤ ‖y - x‖ :=
        norm_yosidaSemigroup_apply_le A hres hbound hr ht0 (y - x)
      _ = ‖x - y‖ := norm_sub_rev y x
      _ < ε / 3 := hy_dist
  calc
    ‖yosidaSemigroup A hres hbound s t (x - y) +
        (yosidaSemigroup A hres hbound s t y - yosidaSemigroup A hres hbound r t y) +
        yosidaSemigroup A hres hbound r t (y - x)‖
      ≤ ‖yosidaSemigroup A hres hbound s t (x - y) +
          (yosidaSemigroup A hres hbound s t y - yosidaSemigroup A hres hbound r t y)‖ +
          ‖yosidaSemigroup A hres hbound r t (y - x)‖ := norm_add_le _ _
    _ ≤ ‖yosidaSemigroup A hres hbound s t (x - y)‖ +
          ‖yosidaSemigroup A hres hbound s t y - yosidaSemigroup A hres hbound r t y‖ +
          ‖yosidaSemigroup A hres hbound r t (y - x)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Pointwise convergence of `r ↦ T_r(t) x` as `r → +∞`. -/
theorem exists_tendsto_yosidaSemigroup (hdense : Dense (D : Set E)) (t : ℝ≥0) (x : E) :
    ∃ y : E, Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r (t : ℝ) x) atTop (𝓝 y) := by
  have hcauchy_seq : CauchySeq (fun n : ℕ => yosidaSemigroup A hres hbound (n + 1 : ℝ) (t : ℝ) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, _, hM⟩ := yosidaSemigroup_uniform_cauchy A hres hbound hdense x (t₀ := (t : ℝ)) hε
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm' : M ≤ (m + 1 : ℝ) := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hn' : M ≤ (n + 1 : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact hM (n + 1 : ℝ) (m + 1 : ℝ) hn' hm' (t : ℝ) t.2 le_rfl
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy_seq
  refine ⟨y, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, _, hM⟩ :=
    yosidaSemigroup_uniform_cauchy A hres hbound hdense x (t₀ := (t : ℝ)) (half_pos hε)
  have hy_ev := Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop] at hy_ev
  obtain ⟨N₁, hN₁⟩ := hy_ev
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge M
  let N := max N₁ N₂
  have hN_ge : M ≤ (N + 1 : ℝ) := by
    have : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have hN_dist : dist (yosidaSemigroup A hres hbound (N + 1 : ℝ) (t : ℝ) x) y < ε / 2 :=
    hN₁ N (le_max_left _ _)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun r hrM => ?_⟩
  calc
    dist (yosidaSemigroup A hres hbound r (t : ℝ) x) y
      ≤ dist (yosidaSemigroup A hres hbound r (t : ℝ) x)
          (yosidaSemigroup A hres hbound (N + 1 : ℝ) (t : ℝ) x) +
        dist (yosidaSemigroup A hres hbound (N + 1 : ℝ) (t : ℝ) x) y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ hN_dist
        rw [dist_eq_norm]
        exact hM (N + 1 : ℝ) r hN_ge hrM (t : ℝ) t.2 le_rfl
    _ = ε := add_halves ε

/-- The pointwise limit operator family `T(t) x = lim_{r → +∞} T_r(t) x`. -/
noncomputable def hilleYosidaLimitFun (t : ℝ≥0) (x : E) : E :=
  limUnder atTop (fun r : ℝ => yosidaSemigroup A hres hbound r (t : ℝ) x)

theorem tendsto_hilleYosidaLimitFun (hdense : Dense (D : Set E)) (t : ℝ≥0) (x : E) :
    Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r (t : ℝ) x) atTop
      (𝓝 (hilleYosidaLimitFun A hres hbound t x)) := by
  obtain ⟨y, hy⟩ := exists_tendsto_yosidaSemigroup A hres hbound hdense t x
  rw [hilleYosidaLimitFun, hy.limUnder_eq]
  exact hy

/-- Uniform convergence `T_r(t) x → T(t) x` on every compact interval `[0, t₀]`. -/
theorem yosidaSemigroup_uniform_tendsto (hdense : Dense (D : Set E))
    (x : E) {t₀ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, M ≤ r → ∀ t : ℝ≥0, (t : ℝ) ≤ t₀ →
      ‖yosidaSemigroup A hres hbound r (t : ℝ) x - hilleYosidaLimitFun A hres hbound t x‖ ≤ ε := by
  obtain ⟨M, hM_pos, hM⟩ := yosidaSemigroup_uniform_cauchy A hres hbound hdense x (t₀ := t₀) hε
  refine ⟨M, hM_pos, fun r hrM t htt0 => ?_⟩
  have hlim := tendsto_hilleYosidaLimitFun A hres hbound hdense t x
  have hnorm_lim : Tendsto
      (fun s : ℝ => ‖yosidaSemigroup A hres hbound r (t : ℝ) x -
        yosidaSemigroup A hres hbound s (t : ℝ) x‖)
      atTop (𝓝 ‖yosidaSemigroup A hres hbound r (t : ℝ) x -
        hilleYosidaLimitFun A hres hbound t x‖) :=
    (tendsto_const_nhds.sub hlim).norm
  refine le_of_tendsto hnorm_lim ?_
  filter_upwards [eventually_ge_atTop M] with s hsM
  rw [norm_sub_rev]
  exact (hM r s hrM hsM (t : ℝ) t.2 htt0).le

/-- The limiting `C₀` contraction semigroup constructed by the Hille–Yosida theorem. -/
noncomputable def hilleYosidaSemigroup (hdense : Dense (D : Set E)) :
    C0ContractionSemigroup 𝕜 E where
  toFun t :=
    let L : E →ₗ[𝕜] E :=
      { toFun := hilleYosidaLimitFun A hres hbound t
        map_add' := fun x y => by
          have hx := tendsto_hilleYosidaLimitFun A hres hbound hdense t x
          have hy := tendsto_hilleYosidaLimitFun A hres hbound hdense t y
          have hxy := tendsto_hilleYosidaLimitFun A hres hbound hdense t (x + y)
          have hsum : Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r (t : ℝ) (x + y))
              atTop (𝓝 (hilleYosidaLimitFun A hres hbound t x +
                hilleYosidaLimitFun A hres hbound t y)) := by
            simpa only [_root_.map_add] using hx.add hy
          exact tendsto_nhds_unique hxy hsum
        map_smul' := fun c x => by
          have hx := tendsto_hilleYosidaLimitFun A hres hbound hdense t x
          have hcx := tendsto_hilleYosidaLimitFun A hres hbound hdense t (c • x)
          have hsm : Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r (t : ℝ) (c • x))
              atTop (𝓝 (c • hilleYosidaLimitFun A hres hbound t x)) := by
            simpa only [map_smul] using hx.const_smul c
          exact tendsto_nhds_unique hcx hsm }
    L.mkContinuous 1 fun x => by
      rw [one_mul]
      have hx := (tendsto_hilleYosidaLimitFun A hres hbound hdense t x).norm
      refine le_of_tendsto hx ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
      exact norm_yosidaSemigroup_apply_le A hres hbound hr t.2 x
  map_zero' := by
    ext x
    change hilleYosidaLimitFun A hres hbound 0 x = x
    have h1 := tendsto_hilleYosidaLimitFun A hres hbound hdense 0 x
    have h2 : Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r (0 : ℝ≥0) x) atTop (𝓝 x) := by
      simp [yosidaSemigroup_zero]
    exact tendsto_nhds_unique h1 h2
  map_add' s t := by
    ext x
    change hilleYosidaLimitFun A hres hbound (s + t) x =
      hilleYosidaLimitFun A hres hbound s (hilleYosidaLimitFun A hres hbound t x)
    have hL := tendsto_hilleYosidaLimitFun A hres hbound hdense (s + t) x
    have hR : Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r ((s + t : ℝ≥0) : ℝ) x)
        atTop (𝓝 (hilleYosidaLimitFun A hres hbound s (hilleYosidaLimitFun A hres hbound t x))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hs_lim := Metric.tendsto_nhds.mp
        (tendsto_hilleYosidaLimitFun A hres hbound hdense s
          (hilleYosidaLimitFun A hres hbound t x)) (ε / 2) (half_pos hε)
      have ht_lim := Metric.tendsto_nhds.mp
        (tendsto_hilleYosidaLimitFun A hres hbound hdense t x) (ε / 2) (half_pos hε)
      filter_upwards [hs_lim, ht_lim, eventually_gt_atTop (0 : ℝ)] with r hrs hrt (hr : 0 < r)
      have hmul : yosidaSemigroup A hres hbound r ((s + t : ℝ≥0) : ℝ) x =
          yosidaSemigroup A hres hbound r (s : ℝ) (yosidaSemigroup A hres hbound r (t : ℝ) x) := by
        rw [NNReal.coe_add, yosidaSemigroup_add, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
      rw [hmul]
      calc
        dist (yosidaSemigroup A hres hbound r (s : ℝ) (yosidaSemigroup A hres hbound r (t : ℝ) x))
            (hilleYosidaLimitFun A hres hbound s (hilleYosidaLimitFun A hres hbound t x))
          ≤ dist (yosidaSemigroup A hres hbound r (s : ℝ) (yosidaSemigroup A hres hbound r (t : ℝ) x))
              (yosidaSemigroup A hres hbound r (s : ℝ) (hilleYosidaLimitFun A hres hbound t x)) +
            dist (yosidaSemigroup A hres hbound r (s : ℝ) (hilleYosidaLimitFun A hres hbound t x))
              (hilleYosidaLimitFun A hres hbound s (hilleYosidaLimitFun A hres hbound t x)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            refine add_lt_add ?_ hrs
            rw [dist_eq_norm, ← map_sub]
            exact lt_of_le_of_lt (norm_yosidaSemigroup_apply_le A hres hbound hr s.2 _)
              (by simpa [dist_eq_norm] using hrt)
        _ = ε := add_halves ε
    exact tendsto_nhds_unique hL hR
  opNorm_le_one' t :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  continuous_apply' x := by
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨M, _, hM⟩ :=
      yosidaSemigroup_uniform_tendsto A hres hbound hdense x (t₀ := (t : ℝ) + 1)
        (ε := ε / 3) (by positivity)
    have hcont_M : Continuous (fun s : ℝ≥0 => yosidaSemigroup A hres hbound M (s : ℝ) x) := by
      have hc : Continuous (fun u : ℝ => yosidaSemigroup A hres hbound M u) :=
        exp_continuous_op.comp
          ((RCLike.ofRealCLM (K := 𝕜)).continuous.smul continuous_const)
      exact ((ContinuousLinearMap.apply 𝕜 E x).continuous.comp hc).comp NNReal.continuous_coe
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp hcont_M t (ε / 3) (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs => ?_⟩
    have hs_le : (s : ℝ) ≤ (t : ℝ) + 1 := by
      have h1 : dist (s : ℝ) (t : ℝ) < 1 := lt_of_lt_of_le hs (min_le_right _ _)
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have ht_le : (t : ℝ) ≤ (t : ℝ) + 1 := by linarith
    have hs_unif : dist (hilleYosidaLimitFun A hres hbound s x)
        (yosidaSemigroup A hres hbound M (s : ℝ) x) ≤ ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact hM M le_rfl s hs_le
    have ht_unif : dist (yosidaSemigroup A hres hbound M (t : ℝ) x)
        (hilleYosidaLimitFun A hres hbound t x) ≤ ε / 3 := by
      rw [dist_eq_norm]
      exact hM M le_rfl t ht_le
    have hmid : dist (yosidaSemigroup A hres hbound M (s : ℝ) x)
        (yosidaSemigroup A hres hbound M (t : ℝ) x) < ε / 3 :=
      hδ' s (lt_of_lt_of_le hs (min_le_left _ _))
    change dist (hilleYosidaLimitFun A hres hbound s x)
      (hilleYosidaLimitFun A hres hbound t x) < ε
    calc
      dist (hilleYosidaLimitFun A hres hbound s x) (hilleYosidaLimitFun A hres hbound t x)
        ≤ dist (hilleYosidaLimitFun A hres hbound s x)
            (yosidaSemigroup A hres hbound M (s : ℝ) x) +
          dist (yosidaSemigroup A hres hbound M (s : ℝ) x)
            (hilleYosidaLimitFun A hres hbound t x) := dist_triangle _ _ _
      _ ≤ dist (hilleYosidaLimitFun A hres hbound s x)
            (yosidaSemigroup A hres hbound M (s : ℝ) x) +
          (dist (yosidaSemigroup A hres hbound M (s : ℝ) x)
            (yosidaSemigroup A hres hbound M (t : ℝ) x) +
          dist (yosidaSemigroup A hres hbound M (t : ℝ) x)
            (hilleYosidaLimitFun A hres hbound t x)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring

theorem hilleYosidaSemigroup_apply (hdense : Dense (D : Set E)) (t : ℝ≥0) (x : E) :
    hilleYosidaSemigroup A hres hbound hdense t x = hilleYosidaLimitFun A hres hbound t x :=
  rfl

/-- Identification of the infinitesimal generator of `hilleYosidaSemigroup` with `A`. -/
theorem isGenerator_hilleYosidaSemigroup (hdense : Dense (D : Set E)) :
    IsGenerator A (hilleYosidaSemigroup A hres hbound hdense) := by
  let T := hilleYosidaSemigroup A hres hbound hdense
  have hsub_gen : ∀ x : D,
      HasDerivWithinAt (fun t : ℝ => T t.toNNReal (x : E)) (A x) (Ici 0) 0 := by
    intro x
    have hint_eq : ∀ t : ℝ, 0 ≤ t →
        T t.toNNReal (x : E) - (x : E) = ∫ u in (0 : ℝ)..t, T u.toNNReal (A x) := by
      intro t ht
      have hL : Tendsto (fun r : ℝ => yosidaSemigroup A hres hbound r t (x : E) - (x : E))
          atTop (𝓝 (T t.toNNReal (x : E) - (x : E))) := by
        have h1 := tendsto_hilleYosidaLimitFun A hres hbound hdense t.toNNReal (x : E)
        rw [Real.coe_toNNReal t ht] at h1
        exact h1.sub tendsto_const_nhds
      have hR : Tendsto
          (fun r : ℝ => ∫ u in (0 : ℝ)..t,
            yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r (x : E)))
          atTop (𝓝 (∫ u in (0 : ℝ)..t, T u.toNNReal (A x))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact Eventually.of_forall fun _ => by simpa using hε
        · obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
            yosidaSemigroup_uniform_tendsto A hres hbound hdense (A x) (t₀ := t)
              (ε := ε / (3 * t)) (by positivity)
          have hA_ev := Metric.tendsto_nhds.mp
            (tendsto_yosidaApprox A hres hbound hdense x) (ε / (3 * t)) (by positivity)
          rw [Filter.eventually_atTop] at hA_ev
          obtain ⟨M₂, hM₂⟩ := hA_ev
          rw [Filter.eventually_atTop]
          refine ⟨max M₁ M₂, fun r hrM => ?_⟩
          have hr : 0 < r := lt_of_lt_of_le hM₁_pos (le_trans (le_max_left _ _) hrM)
          have hr1 : M₁ ≤ r := le_trans (le_max_left _ _) hrM
          have hr2 : M₂ ≤ r := le_trans (le_max_right _ _) hrM
          have hc_r : Continuous (fun u : ℝ =>
              yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r (x : E))) := by
            have hc : Continuous (fun u : ℝ => yosidaSemigroup A hres hbound r u) :=
              exp_continuous_op.comp
                ((RCLike.ofRealCLM (K := 𝕜)).continuous.smul continuous_const)
            exact (ContinuousLinearMap.apply 𝕜 E _).continuous.comp hc
          rw [dist_eq_norm, ← intervalIntegral.integral_sub
            (hc_r.intervalIntegrable 0 t)
            ((T.continuous_apply_real (A x)).intervalIntegrable 0 t)]
          have hbound_int := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := 0) (b := t)
            (f := fun u : ℝ =>
              yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r (x : E)) -
                T u.toNNReal (A x))
            (C := 2 * (ε / (3 * t)))
            (fun u hu => by
              rw [Set.uIoc_of_le ht] at hu
              have hu0 : 0 ≤ u := hu.1.le
              have hut : u ≤ t := hu.2
              have hsplit : yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r (x : E)) -
                  T u.toNNReal (A x) =
                  yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r (x : E) - A x) +
                  (yosidaSemigroup A hres hbound r u (A x) - T u.toNNReal (A x)) := by
                rw [map_sub]
                abel
              rw [hsplit]
              have h1 : ‖yosidaSemigroup A hres hbound r u
                  (yosidaApprox A hres hbound r (x : E) - A x)‖ ≤ ε / (3 * t) := by
                calc
                  ‖yosidaSemigroup A hres hbound r u
                      (yosidaApprox A hres hbound r (x : E) - A x)‖
                    ≤ ‖yosidaApprox A hres hbound r (x : E) - A x‖ :=
                      norm_yosidaSemigroup_apply_le A hres hbound hr hu0 _
                  _ = dist (yosidaApprox A hres hbound r (x : E)) (A x) := (dist_eq_norm _ _).symm
                  _ ≤ ε / (3 * t) := (hM₂ r hr2).le
              have h2 : ‖yosidaSemigroup A hres hbound r u (A x) - T u.toNNReal (A x)‖ ≤
                  ε / (3 * t) := by
                have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
                simpa only [T, hilleYosidaSemigroup_apply, hu_coe] using
                  hM₁ r hr1 u.toNNReal (by rw [hu_coe]; exact hut)
              calc
                ‖yosidaSemigroup A hres hbound r u
                    (yosidaApprox A hres hbound r (x : E) - A x) +
                  (yosidaSemigroup A hres hbound r u (A x) - T u.toNNReal (A x))‖
                  ≤ ‖yosidaSemigroup A hres hbound r u
                      (yosidaApprox A hres hbound r (x : E) - A x)‖ +
                    ‖yosidaSemigroup A hres hbound r u (A x) - T u.toNNReal (A x)‖ :=
                    norm_add_le _ _
                _ ≤ ε / (3 * t) + ε / (3 * t) := add_le_add h1 h2
                _ = 2 * (ε / (3 * t)) := by ring)
          rw [sub_zero, abs_of_pos ht_pos] at hbound_int
          calc
            ‖∫ u in (0 : ℝ)..t,
                (yosidaSemigroup A hres hbound r u (yosidaApprox A hres hbound r (x : E)) -
                  T u.toNNReal (A x))‖
              ≤ 2 * (ε / (3 * t)) * t := hbound_int
            _ = (2 / 3) * ε := by field_simp [ht_pos.ne']
            _ < ε := by linarith
      exact tendsto_nhds_unique hL
        (hR.congr fun r => (yosidaSemigroup_sub_self_eq_integral A hres hbound ht (x : E)).symm)
    rw [T.hasDerivWithinAt_Ici_zero_iff_tendsto]
    have hcont := T.continuous_apply_real (A x)
    have h0 : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, T s.toNNReal (A x)) (A x) 0 := by
      simpa [Real.toNNReal_zero] using
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
    have hlim := (hasDerivAt_iff_tendsto_slope.mp h0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : 0 < h) => ne_of_gt hh))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [slope_def_module, sub_zero, intervalIntegral.integral_same]
    rw [hint_eq h hh.le]
  rw [isGenerator_iff_hasDerivWithinAt]
  refine ⟨hsub_gen, fun y z hyz => ?_⟩
  have hy_mem : y ∈ T.generatorDomain := ⟨z, hyz⟩
  obtain ⟨x, hx⟩ := (hres 1 zero_lt_one).2 (resolventMap T.generator 1 ⟨y, hy_mem⟩)
  have hx_mem : (x : E) ∈ T.generatorDomain := ⟨A x, hsub_gen x⟩
  have hgen_x : T.generator ⟨(x : E), hx_mem⟩ = A x :=
    T.generator_eq_of_hasDerivWithinAt (hsub_gen x)
  have hres_eq : resolventMap T.generator 1 ⟨(x : E), hx_mem⟩ =
      resolventMap T.generator 1 ⟨y, hy_mem⟩ := by
    rw [resolventMap_apply, hgen_x]
    exact hx
  have hxy : (⟨(x : E), hx_mem⟩ : T.generatorDomain) = ⟨y, hy_mem⟩ :=
    (T.resolventMap_bijective zero_lt_one).1 hres_eq
  have hy_eq : y = (x : E) := (congrArg Subtype.val hxy).symm
  rw [hy_eq]
  exact x.2

end YosidaApproximations

section MainTheorems

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
variable {D : Submodule 𝕜 E} (A : D →ₗ[𝕜] E)

/-- **Hille–Yosida Generation Theorem (existence and uniqueness)** (Pazy, Theorem 1.3.1;
Engel–Nagel, Theorem II.3.5; Evans, §7.4.2):
if `D` is dense in `E` and for every `r > 0`, `r I - A : D → E` is bijective with
`r * ‖x‖ ≤ ‖(r I - A) x‖` for all `x ∈ D`, then there exists a unique `C₀`-semigroup of
contractions `T` whose infinitesimal generator is `A`. -/
theorem hilleYosida_exists_unique
    (hdense : Dense (D : Set E))
    (hres : ∀ r : ℝ, 0 < r → Function.Bijective (resolventMap A r))
    (hbound : ∀ r : ℝ, 0 < r → ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖) :
    ∃! T : C0ContractionSemigroup 𝕜 E, IsGenerator A T := by
  refine ⟨hilleYosidaSemigroup A hres hbound hdense,
    isGenerator_hilleYosidaSemigroup A hres hbound hdense, ?_⟩
  intro S hS
  exact C0ContractionSemigroup.eq_of_isGenerator hS
    (isGenerator_hilleYosidaSemigroup A hres hbound hdense)

/-- **Hille–Yosida Generation Theorem (full iff characterization)** (Pazy, Theorem 1.3.1;
Engel–Nagel, Theorem II.3.5; Evans, §7.4.2):
an unbounded linear operator `A : D →ₗ[𝕜] E` on a subspace `D : Submodule 𝕜 E` of a Banach space
`E` is the infinitesimal generator of a `C₀`-semigroup of contractions on `E` **if and only if**:
1. `D` is dense in `E`,
2. `A` is a closed operator, and
3. for every `r > 0`, `r I - A : D → E` is bijective and satisfies `r * ‖x‖ ≤ ‖(r I - A) x‖`
   for all `x ∈ D`. -/
theorem hilleYosida_iff :
    (∃ T : C0ContractionSemigroup 𝕜 E, IsGenerator A T) ↔
      Dense (D : Set E) ∧ (⟨D, A⟩ : E →ₗ.[𝕜] E).IsClosed ∧
        ∀ r : ℝ, 0 < r →
          Function.Bijective (resolventMap A r) ∧
            ∀ x : D, r * ‖(x : E)‖ ≤ ‖resolventMap A r x‖ := by
  constructor
  · rintro ⟨T, hT⟩
    have hD_dense : Dense (D : Set E) := by
      rw [hT.1]
      exact T.dense_generatorDomain
    have h_eq : ∀ r : ℝ, ∀ x : D,
        resolventMap A r x = resolventMap T.generator r ⟨(x : E), hT.1 ▸ x.2⟩ := by
      intro r x
      simp only [resolventMap_apply, hT.2 (x : E) x.2 (hT.1 ▸ x.2)]
    have hclosed : (⟨D, A⟩ : E →ₗ.[𝕜] E).IsClosed := by
      have hpmap : (⟨D, A⟩ : E →ₗ.[𝕜] E) = ⟨T.generatorDomain, T.generator⟩ :=
        LinearPMap.ext hT.1 fun x hx hy => hT.2 x hx hy
      rw [hpmap]
      exact T.isClosed_generator
    refine ⟨hD_dense, hclosed, fun r hr => ⟨?_, ?_⟩⟩
    · refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · rw [h_eq r x, h_eq r y] at hxy
        have hsub := (T.resolventMap_bijective hr).1 hxy
        exact Subtype.ext (congrArg (Subtype.val : T.generatorDomain → E) hsub)
      · obtain ⟨x, hx⟩ := (T.resolventMap_bijective hr).2 y
        refine ⟨⟨(x : E), hT.1.symm ▸ x.2⟩, ?_⟩
        rw [h_eq r]
        exact hx
    · intro x
      rw [h_eq r x]
      exact T.mul_norm_le_resolventMap hr ⟨(x : E), hT.1 ▸ x.2⟩
  · rintro ⟨hdense, _, hcond⟩
    obtain ⟨T, hT, _⟩ := hilleYosida_exists_unique A hdense
      (fun r hr => (hcond r hr).1) (fun r hr => (hcond r hr).2)
    exact ⟨T, hT⟩

end MainTheorems

end TruthMines.Core.Analysis.C0Semigroup
