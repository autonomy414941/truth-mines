module

public import TruthMines.Results.WeylBlackLens.Frames
public import TruthMines.Results.WeylBlackLens.Variation
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing the two real half-arcs on a common matrix space
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens

section

def trM : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap

theorem tr_limit {ι : Type*} {l : Filter ι} {f : ι → Mat} {M : Mat}
    (h : Tendsto f l (𝓝 M)) : Tendsto (fun x => (f x)ᵀ) l (𝓝 Mᵀ) :=
  (trM.continuous.tendsto M).comp h

theorem tr_rate {t : ℝ} {f : ℝ → Mat} {M : Mat} (h : HasDerivAt f M t) :
    HasDerivAt (fun x => (f x)ᵀ) Mᵀ t :=
  trM.hasFDerivAt.comp_hasDerivAt t h

def pair (L R : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat L + (ContinuousLinearMap.mul ℝ Mat).flip Rᵀ

@[simp] theorem pair_apply (L R X : Mat) : pair L R X = L * X + X * Rᵀ := rfl

theorem pair_limit {ι : Type*} {l : Filter ι} {L R : ι → Mat} {P Q : Mat}
    (h : Tendsto L l (𝓝 P)) (g : Tendsto R l (𝓝 Q)) :
    Tendsto (fun x => pair (L x) (R x)) l (𝓝 (pair P Q)) :=
  (((ContinuousLinearMap.mul ℝ Mat).continuous.tendsto P).comp h).add
    (((ContinuousLinearMap.mul ℝ Mat).flip.continuous.tendsto Qᵀ).comp (tr_limit g))

theorem pair_rate {L R : ℝ → Mat} {P Q : Mat} {t : ℝ}
    (h : HasDerivAt L P t) (g : HasDerivAt R Q t) :
    HasDerivAt (fun x => pair (L x) (R x)) (pair P Q) t :=
  ((ContinuousLinearMap.mul ℝ Mat).hasFDerivAt.comp_hasDerivAt t h).add
    ((ContinuousLinearMap.mul ℝ Mat).flip.hasFDerivAt.comp_hasDerivAt t (tr_rate g))

theorem pair_curvature (L R M N P Q : Mat) :
    pair (P + (L*M - M*L)) (Q + (R*N - N*R)) =
    pair P Q + (pair L R).comp (pair M N) - (pair M N).comp (pair L R) := by
  apply ContinuousLinearMap.ext
  intro X
  simp only [pair_apply,add_apply,sub_apply,ContinuousLinearMap.comp_apply,
    Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul]
  noncomm_ring

set_option backward.isDefEq.respectTransparency false in
theorem pair_norm (L R : Mat) : ‖pair L R‖ ≤ ‖L‖ + ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun X => ?_)
  rw [pair_apply,add_mul,mul_comm ‖R‖]
  apply (norm_add_le _ _).trans
  simpa only [Matrix.frobenius_norm_transpose] using
    (add_le_add (norm_mul_le L X) (norm_mul_le X Rᵀ))

/-- A pair of boundary frames solving the separate equations transports
an arbitrary constant bilinear pairing. -/
theorem pair_solution {L R : ℝ → Mat} {P Q : Mat} {t : ℝ}
    (h : HasDerivAt L (P * L t) t) (g : HasDerivAt R (Q * R t) t) (C : Mat) :
    HasDerivAt (fun x => L x * C * (R x)ᵀ) (pair P Q (L t * C * (R t)ᵀ)) t := by
  have hh := (h.mul_const C).mul (tr_rate g)
  rw [pair_apply,← mul_assoc P,← mul_assoc P, mul_assoc _ _ Qᵀ]
  rw [Matrix.transpose_mul] at hh
  exact hh

end

/-! ## Stereographic half arcs in doubled Weyl coordinates -/

theorem denominator (t : ℝ) : 0 < 1+t^2 := by positivity

@[fun_prop] theorem halfTan_cont : Continuous halfTan := by unfold halfTan; fun_prop

theorem halfTan_rate (s : ℝ) : HasDerivAt halfTan (-2*(1-s)) s := by
  have h := (((hasDerivAt_id' s).const_sub 1).pow 2)
  have e : (2:ℝ)*(1-s)^(2-1:ℕ)* -1 = -2*(1-s) := by ring
  rw [← e]
  simpa using! h

/-- The two tangents of an arc, first in the radial direction, then
in the angular direction after the change of variable t = (1-s)². -/
def ray (σ t : ℝ) : Plane := (2*t/(1+t^2),σ*(1-t^2)/(1+t^2))
def tangent (σ r s t : ℝ) : Plane :=
  (-4*(1-s)*r*(1-t^2)/(1+t^2)^2,8*σ*(1-s)*r*t/(1+t^2)^2)

variable {k σ r s : ℝ}

@[simp] theorem equator (k σ r : ℝ) : arc k σ r 0 = (r,k) := by
  ext <;> norm_num [arc,halfTan]

@[simp] theorem axisPoint (k σ r : ℝ) : arc k σ r 1 = (0,k+σ*r) := by
  simp [arc,halfTan]

theorem arc_open (hr : 0 < r) (hs : s ≠ 1) : 0 < (arc k σ r s).1 := by
  have hh : 0 < halfTan s := sq_pos_of_ne_zero (sub_ne_zero.mpr hs.symm)
  simp only [arc]
  positivity

theorem arc_regular {S : Finset ℝ} (hr : 0 < r) (hx : k+σ*r ∉ S) (s : ℝ) :
    smoothPoint S (arc k σ r s) := by
  by_cases he : s = 1
  · subst s
    simpa [smoothPoint]
  exact ⟨(arc_open hr he).le, fun hh => ((arc_open hr he).ne' hh).elim⟩

theorem arc_radial (k σ r s : ℝ) :
    HasDerivAt (fun x => arc k σ x s) (ray σ (halfTan s)) r := by
  have h := hasDerivAt_id' r
  have h₁ := (((h.const_mul 2).mul_const (halfTan s)).div_const (1+halfTan s^2))
  have h₂ := ((((h.const_mul σ).mul_const (1-halfTan s^2)).div_const (1+halfTan s^2)).const_add k)
  simpa only [ray,mul_one] using! h₁.prodMk h₂

theorem arc_angular (k σ r s : ℝ) :
    HasDerivAt (arc k σ r) (tangent σ r s (halfTan s)) s := by
  have h := halfTan_rate s
  have h₁ := (h.const_mul (2*r)).div ((h.pow 2).const_add 1) (denominator _).ne'
  have h₂ := ((((h.pow 2).const_sub 1).const_mul (σ*r)).div
    ((h.pow 2).const_add 1) (denominator _).ne').const_add k
  unfold arc tangent
  apply HasDerivAt.prodMk
  · convert h₁ using 1; simp; ring
  · convert h₂ using 1; simp; ring

theorem arc_limit {ι : Type*} {l : Filter ι} {u v : ι → ℝ} (k σ : ℝ)
    (hr : Tendsto u l (𝓝 r)) (hs : Tendsto v l (𝓝 s)) :
    Tendsto (fun q => arc k σ (u q) (v q)) l (𝓝 (arc k σ r s)) := by
  have ht := (halfTan_cont.tendsto _).comp hs
  let h := (tendsto_const_nhds (x := (1:ℝ))).add (ht.pow 2)
  have h₁ := (((hr.const_mul 2).mul ht).div h (denominator _).ne')
  have h₂ := (((hr.const_mul σ).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.pow 2))).div h (denominator _).ne').const_add k
  exact h₁.prodMk_nhds h₂

end

end TruthMines.Results.WeylBlackLens
