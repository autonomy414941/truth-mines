/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosineHolder
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Exact triangular angular operator on the genuine cosine polynomials -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ
variable {m : ℕ} {α : ℝ≥0}

private def cosPow (a : ℕ) (x : ℝ) : ℝ := Real.cos x^a

private theorem cosPow_hasDerivAt (a : ℕ) (x : ℝ) :
    HasDerivAt (cosPow a) (-(a:ℝ)*Real.cos x^(a-1)*Real.sin x) x := by
  convert (Real.hasDerivAt_cos x).pow a using 1
  · rfl
  · ring

private theorem cosPow_deriv (a : ℕ) :
    deriv (cosPow a) = fun x => -(a:ℝ)*Real.cos x^(a-1)*Real.sin x :=
  funext fun x => (cosPow_hasDerivAt a x).deriv

private theorem cosPow_second (a : ℕ) (x : ℝ) :
    deriv (deriv (cosPow a)) x =
      (a:ℝ)*((a:ℝ)-1)*Real.cos x^(a-2)*Real.sin x^2-(a:ℝ)*Real.cos x^a := by
  rw [cosPow_deriv]
  have h := (((Real.hasDerivAt_cos x).pow (a-1)).const_mul (-(a:ℝ))).mul (Real.hasDerivAt_sin x)
  have he : (fun x => -(a:ℝ)*Real.cos x^(a-1)*Real.sin x) =
      (fun y => -(a:ℝ)*(Real.cos ^ (a-1)) y)*Real.sin := rfl
  rw [he,h.deriv]
  cases a with
  | zero => simp
  | succ a =>
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,Pi.pow_apply]
      have h1 : a+1-1=a := by omega
      have h2 : a+1+1-2=a := by omega
      simp only [h2]
      rw [show Real.cos x^(a+1+1) = Real.cos x^a*Real.cos x^2 by rw [← pow_add],
        show Real.cos x^(a+1)=Real.cos x^a*Real.cos x from pow_succ _ _]
      ring

private theorem cosPow_axis (i a : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    deriv (deriv (cosPow a)) x + i*(Real.cos x/Real.sin x)*deriv (cosPow a) x =
      (a:ℝ)*((a:ℝ)-1)*Real.cos x^(a-2) - (a:ℝ)*((a:ℝ)+i)*Real.cos x^a := by
  have hs := Real.sin_sq_add_cos_sq x
  rw [cosPow_second,cosPow_deriv]
  cases a with
  | zero => simp
  | succ a =>
    cases a with
    | zero => norm_num; field_simp; ring
    | succ a =>
      simp only [Nat.succ_sub_one,Nat.cast_succ]
      rw [show a.succ.succ-2=a by omega,
        show Real.cos x^a.succ.succ = Real.cos x^a*Real.cos x^2 by rw [← pow_add],
        show Real.cos x^a.succ=Real.cos x^a*Real.cos x from pow_succ _ _,
        show Real.sin x^2=1-Real.cos x^2 by linarith]
      field_simp
      ring

private theorem mono_partialX (a b : ℕ) (x y : ℝ) :
    partialX (cosineMonomial a b) (x,y) = deriv (cosPow a) x * cosPow b y := by
  have hdiff := (cosineMonomial_mem a b).contDiff.differentiable (by simp)
  rw [partialX_eq_deriv _ _ (hdiff _)]
  exact ((cosPow_hasDerivAt a x).mul_const (cosPow b y)).deriv.trans
    (by rw [cosPow_deriv])

private theorem mono_partialY (a b : ℕ) (x y : ℝ) :
    partialY (cosineMonomial a b) (x,y) = cosPow a x * deriv (cosPow b) y := by
  have hdiff := (cosineMonomial_mem a b).contDiff.differentiable (by simp)
  rw [partialY_eq_deriv _ _ (hdiff _)]
  exact ((cosPow_hasDerivAt b y).const_mul (cosPow a x)).deriv.trans
    (by rw [cosPow_deriv])

private theorem mono_partialXX (a b : ℕ) (x y : ℝ) :
    partialX (partialX (cosineMonomial a b)) (x,y) =
      deriv (deriv (cosPow a)) x * cosPow b y := by
  have hdiff : Differentiable ℝ (deriv (cosPow a)) := by
    rw [cosPow_deriv]
    exact (((Real.differentiable_cos.pow _).const_mul _).mul Real.differentiable_sin)
  have hfun : partialX (cosineMonomial a b) = fun z => deriv (cosPow a) z.1 * cosPow b z.2 :=
    funext fun z => mono_partialX a b z.1 z.2
  have hd : Differentiable ℝ (partialX (cosineMonomial a b)) := by
    rw [hfun]
    have hc : Differentiable ℝ (cosPow b) := fun t => (cosPow_hasDerivAt b t).differentiableAt
    exact (hdiff.comp differentiable_fst).mul (hc.comp differentiable_snd)
  rw [partialX_eq_deriv _ _ (hd _),show (fun t => partialX (cosineMonomial a b) (t,y)) =
    fun t => deriv (cosPow a) t*cosPow b y from funext (fun t => mono_partialX a b t y)]
  exact ((hdiff x).hasDerivAt.mul_const (cosPow b y)).deriv

private theorem mono_partialYY (a b : ℕ) (x y : ℝ) :
    partialY (partialY (cosineMonomial a b)) (x,y) =
      cosPow a x * deriv (deriv (cosPow b)) y := by
  have hdiff : Differentiable ℝ (deriv (cosPow b)) := by
    rw [cosPow_deriv]
    exact (((Real.differentiable_cos.pow _).const_mul _).mul Real.differentiable_sin)
  have hfun : partialY (cosineMonomial a b) = fun z => cosPow a z.1 * deriv (cosPow b) z.2 :=
    funext fun z => mono_partialY a b z.1 z.2
  have hd : Differentiable ℝ (partialY (cosineMonomial a b)) := by
    rw [hfun]
    have hc : Differentiable ℝ (cosPow a) := fun t => (cosPow_hasDerivAt a t).differentiableAt
    exact (hc.comp differentiable_fst).mul (hdiff.comp differentiable_snd)
  rw [partialY_eq_deriv _ _ (hd _),show (fun t => partialY (cosineMonomial a b) (x,t)) =
    fun t => cosPow a x*deriv (cosPow b) t from funext (fun t => mono_partialY a b x t)]
  exact ((hdiff y).hasDerivAt.const_mul (cosPow a x)).deriv

/-- The true native operator is triangular in the ordinary cosine
monomials. The identity includes all polar values. -/
theorem weightedAngularOperator_monomial (hα : 0 < α) (hα₁ : α ≤ 1) (i j a b : ℕ) (k ν : ℝ) :
    weightedAngularOperator (m := m) hα hα₁ i j k ν
        (cosineMonomialHolder (m+2) α hα₁ a b) =
      (k^2*(a:ℝ)*((a:ℝ)-1)) • cosineMonomialHolder m α hα₁ (a-2) b +
      ((b:ℝ)*((b:ℝ)-1)) • cosineMonomialHolder m α hα₁ a (b-2) -
      (k^2*(a:ℝ)*((a:ℝ)+i)+(b:ℝ)*((b:ℝ)+j)+ν) • cosineMonomialHolder m α hα₁ a b := by
  let U := cosineMonomialHolder (m+2) α hα₁ a b
  let V := weightedAngularOperator hα hα₁ i j k ν U
  let W := (k^2*(a:ℝ)*((a:ℝ)-1)) • cosineMonomialHolder m α hα₁ (a-2) b +
      ((b:ℝ)*((b:ℝ)-1)) • cosineMonomialHolder m α hα₁ a (b-2) -
      (k^2*(a:ℝ)*((a:ℝ)+i)+(b:ℝ)*((b:ℝ)+j)+ν) • cosineMonomialHolder m α hα₁ a b
  have he : EqOn V W polarInterior := by
    intro z hz
    obtain ⟨x,y⟩ := z
    change (weightedAngularOperator hα hα₁ i j k ν U) (x,y) = W (x,y)
    rw [weightedAngularOperator_apply_of_nonpolar hα hα₁ i j k ν U x y
      (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne' (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne']
    have hU : (U : Plane → ℝ) = cosineMonomial a b := funext (cosineMonomialHolder_apply _ _ _ _ _)
    rw [hU,mono_partialXX,mono_partialX,mono_partialYY,mono_partialY]
    rw [show cosineMonomial a b (x,y) = cosPow a x*cosPow b y from rfl]
    simp only [W,EvenPeriodic2.sub_apply,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,cosineMonomialHolder_apply]
    rw [show deriv (deriv (cosPow a)) x*cosPow b y +
        (i:ℝ)*(Real.cos x/Real.sin x)*(deriv (cosPow a) x*cosPow b y) =
        (deriv (deriv (cosPow a)) x+i*(Real.cos x/Real.sin x)*deriv (cosPow a) x)*cosPow b y by ring,
      show ∀ t : ℝ, t+cosPow a x*deriv (deriv (cosPow b)) y +
        (j:ℝ)*(Real.cos y/Real.sin y)*(cosPow a x*deriv (cosPow b) y) =
        t+cosPow a x*(deriv (deriv (cosPow b)) y+j*(Real.cos y/Real.sin y)*deriv (cosPow b) y) by intro t; ring,
      cosPow_axis i a x (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne',
      cosPow_axis j b y (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne']
    dsimp [cosineMonomial,cosPow]
    ring
  have hc := he.closure V.contDiff.continuous W.contDiff.continuous
  rw [polarInterior,closure_prod_eq,closure_Ioo Real.pi_pos.ne,← polarRectangle] at hc
  change V = W
  ext z
  obtain ⟨w,hw,h⟩ := exists_polarRepresentative (m := m) (α := α) z
  exact (h V).trans ((hc hw).trans (h W).symm)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
