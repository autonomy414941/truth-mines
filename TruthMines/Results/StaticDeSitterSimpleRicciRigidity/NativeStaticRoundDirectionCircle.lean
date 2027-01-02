/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticRoundSouthPole
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The genuine round circle of reverse tangent directions

In a fixed two-dimensional tangent fiber, the actual reverse initial
direction has unit length, unit derivative, and their pairing is zero.
These identities imply the elementary circle differential equation
and hence the cosine-sine formula, without a chosen global frame.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.Jacobi

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two actual unit orthogonal vectors are a basis of their
two-dimensional positive plane. -/
theorem unitPair_basis (B : E →L[ℝ] E →L[ℝ] ℝ) (_sym : ∀ u v,B u v=B v u)
    (hd : Module.finrank ℝ E=2) {v w : E}
    (hv : B v v=1) (hw : B w w=1) (ho : B w v=0) :
    ∃ b : Module.Basis (Fin 2) ℝ E, b 0=v ∧ b 1=w := by
  have hv0 : v≠0 := by
    intro he; rw [he,map_zero] at hv; norm_num at hv
  have hw0 : w≠0 := by
    intro he; rw [he,map_zero] at hw; norm_num at hw
  have hi : LinearIndependent ℝ ![v,w] := (LinearIndependent.pair_iff' hv0).2 (by
    intro a he
    have h := congrArg (fun u:E=>B u v) he
    simp only [map_smul,smul_apply,smul_eq_mul,hv,mul_one,ho] at h
    rw [h,zero_smul] at he
    exact hw0 he.symm)
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simpa using hd.symm)
  exact ⟨b,by simp [b],by simp [b]⟩

/-- Actual unit, orthogonal velocity of a unit curve in the plane
forces the genuine circle ODE. -/
theorem unitCircle_second_derivative (B : E →L[ℝ] E →L[ℝ] ℝ)
    (sym : ∀ u v,B u v=B v u) (hd : Module.finrank ℝ E=2)
    (b : ℝ → E) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ t,B (b t) (b t)=1) (h₁ : ∀ t,B (deriv b t) (deriv b t)=1)
    (ho : ∀ t,B (deriv b t) (b t)=0) (t : ℝ) :
    deriv (deriv b) t = -b t := by
  have hb' : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.1 hb).2
  have hpos := (hb.differentiable (by simp) t).hasDerivAt
  have hvel := (hb'.differentiable (by simp) t).hasDerivAt
  let v := b t
  let w := deriv b t
  let z := deriv (deriv b) t
  have hrate₀ := (B.hasFDerivAt.comp_hasDerivAt t hvel).clm_apply hpos
  change HasDerivAt (fun s=>B (deriv b s) (b s)) (B z v+B w w) t at hrate₀
  rw [show (fun s=>B (deriv b s) (b s))=(fun _ : ℝ=>0) from funext ho] at hrate₀
  have hzv : B z v = -1 := by
    have h := hrate₀.unique (hasDerivAt_const t (0:ℝ))
    change B z v+B w w=0 at h
    rw [h₁ t] at h
    linarith
  have hrate₁ := (B.hasFDerivAt.comp_hasDerivAt t hvel).clm_apply hvel
  change HasDerivAt (fun s=>B (deriv b s) (deriv b s)) (B z w+B w z) t at hrate₁
  rw [show (fun s=>B (deriv b s) (deriv b s))=(fun _ : ℝ=>1) from funext h₁] at hrate₁
  have hzw : B z w=0 := by
    have h := hrate₁.unique (hasDerivAt_const t (1:ℝ))
    rw [sym w z] at h
    linarith
  obtain ⟨e,he0,he1⟩ := unitPair_basis B sym hd (h₀ t) (h₁ t) (ho t)
  let x := z+v
  have hxv : B x v=0 := by
    dsimp [x]; simp only [map_add,add_apply,hzv,h₀ t]; norm_num
  have hxw : B x w=0 := by
    dsimp [x]; simp only [map_add,add_apply,hzw,sym v w,ho t,add_zero]
  have hvw : B v w=0 := (sym v w).trans (ho t)
  have hre := e.sum_repr x
  rw [Fin.sum_univ_two,he0,he1] at hre
  have hco0 := congrArg (fun u:E=>B u v) hre
  have hco1 := congrArg (fun u:E=>B u w) hre
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₀ t,ho t,mul_one,mul_zero,add_zero,hxv] at hco0
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hvw,h₁ t,mul_one,mul_zero,zero_add,hxw] at hco1
  rw [hco0,hco1,zero_smul,zero_smul,add_zero] at hre
  exact eq_neg_of_add_eq_zero_left hre.symm

/-- The reverse direction's exact global cosine-sine representation. -/
theorem unitCircle_formula (B : E →L[ℝ] E →L[ℝ] ℝ)
    (sym : ∀ u v,B u v=B v u) (hd : Module.finrank ℝ E=2)
    (b : ℝ → E) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ t,B (b t) (b t)=1) (h₁ : ∀ t,B (deriv b t) (deriv b t)=1)
    (ho : ∀ t,B (deriv b t) (b t)=0) (t : ℝ) :
    b t=Real.cos t • b 0 + Real.sin t • deriv b 0 := by
  have hb' : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.1 hb).2
  let A := fun s : ℝ => Real.cos s • b s - Real.sin s • deriv b s
  let C := fun s : ℝ => Real.sin s • b s + Real.cos s • deriv b s
  have hODE := unitCircle_second_derivative B sym hd b hb h₀ h₁ ho
  have hA (s : ℝ) : HasDerivAt A 0 s := by
    have hd0 := (hb.differentiable (by simp) s).hasDerivAt
    have hd1 := (hb'.differentiable (by simp) s).hasDerivAt
    have h := ((Real.hasDerivAt_cos s).smul hd0).sub ((Real.hasDerivAt_sin s).smul hd1)
    change HasDerivAt A
      ((Real.cos s • deriv b s + (-Real.sin s) • b s) -
        (Real.sin s • deriv (deriv b) s+Real.cos s • deriv b s)) s at h
    rw [hODE s] at h
    convert h using 1 <;> module
  have hC (s : ℝ) : HasDerivAt C 0 s := by
    have hd0 := (hb.differentiable (by simp) s).hasDerivAt
    have hd1 := (hb'.differentiable (by simp) s).hasDerivAt
    have h := ((Real.hasDerivAt_sin s).smul hd0).add ((Real.hasDerivAt_cos s).smul hd1)
    change HasDerivAt C
      ((Real.sin s • deriv b s+Real.cos s • b s) +
        (Real.cos s • deriv (deriv b) s+(-Real.sin s) • deriv b s)) s at h
    rw [hODE s] at h
    convert h using 1 <;> module
  have hAc : A t=A 0 :=
    is_const_of_deriv_eq_zero (fun s=>(hA s).differentiableAt) (fun s=>(hA s).deriv) t 0
  have hCc : C t=C 0 :=
    is_const_of_deriv_eq_zero (fun s=>(hC s).differentiableAt) (fun s=>(hC s).deriv) t 0
  have he : Real.cos t • A t+Real.sin t • C t=b t := by
    calc
      _ = (Real.cos t^2+Real.sin t^2) • b t := by dsimp [A,C]; module
      _ = b t := by rw [add_comm,Real.sin_sq_add_cos_sq,one_smul]
  rw [hAc,hCc] at he
  simpa [A,C] using he.symm

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.RoundJacobi

