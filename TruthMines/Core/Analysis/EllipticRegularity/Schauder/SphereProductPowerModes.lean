/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductLaplace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Polynomial power modes on round products

A mode is a power of an arbitrary unit-direction coordinate on each
sphere, not only the originally selected zonal coordinate. Reflection
in the bisecting hyperplane transports the true Laplacian formula to
every direction. These modes span finite-dimensional invariant spaces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

open Set Filter Function InnerProductSpace
open scoped NNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "Z" => ZonalSpace V

def unitPower (a : Z) (n : ℕ) (x : Z) : ℝ :=
  (⟪a,x⟫_ℝ/‖x‖)^n

theorem unitPower_smooth (a : Z) (n : ℕ) {x : Z} (hx : x≠0) :
    ContDiffAt ℝ ∞ (unitPower a n) x :=
  (((innerSL ℝ a).contDiff.contDiffAt.div (contDiffAt_norm ℝ hx)
    (norm_pos_iff.mpr hx).ne')).pow n

variable [FiniteDimensional ℝ V]

/-- Actual spherical Laplace trace of a power of any unit coordinate.
The reflection is an isometry and the trace is evaluated in its mapped
orthonormal basis. -/
theorem unitPower_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Z)
    (a : Z) (ha : ‖a‖=1) (n : ℕ) {x : Z} (hx : x≠0) :
    ‖x‖^2*(∑ s,iteratedFDeriv ℝ 2 (unitPower a n) x (fun _=>b s)) =
      (n:ℝ)*((n:ℝ)-1)*unitPower a (n-2) x -
        (n:ℝ)*((n:ℝ)+(Fintype.card ι:ℝ)-2)*unitPower a n x := by
  let R := (ℝ ∙ (a-axisUnit))ᗮ
  let e : Z≃ₗᵢ[ℝ] Z := R.reflection
  have he : e a=(axisUnit:Z) := Submodule.reflection_sub (ha.trans axisUnit_norm.symm)
  have hcoord (z : Z) : zonalCos (e z)=⟪a,z⟫_ℝ/‖z‖ := by
    rw [zonalCos,← axisUnit_inner,← he,e.inner_map_map,e.norm_map]
  have hp (l : ℕ) : unitPower a l=(fun z=>zonalCos z^l) ∘ e := by
    funext z
    simp only [unitPower,Function.comp_apply,hcoord]
  have hcomp : iteratedFDeriv ℝ 2 (unitPower a n) x =
      (iteratedFDeriv ℝ 2 (fun z=>zonalCos z^n) (e x)).compContinuousLinearMap
        (fun _=>e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    rw [hp n]
    have h := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
      (fun z=>zonalCos z^n) (s:=univ) uniqueDiffOn_univ (mem_univ (e x)) 2
    simpa only [preimage_univ,iteratedFDerivWithin_univ,LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h
  rw [hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    hp,Function.comp_apply]
  rw [← e.norm_map x]
  have hx' : e x≠0 := fun h=>hx (e.injective (h.trans e.map_zero.symm))
  simpa only [OrthonormalBasis.map_apply] using zonalPow_laplacian (b.map e) n hx'

variable {i j : ℕ}
local notation "P" => AngularAmbient i j
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)

def roundPowerMode (a : X) (b : Y) (p q : ℕ) (z : P) : ℝ :=
  unitPower a p z.fst*unitPower b q z.snd

theorem roundPowerMode_smooth (a : X) (b : Y) (p q : ℕ) {z : P}
    (hz : z∈nonzeroProduct) : ContDiffAt ℝ ∞ (roundPowerMode a b p q) z :=
  ((unitPower_smooth a p hz.1).comp z (WithLp.fstL 2 ℝ X Y).contDiff.contDiffAt).mul
    ((unitPower_smooth b q hz.2).comp z (WithLp.sndL 2 ℝ X Y).contDiff.contDiffAt)

theorem roundPowerMode_lapX (a : X) (b : Y) (ha : ‖a‖=1) (p q : ℕ) {z : P}
    (hz : z∈nonzeroProduct) :
    ‖z.fst‖^2*angularLapX (roundPowerMode a b p q) z =
      (p:ℝ)*((p:ℝ)-1)*roundPowerMode a b (p-2) q z-
        (p:ℝ)*((p:ℝ)+i)*roundPowerMode a b p q z := by
  have h : ContDiffAt ℝ 2 (roundPowerMode a b p q) z :=
    (roundPowerMode_smooth a b p q hz).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (unitPower a p) z.fst :=
    (unitPower_smooth a p hz.1).of_le (by simp)
  unfold angularLapX
  simp_rw [← ambientLine_second h]
  have he (s : Unit ⊕ Fin (i+1)) :
      roundPowerMode a b p q ∘ ambientLine z (angularLeftBasis i j s) =
        (fun t=>(unitPower a p ∘ ambientLine z.fst (zonalBasis i s)) t*unitPower b q z.snd) := by
    funext t
    change unitPower a p (ambientLine z.fst (zonalBasis i s) t)*
      unitPower b q (z.snd+t • (0:Y))=_
    simp
  simp_rw [he,iteratedDeriv_mul_const_field,ambientLine_second hq]
  rw [← Finset.sum_mul]
  have hw := unitPower_laplacian (zonalBasis i) a ha p hz.1
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hw
  rw [← mul_assoc,hw]
  unfold roundPowerMode
  ring

theorem roundPowerMode_lapY (a : X) (b : Y) (hb : ‖b‖=1) (p q : ℕ) {z : P}
    (hz : z∈nonzeroProduct) :
    ‖z.snd‖^2*angularLapY (roundPowerMode a b p q) z =
      (q:ℝ)*((q:ℝ)-1)*roundPowerMode a b p (q-2) z-
        (q:ℝ)*((q:ℝ)+j)*roundPowerMode a b p q z := by
  have h : ContDiffAt ℝ 2 (roundPowerMode a b p q) z :=
    (roundPowerMode_smooth a b p q hz).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (unitPower b q) z.snd :=
    (unitPower_smooth b q hz.2).of_le (by simp)
  unfold angularLapY
  simp_rw [← ambientLine_second h]
  have he (s : Unit ⊕ Fin (j+1)) :
      roundPowerMode a b p q ∘ ambientLine z (angularRightBasis i j s) =
        (fun t=>unitPower a p z.fst*(unitPower b q ∘ ambientLine z.snd (zonalBasis j s)) t) := by
    funext t
    change unitPower a p (z.fst+t • (0:X))*
      unitPower b q (ambientLine z.snd (zonalBasis j s) t)=_
    simp
  simp_rw [he,iteratedDeriv_const_mul_field,ambientLine_second hq]
  rw [← Finset.mul_sum]
  have hw := unitPower_laplacian (zonalBasis j) b hb q hz.2
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hw
  rw [show ‖z.snd‖^2*(unitPower a p z.fst*_) =
      unitPower a p z.fst*(‖z.snd‖^2*(∑ s,iteratedFDeriv ℝ 2 (unitPower b q) z.snd (fun _=>zonalBasis j s))) by ring,
    hw]
  unfold roundPowerMode
  ring

/-- The true ambient angular operator closes on the arbitrary-direction
power modes, lowering the corresponding degrees by two. -/
theorem roundPowerMode_operator (k ν : ℝ) (a : X) (b : Y)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (p q : ℕ) {z : P} (hz : z∈nonzeroProduct) :
    ambientAngular k ν (roundPowerMode a b p q) z =
      (k^2*(p:ℝ)*((p:ℝ)-1))*roundPowerMode a b (p-2) q z +
      ((q:ℝ)*((q:ℝ)-1))*roundPowerMode a b p (q-2) z -
      (k^2*(p:ℝ)*((p:ℝ)+i)+(q:ℝ)*((q:ℝ)+j)+ν)*roundPowerMode a b p q z := by
  rw [ambientAngular,mul_assoc,roundPowerMode_lapX a b ha p q hz,
    roundPowerMode_lapY a b hb p q hz]
  ring

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
