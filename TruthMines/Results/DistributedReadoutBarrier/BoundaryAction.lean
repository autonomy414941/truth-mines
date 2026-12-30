module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Boundary
public import TruthMines.Results.DistributedReadoutBarrier.FlagPair
public import TruthMines.Results.DistributedReadoutBarrier.PhaseTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Logical pins are exchanged exactly. Common effects pay only the squared chord. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace BoundaryAction

variable {α : Type} [Fintype α] [DecidableEq α] {C : Hidden α} {U V G H : Op α}

omit [DecidableEq α] in
public theorem conjugate_energy (he : Uᴴ * H * U = G) (x : α → ℂ) :
    energy H (U *ᵥ x) = energy G x := by
  unfold energy overlap
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,he]

public theorem pinning (hp : C.pin G H) (hu : C.solution ∅ U) :
    Uᴴ * H * U = G := by
  obtain ⟨k,X,Y,D,A,ha,_,hx,hy,hg,hh⟩ := hp
  have hu' := Interlace.conjugate hu
  have he : Uᴴ * (X-Y) = X+Y := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,Matrix.sub_mulVec, Matrix.mulVec_sub,
      hu'.2.2.1 _ (hx _),hu'.2.2.2.1 _ (hy _), sub_neg_eq_add,Matrix.add_mulVec]
  have he' := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at he'
  rw [hg,hh,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc Uᴴ A,
    hu.2.2.2.2 A ha,← Matrix.mul_assoc Uᴴ U,hu.1,Matrix.one_mul,
    ← Matrix.mul_assoc Uᴴ _ (X-Y)ᴴ,← Matrix.mul_assoc Uᴴ _ D,he,
    Matrix.mul_assoc _ (X-Y)ᴴ U,he']

public theorem pin_pair (hp : C.pin G H) (hu : C.solution ∅ U) :
    twoPhases U Uᴴ G H 0 ∧ twoPhases U Uᴴ H G 0 := by
  have he := pinning hp hu
  have he' := pinning hp (Interlace.conjugate hu)
  rw [Matrix.conjTranspose_conjTranspose] at he'
  have hr : Uᴴ * G * U = H := by
    rw [← he',← Matrix.mul_assoc Uᴴ (U*H),← Matrix.mul_assoc Uᴴ U,hu.1,Matrix.one_mul,Matrix.mul_assoc,hu.1,Matrix.mul_one]
  have hr' : U * G * Uᴴ = H := by
    rw [← he,← Matrix.mul_assoc U (Uᴴ*H),← Matrix.mul_assoc U Uᴴ,hu.2.1,Matrix.one_mul,Matrix.mul_assoc,hu.2.1,Matrix.mul_one]
  constructor
  · intro x
    rw [conjugate_energy he, conjugate_energy (U := Uᴴ) (G := G)
      (by rw [Matrix.conjTranspose_conjTranspose,he']),two_mul (energy G x),sub_self,abs_zero,
      zero_mul,mul_zero]
  · intro x
    rw [conjugate_energy hr, conjugate_energy (U := Uᴴ) (G := H)
      (by rw [Matrix.conjTranspose_conjTranspose,hr']),two_mul (energy H x),sub_self,abs_zero,
      zero_mul,mul_zero]

public theorem probe_pair (hg : effect G) (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1)
    (hc : U*V = V*U) (ha : G*V = V*G) {δ : ℝ}
    (hd : ∀ x, vectorNormSq (U *ᵥ x - V *ᵥ x) ≤ δ^2 * vectorNormSq x) :
    twoPhases U Uᴴ G G (δ^2) := by
  let R := Vᴴ*U
  have hv' := mul_eq_one_comm.mp hv
  have hr : Rᴴ*R=1 := by
    unfold R
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ V,hv',mul_one,hu]
  have hd' (x : α → ℂ) : vectorNormSq (R *ᵥ x - x) ≤ δ^2 * vectorNormSq x := by
    have h := hd x
    rw [← FormNorm.pulled hv' (_-_), Matrix.mulVec_sub, Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      hv, Matrix.one_mulVec] at h
    exact h
  have h1 : Vᴴ * G * V = G := by rw [Matrix.mul_assoc,ha,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have h2 : (Vᴴ)ᴴ * G * Vᴴ = G := by
    rw [Matrix.conjTranspose_conjTranspose,← ha, Matrix.mul_assoc,hv',Matrix.mul_one]
  have h3 : Rᴴ = V * Uᴴ := by
    unfold R
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = Uᴴ * (V*U) * Uᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc V,
        mul_eq_one_comm.mp hu,Matrix.mul_one]
      _ = _ := by rw [← hc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  intro x
  have h := SymmetricEnergy.control hr hg hd' x
  rw [h3,← Matrix.mulVec_mulVec (M := V) (N := Uᴴ),conjugate_energy h1] at h
  unfold R at h
  rw [← Matrix.mulVec_mulVec,conjugate_energy h2] at h
  exact h

end BoundaryAction

end
end TruthMines.Results.DistributedReadoutBarrier
