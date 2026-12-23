/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleCell
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.ShellVolumes

/-!
# The induced spherical vector on each simple-root shell

The formulas use the actual spherical vector of normalized induction. In the
nonintegral cell they follow from a Borel–hyperspecial factorization in GL(n).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix MeasureTheory Metric
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {i j : Fin n}
variable (v : FinPlace K) (α : Fin n → ℂˣ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)

/-- The actual simple-root intertwining integrand at a group element. -/
def simpleIntertwiningKernel (h : IsSimpleRoot i j) (g : Gv) (x : Fv) : ℂ :=
  (normalizedSphericalVector v α).valueAt v α
    (weylRepresentative Fv (Equiv.swap i j) * (upperTransvection h.lt x).val * g)

theorem simpleIntertwiningKernel_continuous (h : IsSimpleRoot i j) (g : Gv) :
    Continuous (simpleIntertwiningKernel v α h g) := by
  have hV : Continuous (fun x : Fv => Matrix.transvection i j x) := by
    apply continuous_matrix
    intro a b
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases he : i = a ∧ j = b
    · simp only [he]
      exact continuous_const.add continuous_id
    · simp only [he, ite_false, add_zero]
      exact continuous_const
  have hT : Continuous (fun x : Fv => (upperTransvection h.lt x).val) :=
    Units.continuous_iff.mpr ⟨hV, hV.comp continuous_neg⟩
  exact (UnramifiedSphericalSpace.continuous_valueAt v α (normalizedSphericalVector v α)).comp
    ((continuous_const.mul hT).mul_const g)

theorem simpleIntertwiningKernel_integral (h : IsSimpleRoot i j) (x : Fv) (hx : ‖x‖ ≤ 1) :
    simpleIntertwiningKernel v α h 1 x = 1 := by
  let P := weylRepresentative Fv (Equiv.swap i j)
  let k : Kv := ⟨P * (upperTransvection h.lt x).val,
    (finitePlaceIntegralSubgroup n v).mul_mem (weylRepresentative_mem_finitePlaceIntegralSubgroup v _)
      (transvection_mem_integralSubgroup O h.lt.ne (Local.mem_integers.mpr hx))⟩
  simpa [simpleIntertwiningKernel, k, P] using
    normalizedSphericalVector_apply v α (1 : upperBorel (F := Fv) n) k

theorem simpleIntertwiningKernel_nonintegral (h : IsSimpleRoot i j) (x : Fvˣ)
    (hx : 1 < ‖(x : Fv)‖) :
    simpleIntertwiningKernel v α h 1 x =
      (v.asIdeal.absNorm : ℂ) ^ v.ord x * ((α i : ℂ) / (α j : ℂ)) ^ (-v.ord x) := by
  let b := diagonalInBorel (rankOneDiagonal i j x) * upperTransvection h.lt (-(x : Fv))
  let k : Kv := ⟨GeneralLinearGroup.transvection j i h.lt.ne' (x : Fv)⁻¹,
    transvection_mem_integralSubgroup O h.lt.ne'
      (Local.mem_integers.mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx.le))⟩
  simp only [simpleIntertwiningKernel, mul_one]
  rw [weylRepresentative_mul_transvection h.lt x]
  change (normalizedSphericalVector v α).valueAt v α (b.val * k.val) = _
  rw [normalizedSphericalVector_apply]
  have hb : upperBorelDiagonal n b = rankOneDiagonal i j x := by simp [b]
  rw [normalizedUnramifiedCharacter_eq_of_diagonal_eq v α b
    (diagonalInBorel (rankOneDiagonal i j x)) (by simpa using hb)]
  change (↑(unramifiedBorelCharacter v α (diagonalInBorel (rankOneDiagonal i j x))) : ℂ) *
    (borelHalfModulus v n (diagonalInBorel (rankOneDiagonal i j x)) : ℂ) = _
  rw [unramifiedBorelCharacter_rankOneDiagonal v h.lt, borelHalfModulus_rankOneDiagonal v h,
    Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, mul_comm]

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
