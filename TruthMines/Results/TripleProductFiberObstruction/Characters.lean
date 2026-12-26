/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Spectrum

/-! # Indistinguishability under determinant and character tests -/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open QuaternionGroup
open TruthMines.Core.NumberTheory

/-- An unramified twist which changes the square of Frobenius. -/
@[expose] public def quarticTwist : Quartic := ⟨Complex.I, Complex.I_pow_four⟩

private lemma radial_zero (z : Quartic) : radial z 0 = 1 := by
  simp [radial]

private lemma det_rotation (z : Quartic) (j : ZMod (2 * 5)) :
    LinearMap.det (plane z (a j)) = 1 := by
  change LinearMap.det
    (LinearMap.prodMap (radial z j • (LinearMap.id : Module.End ℂ ℂ))
      (radial z (-j) • (LinearMap.id : Module.End ℂ ℂ))) = 1
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    Module.finrank_self, pow_one, pow_one, LinearMap.det_id, mul_one, mul_one,
    ← radial_add, add_neg_cancel, radial_zero]

private lemma plane_frob (z : Quartic) :
    plane z frob = z.val • plane untwisted frob := by
  change planeAction z (xa 0) = z.val • planeAction untwisted (xa 0)
  apply LinearMap.ext
  intro v
  simp [planeAction, radial_zero, untwisted]

private lemma det_double (z : Quartic) (g : Tame) :
    LinearMap.det ((first z).ρ g) = LinearMap.det (plane z g) ^ 2 := by
  change LinearMap.det (LinearMap.prodMap (plane z g) (plane z g)) = _
  rw [LinearMap.det_prodMap, sq]

private lemma det_frob (z : Quartic) :
    LinearMap.det (plane z frob) ^ 2 = LinearMap.det (plane untwisted frob) ^ 2 := by
  have h : Module.finrank ℂ Plane = 2 := by
    unfold Plane
    rw [Module.finrank_prod, Module.finrank_self]
  rw [plane_frob z, LinearMap.det_smul, h, mul_pow, ← pow_mul,
    show 2 * 2 = 4 by decide, z.property, one_mul]

private lemma fixed_central (z : Quartic) : (data z).central = (data untwisted).central := by
  funext g
  change LinearMap.det ((first z).ρ g) = LinearMap.det ((first untwisted).ρ g)
  rw [det_double, det_double]
  rcases g with j | j
  · rw [det_rotation, det_rotation]
  · rw [show (xa j : Tame) = frob * a j by rw [frob, xa_mul_a, zero_add],
      map_mul, map_mul, map_mul, map_mul, det_rotation, det_rotation, mul_one,
      mul_one, det_frob z]

/-- Uniform over all levels. No evaluation of the angular sum is necessary. -/
private lemma forget_phase (x : ℂ) (hx : x ^ 4 = 1) :
    characterFactor x = characterFactor 1 := by
  funext t
  unfold characterFactor
  rw [mul_pow x, mul_pow, mul_pow, ← pow_mul, show 2 * (t.n + 1) * 2 = 4 * (t.n + 1) by omega,
    pow_mul x, hx, one_pow, one_mul, one_mul, mul_pow]

private lemma fixed_tests (z : Quartic) : data z = data untwisted := by
  have h := fixed_central z
  change FiberData.mk (data z).central (characterFactor z.val) (characterFactor z.val⁻¹) =
    FiberData.mk (data untwisted).central (characterFactor 1) (characterFactor (1 : ℂ)⁻¹)
  rw [h, forget_phase z.val z.property, forget_phase z.val⁻¹
    (by rw [inv_pow, z.property, inv_one]), inv_one]

public theorem equal_inputs : data quarticTwist = data untwisted :=
  fixed_tests quarticTwist

end TruthMines.Results.TripleProductFiberObstruction
