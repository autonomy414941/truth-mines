/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Residue

/-!
# Unramified characters under the actual field norm

Calculate first on the common uniformizer, then on the Teichmüller and
principal unit factors separately.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

private lemma norm_prime (D : InducingData) :
    normUnitsHom (show ground ≤ D.E from bot_le) (uniformizer19 D.E) =
      uniformizer19 ground ^ 2 := by
  let _ := inclusionAlgebra (show ground ≤ D.E from bot_le)
  have : IsScalarTower ℚ_[19] ground D.E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := Module.finrank_mul_finrank ℚ_[19] ground D.E
  rw [show Module.finrank ℚ_[19] ground = 1 from IntermediateField.finrank_bot,
    one_mul, D.degree] at h
  apply Units.ext
  change Algebra.norm ground (19 : D.E) = (19 : ground)^2
  simpa [h] using Algebra.norm_natCast ground (S := D.E) 19

public lemma unit_twist {E : Extension} [FiniteDimensional ℚ_[19] E] (z : Circle)
    {u : Eˣ} (hu : u ∈ unitGroup0 E) : (unramChar E z).toHom u = 1 := by
  change Circle.toUnits z ^ ordInt E u = 1
  rw [(ordInt_eq_zero_iff E u).mpr hu, zpow_zero]

private lemma prime_twist {E : Extension} [FiniteDimensional ℚ_[19] E] (z : Circle)
    (h : E ≤ unram 19) : (unramChar E z).toHom (uniformizer19 E) = Circle.toUnits z := by
  change Circle.toUnits z ^ ordInt E (uniformizer19 E) = _
  rw [order_prime h, zpow_one]

public lemma norm_twist (D : InducingData) (z : Circle) :
    (unramChar ground z).normPullback (show ground ≤ D.E from bot_le) =
      unramChar D.E (z^2) := by
  let e := splitUnitsEquiv D.E (uniformizer19 D.E) (order_prime D.unram)
  apply SmoothChar.ext
  apply MonoidHom.ext
  intro t
  obtain ⟨⟨n,u,v⟩, rfl⟩ := e.surjective t
  let h : ground ≤ D.E := bot_le
  have hu : normUnitsHom h u.val ∈ teichmullerSubgroup ground := by
    obtain ⟨m,hm,hmu⟩ := u.property
    exact ⟨m,hm,by rw [← map_pow, hmu, map_one]⟩
  rw [SmoothChar.normPullback_toHom_apply]
  change (unramChar ground z).toHom (normUnitsHom h
    (uniformizer19 D.E ^ n.toAdd * u.val * v.val)) =
    (unramChar D.E (z^2)).toHom (uniformizer19 D.E ^ n.toAdd * u.val * v.val)
  simp only [map_mul, map_zpow, norm_prime D, map_pow,
    unit_twist z (u := normUnitsHom h u.val) (norm_mem_teichmullerSubgroup ground hu),
    unit_twist z (u := normUnitsHom h v.val)
      (norm_one_of_norm_sub_one_lt (norm_map_mem_proPUnits h v.property)),
    unit_twist (z^2) (u := u.val) (norm_mem_teichmullerSubgroup D.E u.property),
    unit_twist (z^2) (u := v.val) (norm_one_of_norm_sub_one_lt v.property),
    prime_twist z (E := ground) bot_le, prime_twist _ D.unram]

end TruthMines.Results.TripleProductFiberObstruction
