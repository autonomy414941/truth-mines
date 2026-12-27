/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.NormTwist
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Quadratic conjugation on the inducing line

Use the field automorphism of the actual quadratic extension. The norm
lies in the base, where the smooth character is trivial because 18 and
five are coprime.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

namespace InducingData

variable (D : InducingData)

private def baseMap : groundˣ →* D.Eˣ :=
  Units.map (IntermediateField.inclusion (show ground ≤ D.E from bot_le)).toRingHom.toMonoidHom

private lemma base_trivial (v : groundˣ) : D.θ.toHom (D.baseMap v) = 1 := by
  let e := splitUnitsEquiv ground (uniformizer19 ground) (order_prime (E := ground) bot_le)
  obtain ⟨⟨n,u,w⟩, rfl⟩ := e.surjective v
  have hu : u.val ^ 18 = 1 := by
    have h : Nat.card ↥(teichmullerSubgroup ground) = 18 := by
      rw [Nat.card_congr (teichResEquiv ground).toEquiv, unit_count (E := ground) bot_le,
        show Module.finrank ℚ_[19] ground = 1 from IntermediateField.finrank_bot]
      rfl
    rw [← h]
    exact congrArg Subtype.val (pow_card_eq_one' (x := u))
  have ht : D.θ.toHom (D.baseMap u.val) = 1 := by
    let a := D.θ.toHom (D.baseMap u.val)
    have h18 : a ^ 18 = 1 := by
      dsimp [a]
      rw [← map_pow, ← map_pow, hu, map_one, map_one]
    have h36 : a ^ 36 = 1 := by rw [show 36 = 18*2 by decide, pow_mul, h18, one_pow]
    have h35 : a ^ 35 = 1 := by
      rw [show 35 = 5*7 by decide, pow_mul, show a ^ 5 = 1 from D.order _, one_pow]
    rw [pow_succ, h35, one_mul] at h36
    exact h36
  have hp : D.baseMap (uniformizer19 ground) = uniformizer19 D.E := by
    apply Units.ext
    change IntermediateField.inclusion (show ground ≤ D.E from bot_le) (19 : ground) = 19
    exact map_ofNat _ _
  change D.θ.toHom (D.baseMap (uniformizer19 ground ^ n.toAdd * u.val * w.val)) = 1
  have hw : D.θ.toHom (D.baseMap w.val) = 1 := D.on_principal _ w.property
  simp only [map_mul, map_zpow, hp, D.on_prime, ht, hw, one_zpow, one_mul]

public abbrev Aut := D.E ≃ₐ[ℚ_[19]] D.E

public lemma aut_card : Nat.card D.Aut = 2 := by
  let : Algebra.IsQuadraticExtension ℚ_[19] D.E := ⟨D.degree⟩
  exact (IsGalois.card_aut_eq_finrank ℚ_[19] D.E).trans D.degree

public theorem has_conjugation : ∃ σ : D.Aut, σ ≠ 1 := by
  let : Nontrivial D.Aut := Finite.one_lt_card_iff_nontrivial.mp (by rw [D.aut_card]; decide)
  exact exists_ne 1

public lemma theta_conjugate (σ : D.Aut) (hσ : σ ≠ 1) (u : D.Eˣ) :
    D.θ.toHom (Units.map σ.toRingEquiv.toRingHom.toMonoidHom u) = (D.θ.toHom u)⁻¹ := by
  classical
  let : Algebra.IsQuadraticExtension ℚ_[19] D.E := ⟨D.degree⟩
  let x := Algebra.norm ℚ_[19] (u : D.E)
  let v := Units.mk0 x (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
  let f := (IntermediateField.botEquiv ℚ_[19] (Qpbar 19)).symm
  let t : groundˣ := Units.map f.toRingEquiv.toRingHom.toMonoidHom v
  have h : D.baseMap t = Units.map σ.toRingEquiv.toRingHom.toMonoidHom u * u := by
    apply Units.ext
    change algebraMap ℚ_[19] D.E x = σ (u : D.E) * (u : D.E)
    have hU : ({σ,1} : Finset D.Aut) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [← Nat.card_eq_fintype_card, D.aut_card]; simp [hσ])
    dsimp only [x]
    rw [Algebra.norm_eq_prod_automorphisms, ← hU, Finset.prod_pair hσ, AlgEquiv.one_apply]
  have ht := D.base_trivial t
  rw [h, map_mul] at ht
  exact eq_inv_of_mul_eq_one_left ht

end InducingData

end TruthMines.Results.TripleProductFiberObstruction
