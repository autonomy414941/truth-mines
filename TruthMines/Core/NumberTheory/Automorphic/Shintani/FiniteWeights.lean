module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteCentralizers
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Rat.Defs

/-!
# Normalized orbit sizes are preserved by the Shintani norm

This is the general-linear case of Shintani (1976), Lemma 2-6(ii).
Mathlib's orbit–stabilizer theorem turns the actual finite centralizer
identification into an equality of normalized finite counting weights.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

section Weights

variable {G : Type*} [Group G]

@[instance_reducible] private def frobTwistAction (F : MulAut G) : MulAction G G where
  smul u x := u * x * (F u)⁻¹
  one_smul x := by
    change (1 : G) * x * (F 1)⁻¹ = x
    simp
  mul_smul u v x := by
    change u * v * x * (F (u * v))⁻¹ = u * (v * x * (F v)⁻¹) * (F u)⁻¹
    rw [map_mul, _root_.mul_inv_rev]
    group

private def frobOrbit (F : MulAut G) (x : G) : Set G :=
  {y | ∃ u : G, u⁻¹ * x * F u = y}

private theorem card_frobOrbit_mul_card_eqLocus (F : MulAut G) (x : G) :
    Nat.card (frobOrbit F x) * Nat.card (fixedGroup (MulAut.conj x * F)) = Nat.card G := by
  let T := frobTwistAction F
  have ho : @MulAction.orbit G G T.toSMul x = frobOrbit F x := by
    ext y
    change (∃ u : G, u * x * (F u)⁻¹ = y) ↔ ∃ u : G, u⁻¹ * x * F u = y
    constructor <;> rintro ⟨u, hu⟩
    · exact ⟨u⁻¹, by simpa only [inv_inv, map_inv] using hu⟩
    · exact ⟨u⁻¹, by simpa only [map_inv, inv_inv] using hu⟩
  have hs : @MulAction.stabilizer G G _ T x = fixedGroup (MulAut.conj x * F) := by
    ext u
    change u * x * (F u)⁻¹ = x ↔ x * F u * x⁻¹ = u
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    exact eq_comm
  rw [← ho, ← hs, ← Nat.card_prod]
  exact Nat.card_congr (@MulAction.orbitProdStabilizerEquivGroup G G _ T x)

private theorem card_class_mul_card_centralizer (y : G) :
    Nat.card (ConjClasses.mk y).carrier * Nat.card (Subgroup.centralizer ({y} : Set G)) =
      Nat.card G := by
  have ho : frobOrbit (1 : MulAut G) y = (ConjClasses.mk y).carrier := by
    ext z
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
    change (∃ u : G, u⁻¹ * y * u = z) ↔ ∃ u : G, u * y * u⁻¹ = z
    constructor <;> rintro ⟨u, hu⟩
    · exact ⟨u⁻¹, by simpa only [inv_inv] using hu⟩
    · exact ⟨u⁻¹, by simpa only [inv_inv] using hu⟩
  have hc : fixedGroup (MulAut.conj y * (1 : MulAut G)) = Subgroup.centralizer ({y} : Set G) := by
    ext u
    rw [Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    change y * u * y⁻¹ = u ↔ y * u = u * y
    exact mul_inv_eq_iff_eq_mul
  rw [← ho, ← hc]
  exact card_frobOrbit_mul_card_eqLocus 1 y

end Weights

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Algebra k K]

/-- The normalized sizes of the two finite classes are exactly equal;
no prime-to-characteristic or rank constraints are required. -/
theorem residueShintaniNorm_normalized_class_sizes (n : ℕ) (X : GeneralLinearGroup (Fin n) K) :
    (Nat.card {Y // (residueTwistedSetoid k K n).r X Y} : ℚ) / Nat.card (GeneralLinearGroup (Fin n) K) =
      (Nat.card (residueShintaniNorm k K n (Quotient.mk _ X)).carrier : ℚ) /
        Nat.card (GeneralLinearGroup (Fin n) k) := by
  obtain ⟨Y, hY, _, ⟨e⟩⟩ := residueShintaniNorm_matching (k := k) n X
  rw [hY]
  have ho := Nat.card_congr (Equiv.subtypeEquivRight (fun Z ↦ residueTwistedSetoid_iff (k := k) n X Z))
  rw [ho]
  have hc := Nat.card_congr e.toEquiv
  have hK := card_frobOrbit_mul_card_eqLocus (glFrobenius k K n) X
  change Nat.card (frobOrbit (glFrobenius k K n) X) * Nat.card (finiteTwistedCentralizer k X) =
    Nat.card (GeneralLinearGroup (Fin n) K) at hK
  have hk := card_class_mul_card_centralizer Y
  have h :
      Nat.card (frobOrbit (glFrobenius k K n) X) * Nat.card (GeneralLinearGroup (Fin n) k) =
        Nat.card (ConjClasses.mk Y).carrier * Nat.card (GeneralLinearGroup (Fin n) K) := by
    rw [← hK, ← hk, hc]
    ac_rfl
  have hk0 : (Nat.card (GeneralLinearGroup (Fin n) k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hK0 : (Nat.card (GeneralLinearGroup (Fin n) K) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply (div_eq_div_iff hK0 hk0).mpr
  exact_mod_cast h

end TruthMines.Core.NumberTheory.Automorphic.Shintani
