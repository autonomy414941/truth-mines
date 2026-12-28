-- SPDX-License-Identifier: MIT
module

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Uniform pushforward along a finite map with equal fibers -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The pushforward of normalized finite counting is normalized
counting whenever a map is surjective with equicardinal fibers. -/
theorem finiteUniformFiber4 {A B : Type*} [Finite A] [Finite B] [Nonempty B]
    (f : A → B) (hf : Function.Surjective f)
    (he : ∀ b c : B, Nat.card {a : A // f a=b} = Nat.card {a : A // f a=c})
    (S : Set B) :
    (Nat.card {a : A // f a∈S} : ℝ) / Nat.card A =
      (Nat.card S : ℝ) / Nat.card B := by
  let b₀ : B := Classical.choice inferInstance
  let n := Nat.card {a : A // f a=b₀}
  let : Fintype B := Fintype.ofFinite B
  let : Fintype S := Fintype.ofFinite S
  let g : {a : A // f a∈S} → S := fun a => ⟨f a.val,a.property⟩
  have hA : Nat.card A = Nat.card B * n := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,Nat.card_sigma]
    simp_rw [he _ b₀]
    simp [n, Nat.card_eq_fintype_card]
  have hS : Nat.card {a : A // f a∈S} = Nat.card S * n := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv g).symm,Nat.card_sigma]
    have h (b : S) : Nat.card {a : {a : A // f a∈S} // g a=b} = n := by
      let e : {a : {a : A // f a∈S} // g a=b} ≃ {a : A // f a=b.val} :=
        { toFun := fun a => ⟨a.val.val,congrArg Subtype.val a.property⟩
          invFun := fun a => ⟨⟨a.val,by rw [a.property]; exact b.property⟩,Subtype.ext a.property⟩
          left_inv := fun a => Subtype.ext (Subtype.ext rfl)
          right_inv := fun a => Subtype.ext rfl }
      exact (Nat.card_congr e).trans (he b.val b₀)
    simp_rw [h]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨a,ha⟩ := hf b₀
  have hn : n ≠ 0 := by
    let : Nonempty {a : A // f a=b₀} := ⟨⟨a,ha⟩⟩
    exact Nat.card_pos.ne'
  have hB : Nat.card B ≠ 0 := Nat.card_pos.ne'
  rw [hA,hS]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hn, Nat.cast_ne_zero.mpr hB]

end TruthMines.Results.GL4BeyondEndoscopy
