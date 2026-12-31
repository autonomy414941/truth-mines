module

public import TruthMines.Results.UndirectedCirculants.Statement
public import TruthMines.Results.CirculantBases.Circulants
public import TruthMines.Results.FixedOrderBases.Quiet
public import TruthMines.Results.CyclicTripleBasis.Shorten


/-! # An integer box with one unrestricted modulus -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

open Matrix

variable {k D : ℕ}

def delta (D : ℕ) (i : Option (Fin k)) : ℕ := i.elim 0 (fun j => 1 + D * j.val)

private theorem compensate (A : Matrix (Option (Fin k)) (Option (Fin k)) ℤ) (hd : A.det ∣ (D : ℤ))
    (hf : ∃ z, A *ᵥ z = initial (Fin k)) (x : Option (Fin k) → ℤ) :
    ∃ c, ∀ i, (A *ᵥ c) i = ((delta D i : ℤ) - 1) * x i := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨d, hd⟩ := hd
  refine ⟨A.adjugate *ᵥ (fun i => d * (i.elim 0 (fun j => j.val) : ℕ) * x i) -
    x none • z, ?_⟩
  rintro (_ | i) <;>
    simp only [mulVec_sub, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul,
      hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, initial, delta, Option.elim_none,
      Option.elim_some, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_zero, hd] <;> ring

/-- All moduli except the first are 1 modulo D. The first is a multiple of D
and can also carry an arbitrary prescribed divisor. -/
theorem signed_box (A : Matrix (Option (Fin k)) (Option (Fin k)) ℤ) (hd : A.det ∣ (D : ℤ))
    (hf : ∃ z, A *ᵥ z = initial (Fin k)) :
    ∃ B : ℕ, ∀ P : ℕ, D ∣ P → B < P → ∀ y : Option (Fin k) → ℤ,
      ∃ x : Option (Fin k) → ℤ, (∀ i, 2 * |x i| ≤ (P : ℤ) + B) ∧
        ∀ j, ((P + delta D j : ℕ) : ℤ) ∣ (A *ᵥ x) j - y j := by
  choose e he using fun i => compensate A hd hf (fun j => A j i)
  let c (i : Option (Fin k)) := Pi.single i (1 : ℤ) + e i
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => cost (c i)).bddAbove
  refine ⟨b.toNat, ?_⟩
  intro P hP hb' y
  let m (j : Option (Fin k)) := P + delta D j
  let F (x : Option (Fin k) → ℤ) := ∀ j, (m j : ℤ) ∣ (A *ᵥ x) j - y j
  have hf' : ∃ x, F x := by
    obtain ⟨v, hv⟩ := compensate A hd hf y
    have hp : A.det ∣ (P : ℤ) := hd.trans (by exact_mod_cast hP)
    obtain ⟨z, hz⟩ := hp
    refine ⟨-(A.adjugate *ᵥ (z • y) + v), ?_⟩
    intro j
    rw [mulVec_neg, mulVec_add, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hv]
    refine ⟨-y j, ?_⟩
    unfold m
    rw [Nat.cast_add, hz]
    ring
  conv => enter [1, x]; rw [and_comm]
  apply small_digits P b.toNat hb' F hf'
  intro i
  refine ⟨c i, (show cost (c i) ≤ b from hb ⟨i, rfl⟩).trans (Int.self_le_toNat _), ?_⟩
  intro x hx a j
  have hc : (A *ᵥ (Pi.single i (P : ℤ) + c i)) j = m j * A j i := by
    unfold c m
    rw [mulVec_add, mulVec_single, mulVec_add, mulVec_single]
    simp only [Pi.add_apply, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Nat.cast_add, he]
    ring
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc, sub_right_comm]
  exact dvd_sub (hx j) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

end TruthMines.Results.UndirectedCirculants
