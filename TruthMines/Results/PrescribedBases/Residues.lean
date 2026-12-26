module

public import TruthMines.Results.PrescribedBases.Frame

/-! # Reading the integer encoding modulo each row -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

def M : ℕ := ∏ j, F.m j

noncomputable def factor (j : Addr q k) := ∏ i ∈ univ.erase j, F.m i

include F in
lemma P_pos : 0 < P := (Nat.zero_le B).trans_lt F.gap
lemma positive (j) : 0 < F.m j := F.P_pos.trans_le (F.low j)
lemma pos : 0 < F.M := prod_pos (fun i _ => F.positive i)

lemma bounds : P ^ dim q k ≤ F.M ∧ F.M ≤ (P+B) ^ dim q k := by
  constructor
  · simpa only [M, prod_const, card_univ, card_addr] using
      prod_le_prod (s := univ) (f := fun _ => P) (g := F.m) (fun i _ => F.low i)
  · simpa only [M, prod_const, card_univ, card_addr] using
      prod_le_prod (s := univ) (f := F.m) (g := fun _ => P+B) (fun i _ => F.high i)

lemma factor_mul (j) : F.factor j * F.m j = F.M :=
  prod_erase_mul univ F.m (mem_univ j)

lemma factor_coprime (j) : (F.factor j).Coprime (F.m j) :=
  Nat.Coprime.symm (Nat.Coprime.prod_right (fun _ hi => F.cop (mem_erase.mp hi).1.symm))

instance (j) : NeZero (F.m j) := ⟨(F.positive j).ne'⟩

noncomputable def digit (j : Addr q k) (z : ℤ) : ZMod (F.m j) :=
  ↑(ZMod.unitOfCoprime _ (F.factor_coprime j))⁻¹ * z

lemma times_digit (j : Addr q k) (z : ℤ) :
    (F.factor j : ZMod (F.m j)) * F.digit j z = z := by
  rw [digit, ← mul_assoc, ← ZMod.coe_unitOfCoprime _ (F.factor_coprime j), Units.mul_inv, one_mul]

lemma digit_add (j : Addr q k) (x y : ℤ) :
    F.digit j (x + y) = F.digit j x + F.digit j y := by
  simp [digit, mul_add]

noncomputable def pack (Y : Addr q k → ℤ) : ℤ := ∑ j, (F.factor j : ℤ) * Y j

lemma pack_sum {I : Type} [Fintype I] (Y : I → Addr q k → ℤ) :
    (∑ i, F.pack (Y i)) = F.pack (fun j => ∑ i, Y i j) := by
  simp only [pack, mul_sum]
  rw [sum_comm]

theorem pack_mod {z : ℤ} {Y : Addr q k → ℤ}
    (hy : ∀ j, (Y j : ZMod (F.m j)) = F.digit j z) : (F.M : ℤ) ∣ F.pack Y - z := by
  unfold M
  rw [Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime (fun i j h => (F.cop h).isCoprime)
  intro j
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  rw [pack, Int.cast_sum, sum_eq_single j]
  · rw [Int.cast_mul, Int.cast_natCast, hy, F.times_digit]
  · intro l _ hl
    have hd : F.m j ∣ F.factor l :=
      dvd_prod_of_mem _ (mem_erase.mpr ⟨hl.symm, mem_univ j⟩)
    rw [Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
  · simp

end TruthMines.Results.PrescribedBases.Plan.Frame
