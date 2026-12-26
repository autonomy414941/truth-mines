module

public import TruthMines.Results.PrescribedBases.Bounds

/-! # Controlling the location of the encoded integer -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

lemma scale_row {A : ℕ} (a : Addr q k) {y : ℤ} (hy : |y| ≤ (A : ℤ) * P) :
    |(P : ℤ) * (F.factor a * y) - F.M * y| ≤ (F.M : ℤ) * (B * (A : ℤ)) := by
  have he : (F.M : ℤ) = (F.factor a : ℤ) * F.m a := by exact_mod_cast (F.factor_mul a).symm
  have hb : |(P : ℤ) - F.m a| ≤ (B : ℤ) := by
    have := F.low a
    have := F.high a
    rw [abs_sub_le_iff]
    omega
  calc
    _ = (F.factor a : ℤ) * |(P : ℤ) - F.m a| * |y| := by
      rw [he, show (P : ℤ) * (F.factor a * y) - F.factor a * F.m a * y =
        F.factor a * (P - (F.m a : ℤ)) * y by ring, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (F.factor a : ℤ) * B * ((A : ℤ) * F.m a) := by
      have hh := hy.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (F.low a)) (Nat.cast_nonneg _))
      gcongr
    _ = _ := by rw [he]; ring

variable [Fintype S] {L W : ℕ}

theorem estimate (n : ℕ) (s : ZMod q) (e : Fin b × S) (x : Pos k → Fin (L+1))
    {X : Batch q k} (hX : Within W X) (hw : W ≤ 2*P) :
    |(P : ℤ) * F.pack (F.out n s e x X) - F.M * ∑ i, X i none| ≤
      F.M * ((dim q k * B * D.rowBound : ℕ) : ℤ) := by
  rw [← F.out_sum n s e x X, pack, mul_sum, mul_sum, ← sum_sub_distrib]
  apply le_trans (abs_total _ (fun j => F.scale_row j (F.out_bound n s e x hX hw j)))
  rw [card_addr]
  push_cast
  exact le_of_eq (by ring)

end TruthMines.Results.PrescribedBases.Plan.Frame
