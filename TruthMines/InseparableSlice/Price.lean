import TruthMines.InseparableSlice.Factors

/-! Binary degree filtration and the product estimate for the exceptional
positions. The three leg degrees of a supported triple sum to n. -/

open Finset

namespace TruthMines.InseparableSlice

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

def bitWeight (a : Bool) : ℕ := if a then 1 else 0

def degree (a : Word n) : ℕ := ∑ i, bitWeight (a i)

def low (m : ℕ) : Finset (Word (3*m)) := univ.filter (fun a => degree a ≤ m)

theorem supported (a b c : Word n) (h : tensor (0 : Fin n → K) a b c ≠ 0) :
    degree a + degree b + degree c = n := by
  have hh (i : Fin n) : bitWeight (a i) + bitWeight (b i) + bitWeight (c i) = 1 := by
    have hn := (prod_ne_zero_iff.mp h) i (mem_univ i)
    simp only [Pi.zero_apply] at hn
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      simp [ha, hb, hc, localTable, bitWeight] at hn ⊢
  unfold degree
  rw [← sum_add_distrib, ← sum_add_distrib]
  simp [hh]

theorem low_cost (m : ℕ) : (low m).card * 4 ^ m ≤ 27 ^ m := by
  let e : Word (3*m) ↪ TruthMines.Core.Algebra.TensorStrength.Digits (3*m) 2 :=
    ⟨fun a i => if a i then ⟨1, by decide⟩ else ⟨0, by decide⟩, fun a b h => by
      funext i
      have hi := congrArg Fin.val (congrFun h i)
      cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢⟩
  have hsub : (low m).map e ⊆ TruthMines.Core.Algebra.TensorStrength.short m 2 := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hd
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have htot : TruthMines.Core.Algebra.TensorStrength.total (e a) = degree a := by
      unfold TruthMines.Core.Algebra.TensorStrength.total degree
      refine sum_congr rfl fun i _ => ?_
      cases h : a i <;> simp [e, h, bitWeight]
    simpa [htot] using (mem_filter.mp ha).2
  have hcard : (low m).card ≤ (TruthMines.Core.Algebra.TensorStrength.short m 2).card := by
    simpa using card_le_card hsub
  have htb := (Nat.mul_le_mul_right (32 ^ m) hcard).trans
    (TruthMines.Core.Algebra.TensorStrength.tail_bound m 2 (by decide))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (3*m) by positivity)
  calc
    (low m).card * 4 ^ m * 2 ^ (3*m) = (low m).card * 32 ^ m := by
      rw [pow_mul 2 3 m, mul_assoc, ← mul_pow, show 4 * 2 ^ 3 = 32 by decide]
    _ ≤ 2 ^ (3*m) * 27 ^ m := htb
    _ = 27 ^ m * 2 ^ (3*m) := mul_comm _ _

end

end TruthMines.InseparableSlice
