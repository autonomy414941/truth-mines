module

public import TruthMines.Results.UndirectedCirculants.Fibers
public import TruthMines.Core.NumberTheory.MixedRadix


/-! # Completing a signed list with few missing residues -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open TruthMines.Core.NumberTheory.MixedRadix (radix_block)
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {k w M t W r : ℕ}

private theorem digit_bounds (hr : 0 < r) (hw : r ^ k ≤ W) (hm : M ≤ W ^ (k+1)) :
    ∃ c : ℕ, M ≤ (r*W) ^ k * c ∧ r ^ k * c ≤ 2*W := by
  let c := W / r ^ k + 1
  have hc : W < r ^ k * c := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < r ^ k)).mp (Nat.lt_succ_self _)
  refine ⟨c, hm.trans ?_, ?_⟩
  · rw [mul_pow, mul_comm (r ^ k), mul_assoc, pow_succ]
    exact Nat.mul_le_mul_left _ hc.le
  · have := Nat.mul_div_le W (r ^ k)
    unfold c
    rw [mul_add, mul_one]
    omega

private def pick {a c : ℕ} (H : Finset (ZMod w)) (s : H) (j : Fin c)
    (x : Fin k → Fin a) : Fin (k+1) ↪ (H × Fin c) ⊕ (Fin k × Fin a) where
  toFun := Fin.cons (.inl (s,j)) (fun i => .inr (i, x i))
  inj' := by
    intro i l
    cases i using Fin.cases <;> cases l using Fin.cases <;> simp
    exact fun h _ => h

/-- Each position has its own indices, even if digit values coincide. -/
theorem fill_holes [NeZero w] [NeZero M] (H : Finset (ZMod w)) (hr : 0 < r)
    (hH : H.card ≤ r ^ (k+1)) (hw : r ^ k ≤ W) (hm : M ≤ W ^ (k+1)) :
    ∃ l : ℕ, l ≤ (k+2)*r*W ∧ ∃ b : Fin l → ZMod (w*M),
      ∀ x, project w M x ∈ H → Hit (k+1) b x := by
  obtain ⟨c, hc, hc'⟩ := digit_bounds hr hw hm
  obtain ⟨φ, hφ⟩ := high_map w M
  let a := r*W
  have ha : 0 < a := Nat.mul_pos hr ((pow_pos hr k).trans_le hw)
  let I := (H × Fin c) ⊕ (Fin k × Fin a)
  let b : I → ZMod (w*M) := Sum.elim
    (fun p => (p.1.val.val : ZMod (w*M)) + φ ((a ^ k * p.2.val : ℕ) : ZMod M))
    (fun p => φ ((a ^ p.1.val * p.2.val : ℕ) : ZMod M))
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, ?_, b ∘ e.symm, ?_⟩
  · simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    calc
      _ ≤ r ^ (k+1)*c + k*a := by gcongr
      _ = r * (r ^ k * c) + k*a := by rw [pow_succ', mul_assoc]
      _ ≤ r * (2*W) + k*a := by gcongr
      _ = _ := by unfold a; ring
  intro x hx
  let s : H := ⟨project w M x, hx⟩
  obtain ⟨y, hy⟩ := hφ (x - (s.val.val : ZMod (w*M))) (by simp [s])
  obtain ⟨j, u, hu⟩ := radix_block ha (y.val_lt.trans_le hc)
  apply Hit.extend (a := b) _ e.toEmbedding (fun i => congrArg b (e.symm_apply_apply i))
  refine ⟨pick H s j u, fun _ => 0, ?_⟩
  have he : ((a ^ k * j.val : ℕ) : ZMod M) +
      (∑ i, ((a ^ i.val * (u i).val : ℕ) : ZMod M)) = y := by
    rw [← Nat.cast_sum, ← Nat.cast_add, hu, ZMod.natCast_zmod_val]
  simp only [sign, Fin.val_zero, ↓reduceIte, Int.cast_one, one_mul, Fin.sum_univ_succ]
  change ((s.val.val : ZMod (w*M)) + φ ((a ^ k * j.val : ℕ) : ZMod M)) +
    (∑ i, φ ((a ^ i.val * (u i).val : ℕ) : ZMod M)) = x
  rw [add_assoc, ← map_sum, ← map_add, he, hy, add_sub_cancel]

end TruthMines.Results.UndirectedCirculants
