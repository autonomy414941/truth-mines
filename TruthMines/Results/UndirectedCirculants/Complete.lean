module

public import TruthMines.Results.UndirectedCirculants.Repair
public import TruthMines.Results.UndirectedCirculants.Rates


/-! # From approximate signed lists to the exact template supremum -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {k t w M W r : ℕ}

theorem complete [NeZero w] [NeZero M] (a : Fin t → ZMod w) (H : Finset (ZMod w))
    (ha : ∀ x ∉ H, Hit (k+1) a x) (hr : 0 < r) (hH : H.card ≤ r ^ (k+1))
    (hw : r ^ k ≤ W) (hm : M ≤ W ^ (k+1)) (hs : Spread (k+1) t M W) :
    ∃ T : ℕ, T ≤ (t+(k+2)*r)*W ∧ ∃ b : Fin T → ZMod (w*M), Restricted (k+1) 2 (w*M) b := by
  obtain ⟨b, hb⟩ := main_fibers a hs
  obtain ⟨l, hl, c, hc⟩ := fill_holes H hr hH hw hm
  let I := (Fin t × Fin W) ⊕ Fin l
  let f : I → ZMod (w*M) := Sum.elim b c
  refine ⟨Fintype.card I, ?_, reindex f ?_⟩
  · simpa only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul] using
      Nat.add_le_add_left hl (t*W)
  intro x
  by_cases hx : project w M x ∈ H
  · exact (hc x hx).extend Function.Embedding.inr (fun _ => rfl)
  · exact (hb 0 (map_zero _) x (ha _ hx)).extend Function.Embedding.inl
      (fun i => (zero_add (b i)).symm)

theorem approximate_bound [NeZero w] (a : Fin t → ZMod w) (H : Finset (ZMod w))
    (ha : ∀ x ∉ H, Hit (k+1) a x) (hr : 0 < r) (hH : H.card ≤ r ^ (k+1)) :
    (w : ℝ) ≤ coefficient (k+1) * ((2*(t+(k+2)*r)+1 : ℕ) : ℝ) ^ (k+1) := by
  let m := 2*(t+(k+2)*r)
  obtain ⟨B,hB⟩ := spread_exists k t 1 one_pos
  let X := m*B + B + r^k + 1
  have hx : B < X := by unfold X; omega
  have hX : 0 < X := Nat.zero_lt_of_lt hx
  obtain ⟨M,_,hM,hm,hs⟩ := hB X hx
  have hm' : 0 < M := (pow_pos hX _).trans_le hM
  have : NeZero M := ⟨hm'.ne'⟩
  obtain ⟨T,ht,b,hb⟩ := complete a H ha hr hH (by unfold X; omega) hm hs
  have ht' : 0 < T := by
    obtain ⟨e, _⟩ := hb 0
    exact lt_of_le_of_lt (Nat.zero_le _) (e 0).isLt
  have hrate := rate_le (h := k+1) (x := ((w*M : ℕ) : ℝ) / (2 * T : ℝ) ^ (k+1))
    ⟨T, w*M, ht', Nat.mul_pos (NeZero.pos w) hm', ⟨b, hb⟩, rfl⟩
  rw [div_le_iff₀ (by positivity)] at hrate
  have hsize : 2*T ≤ (m+1)*X := calc
    _ ≤ m*(X+B) := by unfold m; rw [mul_assoc]; exact Nat.mul_le_mul_left 2 ht
    _ ≤ _ := by rw [mul_add, add_mul, one_mul]; have : m*B ≤ X := by unfold X; omega
                omega
  have hc := (bounds (Nat.succ_pos k)).1
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (X:ℝ) ^ (k+1) by positivity)
  calc
    _ ≤ ((w*M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left w hM
    _ ≤ _ := hrate
    _ ≤ coefficient (k+1) * (((m+1 : ℕ) : ℝ) * (X:ℝ)) ^ (k+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hsize) _) hc.le
    _ = _ := by rw [mul_pow, mul_assoc]

end TruthMines.Results.UndirectedCirculants
