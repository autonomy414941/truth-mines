module

public import TruthMines.Results.SwapFrontier.Budget

/-!
# Counting distinct returns

All n+m ranks are at most T=n+1. The total initial allowance n
is strictly less than T, so it disappears on rounding.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

variable {c : Config n m} {hm : 0 < m} {u : Fin n → ℕ} {w : List (Fin n)}

theorem assets_le (reg : Regular c) :
    assets c ≤ ((n : ℚ)+m) * limit n + n := by
  have hm := sum_le_card_nsmul univ (fun j => (c.mem j).rank) (limit n)
    (fun j _ => (reg.mem j).2)
  have hn := sum_le_card_nsmul univ (fun i => weight (c.pc i)) (limit n)
    (fun i _ => (sub_le_self _ (reg.fuel i).le).trans (reg.pc i).2)
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul] at hm hn
  unfold assets
  linarith

def returns (c : Config n m) :=
  (univ.filter (fun i => limit n ≤ (c.pc i).tok.rank)).image (fun i => (c.pc i).tok.val)

theorem count (hm : 0 < m) (u : Fin n → ℕ) (w : List (Fin n)) :
    (m+1) * (returns (play hm u w)).card ≤ n+m := by
  let c := play hm u w
  let V := returns c
  obtain ⟨b,h⟩ := budget hm u w V
  have each (v : ℕ) (hv : v ∈ V) : limit n ≤ b v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2.trans (h.pc i)
  have cost : (V.card : ℚ) * limit n ≤ ∑ v ∈ V, b v := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (f := fun _ => limit n) (s := V) each)
  have pos : (0 : ℚ) < m := by exact_mod_cast hm
  have bound := (mul_le_mul_of_nonneg_left cost (by linarith : 0 ≤ (m : ℚ)+1)).trans
    (h.paid.trans (assets_le (regular hm u w)))
  change (m+1) * V.card ≤ n+m
  by_contra! big
  have big' : (n : ℚ) + m + 1 ≤ ((m : ℚ)+1) * V.card := by exact_mod_cast big
  have le := mul_le_mul_of_nonneg_right big' (limit_pos n).le
  have strict : (n : ℚ) < limit n := by unfold limit; linarith
  linarith

theorem return_mem {i : Fin n} {v : ℕ}
    (h : (algorithm n hm).result u w i = some v) : v ∈ returns (play hm u w) := by
  obtain ⟨ge,rfl⟩ := result_iff.mp h
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ge⟩,rfl⟩

end TruthMines.Results.SwapFrontier
