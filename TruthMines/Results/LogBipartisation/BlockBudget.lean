module

public import TruthMines.Results.LogBipartisation.Checkerboard

/-!
# Local deletion budgets on one block
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

variable {m : ℕ}

private def row_errors (a : Cut m) (j : ℕ) :=
  faults m j (a.pos j) ∪ faults m j (a.pos j + width m j)

private lemma row_errors_size (a : Cut m) (j : ℕ) : (row_errors a j).card ≤ 4 :=
  (card_union_le ..).trans (Nat.add_le_add (faults_size ..) (faults_size ..))

private lemma row_errors_cover (a : Cut m) {j i : ℕ} (hm : a.marked j i) :
    faults m j i ⊆ row_errors a j := by
  rcases hm with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

private def Affordable (m : ℕ) (W : Finset Site) (b : ℕ) :=
  ∃ (d : Site → Fin 2) (E : Finset (Sym2 Site)), E.card ≤ b ∧
    ∀ u ∈ W, ∀ v ∈ W, Step m u v → s(u,v) ∉ E → d u ≠ d v

private lemma small_set (ho : m%2 = 1) (W : Finset Site) (hs : W.card < 2^m)
    (p : ℕ) (hp : W.card < width m p) : Affordable m W (4*p) := by
  obtain ⟨a, ha⟩ := choose_cut W hp
  obtain ⟨h, h₁, h₂, hh⟩ := missing_row W hs
  refine ⟨fun v => if v.1 < h then twisted a v else plain v,
    (range p).biUnion (row_errors a), ?_, ?_⟩
  · apply (card_biUnion_le_card_mul _ _ 4 (fun j _ => row_errors_size a j)).trans
    rw [card_range, Nat.mul_comm]
  intro u hu v hv e he
  have := step_order e
  have := hh u hu
  have := hh v hv
  dsimp only
  split_ifs
  · intro hc
    obtain ⟨j, i, rfl, hi, hmem⟩ := twisted_fault ho a e (by omega) hc
    exact he (mem_biUnion.mpr ⟨j, mem_range.mpr (ha j i hu hi), row_errors_cover a hi hmem⟩)
  · omega
  · omega
  · exact plain_valid e (by omega)

private def bottom_edges (m i : ℕ) :=
  insert s(site m 0 i, site m 1 (3*i)) (faults m 0 i)

private lemma bottom_edges_size (m i : ℕ) : (bottom_edges m i).card ≤ 3 :=
  (card_insert_le ..).trans (Nat.succ_le_succ (faults_size ..))

private lemma bottom_covered (hm : 3 ≤ m) {u v : Site} (e : Step m u v) (hu : u.1 = 0) :
    s(u,v) ∈ (range (2*m)).biUnion (bottom_edges m) := by
  rw [mem_biUnion]
  cases e with
  | along j i _ hi =>
    rw [row] at hu
    subst j
    rw [width_zero] at hi
    exact ⟨i, mem_range.mpr hi, by simp [bottom_edges, faults]⟩
  | up j i _ hi =>
    rw [row] at hu
    subst j
    rcases hi.eq_or_lt with he | hl
    · subst i
      rw [show 3 * (2 * width m 0) = 2 * width m (0+1) by rw [width_succ]; omega, wrap, wrap]
      exact ⟨0, mem_range.mpr (by omega), by simp [bottom_edges]⟩
    · rw [width_zero] at hl
      exact ⟨i, mem_range.mpr hl, by simp [bottom_edges]⟩
  | across j i _ hi =>
    rw [row] at hu
    subst j
    rw [width_zero] at hi
    exact ⟨i, mem_range.mpr hi, by simp [bottom_edges, faults]⟩
  | cap => exact (Nat.ne_of_gt (Nat.pow_pos (by decide)) hu).elim

private lemma large_set (hm : 3 ≤ m) (W : Finset Site) : Affordable m W (6*m) := by
  refine ⟨plain, (range (2*m)).biUnion (bottom_edges m), ?_, ?_⟩
  · apply (card_biUnion_le_card_mul _ _ 3 (fun i _ => bottom_edges_size m i)).trans
    rw [card_range]
    omega
  intro u _ v _ e he
  exact plain_valid e (Nat.pos_of_ne_zero (fun h => he (bottom_covered hm e h)))

/-- The deletion budget for a set of at most n sites in a block of parameter m. -/
def cost (m n : ℕ) :=
  if n < m then 0 else if 2^m ≤ n then 6*m else 4*(Nat.log 2 n + 1)

theorem block_budget (hm : 3 ≤ m) (ho : m%2 = 1) (W : Finset Site) {n : ℕ} (hn : W.card ≤ n) :
    ∃ (d : Site → Fin 2) (E : Finset (Sym2 Site)), E.card ≤ cost m n ∧
      ∀ u ∈ W, ∀ v ∈ W, Step m u v → s(u,v) ∉ E → d u ≠ d v := by
  change Affordable m W (cost m n)
  unfold cost
  have h := Nat.lt_two_pow_self (n := m)
  split_ifs
  · exact small_set ho W (by omega) 0 (by rw [width_zero]; omega)
  · exact large_set hm W
  · apply small_set ho W (by omega)
    exact lt_of_le_of_lt hn ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
        (Nat.le_mul_of_pos_left _ (by omega))))

end Rings
end TruthMines.Results.LogBipartisation
