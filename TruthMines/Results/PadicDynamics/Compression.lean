module

public import TruthMines.Results.PadicDynamics.Returns
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Compression

/-!
# Compressing an itinerary at one scale

Start the marking at an arbitrary state. To advance by at least n
positions, take a short transition to the last mark before that
distance and then follow a forced path to the next mark.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion (Key)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : Place K} {y : ℕ → K}
  {r t : ℤ → K} {d : ℕ → ℤ} {m n B : ℕ} {C : ℝ}

def Steps (r t : ℤ → K) (d : ℕ → ℤ) (B n : ℕ) (z : Key d B → K) (P : ℕ → Prop) : Prop :=
  ∀ i, P i → ∃ (a b c : Key d B) (k u j : ℕ),
    i+n ≤ j ∧ j ≤ i+(B+2)*n ∧ i ≤ k ∧ k ≤ u ∧ u ≤ j ∧ P j ∧
    part r t d i (k-i) = z a ∧ part r t d k (u-k) = (1 - ratio r d k (u-k)) * z b ∧
    part r t d u (j-u) = z c

theorem compress (H : Orbit v r t d y) (hb : Budget r t d C) (start : ℕ)
    (hn : 0 < n) (hw : words d (4*n) ≤ B*n) :
    ∃ (z : Key d B → K) (P : ℕ → Prop),
      (∀ a, height (z a) ≤ (3 + (B+1 : ℝ)) * C * n) ∧ P start ∧ Steps r t d B n z P := by
  have hd := H.finite
  obtain ⟨m,hm,-,hw,hbr⟩ := few_branches hd hn hw
  obtain ⟨M,hi⟩ := marking hd hbr start
  choose A E hA hE hs using fun e => short H hb (M.tagLinks hm e)
  have hz0 : height (0 : K) ≤ C * ↑((B+1)*n) := by
    rw [height_zero]; have := hb.nonneg; positivity
  choose D hD hgap using fun (e : Fin (B+2) × Set.range d) =>
    M.forced_table (bound := fun z => height z ≤ C * ↑((B+1)*n))
      hd hn hm hw (part r t d) (part_eq r t) hz0 (fun p t ht => hb.le p ht) e.1 e.2.val
  refine ⟨Sum.elim A (Sum.elim E D), M.mark, ?_, hi, ?_⟩
  · have hc := hb.nonneg
    have hle : 3 * C * n ≤ (3 + (B+1 : ℝ)) * C * n := by gcongr; linarith
    rintro (e | (e | e))
    · exact (hA e).trans ((show C*n ≤ 3 * C * n by
        linarith only [show 0 ≤ C*n by positivity]).trans hle)
    · exact (hE e).trans hle
    · apply (hD e).trans
      push_cast
      rw [← mul_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num)) hc) (Nat.cast_nonneg _)
  intro i hmi
  obtain ⟨u,j,hu,hu',hj,hg⟩ := M.split hmi hn
  let e := (M.tag i,M.tag u)
  let g : Fin (B+2) × Set.range d := (M.tag u,⟨d (u+m),Set.mem_range_self _⟩)
  have hj' : j ≤ i+(B+2)*n := by
    have := M.gap_bound hd hg
    rw [add_mul]
    omega
  obtain ⟨k,hk,hk',ha,he⟩ := hs e i (u-i) (M.tagRel_sub hmi hg.2.1 hu hu')
  rw [Nat.add_sub_of_le hu] at hk' he
  exact ⟨.inl e, .inr (.inl e), .inr (.inr g), k, u, j, hj, hj', hk, hk', hg.1.le,
    hg.2.2.1, ha, he, hgap g u j hg rfl rfl⟩

end TruthMines.PadicDynamics
