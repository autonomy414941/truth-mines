module

public import TruthMines.PadicDynamics.Returns
public import TruthMines.BetaExpansions.Compression

/-!
# Compressing an itinerary at one scale

Start the marking at an arbitrary state. To advance by at least n
positions, take a short transition to the last mark before that
distance and then follow a forced path to the next mark.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith MahlerPeriods.Digits
open BetaExpansions (Pair Key)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : Place K} {y : ℕ → K}
  {r t : ℤ → K} {d : ℕ → ℤ} {m n B : ℕ} {C : ℝ}

private theorem forced (hb : Budget r t d C) (hd : (Set.range d).Finite)
    (hn : 0 < n) (hm : 2 * n ≤ m) (hw : words d m ≤ B * n) (M : Marking d m B)
    (e : Fin (B+2) × Set.range d) :
    ∃ D : K, height D ≤ C * ↑((B+1)*n) ∧ ∀ u v, M.Gap u v → M.tag u = e.1 →
      d (u+m) = e.2.val → part r t d u (v-u) = D := by
  by_cases he : ∃ u v, M.Gap u v ∧ M.tag u = e.1 ∧ d (u+m) = e.2.val
  · obtain ⟨p,q,h,ht,he⟩ := he
    have hl := M.gap_bound hd h
    refine ⟨_, hb.le p (show q-p ≤ (B+1)*n by rw [add_mul]; omega), fun u v h' ht' he' => ?_⟩
    obtain ⟨hle,hbl⟩ := Marking.gap_word (by omega) h' h (ht'.trans ht.symm) (he'.trans he.symm)
    rw [part_eq r t hbl, hle]
  · exact ⟨0, by rw [height_zero]; have := hb.nonneg; positivity,
      fun u v h ht he' => (he ⟨u,v,h,ht,he'⟩).elim⟩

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
  let R (e : Pair B) (i s : ℕ) :=
    s < n ∧ M.mark i ∧ M.tag i = e.1 ∧ M.mark (i+s) ∧ M.tag (i+s) = e.2
  have hl (e) : Links d m n (R e) := by
    refine ⟨hm, fun h => h.1, ?_, ?_⟩
    · exact fun h k => M.read h.2.1 k.2.1 (h.2.2.1.trans k.2.2.1.symm)
    · exact fun h k => M.read h.2.2.2.1 k.2.2.2.1 (h.2.2.2.2.trans k.2.2.2.2.symm)
  choose A E hA hE hs using fun e => short H hb (hl e)
  choose D hD hgap using forced hb hd hn hm hw M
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
  have hr : R e i (u-i) := by
    unfold R
    rw [Nat.add_sub_of_le hu]
    exact ⟨by omega,hmi,rfl,hg.2.1,rfl⟩
  have hj' : j ≤ i+(B+2)*n := by
    have := M.gap_bound hd hg
    rw [add_mul]
    omega
  obtain ⟨k,hk,hk',ha,he⟩ := hs e i (u-i) hr
  rw [Nat.add_sub_of_le hu] at hk' he
  exact ⟨.inl e, .inr (.inl e), .inr (.inr g), k, u, j, hj, hj', hk, hk', hg.1.le,
    hg.2.2.1, ha, he, hgap g u j hg rfl rfl⟩

end TruthMines.PadicDynamics
