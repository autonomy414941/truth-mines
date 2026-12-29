module

public import TruthMines.Core.Automata.PermutationWords.Placement.Schedule
public import TruthMines.Core.Automata.PermutationWords.Placement.Elimination

/-!
# Iterating the removal of supports

With n states, allow an exception list of size nU per term. The
next multiplier depends only on U, a bound K on the number of terms,
their value bound B, and the desired time saving D. It is independent
of n. We spend at most 3n²/D letters at each step.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Core.Automata.PermutationWords.Placement

lemma size_le (K B D U h : ℕ) : U ≤ finalSize K B D U h := by
  induction h generalizing U with
  | zero => exact le_rfl
  | succ h ih =>
    rw [finalSize]
    exact (Nat.le_add_right ..).trans (ih _)

def window (n D : ℕ) := 3*n^2/D

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s : Finset (Finset Q)} {f : Table Q} {c : Finset Q → ℚ} {B U L K D h n : ℕ}
    {b : ℚ}

private lemma params (hk : 0 < K) (hb : 0 < B) (hd : 0 < D) (hu : 0 < U)
    (hn : D*U ≤ n) :
    ∃ a : ℕ, (a+1)*(n*U) ≤ window n D ∧ 4*K*B*(n*U) < a*allowance K B D U := by
  let a := n/(D*U)+1
  have hh : n < a*(D*U) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have ht : (a+1)*(D*U) ≤ 3*n := by
    unfold a
    rw [Nat.succ_mul,Nat.succ_mul]
    have := Nat.div_mul_le_self n (D*U)
    omega
  refine ⟨a,(Nat.le_div_iff_mul_le hd).mpr ?_,?_⟩
  · linarith only [Nat.mul_le_mul_right n ht]
  unfold allowance
  linarith only [Nat.mul_lt_mul_of_pos_left hh (show 0 < 4*K*B*U by positivity)]

theorem floor_le (G : Permutes A)
    (hk : 0 < K) (hb : 0 < B) (hd : 0 < D) (hu : 0 < U)
    (hn : D*finalSize K B D U h ≤ n) (hl : n*finalSize K B D U h ≤ L)
    (hs : #s ≤ h) (hh : h ≤ K)
    (H : Costs A s f c B (n*U) L) (F : Family A s L)
    (hc : ∀ I, 0 ≤ c I) (hb' : b ≤ B)
    (ht : Floor A s f (h*window n D) b) :
    b ≤ (∑ I ∈ s, c I) + (#s:ℚ)*K := by
  induction h generalizing s U f b with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simpa [he,total] using ht [] (Nat.zero_le _)
  | succ h ih =>
    rcases s.eq_empty_or_nonempty with he|hs'
    · simpa [he,total] using ht [] (Nat.zero_le _)
    obtain ⟨I,hi,hmin⟩ := s.exists_min_image card hs'
    have hK : #s ≤ K := hs.trans hh
    have hu' := size_le K B D U (h+1)
    have hM := (Nat.mul_le_mul_left n hu').trans hl
    obtain ⟨a,ha,ha'⟩ := params hk hb hd hu ((Nat.mul_le_mul_left D hu').trans hn)
    have he : 4 * #s * B * (n*U) < a*allowance K B D U :=
      lt_of_le_of_lt (by gcongr) ha'
    have htime : Floor A s f (h*window n D+n*U+a*(n*U)) b := by
      intro w hw
      apply ht
      rw [Nat.succ_mul]
      rw [Nat.succ_mul] at ha
      omega
    obtain ⟨g,Hg,hg,hjump⟩ := smooth G H htime he
    have hnext : n*U+#s*(n*U*allowance K B D U)*B ≤ n*increase K B D U := by
      unfold increase
      linarith only [Nat.mul_le_mul_right (n*U*allowance K B D U*B) hK]
    obtain ⟨v,Hv,hv⟩ := eliminate G Hg F hi hmin (hc _) hM hb' hK hnext hjump hg
    have heq := card_erase_add_one hi
    have hU : 0 < increase K B D U := Nat.add_pos_left hu _
    have hl' : b-c I-K ≤ B := by linarith only [hb',hc I,Nat.cast_nonneg (α := ℚ) K]
    have hu'' := ih hU hn hl (by omega : #(s.erase I) ≤ h) (by omega)
      Hv (F.erase hmin) hl' hv
    have heqc : (#(s.erase I):ℚ)+1 = #s := by exact_mod_cast heq
    rw [← add_sum_erase _ _ hi,← heqc]
    linarith only [hu'']

end TruthMines.Core.Automata.PermutationWords.Placement
