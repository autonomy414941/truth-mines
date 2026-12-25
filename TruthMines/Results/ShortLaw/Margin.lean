module

public import TruthMines.Results.ShortLaw.Scales

/-!
# Leaving room around the long powers and the ends of the word
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {w : Tape} {n Q P i j K D M a : ℕ} {R : Finset ℕ} {I : Span}

def front (T : Finset Span) (M : ℕ) :=
  T.biUnion fun I => I.endset.biUnion (ball M)

def trim (n M : ℕ) := ball M 0 ∪ ball M n

theorem trim_card (n M : ℕ) : (trim n M).card ≤ 2*(2*M+1) :=
  (card_union_le _ _).trans ((Nat.add_le_add (ball_card _ _) (ball_card _ _)).trans_eq (by ring))

theorem front_card (h : P+D*(2*(2*M+1)) ≤ Q) :
    D*(front (runs w n P Q) M).card ≤ n+1 := by
  let T := runs w n P Q
  apply (Nat.mul_le_mul_left D (show (front T M).card ≤
    ∑ I ∈ T, (I.endset.biUnion (ball M)).card from card_biUnion_le)).trans
  refine le_trans ?_ (run_total (P := P) (w := w) (A := T) (n := n)
    (fun I hi => (in_runs.mp hi).1))
  rw [mul_sum]
  apply sum_le_sum
  intro I hi
  have hh := (in_runs.mp hi).2
  rw [Span.len] at hh
  have hl := (in_runs.mp hi).1.2.1
  apply (Nat.mul_le_mul_left D
    ((count_union _ _ (fun x _ => ball_card M x)).trans (Nat.mul_le_mul_right _ I.ends_card))).trans
  rw [core,Nat.card_Icc]; omega

structure Ready (n a M : ℕ) (R E : Finset ℕ) (A : Finset Span) (S : Span) (x : ℕ) : Prop where
  left : M < x
  right : x+M < n
  free : ∀ i, Close M x i → i ∉ R
  off : x ∉ bulk A
  thick : Thick n a E x
  fresh : x ∉ haze (4*a) A S

theorem Span.exit_between (hi : i ∉ I.pts) (hj : j ∈ I.pts) (he : Close M i j) :
    ∃ t ∈ I.endset, i ∈ ball M t := by
  simp only [Span.mem] at hi hj
  unfold Close at he
  by_cases h : i < I.lo
  · exact ⟨I.lo,by simp [Span.endset],mem_ball.mpr (by unfold Close; omega)⟩
  exact ⟨I.hi,by simp [Span.endset],mem_ball.mpr (by unfold Close; omega)⟩

theorem ready {A T : Finset Span} {S : Span}
    (h : i ∈ rest n (bulk T) A) (hx : i ∉ trim n M)
    (hy : i ∉ front T M) (he : Thick n a (rest n (bulk T) A) i)
    (hz : i ∉ haze (4*a) A S) :
    Ready n a M (bulk T) (rest n (bulk T) A) A S i := by
  obtain ⟨hn,hout⟩ := mem_sdiff.mp h
  simp only [trim,mem_union,mem_ball,Close] at hx
  simp only [mem_union,not_or] at hout
  rw [mem_range] at hn
  refine ⟨by omega,by omega,?_,hout.2,he,hz⟩
  intro j hj hj'
  obtain ⟨I,hI,hj'⟩ := mem_biUnion.mp hj'
  have hg : i ∉ I.pts := fun hh => hout.1 (mem_biUnion.mpr ⟨I,hI,hh⟩)
  exact hy (mem_biUnion.mpr ⟨I,hI,mem_biUnion.mpr (Span.exit_between hg hj' hj)⟩)

theorem Ready.useful {A : Finset Span} {S J : Span}
    (h : Ready n a M R (rest n R A) A S i) (hi : i ∈ I.pts) (hc : Copy w n I J)
    (hl : S.lo ≤ I.pts.card) (hr : I.pts.card ≤ S.hi) (hm : S.hi ≤ M) :
    Useful w n a R A J I := by
  refine ⟨hc,?_,gained h.off h.thick h.fresh hi hc.src.2.2.le hl hr⟩
  intro j hj
  have := Span.close hi hj
  unfold Close at this
  exact h.free _ (by unfold Close; omega)

end TruthMines.Results.ShortLaw
