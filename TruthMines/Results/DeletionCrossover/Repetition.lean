module

public import TruthMines.Results.DeletionCrossover.LengthGuess
public import TruthMines.Results.DeletionCrossover.Collisions
public import TruthMines.Results.DeletionCrossover.Envelope

/-!
# Prefixing a full repetition group
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {R : ℝ}

/-- Guaranteed information per group before the two elementary estimates
on its chance of being nonempty and on the prior entropy. -/
def groupRate (q k : ℕ) (d : ℝ) : ℝ :=
  (1-d^k)*log q + ((1-d)*k)*(log ((1-d)*k) - 1 - (1-d)*k)

namespace Decoder

variable (T : Decoder q n d R)

lemma true_cut (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k)
    (a : Fin q) {z : Word q} (hz : z ∈ words q T.m) {w y : Word q}
    (hw : 0 < channel d (List.replicate k a) w)
    (hy : 0 < channel d (T.encode z) y) :
    let M := (1-d)*k
    0 < T.cutScore k M a z (w ++ y) ∧
      (revealed w + log (guess M w.length)) + log (T.score z y) ≤
        log (T.cutScore k M a z (w ++ y)) := by
  intro M
  have hp := sub_pos.mpr hd'
  have hm : 0 < M := by unfold M; positivity
  have hlen : w.length ≤ k := by
    by_contra! h
    exact hw.ne' (channel_zero (by simpa using h))
  have hs := T.pos z hz y hy
  have hg := guess_pos hm w.length
  obtain ⟨hl,he⟩ := letterScore_true hq hd a w y hw
  have hc := T.cutScore_true hm a hz hlen y
  have ht := mul_pos (mul_pos hg hl) hs
  refine ⟨ht.trans_le hc, le_trans ?_ (log_le_log ht hc)⟩
  rw [log_mul (by positivity) hs.ne', log_mul hg.ne' hl.ne', he, add_comm (log _)]

lemma cut_rate (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k)
    (a : Fin q) {z : Word q} (hz : z ∈ words q T.m) :
    groupRate q k d + R ≤
      avg d (List.replicate k a ++ T.encode z)
        (fun y => log (T.cutScore k ((1-d)*k) a z y)) := by
  let M := (1-d)*k
  rw [avg_append]
  have h (w : Word q) (hw : 0 < channel d (List.replicate k a) w) :
      (revealed w + log (guess M w.length)) + R ≤
        avg d (T.encode z) (fun y => log (T.cutScore k M a z (w ++ y))) := by
    apply le_trans _ (avg_le hd hd' (T.encode z) (fun y hy =>
      (T.true_cut hq hd hd' hk a hz hw hy).2))
    rw [avg_add, avg_const]
    exact add_le_add_right (T.rate z hz) _
  apply le_trans _ (avg_le hd hd' (List.replicate k a) h)
  rw [avg_add, avg_add, avg_const, revealed_avg, groupRate]
  exact add_le_add_left (add_le_add_right (guess_avg a hk hd') _) _

def prepend (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k) :
    Decoder q (k+n) d (groupRate q k d + R) where
  m := T.m+1
  encode
    | a :: z => List.replicate k a ++ T.encode z
    | [] => []
  score
    | a :: z, y => T.cutScore k ((1-d)*k) a z y
    | [], _ => 0
  length z hz := by
    cases z with
    | nil => simp at hz
    | cons a z =>
      have h := (mem_extend a z).mp hz
      simp [T.length z h]
  nonneg z hz y := by
    cases z with
    | nil => simp at hz
    | cons a z =>
      have hp := sub_pos.mpr hd'
      exact T.cutScore_nonneg (by positivity) a ((mem_extend a z).mp hz) y
  budget y := by
    rw [words_sum]
    have hp := sub_pos.mpr hd'
    exact T.cutScore_budget (by positivity) y
  pos z hz y hy := by
    cases z with
    | nil => simp at hz
    | cons a z =>
      obtain ⟨w,v,rfl,hw,hv⟩ := split_positive hd hd'
        (u := List.replicate k a) (x := T.encode z) hy
      exact (T.true_cut hq hd hd' hk a ((mem_extend a z).mp hz) hw hv).1
  rate z hz := by
    cases z with
    | nil => simp at hz
    | cons a z => exact T.cut_rate hq hd hd' hk a ((mem_extend a z).mp hz)

end Decoder

end

end TruthMines.Results.DeletionCrossover
