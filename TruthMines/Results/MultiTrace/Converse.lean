module

public import TruthMines.Results.MultiTrace.Score

/-!
# The converse via a scored law on aligned reads
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def leading (q t : ℕ) := (1-p.d^t)*log q

lemma rows_cost (i : Fin t) (X : Source q n) :
    -(n:ℝ)*t*noise p.d ≤ X.dist.E (fun x => entropy (p.given t x)) +
      (p.marked t X).E (fun z => t * energy p.d (z.2 i)) := by
  let f (y : Views t (Fin q)) := t * energy p.d (y i)
  have he : (p.marked t X).E (fun z => t * energy p.d (z.2 i)) =
      (p.output t X).E f := (p.output_eval t X f).symm
  rw [he,output,Experiment.bind_eval,← Experiment.add,
    ← X.dist.const (-(n:ℝ)*t*noise p.d)]
  apply X.dist.mono_mass
  intro x hx
  have hh := p.given_lower i x
  rw [X.size x hx] at hh
  exact hh

lemma info_upper (hq : 0 < q) (ht : 0 < t) (X : Source q n) :
    p.information t X ≤ entropy (p.skeleton t n) +
      n * (p.leading q t + t*noise p.d + p.charge t / q) := by
  let i : Fin t := ⟨0,ht⟩
  let f (z : Skeleton t × Views t (Fin q)) := t * energy p.d (z.2 i)
  have hpos : 0 < 1 + p.charge t / q :=
    add_pos zero_lt_one (div_pos (p.charge_pos _) (by positivity))
  have hs := weighted_entropy (pow_pos hpos n) f (p.reference_pos hq X)
    (p.reference_charge hq i n)
  rw [description,log_pow] at hs
  have he : entropy (p.output t X) ≤ entropy (p.marked t X) := by
    rw [forget]
    exact entropy_push _ _
  have hl : log (1 + p.charge t / q) ≤ p.charge t / q := by
    linarith only [log_le_sub_one_of_pos hpos]
  dsimp only [f] at hs
  unfold information leading
  linarith only [hs,he,p.rows_cost i X,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

lemma source_upper (hq : 0 < q) (ht : 0 < t) (hn : 0 < n) (X : Source q n) :
    p.information t X / n ≤ entropy (p.skeleton t n) / n +
      (p.leading q t + t*noise p.d + p.charge t / q) := by
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm _ (n:ℝ)]
  exact p.info_upper hq ht X

lemma source_block (hq : 0 < q) (ht : 0 < t) (hn : 0 < n) (X : Source q n) :
    p.information t X / n ≤ p.block q t n := by
  unfold block
  apply le_csSup _ (Set.mem_range_self X)
  exact ⟨_,Set.forall_mem_range.mpr (p.source_upper hq ht hn)⟩

theorem capacity_upper (hq : 0 < q) (ht : 0 < t) :
    p.capacity q t ≤ p.leading q t - p.loss t + p.charge t / q := by
  have he : p.capacity q t - (p.leading q t + t*noise p.d + p.charge t / q) ≤
      p.alignmentRate t := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [sub_le_iff_le_add, ← Nat.cast_succ]
    apply (p.cap_block hq t n).trans
    apply csSup_le
    · exact ⟨_,random hq (n+1),rfl⟩
    exact Set.forall_mem_range.mpr (p.source_upper hq ht (Nat.succ_pos n))
  unfold loss
  linarith only [he]

end Parameter

end

end TruthMines.Results.MultiTrace
