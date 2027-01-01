module

public import TruthMines.Results.MultiTrace.Score

/-!
# The converse via a scored law on aligned reads
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def leading (q t : ℕ) := (1-p.d^t)*log q

lemma rows_cost (i : Fin t) (X : Source q n) :
    -(n:ℝ)*t*noise p.d ≤ X.dist.E (fun x => entropy ((Parameter.given p) t x)) +
      ((Parameter.marked p) t X).E (fun z => t * energy p.d (z.2 i)) := by
  let f (y : Views t (Fin q)) := t * energy p.d (y i)
  have he : ((Parameter.marked p) t X).E (fun z => t * energy p.d (z.2 i)) =
      ((Parameter.output p) t X).E f := ((Parameter.output_eval p) t X f).symm
  rw [he,output,Experiment.bind_eval,← Experiment.add,
    ← X.dist.const (-(n:ℝ)*t*noise p.d)]
  apply X.dist.mono_mass
  intro x hx
  have hh := (Parameter.given_lower p) i x
  rw [X.size x hx] at hh
  exact hh

lemma info_upper (hq : 0 < q) (ht : 0 < t) (X : Source q n) :
    (Parameter.information p) t X ≤ entropy ((Parameter.skeleton p) t n) +
      n * ((Parameter.leading p) q t + t*noise p.d + (Parameter.charge p) t / q) := by
  let i : Fin t := ⟨0,ht⟩
  let f (z : Skeleton t × Views t (Fin q)) := t * energy p.d (z.2 i)
  have hpos : 0 < 1 + (Parameter.charge p) t / q :=
    add_pos zero_lt_one (div_pos ((Parameter.charge_pos p) _) (by positivity))
  have hs := weighted_entropy (pow_pos hpos n) f ((Parameter.reference_pos p) hq X)
    ((Parameter.reference_charge p) hq i n)
  rw [description,log_pow] at hs
  have he : entropy ((Parameter.output p) t X) ≤ entropy ((Parameter.marked p) t X) := by
    rw [forget]
    exact entropy_push _ _
  have hl : log (1 + (Parameter.charge p) t / q) ≤ (Parameter.charge p) t / q := by
    linarith only [log_le_sub_one_of_pos hpos]
  dsimp only [f] at hs
  unfold information leading
  linarith only [hs,he,(Parameter.rows_cost p) i X,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

lemma source_upper (hq : 0 < q) (ht : 0 < t) (hn : 0 < n) (X : Source q n) :
    (Parameter.information p) t X / n ≤ entropy ((Parameter.skeleton p) t n) / n +
      ((Parameter.leading p) q t + t*noise p.d + (Parameter.charge p) t / q) := by
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm _ (n:ℝ)]
  exact (Parameter.info_upper p) hq ht X

lemma source_block (hq : 0 < q) (ht : 0 < t) (hn : 0 < n) (X : Source q n) :
    (Parameter.information p) t X / n ≤ (Parameter.block p) q t n := by
  unfold block
  apply le_csSup _ (Set.mem_range_self X)
  exact ⟨_,Set.forall_mem_range.mpr ((Parameter.source_upper p) hq ht hn)⟩

theorem capacity_upper (hq : 0 < q) (ht : 0 < t) :
    (Parameter.capacity p) q t ≤ (Parameter.leading p) q t - (Parameter.loss p) t + (Parameter.charge p) t / q := by
  have he : (Parameter.capacity p) q t - ((Parameter.leading p) q t + t*noise p.d + (Parameter.charge p) t / q) ≤
      (Parameter.alignmentRate p) t := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [sub_le_iff_le_add, ← Nat.cast_succ]
    apply ((Parameter.cap_block p) hq t n).trans
    apply csSup_le
    · exact ⟨_,random hq (n+1),rfl⟩
    exact Set.forall_mem_range.mpr ((Parameter.source_upper p) hq ht (Nat.succ_pos n))
  unfold loss
  linarith only [he]

end Parameter

end

end TruthMines.Results.MultiTrace
