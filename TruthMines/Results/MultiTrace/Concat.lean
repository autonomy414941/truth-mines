module

public import TruthMines.Results.MultiTrace.Fuse
public import TruthMines.Results.MultiTrace.Covers

/-!
# Entropy across a hidden boundary
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α : Type} {t m n : ℕ}

lemma covers_fair [Fintype α] (h : 0 < Fintype.card α) (a : α) :
    Covers (fair α h) a (log (Fintype.card α)) := by
  rw [Covers,fair_mass,exp_neg,exp_log (by positivity)]

lemma split_shape (w v : Frames t) :
    ((before (widths w)) '' fuse (shape w) (shape v),
      (after (widths w)) '' fuse (shape w) (shape v)) = (shape w,shape v) := by
  have he {u : Views t ℕ} (h : u ∈ shape w) : ∀ i, widths w i = (u i).length := by
    obtain ⟨x,hx,rfl⟩ := h
    exact widths_eq _ _ hx
  congr 1
  · ext y
    constructor
    · rintro ⟨_,⟨u,hu,z,_,rfl⟩,rfl⟩
      rwa [before_join (he hu)]
    intro hy
    obtain ⟨z,hz⟩ := shape_nonempty v
    exact ⟨_,⟨y,hy,z,hz,rfl⟩,before_join (he hy)⟩
  ext y
  constructor
  · rintro ⟨_,⟨u,hu,z,hz,rfl⟩,rfl⟩
    rwa [after_join (he hu)]
  intro hy
  obtain ⟨u,hu⟩ := shape_nonempty w
  exact ⟨_,⟨u,hu,y,hy,rfl⟩,after_join (he hu)⟩

def guessSplit (m : ℕ) (s : Skeleton t) :=
  push (fair (Fin t → Fin (m+1)) (by simp))
    (fun l => (before (fun i => (l i).val) '' s, after (fun i => (l i).val) '' s))

lemma split_cost (w v : Frames t) (hw : w.length = m) :
    Covers (guessSplit m (fuse (shape w) (shape v))) (shape w,shape v)
      (t * log ((m:ℝ)+1)) := by
  let l (i : Fin t) : Fin (m+1) := ⟨widths w i, Nat.lt_succ_iff.mpr ((widths_le w i).trans hw.le)⟩
  rw [show (t:ℝ)*log ((m:ℝ)+1) = log (Fintype.card (Fin t → Fin (m+1))) by
    simp [log_pow]]
  generalize hs : fuse (shape w) (shape v) = s
  have he := split_shape w v
  rw [hs] at he
  rw [← he]
  exact Covers.map (fun k : Fin t → Fin (m+1) =>
    (before (fun i => (k i).val) '' s, after (fun i => (k i).val) '' s))
    (covers_fair (by simp) l)

namespace Parameter

variable (p : Parameter)

lemma concat_entropy (t m n : ℕ) : entropy ((Parameter.skeleton p) t (m+n)) =
    entropy (push (joint ((Parameter.skeleton p) t m) ((Parameter.skeleton p) t n)) (fun z => fuse z.1 z.2)) := by
  apply entropy_formula
  intro f
  simp only [skeleton,eval_push,eval_joint,masks,sample_split,shape_append]

lemma concat_upper (t m n : ℕ) :
    entropy ((Parameter.skeleton p) t (m+n)) ≤ entropy ((Parameter.skeleton p) t m) + entropy ((Parameter.skeleton p) t n) := by
  rw [concat_entropy,← entropy_joint]
  exact entropy_push _ _

lemma concat_lower (t m n : ℕ) :
    entropy ((Parameter.skeleton p) t m) + entropy ((Parameter.skeleton p) t n) ≤
      entropy ((Parameter.skeleton p) t (m+n)) + t * log ((m:ℝ)+1) := by
  let P := joint ((Parameter.skeleton p) t m) ((Parameter.skeleton p) t n)
  let f (z : Skeleton t × Skeleton t) := fuse z.1 z.2
  have hc (z : Skeleton t × Skeleton t) (hz : 0 < P.mass z) :
      Covers (guessSplit m (f z)) z (t * log ((m:ℝ)+1)) := by
    obtain ⟨s,r⟩ := z
    obtain ⟨hs,hr⟩ := from_joint hz
    obtain ⟨w,hw,rfl⟩ := from_push hs
    obtain ⟨v,_,rfl⟩ := from_push hr
    exact split_cost w v (sample_len hw)
  rw [concat_entropy,← entropy_joint]
  apply (entropy_guess P f (guessSplit m) (fun z hz => (hc z hz).pos)).trans
  apply add_le_add le_rfl
  rw [← P.const (t * log ((m:ℝ)+1))]
  exact P.mono_mass fun z hz => (hc z hz).cost

end Parameter

end

end TruthMines.Results.MultiTrace
