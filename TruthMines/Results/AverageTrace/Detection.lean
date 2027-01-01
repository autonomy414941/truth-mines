module

public import TruthMines.Results.AverageTrace.Marker

/-!
# Detecting a random marker against an arbitrary unrelated word
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

namespace Marker

variable {p : Parameter} (b : Marker p) {k : ℕ}

lemma source_split (m n : ℕ) (f : Test) :
    (source (m+n)).E f = (source m).E fun x => (source n).E fun y => f (x ++ y) :=
  sample_split _ _ _ _

lemma fake_mgf (k : ℕ) (y : Bits) :
    ∃ a : ℝ, a ≤ b.low*k ∧ mgf (source (k*b.C)) (fun x => b.score k x y) a k := by
  induction k with
  | zero =>
    refine ⟨0,by simp,mgf_zero _ fun _ _ => ?_⟩
    simp [score]
  | succ k ih =>
    obtain ⟨a,ha,hm⟩ := ih
    let z := slice (b.position k) b.w y
    refine ⟨a+(source b.C).E (fun x => b.compareChunk x z),?_,?_⟩
    · rw [Nat.cast_succ,mul_add,mul_one]
      exact add_le_add ha (b.fake_chunk z)
    refine mgf_split ?_ hm (mgf_one _ (fun x => abs_cos_le_one _))
    intro H
    rw [Nat.succ_mul,source_split]
    apply econgr
    intro x hx
    apply econgr
    intro v hv
    rw [b.next_chunk (source_len hx) (source_len hv)]

def scoreError (k : ℕ) := exp (-(b.margin^2)*k/8)

/-- Even the reference read can be adversarial, if it is independent of
the source marker. -/
lemma false_positive (k : ℕ) (y : Bits) :
    prob (source (k*b.C)) (fun x => b.passes k x y) ≤ b.scoreError k := by
  obtain ⟨a,ha,hm⟩ := b.fake_mgf k y
  refine (prob_mono ?_).trans (hm.upper b.margin_pos.le b.margin_le le_rfl)
  intro x _ h
  unfold passes at h
  rw [add_mul] at h
  exact (add_le_add_left ha _).trans h

/-- Each reference window fits completely inside the retained part of the
corresponding source chunk. -/
def inside (k : ℕ) (u : List Bool) :=
  ∀ i < k, (u.take (i*b.C)).count true ≤ b.position i ∧
    b.position i + b.w ≤ (u.take ((i+1)*b.C)).count true

lemma final_count {u : List Bool} (h : b.inside k u) :
    ∀ i < k, b.position i + b.w ≤ u.count true :=
  fun i hi => (h i hi).2.trans (List.Sublist.count_le _ (List.take_sublist _ _))

lemma inside_take {u : List Bool} (h : b.inside (k+1) u) : b.inside k (u.take (k*b.C)) := by
  intro i hi
  simp only [List.take_take,Nat.min_eq_left (Nat.mul_le_mul_right b.C hi),
    Nat.min_eq_left (Nat.mul_le_mul_right b.C hi.le)]
  exact h i (by omega)

lemma true_mgf {u : List Bool} (hu : u.length = k*b.C) (h : b.inside k u) :
    mgf (source (k*b.C)) (fun x => b.score k x (selectBits u x)) (b.high*k) k := by
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    exact mgf_zero _ (by intros; simp [score])
  | succ k ih =>
    let v := u.take (k*b.C)
    let w := u.drop (k*b.C)
    rw [Nat.succ_mul] at hu
    have hv : v.length = k*b.C := by simp [v,hu]
    have hw : w.length = b.C := by simp [w,hu]
    have he : v ++ w = u := List.take_append_drop _ _
    have hi : b.inside k v := b.inside_take h
    have hpos : v.count true ≤ b.position k := (h k (by omega)).1
    let j := b.position k - v.count true
    have hj : j+b.w ≤ w.count true := by
      have hh := b.final_count h k (by omega)
      rw [← he,List.count_append] at hh
      unfold j
      omega
    let F : Test := fun x => b.compareChunk x (slice j b.w (selectBits w x))
    have hF : mgf (source b.C) F b.high 1 := by
      rw [← b.true_chunk hw hj]
      exact mgf_one _ fun _ => abs_cos_le_one _
    rw [Nat.cast_succ,mul_add,mul_one]
    refine mgf_split ?_ (ih hv hi) hF
    intro H
    rw [Nat.succ_mul,source_split]
    apply econgr
    intro x hx
    apply econgr
    intro y hy
    have hx' := source_len hx
    have hlen := hv.trans hx'.symm
    rw [← he, select_append hlen, b.next_chunk hx' (source_len hy),
      b.extend_read (by rw [select_length hlen]; exact b.final_count hi),
      slice_second (by rw [select_length hlen]; exact hpos),select_length hlen]

lemma missed_marker {u : List Bool} (hu : u.length = k*b.C) (h : b.inside k u) :
    prob (source (k*b.C)) (fun x => ¬ b.passes k x (selectBits u x)) ≤ b.scoreError k := by
  refine (prob_mono ?_).trans
    ((b.true_mgf hu h).neg.upper b.margin_pos.le b.margin_le le_rfl)
  intro x _ hn
  unfold passes margin at hn
  unfold margin
  linarith

end Marker

end

end TruthMines.Results.AverageTrace
