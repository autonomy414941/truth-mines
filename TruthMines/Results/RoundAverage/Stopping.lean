module

public import TruthMines.Results.RoundAverage.Skip

/-!
# Stopping at a detected window preserves the deletion law on the remainder
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open scoped Classical

variable (D : Bits → Prop)

/-- Consume output symbols up to the first prefix satisfying D.
If the scan never finishes, the suffix is empty. -/
def listen (u : Bits) : Bits → Bits
  | [] => []
  | a::y => if D u then a::y else listen (u++[a]) y

def unseen (p : Parameter) (u : Bits) : Bits → Experiment Bits
  | [] => .point []
  | a::x => if D u then .point (a::x) else
      (toss p).bind fun b => unseen p (if b then u++[a] else u) x

lemma listen_done (h : D u) (y : Bits) : listen D u y = y := by
  cases y <;> simp [listen,h]

lemma listen_at (h : ∀ j ≤ y.length, D (u ++ y.take j) ↔ i ≤ j) :
    listen D u y = y.drop i := by
  induction y generalizing u i with
  | nil => simp [listen]
  | cons a y ih =>
    have hh : D u ↔ i ≤ 0 := by simpa using h 0 (by simp)
    cases i with
    | zero => rw [listen_done D (hh.mpr le_rfl),List.drop_zero]
    | succ i =>
      rw [listen,ite_eq_right (mt hh.mp (by omega)),List.drop_succ_cons]
      apply ih
      intro j hj
      simpa using h (j+1) (by simpa)

lemma unseen_suffix (h : 0 < (unseen D p u x).mass w) : w <:+ x := by
  induction x generalizing u with
  | nil =>
    rw [unseen] at h
    rw [point_eq h]
  | cons a x ih =>
    rw [unseen] at h
    split at h
    · rw [point_eq h]
    obtain ⟨_,_,hb⟩ := from_bind h
    exact (ih hb).trans (List.suffix_cons _ _)

lemma unseen_read (p : Parameter) (u x : Bits) (f : Test) :
    ((unseen D p u x).bind (trace p)).E f = (trace p x).E (fun y => f (listen D u y)) := by
  induction x generalizing u with
  | nil => simp [unseen,Experiment.bind_eval,listen,trace_empty]
  | cons a x ih =>
    rw [unseen]
    split
    next h => simp [Experiment.bind_eval,listen_done D h]
    next h =>
      rw [Experiment.bind_eval,Experiment.bind_eval,coin_mean,trace_cons]
      simp only [Bool.false_eq_true,ite_false,ite_true,listen,h]
      rw [← Experiment.bind_eval,← Experiment.bind_eval,ih,ih]

namespace MarkerStop

variable (b : Marker p)

def done (k : ℕ) (w y : Bits) :=
  ∃ i, i+2*(k*b.C) ≤ y.length ∧ b.passes k w (y.drop i)

lemma fit_iff (hi : i+k*b.C ≤ y.length) :
    b.passes k w ((y++u).drop i) ↔ b.passes k w (y.drop i) := by
  have hh : b.fits k (y.drop i) := by
    intro j hj
    rw [List.length_drop]
    exact (b.end_le hj).trans (by omega)
  unfold Marker.passes
  rw [List.drop_append_of_le_length (by omega : i ≤ y.length),b.extend_read hh]

lemma done_take (h : b.passes k w (y.drop (b.first k w y))) (hj : j ≤ y.length) :
    done b k w (y.take j) ↔ b.first k w y + 2*(k*b.C) ≤ j := by
  have ht (i : ℕ) (hi : i+2*(k*b.C) ≤ j) :
      b.passes k w (y.drop i) ↔ b.passes k w ((y.take j).drop i) := by
    have hu := fit_iff (w := w) (u := y.drop j) b
      (show i+k*b.C ≤ (y.take j).length by rw [List.length_take_of_le hj]; omega)
    rwa [List.take_append_drop] at hu
  rw [done,List.length_take_of_le hj]
  constructor
  · rintro ⟨i,hi,hp⟩
    exact (Nat.add_le_add_right (b.first_pass ((ht i hi).mpr hp)).1 _).trans hi
  exact fun hi => ⟨_,hi,(ht _ hi).mp h⟩

lemma observed (h : b.locked k w y) (u : Bits) :
    listen (done b k w) [] (y++u) = u.drop (b.offset k w y) := by
  obtain ⟨i,hi,hf,hp⟩ := h.1
  have hh : b.passes k w ((y++u).drop i) := by
    unfold Marker.passes
    rw [List.drop_append_of_le_length hi,b.extend_read hf]
    exact hp
  have he := listen_at (done b k w) (u := []) (y := y++u)
    (fun _ hj => by rw [List.nil_append]; exact done_take b (b.first_pass hh).2 hj)
  rw [he]
  simpa using b.observe h u 0

end MarkerStop

end

end TruthMines.Results.RoundAverage
