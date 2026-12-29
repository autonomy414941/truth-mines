module

public import TruthMines.Results.SphericalPoints.Bezout

/-!
# Bézout identities on the two affine charts
-/

@[expose] public section

noncomputable section

namespace SphericalPoints

def quarter : Frame := ⟨(0,1),(-1,0), by simp [det]⟩

namespace Small

variable {s : Signature} {e : Equation}

def family (s : Signature) := Σ E : Equation, Small s E

lemma bound_move (s : Signature) (M : Frame) :
    ∃ k : ℕ, ∀ {e : Equation} (f : Small s e), BoundedBezout (f.val.move M) k := by
  let E (t : family s) := t.1
  let g (t : family s) : Chart s (E t) := t.2.val.move M
  let w := budget E
  let c (a : ℤ) : w.ints := ⟨_,w.const_int a⟩
  have hh (i : Slot) (j : ℕ) :
      (fun t : family s => (t.2.val.G i).coeff j) ∈ w.ints :=
    ⟨boxExp s,fun t => t.2.property i j⟩
  have h (i : Slot) (j : ℕ) :
      (fun t : family s => ((g t).G i).coeff j) ∈ w.ints :=
    pack_slice w.ints (s.n i) (fun t => t.2.val.G i) (hh i)
      (fun t => t.2.val.degree i) (c M.u.1,c M.u.2) (c M.v.1,c M.v.2) j
  obtain ⟨k,hk⟩ := bounded_bezout E g h
  exact ⟨k,fun {e} f => hk ⟨e,f⟩⟩

theorem bound_both (s : Signature) :
    ∃ k : ℕ, ∀ {e : Equation} (f : Small s e), BoundedBezout f.val k ∧
      BoundedBezout (f.val.move quarter) k := by
  obtain ⟨k,hk⟩ := bound_move s Frame.base
  obtain ⟨j,hj⟩ := bound_move s quarter
  refine ⟨max k j,fun {e} f => ?_⟩
  have h := hk f
  rw [Chart.move_base] at h
  exact ⟨h.mono (le_max_left _ _), (hj f).mono (le_max_right _ _)⟩

def resExp (s : Signature) := (bound_both s).choose

lemma bounds (f : Small s e) : BoundedBezout f.val (resExp s) ∧
    BoundedBezout (f.val.move quarter) (resExp s) :=
  (bound_both s).choose_spec f

end Small

end SphericalPoints
