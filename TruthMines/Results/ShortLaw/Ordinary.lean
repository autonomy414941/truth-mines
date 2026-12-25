module

public import TruthMines.Results.ShortLaw.Germs

/-!
# Ordinary vertices retain both old ports
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n i j x k q z l t : ℕ} {I J : Span} {w : Tape} {A : Finset Span} {a : Sym}

namespace Wheels
variable (D : Wheels w n P A)

def RootExit (x : ℕ) (a : Sym) (y : Pin) :=
  (∃ t, Step w n x a t ∧ y = D.v t) ∨
    ((∀ t, ¬Step w n x a t) ∧ y = Pin.tree x [a])

theorem root_forward (hw : Reduced w n) (h : I ∈ A) (hi : I.lo ≤ i) (hj : i < I.hi)
    (hx : x ∈ I.pts) (he : ph I (D.q I) i = ph I (D.q I) x) :
    D.RootExit x (w i) (D.v (i+1)) := by
  have H := D.fits h
  have F := D.good h
  obtain ⟨hl,hr⟩ := Span.mem.mp hx
  by_cases hb : x < I.hi
  · have hh := phase_label H F.2.2.1 hi hj hl hb he
    rw [hh]
    exact .inl ⟨x+1,.fwd _ (hb.trans_le F.1),D.same h (by simp; omega)
      (by simp; omega) ((D.step_mod h hi hl).mp he)⟩
  have ht := H.pos
  have hu := H.long
  have hh := H.right
  have hq := H.left
  have hv := F.1
  have hx' : x = I.hi := by omega
  subst x
  change ph I (D.q I) i = I.len % D.q I at he
  have hd := D.right_letter h hi hj (t := 0) ht he
  right
  refine ⟨?_,?_⟩
  · intro j hs
    rcases hs.describe with ⟨hn,ha,-⟩|⟨hn,ha,hk⟩
    · exact F.right hn (hd.symm.trans ha)
    have hg := F.2.2.1 (j-P) (by omega) (by omega)
    rw [show j-P+P = j by omega] at hg
    exact hw (j-P) (by omega) (by
      rw [show j-P+1=I.hi-P by omega,hg]
      exact hd.symm.trans ha)
  have h1 := H.step hi
  rw [D.to_right h (by simp; omega : i+1 ∈ I.pts) (t := 1) ht (by omega),hd]
  rfl

theorem root_reverse (hw : Reduced w n) (h : I ∈ A) (hi : I.lo ≤ i) (hj : i < I.hi)
    (hx : x ∈ I.pts) (he : ph I (D.q I) (i+1) = ph I (D.q I) x) :
    D.RootExit x (bar (w i)) (D.v i) := by
  have H := D.fits h
  have F := D.good h
  obtain ⟨hl,hr⟩ := Span.mem.mp hx
  by_cases hb : I.lo < x
  · have hg := (D.step_mod h hi (by omega : I.lo ≤ x-1)).mpr
      (by rw [Nat.sub_add_cancel (by omega)]; exact he)
    have hh := phase_label H F.2.2.1 hi hj (by omega : I.lo ≤ x-1) (by omega) hg
    rw [hh]
    refine .inl ⟨x-1,?_,D.same h (by simp; omega) (by simp; omega) hg⟩
    have := F.1
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ x)] using
      Step.rev (w := w) (x-1) (by omega : x-1 < n)
  have ht := H.pos
  have hu := H.long
  have hv := F.1
  have hx' : x = I.lo := by omega
  subst x
  rw [show ph I (D.q I) I.lo = 0 by simp [ph]] at he
  have h1 := H.step hi
  have hd := D.left_letter h hi hj (t := 0) ht (by omega)
  right
  refine ⟨?_,?_⟩
  · intro j hs
    rcases hs.describe with ⟨hn,ha,-⟩|⟨hn,ha,hk⟩
    · have hq := bar_inj.mp (show bar (w i) = bar (w (I.lo+P-1)) from hd)
      have hp := F.2.2.1 I.lo le_rfl (by omega)
      exact hw (I.lo+P-1) (by omega) (by rw [Nat.sub_add_cancel (by omega),← hp,← hq,ha])
    have hg : w (I.lo+P-1) = w j := bar_inj.mp (hd.symm.trans ha)
    exact F.left (by omega) (by rw [hg,show I.lo-1=j by omega])
  rw [D.to_left h (by simp; omega : i ∈ I.pts) (t := 1) ht (by omega),hd]
  rfl

theorem root_exit (hw : Reduced w n) (hs : Step w n i a j) (hv : D.v i = root x) :
    D.RootExit x a (D.v j) := by
  by_cases h : i ∈ bulk A
  · obtain ⟨I,hI,hi⟩ := mem_biUnion.mp h
    obtain ⟨hx,he⟩ := D.fixed hI hi hv
    by_cases hix : i = x
    · subst x; exact .inl ⟨_,hs,rfl⟩
    have H := D.fits hI
    rw [Span.mem] at hi
    have h1 : I.lo < i := by
      by_contra hb
      rw [D.agree hI (Span.mem.mpr hi),H.start w hi.1 (by omega)] at hv
      exact hix (Pin.tree.inj hv).1
    have h2 : i < I.hi := by
      by_contra hb
      rw [D.agree hI (Span.mem.mpr hi),H.finish w hi.2 (by omega)] at hv
      exact hix (Pin.tree.inj hv).1
    rcases hs.describe with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
    · exact D.root_forward hw hI hi.1 h2 hx he
    exact D.root_reverse hw hI (by omega) (by omega) hx he
  rw [D.clean h] at hv
  rw [← (Pin.tree.inj hv).1]
  exact .inl ⟨_,hs,rfl⟩

theorem valid_root (hw : Reduced w n) (hs : Step w n i a j) (ht : Step w n k a l)
    (hv : D.v i = root x) (hu : D.v k = root x) : D.v j = D.v l := by
  rcases D.root_exit hw hs hv with ⟨u,h1,h2⟩|⟨h1,h2⟩ <;>
    rcases D.root_exit hw ht hu with ⟨v,h3,h4⟩|⟨h3,h4⟩
  · rw [h2,h4,h1.unique hw h3]
  · exact (h3 u h1).elim
  · exact (h1 v h3).elim
  · rw [h2,h4]
end Wheels

end TruthMines.Results.ShortLaw
