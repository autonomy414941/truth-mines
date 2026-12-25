module

public import TruthMines.Results.ShortLaw.Trade

/-!
# Maximal matches give reusable intervals with free ports
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {w : Tape} {n i j k l : ℕ} {a : Sym} {I J : Span}

def shift (I J : Span) (i : ℕ) := J.lo + (i-I.lo)

structure Copy (w : Tape) (n : ℕ) (I J : Span) : Prop where
  src : 0 < I.lo ∧ I.lo < I.hi ∧ I.hi < n
  dst : 0 < J.lo ∧ J.lo < J.hi ∧ J.hi < n
  same : I.len = J.len
  letters : ∀ x, I.lo ≤ x → x < I.hi → w x = w (shift I J x)
  before : w (I.lo-1) ≠ w (J.lo-1)
  after : w I.hi ≠ w J.hi

theorem Copy.place (h : Copy w n I J) (hi : i ∈ I.pts) : shift I J i ∈ J.pts := by
  have he := h.same
  have := h.dst
  unfold Span.len at he
  rw [Span.mem] at *
  unfold shift; omega

theorem Copy.transfer (h : Copy w n I J) (hi : i ∈ I.pts) (hj : j ∈ I.pts)
    (hs : Step w n i a j) : Step w n (shift I J i) a (shift I J j) := by
  have hx := h.place hi
  have hy := h.place hj
  have hd := h.dst
  simp only [Span.mem] at hi hj hx hy
  rcases hs.describe with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · rw [h.letters i hi.1 (by omega),show shift I J (i+1) = shift I J i + 1 by unfold shift; omega]
    exact .fwd _ (by omega)
  rw [h.letters j hj.1 (by omega),show shift I J (j+1) = shift I J j + 1 by unfold shift; omega]
  exact .rev _ (by omega)

theorem Copy.exit (hw : Reduced w n) (h : Copy w n I J) (hi : i ∈ I.pts)
    (hj : j ∉ I.pts) (hs : Step w n i a j) :
    shift I J i ∈ J.endset ∧ ∀ x, ¬Step w n (shift I J i) a x := by
  have h1 := h.src
  have h2 := h.dst
  have h3 := h.same
  unfold Span.len at h3
  simp only [Span.mem] at hi hj
  rcases hs.describe with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · have hh : i = I.hi := by omega
    rw [show shift I J i = J.hi by unfold shift; omega,hh]
    refine ⟨by simp [Span.endset],fun x hx => ?_⟩
    rcases hx.describe with ⟨_,ha,_⟩|⟨_,ha,he⟩
    · exact h.after ha
    have hg := hw (I.hi-1) (by omega)
    rw [Nat.sub_add_cancel (by omega), h.letters (I.hi-1) (by omega) (by omega),
      show shift I J (I.hi-1) = x by unfold shift; omega] at hg
    exact hg ha
  have hh : j+1 = I.lo := by omega
  rw [show shift I J (j+1) = J.lo by unfold shift; omega]
  refine ⟨by simp [Span.endset],fun x hx => ?_⟩
  rcases hx.describe with ⟨_,ha,_⟩|⟨_,ha,he⟩
  · have hg := hw j (by omega)
    rw [h.letters (j+1) hh.ge (by omega),
      show shift I J (j+1) = J.lo by unfold shift; omega] at hg
    exact hg ha.symm
  exact h.before (by rw [show I.lo-1=j by omega,show J.lo-1=x by omega,bar_inj.mp ha])

def UniqueEnds (B : Finset Span) :=
  ∀ ⦃I⦄, I ∈ B → ∀ ⦃J⦄, J ∈ B → ∀ ⦃i⦄, i ∈ I.endset → i ∈ J.endset → I = J

theorem supply_of_copies {B : Finset Span} {u : Span → Span} {d r : ℕ}
    (hw : Reduced w n) (hc : ∀ I ∈ B, Copy w n I (u I))
    (hu : ∀ I ∈ B, d ≤ (u I).lo ∧ (u I).hi < d+r)
    (he : ∀ I ∈ B, ∀ J ∈ B, ∀ i ∈ (u I).endset, i ∈ (u J).endset → I = J) :
    Supply w n B r := by
  refine ⟨fun I i => shift I (u I) i - d,?_,?_⟩
  · intro I hI i hi
    have := Span.mem.mp ((hc I hI).place hi)
    have := hu I hI
    dsimp only
    omega
  intro I hI J hJ i hi k hk eq a j l hs ht
  dsimp only at eq ⊢
  have f := hc I hI
  have g := hc J hJ
  have h1 := hu I hI
  have h2 := hu J hJ
  have h3 := Span.mem.mp (f.place hi)
  have h4 := Span.mem.mp (g.place hk)
  have hx : shift I (u I) i = shift J (u J) k := by omega
  by_cases hj : j ∈ I.pts <;> by_cases hl : l ∈ J.pts
  · have hf := f.transfer hi hj hs
    rw [hx] at hf
    exact .inr ⟨hj,hl,congrArg (· - d) (Step.unique hw hf (g.transfer hk hl ht))⟩
  · have hf := f.transfer hi hj hs
    rw [hx] at hf
    exact ((g.exit hw hk hl ht).2 _ hf).elim
  · have hf := g.transfer hk hl ht
    rw [← hx] at hf
    exact ((f.exit hw hi hj hs).2 _ hf).elim
  have hg := (g.exit hw hk hl ht).1
  rw [← hx] at hg
  have hIJ := he I hI J hJ _ (f.exit hw hi hj hs).1 hg
  subst J
  unfold shift at hx
  simp only [Span.mem] at hi hk
  have : i = k := by omega
  subst k
  exact .inl (Step.unique hw hs ht)

end TruthMines.Results.ShortLaw
