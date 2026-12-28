module

public import TruthMines.Results.SphericalPoints.Box
public import TruthMines.Results.SphericalPoints.Lifts

/-!
# One reduced chart per orbit
-/

@[expose] public section

noncomputable section

namespace SphericalPoints

variable {s : Signature} {e : Equation} {x : Slot → ℤ}

def equivalence (s : Signature) (e : Equation) : Setoid (Small s e) where
  r f g := ∃ M : Frame, f.val.move M = g.val
  iseqv := by
    constructor
    · exact fun f => ⟨Frame.base,f.val.move_base⟩
    · rintro f g ⟨M,hM⟩
      exact ⟨M.inv,by rw [← hM, Chart.move_mul, Frame.mul_inv, Chart.move_base]⟩
    · rintro f g h ⟨M,hM⟩ ⟨N,hN⟩
      exact ⟨M.mul N,by rw [← Chart.move_mul, hM, hN]⟩

def Orbit (s : Signature) (e : Equation) := Quotient (equivalence s e)

namespace Orbit

def rep (a : Orbit s e) : Small s e := Quotient.out a

def proj (g : Small s e) : Orbit s e := Quotient.mk (equivalence s e) g

@[simp] lemma proj_rep (a : Orbit s e) : proj a.rep = a := Quotient.out_eq _

lemma eq {a b : Orbit s e} {M : Frame} (h : a.rep.val.move M = b.rep.val) :
    a = b := by
  have he : proj a.rep = proj b.rep := Quotient.sound (s := equivalence s e) ⟨M,h⟩
  simpa using he

instance : Fintype (Orbit s e) :=
  Fintype.ofInjective rep (Function.LeftInverse.injective proj_rep)

lemma card_le (s : Signature) (e : Equation) :
    Fintype.card (Orbit s e) ≤ e.charge^Small.countExp s :=
  (Fintype.card_le_of_injective rep (Function.LeftInverse.injective proj_rep)).trans
    (Small.card_le _ _)

def Represents (a : Orbit s e) (x : Slot → ℤ) := ∃ u, Lift a.rep.val u x

theorem exists_rep (hp : Primitive s e x) (hx : ∀ i, x i ≠ 0) (he : Relation s e.A x) :
    ∃ a : Orbit s e, a.Represents x := by
  obtain ⟨f,_,hf⟩ := hp.chart hx he
  obtain ⟨M,g,hM⟩ := f.toSmall
  have hs : (equivalence s e).r g (proj g).rep :=
    Quotient.exact (proj_rep (proj g)).symm
  obtain ⟨N,hN⟩ := hs
  have ht := hf.lift.move M
  rw [hM] at ht
  have hu := ht.move N
  rw [hN] at hu
  exact ⟨proj g,_,hu⟩

theorem unique {a b : Orbit s e} (ha : a.Represents x) (hb : b.Represents x)
    (hp : Primitive s e x) (hn : x .a ≠ 0) : a = b := by
  obtain ⟨_,hu⟩ := ha
  obtain ⟨_,hv⟩ := hb
  obtain ⟨_,he,_⟩ := hu.transport hv hp hn
  exact eq he

end Orbit

end SphericalPoints
