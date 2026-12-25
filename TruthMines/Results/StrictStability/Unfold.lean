module

public import TruthMines.Results.StrictStability.Faults

/-!
Recognition of foldable intervals. The parity of the first hit in a
six-bit window supplies a local phase. Cleanliness propagates that phase
one letter at a time.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def phase (w : Word) : Bool :=
  hit w 0 || (!hit w 1 && (hit w 2 || (!hit w 3 && hit w 4)))

private theorem phase_check : ∀ a b c d e f g h i : Bool,
    fault [a,b,c,d,e,f,g,h,i] = false →
    phase [b,c,d,e,f,g,h,i] = !phase [a,b,c,d,e,f,g,h,i] ∧
    (phase [a,b,c,d,e,f,g,h,i] = false → c = !a) := by
  decide +kernel

theorem Clean.step {a b c : Bool} {w : Word} (h : Clean (a::b::c::w)) (hw : 6 ≤ w.length) :
    phase (b::c::w) = !phase (a::b::c::w) ∧ (phase (a::b::c::w) = false → c = !a) := by
  have hh := h.test (by simp; omega)
  match w with
  | d::e::f::g::i::j::w => exact phase_check a b c d e f g i j hh
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at hw

theorem Clean.four {a b c d e : Bool} {w : Word} (h : Clean (a::b::c::d::e::w))
    (hw : 8 ≤ w.length) (hp : phase (a::b::c::d::e::w) = false) :
    c = !a ∧ e = a ∧ phase (e::w) = false := by
  have h₁ := h.step (by simp; omega)
  have h₂ := h.tail.step (by simp; omega)
  have h₃ := h.tail.tail.step (by omega)
  have hh : phase (c::d::e::w) = false := by rw [h₂.1,h₁.1,hp]; rfl
  refine ⟨h₁.2 hp,?_,?_⟩
  · rw [h₃.2 hh,h₁.2 hp,Bool.not_not]
  · obtain _|⟨f,w⟩ := w
    · simp at hw
    have h₄ := h.tail.tail.tail.step (by simp at hw; omega)
    rw [h₄.1,h₃.1,hh]; rfl

theorem Clean.aligned (w : Word) (h : Clean (false::w)) (hp : phase (false::w) = false) :
    ∃ v t : Word, false::w = pad false v ++ t ∧ Even v.length ∧ t.length ≤ 12 := by
  by_cases hw : w.length < 12
  · exact ⟨[],false::w,rfl,by simp,by simp; omega⟩
  match w with
  | a::b::c::d::t =>
    have ht : 8 ≤ t.length := by simp at hw; omega
    obtain ⟨hb,hd,hq⟩ := h.four ht hp
    subst b d
    obtain ⟨v,u,he,hv,hu⟩ := h.tail.tail.tail.tail.aligned t hq
    refine ⟨a::c::v,u,?_,?_,hu⟩
    · change false::a::true::c::false::t = false::a::true::c::(pad false v ++ u)
      rw [he]
    · simpa [Nat.even_add_one] using hv
  | [] | [_] | [_,_] | [_,_,_] => simp at hw
termination_by w.length

theorem Clean.withPhase {a : Bool} {w : Word} (h : Clean (a::w)) (hp : phase (a::w) = false) :
    ∃ p v t : Word, a::w = p ++ pad false v ++ t ∧
      p.length ≤ 2 ∧ Even v.length ∧ t.length ≤ 12 := by
  cases a with
  | false =>
    obtain ⟨v,t,he,hv,ht⟩ := h.aligned _ hp
    exact ⟨[],v,t,he,by decide,hv,ht⟩
  | true =>
    by_cases hw : w.length < 12
    · exact ⟨[],[],true::w,rfl,by decide,by simp,by simp; omega⟩
    match w with
    | b::c::d::e::w =>
      obtain ⟨hc,_,_⟩ := h.four (by simp at hw; omega) hp
      have hh := h.step (by simp at hw ⊢; omega)
      have hi := h.tail.step (by simp at hw ⊢; omega)
      have hj : phase (c::d::e::w) = false := by rw [hi.1,hh.1,hp]; rfl
      subst c
      obtain ⟨v,t,he,hv,ht⟩ := h.tail.tail.aligned _ hj
      exact ⟨[true,b],v,t,congrArg (fun u => true::b::u) he,by simp,hv,ht⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hw

private theorem skipped : ∀ (a b x y z k : Bool),
    conflict [a,b,x,y] = true → fault [a,k,b,!k,x,k,y,!k,z] = true := by
  decide +kernel

theorem Clean.parent (k : Bool) (v : Word) (h : Clean (pad k v)) : closePairs v = 0 := by
  induction v generalizing k with
  | nil => rfl
  | cons a v ih =>
    rw [closePairs,tally_zero]
    refine ⟨?_,ih (!k) h.tail.tail⟩
    intro hv
    match v with
    | b::x::y::z::t =>
      have hh := h.tail.test (by simp; omega)
      simp only [pad,Bool.not_not,List.take_succ_cons,List.take_zero] at hh
      by_contra! hbad
      have hl := skipped a b x y z (!k) (Bool.eq_true_of_not_eq_false hbad)
      simp only [Bool.not_not] at hl
      exact Bool.false_ne_true (hh.symm.trans hl)
    | [] | [_] | [_,_] | [_,_,_] => simp at hv

theorem Clean.decompose (w : Word) (h : Clean w) :
    ∃ p v t : Word, w = p ++ pad false v ++ t ∧ p.length ≤ 3 ∧
      Even v.length ∧ t.length ≤ 12 ∧ closePairs v = 0 := by
  suffices hh : ∃ p v t : Word, w = p ++ pad false v ++ t ∧ p.length ≤ 3 ∧
      Even v.length ∧ t.length ≤ 12 by
    obtain ⟨p,v,t,rfl,hp,hv,ht⟩ := hh
    exact ⟨p,v,t,rfl,hp,hv,ht,h.sub.1.sub.2.parent _ _⟩
  by_cases hw : w.length ≤ 12
  · exact ⟨[],[],w,rfl,by decide,by simp,hw⟩
  match w with
  | a::b::c::w =>
    cases hp : phase (a::b::c::w) with
    | false =>
      obtain ⟨p,v,t,he,hp,hv,ht⟩ := h.withPhase hp
      exact ⟨p,v,t,he,by omega,hv,ht⟩
    | true =>
      have hh := (h.step (by simp at hw; omega)).1
      rw [hp] at hh
      obtain ⟨p,v,t,he,hp,hv,ht⟩ := h.tail.withPhase hh
      exact ⟨a::p,v,t,congrArg (List.cons a) he,by simp; omega,hv,ht⟩
  | [] | [_] | [_,_] => simp at hw

end TruthMines.Results.StrictStability
