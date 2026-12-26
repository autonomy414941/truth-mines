module

public import TruthMines.Results.TwoShot.Actions

/-!
# Local traces through the contest and their exact coverage of the object
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

abbrev Decode (P : Type) (T : Object) := P → Option T.Reply → Board P T → Bool

noncomputable def play (A : Atlas P T) (dec : Decode P T) (p : P) : Program P T Bool :=
  (first A.x p).bind fun r =>
    (plan A p r).bind fun q =>
      (second q).bind fun v =>
        look.bind fun B => .done (dec p v B)

def playTags (l : List P) (j : Tag P) : Prop :=
  Only .object j ∨ planTags l j ∨ Only .object j ∨ False ∨ False

def playing (A : Atlas P T) := 1 + (planning A + (1 + (1 + 0)))

theorem play_cost (A : Atlas P T) (dec : Decode P T) (p : P) :
    Budget (playTags A.actors) (playing A) 2 (play A dec p) :=
  (first_cost _ _).bind fun _ => (plan_cost _ _ _).bind fun _ =>
    (second_cost _).bind fun _ => look_cost.bind fun _ => ret_cost _

theorem no_object (l : List P) : ¬ planTags l .object := by
  simp [planTags,collectTags,catalogTags_iff,lockTags_iff,pathScope,Only]

/-- Times i and j bound the planning phase. The object is accessed at f
and (unless passing) s. The last snapshot is taken at e. -/
structure Trace (L : Log P T) (A : Atlas P T) (dec : Decode P T) (p : P) (a b : ℕ)
    (out : Bool) (r : T.Reply) (q : Option T.Op) (v : Option T.Reply)
    (f i j s e : ℕ) : Prop where
  times : a ≤ f ∧ f < i ∧ i ≤ j ∧ j ≤ s ∧ s < e ∧ e < b ∧ e < L.len
  one : L.At p f (.use () (A.x.first p))
  reply : (T.run (A.x.first p) (cell L f)).2 = r
  middle : L.Did p (plan A p r) i j q
  two : L.At p s (marker q)
  result : (T.probe (cell L s) q).2 = v
  decision : out = dec p v (L.mem e).regs
  cover : ∀ t c, L.At p t c → a ≤ t → t < b → ∀ u, tag c = some u →
    (i ≤ t ∧ t < j ∧ planTags A.actors u) ∨ (u = .object ∧ (t = f ∨ t = s))

variable {A : Atlas P T} {dec : Decode P T}

theorem play_trace {a b : ℕ} {p : P} {out : Bool}
    (h : L.Did p (play A dec p) a b out) :
    ∃ r q v f i j s e, Trace L A dec p a b out r q v f i j s e := by
  unfold play at h
  obtain ⟨r,i,h₁,h⟩ := h.split
  obtain ⟨q,j,h₂,h⟩ := h.split
  obtain ⟨v,k,h₃,h⟩ := h.split
  obtain ⟨B,m,h₄,h⟩ := h.split
  obtain ⟨f,tf,hf,r₁,r₂,hr⟩ := first_spec h₁
  obtain ⟨s,ts,hs,r₃,r₄,hv⟩ := second_spec h₃
  obtain ⟨e,g,l,he,_,hB⟩ := seen h₄
  have hb : (L.mem e).regs = B := hB.ret.1
  subst B
  refine ⟨r,q,v,f,i,j,s,e,?_,hf,hr,h₂,hs,hv,h.ret.1.symm,?_⟩
  · have := h₂.le
    have := h.le
    have := he.1
    omega
  · intro t c ht ha hb u hu
    by_cases hti : t < i
    · obtain ⟨et,ec⟩ := one hf r₁ r₂ ht ha hti
      subst c
      exact .inr ⟨(Option.some.inj hu).symm,.inl et⟩
    by_cases htj : t < j
    · exact .inl ⟨by omega,htj,h₂.uses (plan_cost _ _ _).uses ht (by omega) htj hu⟩
    by_cases htk : t < k
    · obtain ⟨et,ec⟩ := one hs r₃ r₄ ht (by omega) htk
      subst c
      exact .inr ⟨marker_tag hu,.inr et⟩
    by_cases htm : t < m
    · exact (h₄.uses look_cost.uses ht (by omega) htm hu).elim
    · exact (h.ret.2 t (by omega) hb c ht).elim

end Wire

end TruthMines.Results.TwoShot
