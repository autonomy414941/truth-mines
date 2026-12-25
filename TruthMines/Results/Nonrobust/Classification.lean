module

public import TruthMines.Results.Nonrobust.Marks

/-!
# Only one bit can matter at a split on the verifier
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}
variable {f : Actor → Actor} {D : Type} {t : Actor → D}

namespace Opening
variable (o : Opening x i f)
include o

theorem batch (p : Actor) :
    ∃ l, (x.move p).run l = put o.after i (if Injective f then full (f p) else .broken) := by
  rw [o.first]
  exact o.complete _ (fun _ _ => rfl) _ _

theorem distinguish (hx : x.Bound n) (bad : Apart (x.move p) (x.move q)) :
    Injective f ∧ ¬Class K (f p) (f q) := by
  obtain ⟨l,hl⟩ := o.batch p
  obtain ⟨m,hm⟩ := o.batch q
  have adv := bad.run l m
  rw [hl,hm] at adv
  by_cases inj : Injective f
  · rw [ite_eq_left inj,ite_eq_left inj] at adv
    exact ⟨inj,fun e => cannot_split e (o.bounded hx) adv⟩
  · rw [ite_eq_right inj,ite_eq_right inj] at adv
    exact (adv.not_same (p := p) (show (put o.after i .broken).Bound n from o.bounded hx) rfl rfl).elim

theorem full_fixed {u : Actor → Bool} (h : x.Split u) (hf : Injective f) (p : Actor)
    (d : Bool) (hd : (put o.after i (full (f p))).Possible d) : d = u p := by
  obtain ⟨l,hl⟩ := o.batch p
  rw [ite_eq_left hf] at hl
  apply h.fixed
  exact back (l := l) (by rwa [hl])

end Opening

theorem Fork.classification (h : Fork x t) :
    ∃ (i : I) (f : Actor ≃ Actor), Nonempty (Opening x i f) ∧
      ∀ p q, Class K (f p) (f q) → t p = t q := by
  obtain ⟨i,f,he,hf⟩ := h.marks
  choose g hg using hf
  have pair (p q : Actor) (ne : t p ≠ t q) : Injective f ∧ ¬ Class K (f p) (f q) := by
    obtain ⟨y,n,hy,hs,bad⟩ := h.test p q ne
    choose g' hg' using fun j => hs.call j _ ⟨_,hg j⟩
    let o : Opening y i f := ⟨(hs.state p _ _ ⟨_,hg p⟩).trans he,g',hg'⟩
    exact o.distinguish hy bad
  obtain ⟨p,q,ne⟩ := h.varies
  have inj := (pair p q ne).1
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨i,e,⟨⟨he,g,hg⟩⟩,fun p q hpq => by
    by_contra ht; exact (pair p q ht).2 hpq⟩

/-- On X the two bits of a separating test can be chosen uniformly once
the opener is known. -/
theorem binary {u : Run .X I R V} (h : Fork u t) :
    ∃ (i : I) (f : Actor ≃ Actor) (g : Bool → D), Nonempty (Opening u i f) ∧
      g false ≠ g true ∧ ∀ p, t p = g (f p).win := by
  obtain ⟨i,f,op,e⟩ := h.classification
  let g (w : Bool) := t (f.symm (name w false 0))
  have hg (p : Actor) : t p = g (f p).win := by
    apply e; rw [f.apply_symm_apply]; rfl
  refine ⟨i,f,g,op,?_,hg⟩
  obtain ⟨p,q,ne⟩ := h.varies
  rw [hg p,hg q] at ne
  intro eq
  apply ne
  cases (f p).win <;> cases (f q).win <;> simp [eq]

end TruthMines.Results.Nonrobust
