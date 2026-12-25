module

public import TruthMines.Results.AperiodicReset.Dynamics
public import Mathlib.Data.Fintype.Prod

/-!
# An acyclic invariant orientation

Choose an ordered pair in a bottom component of the graph of distinct
pairs, then a word of minimum rank separating that pair. Every surviving
edge of its orbit has the same oriented image under that word. Pullbacks
of a cut therefore give a strictly increasing height along every edge.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} {A : Automaton Q α}

/-- A directed graph with a height function, in which words may
collapse edges but preserve their orientation when they survive. -/
structure Orientation (A : Automaton Q α) where
  edge : Q → Q → Prop
  height : Q → ℕ
  up : ∀ {x y}, edge x y → height x < height y
  stable : ∀ {x y}, edge x y → ∀ w, A.eval x w = A.eval y w ∨ edge (A.eval x w) (A.eval y w)

def Orientation.flip (G : Orientation A) (n : ℕ) (hn : ∀ x, G.height x ≤ n) :
    Orientation A where
  edge x y := G.edge y x
  height x := n-G.height x
  up := by
    intro x y he
    have := G.up he
    have := hn x
    omega
  stable := by
    intro x y h w
    exact (G.stable h w).imp_left Eq.symm

variable [Fintype Q] [DecidableEq Q]

private noncomputable def orbit (A : Automaton Q α) (x y : Q) : Finset (Q × Q) :=
  open Classical in
  univ.filter fun z => ∃ w, A.eval x w = z.1 ∧ A.eval y w = z.2

omit [DecidableEq Q] in
private lemma mem_orbit (x y u v : Q) :
    (u,v) ∈ orbit A x y ↔ ∃ w, A.eval x w = u ∧ A.eval y w = v := by
  classical
  simp [orbit]

private lemma bottom (A : Automaton Q α) [Nontrivial Q] :
    ∃ x y : Q, x ≠ y ∧ ∀ w, A.eval x w ≠ A.eval y w →
      ∃ t, A.eval (A.eval x w) t = x ∧ A.eval (A.eval y w) t = y := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne Q
  let D := (univ : Finset (Q × Q)).filter fun z => z.1 ≠ z.2
  obtain ⟨⟨x,y⟩,hm,hmin⟩ := exists_min_image D (fun z => #(orbit A z.1 z.2))
    ⟨(p,q),by simp [D,hpq]⟩
  refine ⟨x,y,by simpa [D] using hm,?_⟩
  intro w h
  have hs : orbit A (A.eval x w) (A.eval y w) ⊆ orbit A x y := by
    rintro ⟨u,v⟩ hu
    obtain ⟨t,ht,ht'⟩ := (mem_orbit ..).mp hu
    exact (mem_orbit ..).mpr ⟨w++t,by simp [ht],by simp [ht']⟩
  apply (mem_orbit ..).mp
  rw [eq_of_subset_of_card_le hs (hmin (A.eval x w,A.eval y w) (by simp [D,h]))]
  exact (mem_orbit ..).mpr ⟨[],rfl,rfl⟩

private lemma cut (ha : Aperiodic A) {p q : Q} (hne : p ≠ q)
    (hb : ∀ w, A.eval p w ≠ A.eval q w →
      ∃ t, A.eval (A.eval p w) t = p ∧ A.eval (A.eval q w) t = q) :
    ∃ P : Q → Prop, ¬ P p ∧ P q ∧ ∀ w, P (A.eval p w) → P (A.eval q w) := by
  let L : Set ℕ := {n | ∃ w, A.eval p w ≠ A.eval q w ∧ #(A.image univ w) = n}
  obtain ⟨v,hv,hr⟩ := Nat.sInf_mem (show L.Nonempty from ⟨_,[],hne,rfl⟩)
  obtain ⟨t,ht,ht'⟩ := hb v hv
  refine ⟨fun x => A.eval x v = A.eval q v,hv,rfl,?_⟩
  intro w hw
  change A.eval (A.eval p w) v = A.eval q v at hw
  by_contra hn
  let u := t++w++v
  have hh : A.eval (A.eval p v) u = A.eval q v := by simp [u,ht,hw]
  have hf : A.eval p (v++u) ≠ A.eval q (v++u) := by
    rw [A.eval_append p v u,A.eval_append q v u,hh]
    simpa [u,ht'] using Ne.symm hn
  have hl := Nat.sInf_le (show #(A.image univ (v++u)) ∈ L from ⟨_,hf,rfl⟩)
  rw [A.image_append,← hr] at hl
  have hs : A.image (A.image univ v) u ⊆ A.image univ v := by
    rw [show u = (t++w)++v from rfl,A.image_append]
    exact A.image_subset_image (subset_univ _) _
  exact hv ((ha.fixed hs hl _ (A.mem_image.mpr ⟨p,mem_univ _,rfl⟩)).symm.trans hh)

omit [DecidableEq Q] in
private lemma lift_cut (A : Automaton Q α) {p q : Q} (P : Q → Prop)
    (hp : ¬ P p) (hq : P q) (hm : ∀ w, P (A.eval p w) → P (A.eval q w))
    (hb : ∀ w, A.eval p w ≠ A.eval q w →
      ∃ t, A.eval (A.eval p w) t = p ∧ A.eval (A.eval q w) t = q) :
    ∃ f : Q → ℕ, ∀ w, A.eval p w ≠ A.eval q w → f (A.eval p w) < f (A.eval q w) := by
  classical
  let L (x : Q) := univ.filter fun y => ∀ w, P (A.eval y w) → P (A.eval x w)
  refine ⟨fun x => #(L x),?_⟩
  intro w hw
  have hs : L (A.eval p w) ⊆ L (A.eval q w) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,fun t h => ?_⟩
    have ht := hm (w++t)
    rw [Automaton.eval_append,Automaton.eval_append] at ht
    exact ht ((mem_filter.mp hy).2 t h)
  apply card_lt_card
  apply (ssubset_iff_of_subset hs).mpr
  refine ⟨A.eval q w,mem_filter.mpr ⟨mem_univ _,fun _ h => h⟩,?_⟩
  intro ht
  obtain ⟨t,hu,hu'⟩ := hb w hw
  exact hp (hu ▸ (mem_filter.mp ht).2 t (hu'.symm ▸ hq))

theorem orientation (ha : Aperiodic A) [Nontrivial Q] :
    ∃ G : Orientation A, ∃ p q, G.edge p q := by
  obtain ⟨p,q,hne,hb⟩ := bottom A
  obtain ⟨P,hp,hq,hm⟩ := cut ha hne hb
  obtain ⟨f,hf⟩ := lift_cut A P hp hq hm hb
  let G : Orientation A := {
    edge := fun x y => x ≠ y ∧ ∃ w, A.eval p w = x ∧ A.eval q w = y
    height := f
    up := by
      rintro _ _ ⟨h,w,rfl,rfl⟩
      exact hf w h
    stable := by
      rintro _ _ ⟨_,w,rfl,rfl⟩ v
      by_cases he : A.eval (A.eval p w) v = A.eval (A.eval q w) v
      · exact .inl he
      exact .inr ⟨he,w++v,A.eval_append ..,A.eval_append ..⟩ }
  exact ⟨G,p,q,hne,[],rfl,rfl⟩

end TruthMines.Results.AperiodicReset
