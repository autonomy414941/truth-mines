module

public import TruthMines.Interference.Changing
public import TruthMines.Interference.Contention

/-!
# Reading simultaneous races off the critical configuration
-/

@[expose] public section

namespace TruthMines.Interference

open Finset Function

namespace RMW

open Graph

namespace Program

variable {P D S A W : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq A]
  {M : Program P D S A W} {x : State P D S (A → W)}
  {e b : Event P A W} {t : Test} {i j : P} {k c : ℕ}

/-- Every member of I has a rival in I on this location, for the
specified test. The next operation is fixed by the private state. -/
def Racing (M : Program P D S A W) (t : Test) (x : State P D S (A → W)) (a : A)
    (I : Finset P) :=
  ∀ i ∈ I, (∃ q, M.Poised x i q ∧ q.addr = a) ∧ ∃ j ∈ I, M.Clash t x i j

def Limited (M : Program P D S A W) (t : Test) (c : ℕ) :=
  ∀ x, M.Reach x → ∀ a I, M.Racing t x a I → I.card ≤ c

end Program

variable {P D S A W : Type} [LinearOrder P] [DecidableEq A]
  {M : Program P D S A W} {x : State P D S (A → W)}
  {e b c : Event P A W} {m : A → W} {k : ℕ}

noncomputable def plan (M : Program P D S A W) : (t : Test) → Plan (encode M t)
  | .algebraic => Algebraic.plan M
  | .changing => Changing.plan M

theorem budget (M : Program P D S A W) (t : Test) : Budget (plan M t) t.cost := by
  cases t with
  | algebraic => exact Algebraic.budget M
  | changing => exact Changing.budget M

variable {t : Test}

omit [LinearOrder P] [DecidableEq A] in
theorem address (t : Test) (q : Request S A W) (m : A → W) :
    (tag t q m).1 = q.addr := rfl

theorem clash (he : (encode M t).Poised x e) (hb : (encode M t).Poised x b)
    (h : ¬ compatible (plan M t) x e b) : e.2.1 = b.2.1 ∧ M.Clash t x e.1 b.1 := by
  have ne : e.1 ≠ b.1 := fun eq => h (.inl (he.unique hb eq))
  obtain ⟨q,hq,eq⟩ := enabled he
  obtain ⟨r,hr,er⟩ := enabled hb
  have same : e.2.1 = b.2.1 := by
    by_contra g
    cases t with
    | changing => exact h (.inr (show Changing.fits e b from ⟨ne,fun e => (g e).elim⟩))
    | algebraic => exact h (.inr (show Algebraic.fits e b from ⟨ne,fun e => (g e).elim⟩))
  refine ⟨same,ne,q,r,hq,hr,by rw [eq,er,address,address] at same; exact same,?_⟩
  cases t with
  | algebraic =>
    change ¬ Interfere q.post r.post
    intro g
    apply h
    right
    change Algebraic.fits e b
    exact ⟨ne,fun _ => by rw [eq,er]; exact g⟩
  | changing =>
    change q.Changes x.mem ∧ r.Changes x.mem
    have both : e.2.2.level = 1 ∧ b.2.2.level = 1 := by
      by_contra! g
      apply h
      right
      change Changing.fits e b
      exact ⟨ne,fun _ => or_iff_not_imp_left.mpr fun u => g (not_not.mp u)⟩
    rw [eq,er] at both
    exact ⟨Changing.changes both.1,Changing.changes both.2⟩

def addr (e : Event P A W) := e.2.1

def occupants (H : Finset (Event P A W)) (a : A) :=
  (H.filter (fun e => addr e = a)).image Prod.fst

variable [DecidableEq (Op W)] {H : Finset (Event P A W)} {Z : Finset (Event P A W × Event P A W)}
  {n : ℕ}

theorem sites (team : (encode M t).Team x H) (g : Cover H (compatible (plan M t) x) n Z) :
    (H.image addr).card ≤ Z.card := by
  have sub : H.image addr ⊆ Z.image (fun p => addr p.1) := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,h⟩ := g.span e he
    have eq := (clash (team _ he) (team _ (g.inside hb)) h).1
    obtain ⟨p,hp,hb⟩ := mem_ends.mp hb
    refine mem_image.mpr ⟨p,hp,?_⟩
    rcases hb with rfl | rfl
    · exact eq.symm
    have first := g.inside (mem_ends.mpr ⟨p,hp,.inl rfl⟩)
    have last := g.inside (mem_ends.mpr ⟨p,hp,.inr rfl⟩)
    exact (clash (team _ first) (team _ last) (g.pairs p hp)).1.trans eq.symm
  exact le_trans (card_le_card sub) card_image_le

theorem racers (team : (encode M t).Team x H) (g : Cover H (compatible (plan M t) x) n Z)
    (a : A) : M.Racing t x a (occupants H a) := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  obtain ⟨he,ha⟩ := mem_filter.mp he
  obtain ⟨b,hb,h⟩ := g.span e he
  obtain ⟨eq,hc⟩ := clash (team _ he) (team _ (g.inside hb)) h
  obtain ⟨q,hq,hq'⟩ := enabled (team _ he)
  refine ⟨⟨q,hq,?_⟩,b.1,mem_image.mpr ⟨b,mem_filter.mpr ⟨g.inside hb,eq.symm.trans ha⟩,rfl⟩,hc⟩
  rw [← address t q x.mem,← hq']; exact ha

end RMW

end TruthMines.Interference
