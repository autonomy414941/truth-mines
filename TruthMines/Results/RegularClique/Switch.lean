module

public import TruthMines.Results.RegularClique.Blocks

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

/- The left tags label the original layer and an independent layer.
The two right tags label the tails and heads of the copied edges. -/
abbrev Tag := Bool ⊕ Bool

variable {V : Type} [Fintype V]

def earlier (u v : V) : Prop :=
  (Fintype.equivFin V) u < (Fintype.equivFin V) v

def forward (G : SimpleGraph V) (u v : V) : Prop := earlier u v ∧ G.Adj u v

lemma orient {G : SimpleGraph V} {u v : V} (a : G.Adj u v) :
    forward G u v ∨ forward G v u := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne a.ne) with h | h
  · exact .inl ⟨h, a⟩
  · exact .inr ⟨h, a.symm⟩

lemma exclusive {G : SimpleGraph V} {u v : V} (a : forward G u v) :
    ¬forward G v u :=
  fun b => lt_asymm (show (Fintype.equivFin V) u < _ from a.1) b.1

def sw (G : SimpleGraph V) (u v : V) : Tag → Tag → Prop
  | .inl false, .inl false => G.Adj u v
  | .inl false, .inr false => ¬forward G v u
  | .inl false, .inr true => ¬forward G u v
  | .inr false, .inl false => ¬forward G u v
  | .inr true, .inl false => ¬forward G v u
  | .inr false, .inr true => forward G u v
  | .inr true, .inr false => forward G v u
  | .inl true, .inr _ => True
  | .inr _, .inl true => True
  | _, _ => False

def switch (G : SimpleGraph V) : SimpleGraph (V × Tag) where
  Adj x y := sw G x.1 y.1 x.2 y.2
  symm := by
    constructor
    rintro ⟨u, ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩))⟩ ⟨v, ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩))⟩ h <;> first | exact h | exact (show G.Adj u v from h).symm
  loopless := by
    constructor
    rintro ⟨u, ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩))⟩ <;> first | exact G.loopless.irrefl u | exact id

lemma regular_switch (G : SimpleGraph V) :
    (switch G).IsRegularOfDegree (2 * Fintype.card V) := by
  rintro ⟨u, t⟩
  have localSum : ∀ v, (∑ w : Tag, if sw G u v t w then 1 else 0 : ℕ) = 2 := by
    intro v
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
    by_cases a : G.Adj u v
    · rcases orient a with e | e
      · rcases t with ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩)) <;> simp [sw, a, e, exclusive e]
      · rcases t with ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩)) <;> simp [sw, a, e, exclusive e]
    · have h : ¬forward G u v := fun e => a e.2
      have h' : ¬forward G v u := fun e => a e.2.symm
      rcases t with ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩)) <;> simp [sw, a, h, h']
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have eq := Finset.sum_boole (R := ℕ) ((switch G).Adj (u,t)) univ
  rw [Nat.cast_id, Fintype.sum_prod_type] at eq
  rw [← eq]
  change (∑ v, ∑ w, if sw G u v t w then 1 else 0) = _
  simp_rw [localSum]
  simp [mul_comm]

lemma switch_signed {X : Type} {I : Set (X → Bool)} {F : X → SimpleGraph V}
    (hi : I.Nonempty) (s : Signed I F) : Signed I (fun x => switch (F x)) := by
  rintro ⟨u, ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩))⟩ ⟨v, ((⟨⟩|⟨⟩)|(⟨⟩|⟨⟩))⟩
  all_goals
    first
    | exact s u v
    | exact Literal.fixed hi True
    | exact Literal.fixed hi False
    | exact ((s u v).guard (earlier u v)).neg
    | exact ((s v u).guard (earlier v u)).neg
    | exact (s u v).guard (earlier u v)
    | exact (s v u).guard (earlier v u)

end TruthMines.Results.RegularClique
