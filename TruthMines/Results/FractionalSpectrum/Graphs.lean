module

public import TruthMines.Results.LexicographicSpectrum.Contexts
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
Two labelings of a pentagon. We keep both orders of each pair as
nonadjacent twins, which makes the symmetry of the label estimates explicit.
Edges in all graphs stand for distinguishability.
-/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Results.GraphSpectrum TruthMines.Results.LexicographicSpectrum
namespace TruthMines.Results.FractionalSpectrum

abbrev Site := Fin 5
abbrev Near (a b : Site) : Prop := a + 1 = b ∨ b + 1 = a

theorem near_ne : ∀ a b, Near a b → a ≠ b := by decide
theorem no_triangle : ∀ a b c, Near a b → Near b c → Near c a → False := by decide

def pentagon : Graph where
  V := Site
  D := {
    Adj := fun a b => a ≠ b ∧ ¬ Near a b
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
    loopless := ⟨fun _ e => e.1 rfl⟩ }

abbrev Token (d : ℕ) := Fin (2*d)
abbrev Oriented (d : ℕ) := Token d × Token d
abbrev Pair (d : ℕ) := {u : Oriented d // u.1 ≠ u.2}
abbrev X (d : ℕ) := Site × Pair d
abbrev Y (d : ℕ) := Site × Fin d
abbrev Word (I : Type) (n : ℕ) := Fin n → I

variable {d n : ℕ}

abbrev Has (p : Pair d) (i : Token d) := p.val.1 = i ∨ p.val.2 = i

def Meet (p q : Pair d) := ∃ i, Has p i ∧ Has q i

theorem Meet.self (p : Pair d) : Meet p p := ⟨p.val.1,Or.inl rfl,Or.inl rfl⟩

theorem Meet.symm {p q : Pair d} (h : Meet p q) : Meet q p := by
  obtain ⟨i,hp,hq⟩ := h
  exact ⟨i,hq,hp⟩

def pairs (d : ℕ) : Graph where
  V := Pair d
  D := {
    Adj := fun p q => ¬Meet p q
    symm := ⟨fun _ _ h h' => h h'.symm⟩
    loopless := ⟨fun p h => h (.self p)⟩ }

def source (d : ℕ) := lex pentagon (pairs d)
def target (d : ℕ) := lex pentagon (.clique d)

theorem small_source (d : ℕ) : (source d).Small := inferInstanceAs (Finite (X d))
theorem small_target (d : ℕ) : (target d).Small := inferInstanceAs (Finite (Y d))

def read (p : Pair d) (b : Fin 2) : Token d := if b = 0 then p.val.1 else p.val.2

theorem has_read (p : Pair d) (b : Fin 2) : Has p (read p b) := by
  unfold read Has
  split <;> simp

theorem read_inj (p : Pair d) : Function.Injective (read p) := by
  intro b c
  have := p.property
  fin_cases b <;> fin_cases c <;> simp [read, this, Ne.symm this]

/-- Send the two tags to the two distinct tokens of the input label. -/
theorem fractional (d : ℕ) : (lex (source d) (.clique 2)).Maps
    (lex (target d) (.clique 2)) := by
  let e : Token d ≃ Fin d × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let f : X d × Fin 2 → Y d × Fin 2 :=
    fun x => ((x.1.1,(e (read x.1.2 x.2)).1),(e (read x.1.2 x.2)).2)
  have joined (a : Site) (u v : Token d) (h : u ≠ v) :
      (lex (target d) (.clique 2)).D.Adj ((a,(e u).1),(e u).2) ((a,(e v).1),(e v).2) := by
    by_cases h' : (e u).1 = (e v).1
    · exact .inr ⟨by rw [h'], fun hv => h (e.injective (Prod.ext h' hv))⟩
    · exact .inl (.inr ⟨rfl,h'⟩)
  refine ⟨f, ?_⟩
  rintro ⟨⟨a,p⟩,i⟩ ⟨⟨b,q⟩,j⟩ ((h|⟨he,h⟩)|⟨he,h⟩)
  · exact .inl (.inl h)
  · change a = b at he
    subst b
    apply joined
    intro ht
    exact h ⟨_,has_read p i, ht.symm ▸ has_read q j⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact joined _ _ _ (Function.Injective.ne (read_inj p) h)

theorem card_pair (d : ℕ) : Fintype.card (Pair d) = 2*d*(2*d-1) := by
  let e : Pair d ≃ Σ i : Token d, {j : Token d // j ≠ i} :=
    { toFun := fun p => ⟨p.val.1,p.val.2,Ne.symm p.property⟩
      invFun := fun p => ⟨(p.1,p.2.val),Ne.symm p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.card_subtype_compl]

theorem card_Y (d : ℕ) : Fintype.card (Y d) = 5 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end TruthMines.Results.FractionalSpectrum
