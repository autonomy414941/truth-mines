module

public import TruthMines.Results.CyclicTripleBasis.Incidents

/-! # Eliminating unwanted incidences

The list of tests per candidate edge depends only on the finite set of
labels. We test every raw input triple, so the averaging argument does not
have to condition on which representative will be selected at a mark.
-/

@[expose] public section

open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

abbrev Violation (T : Type) :=
  (Fin 3 × Witness T) ⊕
  ((Fin 3 × Fin 3 × Fin 3) × Triple T × T × Witness T) ⊕
  (Witness T × Witness T × Witness T)

namespace Block

variable (B : Block T)

def violates (p : Triple T) (v : Fin 3 → ZMod B.q) (t : T → ZMod B.q) :
    Violation T → Prop
  | .inl (i, a) => p ≠ a.1 ∧ B.Through a (v i) t (shift p t + ∑ j, v j)
  | .inr (.inl ((i, j, k), q, l, a)) =>
    q ≠ a.1 ∧ ∃ s, B.WithTwo q l (v i + v j) t s ∧ B.Through a (v k) t s
  | .inr (.inr (a, b, c)) =>
    a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
      ∃ s, B.Through a (v 0) t s ∧ B.Through b (v 1) t s ∧ B.Through c (v 2) t s

def Unsafe (p : Triple T) (v : Fin 3 → ZMod B.q) (t : T → ZMod B.q) :=
  ∃ e, B.violates p v t e

abbrev Inputs := Fin 3 → B.U
abbrev Candidate := Triple T × B.Inputs

noncomputable def values (p : Triple T) (x : B.Inputs) (a : Fin 3) : ZMod B.q :=
  B.A (labels p a) (x a)

noncomputable def mark (t : T → ZMod B.q) (p : Triple T) (x : B.Inputs) : ZMod B.q :=
  shift p t + ∑ a, B.values p x a

def fails (t : T → ZMod B.q) (c : B.Candidate) :=
  B.Unsafe c.1 (B.values c.1 c.2) t

def usable (t : T → ZMod B.q) (s : ZMod B.q) :=
  ∀ p : Triple T, ∃ x, B.mark t p x = s ∧ ¬B.fails t (p, x)

variable [Fintype T] {ε : ℝ} {B}

theorem Ready.few_violations (hB : B.Ready ε) (hε : 0 < ε)
    (p : Triple T) (v : Fin 3 → ZMod B.q) (e : Violation T) :
    Rare ε (fun t => B.violates p v t e) := by
  rcases e with ⟨i, a⟩ | ⟨⟨i, j, k⟩, q, l, a⟩ | ⟨a, b, c⟩
  · by_cases h : p ≠ a.1
    · exact (hB.matching p a (∑ j, v j) (v i) h).of_imp fun _ he => he.2
    · exact Rare.empty hε.le fun _ he => h he.1
  · by_cases h : q ≠ a.1
    · exact (hB.double q l a (v i + v j) (v k) h).of_imp fun _ he => he.2
    · exact Rare.empty hε.le fun _ he => h he.1
  · by_cases h : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1
    · exact (hB.triple a b c (v 0) (v 1) (v 2) h.1 h.2.1 h.2.2).of_imp
        fun _ he => he.2.2.2
    · exact Rare.empty hε.le fun _ he => h ⟨he.1, he.2.1, he.2.2.1⟩

theorem Ready.some_shift (hB : B.Ready ε) (hε : 0 < ε) :
    ∃ t, Rare (Fintype.card (Violation T) * ε) (B.fails t) := by
  apply Rare.choose
  intro c
  exact Rare.union (P := fun e t => B.violates c.1 (B.values c.1 c.2) t e)
    (hB.few_violations hε _ _)

omit [Fintype T] in
lemma covered (hB : B.Rich ε) (p : Triple T) (t : T → ZMod B.q) :
    (1 - ε) * B.q ≤ ((outputs (B.mark t p)).card : ℝ) := by
  let f := sums B.A (labels p 0) (labels p 1) (labels p 2)
  have he : (outputs ((Equiv.addLeft (shift p t)) ∘ f)).card = (outputs f).card :=
    card_outputs_comp _ (Equiv.addLeft _).injective
  apply le_trans (hB (labels p 0) (labels p 1) (labels p 2)
    ((labels p).injective.ne (by decide)) ((labels p).injective.ne (by decide))
    ((labels p).injective.ne (by decide)))
  change ((outputs f).card : ℝ) ≤ _
  rw [← he]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro s hs
  obtain ⟨⟨u, v, z⟩, rfl⟩ := mem_outputs.mp hs
  exact mem_outputs.mpr ⟨![u, v, z], by simp [mark, values, Fin.sum_univ_three, f, sums, add_assoc]⟩

end Block

end TruthMines.Results.CyclicTripleBasis
