module

public import TruthMines.Results.CliqueProjection.Statement
public import TruthMines.Results.RegularClique.Reduction

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

open RegularClique

abbrev Grid (g q b : ℕ) := (Fin g × Fin q) × Fin b
abbrev Layout (h g q b : ℕ) := Grid g q b → Option (Fin h)

abbrev Row (a p g : ℕ) := (Bool × Fin g) × Fin a × Fin p
abbrev Column (c q g b : ℕ) := Fin q × Fin c × (Fin g → Fin b → Bool)
abbrev Node (a c p g q b : ℕ) := Row a p g ⊕ Column c q g b
abbrev ClassId (g q : ℕ) := (Bool × Fin g) ⊕ Fin q

variable {a c p h g q b : ℕ}

def scan (e : Layout h g q b) (x : Table a c p h) (i : Fin a) (j : Fin c)
    (s : Fin p) (z : Fin q) (v : Fin g) (l : Fin b) : Bool :=
  (e ((v, z), l)).elim false (fun n => x (i, j, s, n))

def matchBlock (e : Layout h g q b) (x : Table a c p h)
    (u : Row a p g) (v : Column c q g b) : Prop :=
  ∀ l, scan e x u.2.1 v.2.1 u.2.2 v.1 u.1.2 l = v.2.2 u.1.2 l

def consistent (e : Layout h g q b) (x : Table a c p h) :
    Node a c p g q b → Node a c p g q b → Prop
  | .inl u, .inl v =>
    u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ (u.1.1 = v.1.1 ↔ u.2.2 = v.2.2)
  | .inr u, .inr v => u.1 ≠ v.1 ∧ u.2.1 = v.2.1
  | .inl u, .inr v => matchBlock e x u v
  | .inr v, .inl u => matchBlock e x u v

def arrayGraph (e : Layout h g q b) (x : Table a c p h) :
    SimpleGraph (Node a c p g q b) where
  Adj := consistent e x
  symm := by
    constructor
    rintro (u|u) (v|v) hv
    · exact ⟨Ne.symm hv.1, Eq.symm hv.2.1,
        fun t => ((hv.2.2).mp t.symm).symm, fun t => ((hv.2.2).mpr t.symm).symm⟩
    · exact hv
    · exact hv
    · exact ⟨Ne.symm hv.1, Eq.symm hv.2⟩
  loopless := by
    constructor
    rintro (u|u) hv <;> exact hv.1 rfl

def label : Node a c p g q b → ClassId g q
  | .inl u => .inl u.1
  | .inr v => .inr v.1

lemma labels_differ {e : Layout h g q b} {x : Table a c p h} {u v : Node a c p g q b}
    (adj : (arrayGraph e x).Adj u v) : label u ≠ label v := by
  cases u <;> cases v
  · exact fun t => adj.1 (Sum.inl.inj t)
  · exact fun t => by cases t
  · exact fun t => by cases t
  · exact fun t => adj.1 (Sum.inr.inj t)

lemma transversal {e : Layout h g q b} {x : Table a c p h}
    (hit : ¬(arrayGraph e x).CliqueFree (2 * g + q)) :
    ∃ f : ClassId g q → Node a c p g q b,
      Along (arrayGraph e x) f ∧ ∀ i, label (f i) = i := by
  obtain ⟨f, hf⟩ := along_of_not_free hit
  let s := label ∘ f
  have hj : Function.Injective s := fun i j eh => by_contra fun ne =>
    labels_differ (hf i j ne) eh
  let l := Equiv.ofBijective s
    ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hj, by simp [ClassId]⟩)
  exact ⟨f ∘ l.symm, fun _ _ ne => hf _ _ (l.symm.injective.ne ne), l.apply_symm_apply⟩

end TruthMines.Results.CliqueProjection
