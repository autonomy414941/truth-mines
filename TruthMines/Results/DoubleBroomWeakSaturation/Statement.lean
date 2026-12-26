module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Sum

/-!
# Statements for Minimum Weakly Saturated Double Brooms

Declares weak `H`-saturation (`WeaklySaturated`), minimum and totally minimum weak saturation
(`IsMinimumWeaklySaturated`, `IsTotallyMinimumWeaklySaturated`), the double broom graph family
`doubleBroom`, Vasquez's Conjecture 10 (`vasquezDoubleBroomConjecture`), and the headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.DoubleBroomWeakSaturation

open SimpleGraph

/-- Add the single edge `s(x, y)` to `G` (a no-op if `x = y` or `G.Adj x y`). -/
def addEdge {β : Type*} (G : SimpleGraph β) (x y : β) : SimpleGraph β :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}

/-- Adding `s(x, y)` to `G` yields a copy of `H` in `addEdge G x y` that uses `s(x, y)`. -/
def CreatesCopy {α β : Type*} (H : SimpleGraph α) (G : SimpleGraph β) (x y : β) : Prop :=
  ∃ emb : α ↪ β,
    (∀ u v, H.Adj u v → (addEdge G x y).Adj (emb u) (emb v)) ∧
    ∃ u v, H.Adj u v ∧ s(emb u, emb v) = s(x, y)

/-- `G` is weakly `H`-saturated in the complete graph `⊤` on `β`: missing edges can be added one by
one, each creating a new copy of `H`, until `⊤` is reached. -/
inductive WeaklySaturated {α β : Type*} (H : SimpleGraph α) : SimpleGraph β → Prop
  | top : WeaklySaturated H ⊤
  | step {G : SimpleGraph β} {x y : β} (hxy : x ≠ y) (hnot : ¬ G.Adj x y)
      (hcopy : CreatesCopy H G x y) (hnext : WeaklySaturated H (addEdge G x y)) :
      WeaklySaturated H G

open Classical in
/-- Minimum weakly saturated graph (Vasquez, `arXiv:2609.01851`, Section 2.1): there exists a
complete host graph on `hostOrder ≥ |V(H)|` vertices containing a weakly `H`-saturated spanning
subgraph with `|E(H)| - 1` edges (written `|E(G)| + 1 = |E(H)|` so edgeless graphs are excluded). -/
def IsMinimumWeaklySaturated {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∃ (hostOrder : ℕ) (_ : Fintype.card α ≤ hostOrder) (G : SimpleGraph (Fin hostOrder)),
    G.edgeFinset.card + 1 = H.edgeFinset.card ∧ WeaklySaturated H G

open Classical in
/-- Totally minimum weakly saturated graph (Vasquez, `arXiv:2609.01851`, Section 2.1): for every
`hostOrder ≥ |V(H)|`, the complete graph on `hostOrder` vertices contains a weakly `H`-saturated
spanning subgraph with `|E(H)| - 1` edges (written `|E(G)| + 1 = |E(H)|` so edgeless graphs are
excluded). -/
def IsTotallyMinimumWeaklySaturated {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ (hostOrder : ℕ), Fintype.card α ≤ hostOrder →
    ∃ G : SimpleGraph (Fin hostOrder),
      G.edgeFinset.card + 1 = H.edgeFinset.card ∧ WeaklySaturated H G

/-- Vertex type of the double broom `B(leftLeaves, rightLeaves, spineLen)`: a path of `spineLen`
edges (`spine 0, ..., spine spineLen`), `leftLeaves` leaves attached to `spine 0`, and `rightLeaves`
leaves attached to `spine spineLen`. -/
inductive DoubleBroomVertex (leftLeaves rightLeaves spineLen : ℕ) : Type
  | spine (idx : Fin (spineLen + 1))
  | leftLeaf (idx : Fin leftLeaves)
  | rightLeaf (idx : Fin rightLeaves)
  deriving DecidableEq

/-- Canonical equivalence between `DoubleBroomVertex` and a sum of `Fin` types. -/
def doubleBroomVertexEquiv (leftLeaves rightLeaves spineLen : ℕ) :
    DoubleBroomVertex leftLeaves rightLeaves spineLen ≃
      Fin (spineLen + 1) ⊕ (Fin leftLeaves ⊕ Fin rightLeaves) where
  toFun
    | .spine idx => Sum.inl idx
    | .leftLeaf idx => Sum.inr (Sum.inl idx)
    | .rightLeaf idx => Sum.inr (Sum.inr idx)
  invFun
    | Sum.inl idx => .spine idx
    | Sum.inr (Sum.inl idx) => .leftLeaf idx
    | Sum.inr (Sum.inr idx) => .rightLeaf idx
  left_inv := by intro v; cases v <;> rfl
  right_inv := by rintro (idx | idx | idx) <;> rfl

instance instFintypeDoubleBroomVertex (leftLeaves rightLeaves spineLen : ℕ) :
    Fintype (DoubleBroomVertex leftLeaves rightLeaves spineLen) :=
  Fintype.ofEquiv _ (doubleBroomVertexEquiv leftLeaves rightLeaves spineLen).symm

/-- Adjacency relation of the double broom `B(leftLeaves, rightLeaves, spineLen)`. -/
def doubleBroomAdj (leftLeaves rightLeaves spineLen : ℕ) :
    DoubleBroomVertex leftLeaves rightLeaves spineLen →
    DoubleBroomVertex leftLeaves rightLeaves spineLen → Prop
  | .spine idxA, .spine idxB => idxA.val + 1 = idxB.val ∨ idxB.val + 1 = idxA.val
  | .leftLeaf _, .spine idx => idx.val = 0
  | .spine idx, .leftLeaf _ => idx.val = 0
  | .rightLeaf _, .spine idx => idx.val = spineLen
  | .spine idx, .rightLeaf _ => idx.val = spineLen
  | _, _ => False

instance instDecidableRelDoubleBroomAdj (leftLeaves rightLeaves spineLen : ℕ) :
    DecidableRel (doubleBroomAdj leftLeaves rightLeaves spineLen) := by
  intro u v
  cases u <;> cases v <;> unfold doubleBroomAdj <;> infer_instance

/-- The double broom graph `B(leftLeaves, rightLeaves, spineLen)`: a `leftLeaves`-star and a
`rightLeaves`-star whose centers are joined by a path of `spineLen` edges. -/
def doubleBroom (leftLeaves rightLeaves spineLen : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves spineLen) where
  Adj := doubleBroomAdj leftLeaves rightLeaves spineLen
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp [doubleBroomAdj] at h ⊢ <;> omega⟩
  loopless := ⟨by
    intro u
    cases u <;> simp [doubleBroomAdj]⟩

instance instDecidableRelDoubleBroom (leftLeaves rightLeaves spineLen : ℕ) :
    DecidableRel (doubleBroom leftLeaves rightLeaves spineLen).Adj :=
  instDecidableRelDoubleBroomAdj leftLeaves rightLeaves spineLen

/-- Conjecture 10 (`\label{con:double-broom}`) of Roman Vasquez (`arXiv:2609.01851`), stated up to
graph isomorphism: every minimum weakly saturated double broom `B(leftLeaves, rightLeaves, spineLen)`
(`leftLeaves, rightLeaves, spineLen ≥ 1`) is isomorphic to an odd-backbone double broom
`B(leftOther, rightOther, 2 * halfOther + 1)` with `leftOther, rightOther ≥ 1`. -/
def vasquezDoubleBroomConjecture : Prop :=
  ∀ leftLeaves rightLeaves spineLen : ℕ,
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
    IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) →
    ∃ leftOther rightOther halfOther : ℕ,
      1 ≤ leftOther ∧ 1 ≤ rightOther ∧
      Nonempty (doubleBroom leftLeaves rightLeaves spineLen ≃g
        doubleBroom leftOther rightOther (2 * halfOther + 1))

/-! ## Claims -/

/-- Refutation of Vasquez's Conjecture 10 up to graph isomorphism. -/
def Claim.not_vasquez_doubleBroom_conjecture : Prop :=
  ¬ vasquezDoubleBroomConjecture

/-- Parametric refutation of Vasquez's Conjecture 10. -/
def Claim.not_vasquez_doubleBroom_conjecture_parametric : Prop :=
  ¬ (∀ leftLeaves rightLeaves spineLen : ℕ,
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
    IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) →
    Odd spineLen)

/-- Concrete non-path counterexample `B(1, 2, 2)`. -/
def Claim.counterexample_nonPath_doubleBroom : Prop :=
  IsTotallyMinimumWeaklySaturated (doubleBroom 1 2 2) ∧
  Even (2 : ℕ) ∧
  (∃ v : DoubleBroomVertex 1 2 2, 3 ≤ (doubleBroom 1 2 2).degree v) ∧
  ¬ ∃ leftOther rightOther halfOther : ℕ,
    1 ≤ leftOther ∧ 1 ≤ rightOther ∧
    Nonempty (doubleBroom 1 2 2 ≃g doubleBroom leftOther rightOther (2 * halfOther + 1))

/-- No nondegenerate even-backbone double broom is isomorphic to any odd-backbone double broom. -/
def Claim.doubleBroom_even_not_iso_odd : Prop :=
  ∀ {leftLeaves rightLeaves halfSpine : ℕ},
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ halfSpine →
    ¬ ∃ leftOther rightOther halfOther : ℕ,
      1 ≤ leftOther ∧ 1 ≤ rightOther ∧
      Nonempty (doubleBroom leftLeaves rightLeaves (2 * halfSpine) ≃g
        doubleBroom leftOther rightOther (2 * halfOther + 1))

/-- Every even-backbone single-leaf double broom `B(1, rightLeaves, 2 * halfSpine)` is totally
minimum weakly saturated. -/
def Claim.doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated : Prop :=
  ∀ {rightLeaves halfSpine : ℕ}, 1 ≤ rightLeaves → 1 ≤ halfSpine →
    IsTotallyMinimumWeaklySaturated (doubleBroom 1 rightLeaves (2 * halfSpine))

/-- Complete classification of minimum weakly saturated double brooms
`B(leftLeaves, rightLeaves, spineLen)` for `leftLeaves, rightLeaves, spineLen ≥ 1`. -/
def Claim.doubleBroom_isMinimumWeaklySaturated_iff : Prop :=
  ∀ {leftLeaves rightLeaves spineLen : ℕ},
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
    (IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) ↔
      (spineLen = 1 ∧ (leftLeaves ≤ 2 ∨ rightLeaves ≤ 2)) ∨
      (Even spineLen ∧ (leftLeaves = 1 ∨ rightLeaves = 1)) ∨
      (Odd spineLen ∧ 3 ≤ spineLen))

/-- Combined classification and total minimum weak saturation theorem. -/
def Claim.doubleBroomMinimumWeakSaturationClassification : Prop :=
  (∀ leftLeaves rightLeaves spineLen : ℕ,
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
    (IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) ↔
      (spineLen = 1 ∧ (leftLeaves ≤ 2 ∨ rightLeaves ≤ 2)) ∨
      (Even spineLen ∧ (leftLeaves = 1 ∨ rightLeaves = 1)) ∨
      (Odd spineLen ∧ 3 ≤ spineLen))) ∧
  (∀ rightLeaves halfSpine : ℕ,
    1 ≤ rightLeaves → 1 ≤ halfSpine →
    IsTotallyMinimumWeaklySaturated (doubleBroom 1 rightLeaves (2 * halfSpine)))

end TruthMines.Results.DoubleBroomWeakSaturation
