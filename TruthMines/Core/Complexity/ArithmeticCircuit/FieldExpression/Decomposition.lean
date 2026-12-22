module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Projective
public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Target
import Mathlib.Tactic.FinCases

/-!
# Cutting the ordered syntax at actual input occurrences

Both decompositions return a path of genuine sibling terms and an exact
reconstruction of the original syntax. The order of binary children is retained
even for addition: the path can be used directly on partial field expressions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

variable {V : Type*}

/-- Use Mathlib's standard binary function-term constructor. -/
def node (o : Op 2) (x y : Term V) : Term V :=
  FirstOrder.Language.Functions.apply₂ (L := lang) o x y

@[simp] theorem node_occurrences (o : Op 2) (x y : Term V) :
    occurrences (node o x y) = occurrences x + occurrences y := by
  cases o <;> rfl

theorem node_ext (o : Op 2) (xs : Fin 2 → Term V) :
    FirstOrder.Language.Term.func (L := lang) o xs = node o (xs 0) (xs 1) := by
  unfold node FirstOrder.Language.Functions.apply₂
  congr 1
  funext i
  fin_cases i <;> rfl

/-- One step from the marked child towards the root. -/
structure Frame (V : Type*) where
  op : Op 2
  holeFirst : Bool
  side : Term V

/-- Insert a term at the correct operand position. -/
def Frame.insert (f : Frame V) (x : Term V) : Term V :=
  if f.holeFirst then node f.op x f.side else node f.op f.side x

@[simp] theorem Frame.occurrences_insert (f : Frame V) (x : Term V) :
    occurrences (f.insert x) = occurrences x + occurrences f.side := by
  unfold Frame.insert
  split <;> simp [Nat.add_comm]

abbrev Path (V : Type*) := List (Frame V)

/-- The list is in inside-to-outside order; a name repeated elsewhere is not marked. -/
def plug (p : Path V) (x : Term V) := p.foldl (fun e f => f.insert e) x

@[simp] theorem plug_nil (x : Term V) : plug [] x = x := rfl

@[simp] theorem plug_append (p q : Path V) (x : Term V) :
    plug (p ++ q) x = plug q (plug p x) := List.foldl_append

@[simp] theorem plug_one (f : Frame V) (x : Term V) : plug [f] x = f.insert x := rfl

/-- Number of real atom occurrences away from the distinguished hole. -/
def sideCount (p : Path V) : ℕ := (p.map (fun f => occurrences f.side)).sum

@[simp] theorem sideCount_nil : sideCount ([] : Path V) = 0 := rfl

@[simp] theorem sideCount_append (p q : Path V) : sideCount (p ++ q) = sideCount p + sideCount q := by
  simp [sideCount]

@[simp] theorem sideCount_cons (f : Frame V) (p : Path V) :
    sideCount (f::p) = occurrences f.side + sideCount p := rfl

@[simp] theorem occurrences_plug (p : Path V) (x : Term V) :
    occurrences (plug p x) = sideCount p + occurrences x := by
  induction p generalizing x with
  | nil => simp
  | cons f p ih =>
    change occurrences (plug p (f.insert x)) = _
    rw [ih, Frame.occurrences_insert, sideCount_cons]
    omega

/-- The cut data are subterms and a path, not just extensional field identities. -/
def HasCut (m : ℕ) (e : Term V) : Prop :=
  ∃ (o : Op 2) (l r : Term V) (outer : Path V),
    e = plug outer (node o l r) ∧ occurrences l < m ∧ occurrences r < m ∧
      m ≤ occurrences l + occurrences r

private theorem HasCut.adjoin {m : ℕ} {x : Term V} (hx : HasCut m x) (f : Frame V) :
    HasCut m (f.insert x) := by
  obtain ⟨o, l, r, p, h, hl, hr, hh⟩ := hx
  exact ⟨o, l, r, p ++ [f], by simp [← h], hl, hr, hh⟩

private theorem cutNode {m : ℕ} (o : Op 2) (xs : Fin 2 → Term V)
    (ih : ∀ i, m ≤ occurrences (xs i) → HasCut m (xs i))
    (hn : m ≤ occurrences (node o (xs 0) (xs 1))) : HasCut m (node o (xs 0) (xs 1)) := by
  by_cases hl : m ≤ occurrences (xs 0)
  · exact HasCut.adjoin (ih 0 hl) ⟨o, true, xs 1⟩
  by_cases hr : m ≤ occurrences (xs 1)
  · exact HasCut.adjoin (ih 1 hr) ⟨o, false, xs 0⟩
  exact ⟨o, xs 0, xs 1, [], rfl, by omega, by omega, by simpa using hn⟩

/-- Brent's first split (1974, Lemma 1): an actual binary node crosses the threshold,
both of its original children are below it, and all sibling data are preserved. -/
theorem cut_value (e : Term V) (m : ℕ) (hm : 1 < m) (hn : m ≤ occurrences e) : HasCut m e := by
  induction e with
  | var i => change m ≤ 1 at hn; omega
  | func o xs ih =>
    cases o <;> rw [node_ext] at hn ⊢ <;> exact cutNode _ xs ih hn

/-- Brent's second split in ordered syntax: the marked prefix lies strictly
below the threshold, its next actual sibling first takes it across. -/
theorem cut_path (p : Path V) (m : ℕ) (hm : 1 < m) (hn : m ≤ sideCount p + 1) :
    ∃ (inner : Path V) (f : Frame V) (outer : Path V),
      p = inner ++ f :: outer ∧ sideCount inner + 1 < m ∧
      m ≤ sideCount inner + 1 + occurrences f.side := by
  induction p using List.reverseRecOn with
  | nil => simp at hn; omega
  | append_singleton p f ih =>
    by_cases hx : m ≤ sideCount p + 1
    · obtain ⟨a, g, b, h, hl, hr⟩ := ih hx
      exact ⟨a, g, b ++ [f], by simp [h], hl, hr⟩
    · refine ⟨p, f, [], rfl, by omega, ?_⟩
      simp at hn
      omega

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

variable {V S : Type*} [CommSemiring S]

/-- The algebraic class of an ordered syntax frame. Only commutative operators
identify the two possible operand positions. -/
def Frame.pathOp (f : Frame V) : PathOp :=
  match f.op with
  | .plus => .plus
  | .times => .times
  | .quot => if f.holeFirst then .holeDivSide else .sideDivHole

def asVec (x : S × S) : Fin 2 → S := ![x.1, x.2]

theorem realize_node (op : Op 2) (x y : Term V) (v : V → S × S) :
    (node op x y).realize v = homogeneous op ![x.realize v, y.realize v] := by
  unfold node; exact FirstOrder.Language.Term.realize_functions_apply₂

/-- Matrix arithmetic implements each actual ordered syntactic frame. -/
theorem Frame.matrix_insert (f : Frame V) (x : Term V) (v : V → S × S) :
    (pathMatrix f.pathOp (f.side.realize v)).mulVec (asVec (x.realize v)) =
      asVec ((f.insert x).realize v) := by
  rw [asVec, pathMatrix_mulVec]
  rcases f with ⟨o, h, s⟩
  cases o <;> cases h <;>
    ext i <;> fin_cases i <;>
    simp [Frame.pathOp, Frame.insert, asVec, pathAction, realize_node, homogeneous] <;> ring

/-- Ordered product of the one-step projective matrices along the path. -/
def contextMatrix (v : V → S × S) : Path V → Matrix (Fin 2) (Fin 2) S
  | [] => 1
  | f :: p => contextMatrix v p * pathMatrix f.pathOp (f.side.realize v)

@[simp] theorem contextMatrix_append (v : V → S × S) (p q : Path V) :
    contextMatrix v (p ++ q) = contextMatrix v q * contextMatrix v p := by
  induction p with
  | nil => simp [contextMatrix]
  | cons f p ih => simp [contextMatrix, ih, mul_assoc]

/-- At every size, the actual source instantiated with a term equals the
two-coordinate action of its complete, ordered context matrix. -/
theorem contextMatrix_plug (v : V → S × S) (p : Path V) (x : Term V) :
    (contextMatrix v p).mulVec (asVec (x.realize v)) = asVec ((plug p x).realize v) := by
  induction p generalizing x with
  | nil => simp [contextMatrix]
  | cons f p ih =>
    change ((contextMatrix v p) * pathMatrix f.pathOp (f.side.realize v)).mulVec _ =
      asVec ((plug p (f.insert x)).realize v)
    rw [← Matrix.mulVec_mulVec, Frame.matrix_insert, ih]

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
