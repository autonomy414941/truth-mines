import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Depth-Three Bounded-Fan-In Circuits for Inner Product

Clean-room definitions for depth-three `OR ∘ AND ∘ OR_k` (`Σ_3^k`) Boolean circuits
computing the `2n`-variable Inner Product modulo 2 function
`IP_n(x_1, …, x_n, y_1, …, y_n) = ⨁_{i=1}^n (x_i ∧ y_i)`.
-/

namespace TruthMines.InnerProductDepthThree

/-- The `2n` input variables of `IP_n`: `(i, false)` represents `x_i` and
`(i, true)` represents `y_i`. -/
abbrev CoordVar (n : ℕ) : Type := Fin n × Bool

/-- A Boolean truth assignment to the `2n` variables of `IP_n`. -/
abbrev Assign (n : ℕ) : Type := CoordVar n → Bool

/-- A Boolean literal `(v, pol)` evaluating to `true` iff `z v = pol`. -/
abbrev Literal (n : ℕ) : Type := CoordVar n × Bool

/-- A bottom `OR` gate represented as a finite set of literals. -/
abbrev Clause (n : ℕ) : Type := Finset (Literal n)

/-- A middle `AND` gate (CNF formula) represented as a finite set of clauses. -/
abbrev CNF (n : ℕ) : Type := Finset (Clause n)

/-- A depth-three `OR ∘ AND ∘ OR` (`Σ_3`) circuit represented as a top `OR` over CNFs.
Its top fan-in (`Size_3^k` in Gurumukhani–Kleber–Paturi–Rosin–Talebanfard, CCC 2026)
is `C.length`. -/
abbrev Sigma3Circuit (n : ℕ) : Type := List (CNF n)

/-- The `2n`-variable Inner Product modulo 2 function `IP_n(x, y) = ⨁_{i=1}^n x_i y_i`. -/
def innerProduct (n : ℕ) (z : Assign n) : Bool :=
  (Finset.univ.filter (fun i : Fin n => (z (i, false) && z (i, true)) = true)).card % 2 == 1

/-- Evaluation of a literal `(v, pol)` under assignment `z`. -/
def Literal.eval {n : ℕ} (lit : Literal n) (z : Assign n) : Bool :=
  z lit.1 == lit.2

/-- Evaluation of a bottom `OR` clause under assignment `z`. -/
def Clause.eval {n : ℕ} (c : Clause n) (z : Assign n) : Bool :=
  (c.filter (fun lit => Literal.eval lit z = true)).card != 0

/-- Evaluation of a CNF formula under assignment `z`. -/
def CNF.eval {n : ℕ} (F : CNF n) (z : Assign n) : Bool :=
  (F.filter (fun c => Clause.eval c z = false)).card == 0

/-- Evaluation of a `Σ_3` circuit under assignment `z`. -/
def Sigma3Circuit.eval {n : ℕ} (C : Sigma3Circuit n) (z : Assign n) : Bool :=
  C.any (fun F => CNF.eval F z)

/-- A CNF formula is a `k`-CNF if every bottom `OR` clause has fan-in at most `k`. -/
def CNF.IsKCNF {n : ℕ} (k : ℕ) (F : CNF n) : Prop :=
  ∀ c ∈ F, c.card ≤ k

/-- A `Σ_3` circuit belongs to `Σ_3^k` if every constituent CNF is a `k`-CNF. -/
def Sigma3Circuit.IsSigma3K {n : ℕ} (k : ℕ) (C : Sigma3Circuit n) : Prop :=
  ∀ F ∈ C, CNF.IsKCNF k F

/-- Correctness predicate: `C` computes `IP_n` on all `2^(2n)` assignments. -/
def Sigma3Circuit.ComputesIP (n : ℕ) (C : Sigma3Circuit n) : Prop :=
  ∀ z : Assign n, Sigma3Circuit.eval C z = innerProduct n z

end TruthMines.InnerProductDepthThree
