module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

/-!
# Statements for Four-Dimensional Hard-Core Entropy at Activity One

Declares the layer-stack model, transfer matrix, positive majorant predicate,
four-dimensional box counts, entropy limit, and transfer-matrix upper bound
(`Claim.rate_tendsto`, `Claim.entropy_tendsto`, `Claim.entropy_bound`, `Claim.kappa_four_le`).
-/

@[expose] public section

namespace TruthMines.Results.HardCoreEntropy

open Finset Filter Matrix Topology
open scoped Classical

/-- A positive vector giving an entrywise upper bound on the transfer. -/
def Majorant {ι : Type} [Fintype ι] (A : Matrix ι ι ℕ) (b : ℕ) : Prop :=
  ∃ v : ι → ℕ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, A i j * v j ≤ b * v i

structure Layer where
  State : Type
  states : Fintype State
  ok : State → State → Prop
  symm : ∀ {x y}, ok x y → ok y x
  blank : State
  safe : ∀ x, ok blank x

attribute [instance] Layer.states

namespace Layer

variable (L : Layer)

def Fits (wrap : Bool) (n : ℕ) (f : Fin (n + 1) → L.State) : Prop :=
  (∀ i : Fin n, L.ok (f i.castSucc) (f i.succ)) ∧
  (wrap = true → L.ok (f (Fin.last n)) (f 0))

noncomputable def stack (wrap : Bool) (n : ℕ) : Layer where
  State := {f // L.Fits wrap n f}
  states := inferInstance
  ok f g := ∀ i, L.ok (f.1 i) (g.1 i)
  symm h i := L.symm (h i)
  blank := ⟨fun _ => L.blank, fun _ => L.safe _, fun _ => L.safe _⟩
  safe _ _ := L.safe _

abbrev count := Fintype.card L.State

noncomputable def transfer : Matrix L.State L.State ℕ :=
  Matrix.of fun x y => if L.ok x y then 1 else 0

noncomputable abbrev periodic (L : Layer) (n : ℕ) := L.stack true n

end Layer

open Layer

/-- Occupancy at one site, with neighboring occupied sites forbidden. -/
def site : Layer where
  State := Bool
  states := inferInstance
  ok x y := x = false ∨ y = false
  symm := Or.symm
  blank := false
  safe _ := Or.inl rfl

/-- Independent sets on a four-dimensional box with coordinates 0,...,n. -/
noncomputable def box (b : Bool) (n : ℕ) :=
  (((site.stack b n).stack b n).stack b n).stack b n

/-- The cross-section, a 4 by 4 by 4 periodic grid. -/
noncomputable def torus := ((site.periodic 3).periodic 3).periodic 3

noncomputable section

/-- Natural logarithm of the number of independent sets per site. -/
def rate (n : ℕ) : ℝ := Real.log (box false n).count / (n + 1 : ℝ) ^ 4

/-- Growth constant of the hard-core model on the four-dimensional lattice. -/
def entropyConstant : ℝ := Real.exp (⨅ n, rate n)

/-- The per-site log-count converges to its infimum. -/
def Claim.rate_tendsto : Prop :=
  Tendsto rate atTop (𝓝 (⨅ n, rate n))

/-- The per-site hard-core growth sequence converges to `entropyConstant`. -/
def Claim.entropy_tendsto : Prop :=
  Tendsto (fun n : ℕ => Real.exp (Real.log (box false n).count / (n + 1 : ℝ) ^ 4))
    atTop (𝓝 entropyConstant)

/-- A positive integer majorant on the 4×4×4 periodic torus transfer matrix bounds
the four-dimensional hard-core entropy from above. -/
def Claim.entropy_bound : Prop :=
  ∀ {b : ℕ}, Majorant torus.transfer b → 0 < b → (⨅ n, rate n) ≤ Real.log b / 64

/-- Reduction of the numerical bound `kappa_4 ≤ 1.41769852873` to a finite majorant
witness on the 4×4×4 periodic torus. -/
def Claim.kappa_four_le : Prop :=
  Majorant torus.transfer 5027694421 → entropyConstant ≤ 141769852873 / 100000000000

end

end TruthMines.Results.HardCoreEntropy
