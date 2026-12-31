module

public import TruthMines.Results.LargeAlphabetDeletion.Statement
public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for large-alphabet capacity of multiple deletion traces

Uses the shared Core finite experiment and deletion probability. Declares `Mark`,
`Frames`, `Views`, `Parameter.weight`, `Parameter.column`,
`Parameter.masks`, `front`, `put`, `read`, `Skeleton`, `shape`, `Parameter.given`,
`Source`, `Parameter.output`, `Parameter.information`, `Parameter.block`,
`Parameter.capacity`, `Parameter.skeleton`, `Parameter.alignmentRate`,
`Parameter.base`, `Parameter.growth`, `Parameter.slope`, and the headline claims
`Claim.capacity_limit` and `Claim.capacity_many`.
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real Filter Topology LargeAlphabetDeletion
open TruthMines.Core.InformationTheory.DeletionChannel.Trace.Parameter (bit bit_pos bit_sum)

variable {α β : Type} {q t n : ℕ}

def entropy (P : Experiment α) := P.E (fun a => -log (P.mass a))

abbrev Mark (t : ℕ) := Fin t → Bool
abbrev Frames (t : ℕ) := List (Mark t)
abbrev Views (t : ℕ) (α : Type) := Fin t → List α

def front (b : Bool) (x : α) (y : List α) := if b then x::y else y

def put (a : Mark t) (x : α) (y : Views t α) : Views t α := fun i => front (a i) x (y i)

def read : Frames t → List α → Views t α
  | [], _ => fun _ => []
  | _::_, [] => fun _ => []
  | a::w, b::x => put a b (read w x)

abbrev Skeleton (t : ℕ) := Set (Views t ℕ)

/-- All markings of output slots by common-origin labels. This records
exactly which slots have to carry the same letter. -/
def shape (w : Frames t) : Skeleton t :=
  {y | ∃ x : List ℕ, x.length = w.length ∧ read w x = y}

structure Source (q n : ℕ) where
  dist : Experiment (Word q)
  size : ∀ x, 0 < dist.mass x → x.length = n

namespace Parameter

variable (p : Parameter)

def weight (a : Mark t) := ∏ i : Fin t, p.bit (a i)

lemma weight_pos (a : Mark t) : 0 < (Parameter.weight p) a :=
  prod_pos fun _ _ => p.bit_pos _

lemma weight_sum (t : ℕ) : ∑ a : Mark t, (Parameter.weight p) a = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin t => Bool)
    (fun _ b => p.bit b)
  rw [← show (∏ _i : Fin t, ∑ b : Bool, p.bit b) = ∑ a : Mark t, (Parameter.weight p) a from he]
  simp only [bit_sum,prod_const_one]

def column (t : ℕ) : Experiment (Mark t) :=
  law (Parameter.weight p) (fun a => ((Parameter.weight_pos p) a).le) ((Parameter.weight_sum p) t)

def masks (t n : ℕ) := sample ((Parameter.column p) t) n

def given (t : ℕ) (x : Word q) :=
  push ((Parameter.masks p) t x.length) (fun w => read w x)

def output (t : ℕ) (X : Source q n) := X.dist.bind ((Parameter.given p) t)

def information (t : ℕ) (X : Source q n) :=
  entropy ((Parameter.output p) t X) - X.dist.E (fun x => entropy ((Parameter.given p) t x))

def block (q t n : ℕ) := sSup (Set.range fun X : Source q n => (Parameter.information p) t X / n)

/-- Capacity in nats per source symbol with t independent reads. -/
def capacity (q t : ℕ) := sInf (Set.range fun n : ℕ => (Parameter.block p) q t (n+1))

def skeleton (t n : ℕ) := push ((Parameter.masks p) t n) shape

def alignmentRate (t : ℕ) :=
  sInf (Set.range fun n : ℕ => entropy ((Parameter.skeleton p) t (n+1)) / ((n:ℝ)+1))

def base := p.d * (2-p.d)

/-- A common exponential majorant for the error terms of the two bounds. -/
def growth := 4 * ((1-p.d)⁻¹)^3 + exp (priceOne p.d + priceTwo p.d)

def slope := (2 * log ((Parameter.growth p) / (Parameter.base p)))⁻¹

end Parameter

/-- Fixed, positive number of traces, with arbitrary fixed deletion probability
in (0,1). The infimum in the limit has explicit brackets in `alignment_bounds`. -/
def Claim.capacity_limit : Prop :=
  ∀ (p : Parameter) {t : ℕ}, 0 < t →
    Tendsto (fun q : ℕ => (1-p.d^t)*log q - (Parameter.capacity p) q t) atTop
      (𝓝 (-(t:ℝ)*noise p.d - (Parameter.alignmentRate p) t))

/-- Joint limit, with no requirement that T be monotone. -/
def Claim.capacity_many : Prop :=
  ∀ (p : Parameter) {T : ℕ → ℕ}, Tendsto T atTop atTop →
    (∀ᶠ q in atTop, (T q:ℝ) ≤ (Parameter.slope p) * log q) →
    Tendsto (fun q : ℕ =>
      ((1-p.d^(T q))*log q - (Parameter.capacity p) q (T q)) / (p.d*(2-p.d))^(T q))
      atTop (𝓝 (log 2))

end

end TruthMines.Results.MultiTrace
