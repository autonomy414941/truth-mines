module

public import TruthMines.Results.LargeAlphabetDeletion.Statement
public import TruthMines.Results.RepeatChannel.Statement
public import TruthMines.Results.MultiTrace.Statement
public import TruthMines.Results.AverageTrace.Statement

/-!
# Statements for sparse population recovery from deletion traces

Declares `Population`, `Sparse`, `tv`, `draw`, `channel`, `Pattern`, `Query`,
`patterns`, `queries`, `agrees`, `feature`, `Table`, `Fits`, `empirical`,
`Consistent`, and the headline claim `Claim.population_recovery`.
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding channel
open RepeatChannel hiding rate
open Finset Real Filter MultiTrace AverageTrace

variable {n k : ℕ}

/-- The probability simplex on the binary words of length n. -/
structure Population (n : ℕ) where
  mass : Bits → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  support : ∀ x, x.length ≠ n → mass x = 0
  normalized : ∑ x ∈ words 2 n, mass x = 1

def Sparse (P : Population n) (l : ℕ) :=
  ((words 2 n).filter fun x => 0 < P.mass x).card ≤ l

def tv (P Q : Population n) : ℝ :=
  (∑ x ∈ words 2 n, |P.mass x - Q.mass x|)/2

def draw (P : Population n) : Experiment Bits where
  E f := ∑ x ∈ words 2 n, P.mass x * f x
  const c := by rw [← sum_mul,P.normalized,one_mul]
  mono h := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (P.nonneg _)
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  finite := ⟨words 2 n,fun _ _ h => sum_congr rfl fun x hx => by rw [h x hx]⟩

/-- Each observation draws a new source word and deletes its bits independently. -/
def channel (p : Parameter) (P : Population n) : Experiment Bits :=
  (draw P).bind (trace p)

abbrev Pattern := List (ℕ × Sym)
abbrev Query := ℕ × Pattern

def patterns (n : ℕ) : ℕ → Finset Pattern
  | 0 => {[]}
  | k+1 => insert [] (((range n ×ˢ (univ : Finset Sym)) ×ˢ patterns n k).image
      fun t => t.1 :: t.2)

def queries (n k : ℕ) := range (n+1) ×ˢ patterns n k

def agrees (U : Pattern) (x : Bits) : Prop := ∀ a ∈ U, x[a.1]? = some a.2

/-- An indicator that the output has a specified length and agrees with a bit pattern. -/
def feature (q : Query) (x : Bits) := flag (x.length = q.1 ∧ agrees q.2 x)

abbrev Table (n k : ℕ) := ↥(queries n k) → ℝ

/-- Fitting is a system of linear inequalities over the entire simplex. -/
def Fits (p : Parameter) (P : Population n) (k : ℕ) (δ : ℝ) (A : Table n k) :=
  ∀ q, |A q - (channel p P).E (feature q.val)| ≤ δ

def empirical (n k m : ℕ) (u : List Bits) : Table n k :=
  fun q => total (feature q.val) u / (m:ℝ)

/-- A decoder may choose any feasible population, without any support constraint. -/
def Consistent (p : Parameter) (δ : ℝ) (D : Table n k → Population n) :=
  ∀ A, (∃ Q : Population n, Fits p Q k δ A) → Fits p (D A) k δ A

/-- Uniform recovery of sparse populations using joint probabilities involving only
the output length and O(ℓ log³ n) bits. Even a dense distribution consistent with
the same approximate measurements must be close in total variation. -/
def Claim.population_recovery : Prop :=
  ∀ (p : Parameter),
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 0 < l → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m k : ℕ) (δ : ℝ) (D : Table n k → Population n),
        0 < m ∧ (m:ℝ) ≤ exp (244*(l:ℝ)^2*(log n)^131)/ε^2 ∧
        (k:ℝ) ≤ 128002*l*(log n)^3 ∧ δ = ε*exp (-(80*(l:ℝ)^2*(log n)^131)) ∧
        Consistent p δ D ∧
        ∀ P : Population n, Sparse P l →
          (∀ (A : Table n k) (Q : Population n), Fits p P k δ A → Fits p Q k δ A →
            tv P Q ≤ ε) ∧
          prob (sample (channel p P) m) (fun u => ε < tv P (D (empirical n k m u))) ≤
            exp (-(n:ℝ))

end

end TruthMines.Results.PopulationTrace
