module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Seven-variable quadratics with product weights

The first five variables are differenced. The last two test linear constraints on
the shift. The open conditions below only involve coefficients of degree two.
-/

@[expose] public section

open Matrix Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

abbrev I := Fin 5
abbrev V (R : Type) := I → R
abbrev Pts (R : Type) := V R × R × R

/-- Coefficients of an integral quadratic in five plus two variables.
The constant term can be moved to the right-hand side. -/
structure Form where
  m : I → V ℤ
  a : V ℤ
  b : V ℤ
  lin : V ℤ
  yy : ℤ
  yz : ℤ
  zz : ℤ
  y : ℤ
  z : ℤ

variable (Q : Form)

def row {R : Type} [CommRing R] (l : V ℤ) (x : V R) : R := ∑ i, (l i : R) * x i

def Form.eval {R : Type} [CommRing R] (p : Pts R) : R :=
  (∑ i, p.1 i * row (Q.m i) p.1) +
  row Q.lin p.1 + p.2.1 * row Q.a p.1 + p.2.2 * row Q.b p.1 +
  (Q.yy * p.2.1 * p.2.1 + Q.yz * p.2.1 * p.2.2 + Q.zz * p.2.2 * p.2.2 +
    Q.y * p.2.1 + Q.z * p.2.2)

def L (i : I) : V ℤ := Pi.single i 1
def Form.N (i : I) : V ℤ := fun j ↦ Q.m i j + Q.m j i

def Form.frame (l m n : V ℤ) : Matrix I I ℤ := Matrix.of ![l, m, n, Q.a, Q.b]
def Form.pair (i j : I) := Q.frame (L i) (L j) (Q.N i)
def Form.first (f : I → V ℤ) := Q.frame (f 0) (f 1) (f 2)

/-- Coordinates on the first three rows modulo the last two,
multiplied by the determinant of the frame. -/
def Form.coord (f : I → V ℤ) (k : I) : V ℤ :=
  f k ᵥ* (Q.first f).adjugate

/-- The two comparison rows have different relative dilations. -/
def Form.separates (i j : I) : Prop :=
  Q.coord L 3 i * Q.coord Q.N 3 j * Q.coord Q.N 4 i * Q.coord L 4 j ≠
  Q.coord Q.N 3 i * Q.coord L 3 j * Q.coord L 4 i * Q.coord Q.N 4 j

/-- Finitely many polynomial nonvanishings. -/
structure Form.Generic : Prop where
  pair_det : ∀ i j, i ≠ j → (Q.pair i j).det ≠ 0
  pair_coeff : ∀ i j, i ≠ j → (Q.N j ᵥ* (Q.pair i j).adjugate) 1 ≠ 0
  l_det : (Q.first L).det ≠ 0
  n_det : (Q.first Q.N).det ≠ 0
  l_coeff : ∀ k i : I, 3 ≤ k → i < 3 → Q.coord L k i ≠ 0
  n_coeff : ∀ k i : I, 3 ≤ k → i < 3 → Q.coord Q.N k i ≠ 0
  sep : ∀ i j : I, i < 3 → j < 3 → i ≠ j → Q.separates i j

def box (A : Finset ℤ) : Finset (Pts ℤ) :=
  Fintype.piFinset (fun _ : I ↦ A) ×ˢ A ×ˢ A

def reps (A : Finset ℤ) (n : ℤ) : ℕ := #{p ∈ box A | Q.eval p = n}

def interval (X : ℕ) := Icc (1 : ℤ) X

/-- Test the balanced indicator on each residue class up to any cutoff. -/
def UniformAP (A : Finset ℤ) (X : ℕ) (δ : ℝ) : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (r t : ℤ),
    |∑ x ∈ (interval X).filter (fun x ↦ x ≤ t ∧ x ≡ r [ZMOD d]),
        ((if x ∈ A then 1 else 0 : ℝ) - (A.card : ℝ) / X)| ≤ δ * X

/-- Unnormalised complete sum at numerator `r`. -/
def complete {q : ℕ} [NeZero q] (f : I → ZMod q → ℂ) (g h : ZMod q → ℂ)
    (r : ZMod q) : ℂ :=
  ∑ p : Pts (ZMod q), ZMod.stdAddChar (r * Q.eval p) *
    ((∏ i, f i (p.1 i)) * g p.2.1 * h p.2.2)


/-- Green's Problem 99(i). Progression discrepancy suffices, uniformly in the level. -/
def Claim.seven_variables : Prop :=
  ∀ (Q : Form), Q.Generic → ∀ (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℕ), 0 < X → ∀ A ⊆ interval X,
      UniformAP A X δ → ∀ n : ℤ,
        |(reps Q A n : ℝ) - ((A.card : ℝ) / X) ^ 7 * reps Q (interval X) n| ≤
          ε * (X : ℝ) ^ 5

end TruthMines.Results.SevenQuadratics
