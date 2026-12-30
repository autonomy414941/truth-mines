module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Nat.Choose.Basic

/-!
The matrix of Greither, Kataoka and Kurihara (arXiv:2006.05667, §4.4).
Pure cubes and squares have been removed from the third differential.
The first claim is Conjecture 4.12 over general commutative rings. The
second gives universal triangular witnesses. The last gives the numerator
of the fractional ideal in Conjecture 4.13 after multiplication by T^(r-1).
-/

@[expose] public section

namespace TruthMines.Results.IwasawaSyzygyMinors

noncomputable section

abbrev Edge (r : ℕ) := { q : Fin r × Fin r // q.1 < q.2 }

inductive Row (r : ℕ) where
  | norm (i j : Fin r) (h : i ≠ j)
  | face (i j k : Fin r) (h : i < j) (h' : j < k)

variable {r : ℕ} {R : Type} [CommRing R]

def incidence (ν τ : Fin r → R) (u : Row r) (q : Edge r) : R :=
  match u with
  | .norm i j _ => if q.val = (i,j) ∨ q.val = (j,i) then ν i else 0
  | .face i j k _ _ =>
    if q.val = (j,k) then τ i else if q.val = (i,k) then -τ j else
      if q.val = (i,j) then τ k else 0

def differential (ν τ : Fin r → R) : Matrix (Row r) (Edge r) R :=
  Matrix.of (incidence ν τ)

/-- Ideal of all order-e minors. Empty families generate the zero ideal. -/
def idealOfMinors {ι κ : Type} (A : Matrix ι κ R) (e : ℕ) : Ideal R :=
  Ideal.span {x | ∃ (u : Fin e ↪ ι) (v : Fin e ↪ κ), x = (A.submatrix u v).det}

def valMonomial (ν τ : Fin r → R) (a b : Fin r → ℕ) : R :=
  ∏ i, (ν i ^ a i * τ i ^ b i)

/-- For each cardinality the largest left hand side uses the largest
exponents. This is admissibility in Definition 4.9, without sorting.
The final inequality is the lower bound on the number of distinct norms. -/
def allowed (e : ℕ) (a b : Fin r → ℕ) : Prop :=
  (∑ i, (a i + b i)) = e ∧
  (∀ i, a i = 0 ∨ b i = 0) ∧
  (∀ U : Finset (Fin r),
    (∑ i ∈ U, a i) + (r - U.card).choose 2 ≤ r.choose 2) ∧
  r + e ≤ r.choose 2 + 1 + (Finset.univ.filter (fun i => 0 < a i)).card

def monomialIdeal (ν τ : Fin r → R) (e : ℕ) : Ideal R :=
  Ideal.span {x | ∃ a b : Fin r → ℕ, allowed e a b ∧ x = valMonomial ν τ a b}

/-- Conjecture 4.12, with no additional group-ring identities required. -/
def Claim.minors : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (R : Type) [CommRing R] (ν τ : Fin r → R),
    (∀ i, ν i * τ i = 0) → ∀ e : ℕ,
      idealOfMinors (differential ν τ) e = monomialIdeal ν τ e

/-- Witness order is independent of the ring and of all the entries. -/
def Claim.triangular : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (e : ℕ) (a b : Fin r → ℕ), allowed e a b →
    ∃ (u : Fin e ↪ Row r) (v : Fin e ↪ Edge r),
      ∀ (R : Type) [CommRing R] (ν τ : Fin r → R),
        (∀ i j, i < j → incidence ν τ (u i) (v j) = 0) ∧
        (let z := ∏ i, incidence ν τ (u i) (v i)
         z = valMonomial ν τ a b ∨ z = -valMonomial ν τ a b)

/-- Stack a scalar identity block below the relation matrix. -/
def relations (ν τ : Fin r → R) (T : R) :
    Matrix (Row r ⊕ Edge r) (Edge r) R :=
  Matrix.of (fun u v => Sum.elim (fun w => incidence ν τ w v)
    (fun w => if w = v then T else 0) u)

def numerator (ν τ : Fin r → R) (T : R) : Ideal R :=
  Ideal.span {x | ∃ (e : ℕ) (a b : Fin r → ℕ), e ≤ r.choose 2 ∧ allowed e a b ∧
    x = T ^ (r.choose 2 - e) * valMonomial ν τ a b}

/-- The cleared form of the generator formula (GKK (4.3) and Conjecture 4.13).
This polynomial identity holds even when T is a zero divisor. -/
def Claim.shiftedNumerator : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (R : Type) [CommRing R] (ν τ : Fin r → R),
    (∀ i, ν i * τ i = 0) → ∀ T : R,
      idealOfMinors (relations ν τ T) (r.choose 2) = numerator ν τ T

end
end TruthMines.Results.IwasawaSyzygyMinors
