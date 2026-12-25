module

public import TruthMines.Core.Algebra.PolynomialStrength
public import Mathlib.Basic.Complex.Basic

/-!
# Statements for Explicit Quartics with a Gap Between Strength and Border Strength

Declares the explicit quartic family `family K k` in `24k - 7` variables and
the claims `Claim.gap` (exact strength `4k`, border strength at most `3k` over
every characteristic-zero field) and `Claim.complex_quartic` (17-variable
complex quartic of strength 4 and border strength at most 3).
-/

@[expose] public noncomputable section

open Finset MvPolynomial TruthMines.Core.Algebra.PolynomialStrength.Quartic

namespace TruthMines.Results.BorderStrength

abbrev Form (I J K : Type) [Field K] := MvPolynomial (I ⊕ J) K

def square {I J K : Type} [Field K] (i : I) : Form I J K :=
  X (Sum.inl i) * X (Sum.inl i)

def aux {I J K : Type} [Field K] [Fintype J] (w : I → J → K) (i : I) : Form I J K :=
  ∑ j, C (w i j) * (X (Sum.inr j) * X (Sum.inr j))

def quartic {I J K : Type} [Field K] [Fintype I] [Fintype J] (w : I → J → K) : Form I J K :=
  ∑ i, square i * aux w i

def weights {I J K : Type} [Field K] {t : ℕ} (e : I ≃ Fin t) (v : J → K) (i : I) (j : J) : K :=
  v j ^ (e i).val

def size (k : ℕ) : ℕ := 4 * k + 4 * (4 * k - 1) - 3

abbrev Vars (k : ℕ) := (Fin k × Fin 4) ⊕ Fin (size k)

def family (K : Type) [Field K] (k : ℕ) : MvPolynomial (Vars k) K :=
  quartic (weights finProdFinEquiv (fun j : Fin (size k) => (j.val : K)))

/-- Over every characteristic-zero field `K` and every `k ≥ 1`, `family K k` is a
quartic form of exact strength `4k` and border strength at most `3k`. -/
def Claim.gap : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (k : ℕ), 0 < k →
    (family K k).IsHomogeneous 4 ∧ strength (family K k) = 4 * k ∧
      BorderAtMost (family K k) (3 * k)

/-- Explicit 17-variable complex quartic of strength 4 and border strength at most 3. -/
def Claim.complex_quartic : Prop :=
  Fintype.card (Vars 1) = 17 ∧ (family ℂ 1).IsHomogeneous 4 ∧
    strength (family ℂ 1) = 4 ∧ BorderAtMost (family ℂ 1) 3

end TruthMines.Results.BorderStrength
