module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedDefinitions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Statement: Integral Fröberg flags in five and six variables

States the five headline theorems for integral Fröberg flags over every field
and their simultaneous principal open sets over `ℤ`:

1. `Claim.five_variable_sextics`: finite `BlockTests` on `sextics` implies `Universal`.
2. `Claim.five_variable_septics`: finite `BlockTests` on `septics` implies `Universal`.
3. `Claim.six_variable_quintics`: finite `BlockTests` on `quintics` implies `Universal`.
4. `Claim.universal_exists_tuple`: extracting a homogeneous `r`-tuple over any field `K`.
5. `Claim.universal_finite_open`: restricting `Universal` to a principal open in the
   coefficient space of exactly `r` forms.
-/

@[expose] public section

namespace TruthMines.Results.FrobergIntegralFlags

open TruthMines.Core.Algebra.ArtinianMinorEngine MvPolynomial Module Matrix
open scoped Matrix

universe u

noncomputable section

variable {n d : ℕ} {R : Type*} [CommRing R] {K : Type*} [Field K]

def takeForms {R : Type*} [CommSemiring R] (F : ℕ → MvPolynomial (Fin n) R) (r : ℕ) :
    Fin r → MvPolynomial (Fin n) R := fun i => F i.val

structure Test where
  r : ℕ
  j : ℕ
  bound : ℕ
  deriving DecidableEq, Repr

/-- Variables are indexed by generator number and degree-`d` monomial.
Every polynomial in these variables uses just finitely many of them. -/
abbrev Vars (n d : ℕ) := ℕ × ↥(exps n d)

/-- Coefficient coordinates on the space of sequences of degree-`d` forms. -/
def forms (c : Vars n d → R) (i : ℕ) : MvPolynomial (Fin n) R :=
  ∑ v ∈ (exps n d).attach, monomial v.1 (c (i, v))

abbrev Rows (n : ℕ) (t : Test) := ↥(exps n t.j)
abbrev Cols (n d : ℕ) (t : Test) := Fin t.r × ↥(exps n (t.j - d))

def matrix (c : Vars n d → R) (t : Test) : Matrix (Rows n t) (Cols n d t) R :=
  Matrix.of fun w col => ∑ v ∈ (exps n d).attach,
    if col.2.1 + v.1 = w.1 then c (col.1.val, v) else 0

def size (n : ℕ) (t : Test) := dim n t.j - t.bound

def Universal (w : Vars n d → ℤ) : Prop :=
  ∃ Δ : MvPolynomial (Vars n d) ℤ, eval w Δ = 1 ∧
    ∀ (L : Type u) [Field L] (c : Vars n d → L),
      eval₂Hom (Int.castRingHom L) c Δ ≠ 0 →
      ∀ r j, hilbert (takeForms (forms c) r) j = frobergPredictedHilbert n d r j

/-- Coefficient space of exactly `r` forms. -/
abbrev PrefixVars (n d r : ℕ) := Fin r × ↥(exps n d)

def tuple {r : ℕ} (c : PrefixVars n d r → R) (i : Fin r) : MvPolynomial (Fin n) R :=
  ∑ v ∈ (exps n d).attach, monomial v.1 (c (i, v))

def ShortColumns {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (D : ℤ) : Prop :=
  ∃ (T : Matrix (Fin m) (Fin m) ℤ) (L : ℤ), T.IsUpperTriangular ∧
    (∀ i, T i i = L) ∧ (∏ i, ∑ j, (B * T) j i ^ 2) < (2 * D * L ^ m) ^ 2

/-- Finite data checked for an oriented rectangular block. The equality
with right hand side 1 expresses `gcd(D, x₁, ..., xₘ) = 1`. -/
def Solve {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ) : Prop :=
  ∃ (D : ℤ) (x : Fin m → ℤ), 0 < D ∧ B *ᵥ x = D • b ∧
    (∃ (a : ℤ) (z : Fin m → ℤ), a * D + ∑ i, z i * x i = 1) ∧
    B.det ≠ 0 ∧ ShortColumns B D

/-- Pick a submatrix and add a sum of other columns. -/
def Rectangular {R C : Type} (A : Matrix R C ℤ) (m : ℕ) : Prop :=
  ∃ (r : Fin m → R) (c : Fin m → C) (extra : Finset C),
    Solve (A.submatrix r c) (∑ k ∈ extra, fun i => A (r i) k)

/-- The empty minor and the square cases use the right inverse branch.
Rectangular blocks can be checked in either orientation. -/
def Block {R C : Type} (A : Matrix R C ℤ) (m : ℕ) : Prop :=
  (∃ (r : Fin m → R) (c : Fin m → C) (Y : Matrix (Fin m) (Fin m) ℤ),
    A.submatrix r c * Y = 1) ∨ Rectangular A m ∨ Rectangular Aᵀ m

/-- The selected pure power columns are unit vectors on the first row
set and zero on the second. The block on the second row set is much smaller
than the full Macaulay matrix. -/
def Compressed {R C : Type} (M : Matrix R C ℤ) (k : ℕ) : Prop :=
  ∃ (e m a b : ℕ) (u : Fin e → R) (v : Fin e → C) (w : Fin a → R) (x : Fin b → C),
    e + m = k ∧ M.submatrix u v = 1 ∧ M.submatrix w v = 0 ∧
    Block (M.submatrix w x) m

/-- Finite certificate interface. Each test can be checked using just
the displayed integer entries, unit columns, and the reduced block. -/
def BlockTests {n d : ℕ} (w : Vars n d → ℤ) (T : List Test) : Prop :=
  ∀ t ∈ T, d ≤ t.j ∧ Compressed (matrix w t) (size n t)

def sextics : List Test := [
  ⟨210, 6, 0⟩, ⟨66, 7, 0⟩, ⟨33, 8, 0⟩, ⟨20, 9, 15⟩,
  ⟨21, 9, 0⟩, ⟨14, 10, 21⟩, ⟨15, 10, 0⟩, ⟨10, 11, 105⟩,
  ⟨11, 11, 0⟩, ⟨8, 12, 168⟩, ⟨9, 12, 0⟩, ⟨7, 13, 175⟩,
  ⟨8, 13, 0⟩, ⟨6, 14, 315⟩, ⟨7, 14, 0⟩, ⟨6, 15, 111⟩,
  ⟨5, 16, 540⟩, ⟨6, 16, 0⟩, ⟨5, 17, 420⟩, ⟨5, 18, 305⟩,
  ⟨5, 19, 205⟩, ⟨5, 20, 126⟩, ⟨5, 21, 70⟩, ⟨5, 22, 35⟩,
  ⟨5, 23, 15⟩, ⟨5, 24, 5⟩, ⟨5, 25, 1⟩, ⟨5, 26, 0⟩]

def septics : List Test := [
  ⟨330, 7, 0⟩, ⟨99, 8, 0⟩, ⟨47, 9, 10⟩, ⟨48, 9, 0⟩,
  ⟨28, 10, 21⟩, ⟨29, 10, 0⟩, ⟨19, 11, 35⟩, ⟨20, 11, 0⟩,
  ⟨14, 12, 56⟩, ⟨15, 12, 0⟩, ⟨11, 13, 70⟩, ⟨12, 13, 0⟩,
  ⟨9, 14, 126⟩, ⟨10, 14, 0⟩, ⟨8, 15, 56⟩, ⟨9, 15, 0⟩,
  ⟨7, 16, 155⟩, ⟨8, 16, 0⟩, ⟨6, 17, 504⟩, ⟨7, 17, 0⟩,
  ⟨6, 18, 175⟩, ⟨5, 19, 1015⟩, ⟨6, 19, 0⟩, ⟨5, 20, 826⟩,
  ⟨5, 21, 640⟩, ⟨5, 22, 470⟩, ⟨5, 23, 325⟩, ⟨5, 24, 210⟩,
  ⟨5, 25, 126⟩, ⟨5, 26, 70⟩, ⟨5, 27, 35⟩, ⟨5, 28, 15⟩,
  ⟨5, 29, 5⟩, ⟨5, 30, 1⟩, ⟨5, 31, 0⟩]

def quintics : List Test := [
  ⟨252, 5, 0⟩, ⟨77, 6, 0⟩, ⟨37, 7, 15⟩, ⟨38, 7, 0⟩,
  ⟨22, 8, 55⟩, ⟨23, 8, 0⟩, ⟨15, 9, 112⟩, ⟨16, 9, 0⟩,
  ⟨12, 10, 45⟩, ⟨13, 10, 0⟩, ⟨10, 11, 18⟩, ⟨11, 11, 0⟩,
  ⟨8, 12, 440⟩, ⟨9, 12, 0⟩, ⟨7, 13, 735⟩, ⟨8, 13, 0⟩,
  ⟨7, 14, 260⟩, ⟨6, 15, 1246⟩, ⟨7, 15, 0⟩, ⟨6, 16, 951⟩,
  ⟨6, 17, 666⟩, ⟨6, 18, 426⟩, ⟨6, 19, 246⟩, ⟨6, 20, 126⟩,
  ⟨6, 21, 56⟩, ⟨6, 22, 21⟩, ⟨6, 23, 6⟩, ⟨6, 24, 1⟩,
  ⟨6, 25, 0⟩]

def Claim.five_variable_sextics : Prop :=
  ∀ {w : Vars 5 6 → ℤ}, BlockTests w sextics → Universal.{u} w

def Claim.five_variable_septics : Prop :=
  ∀ {w : Vars 5 7 → ℤ}, BlockTests w septics → Universal.{u} w

def Claim.six_variable_quintics : Prop :=
  ∀ {w : Vars 6 5 → ℤ}, BlockTests w quintics → Universal.{u} w

def Claim.universal_exists_tuple : Prop :=
  ∀ {n d : ℕ} {w : Vars n d → ℤ}, Universal.{u} w →
    ∀ (K : Type u) [Field K] (r : ℕ),
      ∃ F : Fin r → MvPolynomial (Fin n) K,
        (∀ i, (F i).IsHomogeneous d) ∧
        ∀ j, hilbert F j = frobergPredictedHilbert n d r j

def Claim.universal_finite_open : Prop :=
  ∀ {n d : ℕ} {w : Vars n d → ℤ}, Universal.{u} w → ∀ (r : ℕ),
    ∃ Δ : MvPolynomial (PrefixVars n d r) ℤ,
      eval (fun x => w (x.1.val, x.2)) Δ = 1 ∧
      ∀ (L : Type u) [Field L] (c : PrefixVars n d r → L),
        eval₂Hom (Int.castRingHom L) c Δ ≠ 0 →
        ∀ j, hilbert (tuple c) j = frobergPredictedHilbert n d r j

end

end TruthMines.Results.FrobergIntegralFlags
