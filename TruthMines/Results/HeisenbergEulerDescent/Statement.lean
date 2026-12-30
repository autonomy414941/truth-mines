module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.Ring

/-!
Finite integral determinant claims. The first uses coefficient arrays for
the shift representation of an extraspecial group. The second tests the
actual degree-18 polynomial at 7 in all representations of H × C_(3^N).
The arithmetic construction of the fields and motive is in arithmetic.md.
-/

@[expose] public section

namespace TruthMines.Results.HeisenbergEulerDescent

open scoped Padic Matrix
open Polynomial

noncomputable section

/-- Coefficients in the cyclic direction, before adjoining the central root. -/
abbrev Coeff (p N : ℕ) [Fact p.Prime] :=
  AddMonoidAlgebra ℤ_[p] (ZMod (p ^ N))

/-- The full tensor product with the p-th cyclotomic ring. -/
abbrev Block (p N : ℕ) [Fact p.Prime] :=
  AdjoinRoot (cyclotomic p (Coeff p N))

def centralRoot (p N : ℕ) [Fact p.Prime] : Block p N :=
  AdjoinRoot.root (cyclotomic p (Coeff p N))

abbrev Vec (p r : ℕ) := Fin r → ZMod p

/-- Coefficients of x^a y^b z^c in the group ring, with the t-variable retained. -/
abbrev Coefficients (p r N : ℕ) [Fact p.Prime] :=
  Vec p r → Vec p r → ZMod p → Coeff p N

/-- Reduction to the identity after killing z. This also forces a unit
since the kernel of the central quotient is in the Jacobson radical. -/
def Normalized {p r N : ℕ} [Fact p.Prime] (f : Coefficients p r N) : Prop :=
  ∀ a b, (∑ c, f a b c) = if a = 0 ∧ b = 0 then 1 else 0

/-- Column v goes to v+a under x^a, with the phase from y^b z^c. -/
def shiftMatrix {p r N : ℕ} [Fact p.Prime] (f : Coefficients p r N) :
    Matrix (Vec p r) (Vec p r) (Block p N) :=
  fun u v => ∑ b : Vec p r, ∑ c : ZMod p,
    AdjoinRoot.of (cyclotomic p (Coeff p N)) (f (u - v) b c) *
      centralRoot p N ^ (c - ∑ i, b i * v i).val

/-- Exact image, in both directions, for any cyclic layer and any rank. -/
def Claim.normalizedImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (r N : ℕ), 0 < r → ∀ s : Block p N,
    (∃ f : Coefficients p r N, Normalized f ∧ (shiftMatrix f).det = s) ↔
    (∃ b : Block p N, s = 1 + (p : Block p N) ^ r * (centralRoot p N - 1) * b)

/-- Coordinates x^a y^b z^c t^d with xy = z yx. -/
@[ext] structure Tower (N : ℕ) where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod (3 ^ N)

namespace Tower

variable {N : ℕ}

def identity (N : ℕ) : Tower N := ⟨0, 0, 0, 0⟩

def prod (u v : Tower N) : Tower N :=
  ⟨u.a + v.a, u.b + v.b, u.c + v.c - u.b * v.a, u.d + v.d⟩

def inverse (u : Tower N) : Tower N :=
  ⟨-u.a, -u.b, -u.c - u.b * u.a, -u.d⟩

instance : Group (Tower N) where
  one := identity N
  mul := prod
  inv := inverse
  mul_assoc u v w := by
    change prod (prod u v) w = prod u (prod v w)
    apply Tower.ext <;> dsimp [prod] <;> ring
  one_mul u := by
    change prod (identity N) u = u
    apply Tower.ext <;> dsimp [prod, identity] <;> ring
  mul_one u := by
    change prod u (identity N) = u
    apply Tower.ext <;> dsimp [prod, identity] <;> ring
  inv_mul_cancel u := by
    change prod (inverse u) u = identity N
    apply Tower.ext <;> dsimp [prod, inverse, identity] <;> ring

def x (N : ℕ) : Tower N := ⟨1, 0, 0, 0⟩
def z (N : ℕ) : Tower N := ⟨0, 0, 1, 0⟩
def t (N : ℕ) : Tower N := ⟨0, 0, 0, 1⟩

instance : Finite (Tower N) :=
  Finite.of_injective (fun u : Tower N => (u.a, u.b, u.c, u.d)) (by
    intro u v h
    simp only [Prod.mk.injEq] at h
    exact Tower.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

end Tower

abbrev Ω := AlgebraicClosure ℚ_[3]

/-- Power sums of the roots of X² + 16744 X + 7^11. -/
def deltaPower : ℕ → ℤ
  | 0 => 2
  | 1 => -16744
  | n + 2 => -16744 * deltaPower (n + 1) - 7 ^ 11 * deltaPower n

/-- Product of the two geometric sums of degrees 9 at the two eigenvalues.
The diagonal terms and paired off-diagonal terms use integral coefficients. -/
def tensorEuler {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I Ω) :
    Matrix I I Ω :=
  ∑ i ∈ Finset.range 10,
    (((7 : Ω) ^ (11 * i)) • (A ^ (2 * i)) +
      ∑ j ∈ Finset.range i,
        (((7 : Ω) ^ (11 * j) * (deltaPower (i - j) : Ω)) • (A ^ (i + j))))

/-- Inverse Euler factor on inertia invariants. The complement contributes 1. -/
def eulerValue {N : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (n : ℤ) (g : Tower N) (ρ : Tower N → Matrix I I Ω) : Ω :=
  let X := ρ (Tower.x N)
  let e := (3 : Ω)⁻¹ • (1 + X + X ^ 2)
  (1 + (tensorEuler (((7 : Ω) ^ (-n)) • ρ g) - 1) * e).det

/-- The required k-th power of the quotient, with both denominators
and numerators explicitly required to be nonzero. -/
def Matches {N : ℕ} {I : Type} [Fintype I] [DecidableEq I] (n : ℤ) (k : ℕ)
    (ρ : Tower N → Matrix I I Ω) (u : Ω) : Prop :=
  let a := eulerValue n (Tower.z N * Tower.t N) ρ
  let b := eulerValue n ((Tower.z N)⁻¹ * Tower.t N) ρ
  a ≠ 0 ∧ b ≠ 0 ∧ u * b ^ k = a ^ k

/-- The determinant of a single integral group-ring unit on a representation. -/
def value {G R : Type} [Group G] [CommRing R] (ι : R →+* Ω)
    (u : (MonoidAlgebra R G)ˣ) {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) Ω) : Ω :=
  (u.val.coeff.sum fun g c => (ι c) • ρ g).det

def Lifts (N : ℕ) (n : ℤ) (k : ℕ) : Prop :=
  ∃ u : (MonoidAlgebra ℤ_[3] (Tower N))ˣ,
    ∀ (d : ℕ) (ρ : Tower N →* Matrix (Fin d) (Fin d) Ω),
      Matches n k ρ (value (algebraMap ℤ_[3] Ω) u ρ)

/-- A unit in the quotient lifts along the local group-ring surjection.
Use the original group and exactly the representations factoring through J. -/
def QuotientTests (N : ℕ) (n : ℤ) : Prop :=
  ∀ J : Subgroup (Tower N), J.Normal → J ≠ ⊥ →
    ∃ u : (MonoidAlgebra ℤ_[3] (Tower N))ˣ,
      ∀ (d : ℕ) (ρ : Tower N →* Matrix (Fin d) (Fin d) Ω),
        (∀ g ∈ J, ρ g = 1) → Matches n 1 ρ (value (algebraMap ℤ_[3] Ω) u ρ)

/-- An induced representation in a left-coset basis. -/
def induced {N : ℕ} (J : Subgroup (Tower N)) {d : ℕ}
    (ρ : J →* Matrix (Fin d) (Fin d) Ω) (g : Tower N) :
    Matrix ((Tower N ⧸ J) × Fin d) ((Tower N ⧸ J) × Fin d) Ω := by
  classical
  exact fun i j =>
    let h := i.1.out⁻¹ * g * j.1.out
    if e : h ∈ J then ρ ⟨h, e⟩ i.2 j.2 else 0

def SubgroupTests (N : ℕ) (n : ℤ) : Prop := by
  classical
  exact ∀ J : Subgroup (Tower N), J ≠ ⊤ →
    ∃ u : (MonoidAlgebra ℤ_[3] J)ˣ,
      ∀ (d : ℕ) (ρ : J →* Matrix (Fin d) (Fin d) Ω),
        letI := Fintype.ofFinite (Tower N ⧸ J)
        Matches n 1 (induced J ρ) (value (algebraMap ℤ_[3] Ω) u ρ)

/-- For each root ξ, one unit over ℤ₃[ξ] serves every representation
in that fibre. Evaluation t ↦ ξ splits by the inclusion of H. -/
def RootTests (N : ℕ) (n : ℤ) : Prop :=
  ∀ ξ : Ω, ξ ^ (3 ^ N) = 1 →
    let S := Algebra.adjoin ℤ_[3] ({ξ} : Set Ω)
    ∃ u : (MonoidAlgebra S (Tower N))ˣ,
      ∀ (d : ℕ) (ρ : Tower N →* Matrix (Fin d) (Fin d) Ω),
        ρ (Tower.t N) = ξ • 1 → Matches n 1 ρ (value S.val.toRingHom u ρ)

/-- At every integer twist the first failing layer is 2. The failed tuple
has order three even though all proper sections and all root tests pass. -/
def Claim.seven : Prop :=
  ∀ n : ℤ, (∀ N : ℕ, Lifts N n 1 ↔ N < 2) ∧
    Lifts 2 n 3 ∧ QuotientTests 2 n ∧ SubgroupTests 2 n ∧ RootTests 2 n

end

end TruthMines.Results.HeisenbergEulerDescent
