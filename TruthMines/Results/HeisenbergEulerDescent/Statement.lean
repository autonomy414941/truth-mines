module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.Ring

/-!
Finite integral determinant claims. The first uses coefficient arrays for
the shift representation of an extraspecial group. The second tests the
actual degree-18 polynomial at 7 in all representations of H × C_(3^N).
Further claims give the odd-prime span, a prime-order Sylow counterexample,
propagation, and exact orders for the unramified Euler quotients. The field
and motive constructions are in the accompanying notes.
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
def induced {G : Type} [Group G] (J : Subgroup G) {d : ℕ}
    (ρ : J →* Matrix (Fin d) (Fin d) Ω) (g : G) :
    Matrix ((G ⧸ J) × Fin d) ((G ⧸ J) × Fin d) Ω := by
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

/-- Numerators of iterated logarithmic derivatives for D = X d/dX.
At positive k, divide by P^k to obtain D^(k-1)(DP/P). -/
def logNumerator {p : ℕ} (P : Polynomial (ZMod p)) : ℕ → Polynomial (ZMod p)
  | 0 => 0
  | 1 => X * derivative P
  | k + 2 =>
    let f := logNumerator P (k + 1)
    X * (P * derivative f - ((k + 1 : ℕ) : Polynomial (ZMod p)) * f * derivative P)

/-- Reduction of the degree-four polynomial using trace a and norm b. -/
def residualFactor {p : ℕ} (a b : ZMod p) : Polynomial (ZMod p) :=
  (1 - C a * X + C b * X ^ 2) ^ 2

abbrev Layer (p N : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod (p ^ N))

/-- In F_p[C_(p^N)] a unit u satisfies u^((p-1)p^N) = 1.
Thus ordinary powers suffice to evaluate the rational expression. -/
def weightVector (p N k : ℕ) [Fact p.Prime] (a b : ZMod p) (e : ZMod (p ^ N)) :
    Layer p N :=
  let P := residualFactor a b
  let t : Layer p N := AddMonoidAlgebra.single e 1
  let ev := fun f : Polynomial (ZMod p) => f.eval₂ (algebraMap (ZMod p) (Layer p N)) t
  let inv := ev P ^ ((p - 1) * p ^ N - 1)
  (Nat.factorial k : ZMod p)⁻¹ • (ev (logNumerator P k) * inv ^ k)

/-- Columns with Frobenius-conjugate roots in F_(p²), including a double
root over F_p. Invertibility at 1 is imposed before taking derivatives. -/
def eulerColumns (p N k : ℕ) [Fact p.Prime] : Set (Layer p N) :=
  {f | ∃ (a b : ZMod p) (e : ZMod (p ^ N)),
      b ≠ 0 ∧ 1 - a + b ≠ 0 ∧
      (IsSquare (a ^ 2 - 4 * b) → a ^ 2 - 4 * b = 0) ∧
      f = weightVector p N k a b e}

/-- Moment at exact order p^h. On nonzero residues p-k and 1-k
give the same exponent. -/
def conductorMoment {p N : ℕ} [Fact p.Prime] (k h : ℕ) (f : Layer p N) : ZMod p :=
  ∑ j ∈ Finset.range (p ^ h),
    if j % p = 0 then 0 else
      (j : ZMod p) ^ (p - k) * f.coeff (↑(p ^ (N - h) * j) : ZMod (p ^ N))

/-- The exact image for the rank-four family in each central weight. -/
def Claim.eulerSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ (N k : ℕ), 0 < k → k < p →
    ∀ f : Layer p N, f ∈ Submodule.span (ZMod p) (eulerColumns p N k) ↔
      ∀ h : ℕ, 0 < h → h ≤ N → conductorMoment k h f = 0

abbrev Product24 := Multiplicative (ZMod 3) × QuaternionGroup 2

def inertia : Product24 := (Multiplicative.ofAdd 1, 1)

/-- Scalar a on the C3-invariant space and 1 on its complement. -/
def inertiaFactor {I : Type} [Fintype I] [DecidableEq I] (a : ℤ_[3])
    (ρ : Product24 → Matrix I I Ω) : Ω :=
  let X := ρ inertia
  (1 + (((algebraMap ℤ_[3] Ω a - 1) / 3) • (1 + X + X ^ 2))).det

/-- One integral unit per abelian subgroup, coherent on all of its
representations. The representation induced to the full group is explicit. -/
def AbelianLifts (a : ℤ_[3]) : Prop := by
  classical
  exact ∀ J : Subgroup Product24, (∀ x y : J, x * y = y * x) →
    ∃ u : (MonoidAlgebra ℤ_[3] J)ˣ,
      ∀ (d : ℕ) (ρ : J →* Matrix (Fin d) (Fin d) Ω),
        letI := Fintype.ofFinite (Product24 ⧸ J)
        inertiaFactor a (induced J ρ) = value (algebraMap ℤ_[3] Ω) u ρ

/-- Restrict the test to representations inflated from the quotient C3. -/
def QuotientLift (a : ℤ_[3]) : Prop :=
  ∃ u : (MonoidAlgebra ℤ_[3] Product24)ˣ,
    ∀ (d : ℕ) (ρ : Product24 →* Matrix (Fin d) (Fin d) Ω),
      (∀ b : QuaternionGroup 2, ρ (1, b) = 1) →
      inertiaFactor a ρ = value (algebraMap ℤ_[3] Ω) u ρ

/-- A prime-order Sylow subgroup does not suffice for detection by abelian
subgroups. Even the quotient of order three detects the missing class. -/
def Claim.primeSylow : Prop :=
  ∀ a : ℤ_[3], (3 : ℤ_[3]) ∣ a + 1 → AbelianLifts a ∧ ¬ QuotientLift a

/-! ### Simultaneous root tests, propagation and unramified Euler corrections -/

/-- Cyclotomic integers for the independent scalar specialization. -/
abbrev RootRing (p k : ℕ) [Fact p.Prime] :=
  AdjoinRoot (cyclotomic (p ^ k) ℤ_[p])

/-- Adjoin the central root separately, even when k is positive. -/
abbrev RootBlock (p k : ℕ) [Fact p.Prime] :=
  AdjoinRoot (cyclotomic p (RootRing p k))

def scalarRoot (p k : ℕ) [Fact p.Prime] : RootBlock p k :=
  AdjoinRoot.of (cyclotomic p (RootRing p k)) (AdjoinRoot.root (cyclotomic (p ^ k) ℤ_[p]))

def formalRoot (p k : ℕ) [Fact p.Prime] : RootBlock p k :=
  AdjoinRoot.root (cyclotomic p (RootRing p k))

def cyclicGenerator (p j : ℕ) [Fact p.Prime] : Block p j :=
  AdjoinRoot.of (cyclotomic p (Coeff p j)) (AddMonoidAlgebra.single 1 1)

/-- Send the t-coordinate to a primitive root of order p^k. Used only at k ≤ j. -/
def specialize {p j : ℕ} [Fact p.Prime] (k : ℕ) (u : Coeff p j) : RootBlock p k :=
  let ι := (AdjoinRoot.of (cyclotomic p (RootRing p k))).comp
    (AdjoinRoot.of (cyclotomic (p ^ k) ℤ_[p]))
  u.coeff.sum fun i c => ι c * scalarRoot p k ^ i.val

def specializedShift {p r j : ℕ} [Fact p.Prime] (k : ℕ) (f : Coefficients p r j) :
    Matrix (Vec p r) (Vec p r) (RootBlock p k) :=
  fun u v => ∑ b : Vec p r, ∑ c : ZMod p,
    specialize k (f (u - v) b c) * formalRoot p k ^ (c - ∑ i, b i * v i).val

/-- A single normalized integral element realizing all the specified
coordinates up to level j after taking the p^a power. -/
def FamilyLift (p r : ℕ) [Fact p.Prime] (s : ∀ k : ℕ, RootBlock p k) (j a : ℕ) : Prop :=
  ∃ f : Coefficients p r j, Normalized f ∧
    ∀ k : ℕ, k ≤ j → (specializedShift k f).det = s k ^ (p ^ a)

/-- For arbitrary families with separate integral lifts, either all layers
lift or the order grows by p at every layer from the first failure. -/
def Claim.propagation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ r : ℕ, 0 < r →
    ∀ s : (∀ k : ℕ, RootBlock p k),
    (∀ k, ∃ b : RootBlock p k,
      s k = 1 + (p : RootBlock p k) ^ r * (formalRoot p k - 1) * b) →
    (∀ j, FamilyLift p r s j 0) ∨
      ∃ N : ℕ, 0 < N ∧ ∀ j a : ℕ, FamilyLift p r s j a ↔ j < N + a

/-- Exact p-adic valuation by unit factorization. -/
def ExactVal {p : ℕ} [Fact p.Prime] (a : ℕ) (x : ℤ_[p]) : Prop :=
  ∃ u : ℤ_[p]ˣ, x = (p : ℤ_[p]) ^ a * u.val

/-- Numerator and denominator of the paired eigenvalue quotient before
the multiplicity p of the nonlinear Heisenberg representation. -/
def linearPair {R : Type} [CommRing R] (α β z t : R) : R × R :=
  ((1 - α * z * t) * (1 - β * t), (1 - α * t) * (1 - β * z * t))

def centralPair {p : ℕ} [Fact p.Prime] (j : ℕ) (α β : ℤ_[p]) : Block p j × Block p j :=
  let ι := (AdjoinRoot.of (cyclotomic p (Coeff p j))).comp
    (algebraMap ℤ_[p] (Coeff p j))
  linearPair (ι α) (ι β) (centralRoot p j) (cyclicGenerator p j)

def scalarPair {p : ℕ} [Fact p.Prime] (j : ℕ) (α β : ℤ_[p]) :
    RootBlock p j × RootBlock p j :=
  let ι := (AdjoinRoot.of (cyclotomic p (RootRing p j))).comp
    (AdjoinRoot.of (cyclotomic (p ^ j) ℤ_[p]))
  linearPair (ι α) (ι β) (formalRoot p j) (scalarRoot p j)

/-- Demand a non-zero-divisor on each side before clearing denominators. -/
def RegularPair {R : Type} [CommRing R] (u : R × R) : Prop :=
  Function.Injective (fun x => u.1 * x) ∧ Function.Injective (fun x => u.2 * x)

def PairOrder (p j N : ℕ) [Fact p.Prime] (u : Block p j × Block p j) : Prop :=
  RegularPair u ∧
    (∀ a : ℕ, (∃ f : Coefficients p 1 j, Normalized f ∧
      (shiftMatrix f).det * u.2 ^ (p ^ (a + 1)) = u.1 ^ (p ^ (a + 1))) ↔ j < N + a) ∧
    (j = N → ∃ b : Block p j, (1 + (centralRoot p j - 1) * b) * u.2 ^ p = u.1 ^ p)

def PairRootTest (p j : ℕ) [Fact p.Prime] (u : RootBlock p j × RootBlock p j) : Prop :=
  RegularPair u ∧ ∃ b : RootBlock p j,
    (1 + (p : RootBlock p j) * (formalRoot p j - 1) * b) * u.2 ^ p = u.1 ^ p

/-- The local unramified eigenvalue calculation, for arbitrarily deep failure. -/
def Claim.unramifiedOrder : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ N : ℕ, 2 ≤ N → ∀ α β : ℤ_[p],
    ExactVal 1 (1 - α) → ExactVal 1 (1 - β) → ExactVal N (β - α) →
    ∀ j : ℕ, PairOrder p j N (centralPair j α β) ∧ PairRootTest p j (scalarPair j α β)

/-- Traces of powers from the integral Frobenius polynomial of the modular form. -/
def powerTrace (q : ℕ) (τ : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => τ
  | k + 2 => τ * powerTrace q τ (k + 1) - (q : ℤ) ^ 11 * powerTrace q τ k

/-- For odd d, group the eigenvalues with indices r and d-r.
Clearing denominators introduces only a scalar that cancels in the quotient. -/
def symPoly {R : Type} [CommRing R] (q : ℕ) (τ : ℤ) (d : ℕ) (n : ℤ) (X : R) : R :=
  let A := (q : R) ^ n.toNat
  let B := (q : R) ^ (-n).toNat * X
  ∏ r ∈ Finset.range ((d + 1) / 2),
    (A ^ 2 - (q : R) ^ (11 * r) * (powerTrace q τ (d - 2 * r) : R) * A * B +
      (q : R) ^ (11 * d) * B ^ 2)

/-- A pair of imprimitive inverse Euler products, in a common cyclic coordinate. -/
def symPair {R : Type} [CommRing R] (d : ℕ) (n : ℤ) (e : ℕ) (z t : R) : R × R :=
  let P₁ := symPoly (R := R) 127601 3537507424097822678729947602 d n
  let P₂ := symPoly (R := R) 1163119 (-1808957821715535033766095605170480) d n
  (P₁ (z * t) * P₂ (t ^ e), P₁ t * P₂ (z * t ^ e))

/-- The same two primes and the same tower work for every integer twist
of all five symmetric powers. The exponent e is fixed by Frobenius. -/
def Claim.symmetricTower : Prop :=
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  ∀ j : ℕ, ∃ e : ℕ, e < 11 ^ j ∧ Nat.ModEq (11 ^ (j + 1)) (127601 ^ e) 1163119 ∧
    ∀ d : ℕ, d ∈ ({1, 3, 5, 7, 9} : Finset ℕ) → ∀ n : ℤ,
      PairOrder 11 j 2 (symPair d n e (centralRoot 11 j) (cyclicGenerator 11 j)) ∧
      PairRootTest 11 j (symPair d n e (formalRoot 11 j) (scalarRoot 11 j))

/-! ### Exact range of the unramified obstruction in one conductor -/

/-- The denominator-clearing normalization at zero cancels between the two factors. -/
def momentPolynomial {p : ℕ} [Fact p.Prime] (k : ℕ) (H : Polynomial ℤ_[p]) :
    Polynomial ℤ_[p] :=
  1 - X ^ (p ^ k) + (p : Polynomial ℤ_[p]) * H

def momentPair {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    (ι : ℤ_[p] →+* R) (k : ℕ) (H : Polynomial ℤ_[p]) (z t : R) : R × R :=
  let P := momentPolynomial k H
  (P.eval₂ ι (z * t), P.eval₂ ι t)

def momentLayer {p : ℕ} [Fact p.Prime] (k j : ℕ) (H : Polynomial ℤ_[p]) :
    Block p j × Block p j :=
  let ι := (AdjoinRoot.of (cyclotomic p (Coeff p j))).comp
    (algebraMap ℤ_[p] (Coeff p j))
  momentPair ι k H (centralRoot p j) (cyclicGenerator p j)

def momentRoot {p : ℕ} [Fact p.Prime] (k j : ℕ) (H : Polynomial ℤ_[p]) :
    RootBlock p j × RootBlock p j :=
  let ι := (AdjoinRoot.of (cyclotomic p (RootRing p j))).comp
    (AdjoinRoot.of (cyclotomic (p ^ j) ℤ_[p]))
  momentPair ι k H (formalRoot p j) (scalarRoot p j)

/-- The index modulo p^k is repeated through the p lifts at the first failed layer.
The central direction is z. The weight (z^i - 1) includes the factor π. -/
def momentCorrection {p k : ℕ} [Fact p.Prime] (c : Layer p k) : Block p (k + 1) :=
  ∑ i ∈ Finset.range (p ^ (k + 1)),
    ((c.coeff (i : ZMod (p ^ k))).val : Block p (k + 1)) *
      (centralRoot p (k + 1) ^ i - 1) * cyclicGenerator p (k + 1) ^ i

/-- Match the exact class modulo integral determinants. -/
def MatchesMoment {p k : ℕ} [Fact p.Prime] (c : Layer p k) (H : Polynomial ℤ_[p]) :
    Prop :=
  let u := momentLayer k (k + 1) H
  RegularPair u ∧ ∃ b : Block p (k + 1),
    (1 + momentCorrection c +
      (p : Block p (k + 1)) * (centralRoot p (k + 1) - 1) * b) * u.2 ^ p = u.1 ^ p

/-- A polynomial of degree p^k suffices for every allowed vector. The unique
moment condition is also necessary. Every nonzero such vector gives the full
order law, including all higher layers and separate integral root tests. -/
def Claim.unramifiedSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ k : ℕ, 0 < k → ∀ c : Layer p k,
    (∀ i : ZMod (p ^ k), p ∣ i.val → c.coeff i = 0) →
    ((∑ i ∈ Finset.range (p ^ k), (i : ZMod p) * c.coeff (i : ZMod (p ^ k))) = 0 ↔
      ∃ H : Polynomial ℤ_[p], H.natDegree < p ^ k ∧ IsUnit (H.eval 1) ∧
        MatchesMoment c H ∧
        (∀ j, PairRootTest p j (momentRoot k j H)) ∧
        (c ≠ 0 → ∀ j, PairOrder p j (k + 1) (momentLayer k j H)))

/-! ### Sharp degree threshold for products of local factors -/

/-- The polynomial is an arbitrary finite product. Only the degree of
each individual factor is bounded. The empty product is allowed. -/
def BoundedProduct {p : ℕ} [Fact p.Prime] (R : ℕ) (P : Polynomial ℤ_[p]) : Prop :=
  ∃ n : ℕ, ∃ a : Fin n → Polynomial ℤ_[p], P = ∏ i, a i ∧
    ∀ i, (a i).natDegree ≤ R ∧ (a i).eval 0 = 1

def quotientPair {S : Type} [CommRing S] {p : ℕ} [Fact p.Prime]
    (ι : ℤ_[p] →+* S) (P Q : Polynomial ℤ_[p]) (z t : S) : S × S :=
  (P.eval₂ ι (z * t) * Q.eval₂ ι t, Q.eval₂ ι (z * t) * P.eval₂ ι t)

def quotientLayer {p : ℕ} [Fact p.Prime] (j : ℕ) (P Q : Polynomial ℤ_[p]) :
    Block p j × Block p j :=
  let ι := (AdjoinRoot.of (cyclotomic p (Coeff p j))).comp
    (algebraMap ℤ_[p] (Coeff p j))
  quotientPair ι P Q (centralRoot p j) (cyclicGenerator p j)

def quotientRoot {p : ℕ} [Fact p.Prime] (j : ℕ) (P Q : Polynomial ℤ_[p]) :
    RootBlock p j × RootBlock p j :=
  let ι := (AdjoinRoot.of (cyclotomic p (RootRing p j))).comp
    (AdjoinRoot.of (cyclotomic (p ^ j) ℤ_[p]))
  quotientPair ι P Q (formalRoot p j) (scalarRoot p j)

/-- A vector on unit indices, realized at depth k+1 with all individual
root tests and integral lifts through k. Only the direction z,t is used. -/
def DegreeRealized {p k : ℕ} [Fact p.Prime] (R : ℕ) (c : Layer p k) : Prop :=
  (∀ i : ZMod (p ^ k), p ∣ i.val → c.coeff i = 0) ∧
  ∃ P Q : Polynomial ℤ_[p], BoundedProduct R P ∧ BoundedProduct R Q ∧
    (∀ j, PairRootTest p j (quotientRoot j P Q)) ∧
    (∀ j, j ≤ k →
      let u := quotientLayer j P Q
      RegularPair u ∧ ∃ b : Block p j,
        (1 + (p : Block p j) * (centralRoot p j - 1) * b) * u.2 ^ p = u.1 ^ p) ∧
    (let u := quotientLayer (k + 1) P Q
     RegularPair u ∧ ∃ b : Block p (k + 1),
       (1 + momentCorrection c +
         (p : Block p (k + 1)) * (centralRoot p (k + 1) - 1) * b) * u.2 ^ p = u.1 ^ p)

/-- The least individual degree that realizes every permitted moment vector. -/
def Claim.degreeThreshold : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ k R : ℕ, 0 < k →
    (∀ c : Layer p k, (∀ i : ZMod (p ^ k), p ∣ i.val → c.coeff i = 0) →
      (∑ i ∈ Finset.range (p ^ k), (i : ZMod p) * c.coeff (i : ZMod (p ^ k))) = 0 →
      DegreeRealized R c) ↔ max 1 ((p - 1) * p ^ (k - 1) - 2) ≤ R

/-- Count the whole degree filtration from p^(k-1) up to and beyond saturation. -/
def Claim.degreeRange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ k R : ℕ, 0 < k → p ^ (k - 1) ≤ R →
    let m := p ^ (k - 1)
    let d := min R ((p - 1) * m - 2)
    Nat.card {c : Layer p k // DegreeRealized R c} = p ^ (m - m / p + d - d / p)

/-! ### Rigidity and finite detection with rational principal eigenvalues -/

def principalProduct {p m : ℕ} [Fact p.Prime] (x : Fin m → ℤ_[p]) : Polynomial ℤ_[p] :=
  ∏ i, (1 - C (x i) * X)

def IsPrincipalFamily {p m : ℕ} [Fact p.Prime] (x : Fin m → ℤ_[p]) : Prop :=
  ∀ i, x i ≠ 1 ∧ ∃ y : ℤ_[p], x i = 1 + (p : ℤ_[p]) * y

def IntegralQuotient {p : ℕ} [Fact p.Prime] (P Q : Polynomial ℤ_[p]) (j : ℕ) : Prop :=
  let u := quotientLayer j P Q
  RegularPair u ∧ ∃ b : Block p j,
    (1 + (p : Block p j) * (centralRoot p j - 1) * b) * u.2 ^ p = u.1 ^ p

/-- For principal eigenvalues in the ground field, the only quotients
lifting at every layer come from equal polynomials. A nonzero power sum
at a unit index bounds the first failing layer. -/
def Claim.rationalRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ m n : ℕ,
    ∀ (x : Fin m → ℤ_[p]) (y : Fin n → ℤ_[p]),
    IsPrincipalFamily x → IsPrincipalFamily y →
    let P := principalProduct x
    let Q := principalProduct y
    (∀ j, PairRootTest p j (quotientRoot j P Q)) →
    ((∀ j, IntegralQuotient P Q j) ↔ P = Q) ∧
    ∀ u s J : ℕ, ¬ p ∣ u →
      ExactVal s ((∑ i, x i ^ u) - ∑ i, y i ^ u) →
      s + J + 2 < p ^ (J + 1) →
      ¬ IntegralQuotient P Q (s + J + 2)

/-! ### Two degree-three Euler polynomials at the same eight critical integers -/

/-- Clear powers of q in the symmetric-square factor, twisted by a fourteenth
power Hecke character. The arguments a and H are the modular coefficient and
the value of the Hecke character. -/
def squareEuler {R : Type} [CommRing R] (q a : ℕ) (n : ℤ) (H t : R) : R :=
  let A := (q : R) ^ n.toNat
  let Y := (q : R) ^ (-n).toNat * H * t
  let c := (a : R) ^ 2 - (q : R) ^ 3
  A ^ 3 - c * A ^ 2 * Y + (q : R) ^ 3 * c * A * Y ^ 2 - (q : R) ^ 9 * Y ^ 3

def rankThreePair {R : Type} [CommRing R] (n : ℤ) (e₁ e₂ : ℕ) (δ z t : R) :
    R × R :=
  let P := squareEuler 1171 8712 n ((17 + 21 * δ) ^ 14)
  let Q := squareEuler 1801 80502 n ((1 + 30 * δ) ^ 14)
  (P (z * t ^ e₁) * Q (t ^ e₂), P (t ^ e₁) * Q (z ^ 2 * t ^ e₂))

/-- The same coefficients and exponent choices work at every integer twist.
Both the centre and the cyclic root remain independent in the root test. -/
def Claim.rankThreeTower : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  ∃ δ : ℤ_[3], δ ^ 2 + 2 = 0 ∧ (∃ b : ℤ_[3], δ = 1 + 3 * b) ∧
    ∀ j : ℕ, ∃ e₁ e₂ : ℕ, e₁ < 3 ^ j ∧ e₂ < 3 ^ j ∧
      Nat.ModEq (3 ^ (j + 1)) (4 ^ e₁) 1171 ∧
      Nat.ModEq (3 ^ (j + 1)) (4 ^ e₂) 1801 ∧
      ∀ n : ℤ,
        (let c := AdjoinRoot.of (cyclotomic 3 (Coeff 3 j))
          ((algebraMap ℤ_[3] (Coeff 3 j)) δ)
         PairOrder 3 j 4 (rankThreePair n e₁ e₂ c (centralRoot 3 j) (cyclicGenerator 3 j))) ∧
        (let c := AdjoinRoot.of (cyclotomic 3 (RootRing 3 j))
          (AdjoinRoot.of (cyclotomic (3 ^ j) ℤ_[3]) δ)
         PairRootTest 3 j (rankThreePair n e₁ e₂ c (formalRoot 3 j) (scalarRoot 3 j)))

end

end TruthMines.Results.HeisenbergEulerDescent
