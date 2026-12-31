module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
The absolute value and the two integral tests for the quintic of
discriminant -4511. The analytic claim uses the actual Dedekind series
on its domain of convergence and specifies the continuation by an
entire function. The two arithmetic targets use symbol presentations.
-/

@[expose] public section

namespace TruthMines.Results.QuinticBlochVolume

noncomputable section
open scoped NumberField
open Complex

abbrev Label := List ℤ × List ℤ × List ℤ × List ℤ
abbrev Row := ℤ × ℕ × ℕ × ℕ

def labels : List Label :=
  [
    ([2,0,0,0,0], [0,0,0,0,0], [0,0,0,0,0], [0,0,0,0,0]),
    ([0,0,0,0,0], [0,0,0,0,0], [0,0,0,0,0], [2,0,0,0,0]),
    ([0,0,0,0,0], [0,0,0,0,0], [2,0,0,0,0], [0,0,0,0,0]),
    ([0,0,0,0,0], [0,4,-4,-2,2], [4,0,-6,0,2], [2,-4,-2,2,0]),
    ([0,0,0,0,0], [2,-4,-2,2,0], [0,-4,4,2,-2], [-4,0,6,0,-2]),
    ([0,0,0,0,0], [2,0,0,0,0], [0,0,0,0,0], [0,0,0,0,0]),
    ([0,0,0,0,0], [4,0,-6,0,2], [2,-4,-2,2,0], [0,-4,4,2,-2]),
    ([0,1,-2,-1,1], [0,-1,6,1,-3], [0,-1,2,1,-1], [-4,3,4,-1,-1]),
    ([0,2,1,-1,0], [-2,2,1,-1,0], [-2,2,1,-1,0], [2,2,-5,-1,2]),
    ([0,2,2,-1,-1], [0,-2,2,1,-1], [0,-2,2,1,-1], [-2,2,4,-1,-1]),
    ([1,0,-3,0,1], [-3,0,3,0,-1], [-1,0,3,0,-1], [-1,4,-1,-2,1]),
    ([1,0,-3,0,1], [3,0,-3,0,1], [1,0,-3,0,1], [1,-4,1,2,-1]),
    ([1,0,-2,0,1], [-3,4,4,-2,-1], [-1,0,-2,0,1], [1,2,-6,-2,3]),
    ([1,0,-2,0,1], [-1,-2,6,2,-3], [1,0,2,0,-1], [-3,4,4,-2,-1]),
    ([1,0,-2,0,1], [3,-4,-4,2,1], [1,0,2,0,-1], [-1,-2,6,2,-3]),
    ([1,0,-1,0,0], [-1,0,5,0,-2], [-1,0,1,0,0], [-1,4,1,-2,0]),
    ([1,0,-1,0,0], [-1,4,1,-2,0], [1,0,-1,0,0], [1,0,-5,0,2]),
    ([1,0,-1,0,0], [1,0,-5,0,2], [1,0,-1,0,0], [1,-4,-1,2,0]),
    ([1,0,0,0,0], [-3,0,6,0,-2], [-3,4,2,-2,0], [1,4,-4,-2,2]),
    ([1,0,0,0,0], [-3,4,2,-2,0], [1,4,-4,-2,2], [3,0,-6,0,2]),
    ([1,0,0,0,0], [-1,-4,4,2,-2], [-3,0,6,0,-2], [-3,4,2,-2,0]),
    ([1,0,0,0,0], [-1,0,0,0,0], [-1,0,0,0,0], [-1,0,0,0,0]),
    ([1,0,0,0,0], [-1,0,0,0,0], [-1,0,0,0,0], [1,0,0,0,0]),
    ([1,0,0,0,0], [-1,0,0,0,0], [1,0,0,0,0], [-1,0,0,0,0]),
    ([1,0,0,0,0], [-1,0,0,0,0], [1,0,0,0,0], [1,0,0,0,0]),
    ([1,0,0,0,0], [1,0,0,0,0], [-1,0,0,0,0], [-1,0,0,0,0]),
    ([1,0,0,0,0], [1,0,0,0,0], [-1,0,0,0,0], [1,0,0,0,0]),
    ([1,0,0,0,0], [1,0,0,0,0], [1,0,0,0,0], [-1,0,0,0,0]),
    ([1,0,0,0,0], [1,0,0,0,0], [1,0,0,0,0], [1,0,0,0,0]),
    ([1,0,0,0,0], [1,4,-4,-2,2], [3,0,-6,0,2], [3,-4,-2,2,0]),
    ([1,0,0,0,0], [3,-4,-2,2,0], [-1,-4,4,2,-2], [-3,0,6,0,-2]),
    ([1,0,0,0,0], [3,0,-6,0,2], [3,-4,-2,2,0], [-1,-4,4,2,-2]),
    ([1,0,2,0,-1], [1,2,-6,-2,3], [1,0,-2,0,1], [3,-4,-4,2,1]),
    ([1,1,1,0,-1], [1,-3,1,2,-1], [1,-3,1,2,-1], [-3,1,7,0,-3]),
    ([1,2,-2,-1,1], [1,2,-2,-1,1], [-1,2,-2,-1,1], [3,-2,-4,1,1]),
    ([2,-2,-1,1,0], [-2,2,1,-1,0], [0,2,1,-1,0], [2,2,-5,-1,2]),
    ([2,-1,-1,0,0], [2,-1,-5,0,2], [2,-1,-5,0,2], [2,-3,3,2,-2])
  ]

def chain : List Row :=
  [
    (-1, 1, 5, 22),
    (1, 1, 5, 28),
    (1, 1, 21, 22),
    (-1, 1, 21, 27),
    (-1, 1, 27, 28),
    (-1, 2, 21, 23),
    (1, 2, 21, 27),
    (-1, 2, 25, 27),
    (1, 5, 22, 26),
    (-1, 5, 24, 26),
    (1, 5, 24, 28),
    (-1, 21, 22, 23),
    (1, 22, 23, 26),
    (1, 24, 25, 28),
    (1, 25, 27, 28),
    (12, 2, 12, 16),
    (-6, 2, 12, 32),
    (-12, 2, 15, 25),
    (-1, 3, 4, 18),
    (1, 3, 4, 30),
    (-1, 3, 18, 19),
    (-1, 3, 19, 31),
    (1, 3, 30, 31),
    (1, 4, 18, 20),
    (1, 4, 20, 26),
    (1, 4, 26, 30),
    (-1, 6, 19, 29),
    (1, 6, 19, 31),
    (-1, 6, 23, 31),
    (1, 18, 19, 29),
    (-1, 18, 20, 29),
    (-1, 23, 26, 30),
    (-1, 23, 30, 31),
    (-12, 6, 8, 14),
    (12, 6, 8, 29),
    (12, 7, 10, 13),
    (-12, 7, 10, 25),
    (12, 7, 13, 15),
    (12, 7, 15, 25),
    (12, 8, 9, 33),
    (-12, 8, 9, 36),
    (4, 8, 11, 34),
    (-4, 8, 29, 34),
    (4, 11, 20, 34),
    (4, 20, 29, 34),
    (12, 8, 14, 36),
    (-12, 9, 13, 15),
    (-12, 9, 15, 17),
    (-12, 10, 13, 35)
  ]

def root (t : ℂ) : Prop :=
  t ^ 5 - 2 * t ^ 3 - t ^ 2 + 1 = 0 ∧ 0 < t.im

def quintic (K : Type) [Field K] [NumberField K] (t : ℂ) : Prop :=
  ∃ j : K →ₐ[ℚ] ℂ, j.fieldRange = IntermediateField.adjoin ℚ ({t} : Set ℂ)

def splitting (t : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({t, I} : Set ℂ)

def eval (t : ℂ) (a : List ℤ) : ℂ :=
  a.foldr (fun c z => (c : ℂ) + t * z) 0

def point (t : ℂ) (j : ℕ) : ℂ × ℂ :=
  let (a, b, c, d) := labels[j]?.getD ([], [], [], [])
  (2 * eval t a + eval t c + I * (2 * eval t b + eval t d),
   eval t a - 2 * eval t c + I * (2 * eval t d - eval t b))

def minor (t : ℂ) (j k : ℕ) : ℂ :=
  (point t j).1 * (point t k).2 - (point t k).1 * (point t j).2

def ratio (t : ℂ) (row : Row) : ℂ :=
  let (_, a, b, c) := row
  minor t 0 b * minor t a c / (minor t 0 c * minor t a b)

def clausen (w : ℂ) : ℝ :=
  ∑' j : ℕ, ((w / star w) ^ (j + 1)).im / ((j : ℝ) + 1) ^ 2

def blochWigner (z : ℂ) : ℝ :=
  (clausen z + clausen (1 / (1 - z)) + clausen (1 - 1 / z)) / 2

def volume (t : ℂ) : ℝ :=
  (chain.map fun r => (r.1 : ℝ) * blochWigner (ratio t r)).sum

/-- The analytic identities, including the scale at the simple zero. -/
def Claim.absolute : Prop :=
  (∃ t : ℂ, root t ∧ ∃ (K : Type) (k : Field K) (n : @NumberField K k), @quintic K k n t) ∧
  ∀ t : ℂ, root t → volume t < 0 ∧
    ∀ (K : Type) [Field K] [NumberField K], quintic K t →
      NumberField.dedekindZeta K 2 =
        -64 * (Real.pi : ℂ) ^ 8 * volume t / (93 * 4511 * Real.sqrt 4511) ∧
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta K s) ∧
        Z (-1) = 0 ∧
        HasDerivAt (fun s => Z s / (s - 1)) (-(volume t : ℂ) / (93 * Real.pi)) (-1)

abbrev P := ℂ →₀ ℤ
abbrev Pairs (K : Type) := (K × K) →₀ ℤ

def symb (x : ℂ) : P := Finsupp.single x 1

def pair {K : Type} (x y : K) : Pairs K := Finsupp.single (x, y) 1

def beta (t : ℂ) : P :=
  (chain.map fun r => r.1 • symb (ratio t r)).sum

def boundary (b : P) : Pairs ℂ :=
  b.sum fun x a => a • pair x (1 - x)

def bilateral {K : Type} [Field K] (U : Set K) : Set (Pairs K) :=
  {e | ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U,
    e = pair (x * y) z - pair x z - pair y z ∨
    e = pair x (y * z) - pair x y - pair x z}

def tensorRelations (t : ℂ) : AddSubgroup (Pairs ℂ) :=
  let U := {x : ℂ | x ∈ splitting t ∧ x ≠ 0}
  AddSubgroup.closure (bilateral U ∪
    {e | ∃ x ∈ U, ∃ y ∈ U, e = pair x y + pair y x})

def fiveTerm (t : ℂ) : AddSubgroup P :=
  let U := {x : ℂ | x ∈ splitting t ∧ x ≠ 0 ∧ x ≠ 1}
  AddSubgroup.closure {e | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    e = symb x - symb y + symb (y / x) -
      symb (y / x * ((1 - x) / (1 - y))) + symb ((1 - x) / (1 - y))}

/-- Integral Bloch boundary and indivisibility even in the pre-Bloch
quotient modulo torsion. A nonzero integer clears any torsion. -/
def Claim.saturation : Prop :=
  ∀ t : ℂ, root t →
    (∀ r ∈ chain, ratio t r ∈ splitting t ∧ ratio t r ≠ 0 ∧ ratio t r ≠ 1) ∧
    boundary (4 • beta t) ∈ tensorRelations t ∧
    ∀ p : ℤ, p = 3 ∨ p = 5 → ∀ (b : P) (m : ℤ), m ≠ 0 →
      m • ((4 : ℤ) • beta t - p • b) ∉ fiveTerm t

def milnorRelations (K : Type) [Field K] : AddSubgroup (Pairs K) :=
  AddSubgroup.closure (bilateral {x : K | x ≠ 0} ∪
    {e | ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ e = pair x (1 - x)})

def supported {K : Type} [Field K] (b : Pairs K) : Prop :=
  ∀ z ∈ b.support, z.1 ≠ 0 ∧ z.2 ≠ 0

/-- v is additive and vanishes on units at q. The character χ is
additive on products and depends only on the nonzero residue on units.
Its value on a uniformizer cancels in the alternating expression. -/
def test {K : Type} [Field K] [NumberField K] (p : ℕ) (q : 𝓞 K)
    (v : K → ℤ) (χ : K → ZMod p) : Prop :=
  (∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y ∧ χ (x * y) = χ x + χ y) ∧
  (∀ a : 𝓞 K, ¬q ∣ a → v a = 0) ∧
  ∀ a b : 𝓞 K, ¬q ∣ a → ¬q ∣ b → q ∣ (a - b) → χ a = χ b

/-- Injectivity of tame symbols modulo the two indicated primes
in the Matsumoto presentation. -/
def Claim.tame : Prop :=
  ∀ t : ℂ, root t → ∀ (K : Type) [Field K] [NumberField K], quintic K t →
    ∀ p : ℕ, p = 3 ∨ p = 5 → ∀ b : Pairs K, supported b →
      (∀ (q : 𝓞 K), Irreducible q → ∀ (v : K → ℤ) (χ : K → ZMod p),
        test p q v χ →
        (b.sum fun z n => n • (v z.2 • χ z.1 - v z.1 • χ z.2)) = 0) ↔
      ∃ c : Pairs K, supported c ∧ b - p • c ∈ milnorRelations K

/-- The integral kernel test. All residue characters, including even
orders, detect the full tame symbol with its sign. Each element of the
kernel has order prime to both 3 and 5. -/
def Claim.kernel : Prop :=
  ∀ t : ℂ, root t → ∀ (K : Type) [Field K] [NumberField K], quintic K t →
    ∀ b : Pairs K, supported b →
      (∀ (q : 𝓞 K), Irreducible q → ∀ m : ℕ, 0 < m →
        ∀ (v : K → ℤ) (χ : K → ZMod m), test m q v χ → v q = 1 →
          (b.sum fun z n =>
            n • ((v z.1 * v z.2) • χ (-1) + v z.2 • χ z.1 - v z.1 • χ z.2)) = 0) →
      ∃ k : ℕ, k.Coprime 15 ∧ k • b ∈ milnorRelations K

/-! ### The descended integral lattice and the dyadic tame kernel -/

abbrev baseField (t : ℂ) := IntermediateField.adjoin ℚ ({t} : Set ℂ)

def BaseCycle (t : ℂ) (b : P) : Prop :=
  let U := {x : ℂ | x ∈ baseField t ∧ x ≠ 0}
  (∀ x ∈ b.support, x ∈ U ∧ x ≠ 1) ∧
    boundary b ∈ AddSubgroup.closure (bilateral U ∪
      {e | ∃ x ∈ U, ∃ y ∈ U, e = pair x y + pair y x})

def realValue (b : P) : ℝ := b.sum fun x a => (a : ℝ) * blochWigner x

/-- Saturation in the original quintic, including the prime two.
The right hand test takes place in the actual dilogarithm lattice. -/
def Claim.basePrimitivity : Prop :=
  ∀ t : ℂ, root t →
    (∃ b, BaseCycle t b ∧ realValue b = volume t) ∧
    (∀ p : ℕ, p = 2 ∨ p = 3 ∨ p = 5 →
      ∀ b, BaseCycle t b → (p : ℝ) * realValue b ≠ volume t)

def TameZero {K : Type} [Field K] [NumberField K] (b : Pairs K) : Prop :=
  ∀ (q : 𝓞 K), Irreducible q → ∀ m : ℕ, 0 < m →
    ∀ (v : K → ℤ) (χ : K → ZMod m), test m q v χ → v q = 1 →
      (b.sum fun z n =>
        n • ((v z.1 * v z.2) • χ (-1) + v z.2 • χ z.1 - v z.1 • χ z.2)) = 0

def signs {K : Type} [Field K] (a : K) (e : Fin 3 → ZMod 2) : Pairs K :=
  (e 0).val • pair (-1) (-1) + (e 1).val • pair (-1) a +
    (e 2).val • pair (-1) (1 + a - a^3)

/-- The full 2-primary tame subgroup, with its three specified basis
vectors. Existence and uniqueness are both in the Matsumoto presentation. -/
def Claim.dyadicKernel : Prop :=
  ∀ t : ℂ, root t → ∀ (K : Type) [Field K] [NumberField K],
    ∀ j : K →ₐ[ℚ] ℂ, j.fieldRange = baseField t →
    ∀ a : K, j a = t →
    (∀ e, TameZero (signs a e) ∧ 2 • signs a e ∈ milnorRelations K) ∧
    (∀ b : Pairs K, supported b → TameZero b →
      (∃ m : ℕ, (2^m : ℕ) • b ∈ milnorRelations K) →
      ∃! e : Fin 3 → ZMod 2, b - signs a e ∈ milnorRelations K)

end

end TruthMines.Results.QuinticBlochVolume
