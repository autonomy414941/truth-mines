module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TruthMines.Results.QuinticRegulatorDescent.Statement

/-!
Arithmetic and interpolation targets for simultaneous saturation.
The one-weight claims use the absolute Galois group vocabulary for the
quintic lattice. The two-variable claim ranges over integral characters
unramified outside three with the specified joint image.
-/

@[expose] public section

namespace TruthMines.Results.IwasawaRegulatorIndex

open scoped Padic
open QuinticRegulatorDescent

noncomputable section

def cost (p j : ℕ) : ℕ := j + padicValNat p (Nat.factorial j)

def count (p a : ℕ) : ℕ := ∑ j ∈ Finset.range a, (a - cost p j)

def jump (p a : ℕ) : ℕ := count p (a + 1) - count p a

def area (p a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, (a - (cost p i + cost p j))

def second (x : A) : A := x ^ 5 + x ^ 4 + 4 * x ^ 3 + 2 * x ^ 2 - 2 * x + 1

def SecondRoots (r : Roots) : Prop :=
  Function.Injective r ∧ ∀ x : A, second x = 0 ↔ ∃ i, r i = x

def secondDegree (a : ℕ) : ℕ := 3 ^ (16 * count 3 a + 4 * (jump 3 a - 1))

/-- The extra finite-submodule contribution in the second S5 field. -/
def Claim.secondQuintic : Prop :=
  ∀ r : Roots, SecondRoots r → ∀ a : ℕ, 0 < a →
    (∀ E : Base, Module.Finite ℚ E → Uniform r E a →
        secondDegree a ∣ Module.finrank ℚ E) ∧
    ∃ B : Base, Module.Finite ℚ B ∧ Module.finrank ℚ B = secondDegree a ∧
      Uniform r B a

def classSize (E : Base) : ℕ := Nat.card (ClassGroup (integralClosure ℤ E))

/-- The base class group and the 3-primary order in the first real
cyclotomic layer. Both fields are given by defining elements. -/
def Claim.firstLayer : Prop :=
  ∀ t z : A, second t = 0 → z ^ 3 - 3 * z + 1 = 0 →
    classSize (IntermediateField.adjoin ℚ ({t} : Set A)) = 3 ∧
      padicValNat 3 (classSize (IntermediateField.adjoin ℚ ({t, z} : Set A))) = 1

/-- The class number in the degree-ten field for the two-weight result. -/
def Claim.compositum : Prop :=
  ∀ t s : A, t ^ 5 - t - 1 = 0 → s ^ 2 + 2 = 0 →
    classSize (IntermediateField.adjoin ℚ ({t, s} : Set A)) = 1

/-- Functions on the grid of pairs of multiples of p, modulo p^a. -/
def gridEval {p a : ℕ} (c : Fin a → Fin a → ZMod (p ^ a))
    (x y : ZMod (p ^ a)) : ZMod (p ^ a) :=
  ∑ i, ∑ j, c i j * ((p : ZMod (p ^ a)) * x) ^ i.val *
    ((p : ZMod (p ^ a)) * y) ^ j.val

def Claim.grid : Prop :=
  ∀ p a : ℕ, p.Prime → 0 < a →
    Nat.card (Set.range (@gridEval p a)) = p ^ area p a

/-- Evaluation of the ideal (p,X) at X=p*y, followed by division by p.
The coefficient c is the constant coming from p. -/
def idealEval {p a : ℕ} (u : ZMod (p ^ a) × (Fin a → ZMod (p ^ a)))
    (y : ZMod (p ^ a)) : ZMod (p ^ a) :=
  u.1 + ∑ i, u.2 i * (p : ZMod (p ^ a)) ^ i.val * y ^ (i.val + 1)

def Claim.finiteTerm : Prop :=
  ∀ p a : ℕ, p.Prime → 0 < a →
    Nat.card (Set.range (@idealEval p a)) = p ^ (count p a + jump p a - 1)

/-! ### Bounded remainder for an arbitrary locally constant lattice -/

abbrev Space (p r : ℕ) [Fact p.Prime] := Fin r → ℤ_[p]
abbrev Family (p r : ℕ) [Fact p.Prime] :=
  ℤ_[p] → Submodule ℤ_[p] (Space p r)

variable {p r : ℕ} [Fact p.Prime]

def Admissible (L : Family p r) (c : ℕ) : Prop :=
  (∀ y z : ℤ_[p], (p : ℤ_[p]) ^ c ∣ y - z → L y = L z) ∧
    ∀ y (v : Space p r), (p : ℤ_[p]) ^ c • v ∈ L y

def cosets (L : Submodule ℤ_[p] (Space p r)) : ℕ :=
  Nat.card (Set.range fun v : Space p r => {w : Space p r | v - w ∈ L})

def value (f : Fin r → Polynomial ℤ_[p]) (y : ℤ_[p]) : Space p r :=
  fun i => (f i).eval ((p : ℤ_[p]) * y)

def reduction (L : Family p r) (a : ℕ) (f : Fin r → Polynomial ℤ_[p]) :
    Set (Fin r → Polynomial ℤ_[p]) :=
  {g | ∀ y, ∃ w ∈ L y, value f y - value g y = (p : ℤ_[p]) ^ a • w}

/-- After multiplication by p^c the linear correction uses the sum
of colengths over residue balls. The error is bounded uniformly in a. -/
def Claim.latticeCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r c : ℕ) (L : Family p r), Admissible L c →
    ∀ s : ℤ_[p] → ℕ, (∀ y, cosets (L y) = p ^ s y) →
      ∃ C : ℕ, ∀ a : ℕ, 0 < a → ∃ b : ℕ,
        Nat.card (Set.range (reduction L a)) = p ^ b ∧
        let total := p ^ c * r * count p a +
          jump p a * ∑ i ∈ Finset.range (p ^ c), s (i : ℤ_[p])
        p ^ c * b ≤ total + C ∧ total ≤ p ^ c * b + C

/-! ### Simultaneous arithmetic over the quadratic field -/

abbrev O := integralClosure ℤ A

def Inertia (P : Ideal O) (g : G) : Prop :=
  ∀ x : O, ∃ y ∈ P, g x.val - x.val = y.val

def quad (s : A) : Base := IntermediateField.adjoin ℚ ({s} : Set A)
abbrev GK (s : A) := (quad s).fixingSubgroup
abbrev Character (s : A) := GK s →* ℤ_[3]ˣ

variable {s : A}

def Suitable (r : Roots) (ψ : Character s) : Prop :=
  Continuous ψ ∧ (∀ g, (3 : ℤ_[3]) ∣ (ψ g).val - 1) ∧
  (∀ (P : Ideal O), P.IsPrime → (3 : O) ∉ P → ∀ g : GK s,
    Inertia P g.val → ψ g = 1) ∧
  ∀ (π : Equiv.Perm (Fin 5)) (u v : ℤ_[3]ˣ), (3 : ℤ_[3]) ∣ v.val - 1 →
    ∃ g : GK s, (∀ i, g.val (r i) = r (π i)) ∧ chi g.val = u.val ∧ ψ g = v

def action (r : Roots) (ψ : Character s) (m n : ℕ) (g : GK s) (v : Vec) : Vec :=
  (ψ g).val ^ m • act r n g.val v

/-- The last condition imposes unramifiedness outside three on each
scalar Shapiro component, including at primes ramified in the quintic. -/
def ScalarUnramifiedCocycle (r : Roots) (ψ : Character s) (m n : ℕ)
    (c : GK s → Vec) : Prop :=
  Continuous c ∧ (∀ g, TraceZero (c g)) ∧
  (∀ g h, c (g * h) = c g + action r ψ m n g (c h)) ∧
  ∀ (P : Ideal O), P.IsPrime → (3 : O) ∉ P → ∀ (g : GK s) (i : Fin 5),
    Inertia P g.val → g.val (r i) = r i → c g i = 0

/-- Clearing a power of three permits a rational coboundary adjustment,
which tests divisibility after removing torsion. -/
def TwoLoss (r : Roots) (ψ : Character s) (E : Base) (a : ℕ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 * m + 2 ≤ n → ∀ c,
    ScalarUnramifiedCocycle r ψ m n c →
      ∃ (k : ℕ) (t : Vec), TraceZero t ∧ ∀ g : GK s, g.val ∈ E.fixingSubgroup →
        ∃ w : Vec, TraceZero w ∧
          (3 : ℤ_[3]) ^ k • c g - (action r ψ m n g t - t) =
            (3 : ℤ_[3]) ^ (k + a) • w

def familyDegree (a : ℕ) : ℕ := 3 ^ (32 * area 3 a)

/-- Existence of a character and the minimum degree for every character
with the stated joint image and ramification. Degrees here are over Q. -/
def Claim.twoWeights : Prop :=
  ∀ (r : Roots) (s : A), Enumerates r → s ^ 2 + 2 = 0 →
    (∃ ψ : Character s, Suitable r ψ) ∧
    ∀ ψ : Character s, Suitable r ψ → ∀ a : ℕ, 0 < a →
      (∀ E : Base, quad s ≤ E → Module.Finite ℚ E → TwoLoss r ψ E a →
        2 * familyDegree a ∣ Module.finrank ℚ E) ∧
      ∃ B : Base, quad s ≤ B ∧ Module.Finite ℚ B ∧
        Module.finrank ℚ B = 2 * familyDegree a ∧ TwoLoss r ψ B a

/-! ### First-layer norm obstruction -/

def firstField (z : A) : Base := IntermediateField.adjoin ℚ ({z} : Set A)

def TraceCocycle (r : Roots) (n : ℕ) (b : G → Vec) (σ k : G) : Vec :=
  b k + act r n σ (b (σ⁻¹ * k * σ)) +
    act r n (σ ^ 2) (b ((σ ^ 2)⁻¹ * k * σ ^ 2))

/-- Restriction to the normal cubic field agrees in cohomology with
the sum of the three conjugates of a local class. -/
def IsNorm (r : Roots) (n : ℕ) (z : A) (c : G → Vec) : Prop :=
  ∃ (σ : G) (b : G → Vec) (t : Vec), σ z ≠ z ∧ TraceZero t ∧
    LocalCocycle r n (firstField z) (fun g => b g.val) ∧
    ∀ g : (firstField z).fixingSubgroup,
      c g.val - TraceCocycle r n b σ g.val = act r n g.val t - t

def Claim.firstCorestriction : Prop :=
  ∀ (r : Roots) (z : A), SecondRoots r → z ^ 3 - 3 * z + 1 = 0 →
    ∀ n : ℕ, 3 ≤ n → Odd n → ∃ basis, BasisClasses r n basis ∧
      ∀ coeff : Fin 2 → ℤ_[3],
        IsNorm r n z (row basis coeff) ↔ (3 : ℤ_[3]) ∣ coeff 0

/-- The integral kernel of the row (3, sigma-1), described by its
second coordinate, in all finite 3-power group rings. -/
abbrev Cyclic (j : ℕ) := AddMonoidAlgebra ℤ_[3] (ZMod (3 ^ j))

def gen (j : ℕ) : Cyclic j := AddMonoidAlgebra.single 1 1
def groupNorm (j : ℕ) : Cyclic j := ∑ i : ZMod (3 ^ j), AddMonoidAlgebra.single i 1

def Claim.normIdeal : Prop :=
  ∀ j : ℕ, 0 < j →
    (∀ y : Cyclic j, (∃ x : Cyclic j, 3 * x + (gen j - 1) * y = 0) ↔
        ∃ (u : Cyclic j) (a : ℤ_[3]), y = 3 * u + a • groupNorm j) ∧
    (∀ t : ℤ_[3], (∃ x y : Cyclic j, 3 * x + (gen j - 1) * y = 0 ∧
        (∑ i : ZMod (3 ^ j), y.coeff i) = t) ↔ (3 : ℤ_[3]) ∣ t)

/-! ### Arbitrary first failure of integral norm descent -/

def ram (h : ℕ) : ℕ := 2 * 3 ^ (h - 1)

abbrev Residue (h : ℕ) := AdjoinRoot ((Polynomial.X : Polynomial (ZMod 3)) ^ ram h)

def phase (h : ℕ) : Residue h :=
  1 + AdjoinRoot.root ((Polynomial.X : Polynomial (ZMod 3)) ^ ram h)

abbrev Slots (h j : ℕ) := ZMod (3 ^ j) → Residue h

def Allowed (h j : ℕ) (v : Slots h j) : Prop :=
  ∀ k, v (k - 1) = phase h * v k

def project (h j i : ℕ) (v : Slots h j) : Slots h i :=
  fun k => ∑ a : ZMod (3 ^ j), if a.val % (3 ^ i) = k.val then v a else 0

def Claim.projectedKernel : Prop :=
  ∀ h : ℕ, 0 < h → ∀ i j : ℕ, i < j →
    Nat.card {v : Slots h i // Allowed h i v} = 3 ^ min (3 ^ i) (ram h) ∧
    (j < h → ∀ y : Slots h i, Allowed h i y →
      ∃ v : Slots h j, Allowed h j v ∧ project h j i v = y) ∧
    (h ≤ j → ∀ v : Slots h j, Allowed h j v → project h j i v = 0)

/-- Arithmetic definition of the real cyclotomic layers and the
translation exponent of the finite character in the integral model. -/
def InLayer (i : ℕ) (g : G) : Prop :=
  (3 : ℤ_[3]) ^ (i + 1) ∣ chi g - 1 ∨ (3 : ℤ_[3]) ^ (i + 1) ∣ chi g + 1

def HasExponent (h : ℕ) (g : G) (k : ZMod (3 ^ h)) : Prop :=
  (3 : ℤ_[3]) ^ (h + 1) ∣ chi g - 4 ^ k.val ∨
  (3 : ℤ_[3]) ^ (h + 1) ∣ chi g + 4 ^ k.val

open Classical in
def rotation (h : ℕ) (g : G) : ZMod (3 ^ h) :=
  if u : ∃ k, HasExponent h g k then Classical.choose u else 0

/-- The relative augmentation kernel from the cyclic group of order
3^h to the quotient of order 3^(h-1) is the integral cyclotomic
lattice. We use its coefficient arrays, keeping the five-letter trace. -/
abbrev Cells (h : ℕ) := ZMod (3 ^ h) → Vec

def Relative (h : ℕ) (v : Cells h) : Prop :=
  (∀ k, TraceZero (v k)) ∧
  ∀ k, v k + v (k + (3 : ZMod (3 ^ h)) ^ (h - 1)) +
    v (k + 2 * (3 : ZMod (3 ^ h)) ^ (h - 1)) = 0

def twisted (r : Roots) (n h : ℕ) (g : G) (v : Cells h) : Cells h :=
  fun k => act r n g (v (k - rotation h g))

def TowerCocycle (r : Roots) (n h i : ℕ) (c : G → Cells h) : Prop :=
  Continuous (fun g : {g : G // InLayer i g} => c g.val) ∧
  (∀ g, InLayer i g → Relative h (c g)) ∧
    ∀ g k, InLayer i g → InLayer i k →
      c (g * k) = c g + twisted r n h g (c k)

def FromLayer (r : Roots) (n h i j : ℕ) (c : G → Cells h) : Prop :=
  ∃ (σ : G) (b : G → Cells h) (t : Cells h),
    chi σ = 4 ^ (3 ^ i) ∧ TowerCocycle r n h j b ∧ Relative h t ∧
    ∀ k, InLayer j k →
      c k - (∑ a ∈ Finset.range (3 ^ (j - i)),
        twisted r n h (σ ^ a) (b ((σ ^ a)⁻¹ * k * σ ^ a))) =
          twisted r n h k t - t

abbrev Classes (r : Roots) (n h i : ℕ) := {c : G → Cells h // TowerCocycle r n h i c}

def normCoset (r : Roots) (n h i j : ℕ) (c : Classes r n h i) :
    Set (Classes r n h i) :=
  {b | FromLayer r n h i j (fun g => c.val g - b.val g)}

/-- Index of the norm image in integral H¹ of the actual finite-character
twist of the second quintic. The first failure layer h is arbitrary. -/
def Claim.delayedNorm : Prop :=
  ∀ r : Roots, SecondRoots r → ∀ n h i j : ℕ, 3 ≤ n → Odd n → 0 < h → i < j →
    Nat.card (Set.range (normCoset r n h i j)) =
      if j < h then 1 else 3 ^ min (3 ^ i) (ram h)

/-! ### Determinant coordinates of an integral Rubin element -/

abbrev Tuple (j : ℕ) := ZMod (3 ^ j) → ℚ_[3]

def BidualIntegral {j : ℕ} (c : Tuple j) : Prop :=
  ∃ (b : Cyclic j) (a : ℤ_[3]), ∀ i, c i = (b.coeff i : ℚ_[3]) + (a : ℚ_[3]) / 3

def DetBasis {j : ℕ} (c : Tuple j) : Prop :=
  ∃ b : Cyclic j, IsUnit b ∧ ∀ i, c i = (b.coeff i : ℚ_[3])

def UnitAug {j : ℕ} (c : Tuple j) : Prop :=
  ∃ u : ℤ_[3], IsUnit u ∧ (∑ i, c i) = (u : ℚ_[3])

def down (j i : ℕ) (c : Tuple j) : Tuple i :=
  fun k => ∑ a : ZMod (3 ^ j), if a.val % (3 ^ i) = k.val then c a else 0

/-- The identity coefficient is the sum of character values divided by
the group order. A single higher inclusion suffices below that layer. -/
def Claim.leadingTermTest : Prop :=
  ∀ j : ℕ, 0 < j → ∀ c : Tuple j, BidualIntegral c → UnitAug c →
    (DetBasis c ↔ ∃ t : ℤ_[3], c 0 = (t : ℚ_[3])) ∧
      ∀ i : ℕ, i < j → DetBasis (down j i c)

end

end TruthMines.Results.IwasawaRegulatorIndex
