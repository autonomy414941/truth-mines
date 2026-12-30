module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
Divisibility of higher-twist integral cohomology for the trace-zero
quintic motive. These statements use cocycles on actual absolute Galois
groups. A multiple by a power of three accounts for the torsion quotient.
-/

@[expose] public section

namespace TruthMines.Results.QuinticRegulatorDescent

open scoped Padic
open Polynomial

noncomputable section

abbrev A := AlgebraicClosure ℚ
abbrev G := A ≃ₐ[ℚ] A
abbrev Base := IntermediateField ℚ A
abbrev Roots := Fin 5 → A
abbrev Vec := Fin 5 → ℤ_[3]

def Enumerates (r : Roots) : Prop :=
  Function.Injective r ∧ ∀ x : A, x ^ 5 - x - 1 = 0 ↔ ∃ i, r i = x

open Classical in
def idx (r : Roots) (x : A) : Fin 5 :=
  if h : ∃ i, r i = x then Classical.choose h else 0

def chi (g : G) : ℤ_[3] :=
  (cyclotomicCharacter A 3 g.toRingEquiv).val

def act (r : Roots) (n : ℕ) (g : G) (v : Vec) : Vec :=
  fun i => chi g ^ n * v (idx r (g.symm (r i)))

def TraceZero (v : Vec) : Prop := (∑ i, v i) = 0

def Cocycle (r : Roots) (n : ℕ) (c : G → Vec) : Prop :=
  Continuous c ∧ (∀ g, TraceZero (c g)) ∧
  ∀ g h, c (g * h) = c g + act r n g (c h)

def LocalCocycle (r : Roots) (n : ℕ) (E : Base) (b : E.fixingSubgroup → Vec) : Prop :=
  Continuous b ∧ (∀ g, TraceZero (b g)) ∧
  ∀ g h, b (g * h) = b g + act r n g.val (b h)

/-- Divisibility of the restricted class by 3^s in H¹ modulo torsion. -/
def DivAt (r : Roots) (n : ℕ) (c : G → Vec) (E : Base) (s : ℕ) : Prop :=
  ∃ (b : E.fixingSubgroup → Vec) (k : ℕ) (t : Vec),
    LocalCocycle r n E b ∧ TraceZero t ∧
    ∀ g : E.fixingSubgroup,
      (3 : ℤ_[3]) ^ k • (c g.val - (3 : ℤ_[3]) ^ s • b g) =
        act r n g.val t - t

def FullLoss (r : Roots) (n : ℕ) (E : Base) (a : ℕ) : Prop :=
  ∀ c, Cocycle r n c → DivAt r n c E a

def ExactLoss (r : Roots) (n : ℕ) (E : Base) (a : ℕ) : Prop :=
  FullLoss r n E a ∧
  ∀ c, Cocycle r n c → DivAt r n c E (a + 1) → DivAt r n c ⊥ 1

def Uniform (r : Roots) (E : Base) (a : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → FullLoss r n E a

def lengthAt (a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range a, (a - (j + padicValNat 3 (Nat.factorial j)))

def leastDegree (a : ℕ) : ℕ := 3 ^ (16 * lengthAt a)

/-- The degree formula for simultaneous divisibility at all higher twists. -/
def Claim.minimum : Prop :=
  ∀ r : Roots, Enumerates r → ∀ a : ℕ, 0 < a →
    (∀ E : Base, Module.Finite ℚ E → Uniform r E a →
      leastDegree a ∣ Module.finrank ℚ E) ∧
    ∃ B : Base, Module.Finite ℚ B ∧ Module.finrank ℚ B = leastDegree a ∧
      ∀ n : ℕ, 2 ≤ n → ExactLoss r n B a

/-- Least Galois solution under inclusion, with its degree and exact losses. -/
def Claim.galois : Prop :=
  ∀ r : Roots, Enumerates r → ∀ a : ℕ, 0 < a →
    ∃ D : Base, Module.Finite ℚ D ∧ IsGalois ℚ D ∧
      Module.finrank ℚ D = 240 * 3 ^ (a - 1) * leastDegree a ∧
      (∀ n : ℕ, 2 ≤ n → ExactLoss r n D a) ∧
      ∀ E : Base, Module.Finite ℚ E → IsGalois ℚ E → Uniform r E a → D ≤ E

/-- The additive size of the evaluation image on multiples of three. -/
def Claim.interpolation : Prop :=
  ∀ a : ℕ, 0 < a →
    Nat.card (Set.range (fun f : Polynomial (ZMod (3 ^ a)) =>
      fun y : ZMod (3 ^ a) => f.eval (3 * y))) = 3 ^ lengthAt a

def row (z : Fin 2 → G → Vec) (coeff : Fin 2 → ℤ_[3]) (g : G) : Vec :=
  ∑ i, coeff i • z i g

def BasisClasses (r : Roots) (n : ℕ) (z : Fin 2 → G → Vec) : Prop :=
  (∀ i, Cocycle r n (z i)) ∧ ∀ c, Cocycle r n c →
    ∃! coeff : Fin 2 → ℤ_[3], ∃ t : Vec, TraceZero t ∧
      ∀ g, c g - row z coeff g = act r n g t - t

def RadicalData (r : Roots) (a : Fin 2 → ℕ) (u : Fin 2 → Roots) : Prop :=
  (∀ i, (∏ j, u i j) = 1) ∧
  ∀ i j, u i j ^ (3 ^ a i) = r j - (i.val : A)

def radicalField (u : Fin 2 → Roots) : Base :=
  IntermediateField.adjoin ℚ (Set.range fun i => ∑ j, u i j)

def deficit (n a : ℕ) : ℕ := min a (padicValNat 3 (2 ^ (n - 1) - 1))

/-- Two elementary divisors of the restriction lattice in explicit fields. -/
def Claim.radicals : Prop :=
  ∀ r : Roots, Enumerates r → ∀ (a : Fin 2 → ℕ) (u : Fin 2 → Roots),
    RadicalData r a u →
    Module.finrank ℚ (radicalField u) = 3 ^ (4 * (a 0 + a 1)) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ z, BasisClasses r n z ∧
      ∀ (coeff : Fin 2 → ℤ_[3]) (s : ℕ),
        DivAt r n (row z coeff) (radicalField u) s ↔
          ∀ i, (3 : ℤ_[3]) ^ s ∣ 3 ^ (deficit n (a i)) * coeff i

def InKernel (r : Roots) (g : G) : Prop := (∀ i, g (r i) = r i) ∧ chi g = 1

def IndependentByWeight {k : ℕ} (r : Roots) (n : Fin k → ℕ)
    (z : Fin k → G → Vec) : Prop :=
  ∀ (m : ℕ) (coeff : Fin k → ℤ_[3]) (t : Vec), TraceZero t →
    (∀ g, (∑ i, if n i = m then coeff i • z i g else 0) = act r m g t - t) →
      ∀ i, n i = m → coeff i = 0

def Unbounded (r : Roots) (n : ℕ) (z : G → Vec) (K : Base) : Prop :=
  ∀ s : ℕ, ∃ E : Base, E ≤ K ∧ Module.Finite ℚ E ∧ DivAt r n z E s

/-- The restrictions of k independent unbounded directions jointly have
open image in rank 4*k over the cyclotomic splitting field. They vanish
on the absolute group of its compositum with the prescribed tower. -/
def Claim.towerRank : Prop :=
  ∀ r : Roots, Enumerates r → ∀ (K : Base) (k : ℕ) (n : Fin k → ℕ)
    (z : Fin k → G → Vec), IndependentByWeight r n z →
      (∀ i, 2 ≤ n i ∧ Cocycle r (n i) (z i) ∧ Unbounded r (n i) (z i) K) →
      (∀ g : G, InKernel r g → g ∈ K.fixingSubgroup → ∀ i, z i g = 0) ∧
      ∃ b : ℕ, ∀ v : Fin k → Vec, (∀ i, TraceZero (v i)) →
        ∃ g : G, InKernel r g ∧ ∀ i, z i g = (3 : ℤ_[3]) ^ b • v i

end

end TruthMines.Results.QuinticRegulatorDescent
