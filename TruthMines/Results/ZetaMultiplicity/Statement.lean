module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Order.LiminfLimsup
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticLead
public import TruthMines.Core.NumberTheory.Arith.Artin.Decompose
public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
public import TruthMines.Core.NumberTheory.Arith.Artin.Open
public import TruthMines.Core.NumberTheory.Arith.CFT.Field
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import Mathlib.Tactic.LinearCombination

/-!
# Statements for High Multiplicities of Dedekind Zeta Zeros

Defines the Dedekind zeta zero-counting quantities, critical-line frequency
predicate, fixed-field and coset-representation abbreviations, projective
subgroup vocabulary, and the headline claims:

* `Claim.split_density`
* `Claim.split_unbounded`
* `Claim.split_high_zeros`
* `Claim.split_constituent_density`
* `Claim.zeta_specification`
* `Claim.split_frequent_constituent`
* `Claim.odd_projective_square`
* `Claim.odd_projective_ternary`
* `Claim.odd_frequent_irreducible`
* `Claim.split_field_orders`
* `Claim.wreath_permutation_orders`
* `Claim.odd_regular_orders`
* `Claim.odd_dihedral_fixed_orders`
* `Claim.odd_tetrahedral_orders`
-/

@[expose] public noncomputable section

open Finset Filter Real Topology Matrix Subgroup
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField ERH
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

/-- Order of the Dedekind zeta function, using the continuation of the
trivial Hecke L-function with no omitted Euler factors. -/
def zetaOrder (K : Type) [Field K] [NumberField K] (s : ℂ) : ℤ :=
  (meromorphicOrderAt ((1 : Hecke K).L ∅) s).untopD 0

/-- Order at a nontrivial zero, extended by zero off the open strip. -/
def multiplicity (K : Type) [Field K] [NumberField K] (z : ℂ) : ℤ :=
  if 0 < z.re ∧ z.re < 1 then zetaOrder K z else 0

/-- Count a divisor up to absolute height `x`, with multiplicities. -/
def heightCount (m : ℂ → ℤ) (x : ℝ) : ℝ :=
  ∑ᶠ z, if |z.im| ≤ x then (m z : ℝ) else 0

/-- Count only zeros of multiplicity at least `n`, still with multiplicities. -/
def large (n : ℕ) (m : ℂ → ℤ) (z : ℂ) : ℤ :=
  if (n : ℤ) ≤ m z then m z else 0

/-- Fraction of the zero count contributed by zeros of order at least `n`.
Both counts weight each zero by its order. -/
def proportion (M : Type) [Field M] [NumberField M] (n : ℕ) (x : ℝ) : ℝ :=
  heightCount (large n (multiplicity M)) x / heightCount (multiplicity M) x

/-- Canonical meromorphic continuation of the ideal-counting series.
The value assigned at the simple pole is immaterial. -/
def zeta (M : Type) [Field M] [NumberField M] : ℂ → ℂ := (1 : Hecke M).L ∅

/-- Distinct ordinates in this set are separated at the scale `1 / log T`.
Points with the same ordinate cannot both occur. -/
def Spaced (T : ℝ) (S : Finset ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 ≤ log T * |z.im - w.im|

/-- A zero on the critical line with analytic order at least n. -/
def CriticalZero (Z : ℂ → ℂ) (n : ℕ) (z : ℂ) : Prop :=
  z.re = 1/2 ∧ Z z = 0 ∧ ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z z

/-- Two quantitative conclusions for a fixed order threshold. -/
structure Frequent (Z : ℂ → ℂ) (n : ℕ) : Prop where
  spaced : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℂ,
    c * (T * log T) ≤ S.card ∧ Spaced T S ∧ ∀ z ∈ S, |z.im| ≤ T ∧ CriticalZero Z n z
  local_mass : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∃ S : Finset ℂ,
    (∀ z ∈ S, |z.im-t| ≤ A / log (log t) ∧ CriticalZero Z n z) ∧
    c * log t / log (log t) ≤ ∑ z ∈ S, (((meromorphicOrderAt Z z).untopD 0 : ℤ) : ℝ)

abbrev subfield {M G : Type} [Field M] [NumberField M] [Group G]
    (ρ : G →* Gal(M/ℚ)) (H : Subgroup G) := IntermediateField.fixedField (H.map ρ)

abbrev cosetRep {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (H : Subgroup G) : Artin ℂ G :=
  perm ℂ (isOpen_discrete (H : Set G))

namespace Split

/-- The expected mass of the representations of degree `q+1`. -/
def bound (q : ℝ) : ℝ := (q + 1) * (q - 2) / (2 * q * (q - 1))

variable {F : Type*} [Field F]

def upper (a : Fˣ) (b : F) : SL(2, F) :=
  ⟨!![(a : F), b; 0, (↑a⁻¹ : F)], by simp⟩

variable (F) in
def torus : Subgroup SL(2, F) where
  carrier := {g | ∃ a, upper a 0 = g}
  one_mem' := ⟨1, by ext i j; fin_cases i <;> fin_cases j <;> simp [upper]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
    refine ⟨a * c, (Subtype.ext ?_).symm⟩
    change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![(c : F), 0; 0, (↑c⁻¹ : F)]) = _
    simp [upper, mul_comm]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a⁻¹, (inv_eq_of_mul_eq_one_right (show upper a 0 * upper a⁻¹ 0 = 1 from Subtype.ext ?_)).symm⟩
    change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![(↑a⁻¹ : F), 0; 0, (a : F)]) = (1 : Matrix (Fin 2) (Fin 2) F)
    simp [Matrix.one_fin_two]

def anti (a : Fˣ) : SL(2, F) :=
  ⟨!![0, (a : F); -(↑a⁻¹ : F), 0], by simp⟩

variable (F) in
def dihedral : Subgroup SL(2, F) where
  carrier := {g | (∃ a, upper a 0 = g) ∨ ∃ a, anti a = g}
  one_mem' := .inl ⟨1, by ext i j; fin_cases i <;> fin_cases j <;> simp [upper]⟩
  mul_mem' := by
    rintro _ _ (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine .inl ⟨a * c, (Subtype.ext ?_).symm⟩
      change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![(c : F), 0; 0, (↑c⁻¹ : F)]) = _
      simp [upper, mul_comm]
    · refine .inr ⟨a * c, (Subtype.ext ?_).symm⟩
      change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![0, (c : F); -(↑c⁻¹ : F), 0]) = _
      simp [anti, mul_comm]
    · refine .inr ⟨a * c⁻¹, (Subtype.ext ?_).symm⟩
      change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![(c : F), 0; 0, (↑c⁻¹ : F)]) = _
      simp [anti, mul_comm]
    · refine .inl ⟨-(a * c⁻¹), (Subtype.ext ?_).symm⟩
      change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![0, (c : F); -(↑c⁻¹ : F), 0]) = _
      simp [upper, mul_comm]
  inv_mem' := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine .inl ⟨a⁻¹, (inv_eq_of_mul_eq_one_right (show upper a 0 * upper a⁻¹ 0 = 1 from Subtype.ext ?_)).symm⟩
      change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![(↑a⁻¹ : F), 0; 0, (a : F)]) = (1 : Matrix (Fin 2) (Fin 2) F)
      simp [Matrix.one_fin_two]
    · refine .inr ⟨-a, (inv_eq_of_mul_eq_one_right (show anti a * anti (-a) = 1 from Subtype.ext ?_)).symm⟩
      change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![0, (-(a : F)); -(-(↑a⁻¹ : F)), 0]) = (1 : Matrix (Fin 2) (Fin 2) F)
      simp [Matrix.one_fin_two]

end Split

namespace Odd

open Split

variable {F : Type*} [Field F]

def form (a b c : F) (h : a^2 + b*c = -1) : SL(2, F) :=
  ⟨!![a,b;c,-a], by simp only [det_fin_two_of]; linear_combination -h⟩

variable (F) in
def J : SL(2, F) := form 0 1 (-1) (by simp)

variable (F) in
def proj : SL(2, F) →* PSL(2, F) := QuotientGroup.mk' _

def diagHom (F : Type*) [Field F] : Fˣ →* PSL(2,F) where
  toFun a := proj F (upper a 0)
  map_one' := by
    have h : upper (1 : Fˣ) 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [upper]
    rw [h, map_one]
  map_mul' := by
    intro x y
    have h : upper x 0 * upper y 0 = upper (x * y) 0 := Subtype.ext (by
      change (!![(x : F), 0; 0, (↑x⁻¹ : F)] * !![(y : F), 0; 0, (↑y⁻¹ : F)]) = _
      simp [upper, mul_comm])
    rw [← map_mul, h]

variable (F) in
def T := (torus F).map (proj F)

variable (F) in
def D := (dihedral F).map (proj F)

variable {G : Type*} [Group G]

structure Frame (x y r : G) : Prop where
  nontrivial : x ≠ 1
  square : x * x = 1
  cube : r ^ 3 = 1
  first : r * x = y * r
  second : r * y = x * y * r

/-- Subgroup generated by the four group and its rotation. -/
def tetra (x y r : G) : Subgroup G := zpowers x ⊔ zpowers y ⊔ zpowers r

/-- A tetrahedron in coordinates where its two chosen axes are the
Weyl involution and the diagonal involution. -/
def Tetrahedral {F : Type} [Field F] (H : Subgroup PSL(2,F)) : Prop :=
  ∃ (i : Fˣ) (r : PSL(2,F)), (i : F)^2 = -1 ∧
    Frame (proj F (J F)) (diagHom F i) r ∧ (∃ w ∈ T F, IsConj r w) ∧
    H = tetra (proj F (J F)) (diagHom F i) r

end Odd

end TruthMines.ZetaMultiplicity

namespace TruthMines.Results.ZetaMultiplicity

open TruthMines.ZetaMultiplicity

/-- A lower bound for the proportion of zeros of multiplicity at least `q+1`.
No holomorphy conjecture on irreducible Artin L-functions is needed. -/
def Claim.split_density : Prop :=
  ∀ {M : Type} [Field M] [NumberField M] {F : Type} [Field F] [CharP F 2] [Fintype F]
    (ρ : SL(2, F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (_hq : 2 < Fintype.card F),
    Split.bound (Fintype.card F : ℝ) ≤ liminf (proportion M (Fintype.card F + 1)) atTop

/-- Zeros realizing the threshold occur at unbounded height. -/
def Claim.split_unbounded : Prop :=
  ∀ {M : Type} [Field M] [NumberField M] {F : Type} [Field F] [CharP F 2] [Fintype F]
    (ρ : SL(2, F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (_hq : 2 < Fintype.card F) (T : ℝ),
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧
      (Fintype.card F : ℤ) + 1 ≤ zetaOrder M z

/-- The order bound applies to the actual meromorphic continuation. -/
def Claim.split_high_zeros : Prop :=
  ∀ {M : Type} [Field M] [NumberField M] {F : Type} [Field F] [CharP F 2] [Fintype F]
    (ρ : SL(2, F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (_hq : 2 < Fintype.card F) (T : ℝ),
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ zeta M z = 0 ∧
      (Fintype.card F : WithTop ℤ) + 1 ≤ meromorphicOrderAt (zeta M) z

/-- Every permutation multiplicity in every fixed field of an even SL₂ action
occurs with positive lower density. -/
def Claim.split_constituent_density : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F)),
    0 < liminf (proportion (subfield ρ H) ((cosetRep H).mult i)) atTop

def Claim.zeta_specification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], IsDedekindZeta K (zeta K)

/-- Every permutation multiplicity in every fixed field of an even
SL₂ action occurs as a lower bound for orders at many distinct,
well-separated zeros and in every sufficiently high short interval. -/
def Claim.split_frequent_constituent : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F))
    {Z : ℂ → ℂ} (_hZ : IsDedekindZeta (subfield ρ H) Z),
    Frequent Z ((cosetRep H).mult i)

/-- At the threshold q+1, the stronger lower bound 1/q applies for q = 1 mod 4. -/
def Claim.odd_projective_square : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (_hq : Fintype.card F % 4 = 1) {Z : ℂ → ℂ} (_hZ : IsDedekindZeta M Z),
    1 / (Fintype.card F : ℝ) ≤ liminf (proportion M (Fintype.card F + 1)) atTop ∧
      Frequent Z (Fintype.card F + 1)

/-- In characteristic three the tetrahedral comparison also works when q = 3 mod 4. -/
def Claim.odd_projective_ternary : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ) [CharP F 3]
    (_hq : 3 < Fintype.card F) {Z : ℂ → ℂ} (_hZ : IsDedekindZeta M Z),
    ((Fintype.card F : ℝ)-3) / (Fintype.card F * ((Fintype.card F : ℝ)-1)) ≤
      liminf (proportion M (Fintype.card F + 1)) atTop ∧ Frequent Z (Fintype.card F + 1)

/-- The order bound applies to each irreducible degree, including the maximum. -/
def Claim.odd_frequent_irreducible : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PGL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]
    (_hq : 3 < Fintype.card F) (_hf : Fintype.card F % 4 = 1 ∨ ringChar F = 3)
    (i : Irr ℂ PGL(2,F)) {Z : ℂ → ℂ} (_hZ : IsDedekindZeta M Z),
    Frequent Z i.rep.dim

/-- For q = 2^f, field conjugacy of step r gives the threshold (f/r)(q+1). -/
def Claim.split_field_orders : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    {Z : ℂ → ℂ} (ρ : SL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    {f r d : ℕ} (_hf : 3 ≤ f) (_hq : Fintype.card F = 2^f) (_hr : 0 < r)
    (_hd : r*d = f)
    (_he : ∀ a : Fˣ, IsConj (ρ (Split.upper a 0)) (ρ (Split.upper (a ^ (2^r)) 0)))
    (_hZ : IsDedekindZeta M Z),
    ((Fintype.card F : ℝ)+1) * Nat.totient (Fintype.card Fˣ) /
      (2*((Fintype.card Fˣ : ℝ)*Fintype.card F)) ≤
      liminf (proportion M (d * (Fintype.card F+1))) atTop ∧
    Frequent Z (d * (Fintype.card F+1))

/-- Distinct principal-series choices up to inversion give the threshold n! (q+1)^n. -/
def Claim.wreath_permutation_orders : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    {Z : ℂ → ℂ} {n : ℕ}
    (ρ : (Fin n → SL(2,F)) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (_hp : ∀ (σ : Equiv.Perm (Fin n)) g, IsConj (ρ g) (ρ (g ∘ σ)))
    (_hn : 2*n + 2 ≤ Fintype.card F) (_hZ : IsDedekindZeta M Z),
    ((Fintype.card F : ℝ)+1)^n *
      ((∏ j ∈ range n, (Fintype.card Fˣ - (2*j+1)) : ℕ) : ℝ) /
      (2^n * ((Fintype.card Fˣ : ℝ) * Fintype.card F)^n) ≤
      liminf (proportion M (n.factorial * (Fintype.card F+1)^n)) atTop ∧
    Frequent Z (n.factorial * (Fintype.card F+1)^n)

/-- Order q−1 in the top field for every odd q ≥ 7. -/
def Claim.odd_regular_orders : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    (_hq : Fintype.card F % 2 = 1) (_hl : 7 ≤ Fintype.card F)
    {Z : ℂ → ℂ} (_hZ : IsDedekindZeta M Z),
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      liminf (proportion M (Fintype.card F - 1)) atTop ∧
    Frequent Z (Fintype.card F - 1)

/-- The split torus normalizer gives many double or higher zeros.
The fixed field is primitive and nonnormal for q ≥ 23. -/
def Claim.odd_dihedral_fixed_orders : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    (_hq : Fintype.card F % 8 = 7),
    (∃ i : Irr ℂ PSL(2,F), 2 ≤ (cosetRep (Odd.D F)).mult i) ∧
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      liminf (proportion (subfield ρ (Odd.D F)) 2) atTop ∧
    (∀ ⦃Z : ℂ → ℂ⦄, IsDedekindZeta (subfield ρ (Odd.D F)) Z → Frequent Z 2) ∧
    (23 ≤ Fintype.card F → subfield ρ ⊤ ⋖ subfield ρ (Odd.D F) ∧
      (letI := (IntermediateField.inclusion
        (IntermediateField.fixedField_le (Subgroup.map_mono (le_top : Odd.D F ≤ ⊤)) :
          subfield ρ ⊤ ≤ subfield ρ (Odd.D F))).toAlgebra
       ¬ Normal (subfield ρ ⊤) (subfield ρ (Odd.D F))))

/-- A stabilizer of order twelve for which both the constituent multiplicity
and the threshold on the critical line are at least ⌊q/12⌋. -/
def Claim.odd_tetrahedral_orders : Prop :=
  ∀ {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (_hρ : Function.Injective ρ)
    [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    (_hq : Fintype.card F % 12 = 1),
    ∃ H : Subgroup PSL(2,F), Odd.Tetrahedral H ∧ Nat.card H = 12 ∧
      (∃ i : Irr ℂ PSL(2,F), Fintype.card F / 12 ≤ (cosetRep H).mult i) ∧
      ((Fintype.card F : ℝ) - 3) / (2 * Fintype.card F) ≤
        liminf (proportion (subfield ρ H) (Fintype.card F / 12)) atTop ∧
      (∀ ⦃Z : ℂ → ℂ⦄, IsDedekindZeta (subfield ρ H) Z → Frequent Z (Fintype.card F / 12)) ∧
      ((Fintype.card F).Prime → Fintype.card F % 24 = 13 →
        (Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3) →
        subfield ρ ⊤ ⋖ subfield ρ H ∧
          (letI := (IntermediateField.inclusion
            (IntermediateField.fixedField_le (Subgroup.map_mono (le_top : H ≤ ⊤)) :
              subfield ρ ⊤ ≤ subfield ρ H)).toAlgebra
           ¬ Normal (subfield ρ ⊤) (subfield ρ H)))

end TruthMines.Results.ZetaMultiplicity
