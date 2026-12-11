import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Partrec
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Structural Reductions, Computable Schedule Elimination, and 4-Canonical Genus Barriers in `EffectiveFaltings` and `EffectiveShafarevich`

This module formalizes the verbatim definitions and target `Statement` propositions of two of
Levent Alpöge's forty-one public Lean 4 statement files (released December 7, 2026) —
`EffectiveFaltings.lean` and `EffectiveShafarevich.lean` — and proves pure-kernel non-weakening
clause eliminations, canonical bad-reduction minimality theorems, and sharp genus-threshold
barriers:

1. **Elimination of the Existential Computable Schedule in `EffectiveFaltings.Statement`**:
   - Proves `computable_ack_seventeen_shift` (`Computable (fun b => ack 17 (b + 5))`),
     `ef_coordinates_ne_zero`, `ef_coordinates_smul_unit`, and the single-chart characterization
     `charts_fin_one_coordinates_iff_ne_zero` (`c.Coordinates P y ↔ y ≠ 0` for `c : A.Charts 1`).
   - Proves `ef_coeffHeight_nonneg`, `ef_one_le_one_add_log_abs_discr`, and `ef_offCosetsWith_mono`,
     yielding the exact non-weakening schedule-elimination equivalence
     `exists_statementWith_iff_ackOffCosets`:
     `(∃ a, EffectiveFaltings.StatementWith a) ↔
       EffectiveFaltings.AbelianSetting.OffCosetsWith
         (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5))`,
     and the top-level equivalence `effectiveFaltingsStatement_iff_ackOffCosets_and_additionLaws`.

2. **Canonical Minimal Bad-Reduction Locus and 4-Canonical Genus Threshold Necessity in
   `EffectiveShafarevich`**:
   - Proves `shaf_absoluteLogHeight_nonneg`, `one_le_conductorSize`, `conductorSize_mono`,
     `isGoodOutside_mono`, and `isGoodOutside_inter`.
   - Constructs `minimalBadLocus C S` and proves universal minimality
     (`isGoodOutside_iff_minimalBadLocus_subset`), ambient independence (`minimalBadLocus_unique`),
     and optimal conductor sharpness (`smallModel_attains_minimalBadLocus_bound`).
   - Proves `hasPlaneModel_pos_degree_and_nonneg_height` (`HasPlaneModel F K n B → 1 ≤ n ∧ 0 ≤ B`),
     `not_hasPlaneModel_zero` (`¬ HasPlaneModel F K 0 B`), and the 4-canonical degree barrier
     `not_hasPlaneModel_fourCanonical_of_genus_le_one` (`C.genus ≤ 1 →
       ¬ HasPlaneModel F C.field (8 * C.genus - 8) B`), demonstrating why `2 ≤ C.genus` is
     algebraically forced by the `8 * C.genus - 8` plane-model degree bound in `SmallModel`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.MordellFaltingsShafarevichReductions

/-! ## 1. Verbatim Definitions of `EffectiveFaltings.lean` and `EffectiveShafarevich.lean` -/

namespace EffectiveFaltings

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
  Module

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k,
    ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
      value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
      ⊤ ≤ P.left ⁻¹ᵁ domain j →
        value P.left (domain j) s = p.eval₂ e fun i => value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

noncomputable section

namespace Corollaries.LogCotangent

open NumberField Height Module MvPolynomial

def Homogeneous {r : ℕ} {ι L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial
  Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ}
    (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y,
    Set.range P.left ⊆ X → Set.range Q.left ⊆ X →
    c.Coordinates P x → c.Coordinates Q y →
      (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 →
          c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ)
    (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
    Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) →
    c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F),
      c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.Point (algebraMap F Algebraic)),
          Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ)
    (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X →
      ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
        (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F),
        Homogeneous σ ∧
        (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
          ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧
        c.IsLawOn X law

end AbelianSetting

def StatementWith (a : ℕ → ℕ) : Prop :=
  Computable a ∧ (AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ∧ ∀ b, a b ≤ ack 17 (b + 5)

def Statement : Prop :=
  (∃ a : ℕ → ℕ, StatementWith a) ∧ AbelianSetting.AdditionLawsExist

end EffectiveFaltings

namespace EffectiveShafarevich

namespace AbcStatement

open NumberField Height Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain IntermediateField Module AbcStatement

def HasPlaneModel (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K]
    (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F),
    adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
      MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧
      ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B

def conductorSize (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

end Arithmetic.CurveReduction

end

noncomputable section

namespace Arithmetic

open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) :
    Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve

attribute [instance] smooth proper integral

variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def HasGoodReduction (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
    Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

open NumberField IsDedekindDomain

def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring

end SmoothCurve

end Arithmetic

end

namespace Arithmetic.SmoothCurve

open CurveReduction Module NumberField IsDedekindDomain

def SmallModel (A : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))),
    2 ≤ C.genus → C.IsGoodOutside S →
      HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)

end Arithmetic.SmoothCurve

def Statement : Prop :=
  Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))

end EffectiveShafarevich

/-! ## 2. Computable Schedule Elimination and Projective Chart Laws in `EffectiveFaltings` -/

section EffectiveFaltingsReductions

open EffectiveFaltings
open EffectiveFaltings.AbelianSetting
open EffectiveFaltings.Corollaries.LogCotangent
open CategoryTheory AlgebraicGeometry MonObj

/-- The shifted Ackermann row `fun b => ack 17 (b + 5)` appearing in `EffectiveFaltings.StatementWith`
is total computable (`Computable`). -/
theorem computable_ack_seventeen_shift : Computable (fun b : ℕ => ack 17 (b + 5)) := by
  have hS : Computable Nat.succ := Primrec.succ.to_comp
  have hAdd5 : Computable (fun b : ℕ => b + 5) :=
    hS.comp (hS.comp (hS.comp (hS.comp hS)))
  exact computable₂_ack.comp (Computable.const 17) hAdd5

/-- Every projective coordinate tuple `y` satisfying `c.Coordinates P y` is nonzero. -/
theorem ef_coordinates_ne_zero {K : Ground} {m : ℕ} {A : AbelianVariety K}
    (c : A.Charts m) {P : A.Point (algebraMap K Algebraic)} {y : Fin m → Algebraic}
    (hCoord : c.Coordinates P y) : y ≠ 0 := by
  rcases hCoord with ⟨j, _, hUnit, _⟩
  intro hy0
  have h0 : y j = 0 := by simp [hy0]
  exact hUnit.ne_zero h0

/-- Projective unit-scaling invariance of `c.Coordinates P y`. -/
theorem ef_coordinates_smul_unit {K : Ground} {m : ℕ} {A : AbelianVariety K}
    (c : A.Charts m) {P : A.Point (algebraMap K Algebraic)} {y : Fin m → Algebraic}
    (hCoord : c.Coordinates P y) {u : Algebraic} (hu : IsUnit u) :
    c.Coordinates P (u • y) := by
  rcases hCoord with ⟨j, hDom, hUnit, hEq⟩
  refine ⟨j, hDom, hu.mul hUnit, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hEq i, _root_.mul_assoc]

/-- On any single-chart cover `c : A.Charts 1` (`r = 0`), `c.Coordinates P y` collapses to `y ≠ 0`,
independently of the geometric point `P`. -/
theorem charts_fin_one_coordinates_iff_ne_zero {K : Ground} {A : AbelianVariety K}
    (c : A.Charts 1) (P : A.Point (algebraMap K Algebraic)) (y : Fin 1 → Algebraic) :
    c.Coordinates P y ↔ y ≠ 0 := by
  constructor
  · exact ef_coordinates_ne_zero c
  · intro hy
    have hy0 : y 0 ≠ 0 := by
      intro h0
      apply hy
      ext i
      rw [Subsingleton.elim i 0]
      exact h0
    have hDomTop : c.domain 0 = ⊤ := by
      apply top_unique
      rw [← c.cover]
      exact iSup_le fun j => by rw [Subsingleton.elim j 0]
    have hPreTop : ⊤ ≤ P.left ⁻¹ᵁ c.domain 0 := by
      rw [hDomTop]
      exact le_rfl
    refine ⟨0, hPreTop, isUnit_iff_ne_zero.mpr hy0, fun i => ?_⟩
    rw [Subsingleton.elim i 0, c.ratio_self 0]
    dsimp [EffectiveFaltings.AbelianSetting.value]
    simp only [hPreTop, ↓reduceDIte]
    have hValOne :
        (Scheme.ΓSpecIso (CommRingCat.of Algebraic)).hom
          (P.left.appLE (c.domain 0) ⊤ hPreTop 1) = 1 := by
      change ((Scheme.ΓSpecIso (CommRingCat.of Algebraic)).hom).hom
        ((P.left.appLE (c.domain 0) ⊤ hPreTop).hom 1) = 1
      simp
    rw [hValOne, _root_.mul_one]

/-- Every polynomial coefficient height `coeffHeight p` in `EffectiveFaltings` is nonnegative. -/
theorem ef_coeffHeight_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) :
    0 ≤ coeffHeight p :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

/-- Every number field `F` satisfies `1 ≤ 1 + Real.log |(discr F : ℝ)|`. -/
theorem ef_one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  have hcast : ((|NumberField.discr F| : ℤ) : ℝ) = |(NumberField.discr F : ℝ)| := Int.cast_abs
  have hLog : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [← hcast]
    exact Real.log_nonneg (by exact_mod_cast h1)
  linarith

/-- Monotonicity of `EffectiveFaltings.AbelianSetting.OffCosetsWith a B` in `(a, B)`. -/
theorem ef_offCosetsWith_mono {a₁ a₂ : ℕ → ℕ} {B₁ B₂ : ℕ → ℕ → ℕ}
    (ha : ∀ g, a₁ g ≤ a₂ g) (hB : ∀ g d, B₁ g d ≤ B₂ g d)
    (hOff : OffCosetsWith a₁ B₁) : OffCosetsWith a₂ B₂ := by
  intro g F _ A r c X m n σ law hHom hCut hLaw hDim hDegσ hDegLaw P z hCoord hRange
  rcases hOff g F A r c X m n σ law hHom hCut hLaw hDim hDegσ hDegLaw P z hCoord hRange with
    hCoset | hHeight
  · exact Or.inl hCoset
  · right
    have hCoeffSum :
        0 ≤ ∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => ef_coeffHeight_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ef_coeffHeight_nonneg _)
    have hDiscr : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| :=
      le_trans zero_le_one (ef_one_le_one_add_log_abs_discr F)
    have hTerm1 :
        (a₁ g : ℝ) * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) ≤
          (a₂ g : ℝ) * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha g) hCoeffSum
    have hTerm2 :
        (B₁ g (Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|) ≤
          (B₂ g (Module.finrank ℚ F) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB g (Module.finrank ℚ F)) hDiscr
    linarith

/-- On `X = Set.univ`, whenever `A.Point (algebraMap F Algebraic)` is infinite, the coset-containment
disjunct of `OffCosetsWith` holds unconditionally via `H = ⊤`. -/
theorem offCosetsWith_coset_branch_on_univ {F : Ground} {A : AbelianVariety F}
    [Infinite (A.Point (algebraMap F Algebraic))]
    (P : A.Point (algebraMap F Algebraic)) :
    ∃ H : Subgroup (A.Point (algebraMap F Algebraic)),
      Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ (Set.univ : Set A.X.left) :=
  ⟨⊤, Infinite.of_injective (fun x => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup _))) (fun _ _ h => Subtype.mk.inj h), fun _ _ => Set.subset_univ _⟩

/-- **Exact Elimination of the Existential Computable Schedule in `EffectiveFaltings`**:
`∃ a : ℕ → ℕ, StatementWith a` is strictly equivalent both to
`StatementWith (fun b => ack 17 (b + 5))` and to the concrete Ackermann bound
`OffCosetsWith (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5))`. -/
theorem exists_statementWith_iff_ackOffCosets :
    (∃ a : ℕ → ℕ, EffectiveFaltings.StatementWith a) ↔
      OffCosetsWith (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5)) := by
  constructor
  · rintro ⟨a, _, hOff, hLe⟩
    exact ef_offCosetsWith_mono hLe
      (fun g d => by simpa [Nat.add_assoc] using hLe (g + d)) hOff
  · intro hOffAck
    refine ⟨fun b => ack 17 (b + 5), computable_ack_seventeen_shift, ?_, fun _ => le_rfl⟩
    simpa [Nat.add_assoc] using hOffAck

/-- **Exact Top-Level Simplification of `EffectiveFaltings.Statement`**:
Eliminates the existential computable schedule `a : ℕ → ℕ` without weakening any hypothesis. -/
theorem effectiveFaltingsStatement_iff_ackOffCosets_and_additionLaws :
    EffectiveFaltings.Statement ↔
      OffCosetsWith (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5)) ∧
        AdditionLawsExist :=
  and_congr_left' exists_statementWith_iff_ackOffCosets

end EffectiveFaltingsReductions

/-! ## 3. Canonical Minimal Bad-Reduction Locus and 4-Canonical Genus Barrier in
`EffectiveShafarevich` -/

section EffectiveShafarevichReductions

open EffectiveShafarevich
open EffectiveShafarevich.AbcStatement
open EffectiveShafarevich.Arithmetic
open EffectiveShafarevich.Arithmetic.CurveReduction
open EffectiveShafarevich.Arithmetic.SmoothCurve

/-- Nonnegativity of `EffectiveShafarevich.AbcStatement.absoluteLogHeight`. -/
theorem shaf_absoluteLogHeight_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ EffectiveShafarevich.AbcStatement.absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_absNorm_nonneg {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    0 ≤ Real.log (Ideal.absNorm l.asIdeal) := by
  rcases Nat.eq_zero_or_pos (Ideal.absNorm l.asIdeal) with h0 | hpos
  · rw [h0]
    simp
  · exact Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ (Ideal.absNorm l.asIdeal : ℝ))

/-- Every conductor size `conductorSize F S` satisfies `1 ≤ conductorSize F S`. -/
theorem one_le_conductorSize (F : Type) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) :
    1 ≤ conductorSize F S := by
  dsimp [conductorSize]
  have hDiscr := ef_one_le_one_add_log_abs_discr F
  have hSum : 0 ≤ (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / Module.finrank ℚ F :=
    div_nonneg (Finset.sum_nonneg fun l _ => log_absNorm_nonneg l) (Nat.cast_nonneg _)
  linarith

/-- Monotonicity of `conductorSize F S` with respect to finite prime-set inclusion `S₁ ⊆ S₂`. -/
theorem conductorSize_mono (F : Type) [Field F] [NumberField F]
    {S₁ S₂ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (hSub : S₁ ⊆ S₂) :
    conductorSize F S₁ ≤ conductorSize F S₂ := by
  dsimp [conductorSize]
  have hSumLe :
      ∑ l ∈ S₁, Real.log (Ideal.absNorm l.asIdeal) ≤
        ∑ l ∈ S₂, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub fun l _ _ => log_absNorm_nonneg l
  have hDivLe :
      (∑ l ∈ S₁, Real.log (Ideal.absNorm l.asIdeal)) / Module.finrank ℚ F ≤
        (∑ l ∈ S₂, Real.log (Ideal.absNorm l.asIdeal)) / Module.finrank ℚ F :=
    div_le_div_of_nonneg_right hSumLe (Nat.cast_nonneg _)
  linarith

/-- Enlarging the excluded prime set preserves `IsGoodOutside`. -/
theorem isGoodOutside_mono {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    {S₁ S₂ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (hSub : S₁ ⊆ S₂) (hGood : C.IsGoodOutside S₁) :
    C.IsGoodOutside S₂ :=
  fun l hl => hGood l (fun hMem => hl (hSub hMem))

/-- Good reduction outside `S₁` and outside `S₂` implies good reduction outside `S₁ ∩ S₂`. -/
theorem isGoodOutside_inter {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    [DecidableEq (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))]
    {S₁ S₂ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (h₁ : C.IsGoodOutside S₁) (h₂ : C.IsGoodOutside S₂) :
    C.IsGoodOutside (S₁ ∩ S₂) := by
  intro l hl
  rw [Finset.mem_inter, not_and_or] at hl
  rcases hl with hl₁ | hl₂
  · exact h₁ l hl₁
  · exact h₂ l hl₂

/-- The canonical minimal bad-reduction prime finset extracted from any ambient excluded set `S`. -/
noncomputable def minimalBadLocus {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) :
    Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) := by
  classical
  exact S.filter fun l => ¬ C.HasGoodReduction (l.valuation F).valuationSubring

/-- `minimalBadLocus C S` is always a subset of `S`. -/
theorem minimalBadLocus_subset {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) :
    minimalBadLocus C S ⊆ S := by
  classical
  dsimp [minimalBadLocus]
  exact Finset.filter_subset _ S

/-- Whenever `C.IsGoodOutside S`, `C` already has good reduction outside `minimalBadLocus C S`. -/
theorem isGoodOutside_minimalBadLocus {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (hGood : C.IsGoodOutside S) :
    C.IsGoodOutside (minimalBadLocus C S) := by
  classical
  intro l hl
  dsimp [minimalBadLocus] at hl
  rw [Finset.mem_filter] at hl
  by_cases hMem : l ∈ S
  · by_contra hNotGood
    exact hl ⟨hMem, hNotGood⟩
  · exact hGood l hMem

/-- **Universal Minimality of `minimalBadLocus`**:
Whenever `C.IsGoodOutside S`, an arbitrary finset `S'` satisfies `C.IsGoodOutside S'` if and only
if `minimalBadLocus C S ⊆ S'`. -/
theorem isGoodOutside_iff_minimalBadLocus_subset {F : Type} [Field F] [NumberField F]
    (C : SmoothCurve F)
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (hGood : C.IsGoodOutside S)
    (S' : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) :
    C.IsGoodOutside S' ↔ minimalBadLocus C S ⊆ S' := by
  classical
  constructor
  · intro hGood' l hl
    dsimp [minimalBadLocus] at hl
    rw [Finset.mem_filter] at hl
    by_contra hNotMem
    exact hl.2 (hGood' l hNotMem)
  · intro hSub
    exact isGoodOutside_mono C hSub (isGoodOutside_minimalBadLocus C hGood)

/-- **Ambient Independence of `minimalBadLocus`**:
Any two finsets `S₁, S₂` satisfying `C.IsGoodOutside S₁` and `C.IsGoodOutside S₂` yield the exact
same minimal bad-reduction finset `minimalBadLocus C S₁ = minimalBadLocus C S₂`. -/
theorem minimalBadLocus_unique {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    {S₁ S₂ : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (h₁ : C.IsGoodOutside S₁) (h₂ : C.IsGoodOutside S₂) :
    minimalBadLocus C S₁ = minimalBadLocus C S₂ := by
  apply Finset.Subset.antisymm
  · exact (isGoodOutside_iff_minimalBadLocus_subset C h₁ (minimalBadLocus C S₂)).mp
      (isGoodOutside_minimalBadLocus C h₂)
  · exact (isGoodOutside_iff_minimalBadLocus_subset C h₂ (minimalBadLocus C S₁)).mp
      (isGoodOutside_minimalBadLocus C h₁)

/-- Monotonicity of `HasPlaneModel F K n B` in both degree `n` and height `B`. -/
theorem hasPlaneModel_mono {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [Algebra F K] {n₁ n₂ : ℕ} {B₁ B₂ : ℝ}
    (hn : n₁ ≤ n₂) (hB : B₁ ≤ B₂) (hModel : HasPlaneModel F K n₁ B₁) :
    HasPlaneModel F K n₂ B₂ := by
  rcases hModel with ⟨z, G, hAdj, hIrr, hEv, hDeg, hHt⟩
  exact ⟨z, G, hAdj, hIrr, hEv, le_trans hDeg hn, le_trans hHt hB⟩

/-- Monotonicity of `SmallModel A` in the schedule `A : ℕ → ℕ`. -/
theorem smallModel_mono {A₁ A₂ : ℕ → ℕ} (hA : ∀ b, A₁ b ≤ A₂ b)
    (hSM : SmallModel A₁) : SmallModel A₂ := by
  intro F _ _ C S hg hGood
  have hCond : 0 ≤ conductorSize F S :=
    le_trans zero_le_one (one_le_conductorSize F S)
  refine hasPlaneModel_mono le_rfl ?_ (hSM F C S hg hGood)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA _) hCond

/-- **Intrinsic Minimal-Conductor Upgrade of `SmallModel`**:
Under `SmallModel A`, every smooth curve `C / F` with `2 ≤ C.genus` and `C.IsGoodOutside S` admits
a degree-`(8 * C.genus - 8)` plane model bounded by the intrinsic minimal conductor
`conductorSize F (minimalBadLocus C S) ≤ conductorSize F S`. -/
theorem smallModel_attains_minimalBadLocus_bound {A : ℕ → ℕ} (hSM : SmallModel A)
    (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hg : 2 ≤ C.genus) (hGood : C.IsGoodOutside S) :
    HasPlaneModel F C.field (8 * C.genus - 8)
      (A (C.genus + Module.finrank ℚ F) * conductorSize F (minimalBadLocus C S)) ∧
    conductorSize F (minimalBadLocus C S) ≤ conductorSize F S :=
  ⟨hSM F C (minimalBadLocus C S) hg (isGoodOutside_minimalBadLocus C hGood),
   conductorSize_mono F (minimalBadLocus_subset C S)⟩

/-- Every plane model `HasPlaneModel F K n B` forces positive degree `1 ≤ n` and nonnegative height
`0 ≤ B`. -/
theorem hasPlaneModel_pos_degree_and_nonneg_height
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {n : ℕ} {B : ℝ} (hModel : HasPlaneModel F K n B) :
    1 ≤ n ∧ 0 ≤ B := by
  rcases hModel with ⟨_, G, _, hIrr, _, hDeg, hHt⟩
  refine ⟨?_, le_trans (Finset.sum_nonneg fun _ _ => shaf_absoluteLogHeight_nonneg _) hHt⟩
  by_contra hlt
  have hDeg0 : G.totalDegree = 0 := by omega
  have hEqC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hDeg0
  by_cases hc : G.coeff 0 = 0
  · rw [hEqC, hc, map_zero] at hIrr
    exact not_irreducible_zero hIrr
  · have hUnit : IsUnit G := by
      rw [hEqC]
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    exact hIrr.not_isUnit hUnit

/-- Degree `0` never admits a plane model (`¬ HasPlaneModel F K 0 B`). -/
theorem not_hasPlaneModel_zero (F : Type) [Field F] [NumberField F]
    (K : Type) [Field K] [Algebra F K] (B : ℝ) :
    ¬ HasPlaneModel F K 0 B := by
  intro h0
  have h1 := (hasPlaneModel_pos_degree_and_nonneg_height h0).1
  omega

/-- **4-Canonical Degree Genus-Threshold Barrier (`C.genus ≤ 1`)**:
Whenever `C.genus ≤ 1` (genus `0` or elliptic genus `1`), the 4-canonical degree bound
`8 * C.genus - 8` in `SmallModel` evaluates to `0` in `ℕ`, unconditionally refuting
`HasPlaneModel F C.field (8 * C.genus - 8) B` for **every** height bound `B : ℝ`. Thus the
hypothesis `2 ≤ C.genus` in `EffectiveShafarevich.Statement` is algebraically sharp. -/
theorem not_hasPlaneModel_fourCanonical_of_genus_le_one
    {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (hg : C.genus ≤ 1) (B : ℝ) :
    ¬ HasPlaneModel F C.field (8 * C.genus - 8) B := by
  have hZero : 8 * C.genus - 8 = 0 := by omega
  rw [hZero]
  exact not_hasPlaneModel_zero F C.field B

end EffectiveShafarevichReductions

end TruthMines.MordellFaltingsShafarevichReductions
