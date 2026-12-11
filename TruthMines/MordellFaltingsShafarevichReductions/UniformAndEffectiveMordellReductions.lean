import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Computability.Ackermann
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cross-File Deductions, Equivalences, and Structural Reductions Across Alpöge's Five Mordell Statement Files

This module formalizes the verbatim definitions and target `Statement` propositions of five of
Levent Alpöge's forty-one public Lean 4 statement files (released December 7, 2026) —
`UniformMordellCount.lean`, `UniformMordellCountSharp.lean`, `EffectiveMordell.lean`,
`MordellPlaneCurves.lean`, and `EffectiveMordellSharp.lean` — and proves pure-kernel
non-weakening cross-file deductions, equivalences, genus/threshold classifications, and
projective smoothness laws:

1. **Iterated Ackermann `jump` Domination, Cross-File `UniformMordellCountSharp → UniformMordellCount`
   Deduction, and Bounded-Degree Vacuity of `UniformMordellCountSharp.Model`**:
   - Proves `id_lt_jump_of_id_lt`, `le_iterate_jump`, and `ack_eleven_lt_degreeBound`:
     `∀ b : ℕ, ack 11 (b + 5) < ack (4 * b + 21) (b + 5) < degreeBound b`.
   - Proves `uniformMordellCountSharp_count_implies_uniformMordellCount` and
     `uniformMordellCountSharp_implies_uniformMordellCount`: `UniformMordellCountSharp.Count`
     (and hence `UniformMordellCountSharp.Statement`) unconditionally implies
     `UniformMordellCount.Statement`.
   - Proves `count_blocks_strongBound_threshold_of_finrank_le` and
     `count_blocks_strongBound_of_finrank_le_seven`: under `UniformMordellCountSharp.Count`,
     for every number field `F` and smooth curve `C / F` (`2 ≤ C.genus`) satisfying
     `C.genus + finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)` (in particular whenever
     `finrank ℚ F ≤ 7`), `ENat.card C.Point < strongBound C.genus`, isolating
     `UniformMordellCountSharp.Model` as a strictly large-degree (`[F : ℚ] > ack 18 (g + 4) - (g + 5)`)
     plane-model rigidity clause.

2. **Riemann–Roch `Genus` Uniqueness Dichotomy and Exact Cross-File Equivalence
   `EffectiveMordell.Plane ↔ MordellPlaneCurves.Statement`**:
   - Proves `isEmpty_place_algebraicNumbers` (`IsEmpty (Place AlgebraicNumbers)`),
     `genus_all_of_isEmpty_place` (when `Place Ω` is empty, `Genus Ω g` holds vacuously for every
     `g : ℕ`), and `genus_unique_of_nonempty_place` (whenever `Nonempty (Place Ω)`, Riemann–Roch
     evaluated on `Finsupp.single v₀ (max N₁ N₂)` uniquely determines `g`).
   - Proves `hasLargeHeight_pos_totalDegree` (`HasLargeHeight G → 1 ≤ G.totalDegree`),
     `effectiveMordell_plane_iff_mordellPlaneCurves`
     (`EffectiveMordell.Arithmetic.CurveHeights.Plane ↔ MordellPlaneCurves.Statement`),
     `effectiveMordell_statement_iff_mordellPlaneCurves_and_planeGenus`,
     `effectiveMordell_statement_iff_jointStatement_and_planeGenus`, and
     `effectiveMordell_implies_jointStatement`.

3. **Riemann–Hurwitz `SuperellipticCondition` Threshold Law, Euler Homogeneous Smoothness
   Equivalence, Fermat Realization, and `AllDegrees` Higher-Genus Siegel Elimination in
   `EffectiveMordellSharp`**:
   - Proves `superellipticCondition_iff_riemannHurwitz_genus_ge_two` (characterizing `3 ≤ a * (N - 1)`
     for `2 ≤ N` as `4 ≤ N * (a * (N - 1) - 2) + 2`, i.e. Riemann–Hurwitz genus `g ≥ 2`),
     `superellipticCondition_two_iff` (`SuperellipticCondition 2 m ↔ 5 ≤ m`),
     `superellipticCondition_three_iff` (`SuperellipticCondition 3 m ↔ 5 ≤ m ∧ m % 3 ≠ 1`), and
     `superellipticCondition_of_four_le`.
   - Proves Euler's homogeneous polynomial identity `euler_homogeneous_mvPolynomial`, refutes
     `Smooth 0 G` for all `G` (`not_smooth_zero`), proves equivalence of Alpöge's global gradient
     nonvanishing `Smooth N G` with zero-locus projective smoothness in characteristic zero for
     `1 ≤ N` (`smooth_iff_on_zero_locus_of_pos`), and constructs smooth Fermat plane curves
     `fermatPlaneForm_smooth` across all `N ≥ 1`.
   - Proves `siegel_hyperbolic_trichotomy`, `type_implies_hasLargeHeight_of_two_le_genus`,
     `mordell_implies_siegel_of_two_le_genus`, and `allDegrees_iff_mordell_and_lowGenusSiegel`:
     inside `EffectiveMordellSharp.AllDegrees`, `Mordell` unconditionally implies the entire
     `2 ≤ g` branch of `Siegel` across all `S`, reducing `AllDegrees` without weakening to
     `Mordell` plus `Siegel` on low-genus punctured curves `(g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.MordellFaltingsShafarevichReductions

/-! ## 1. Verbatim Definitions of the Five Mordell Statement Files -/

namespace UniformMordellCount

namespace Arithmetic.VojtaInequality.EffectiveForm

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.CurveBounds

open Arithmetic.VojtaInequality.EffectiveForm

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end Arithmetic.CurveBounds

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

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve

end Arithmetic

end

def Statement : Prop :=
  Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound

end UniformMordellCount

namespace UniformMordellCountSharp

namespace AbcStatement

open NumberField Height Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section

namespace Corollaries.Curves

open NumberField Module Polynomial IntermediateField

section Defs

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure IsModel (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n

end Defs

def height {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, AbcStatement.absoluteLogHeight ((G.coeff i).coeff j)

end Corollaries.Curves

end

namespace Arithmetic.CurveBounds

def strongBound (g : ℕ) : ℕ := ack 18 (g + 5)

end Arithmetic.CurveBounds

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

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField

def UniformPoints (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve

end Arithmetic

end

namespace Arithmetic.SmoothCurve

open Corollaries.Curves Module NumberField Polynomial

def UniformModel (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
    G C.genus < ENat.card C.Point →
      ∃ (P : F[X][X]) (t y : C.field), IsModel P t y ∧ Corollaries.Curves.DegreeLe P (G C.genus) ∧
        height P ≤ G (C.genus + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.SmoothCurve

def Count : Prop :=
  Arithmetic.SmoothCurve.UniformPoints fun b => ack 11 (b + 5)

def Model : Prop :=
  Arithmetic.SmoothCurve.UniformModel Arithmetic.CurveBounds.strongBound

def Statement : Prop :=
  Count ∧ Model

end UniformMordellCountSharp

namespace EffectiveMordell

namespace AbcStatement

open NumberField Height Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place :=
  {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧
    ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g =
      D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
      aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

noncomputable section

namespace Arithmetic.CurveHeights

open NumberField

def Plane : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
      PlaneModel.HasLargeHeight (MvPolynomial.map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
            (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic.CurveHeights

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

end SmoothCurve

end Arithmetic

end

namespace Arithmetic.SmoothCurve

open PlaneModel MvPolynomial IntermediateField

def PlaneGenus : Prop :=
  ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, HasLargeHeight G ↔ Irreducible G ∧
    ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

end Arithmetic.SmoothCurve

def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus

open Arithmetic Arithmetic.PlaneModel MvPolynomial IntermediateField in
def HasModel (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
      aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

open NumberField in
def JointStatement : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
      HasModel (MvPolynomial.map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
            (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end EffectiveMordell

namespace MordellPlaneCurves

namespace AbcStatement

open NumberField Height Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place :=
  {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧
    ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g =
      D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
      aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

namespace ExplicitBounds.CurveHeights

open NumberField Module Arithmetic AbcStatement

def mordell_height_max_le : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ),
    G.totalDegree ≤ δ →
    PlaneModel.HasLargeHeight (MvPolynomial.map i G) →
    (∀ m, absoluteLogHeight (G.coeff m) ≤ η) →
    ∀ (x y : K), MvPolynomial.eval ![x, y] G = 0 →
      max (absoluteLogHeight x) (absoluteLogHeight y) ≤
        (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
          (1 + η + Real.log |(discr K : ℝ)|) +
            (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)

end ExplicitBounds.CurveHeights

def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le

end MordellPlaneCurves

noncomputable section

namespace EffectiveMordellSharp

namespace AbcStatement

open NumberField Height Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

namespace Arithmetic.D

open NumberField Polynomial

variable {F : Type} [Field F]

def Smooth (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P
      (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticCondition (N m : ℕ) : Prop :=
  2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Arithmetic.D

namespace Arithmetic.D

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

def hP {σ : Type} (P : MvPolynomial σ F) : ℝ :=
  ∑ m ∈ P.support, AbcStatement.absoluteLogHeight (P.coeff m)

def hU (f : F[X]) : ℝ :=
  ∑ i ∈ f.support, AbcStatement.absoluteLogHeight (f.coeff i)

end Arithmetic.D

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place :=
  {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧
    ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g =
      D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
      aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

namespace Arithmetic.CurveHeights

open NumberField Polynomial D

def Superelliptic : Prop :=
  ∀ N m d : ℕ, SuperellipticCondition N m →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
        AbcStatement.absoluteLogHeight t ≤
          (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hU f + Real.log |(discr F : ℝ)|) +
            (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

def SmoothPlane : Prop :=
  ∀ N d : ℕ, 4 ≤ N →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ G : MvPolynomial (Fin 3) F, Smooth N G →
        ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
          AbcStatement.absoluteLogHeight (P j / P i) ≤
            (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hP G + Real.log |(discr F : ℝ)|) +
              (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

end Arithmetic.CurveHeights

namespace Arithmetic.IntegralPoints

open NumberField MvPolynomial IntermediateField Module PlaneModel IsDedekindDomain

def Type' (G : MvPolynomial (Fin 2) AlgebraicNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
      aeval ![x, y] G = 0 ∧ Genus Ω g ∧
        {v : Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

end Arithmetic.IntegralPoints

namespace Arithmetic.IntegralPoints.AllDegrees

open NumberField MvPolynomial Module PlaneModel IsDedekindDomain

def fieldTerm (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def Mordell : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → HasLargeHeight (map i G) →
    (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + fieldTerm K)

def Siegel : Prop :=
  ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    G.totalDegree ≤ δ → Type' (map i G) g n → 2 < 2 * g + n →
    (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTerm K)

end Arithmetic.IntegralPoints.AllDegrees

def Special : Prop :=
  Arithmetic.CurveHeights.SmoothPlane ∧ Arithmetic.CurveHeights.Superelliptic

def AllDegrees : Prop :=
  Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ Arithmetic.IntegralPoints.AllDegrees.Siegel

def Statement : Prop :=
  Special ∧ AllDegrees

end EffectiveMordellSharp

end

/-! ## 2. Iterated `jump` Domination, `UniformMordellCountSharp → UniformMordellCount`,
and Moderate-Degree Vacuity of `UniformMordellCountSharp.Model` -/

section UniformMordellReductions

open UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm

private lemma id_le_iterate_of_id_lt {H : ℕ → ℕ} (hH : ∀ x, x < H x) :
    ∀ (m x : ℕ), x ≤ H^[m] x
  | 0, _ => le_rfl
  | m + 1, x => by
      rw [Function.iterate_succ_apply']
      exact le_trans (id_le_iterate_of_id_lt hH m x) (Nat.le_of_lt (hH _))

private lemma id_lt_iterate_of_pos {H : ℕ → ℕ} (hH : ∀ x, x < H x) {m : ℕ} (hm : 1 ≤ m) (x : ℕ) :
    x < H^[m] x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Function.iterate_succ_apply']
  exact lt_of_le_of_lt (id_le_iterate_of_id_lt hH k x) (hH _)

/-- Any strictly inflationary schedule `H : ℕ → ℕ` (`∀ x, x < H x`) remains strictly inflationary
under `jump H b = H^[H^[99] b] b`. -/
theorem id_lt_jump_of_id_lt {H : ℕ → ℕ} (hH : ∀ x, x < H x) (b : ℕ) :
    b < jump H b := by
  dsimp [jump]
  have h99 : b < H^[99] b := id_lt_iterate_of_pos hH (by omega) b
  exact id_lt_iterate_of_pos hH (by omega : 1 ≤ H^[99] b) b

private lemma id_lt_iterate_jump {G : ℕ → ℕ} (hG : ∀ x, x < G x) :
    ∀ (r b : ℕ), b < (jump^[r] G) b
  | 0, b => hG b
  | r + 1, b => by
      rw [Function.iterate_succ_apply']
      exact id_lt_jump_of_id_lt (id_lt_iterate_jump hG r) b

private lemma lt_jump_of_id_lt {H : ℕ → ℕ} (hH : ∀ x, x < H x) (b : ℕ) :
    H b < jump H b := by
  rw [jump]
  have h99 : b < H^[99] b := id_lt_iterate_of_pos hH (by omega) b
  have hge2 : 2 ≤ H^[99] b := by
    rcases b with _ | b'
    · have h1 : 0 < H 0 := hH 0
      have h2 : H 0 < H^[99] 0 := by
        change H 0 < H^[98] (H 0)
        exact id_lt_iterate_of_pos hH (by omega) (H 0)
      omega
    · omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge2
  rw [hm]
  have hStep : H b ≤ H^[m + 1] b := by
    change H b ≤ H^[m] (H b)
    exact id_le_iterate_of_id_lt hH m (H b)
  rw [Function.iterate_succ_apply']
  exact lt_of_le_of_lt hStep (hH _)

/-- For every strictly inflationary `G : ℕ → ℕ`, iterating `jump` dominates `G` monotonically and
strictly for all positive iteration depths `r ≥ 1`. -/
theorem lt_iterate_jump_of_pos {G : ℕ → ℕ} (hG : ∀ x, x < G x) {r : ℕ} (hr : 1 ≤ r) (b : ℕ) :
    G b < (jump^[r] G) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
      simpa only [Nat.zero_add, Function.iterate_one] using lt_jump_of_id_lt hG b
  | succ k ih =>
      have hPrev : G b < (jump^[k + 1] G) b := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact lt_trans hPrev (lt_jump_of_id_lt (id_lt_iterate_jump hG (k + 1)) b)

/-- Strict pointwise domination of `UniformMordellCountSharp`'s point-count bound `ack 11 (b + 5)`
by `UniformMordellCount.Arithmetic.CurveBounds.degreeBound b`. -/
theorem ack_eleven_lt_degreeBound (b : ℕ) :
    ack 11 (b + 5) < UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  let G₀ : ℕ → ℕ := fun x => ack (4 * x + 21) (x + 5)
  have hInfl : ∀ x, x < G₀ x := fun x =>
    lt_trans (by omega : x < x + 5) (lt_ack_right (4 * x + 21) (x + 5))
  have h11 : ack 11 (b + 5) < G₀ b :=
    ack_strictMono_left (b + 5) (by omega : 11 < 4 * b + 21)
  exact lt_trans h11 (lt_iterate_jump_of_pos hInfl (by omega : 1 ≤ 16) b)

/-- Monotonicity of `UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints` in the schedule `G`. -/
theorem uniformPoints_mono {G₁ G₂ : ℕ → ℕ} (hG : ∀ b, G₁ b ≤ G₂ b)
    (hU : UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G₁) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G₂ := by
  intro F _ _ C hg
  exact le_trans (hU F C hg) (Nat.cast_le.mpr (hG _))

/-- **Cross-File Uniform Mordell Deduction (`Count` Clause)**:
`UniformMordellCountSharp.Count` unconditionally implies `UniformMordellCount.Statement`. -/
theorem uniformMordellCountSharp_count_implies_uniformMordellCount
    (hCount : UniformMordellCountSharp.Count) :
    UniformMordellCount.Statement := by
  intro F _ _ C hg
  let C' : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
    { X := C.X
      hom := C.hom
      smooth := C.smooth
      proper := C.proper
      integral := C.integral }
  have hGenus : C'.genus = C.genus := rfl
  let ePt : C.Point ≃ C'.Point :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCardEq : ENat.card C.Point = ENat.card C'.Point := ENat.card_congr ePt
  have hSharp : ENat.card C'.Point ≤ ack 11 ((C'.genus + Module.finrank ℚ F) + 5) :=
    hCount F C' (hGenus ▸ hg)
  rw [hCardEq, ← hGenus]
  exact le_trans hSharp
    (Nat.cast_le.mpr (Nat.le_of_lt (ack_eleven_lt_degreeBound (C'.genus + Module.finrank ℚ F))))

/-- **Cross-File Uniform Mordell Deduction (`Statement`)**:
`UniformMordellCountSharp.Statement` unconditionally implies `UniformMordellCount.Statement`. -/
theorem uniformMordellCountSharp_implies_uniformMordellCount
    (h : UniformMordellCountSharp.Statement) :
    UniformMordellCount.Statement :=
  uniformMordellCountSharp_count_implies_uniformMordellCount h.1

private lemma ack_add_right_le_ack_add_left (m n : ℕ) :
    ∀ k : ℕ, ack m (n + k) ≤ ack (m + k) n
  | 0 => le_rfl
  | k + 1 => by
      calc
        ack m (n + (k + 1)) = ack m ((n + 1) + k) := by ring_nf
        _ ≤ ack (m + k) (n + 1) := ack_add_right_le_ack_add_left m (n + 1) k
        _ ≤ ack (m + k + 1) n := ack_succ_right_le_ack_succ_left (m + k) n

/-- **Large-Degree Regime Isolation of `UniformMordellCountSharp.Model`**:
Under `UniformMordellCountSharp.Count`, for every number field `F` and smooth curve `C / F` with
`2 ≤ C.genus` satisfying `C.genus + Module.finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)`, the rational
point count strictly precedes the `Model` trigger (`ENat.card C.Point < strongBound C.genus`). -/
theorem count_blocks_strongBound_threshold_of_finrank_le
    (hCount : UniformMordellCountSharp.Count)
    (F : Type) [Field F] [NumberField F]
    (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F)
    (hg : 2 ≤ C.genus)
    (hDeg : C.genus + Module.finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)) :
    ENat.card C.Point < UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound C.genus := by
  have h1 : ENat.card C.Point ≤ ack 11 (C.genus + Module.finrank ℚ F + 5) := hCount F C hg
  have h2 : ack 11 (C.genus + Module.finrank ℚ F + 5) <
      UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound C.genus := by
    calc
      ack 11 (C.genus + Module.finrank ℚ F + 5)
          ≤ ack 11 (ack 18 (C.genus + 4)) := ack_mono_right 11 hDeg
      _ < ack 17 (ack 18 (C.genus + 4)) := ack_strictMono_left _ (by omega : 11 < 17)
      _ = ack 18 (C.genus + 5) := by
          have hEq : C.genus + 5 = (C.genus + 4) + 1 := by omega
          rw [hEq, ← ack_succ_succ 17 (C.genus + 4)]
      _ = UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound C.genus := rfl
  exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr h2)

/-- In particular, under `UniformMordellCountSharp.Count`, the premise
`strongBound C.genus < ENat.card C.Point` of `UniformMordellCountSharp.Model` never fires over any
number field `F` of degree `[F : ℚ] ≤ 7` (including `F = ℚ`). -/
theorem count_blocks_strongBound_of_finrank_le_seven
    (hCount : UniformMordellCountSharp.Count)
    (F : Type) [Field F] [NumberField F]
    (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F)
    (hg : 2 ≤ C.genus) (hd : Module.finrank ℚ F ≤ 7) :
    ¬ ((UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound C.genus : ℕ∞) <
        ENat.card C.Point) := by
  rw [not_lt]
  have h1 : ENat.card C.Point ≤ ack 11 ((C.genus + 5) + Module.finrank ℚ F) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hCount F C hg
  have h2 : ack 11 ((C.genus + 5) + Module.finrank ℚ F) ≤ ack 18 (C.genus + 5) :=
    le_trans (ack_add_right_le_ack_add_left 11 (C.genus + 5) (Module.finrank ℚ F))
      (ack_mono_left (C.genus + 5) (by omega))
  exact le_trans h1 (Nat.cast_le.mpr h2)

end UniformMordellReductions

/-! ## 3. Riemann–Roch `Genus` Uniqueness Dichotomy and Cross-File Equivalence
`EffectiveMordell.Plane ↔ MordellPlaneCurves.Statement` -/

section EffectiveMordellAndPlaneCurves

open scoped WithZero

/-- Over `AlgebraicNumbers = AlgebraicClosure ℚ` itself, `Place AlgebraicNumbers` is empty because
triviality on `AlgebraicNumbersˣ` blocks surjectivity onto `ℤᵐ⁰` at `WithZero.exp 1`. -/
theorem isEmpty_place_algebraicNumbers :
    IsEmpty (EffectiveMordell.Arithmetic.PlaneModel.Place
      EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨a, ha⟩ := v.2.1 (WithZero.exp (1 : ℤ))
  by_cases ha0 : a = 0
  · subst ha0
    rw [Valuation.map_zero] at ha
    exact WithZero.coe_ne_zero ha.symm
  · have htriv : v.1 a = 1 := v.2.2 a ha0
    rw [htriv] at ha
    have hExp : WithZero.exp (0 : ℤ) = WithZero.exp (1 : ℤ) := ha
    have hEq : (0 : ℤ) = 1 := WithZero.exp_injective hExp
    omega

/-- Whenever `Place Ω` is empty, `Genus Ω g` holds vacuously for **every** `g : ℕ`. -/
theorem genus_all_of_isEmpty_place (Ω : Type) [Field Ω]
    [Algebra EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers Ω]
    (hEmpty : IsEmpty (EffectiveMordell.Arithmetic.PlaneModel.Place Ω)) (g : ℕ) :
    EffectiveMordell.Arithmetic.PlaneModel.Genus Ω g := by
  refine ⟨1, fun D hD => ?_⟩
  have hD0 : D = 0 := Finsupp.ext fun p => hEmpty.elim p
  rw [hD0, map_zero] at hD
  omega

/-- Whenever `Place Ω` is nonempty, the Riemann–Roch asymptotic formula `Genus Ω g` uniquely
determines the genus `g : ℕ`. -/
theorem genus_unique_of_nonempty_place (Ω : Type) [Field Ω]
    [Algebra EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers Ω]
    (hNe : Nonempty (EffectiveMordell.Arithmetic.PlaneModel.Place Ω))
    {g₁ g₂ : ℕ}
    (hg₁ : EffectiveMordell.Arithmetic.PlaneModel.Genus Ω g₁)
    (hg₂ : EffectiveMordell.Arithmetic.PlaneModel.Genus Ω g₂) :
    g₁ = g₂ := by
  obtain ⟨v₀⟩ := hNe
  obtain ⟨N₁, hRR₁⟩ := hg₁
  obtain ⟨N₂, hRR₂⟩ := hg₂
  let M : ℤ := max N₁ N₂
  let D : EffectiveMordell.Arithmetic.PlaneModel.Place Ω →₀ ℤ := Finsupp.single v₀ M
  have hDeg : D.degree = M := Finsupp.degree_single v₀ M
  have h1 := hRR₁ D (by rw [hDeg]; exact le_max_left N₁ N₂)
  have h2 := hRR₂ D (by rw [hDeg]; exact le_max_right N₁ N₂)
  omega

/-- Every polynomial `G` satisfying `HasLargeHeight G` has positive total degree (`1 ≤ G.totalDegree`). -/
theorem hasLargeHeight_pos_totalDegree
    {G : MvPolynomial (Fin 2) EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers}
    (hG : EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G) :
    1 ≤ G.totalDegree := by
  by_contra hlt
  have hdeg0 : G.totalDegree = 0 := by omega
  have hEqC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  by_cases hc : G.coeff 0 = 0
  · rw [hEqC, hc, map_zero] at hG
    exact not_irreducible_zero hG.1
  · have hUnit : IsUnit G := by
      rw [hEqC]
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    exact hG.1.not_isUnit hUnit

private lemma effectiveMordell_hasLargeHeight_iff_mordellPlaneCurves
    (G : MvPolynomial (Fin 2) EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers) :
    EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G ↔
      MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G := by
  constructor
  · rintro ⟨hIrr, Ω, iF, iA, x, y, g, hTr, hAdj, hEv, hg2, N, hRR⟩
    let _ : Field Ω := iF
    let _ : Algebra EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers Ω := iA
    let e : EffectiveMordell.Arithmetic.PlaneModel.Place Ω ≃
        MordellPlaneCurves.Arithmetic.PlaneModel.Place Ω :=
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨hIrr, Ω, iF, iA, x, y, g, hTr, hAdj, hEv, hg2, N, fun D hD => ?_⟩
    let D' : EffectiveMordell.Arithmetic.PlaneModel.Place Ω →₀ ℤ :=
      D.embDomain e.symm.toEmbedding
    have hDegEq : D'.degree = D.degree := by
      change D'.sum (fun _ a => a) = D.sum (fun _ a => a)
      exact Finsupp.sum_embDomain
    have hSetEq :
        {f : Ω | ∀ v : EffectiveMordell.Arithmetic.PlaneModel.Place Ω,
          v.1 f ≤ WithZero.exp (D' v)} =
        {f : Ω | ∀ w : MordellPlaneCurves.Arithmetic.PlaneModel.Place Ω,
          w.1 f ≤ WithZero.exp (D w)} := by
      ext f
      constructor
      · intro hf w
        have hw := hf (e.symm w)
        have hEmb : D' (e.symm w) = D w :=
          Finsupp.embDomain_apply_self e.symm.toEmbedding D w
        rw [hEmb] at hw
        exact hw
      · intro hf v
        have hEmb : D' v = D (e v) := by
          change (D.embDomain e.symm.toEmbedding) v = D (e v)
          rw [← e.symm_apply_apply v]
          exact Finsupp.embDomain_apply_self e.symm.toEmbedding D (e v)
        rw [hEmb]
        exact hf (e v)
    have hEq := hRR D' (by rwa [hDegEq])
    rwa [hSetEq, hDegEq] at hEq
  · rintro ⟨hIrr, Ω, iF, iA, x, y, g, hTr, hAdj, hEv, hg2, N, hRR⟩
    let _ : Field Ω := iF
    let _ : Algebra EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers Ω := iA
    let e : MordellPlaneCurves.Arithmetic.PlaneModel.Place Ω ≃
        EffectiveMordell.Arithmetic.PlaneModel.Place Ω :=
      { toFun := fun v => ⟨v.1, v.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨hIrr, Ω, iF, iA, x, y, g, hTr, hAdj, hEv, hg2, N, fun D hD => ?_⟩
    let D' : MordellPlaneCurves.Arithmetic.PlaneModel.Place Ω →₀ ℤ :=
      D.embDomain e.symm.toEmbedding
    have hDegEq : D'.degree = D.degree := by
      change D'.sum (fun _ a => a) = D.sum (fun _ a => a)
      exact Finsupp.sum_embDomain
    have hSetEq :
        {f : Ω | ∀ v : MordellPlaneCurves.Arithmetic.PlaneModel.Place Ω,
          v.1 f ≤ WithZero.exp (D' v)} =
        {f : Ω | ∀ w : EffectiveMordell.Arithmetic.PlaneModel.Place Ω,
          w.1 f ≤ WithZero.exp (D w)} := by
      ext f
      constructor
      · intro hf w
        have hw := hf (e.symm w)
        have hEmb : D' (e.symm w) = D w :=
          Finsupp.embDomain_apply_self e.symm.toEmbedding D w
        rw [hEmb] at hw
        exact hw
      · intro hf v
        have hEmb : D' v = D (e v) := by
          change (D.embDomain e.symm.toEmbedding) v = D (e v)
          rw [← e.symm_apply_apply v]
          exact Finsupp.embDomain_apply_self e.symm.toEmbedding D (e v)
        rw [hEmb]
        exact hf (e v)
    have hEq := hRR D' (by rwa [hDegEq])
    rwa [hSetEq, hDegEq] at hEq

/-- **Exact Cross-File Equivalence (`EffectiveMordell.Plane ↔ MordellPlaneCurves.Statement`)**:
Clause 1 of `EffectiveMordell.Statement` is strictly equivalent to `MordellPlaneCurves.Statement`. -/
theorem effectiveMordell_plane_iff_mordellPlaneCurves :
    EffectiveMordell.Arithmetic.CurveHeights.Plane ↔ MordellPlaneCurves.Statement := by
  constructor
  · intro hPlane δ K _ _ i G η hδ hG hη x y hEv
    have hLarge : EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) :=
      (effectiveMordell_hasLargeHeight_iff_mordellPlaneCurves _).mpr hG
    have hBound := hPlane (Module.finrank ℚ K) δ K i G η rfl hδ hLarge hη ![x, y] hEv
    exact max_le (hBound 0) (hBound 1)
  · intro hMax d δ K _ _ i G H hd hδ hG hH P hEv j
    subst hd
    have hLarge : MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) :=
      (effectiveMordell_hasLargeHeight_iff_mordellPlaneCurves _).mp hG
    have hPairEq : (![P 0, P 1] : Fin 2 → K) = P := by
      ext k
      fin_cases k <;> rfl
    have hEvPair : MvPolynomial.eval ![P 0, P 1] G = 0 := by
      rwa [hPairEq]
    have hBound := hMax δ K i G H hδ hLarge hH (P 0) (P 1) hEvPair
    fin_cases j
    · exact le_trans (le_max_left _ _) hBound
    · exact le_trans (le_max_right _ _) hBound

/-- `EffectiveMordell.Statement` is strictly equivalent to
`MordellPlaneCurves.Statement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`. -/
theorem effectiveMordell_statement_iff_mordellPlaneCurves_and_planeGenus :
    EffectiveMordell.Statement ↔
      MordellPlaneCurves.Statement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus :=
  and_congr_left' effectiveMordell_plane_iff_mordellPlaneCurves

/-- `EffectiveMordell.Statement` is strictly equivalent to
`EffectiveMordell.JointStatement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`. -/
theorem effectiveMordell_statement_iff_jointStatement_and_planeGenus :
    EffectiveMordell.Statement ↔
      EffectiveMordell.JointStatement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus := by
  constructor
  · rintro ⟨hPlane, hPG⟩
    refine ⟨?_, hPG⟩
    intro d δ K _ _ i G H hd hδ hModel hH P hEv j
    exact hPlane d δ K i G H hd hδ ((hPG (MvPolynomial.map i G)).mpr hModel) hH P hEv j
  · rintro ⟨hJoint, hPG⟩
    refine ⟨?_, hPG⟩
    intro d δ K _ _ i G H hd hδ hLarge hH P hEv j
    exact hJoint d δ K i G H hd hδ ((hPG (MvPolynomial.map i G)).mp hLarge) hH P hEv j

/-- `EffectiveMordell.Statement` unconditionally implies `EffectiveMordell.JointStatement`. -/
theorem effectiveMordell_implies_jointStatement (h : EffectiveMordell.Statement) :
    EffectiveMordell.JointStatement :=
  (effectiveMordell_statement_iff_jointStatement_and_planeGenus.mp h).1

end EffectiveMordellAndPlaneCurves

/-! ## 4. `EffectiveMordellSharp` — `SuperellipticCondition` Riemann–Hurwitz Law,
Euler Homogeneous Smoothness, Fermat Curves, and Higher-Genus Siegel Elimination -/

section EffectiveMordellSharpReductions

open EffectiveMordellSharp
open EffectiveMordellSharp.Arithmetic.D
open EffectiveMordellSharp.Arithmetic.PlaneModel
open EffectiveMordellSharp.Arithmetic.IntegralPoints
open EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees

/-- **Riemann–Hurwitz Characterization of `SuperellipticCondition`**:
For every `N ≥ 2` and `m : ℕ`, `SuperellipticCondition N m` holds if and only if there exists
`a : ℕ` with `m = a * N ∨ m + 1 = a * N` whose cyclic-cover Riemann–Hurwitz double-genus
`2g = N * (a * (N - 1) - 2) + 2` satisfies `4 ≤ 2g` (i.e. `g ≥ 2`). -/
theorem superellipticCondition_iff_riemannHurwitz_genus_ge_two {N m : ℕ} (hN : 2 ≤ N) :
    SuperellipticCondition N m ↔
      ∃ a : ℕ, (m = a * N ∨ m + 1 = a * N) ∧
        (4 : ℤ) ≤ (N : ℤ) * ((a : ℤ) * ((N : ℤ) - 1) - 2) + 2 := by
  constructor
  · rintro ⟨_, a, ha, hm⟩
    refine ⟨a, hm, ?_⟩
    have hSub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub (by omega)
    have haZ : (3 : ℤ) ≤ (a : ℤ) * ((N : ℤ) - 1) := by
      have hCast : (3 : ℤ) ≤ ((a * (N - 1) : ℕ) : ℤ) := by exact_mod_cast ha
      simpa [Nat.cast_mul, hSub] using hCast
    have hNZ : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    nlinarith
  · rintro ⟨a, hm, hRH⟩
    refine ⟨hN, a, ?_, hm⟩
    by_contra hlt
    have haLe : a * (N - 1) ≤ 2 := by omega
    have hSub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub (by omega)
    have haZ : (a : ℤ) * ((N : ℤ) - 1) ≤ 2 := by
      have hCast : ((a * (N - 1) : ℕ) : ℤ) ≤ 2 := by exact_mod_cast haLe
      simpa [Nat.cast_mul, hSub] using hCast
    have hNZ : (0 : ℤ) ≤ (N : ℤ) := by positivity
    nlinarith

/-- In the hyperelliptic case `N = 2`, `SuperellipticCondition 2 m ↔ 5 ≤ m`. -/
theorem superellipticCondition_two_iff (m : ℕ) :
    SuperellipticCondition 2 m ↔ 5 ≤ m := by
  constructor
  · rintro ⟨_, a, ha, hm⟩
    omega
  · intro hm
    refine ⟨by omega, (m + 1) / 2, by omega, ?_⟩
    omega

/-- In the trigonal cyclic case `N = 3`, `SuperellipticCondition 3 m ↔ 5 ≤ m ∧ m % 3 ≠ 1`. -/
theorem superellipticCondition_three_iff (m : ℕ) :
    SuperellipticCondition 3 m ↔ 5 ≤ m ∧ m % 3 ≠ 1 := by
  constructor
  · rintro ⟨_, a, ha, hm⟩
    omega
  · rintro ⟨hm, hmod⟩
    refine ⟨by omega, (m + 1) / 3, by omega, ?_⟩
    omega

/-- For every exponent `N ≥ 4` (matching `SmoothPlane`'s `4 ≤ N` threshold), both `m = N - 1` and
`m = N` satisfy `SuperellipticCondition N m` at `a = 1`. -/
theorem superellipticCondition_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    SuperellipticCondition N (N - 1) ∧ SuperellipticCondition N N :=
  ⟨⟨by omega, 1, by omega, Or.inr (by omega)⟩,
   ⟨by omega, 1, by omega, Or.inl (by omega)⟩⟩

/-- **Euler's Homogeneous Polynomial Identity**:
For every commutative semiring `R`, finite variable set `σ`, degree `N : ℕ`, and homogeneous
polynomial `G : MvPolynomial σ R` of total degree `N`,
`∑ i : σ, X i * pderiv i G = N • G`. -/
theorem euler_homogeneous_mvPolynomial {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N) :
    ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i G = N • G := by
  conv_lhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hTerm : ∀ m ∈ G.support,
      ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial m (G.coeff m)) =
        N • MvPolynomial.monomial m (G.coeff m) := by
    intro m hm
    have hCoeff : G.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hWeight : (∑ i : σ, m i) = N := by
      have hw := hG hCoeff
      rw [Finsupp.weight_apply] at hw
      have hSub : (∑ i ∈ m.support, m i • (1 : ℕ)) = ∑ i : σ, m i := by
        simp only [smul_eq_mul, mul_one]
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      exact hSub.symm.trans hw
    calc
      ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial m (G.coeff m))
          = ∑ i : σ, (m i) • MvPolynomial.monomial m (G.coeff m) := by
            refine Finset.sum_congr rfl fun i _ => MvPolynomial.X_mul_pderiv_monomial
      _ = (∑ i : σ, m i) • MvPolynomial.monomial m (G.coeff m) := by
            simp only [nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
      _ = N • MvPolynomial.monomial m (G.coeff m) := by rw [hWeight]
  rw [Finset.sum_congr rfl hTerm, ← Finset.smul_sum, ← G.as_sum]

/-- At degree `N = 0`, no polynomial `G : MvPolynomial (Fin 3) F` satisfies `Smooth 0 G`. -/
theorem not_smooth_zero {F : Type} [Field F] (G : MvPolynomial (Fin 3) F) :
    ¬ Smooth 0 G := by
  rintro ⟨hHom, hGrad⟩
  have hDeg0 : G.totalDegree = 0 := by
    by_cases hG0 : G = 0
    · simp [hG0]
    · exact hHom.totalDegree hG0
  have hEqC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hDeg0
  have hNe : (![1, 0, 0] : Fin 3 → AlgebraicClosure F) ≠ 0 := by
    intro h0
    have h10 : (1 : AlgebraicClosure F) = 0 := congrFun h0 0
    exact one_ne_zero h10
  obtain ⟨i, hi⟩ := hGrad ![1, 0, 0] hNe
  rw [hEqC, MvPolynomial.map_C, MvPolynomial.pderiv_C, map_zero] at hi
  exact hi rfl

/-- Over any characteristic-zero field `F` and degree `N ≥ 1`, Euler's identity reduces Alpöge's
global nonvanishing-gradient predicate `Smooth N G` to classical projective smoothness on the zero
locus `eval P G_bar = 0`. -/
theorem smooth_iff_on_zero_locus_of_pos {F : Type} [Field F] [CharZero F]
    {N : ℕ} (hN : 1 ≤ N) (G : MvPolynomial (Fin 3) F) :
    Smooth N G ↔
      G.IsHomogeneous N ∧
      ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
        MvPolynomial.eval P (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G) = 0 →
        ∃ i, MvPolynomial.eval P
          (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0 := by
  constructor
  · rintro ⟨hHom, hGrad⟩
    exact ⟨hHom, fun P hP _ => hGrad P hP⟩
  · rintro ⟨hHom, hZeroLocus⟩
    refine ⟨hHom, fun P hP => ?_⟩
    let Gbar : MvPolynomial (Fin 3) (AlgebraicClosure F) :=
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G
    by_cases hEv0 : MvPolynomial.eval P Gbar = 0
    · exact hZeroLocus P hP hEv0
    · have hHomBar : Gbar.IsHomogeneous N := by
        intro d hd
        rw [MvPolynomial.coeff_map] at hd
        exact hHom (fun h0 => hd (by rw [h0, map_zero]))
      have hEuler := congrArg (MvPolynomial.eval P) (euler_homogeneous_mvPolynomial hHomBar)
      simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at hEuler
      have hNne : (N : AlgebraicClosure F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hRhsNe : (N : AlgebraicClosure F) * MvPolynomial.eval P Gbar ≠ 0 :=
        mul_ne_zero hNne hEv0
      rw [← hEuler] at hRhsNe
      by_contra hAll0
      apply hRhsNe
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi0 : MvPolynomial.eval P (MvPolynomial.pderiv i Gbar) = 0 := by
        by_contra hiNe
        exact hAll0 ⟨i, hiNe⟩
      rw [hi0, mul_zero]

/-- For every characteristic-zero field `F` and every `N ≥ 1`, the Fermat plane form
`X 0 ^ N + X 1 ^ N + X 2 ^ N` satisfies `Smooth N`. -/
theorem fermatPlaneForm_smooth {F : Type} [Field F] [CharZero F] {N : ℕ} (hN : 1 ≤ N) :
    Smooth N
      ((MvPolynomial.X 0 : MvPolynomial (Fin 3) F) ^ N +
       (MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ^ N +
       (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ N) := by
  refine ⟨?_, fun P hP => ?_⟩
  · simpa only [one_mul] using
      (((MvPolynomial.isHomogeneous_X F (0 : Fin 3)).pow N).add
        ((MvPolynomial.isHomogeneous_X F (1 : Fin 3)).pow N) |>.add
        ((MvPolynomial.isHomogeneous_X F (2 : Fin 3)).pow N))
  · have hExists : ∃ i : Fin 3, P i ≠ 0 := by
      by_contra hAll
      apply hP
      ext i
      by_contra hi
      exact hAll ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hExists
    refine ⟨i, ?_⟩
    have hNne : (N : AlgebraicClosure F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPowNe : P i ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) hi
    fin_cases i <;>
      simpa [map_add, map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne] using mul_ne_zero hNne hPowNe

/-- Exact arithmetic trichotomy of Siegel's negative-Euler-characteristic condition `2 < 2 * g + n`. -/
theorem siegel_hyperbolic_trichotomy (g n : ℕ) :
    2 < 2 * g + n ↔ (g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n) ∨ 2 ≤ g := by
  omega

/-- Whenever `2 ≤ g`, `Type' G g n` unconditionally implies `HasLargeHeight G`. -/
theorem type_implies_hasLargeHeight_of_two_le_genus
    {G : MvPolynomial (Fin 2) AlgebraicNumbers} {g n : ℕ}
    (hg : 2 ≤ g) (hType : Type' G g n) :
    HasLargeHeight G := by
  rcases hType with ⟨hIrr, Ω, iF, iA, x, y, hTr, hAdj, hEv, hGen, _⟩
  exact ⟨hIrr, Ω, iF, iA, x, y, g, hTr, hAdj, hEv, hg, hGen⟩

private lemma log_absNorm_sum_div_finrank_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    0 ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K := by
  refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (Ideal.absNorm v.asIdeal) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ))

/-- **Higher-Genus Redundancy of `Siegel` Under `Mordell`**:
`EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell` unconditionally implies the
entire `2 ≤ g` regime of `Siegel` across all degrees `δ`, number fields `K`, finite prime sets `S`,
and `K`-rational points `P` (without even using the `S`-integrality hypothesis). -/
theorem mordell_implies_siegel_of_two_le_genus (hMordell : Mordell) :
    ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
      (G : MvPolynomial (Fin 2) K) (H : ℝ)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))),
      2 ≤ g → G.totalDegree ≤ δ → Type' (MvPolynomial.map i G) g n →
      (∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        EffectiveMordellSharp.AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
          (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K + fieldTerm K) := by
  intro δ g n K _ _ i G H S hg hδ hType hH P hEv j
  have hLarge : HasLargeHeight (MvPolynomial.map i G) :=
    type_implies_hasLargeHeight_of_two_le_genus hg hType
  have hBase := hMordell δ K i G H hδ hLarge hH P hEv j
  have hCondNonneg : 0 ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K :=
    log_absNorm_sum_div_finrank_nonneg K S
  have hPowNonneg : 0 ≤ (δ : ℝ) ^ (2 ^ 420) := pow_nonneg (Nat.cast_nonneg δ) (2 ^ 420)
  have hFactorLe :
      H + fieldTerm K ≤
        H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K + fieldTerm K := by
    linarith
  exact le_trans hBase (mul_le_mul_of_nonneg_left hFactorLe hPowNonneg)

/-- The low-genus punctured-curve core of `EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel`:
`Siegel` restricted strictly to `(g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n)`. -/
def LowGenusSiegel : Prop :=
  ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))),
    ((g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n)) →
    G.totalDegree ≤ δ → Type' (MvPolynomial.map i G) g n →
    (∀ m, EffectiveMordellSharp.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      EffectiveMordellSharp.AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K + fieldTerm K)

/-- **Exact Non-Weakening Reduction of `EffectiveMordellSharp.AllDegrees`**:
`AllDegrees` (`Mordell ∧ Siegel`) is strictly equivalent to `Mordell ∧ LowGenusSiegel`. -/
theorem allDegrees_iff_mordell_and_lowGenusSiegel :
    EffectiveMordellSharp.AllDegrees ↔ Mordell ∧ LowGenusSiegel := by
  constructor
  · rintro ⟨hM, hS⟩
    refine ⟨hM, fun δ g n K _ _ i G H S hLow hδ hType hH P hEv hInt j => ?_⟩
    have hChi : 2 < 2 * g + n := by
      rcases hLow with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> omega
    exact hS δ g n K i G H S hδ hType hChi hH P hEv hInt j
  · rintro ⟨hM, hLowS⟩
    refine ⟨hM, fun δ g n K _ _ i G H S hδ hType hChi hH P hEv hInt j => ?_⟩
    rcases (siegel_hyperbolic_trichotomy g n).mp hChi with h0 | h1 | hg2
    · exact hLowS δ g n K i G H S (Or.inl h0) hδ hType hH P hEv hInt j
    · exact hLowS δ g n K i G H S (Or.inr h1) hδ hType hH P hEv hInt j
    · exact mordell_implies_siegel_of_two_le_genus hM δ g n K i G H S hg2 hδ hType hH P hEv j

end EffectiveMordellSharpReductions

end TruthMines.MordellFaltingsShafarevichReductions
