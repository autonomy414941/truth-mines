/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.Complex.Basic
import Mathlib.Computability.Partrec
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LaurentSeries
import TruthMines.BmySteinitzGlobalSectionsAndDetDegree.SteinitzStructureAndProjectiveWedgeChange

/-!
# `Scheme.{0}` `GlobalSections` Quotient Laws, Stalk-Evaluation Calculus, and `detDegree` Frame Change in `BogomolovMiyaokaYau.lean`

This module formalizes the full `Scheme.{0}` architecture of Levent Alpöge's December 7, 2026
`BogomolovMiyaokaYau.lean` and transports our Steinitz structure theorem and projective
`steinitzExteriorPowerTopEquiv` directly onto Alpöge's actual `GlobalSections C f i m`, `IsFrame`,
`wedgeIndex`, `HasValue`, `integral`, `wedgeNorm`, and `detDegree`:

1. **`Scheme.{0}` Stalk-Evaluation Calculus (`stalk_to_functionField_injective`, `hasValue_unique`,
   `hasValue_constants`, `hasValue_finset_sum_smul`)**:
   Proves single-valuedness of `HasValue p f z`, ring-hom closure (`0`, `1`, `+`, `*`), and the
   exact `Scheme.{0}` constant-evaluation identity `HasValue p (algebraMap E C.field e) (σ e)` along
   any complex point `p : Spec (.of ℂ) ⟶ C.X` with `p ≫ C.hom = Spec.map (CommRingCat.ofHom σ)`.
2. **`BogomolovMiyaokaYau.integral` vs `SmoothCurve.mass` (`bmyIntegral_le_mass`,
   `bmyIntegral_eq_mass_of_countable_poles`, `bmyIntegral_eq_mass_fin_one`)**:
   Proves the unconditional upper bound `integral C a σ m s t (σ ∘ c) ≤ a * C.mass σ m (∑ j, c j • s j) t`
   across all `n, m, a, σ, s, t, c`, proves exact equality (Sub-clause 2d of `DegreeIdentities`)
   whenever `0 < m` and the fiber-pole projection in `ℂ` is countable, and proves Sub-clause 2d
   **100% unconditionally** for all rank-`1` frames (`n = 1`, `0 < m`).
3. **Non-Free Steinitz `GlobalSections` Quotient & Exact Fixed-Coordinate `detDegree` Frame-Change
   Theorem (`bmyGlobalSections_wedgeIndex_and_transition`, `bmyWedgeNorm_measure_scale`,
   `bmyWedgeNorm_gl_transform`, `bmyDetDegree_same_coord_frame_change`,
   `bmyDetDegree_frame_change_iff_pure_coord_change`)**:
   Under `Module.Finite (𝓞 E) (GlobalSections C f i m)` (Clause 4 of `SectionIdentities`), over
   **every** number field `E` (of arbitrary class number `h_E ≥ 1`, with **no** `Module.Free (𝓞 E)`
   hypothesis and **no** abstract measure space):
   - Settles Sub-clauses 2a and 2b of `DegreeIdentities` unconditionally on `GlobalSections C f i m`:
     `wedgeIndex (𝓞 E) ξ ≠ 0 ∧ wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (Set.range ξ))`.
   - Proves the exact `Scheme.{0}` `GL_n(E)` covariance `wedgeNorm C a σ m s' t = ‖σ T.det‖ₑ * wedgeNorm C a σ m s t`
     and measure scaling `wedgeNorm C a σ m s t = a^(n * m / 2) * wedgeNorm C 1 σ m s t`.
   - Cancels the non-principal Steinitz ideal norm `N(I)` and the archimedean determinant factor
     `∏_σ ‖σ T.det‖` (under `0 < m`, `0 < a`, and positive finite source `wedgeNorm` at every
     embedding) to prove for **any two frames** `IsFrame C f i m ξ s t` and
     `IsFrame C f i m ξ' s' t` sharing coordinate `t`:
     `detDegree C 1 ξ' s' t = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)`,
     and under `hcoord_repr` (existence of fixed-frame representations `IsFrame C f i m ξ s₀ t'`
     with positive finite unit-scale wedge norms at every embedding) equates the full two-frame
     `detDegree` clause to invariance of `∑_σ Real.log (wedgeNorm C 1 σ m · ·).toReal` across
     fixed-frame representations `IsFrame C f i m ξ s₀ t'`.
-/

namespace TruthMines.BmySteinitzGlobalSectionsAndDetDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BogomolovMiyaokaYau

noncomputable section

namespace Arithmetic

open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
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

open NumberField IsDedekindDomain

end SmoothCurve

end Arithmetic

end

noncomputable section

namespace Arithmetic.SmoothCurve

open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential

open scoped LaurentSeries TensorProduct ENNReal

section

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

end

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurve F)

def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn F m (localRing y)

def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

end Arithmetic.SmoothCurve

end

noncomputable section

namespace Arithmetic.SmoothCurve

open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianWith {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsDualising (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)

def IsNodal (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section

variable {X T : Scheme.{0}} [IsIntegral X]

end

abbrev PlaneRing {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

end Arithmetic.SmoothCurve

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve

open scoped ENNReal NNReal TensorProduct

def IsChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ IsDualising d ∧ IsNodal d

section

variable {E : Type} [Field E] (C : SmoothCurve E)

def restrict {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure IsModel {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ

def IsGenerator {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, IsChart f U δ ∧ ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ

def IsStable {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  IsModel C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • power E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def integral (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def wedgeNorm (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def GlobalSections : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : IsGenerator C f i U h ϑ), .span (𝓞 E) (.range fun a => restrict C i U h a • power E m ϑ)

structure IsFrame {n : ℕ} (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (GlobalSections C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • power E m (D E _ t)

end

def wedgeIndex (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def detDegree {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal

def ForModels (P : ∀ {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), IsModel C f i → 0 < m →
    P C f i m

def SectionIdentities : Prop := ForModels fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • power E m ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • power E m ϑ) ∧
  Module.Finite (𝓞 E) (GlobalSections C f i m) ∧ Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m

def DegreeIdentities : Prop := ForModels fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field), IsFrame C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) s t (a : ℝ≥0), IsFrame C f i m ξ s t → 0 < a →
    wedgeIndex (𝓞 E) ξ ≠ 0 ∧ wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < integral C a σ m s t c ∧ integral C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), integral C a σ m s t (fun j => σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t) ∧
    ∀ (ξ' : Fin n → GlobalSections C f i m) s' t', IsFrame C f i m ξ' s' t' →
      detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev NodeRing {A : Type} [CommRing A] (b : A) : Type := PlaneRing (.X 0 * .X 1 - .C b)

def IsNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (NodeRing b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def IsThick (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)

def Node [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ IsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def NodeIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      ∀ m, IsThick f (f y).asIdeal y m → 0 < m ∧ (∀ m', IsThick f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal)

section

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev Local : Type := (l.valuation F).valuationSubring

def nu : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (_ : IsModel C f i),
  ENat.card (Node f (IsLocalRing.maximalIdeal _))

def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def tau : ℝ := sInf (insert (2 * C.genus - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l)))
  (i : C.X ⟶ 𝒳), IsModel C f i ∧ r = rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def nodeSum {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : Node f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end Arithmetic.Parshin.SchemeSetting

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

def ForCurves (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : SmoothCurve F)
    (C' : SmoothCurve E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurve F)
    (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    IsBaseChange p → P C C' f i

def RankEq : Prop := ForCurves fun {_ E} _ _ _ _ _ C C' _ f i => IsModel C' f i → 2 ≤ C.genus →
  finrank (𝓞 E) (GlobalSections C' f i 1) = C.genus ∧ ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)

def FibreIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0

def BoundsWith (g d : ℕ) (ε A : ℝ) : Prop := ForCurves fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus = g →
  IsStable C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → GlobalSections C' f i 1) (ξ₂ : Fin n₂ → GlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
  κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | nu C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A

end Arithmetic.Parshin.SchemeSetting

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open AlgebraicGeometry NumberField

def GlobalModel : Prop := ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus ∧ IsStable C f i

end Arithmetic.Parshin.SchemeSetting

end

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting

open Module NumberField IsDedekindDomain SmoothCurve

def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  BoundsWith g d ε (A (g, d, n))

end Arithmetic.Parshin.SchemeSetting

end

def Statement : Prop :=
  Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧
  Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧
  Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.RankEq ∧
  Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧
  Arithmetic.Parshin.SchemeSetting.GlobalModel


end BogomolovMiyaokaYau

/-! ## Section 1: `Scheme.{0}` Stalk-Evaluation Calculus (`HasValue` & `SmoothCurve.constants`) -/

section SchemeHasValueCalculus

open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.SmoothCurve

lemma stalk_to_functionField_injective {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective (X.presheaf.stalk x) X.functionField

theorem hasValue_unique {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X)
    {f : X.functionField} {z₁ z₂ : ℂ}
    (h₁ : HasValue p f z₁) (h₂ : HasValue p f z₂) : z₁ = z₂ := by
  rcases h₁ with ⟨a₁, ha₁, hz₁⟩
  rcases h₂ with ⟨a₂, ha₂, hz₂⟩
  have heq : a₁ = a₂ := stalk_to_functionField_injective _ (ha₁.trans ha₂.symm)
  rw [← hz₁, ← hz₂, heq]

lemma hasValue_zero {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) :
    HasValue p 0 0 :=
  ⟨0, map_zero _, map_zero (Scheme.stalkClosedPointTo p).hom⟩

lemma hasValue_one {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) :
    HasValue p 1 1 :=
  ⟨1, map_one _, map_one (Scheme.stalkClosedPointTo p).hom⟩

lemma hasValue_add {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X)
    {f₁ f₂ : X.functionField} {z₁ z₂ : ℂ}
    (h₁ : HasValue p f₁ z₁) (h₂ : HasValue p f₂ z₂) :
    HasValue p (f₁ + f₂) (z₁ + z₂) := by
  rcases h₁ with ⟨a₁, ha₁, hz₁⟩
  rcases h₂ with ⟨a₂, ha₂, hz₂⟩
  refine ⟨a₁ + a₂, ?_, ?_⟩
  · rw [map_add, ha₁, ha₂]
  · change (Scheme.stalkClosedPointTo p).hom (a₁ + a₂) = z₁ + z₂
    rw [map_add]
    exact congrArg₂ (· + ·) hz₁ hz₂

lemma hasValue_mul {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X)
    {f₁ f₂ : X.functionField} {z₁ z₂ : ℂ}
    (h₁ : HasValue p f₁ z₁) (h₂ : HasValue p f₂ z₂) :
    HasValue p (f₁ * f₂) (z₁ * z₂) := by
  rcases h₁ with ⟨a₁, ha₁, hz₁⟩
  rcases h₂ with ⟨a₂, ha₂, hz₂⟩
  refine ⟨a₁ * a₂, ?_, ?_⟩
  · rw [map_mul, ha₁, ha₂]
  · change (Scheme.stalkClosedPointTo p).hom (a₁ * a₂) = z₁ * z₂
    rw [map_mul]
    exact congrArg₂ (· * ·) hz₁ hz₂

private lemma eval_germ_stalkClosedPointTo_of_eq {E : Type} [Field E]
    (q₁ q₂ : Spec (.of ℂ) ⟶ Spec (.of E)) (hq : q₁ = q₂)
    (u : Γ(Spec (.of E), ⊤)) :
    ((Spec (.of E)).presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo q₁).hom u =
      ((Spec (.of E)).presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo q₂).hom u := by
  subst hq
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every constant `e : E` embedded in `C.field` via `SmoothCurve.constants C.hom` evaluates to
`σ e` at every complex point `p : Spec (.of ℂ) ⟶ C.X` over `σ : E →+* ℂ`. -/
theorem hasValue_constants {E : Type} [Field E] (C : SmoothCurve E)
    (σ : E →+* ℂ) (p : Spec (.of ℂ) ⟶ C.X)
    (hp : p ≫ C.hom = Spec.map (CommRingCat.ofHom σ)) (e : E) :
    HasValue p (algebraMap E C.field e) (σ e) := by
  let u : Γ(Spec (.of E), ⊤) := (Scheme.ΓSpecIso (.of E)).inv.hom e
  let sTop : Γ(C.X, ⊤) := C.hom.appTop.hom u
  refine ⟨C.X.presheaf.germ ⊤ _ trivial sTop, ?_, ?_⟩
  · change (C.X.presheaf.germ ⊤ _ trivial ≫
      C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial)).hom sTop =
      (C.X.presheaf.germ ⊤ (genericPoint C.X) trivial).hom sTop
    rw [C.X.presheaf.germ_stalkSpecializes]
  · change (C.hom.app ⊤ ≫ C.X.presheaf.germ (C.hom ⁻¹ᵁ ⊤) _ trivial ≫
        Scheme.stalkClosedPointTo p).hom u = σ e
    rw [← Category.assoc (C.hom.app ⊤), ← C.hom.germ_stalkMap ⊤ _ trivial,
      Category.assoc, ← Scheme.stalkClosedPointTo_comp p C.hom]
    erw [eval_germ_stalkClosedPointTo_of_eq (p ≫ C.hom) (Spec.map (CommRingCat.ofHom σ)) hp u]
    rw [Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom σ)]
    change ((Scheme.ΓSpecIso (.of E)).inv ≫ (Scheme.ΓSpecIso (.of E)).hom ≫
      CommRingCat.ofHom σ).hom e = σ e
    rw [Iso.inv_hom_id_assoc]
    rfl

lemma hasValue_smul_const {E : Type} [Field E] (C : SmoothCurve E)
    (σ : E →+* ℂ) (p : Spec (.of ℂ) ⟶ C.X)
    (hp : p ≫ C.hom = Spec.map (CommRingCat.ofHom σ))
    (e : E) {f : C.field} {z : ℂ} (hf : HasValue p f z) :
    HasValue p (e • f) (σ e * z) := by
  rw [Algebra.smul_def]
  exact hasValue_mul p (hasValue_constants C σ p hp e) hf

lemma hasValue_finset_sum_smul {E : Type} [Field E] (C : SmoothCurve E)
    (σ : E →+* ℂ) (p : Spec (.of ℂ) ⟶ C.X)
    (hp : p ≫ C.hom = Spec.map (CommRingCat.ofHom σ))
    {ι : Type*} (S : Finset ι) (c : ι → E) (s : ι → C.field) (v : ι → ℂ) :
    (∀ k ∈ S, HasValue p (s k) (v k)) →
      HasValue p (∑ k ∈ S, c k • s k) (∑ k ∈ S, σ (c k) * v k) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact hasValue_zero p
  · intro i S' hi ih hv
    have hv_i : HasValue p (s i) (v i) := hv i (Finset.mem_insert_self i S')
    have hv_S' : ∀ k ∈ S', HasValue p (s k) (v k) :=
      fun k hk => hv k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact hasValue_add p (hasValue_smul_const C σ p hp (c i) hv_i) (ih hv_S')

end SchemeHasValueCalculus

/-! ## Section 2: `BogomolovMiyaokaYau.integral` vs `SmoothCurve.mass` (Clause 2d of `DegreeIdentities`) -/

section IntegralAndMassIdentities

open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.SmoothCurve
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped ENNReal NNReal BigOperators

/-- Measure-scaling law `∂(a • volume) = a * ∂volume` for `BogomolovMiyaokaYau.integral`. -/
theorem bmyIntegral_measure_scale {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ}
    (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) :
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t c = (a : ℝ≥0∞) * BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C 1 σ m s t c := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral
  rw [lintegral_smul_measure, one_smul]
  rfl

/-- Homogeneous vector scaling `c ↦ lam • c` of degree `2 / m` for `BogomolovMiyaokaYau.integral`. -/
theorem bmyIntegral_smul_vec {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) {m : ℕ} (_hm : 1 ≤ m) {n : ℕ}
    (s : Fin n → C.field) (t : C.field) (lam : ℂ) (c : Fin n → ℂ) :
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (lam • c) =
      (‖lam‖ₑ ^ (2 / (m : ℝ))) * BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t c := by
  have hm_nn : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
  have hr_top : (‖lam‖ₑ ^ (2 / (m : ℝ))) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hm_nn enorm_ne_top
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral
  have hpt : ∀ T : ℂ,
      (∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
        q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
          HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)},
        ‖∑ j, (lam • c) j * q.1.2 j‖ₑ ^ (2 / (m : ℝ))) =
      (‖lam‖ₑ ^ (2 / (m : ℝ))) *
        (∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
          q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
            HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)},
          ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / (m : ℝ))) := by
    intro T
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    have hsum : (∑ j : Fin n, (lam • c) j * q.1.2 j) = lam * ∑ j : Fin n, c j * q.1.2 j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.smul_apply, mul_assoc]
    rw [hsum, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hm_nn]
  simp_rw [hpt]
  exact lintegral_const_mul' _ _ hr_top

/-- **Unconditional `integral ≤ a * mass` Bound across all `Scheme.{0}` `SmoothCurve E`**:
every regular tuple evaluation `q` in `BogomolovMiyaokaYau.integral` injects into the fiber sum of
`SmoothCurve.mass` at `∑ j, c j • s j` with identical `L^{2/m}` summand. -/
theorem bmyIntegral_le_mass {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ}
    (s : Fin n → C.field) (t : C.field) (c : Fin n → E) :
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun j => σ (c j)) ≤
      (a : ℝ≥0∞) * C.mass σ m (∑ j, c j • s j) t := by
  rw [bmyIntegral_measure_scale]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral mass
  rw [one_smul]
  refine lintegral_mono fun T => ?_
  let α := {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}
  let β := {r : (Spec (.of ℂ) ⟶ C.X) × ℂ //
    r.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue r.1 t T ∧ HasValue r.1 (∑ j, c j • s j) r.2}
  let ι : α → β := fun q =>
    ⟨(q.1.1, ∑ j, σ (c j) * q.1.2 j), q.2.1, q.2.2.1,
      hasValue_finset_sum_smul C σ q.1.1 q.2.1 Finset.univ c s q.1.2 (fun j _ => q.2.2.2 j)⟩
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ h
    have hp : q₁.1.1 = q₂.1.1 := congrArg (fun r : β => r.1.1) h
    have hv : q₁.1.2 = q₂.1.2 := by
      funext j
      have h2 : HasValue q₁.1.1 (s j) (q₂.1.2 j) := by
        rw [hp]
        exact q₂.2.2.2 j
      exact hasValue_unique q₁.1.1 (q₁.2.2.2 j) h2
    exact Subtype.ext (Prod.ext hp hv)
  exact ENNReal.tsum_comp_le_tsum_of_injective hι_inj (fun r : β => ‖r.1.2‖ₑ ^ (2 / (m : ℝ)))

/-- **Exact `integral = a * mass` Identity (Sub-clause 2d of `DegreeIdentities`) under Countable
Pole Projection**:
whenever `0 < m` and the set of `T ∈ ℂ` above which some `s j` fails to be regular is countable
(hence `volume`-null on `ℂ`), `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (σ ∘ c) = a * C.mass σ m (∑ j, c j • s j) t`. -/
theorem bmyIntegral_eq_mass_of_countable_poles {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) {m : ℕ} (_hm : 0 < m) {n : ℕ}
    (s : Fin n → C.field) (t : C.field)
    (hpoles : {T : ℂ | ∃ p : Spec (.of ℂ) ⟶ C.X,
      p ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
        HasValue p t T ∧ ∃ j : Fin n, ¬ ∃ z : ℂ, HasValue p (s j) z}.Countable)
    (c : Fin n → E) :
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun j => σ (c j)) =
      (a : ℝ≥0∞) * C.mass σ m (∑ j, c j • s j) t := by
  rw [bmyIntegral_measure_scale]
  congr 1
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral mass
  rw [one_smul]
  let Bad : Set ℂ := {T : ℂ | ∃ p : Spec (.of ℂ) ⟶ C.X,
    p ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue p t T ∧ ∃ j : Fin n, ¬ ∃ z : ℂ, HasValue p (s j) z}
  have hnull : volume Bad = 0 := hpoles.measure_zero volume
  have hae : ∀ᵐ T ∂(volume : Measure ℂ), T ∉ Bad :=
    compl_mem_ae_iff.mpr hnull
  refine lintegral_congr_ae (hae.mono fun T hT => ?_)
  let α := {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}
  let β := {r : (Spec (.of ℂ) ⟶ C.X) × ℂ //
    r.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue r.1 t T ∧ HasValue r.1 (∑ j, c j • s j) r.2}
  have hv_ex : ∀ r : β, ∀ j : Fin n, ∃ z : ℂ, HasValue r.1.1 (s j) z := by
    intro r j
    by_contra hj
    exact hT ⟨r.1.1, r.2.1, r.2.2.1, j, hj⟩
  let to_β : α → β := fun q =>
    ⟨(q.1.1, ∑ j, σ (c j) * q.1.2 j), q.2.1, q.2.2.1,
      hasValue_finset_sum_smul C σ q.1.1 q.2.1 Finset.univ c s q.1.2 (fun j _ => q.2.2.2 j)⟩
  let e : α ≃ β :=
    { toFun := to_β
      invFun := fun r =>
        ⟨(r.1.1, fun j => (hv_ex r j).choose), r.2.1, r.2.2.1, fun j => (hv_ex r j).choose_spec⟩
      left_inv := fun q => by
        apply Subtype.ext
        refine Prod.ext rfl (funext fun j => ?_)
        exact hasValue_unique q.1.1 ((hv_ex (to_β q) j).choose_spec) (q.2.2.2 j)
      right_inv := fun r => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        have hsum : HasValue r.1.1 (∑ j, c j • s j) (∑ j, σ (c j) * (hv_ex r j).choose) :=
          hasValue_finset_sum_smul C σ r.1.1 r.2.1 Finset.univ c s
            (fun j => (hv_ex r j).choose) (fun j _ => (hv_ex r j).choose_spec)
        exact hasValue_unique r.1.1 hsum r.2.2.2 }
  exact Equiv.tsum_eq e (fun r : β => ‖r.1.2‖ₑ ^ (2 / (m : ℝ)))

/-- **100% Unconditional Rank-`1` (`n = 1`) Proof of Sub-clause 2d of `DegreeIdentities`**:
when `n = 1` and `0 < m`, no pole cancellation can occur between distinct components, so
`BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (σ ∘ c) = a * C.mass σ m (∑ j, c j • s j) t` holds unconditionally for all
`c : Fin 1 → E` without any pole hypothesis. -/
theorem bmyIntegral_eq_mass_fin_one {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) {m : ℕ} (hm : 0 < m)
    (s : Fin 1 → C.field) (t : C.field) (c : Fin 1 → E) :
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun j => σ (c j)) =
      (a : ℝ≥0∞) * C.mass σ m (∑ j, c j • s j) t := by
  by_cases hc0 : c 0 = 0
  · have hm_pos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
    have hzero_pow : (0 : ℝ≥0∞) ^ (2 / (m : ℝ)) = 0 := ENNReal.zero_rpow_of_pos hm_pos
    have hint0 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun j => σ (c j)) = 0 := by
      unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral
      have hpt : ∀ T : ℂ,
          (∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin 1 → ℂ) //
            q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
              HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)},
            ‖∑ j : Fin 1, σ (c j) * q.1.2 j‖ₑ ^ (2 / (m : ℝ))) = 0 := by
        intro T
        simp only [Fin.sum_univ_one, hc0, map_zero, zero_mul, enorm_zero, hzero_pow, tsum_zero]
      simp_rw [hpt, lintegral_zero]
    have hmass0 : C.mass σ m (∑ j : Fin 1, c j • s j) t = 0 := by
      have hf0 : (∑ j : Fin 1, c j • s j) = 0 := by
        rw [Fin.sum_univ_one, hc0, zero_smul]
      rw [hf0]
      unfold mass
      have hpt : ∀ T : ℂ,
          (∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
            q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
              HasValue q.1 t T ∧ HasValue q.1 0 q.2},
            ‖q.1.2‖ₑ ^ (2 / (m : ℝ))) = 0 := by
        intro T
        have h0_fn : ∀ q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
            q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
              HasValue q.1 t T ∧ HasValue q.1 0 q.2},
            ‖q.1.2‖ₑ ^ (2 / (m : ℝ)) = 0 := fun q => by
          have hq2 : q.1.2 = 0 := hasValue_unique q.1.1 q.2.2.2 (hasValue_zero q.1.1)
          rw [hq2, enorm_zero, hzero_pow]
        simp_rw [h0_fn, tsum_zero]
      simp_rw [hpt, lintegral_zero]
    rw [hint0, hmass0, mul_zero]
  · rw [bmyIntegral_measure_scale]
    congr 1
    unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral mass
    rw [one_smul]
    refine lintegral_congr fun T => ?_
    let α := {q : (Spec (.of ℂ) ⟶ C.X) × (Fin 1 → ℂ) //
      q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
        HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}
    let β := {r : (Spec (.of ℂ) ⟶ C.X) × ℂ //
      r.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
        HasValue r.1 t T ∧ HasValue r.1 (∑ j : Fin 1, c j • s j) r.2}
    have hσc_ne : σ (c 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hc0
    have hv_inv : ∀ r : β, HasValue r.1.1 (s 0) ((σ (c 0))⁻¹ * r.1.2) := by
      intro r
      have h1 : HasValue r.1.1 ((c 0)⁻¹ • ∑ j : Fin 1, c j • s j) (σ ((c 0)⁻¹) * r.1.2) :=
        hasValue_smul_const C σ r.1.1 r.2.1 (c 0)⁻¹ r.2.2.2
      have hsum_eq : (c 0)⁻¹ • (∑ j : Fin 1, c j • s j) = s 0 := by
        rw [Fin.sum_univ_one, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hsum_eq, map_inv₀] at h1
      exact h1
    let e : α ≃ β :=
      { toFun := fun q =>
          ⟨(q.1.1, ∑ j : Fin 1, σ (c j) * q.1.2 j), q.2.1, q.2.2.1,
            hasValue_finset_sum_smul C σ q.1.1 q.2.1 Finset.univ c s q.1.2 (fun j _ => q.2.2.2 j)⟩
        invFun := fun r =>
          ⟨(r.1.1, fun _ => (σ (c 0))⁻¹ * r.1.2), r.2.1, r.2.2.1, fun j => by
            rcases Fin.eq_zero j with rfl
            exact hv_inv r⟩
        left_inv := fun q => by
          apply Subtype.ext
          refine Prod.ext rfl (funext fun j => ?_)
          rcases Fin.eq_zero j with rfl
          dsimp
          rw [Fin.sum_univ_one, inv_mul_cancel_left₀ hσc_ne]
        right_inv := fun r => by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          dsimp
          rw [Fin.sum_univ_one, mul_inv_cancel_left₀ hσc_ne] }
    exact Equiv.tsum_eq e (fun r : β => ‖r.1.2‖ₑ ^ (2 / (m : ℝ)))

end IntegralAndMassIdentities

/-! ## Section 3: Non-Free Steinitz `GlobalSections` Quotient & Exact `detDegree` Frame-Change Theorem -/

section GlobalSectionsAndDetDegreeFrameChange

open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory KaehlerDifferential
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.SmoothCurve
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped ENNReal NNReal BigOperators TensorProduct

private lemma ennreal_mul_biInf {α : Sort*} {p : α → Prop} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (f : ∀ a, p a → ℝ≥0∞) :
    c * (⨅ a, ⨅ (h : p a), f a h) = ⨅ a, ⨅ (h : p a), c * f a h := by
  rw [ENNReal.mul_iInf' (fun htop _ => False.elim (hctop htop)) (fun h0 => False.elim (hc0 h0))]
  refine iInf_congr fun a => ?_
  exact ENNReal.mul_iInf' (fun htop _ => False.elim (hctop htop)) (fun h0 => False.elim (hc0 h0))

/-- **Exact `a^{n m / 2}` Measure-Scaling Law for `BogomolovMiyaokaYau.wedgeNorm`**:
for every `C : SmoothCurve E` and `0 < a`,
`wedgeNorm C a σ m s t = a^(n * m / 2) * wedgeNorm C 1 σ m s t`. -/
theorem bmyWedgeNorm_measure_scale {E : Type} [Field E] (C : SmoothCurve E)
    {a : ℝ≥0} (ha : 0 < a) (σ : E →+* ℂ) (m : ℕ) {n : ℕ}
    (s : Fin n → C.field) (t : C.field) :
    wedgeNorm C a σ m s t =
      ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) * wedgeNorm C 1 σ m s t := by
  have hc_ne0 : ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) ≠ 0 := by
    refine ne_of_gt (ENNReal.rpow_pos ?_ ENNReal.coe_ne_top)
    exact_mod_cast ha
  have hc_netop : ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold wedgeNorm
  rw [ennreal_mul_biInf hc_ne0 hc_netop]
  refine iInf_congr fun γ => iInf_congr fun _ => ?_
  have hrow : ∀ k : Fin n,
      (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (γ k)) ^ ((m : ℝ) / 2) =
        ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) *
          (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C 1 σ m s t (γ k)) ^ ((m : ℝ) / 2) := by
    intro k
    rw [bmyIntegral_measure_scale, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← ENNReal.rpow_natCast ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) n, ← ENNReal.rpow_mul]
  congr 2
  ring

/-- **Pointwise `Scheme.{0}` `GL_n(E)` Transformation Law for `BogomolovMiyaokaYau.integral`**:
when `s'` and `s` are mutually inverse `E`-linear combinations via `T, T_inv : Matrix (Fin n) (Fin n) E`
(`T * T_inv = 1`, `T_inv * T = 1`), the stalk evaluation sets at every `T_val : ℂ` are in exact
bijection, giving `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s' t c = BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t ((cᵀ · σ(T))ᵀ)` with zero pole
exceptions. -/
theorem bmyIntegral_gl_transform {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ}
    {T T_inv : Matrix (Fin n) (Fin n) E}
    (_hTT_inv : T * T_inv = 1) (hT_invT : T_inv * T = 1)
    {s s' : Fin n → C.field}
    (hs' : ∀ j : Fin n, s' j = ∑ k : Fin n, T j k • s k)
    (hs : ∀ k : Fin n, s k = ∑ j : Fin n, T_inv k j • s' j)
    (t : C.field) (c : Fin n → ℂ) :
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s' t c =
      BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun k => ∑ j : Fin n, c j * σ (T j k)) := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral
  refine lintegral_congr fun T_val => ?_
  let α' := {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue q.1 t T_val ∧ ∀ j, HasValue q.1 (s' j) (q.2 j)}
  let α := {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue q.1 t T_val ∧ ∀ k, HasValue q.1 (s k) (q.2 k)}
  let e : α' ≃ α :=
    { toFun := fun q' =>
        ⟨(q'.1.1, fun k => ∑ j : Fin n, σ (T_inv k j) * q'.1.2 j),
         q'.2.1, q'.2.2.1, fun k => by
          rw [hs k]
          exact hasValue_finset_sum_smul C σ q'.1.1 q'.2.1 Finset.univ (T_inv k) s' q'.1.2
            (fun j _ => q'.2.2.2 j)⟩
      invFun := fun q =>
        ⟨(q.1.1, fun j => ∑ k : Fin n, σ (T j k) * q.1.2 k),
         q.2.1, q.2.2.1, fun j => by
          rw [hs' j]
          exact hasValue_finset_sum_smul C σ q.1.1 q.2.1 Finset.univ (T j) s q.1.2
            (fun k _ => q.2.2.2 k)⟩
      left_inv := fun q' => by
        apply Subtype.ext
        refine Prod.ext rfl (funext fun j => ?_)
        have hv1 : HasValue q'.1.1 (s' j)
            (∑ k : Fin n, σ (T j k) * ∑ l : Fin n, σ (T_inv k l) * q'.1.2 l) := by
          rw [hs' j]
          exact hasValue_finset_sum_smul C σ q'.1.1 q'.2.1 Finset.univ (T j) s
            (fun k => ∑ l : Fin n, σ (T_inv k l) * q'.1.2 l)
            (fun k _ => by
              rw [hs k]
              exact hasValue_finset_sum_smul C σ q'.1.1 q'.2.1 Finset.univ (T_inv k) s' q'.1.2
                (fun l _ => q'.2.2.2 l))
        exact hasValue_unique q'.1.1 hv1 (q'.2.2.2 j)
      right_inv := fun q => by
        apply Subtype.ext
        refine Prod.ext rfl (funext fun k => ?_)
        dsimp
        calc ∑ j : Fin n, σ (T_inv k j) * ∑ l : Fin n, σ (T j l) * q.1.2 l
            = ∑ l : Fin n, (∑ j : Fin n, σ (T_inv k j) * σ (T j l)) * q.1.2 l := by
                simp_rw [Finset.mul_sum, ← mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
          _ = ∑ l : Fin n, σ ((T_inv * T) k l) * q.1.2 l := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Matrix.mul_apply, map_sum]
                simp_rw [map_mul]
          _ = q.1.2 k := by
                rw [hT_invT]
                simp [Matrix.one_apply] }
  rw [← Equiv.tsum_eq e.symm]
  refine tsum_congr fun q => ?_
  have hlin : (∑ j : Fin n, c j * (e.symm q).1.2 j) =
      ∑ k : Fin n, (∑ j : Fin n, c j * σ (T j k)) * q.1.2 k := by
    change (∑ j : Fin n, c j * ∑ k : Fin n, σ (T j k) * q.1.2 k) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  rw [hlin]

/-- **`Scheme.{0}` `GL_n(E)` Determinant Covariance Law for `BogomolovMiyaokaYau.wedgeNorm`**:
across all dimensions `n ≥ 0` and all pluricanonical weights `m ≥ 1`,
`wedgeNorm C a σ m s' t = ‖σ T.det‖ₑ * wedgeNorm C a σ m s t`. -/
theorem bmyWedgeNorm_gl_transform {E : Type} [Field E] (C : SmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) {m n : ℕ} (hm : 1 ≤ m)
    {T T_inv : Matrix (Fin n) (Fin n) E}
    (hTT_inv : T * T_inv = 1) (hT_invT : T_inv * T = 1) (hT_det : T.det ≠ 0)
    {s s' : Fin n → C.field}
    (hs' : ∀ j : Fin n, s' j = ∑ k : Fin n, T j k • s k)
    (hs : ∀ k : Fin n, s k = ∑ j : Fin n, T_inv k j • s' j)
    (t : C.field) :
    wedgeNorm C a σ m s' t = ‖σ T.det‖ₑ * wedgeNorm C a σ m s t := by
  cases n with
  | zero =>
      have hdet1 : T.det = 1 := Matrix.det_fin_zero
      rw [hdet1, map_one, enorm_one, one_mul]
      unfold wedgeNorm
      have h1 : ∀ (f : Fin 0 → C.field),
          (⨅ (γ : Matrix (Fin 0) (Fin 0) ℂ) (_ : γ.det = 1),
            ∏ k : Fin 0, BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m f t (γ k) ^ ((m : ℝ) / 2)) = 1 := by
        intro f
        apply le_antisymm
        · refine le_trans (iInf_le _ (1 : Matrix (Fin 0) (Fin 0) ℂ)) ?_
          refine le_trans (iInf_le _ Matrix.det_one) ?_
          simp
        · refine le_iInf fun γ => le_iInf fun _ => ?_
          simp
      rw [h1 s', h1 s]
  | succ r =>
      let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := σ.mapMatrix T
      have hM_det_eq : M.det = σ T.det := (RingHom.map_det σ T).symm
      have hM : M.det ≠ 0 := by
        rw [hM_det_eq]
        exact (map_ne_zero_iff σ σ.injective).mpr hT_det
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq M.det (Nat.succ_pos r)
      have hlam_ne : lam ≠ 0 := fun h0 => hM (by rw [← hlam, h0, zero_pow (Nat.succ_ne_zero r)])
      have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
      let Φ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        fun γ => lam⁻¹ • (γ * M)
      let Ψ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        fun γ' => lam • (γ' * M⁻¹)
      have hΨΦ : ∀ γ, Ψ (Φ γ) = γ := by
        intro γ
        dsimp [Φ, Ψ]
        rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
      have hΦΨ : ∀ γ', Φ (Ψ γ') = γ' := by
        intro γ'
        dsimp [Φ, Ψ]
        rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul,
          Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_unit, Matrix.mul_one]
      have hΦ_det : ∀ {γ}, γ.det = 1 → (Φ γ).det = 1 := by
        intro γ hγ
        dsimp [Φ]
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hγ, one_mul,
          inv_pow, hlam, inv_mul_cancel₀ hM]
      have hΨ_det : ∀ {γ'}, γ'.det = 1 → (Ψ γ').det = 1 := by
        intro γ' hγ'
        have h1 : (Φ (Ψ γ')).det = 1 := by rw [hΦΨ]; exact hγ'
        dsimp [Φ] at h1
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, inv_pow, hlam] at h1
        calc (Ψ γ').det = (M.det)⁻¹ * ((Ψ γ').det * M.det) := by
              rw [mul_comm ((Ψ γ').det) M.det, inv_mul_cancel_left₀ hM]
          _ = 1 := h1
      have htrans_int : ∀ (γ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (k : Fin (r + 1)),
          BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s' t (γ k) = BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t ((γ * M) k) := by
        intro γ k
        rw [bmyIntegral_gl_transform C a σ m hTT_inv hT_invT hs' hs t (γ k)]
        congr 1
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hprod_rel : ∀ γ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ,
          (∏ k : Fin (r + 1), (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s' t (γ k)) ^ ((m : ℝ) / 2)) =
            ‖M.det‖ₑ *
              (∏ k : Fin (r + 1), (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t ((Φ γ) k)) ^ ((m : ℝ) / 2)) := by
        intro γ
        have hmat_Φ : γ * M = lam • Φ γ := by
          dsimp [Φ]
          rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
        have hγM : ∀ k : Fin (r + 1), (γ * M) k = lam • (Φ γ) k := fun k => by
          rw [hmat_Φ]; rfl
        have hrow : ∀ k : Fin (r + 1),
            (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s' t (γ k)) ^ ((m : ℝ) / 2) =
              ‖lam‖ₑ * (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t ((Φ γ) k)) ^ ((m : ℝ) / 2) := by
          intro k
          rw [htrans_int, hγM, bmyIntegral_smul_vec C a σ hm s t lam ((Φ γ) k),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
          have hexp : (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 := by field_simp [hm_ne]
          rw [hexp, ENNReal.rpow_one]
        simp_rw [hrow]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← enorm_pow, hlam]
      rw [← hM_det_eq]
      have hdet_ne0 : ‖M.det‖ₑ ≠ 0 := enorm_ne_zero.mpr hM
      have hdet_netop : ‖M.det‖ₑ ≠ ⊤ := enorm_ne_top
      unfold wedgeNorm
      rw [ennreal_mul_biInf hdet_ne0 hdet_netop]
      apply le_antisymm
      · refine le_iInf fun γ' => le_iInf fun hγ' => ?_
        have h1 := iInf_le (fun γ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ =>
          ⨅ (_ : γ.det = 1),
            ∏ k : Fin (r + 1), (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s' t (γ k)) ^ ((m : ℝ) / 2)) (Ψ γ')
        have h2 := le_trans h1 (iInf_le _ (hΨ_det hγ'))
        rwa [hprod_rel (Ψ γ'), hΦΨ γ'] at h2
      · refine le_iInf fun γ => le_iInf fun hγ => ?_
        rw [hprod_rel γ]
        have h1 := iInf_le (fun γ' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ =>
          ⨅ (_ : γ'.det = 1),
            ‖M.det‖ₑ *
              ∏ k : Fin (r + 1), (BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (γ' k)) ^ ((m : ℝ) / 2)) (Φ γ)
        exact le_trans h1 (iInf_le _ (hΦ_det hγ))

/-- **Non-Free Steinitz `wedgeIndex` Quotient Identity (Sub-clauses 2a & 2b of `DegreeIdentities`)
and `GL_n(E)` Frame Transition on Alpöge's Actual `GlobalSections C f i m`**:
under `Module.Finite (𝓞 E) (GlobalSections C f i m)` (Clause 4 of `SectionIdentities`), over
**every** number field `E` (of arbitrary class number `h_E ≥ 1`):
1. Every `IsFrame C f i m ξ s t` satisfies `wedgeIndex (𝓞 E) ξ ≠ 0` and
   `wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (Set.range ξ))`.
2. Any two frames `IsFrame C f i m ξ s t` and `IsFrame C f i m ξ' s' t` sharing coordinate `t`
   are related by invertible `T, T_inv : Matrix (Fin n) (Fin n) E` (`T * T_inv = 1`,
   `T_inv * T = 1`, `T.det ≠ 0`) satisfying `s' j = ∑ k, T j k • s k`,
   `s k = ∑ j, T_inv k j • s' j`, and
   `(wedgeIndex (𝓞 E) ξ' : ℝ) = (∏ σ : E →+* ℂ, ‖σ T.det‖) * (wedgeIndex (𝓞 E) ξ : ℝ)`. -/
theorem bmyGlobalSections_wedgeIndex_and_transition
    {E : Type} [Field E] [NumberField E] (C : SmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)
    [Module.Finite (𝓞 E) (GlobalSections C f i m)]
    {n : ℕ} {ξ ξ' : Fin n → GlobalSections C f i m}
    {s s' : Fin n → C.field} {t : C.field}
    (hFrame : IsFrame C f i m ξ s t) (hFrame' : IsFrame C f i m ξ' s' t) :
    (wedgeIndex (𝓞 E) ξ ≠ 0 ∧
      wedgeIndex (𝓞 E) ξ =
        Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (Set.range ξ))) ∧
    ∃ (T T_inv : Matrix (Fin n) (Fin n) E),
      T * T_inv = 1 ∧ T_inv * T = 1 ∧ T.det ≠ 0 ∧
      (∀ j : Fin n, s' j = ∑ k : Fin n, T j k • s k) ∧
      (∀ k : Fin n, s k = ∑ j : Fin n, T_inv k j • s' j) ∧
      (wedgeIndex (𝓞 E) ξ' : ℝ) =
        (∏ σ : E →+* ℂ, ‖σ T.det‖) * (wedgeIndex (𝓞 E) ξ : ℝ) := by
  have hmain := nonfree_submodule_wedgeIndex_and_frame_change E
    (GlobalSections C f i m) hFrame.rank hFrame.independent hFrame'.independent
  have hwedge_def : ∀ (ζ : Fin n → GlobalSections C f i m),
      alpogeWedgeIndex (𝓞 E) ζ = wedgeIndex (𝓞 E) ζ := fun _ => rfl
  rcases hmain with ⟨⟨hw_ne, hw_card⟩, T, T_inv, hTT_inv, hT_invT, hT_det, hrel1, hrel2, hw_ratio⟩
  rw [hwedge_def] at hw_ne hw_card hw_ratio
  rw [hwedge_def] at hw_ratio
  refine ⟨⟨hw_ne, hw_card⟩, T, T_inv, hTT_inv, hT_invT, hT_det, ?_, ?_, hw_ratio⟩
  · cases n with
    | zero => exact fun j => j.elim0
    | succ r =>
        have hξ0_ne : ξ 0 ≠ 0 := hFrame.independent.ne_zero 0
        have hv0_ne : power E m (D E C.field t) ≠ 0 := by
          intro h0
          apply hξ0_ne
          apply Subtype.ext
          change (ξ 0).1 = 0
          rw [hFrame.eq 0, h0, smul_zero]
        intro j
        have heq_vec : s' j • power E m (D E C.field t) =
            (∑ k : Fin (r + 1), T j k • s k) • power E m (D E C.field t) := by
          rw [← hFrame'.eq j, hrel1 j, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hFrame.eq k, smul_assoc]
        have hsub0 : (s' j - ∑ k : Fin (r + 1), T j k • s k) • power E m (D E C.field t) = 0 := by
          rw [sub_smul, heq_vec, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv0_ne)
  · cases n with
    | zero => exact fun k => k.elim0
    | succ r =>
        have hξ0_ne : ξ 0 ≠ 0 := hFrame.independent.ne_zero 0
        have hv0_ne : power E m (D E C.field t) ≠ 0 := by
          intro h0
          apply hξ0_ne
          apply Subtype.ext
          change (ξ 0).1 = 0
          rw [hFrame.eq 0, h0, smul_zero]
        intro k
        have heq_vec : s k • power E m (D E C.field t) =
            (∑ j : Fin (r + 1), T_inv k j • s' j) • power E m (D E C.field t) := by
          rw [← hFrame.eq k, hrel2 k, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hFrame'.eq j, smul_assoc]
        have hsub0 : (s k - ∑ j : Fin (r + 1), T_inv k j • s' j) • power E m (D E C.field t) = 0 := by
          rw [sub_smul, heq_vec, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv0_ne)

/-- **Exact Non-Free Fixed-Coordinate `detDegree` Frame-Change Theorem on Alpöge's Actual
`GlobalSections C f i m` (Sub-clause 2e of `BogomolovMiyaokaYau.DegreeIdentities` at `t' = t`)**:
over **every** number field `E` (of arbitrary class number `h_E ≥ 1`), for **every**
`C : SmoothCurve E`, `f : 𝒳 ⟶ Spec (.of (𝓞 E))`, `i : C.X ⟶ 𝒳`, `0 < m`, `0 < a` with
`Module.Finite (𝓞 E) (GlobalSections C f i m)`, and **any two frames** `IsFrame C f i m ξ s t` and
`IsFrame C f i m ξ' s' t` sharing coordinate `t` (with positive finite `wedgeNorm C a σ m s t`):
`detDegree C 1 ξ' s' t = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)`. -/
theorem bmyDetDegree_same_coord_frame_change
    {E : Type} [Field E] [NumberField E] (C : SmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳)
    {m n : ℕ} (hm : 0 < m) [Module.Finite (𝓞 E) (GlobalSections C f i m)]
    {a : ℝ≥0} (ha : 0 < a)
    {ξ ξ' : Fin n → GlobalSections C f i m} {s s' : Fin n → C.field} {t : C.field}
    (hFrame : IsFrame C f i m ξ s t) (hFrame' : IsFrame C f i m ξ' s' t)
    (hw : ∀ σ : E →+* ℂ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤) :
    detDegree C 1 ξ' s' t =
      detDegree C a ξ s t +
        (finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log (a : ℝ)) := by
  obtain ⟨⟨hw_ne, _⟩, T, T_inv, hTT_inv, hT_invT, hT_det, hs', hs, hw_ratio⟩ :=
    bmyGlobalSections_wedgeIndex_and_transition C f i m hFrame hFrame'
  obtain ⟨⟨hw'_ne, _⟩, _, _, _, _, _, _, _, _⟩ :=
    bmyGlobalSections_wedgeIndex_and_transition C f i m hFrame' hFrame
  have hscale_ne0 : ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) ≠ 0 := by
    refine ne_of_gt (ENNReal.rpow_pos ?_ ENNReal.coe_ne_top)
    exact_mod_cast ha
  have hscale_netop : ((a : ℝ≥0∞) ^ (((n : ℝ) * (m : ℝ)) / 2)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  have hw1_ne0 : ∀ σ : E →+* ℂ, wedgeNorm C 1 σ m s t ≠ 0 := by
    intro σ h0
    have h1 := (hw σ).1
    rw [bmyWedgeNorm_measure_scale C ha σ m s t, h0, mul_zero] at h1
    exact lt_irrefl 0 h1
  have hw1_netop : ∀ σ : E →+* ℂ, wedgeNorm C 1 σ m s t ≠ ⊤ := by
    intro σ htop
    have h2 := (hw σ).2
    rw [bmyWedgeNorm_measure_scale C ha σ m s t, htop, ENNReal.mul_top hscale_ne0] at h2
    exact lt_irrefl ⊤ h2
  have hw1_pos : ∀ σ : E →+* ℂ, 0 < (wedgeNorm C 1 σ m s t).toReal :=
    fun σ => ENNReal.toReal_pos (hw1_ne0 σ) (hw1_netop σ)
  have hT_norm_pos : ∀ σ : E →+* ℂ, 0 < ‖σ T.det‖ := fun σ =>
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hT_det)
  have hT_prod_pos : 0 < ∏ σ : E →+* ℂ, ‖σ T.det‖ :=
    Finset.prod_pos fun σ _ => hT_norm_pos σ
  have hw_real_pos : 0 < (wedgeIndex (𝓞 E) ξ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hw_ne
  have hlog_idx :
      Real.log (wedgeIndex (𝓞 E) ξ') - Real.log (wedgeIndex (𝓞 E) ξ) =
        ∑ σ : E →+* ℂ, Real.log ‖σ T.det‖ := by
    rw [hw_ratio, Real.log_mul (ne_of_gt hT_prod_pos) (ne_of_gt hw_real_pos),
      add_sub_cancel_right, Real.log_prod (fun σ _ => ne_of_gt (hT_norm_pos σ))]
  have harch_s' : ∀ σ : E →+* ℂ,
      Real.log (wedgeNorm C 1 σ m s' t).toReal =
        Real.log ‖σ T.det‖ + Real.log (wedgeNorm C 1 σ m s t).toReal := by
    intro σ
    have henorm_toReal : (‖σ T.det‖ₑ).toReal = ‖σ T.det‖ := by
      change ((‖σ T.det‖₊ : ℝ≥0∞)).toReal = _
      rw [ENNReal.coe_toReal, coe_nnnorm]
    rw [bmyWedgeNorm_gl_transform C 1 σ hm hTT_inv hT_invT hT_det hs' hs t,
      ENNReal.toReal_mul, henorm_toReal,
      Real.log_mul (ne_of_gt (hT_norm_pos σ)) (ne_of_gt (hw1_pos σ))]
  have ha_pos_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hscale_pos : 0 < ((a : ℝ) ^ (((n : ℝ) * (m : ℝ)) / 2)) :=
    Real.rpow_pos_of_pos ha_pos_real _
  have harch_a : ∀ σ : E →+* ℂ,
      Real.log (wedgeNorm C a σ m s t).toReal =
        (((n : ℝ) * (m : ℝ)) / 2 * Real.log (a : ℝ)) +
          Real.log (wedgeNorm C 1 σ m s t).toReal := by
    intro σ
    rw [bmyWedgeNorm_measure_scale C ha σ m s t, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (ne_of_gt hscale_pos) (ne_of_gt (hw1_pos σ)),
      Real.log_rpow ha_pos_real]
  have hcard_emb : (Finset.univ : Finset (E →+* ℂ)).card = finrank ℚ E := by
    rw [Finset.card_univ, NumberField.Embeddings.card E ℂ]
  unfold detDegree
  simp_rw [harch_s', harch_a, Finset.sum_add_distrib, Finset.sum_const, hcard_emb, nsmul_eq_mul]
  linarith

/-- **Exact Equivalence Collapse of `DegreeIdentities` Sub-clause 2e to Fixed-Frame Log-Sum
Coordinate Invariance**:
under `0 < m`, `0 < a`, `Module.Finite (𝓞 E) (GlobalSections C f i m)`, positive finite source
wedge norms `∀ σ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤`, and `hcoord_repr`
(existence for every target frame `(ξ', s', t')` of a representation `s₀` of `ξ` at `t'` satisfying
`IsFrame C f i m ξ s₀ t'` with positive finite unit-scale wedge norms
`0 < wedgeNorm C 1 σ m s₀ t' < ⊤` at every embedding `σ`), the full two-frame, two-coordinate
`detDegree` clause holds **if and only if** every fixed-frame representation
`IsFrame C f i m ξ s₀ t'` satisfies
`∑_σ log (wedgeNorm C 1 σ m s₀ t').toReal = ∑_σ log (wedgeNorm C 1 σ m s t).toReal`. -/
theorem bmyDetDegree_frame_change_iff_pure_coord_change
    {E : Type} [Field E] [NumberField E] (C : SmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳)
    {m n : ℕ} (hm : 0 < m) [Module.Finite (𝓞 E) (GlobalSections C f i m)]
    {a : ℝ≥0} (ha : 0 < a)
    {ξ : Fin n → GlobalSections C f i m} {s : Fin n → C.field} {t : C.field}
    (hFrame : IsFrame C f i m ξ s t)
    (hw : ∀ σ : E →+* ℂ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤)
    (hcoord_repr : ∀ (ξ' : Fin n → GlobalSections C f i m) (s' : Fin n → C.field) (t' : C.field),
      IsFrame C f i m ξ' s' t' →
      ∃ s₀ : Fin n → C.field, IsFrame C f i m ξ s₀ t' ∧
        ∀ σ : E →+* ℂ, 0 < wedgeNorm C 1 σ m s₀ t' ∧ wedgeNorm C 1 σ m s₀ t' < ⊤) :
    (∀ (ξ' : Fin n → GlobalSections C f i m) (s' : Fin n → C.field) (t' : C.field),
      IsFrame C f i m ξ' s' t' →
      detDegree C 1 ξ' s' t' =
        detDegree C a ξ s t +
          (finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log (a : ℝ))) ↔
    (∀ (s₀ : Fin n → C.field) (t' : C.field),
      IsFrame C f i m ξ s₀ t' →
      (∑ σ : E →+* ℂ, Real.log (wedgeNorm C 1 σ m s₀ t').toReal) =
        ∑ σ : E →+* ℂ, Real.log (wedgeNorm C 1 σ m s t).toReal) := by
  have hsame_self :
      detDegree C 1 ξ s t =
        detDegree C a ξ s t +
          (finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log (a : ℝ)) :=
    bmyDetDegree_same_coord_frame_change C f i hm ha hFrame hFrame hw
  constructor
  · intro hfull s₀ t' hFrame0
    have h0 := hfull ξ s₀ t' hFrame0
    have heq : detDegree C 1 ξ s₀ t' = detDegree C 1 ξ s t := h0.trans hsame_self.symm
    unfold detDegree at heq
    linarith
  · intro hcoord ξ' s' t' hFrame'
    obtain ⟨s₀, hFrame0, hw0⟩ := hcoord_repr ξ' s' t' hFrame'
    have h1 : detDegree C 1 ξ' s' t' =
        detDegree C (1 : ℝ≥0) ξ s₀ t' +
          (finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log ((1 : ℝ≥0) : ℝ)) :=
      bmyDetDegree_same_coord_frame_change C f i hm zero_lt_one hFrame0 hFrame' hw0
    simp only [NNReal.coe_one, Real.log_one, mul_zero, add_zero] at h1
    have h2 : detDegree C 1 ξ s₀ t' = detDegree C 1 ξ s t := by
      unfold detDegree
      rw [hcoord s₀ t' hFrame0]
    rw [h1, h2, hsame_self]

end GlobalSectionsAndDetDegreeFrameChange

end TruthMines.BmySteinitzGlobalSectionsAndDetDegree
