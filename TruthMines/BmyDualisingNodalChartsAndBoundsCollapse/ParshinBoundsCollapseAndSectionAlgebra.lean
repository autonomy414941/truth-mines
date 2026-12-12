import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Computability.Partrec
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TruthMines.BmyDualisingNodalChartsAndBoundsCollapse.DualisingJacobianAndNodalChartBarriers

set_option autoImplicit false

/-!
# Parshin–Zhang–BMY Scheme-Setting Reductions, Unconditional Sub-Clause Settlements, and Conditional Rank Persistence

Formalizes the full scheme-theoretic `BogomolovMiyaokaYau` hierarchy (`SmoothCurve`, `IsChart`,
`IsModel`, `IsGenerator`, `IsStable`, `GlobalSections`, `IsFrame`, `detDegree`, `IsNode`,
`IsThick`, `Node`, `nu`, `rho`, `tau`, `nodeSum`, `SectionIdentities`, `DegreeIdentities`,
`NodeIdentities`, `RankEq`, `FibreIdentities`, `BoundsWith`, `GlobalModel`, `ComputableBounds`,
`Statement`) verbatim after Levent Alpöge's `BogomolovMiyaokaYau.lean` (December 7, 2026
41-statement archive) and proves unconditional sub-clause settlements, non-weakening top-level
clause collapses, and conditional positive-rank persistence of `GlobalSections`:

## Main Verified Theorems

1. **Unconditional Nodal Thickness Positivity & Unit Exclusion (`NodeIdentities` Simplification)**:
   - `alpogeBmyIsNode_mem_base_ideal`, `not_alpogeBmyIsNode_of_isUnit`, `alpogeBmyIsThick_pos`,
     and `alpogeBmyNodeIdentities_iff_without_pos`: over **every** commutative ring `A`, scheme
     morphism `f : 𝒳 ⟶ Spec (.of A)`, ideal `P : Ideal A`, and point `y : 𝒳`, `AlpogeBmyIsNode f y b`
     forces `b ∈ (f y).asIdeal` and `¬ IsUnit b`, so `AlpogeBmyIsThick f P y m → 0 < m` holds
     unconditionally and drops out of `NodeIdentities` without weakening (`↔`).
2. **Unconditional Settlement of Clause 2 of `SectionIdentities` & Forward Local Patching**:
   - `alpogeBmyGlobalSections_mem_iff_forall_isGenerator`: proves Clause 2 of
     `BogomolovMiyaokaYau.SectionIdentities` unconditionally for every `AlpogeBmyIsModel C f i`
     and every weight `m : ℕ` by transporting `(𝓞 E)`-scalars across the pullback square
     `hModel.fibre` to show that each local generator range is already an `(𝓞 E)`-submodule.
   - `alpogeBmyGlobalSections_local_witness_of_chart_uniqueness` &
     `alpogeBmySectionIdentities_iff_four_clauses`: deduces the forward (`→`) direction of
     Clause 3 from Clause 1 + `IsModel.nodes`, collapsing `SectionIdentities` from 5 clauses to 4.
3. **Conditional Positive-Rank Persistence of `GlobalSections` at Unit Weight-One Rank**:
   - `alpogeBmyPower_ne_zero`, `alpogeBmyGlobalSections_power_mem`, and
     `genus_one_obstruction_to_bmyRankEq`: proves that any non-zero `1`-form in
     `GlobalSections C' f i 1` induces a non-zero `m`-th tensor power in `GlobalSections C' f i m`,
     conditionally forcing `1 ≤ finrank (𝓞 E) (GlobalSections C' f i m)` (and hence
     `finrank ≠ (2 * m - 1) * (1 - 1)` for `m ≥ 2`) under the hypotheses
     `AlpogeBmyIsModel C' f i`, `finrank (𝓞 E) (GlobalSections C' f i 1) = 1`, and
     `Module.Finite (𝓞 E) (GlobalSections C' f i m)` (note that `C'.genus` in `SmoothCurve` is
     defined separately from `GlobalSections`).
4. **Unconditional 5-to-3 Collapse of `BoundsWith` & `ComputableBounds` and Master `Statement` Reduction**:
   - `zero_le_alpogeBmyTau`, `alpogeBmyTau_le_two_mul_genus_sub_two`,
     `alpogeBmyTau_le_min_toNat_of_nu_ne_zero`, `alpogeBmyBoundsWith_iff_three_clauses`,
     `alpogeBmyComputableBounds_iff_tauOnly`, and `alpogeBmyStatement_iff_reduced`: proves on the
     full scheme-setting objects (without assuming `NodeIdentities`) that the two sharp
     Zhang–BMY `tau`-bounds unconditionally imply both classical Parshin `nu`-bounds for all
     `2 ≤ g`, `0 ≤ ε`, `A : ℝ`.
-/

namespace TruthMines.BmyDualisingNodalChartsAndBoundsCollapse

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain MeasureTheory
  KaehlerDifferential PiTensorProduct
open scoped TensorProduct ENNReal NNReal

/-! ## 1. Verbatim `BogomolovMiyaokaYau` scheme-setting definitions -/

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn` (line 13). -/
noncomputable def alpogeBmyFormsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants` (line 16). -/
noncomputable def alpogeBmyConstants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing` (line 20). -/
noncomputable def alpogeBmyLocalRing {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- Verbatim `BogomolovMiyaokaYau.Arithmetic.SmoothCurve` (line 23). -/
structure AlpogeBmySmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace AlpogeBmySmoothCurve

attribute [instance] smooth proper integral

variable {F : Type} [Field F] (C : AlpogeBmySmoothCurve F)

noncomputable instance instIsIntegral : IsIntegral C.X :=
  GeometricallyIntegral.isIntegral_of_subsingleton C.hom

/-- Verbatim `SmoothCurve.field` (line 37). -/
abbrev field : Type := C.X.functionField

noncomputable instance instAlgebraField : Algebra F C.field :=
  (alpogeBmyConstants C.hom).toAlgebra

/-- Verbatim `SmoothCurve.forms` (line 41). -/
noncomputable def forms : Submodule F Ω[C.field⁄F] :=
  ⨅ x : C.X, alpogeBmyFormsOn F (alpogeBmyLocalRing x)

/-- Verbatim `SmoothCurve.genus` (line 43). -/
noncomputable def genus : ℕ := finrank F C.forms

end AlpogeBmySmoothCurve

/-- Verbatim `SmoothCurve.power` (line 59). -/
noncomputable def alpogeBmyPower (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] :=
  tprod K fun _ => ω

/-- Verbatim `SmoothCurve.pluriformsOn` (line 61). -/
noncomputable def alpogeBmyPluriformsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k
    {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

/-- Verbatim `SmoothCurve.HasValue` (line 66). -/
def AlpogeBmyHasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X)
    (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

namespace AlpogeBmySmoothCurve

variable {F : Type} [Field F] (C : AlpogeBmySmoothCurve F)

/-- Verbatim `SmoothCurve.pluriforms` (line 71). -/
noncomputable def pluriforms (T : Set C.X) (m : ℕ) :
    Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, alpogeBmyPluriformsOn F m (alpogeBmyLocalRing y)

/-- Verbatim `SmoothCurve.mass` (line 74). -/
noncomputable def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      AlpogeBmyHasValue q.1 t T ∧ AlpogeBmyHasValue q.1 s q.2},
    ‖q.1.2‖ₑ ^ (2 / m : ℝ)

end AlpogeBmySmoothCurve

/-- Verbatim `SmoothCurve.IsBaseChange` (line 79). -/
def AlpogeBmyIsBaseChange {F : Type} [Field F] {C : AlpogeBmySmoothCurve F}
    {E : Type} [Field E] [Algebra F E] {C' : AlpogeBmySmoothCurve E}
    (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

/-- Verbatim `Parshin.SchemeSetting.IsChart` (line 116). -/
def AlpogeBmyIsChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens)
    (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U),
      (∀ a, d a = δ a) ∧ AlpogeIsDualising d ∧ AlpogeIsNodal d

/-- Verbatim `Parshin.SchemeSetting.restrict` (line 124). -/
noncomputable def alpogeBmyRestrict {E : Type} [Field E] (C : AlpogeBmySmoothCurve E)
    {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens)
    (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

/-- Verbatim `Parshin.SchemeSetting.IsModel` (line 127). -/
structure AlpogeBmyIsModel {E : Type} [Field E] (C : AlpogeBmySmoothCurve E)
    {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ AlpogeBmyIsChart f U δ

/-- Verbatim `Parshin.SchemeSetting.IsGenerator` (line 135). -/
def AlpogeBmyIsGenerator {E : Type} [Field E] (C : AlpogeBmySmoothCurve E)
    {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens)
    (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, AlpogeBmyIsChart f U δ ∧
    ∀ a, D E C.field (alpogeBmyRestrict C i U h a) =
      alpogeBmyRestrict C i U h (δ a) • ϑ

/-- Verbatim `Parshin.SchemeSetting.IsStable` (line 139). -/
def AlpogeBmyIsStable {E : Type} [Field E] (C : AlpogeBmySmoothCurve E)
    {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  AlpogeBmyIsModel C f i ∧
    ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens),
      y ∈ W ∧ IsAffineOpen W ∧
        ∀ U h ϑ, AlpogeBmyIsGenerator C f i U h ϑ →
          ∃ a, ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E n ϑ ∧
            U ⊓ W = 𝒳.basicOpen a

/-- Verbatim `Parshin.SchemeSetting.integral` (line 143). -/
noncomputable def alpogeBmyIntegral {E : Type} [Field E] (C : AlpogeBmySmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field)
    (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
    q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      AlpogeBmyHasValue q.1 t T ∧ ∀ j, AlpogeBmyHasValue q.1 (s j) (q.2 j)},
    ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

/-- Verbatim `Parshin.SchemeSetting.wedgeNorm` (line 147). -/
noncomputable def alpogeBmyWedgeNorm {E : Type} [Field E] (C : AlpogeBmySmoothCurve E)
    (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1),
    ∏ k, alpogeBmyIntegral C a σ m s t (γ k) ^ (m / 2 : ℝ)

/-- Verbatim `Parshin.SchemeSetting.GlobalSections` (line 152). -/
noncomputable def alpogeBmyGlobalSections {E : Type} [Field E] [NumberField E]
    (C : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ) :
    Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) :=
  ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (ϑ : Ω[C.field⁄E])
    (_ : AlpogeBmyIsGenerator C f i U h ϑ),
    Submodule.span (𝓞 E)
      (Set.range fun a => alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ)

/-- Verbatim `Parshin.SchemeSetting.IsFrame` (line 155). -/
structure AlpogeBmyIsFrame {E : Type} [Field E] [NumberField E]
    (C : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ) {n : ℕ}
    (ξ : Fin n → alpogeBmyGlobalSections C f i m)
    (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (alpogeBmyGlobalSections C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • alpogeBmyPower E m (D E _ t)

/-- Verbatim `Parshin.SchemeSetting.wedgeIndex` (line 163). -/
noncomputable def alpogeBmyWedgeIndex (R : Type) {M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

/-- Verbatim `Parshin.SchemeSetting.detDegree` (line 166). -/
noncomputable def alpogeBmyDetDegree {E : Type} [Field E] [NumberField E]
    (C : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
    {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C.X ⟶ 𝒳} {m n : ℕ}
    (a : ℝ≥0) (ξ : Fin n → alpogeBmyGlobalSections C f i m)
    (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (alpogeBmyWedgeIndex (𝓞 E) ξ) -
    ∑ σ : E →+* ℂ, Real.log (alpogeBmyWedgeNorm C a σ m s t).toReal

/-- Verbatim `Parshin.SchemeSetting.ForModels` (line 170). -/
def AlpogeBmyForModels
    (P : ∀ {E : Type} [Field E] [NumberField E] (C : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
      (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (C : AlpogeBmySmoothCurve E) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ),
    AlpogeBmyIsModel C f i → 0 < m → P C f i m

/-- Verbatim `Parshin.SchemeSetting.SectionIdentities` (line 175). -/
def AlpogeBmySectionIdentities : Prop :=
  AlpogeBmyForModels fun {E} _ _ C {𝒳} f i m =>
    (∀ U δ, AlpogeBmyIsChart f U δ → U ≠ ⊥ →
      ∃ h, Function.Injective (alpogeBmyRestrict C i U h) ∧
        ∃! ϑ : Ω[C.field⁄E],
          ∀ a, D E C.field (alpogeBmyRestrict C i U h a) =
            alpogeBmyRestrict C i U h (δ a) • ϑ) ∧
    (∀ ω, ω ∈ alpogeBmyGlobalSections C f i m ↔
      ∀ U h ϑ, AlpogeBmyIsGenerator C f i U h ϑ →
        ∃ a, ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ) ∧
    (∀ ω, ω ∈ alpogeBmyGlobalSections C f i m ↔
      ∀ y : 𝒳, ∃ U h ϑ a,
        y ∈ U ∧ AlpogeBmyIsGenerator C f i U h ϑ ∧
          ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ) ∧
    Module.Finite (𝓞 E) (alpogeBmyGlobalSections C f i m) ∧
    Submodule.span E (alpogeBmyGlobalSections C f i m : Set _) = C.pluriforms ∅ m

/-- Verbatim `Parshin.SchemeSetting.DegreeIdentities` (line 183). -/
def AlpogeBmyDegreeIdentities : Prop :=
  AlpogeBmyForModels fun {E} _ _ C _ f i m =>
    (∀ t, Transcendental E t →
      ∃ (n : ℕ) (ξ : Fin n → alpogeBmyGlobalSections C f i m) (s : Fin n → C.field),
        AlpogeBmyIsFrame C f i m ξ s t) ∧
    ∀ (n : ℕ) (ξ : Fin n → alpogeBmyGlobalSections C f i m) s t (a : ℝ≥0),
      AlpogeBmyIsFrame C f i m ξ s t → 0 < a →
        alpogeBmyWedgeIndex (𝓞 E) ξ ≠ 0 ∧
        alpogeBmyWedgeIndex (𝓞 E) ξ =
          Nat.card (alpogeBmyGlobalSections C f i m ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
        (∀ σ, 0 < alpogeBmyWedgeNorm C a σ m s t ∧ alpogeBmyWedgeNorm C a σ m s t < ⊤ ∧
          ∀ c ≠ 0, 0 < alpogeBmyIntegral C a σ m s t c ∧ alpogeBmyIntegral C a σ m s t c < ⊤) ∧
        (∀ σ (c : Fin n → E),
          alpogeBmyIntegral C a σ m s t (fun j => σ (c j)) =
            a * C.mass σ m (∑ j, c j • s j) t) ∧
        ∀ (ξ' : Fin n → alpogeBmyGlobalSections C f i m) s' t',
          AlpogeBmyIsFrame C f i m ξ' s' t' →
            alpogeBmyDetDegree C 1 ξ' s' t' =
              alpogeBmyDetDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

/-- Verbatim `Parshin.SchemeSetting.IsNode` (line 216). -/
def AlpogeBmyIsNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (AlpogeNodeRing b))) (z : Y),
    Etale u ∧ Etale v ∧
      u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧
      u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

/-- Verbatim `Parshin.SchemeSetting.IsThick` (line 225). -/
def AlpogeBmyIsThick {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A) (y : 𝒳) (m : ℕ) : Prop :=
  ∃ π ∈ P, π ∉ P ^ 2 ∧ AlpogeBmyIsNode f y (π ^ m)

/-- Verbatim `Parshin.SchemeSetting.Node` (line 227). -/
def AlpogeBmyNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A) [P.IsPrime] : Type :=
  {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
    q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧
      AlpogeBmyIsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}

/-- Verbatim `Parshin.SchemeSetting.NodeIdentities` (line 232). -/
def AlpogeBmyNodeIdentities : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : AlpogeBmySmoothCurve E) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    AlpogeBmyIsModel C f i →
      (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔
          ∃ m, AlpogeBmyIsThick f (f y).asIdeal y m) ∧
        ∀ m, AlpogeBmyIsThick f (f y).asIdeal y m →
          0 < m ∧ (∀ m', AlpogeBmyIsThick f (f y).asIdeal y m' → m' = m) ∧
            ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → AlpogeBmyIsNode f y (π ^ m)) ∧
      Finite (Σ P : PrimeSpectrum A, AlpogeBmyNode f P.asIdeal)

/-- Verbatim `Parshin.SchemeSetting.Local` (line 240). -/
abbrev AlpogeBmyLocal {F : Type} [Field F] [NumberField F]
    (l : HeightOneSpectrum (𝓞 F)) : Type :=
  (l.valuation F).valuationSubring

/-- Verbatim `Parshin.SchemeSetting.nu` (line 242). -/
noncomputable def alpogeBmyNu {F : Type} [Field F] [NumberField F]
    (C : AlpogeBmySmoothCurve F) (l : HeightOneSpectrum (𝓞 F)) : ℕ∞ :=
  ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (AlpogeBmyLocal l))) (i : C.X ⟶ 𝒳)
    (_ : AlpogeBmyIsModel C f i),
    ENat.card (AlpogeBmyNode f (IsLocalRing.maximalIdeal _))

/-- Verbatim `Parshin.SchemeSetting.rho` (line 245). -/
noncomputable def alpogeBmyRho (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

/-- Verbatim `Parshin.SchemeSetting.tau` (line 247). -/
noncomputable def alpogeBmyTau {F : Type} [Field F] [NumberField F]
    (C : AlpogeBmySmoothCurve F) (l : HeightOneSpectrum (𝓞 F)) : ℝ :=
  sInf (insert (2 * C.genus - 2 : ℝ)
    {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (AlpogeBmyLocal l))) (i : C.X ⟶ 𝒳),
      AlpogeBmyIsModel C f i ∧
        r = alpogeBmyRho C.genus
          (∑ᶠ q : AlpogeBmyNode f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

/-- Verbatim `Parshin.SchemeSetting.nodeSum` (line 250). -/
noncomputable def alpogeBmyNodeSum {F : Type} [Field F] [NumberField F]
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ :=
  ∑ᶠ P : HeightOneSpectrum (𝓞 F),
    ∑ᶠ q : AlpogeBmyNode f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

/-- Verbatim `Parshin.SchemeSetting.ForCurves` (line 262). -/
def AlpogeBmyForCurves
    (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (_ : AlpogeBmySmoothCurve F) (C' : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
      (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (C : AlpogeBmySmoothCurve F) (C' : AlpogeBmySmoothCurve E) (p : C'.X ⟶ C.X)
    (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    AlpogeBmyIsBaseChange p → P C C' f i

/-- Verbatim `Parshin.SchemeSetting.RankEq` (line 268). -/
def AlpogeBmyRankEq : Prop :=
  AlpogeBmyForCurves fun {_ E} _ _ _ _ _ C C' _ f i =>
    AlpogeBmyIsModel C' f i → 2 ≤ C.genus →
      finrank (𝓞 E) (alpogeBmyGlobalSections C' f i 1) = C.genus ∧
      ∀ m ≥ 2, finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)

/-- Verbatim `Parshin.SchemeSetting.FibreIdentities` (line 271). -/
def AlpogeBmyFibreIdentities : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : AlpogeBmySmoothCurve E) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    AlpogeBmyIsModel C f i ↔
      IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧
      IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A))
        (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨
          AlpogeBmyIsNode (Limits.pullback.snd f o) y 0

/-- Verbatim `Parshin.SchemeSetting.BoundsWith` (line 277). -/
def AlpogeBmyBoundsWith (g d : ℕ) (ε A : ℝ) : Prop :=
  AlpogeBmyForCurves fun {F E} _ _ _ _ _ C C' _ f i =>
    finrank ℚ F ≤ d → C.genus = g → AlpogeBmyIsStable C' f i →
      ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → alpogeBmyGlobalSections C' f i 1)
        (ξ₂ : Fin n₂ → alpogeBmyGlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
        (N : HeightOneSpectrum (𝓞 F) → ℝ),
        AlpogeBmyIsFrame C' f i 1 ξ₁ s₁ t₁ →
        AlpogeBmyIsFrame C' f i 2 ξ₂ s₂ t₂ →
        κ = alpogeBmyDetDegree C' 2 ξ₂ s₂ t₂ / finrank F E -
            alpogeBmyDetDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
        δ = alpogeBmyNodeSum f / finrank F E →
        Δ = Real.log |(discr F : ℝ)| →
        (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
        {l | alpogeBmyNu C l ≠ 0}.Finite ∧
        κ ≤ (2 * g - 2 + ε) * Δ +
            (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat * N l + A ∧
        δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : alpogeBmyNu C l ≠ 0), N l) + A ∧
        κ ≤ (2 * g - 2 + ε) * Δ +
            ∑ᶠ (l) (_ : alpogeBmyNu C l ≠ 0), (alpogeBmyTau C l + ε) * N l + A ∧
        δ ≤ (4 * g + 2 + ε) * Δ +
            ∑ᶠ (l) (_ : alpogeBmyNu C l ≠ 0),
              ((2 * g + 1) / (g - 1) * alpogeBmyTau C l + ε) * N l + A

/-- Verbatim `Parshin.SchemeSetting.GlobalModel` (line 299). -/
def AlpogeBmyGlobalModel : Prop :=
  ∃ (C : AlpogeBmySmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
    2 ≤ C.genus ∧ AlpogeBmyIsStable C f i

/-- Verbatim `Parshin.SchemeSetting.ComputableBounds` (line 310). -/
def AlpogeBmyComputableBounds : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧
    ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
      AlpogeBmyBoundsWith g d ε (A (g, d, n))

/-- Verbatim `BogomolovMiyaokaYau.Statement` (line 318). -/
def AlpogeBmyStatement : Prop :=
  AlpogeBmyComputableBounds ∧
  AlpogeBmySectionIdentities ∧
  AlpogeBmyDegreeIdentities ∧
  AlpogeBmyNodeIdentities ∧
  AlpogeBmyRankEq ∧
  AlpogeBmyFibreIdentities ∧
  AlpogeBmyGlobalModel

/-! ## 2. Unconditional nodal thickness positivity & unit exclusion (`NodeIdentities`) -/

/-- **Base-Ideal Membership of Nodal Parameters**:
if `AlpogeBmyIsNode f y b` holds at `y : 𝒳` over `Spec (.of A)`, then `b ∈ (f y).asIdeal`. -/
theorem alpogeBmyIsNode_mem_base_ideal {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A)
    (hnode : AlpogeBmyIsNode f y b) :
    b ∈ (f y).asIdeal := by
  rcases hnode with ⟨Y, u, v, z, _, _, hcomm, huz, hvars⟩
  have hrel : algebraMap A (AlpogeNodeRing b) b =
      Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)) *
        Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)) := by
    change Ideal.Quotient.mk _ (MvPolynomial.C b) =
      Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
    rw [Ideal.Quotient.eq]
    have hneg : MvPolynomial.C b - MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
        -(MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) - MvPolynomial.C b) := by ring
    rw [hneg]
    apply Submodule.neg_mem
    exact Ideal.subset_span (Set.mem_singleton _)
  have hb_vz : algebraMap A (AlpogeNodeRing b) b ∈ (v z).asIdeal := by
    rw [hrel]
    exact (v z).asIdeal.mul_mem_right _ (hvars 0)
  have hfy : f y = (Spec.map (CommRingCat.ofHom (algebraMap A (AlpogeNodeRing b)))) (v z) := by
    rw [← huz, ← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  rw [hfy]
  exact hb_vz

/-- **Unconditional Unit Exclusion for `AlpogeBmyIsNode`**:
no unit `b` of `A` (in particular `b = 1`) can satisfy `AlpogeBmyIsNode f y b`. -/
theorem not_alpogeBmyIsNode_of_isUnit {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) {b : A} (hb : IsUnit b) :
    ¬ AlpogeBmyIsNode f y b := by
  intro hnode
  have hmem : b ∈ (f y).asIdeal := alpogeBmyIsNode_mem_base_ideal f y b hnode
  have htop : (f y).asIdeal = ⊤ := (Ideal.eq_top_of_isUnit_mem (f y).asIdeal hmem hb)
  exact (f y).2.ne_top htop

/-- **Unconditional Positivity of Nodal Thickness (`IsThick → 0 < m`)**:
over **every** commutative ring `A`, scheme morphism `f : 𝒳 ⟶ Spec (.of A)`, ideal `P : Ideal A`,
and point `y : 𝒳`, `AlpogeBmyIsThick f P y m` unconditionally implies `0 < m` (and refutes
`m = 0`), settling the `0 < m` conjunct of `BogomolovMiyaokaYau.NodeIdentities`. -/
theorem alpogeBmyIsThick_pos {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A) (y : 𝒳) {m : ℕ}
    (hthick : AlpogeBmyIsThick f P y m) :
    0 < m := by
  rcases hthick with ⟨π, _, _, hnode⟩
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  rw [hm0, pow_zero] at hnode
  exact not_alpogeBmyIsNode_of_isUnit f y isUnit_one hnode

/-- Simplified `NodeIdentities` omitting the redundant `0 < m` conjunct. -/
def AlpogeBmyNodeIdentitiesReduced : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : AlpogeBmySmoothCurve E) (𝒳 : Scheme.{0})
    (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    AlpogeBmyIsModel C f i →
      (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔
          ∃ m, AlpogeBmyIsThick f (f y).asIdeal y m) ∧
        ∀ m, AlpogeBmyIsThick f (f y).asIdeal y m →
          (∀ m', AlpogeBmyIsThick f (f y).asIdeal y m' → m' = m) ∧
            ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → AlpogeBmyIsNode f y (π ^ m)) ∧
      Finite (Σ P : PrimeSpectrum A, AlpogeBmyNode f P.asIdeal)

/-- Non-weakening equivalence `AlpogeBmyNodeIdentities ↔ AlpogeBmyNodeIdentitiesReduced`. -/
theorem alpogeBmyNodeIdentities_iff_without_pos :
    AlpogeBmyNodeIdentities ↔ AlpogeBmyNodeIdentitiesReduced := by
  constructor
  · intro h E A _ _ _ _ _ _ C 𝒳 f i hModel
    obtain ⟨h1, h2⟩ := h E A C 𝒳 f i hModel
    exact ⟨fun y => ⟨(h1 y).1, fun m hm => ((h1 y).2 m hm).2⟩, h2⟩
  · intro h E A _ _ _ _ _ _ C 𝒳 f i hModel
    obtain ⟨h1, h2⟩ := h E A C 𝒳 f i hModel
    exact ⟨fun y => ⟨(h1 y).1, fun m hm => ⟨alpogeBmyIsThick_pos f (f y).asIdeal y hm,
      (h1 y).2 m hm⟩⟩, h2⟩

/-! ## 3. Unconditional settlement of Clause 2 of `SectionIdentities` & 5-to-4 reduction -/

private theorem alpogeBmyRestrict_baseScalar {E : Type} [Field E] [NumberField E]
    (C : AlpogeBmySmoothCurve E) {𝒳 : Scheme.{0}}
    (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳)
    (hfibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 E) E))))
    (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) (r : 𝓞 E) :
    ∃ sU : Γ(𝒳, U),
      alpogeBmyRestrict C i U h sU = algebraMap E C.field (algebraMap (𝓞 E) E r) := by
  let baseHom : CommRingCat.of (𝓞 E) ⟶ Γ(𝒳, U) :=
    (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ f.appTop ≫ 𝒳.presheaf.map (homOfLE le_top).op
  refine ⟨baseHom.hom r, ?_⟩
  let φ : CommRingCat.of (𝓞 E) ⟶ CommRingCat.of E :=
    CommRingCat.ofHom (algebraMap (𝓞 E) E)
  have hspec_nat : (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ (Spec.map φ).appTop =
      φ ≫ (Scheme.ΓSpecIso (.of E)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Scheme.ΓSpecIso_naturality φ,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hnat : 𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ i.app U =
      i.appTop ≫ C.X.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op :=
    i.naturality (homOfLE (le_top : U ≤ ⊤)).op
  have hgerm :
      C.X.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op ≫
        C.X.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C.X) h =
      C.X.presheaf.germ ⊤ (genericPoint C.X) trivial :=
    TopCat.Presheaf.germ_res C.X.presheaf (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤))
      (genericPoint C.X) h
  have hcat :
      baseHom ≫ i.app U ≫ C.X.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C.X) h =
        φ ≫ (Scheme.ΓSpecIso (.of E)).inv ≫ C.hom.appTop ≫
          C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
    dsimp [baseHom]
    calc (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ f.appTop ≫
            𝒳.presheaf.map (homOfLE le_top).op ≫
            i.app U ≫ C.X.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C.X) h
        = (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ f.appTop ≫
            (𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ i.app U) ≫
            C.X.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C.X) h := by
              simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ (f.appTop ≫ i.appTop) ≫
            (C.X.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op ≫
              C.X.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C.X) h) := by
              rw [hnat]
              simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ (i ≫ f).appTop ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
              rw [← Scheme.Hom.comp_appTop, hgerm]
      _ = (Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ (C.hom ≫ Spec.map φ).appTop ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
              rw [hfibre.w]
      _ = ((Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ (Spec.map φ).appTop) ≫
            C.hom.appTop ≫ C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
              rw [Scheme.Hom.comp_appTop]
              simp only [Category.assoc]
      _ = φ ≫ (Scheme.ΓSpecIso (.of E)).inv ≫ C.hom.appTop ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
              rw [hspec_nat]
              simp only [Category.assoc]
  change (baseHom ≫ i.app U ≫ C.X.presheaf.germ (i ⁻¹ᵁ U) (genericPoint C.X) h).hom r =
    alpogeBmyConstants C.hom (algebraMap (𝓞 E) E r)
  rw [hcat]
  rfl

/-- **Unconditional Settlement of Clause 2 of `BogomolovMiyaokaYau.SectionIdentities`**:
for **every** number field `E`, smooth curve `C : AlpogeBmySmoothCurve E`, integral model
`AlpogeBmyIsModel C f i`, and pluricanonical weight `m : ℕ` (`m = 0` included), membership in
`alpogeBmyGlobalSections C f i m` is unconditionally equivalent to having a single section
representative `restrict C i U h a • power E m ϑ` on every generator chart `(U, h, ϑ)`. -/
theorem alpogeBmyGlobalSections_mem_iff_forall_isGenerator
    {E : Type} [Field E] [NumberField E] (C : AlpogeBmySmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)
    (hModel : AlpogeBmyIsModel C f i) (ω : ⨂[C.field]^m Ω[C.field⁄E]) :
    ω ∈ alpogeBmyGlobalSections C f i m ↔
      ∀ U h ϑ, AlpogeBmyIsGenerator C f i U h ϑ →
        ∃ a, ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ := by
  unfold alpogeBmyGlobalSections
  simp only [Submodule.mem_iInf]
  refine ⟨fun hmem U h ϑ hGen => ?_, fun hrep U h ϑ hGen => ?_⟩
  · have hspan := hmem U h ϑ hGen
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, zero_smul]
    · rintro _ _ _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
      refine ⟨a₁ + a₂, ?_⟩
      rw [map_add, add_smul]
    · rintro r _ _ ⟨a, rfl⟩
      obtain ⟨sU, hsU⟩ := alpogeBmyRestrict_baseScalar C f i hModel.fibre U h r
      refine ⟨sU * a, ?_⟩
      rw [map_mul, hsU]
      have h1 : (r : 𝓞 E) • (alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ) =
          (algebraMap (𝓞 E) E r) • (alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ) := rfl
      rw [h1, ← IsScalarTower.algebraMap_smul C.field (algebraMap (𝓞 E) E r), smul_smul]
  · obtain ⟨a, ha⟩ := hrep U h ϑ hGen
    exact Submodule.subset_span ⟨a, ha.symm⟩

/-- **Forward Local-Witness Deduction (Clause 1 + `IsModel` → Forward Clause 3)**:
under Clause 1 of `SectionIdentities` and `AlpogeBmyIsModel C f i`, every
`ω ∈ alpogeBmyGlobalSections C f i m` admits a local generator witness around every point `y : 𝒳`. -/
theorem alpogeBmyGlobalSections_local_witness_of_chart_uniqueness
    {E : Type} [Field E] [NumberField E] (C : AlpogeBmySmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)
    (hModel : AlpogeBmyIsModel C f i)
    (hClause1 : ∀ U δ, AlpogeBmyIsChart f U δ → U ≠ ⊥ →
      ∃ h, Function.Injective (alpogeBmyRestrict C i U h) ∧
        ∃! ϑ : Ω[C.field⁄E],
          ∀ a, D E C.field (alpogeBmyRestrict C i U h a) =
            alpogeBmyRestrict C i U h (δ a) • ϑ)
    {ω : ⨂[C.field]^m Ω[C.field⁄E]} (hω : ω ∈ alpogeBmyGlobalSections C f i m)
    (y : 𝒳) :
    ∃ U h ϑ a, y ∈ U ∧ AlpogeBmyIsGenerator C f i U h ϑ ∧
      ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ := by
  obtain ⟨U, δ, hyU, hChart⟩ := hModel.nodes y
  have hUne : U ≠ ⊥ := by
    intro hbot
    rw [hbot] at hyU
    exact hyU
  obtain ⟨h, _, ϑ, hϑ, _⟩ := hClause1 U δ hChart hUne
  have hGen : AlpogeBmyIsGenerator C f i U h ϑ := ⟨δ, hChart, hϑ⟩
  obtain ⟨a, ha⟩ :=
    (alpogeBmyGlobalSections_mem_iff_forall_isGenerator C f i m hModel ω).mp hω U h ϑ hGen
  exact ⟨U, h, ϑ, a, hyU, hGen, ha⟩

/-- Reduced 4-clause `SectionIdentities` (eliminating Clause 2 and the forward implication of
Clause 3). -/
def AlpogeBmySectionIdentitiesReduced : Prop :=
  AlpogeBmyForModels fun {E} _ _ C {𝒳} f i m =>
    (∀ U δ, AlpogeBmyIsChart f U δ → U ≠ ⊥ →
      ∃ h, Function.Injective (alpogeBmyRestrict C i U h) ∧
        ∃! ϑ : Ω[C.field⁄E],
          ∀ a, D E C.field (alpogeBmyRestrict C i U h a) =
            alpogeBmyRestrict C i U h (δ a) • ϑ) ∧
    (∀ ω, (∀ y : 𝒳, ∃ U h ϑ a,
        y ∈ U ∧ AlpogeBmyIsGenerator C f i U h ϑ ∧
          ω = alpogeBmyRestrict C i U h a • alpogeBmyPower E m ϑ) →
      ω ∈ alpogeBmyGlobalSections C f i m) ∧
    Module.Finite (𝓞 E) (alpogeBmyGlobalSections C f i m) ∧
    Submodule.span E (alpogeBmyGlobalSections C f i m : Set _) = C.pluriforms ∅ m

/-- Non-weakening 5-to-4 equivalence `AlpogeBmySectionIdentities ↔ AlpogeBmySectionIdentitiesReduced`. -/
theorem alpogeBmySectionIdentities_iff_four_clauses :
    AlpogeBmySectionIdentities ↔ AlpogeBmySectionIdentitiesReduced := by
  constructor
  · intro h E _ _ C 𝒳 f i m hModel hm
    obtain ⟨hc1, _, hc3, hc4, hc5⟩ := h E C 𝒳 f i m hModel hm
    exact ⟨hc1, fun ω hloc => (hc3 ω).mpr hloc, hc4, hc5⟩
  · intro h E _ _ C 𝒳 f i m hModel hm
    obtain ⟨hc1, hc3_rev, hc4, hc5⟩ := h E C 𝒳 f i m hModel hm
    refine ⟨hc1, alpogeBmyGlobalSections_mem_iff_forall_isGenerator C f i m hModel,
      fun ω => ⟨alpogeBmyGlobalSections_local_witness_of_chart_uniqueness C f i m hModel hc1,
        hc3_rev ω⟩, hc4, hc5⟩

/-! ## 4. Tensor-power persistence & conditional positive-rank persistence of `GlobalSections` -/

/-- Over any field extension `K / E`, a non-zero `1`-form `ω ∈ Ω[K⁄E]` has non-zero `m`-th tensor
power `alpogeBmyPower E m ω ≠ 0` in `⨂[K]^m Ω[K⁄E]` for every `m : ℕ`. -/
theorem alpogeBmyPower_ne_zero {E K : Type} [Field E] [Field K] [Algebra E K]
    (m : ℕ) {ω : Ω[K⁄E]} (hω : ω ≠ 0) :
    alpogeBmyPower E m ω ≠ 0 := by
  let b := Module.Basis.ofVectorSpace K Ω[K⁄E]
  have hex : ∃ idx, b.repr ω idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hω (b.repr.injective (by
      rw [map_zero]
      ext idx
      exact hall idx))
  obtain ⟨idx₀, hidx₀⟩ := hex
  let φ : Ω[K⁄E] →ₗ[K] K := (b.repr ω idx₀)⁻¹ • b.coord idx₀
  have hφω : φ ω = 1 := by
    dsimp [φ]
    change (b.repr ω idx₀)⁻¹ * b.repr ω idx₀ = 1
    exact inv_mul_cancel₀ hidx₀
  let mult : MultilinearMap K (fun _ : Fin m => Ω[K⁄E]) K :=
    { toFun := fun v => ∏ j : Fin m, φ (v j)
      map_update_add' := fun v j x y => by
        classical
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, map_add, add_mul]
        congr 1 <;> refine congrArg (_ * ·) (Finset.prod_congr rfl fun l hl => ?_) <;>
          simp [Finset.ne_of_mem_erase hl]
      map_update_smul' := fun v j c x => by
        classical
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, map_smul, smul_eq_mul, mul_assoc]
        refine congrArg (c * ·) (congrArg (φ x * ·) (Finset.prod_congr rfl fun l hl => ?_))
        simp [Finset.ne_of_mem_erase hl] }
  let Φ : (⨂[K]^m Ω[K⁄E]) →ₗ[K] K := PiTensorProduct.lift mult
  have hΦ_pow : Φ (alpogeBmyPower E m ω) = 1 := by
    dsimp [Φ, alpogeBmyPower]
    rw [PiTensorProduct.lift.tprod]
    change (∏ _ : Fin m, φ ω) = 1
    simp [hφω]
  intro hpow0
  rw [hpow0, map_zero] at hΦ_pow
  exact zero_ne_one hΦ_pow

/-- **Tensor-Power Persistence of Integral Global Pluriforms**:
for any integral nodal model `AlpogeBmyIsModel C' f i`, any `ω ∈ alpogeBmyGlobalSections C' f i 1`,
and any weight `m : ℕ`, the `m`-th tensor power of the underlying `1`-form
`ω₀ := (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) ω.1` lies in
`alpogeBmyGlobalSections C' f i m`. -/
theorem alpogeBmyGlobalSections_power_mem
    {E : Type} [Field E] [NumberField E] (C' : AlpogeBmySmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳)
    (hModel : AlpogeBmyIsModel C' f i)
    (ω : alpogeBmyGlobalSections C' f i 1) (m : ℕ) :
    alpogeBmyPower E m
      ((PiTensorProduct.subsingletonEquiv (0 : Fin 1) :
          (⨂[C'.field]^1 Ω[C'.field⁄E]) ≃ₗ[C'.field] Ω[C'.field⁄E]) ω.1) ∈
      alpogeBmyGlobalSections C' f i m := by
  let e₁ : (⨂[C'.field]^1 Ω[C'.field⁄E]) ≃ₗ[C'.field] Ω[C'.field⁄E] :=
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  rw [alpogeBmyGlobalSections_mem_iff_forall_isGenerator C' f i m hModel]
  intro U h ϑ hGen
  obtain ⟨a, ha⟩ :=
    (alpogeBmyGlobalSections_mem_iff_forall_isGenerator C' f i 1 hModel ω.1).mp ω.2 U h ϑ hGen
  have he₁_pow : e₁ (alpogeBmyPower E 1 ϑ) = ϑ := by
    dsimp [e₁, alpogeBmyPower]
    exact PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ => ϑ)
  have hω₀ : e₁ ω.1 = alpogeBmyRestrict C' i U h a • ϑ := by
    rw [ha, map_smul, he₁_pow]
  refine ⟨a ^ m, ?_⟩
  rw [hω₀, map_pow]
  unfold alpogeBmyPower
  simpa using
    (PiTensorProduct.tprod C'.field (s := fun _ : Fin m => Ω[C'.field⁄E])).map_smul_univ
      (fun _ => alpogeBmyRestrict C' i U h a) (fun _ => ϑ)

/-- **Conditional Positive-Rank Persistence of `GlobalSections` at Unit Weight-One Rank**:
whenever an integral nodal model `AlpogeBmyIsModel C' f i` satisfies the hypotheses
`finrank (𝓞 E) (GlobalSections C' f i 1) = 1` and `Module.Finite (𝓞 E) (GlobalSections C' f i m)`,
every weight `m : ℕ` satisfies `1 ≤ finrank (𝓞 E) (GlobalSections C' f i m)` (and thus
`finrank (𝓞 E) (GlobalSections C' f i m) ≠ (2 * m - 1) * (1 - 1)` for `m ≥ 2`). Because `C'.genus`
in `AlpogeBmySmoothCurve` is defined separately from `GlobalSections`, this theorem establishes
conditional positive-rank persistence under unit weight-one rank and module finiteness rather than
an unconditional genus-one counterexample to `AlpogeBmyRankEq`. -/
theorem genus_one_obstruction_to_bmyRankEq
    {E : Type} [Field E] [NumberField E] (C' : AlpogeBmySmoothCurve E)
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳)
    (hModel : AlpogeBmyIsModel C' f i)
    (hRk1 : finrank (𝓞 E) (alpogeBmyGlobalSections C' f i 1) = 1)
    (m : ℕ) [Module.Finite (𝓞 E) (alpogeBmyGlobalSections C' f i m)] :
    1 ≤ finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m) ∧
      (2 ≤ m → finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m) ≠ (2 * m - 1) * (1 - 1)) := by
  have hCard1 : Module.rank (𝓞 E) (alpogeBmyGlobalSections C' f i 1) = 1 :=
    rank_eq_one_iff_finrank_eq_one.mpr hRk1
  have hPos1 : 0 < Module.rank (𝓞 E) (alpogeBmyGlobalSections C' f i 1) := by
    rw [hCard1]
    exact zero_lt_one
  have hTorsFree1 : Module.IsTorsionFree (𝓞 E) (alpogeBmyGlobalSections C' f i 1) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      apply Subtype.ext
      have hval : (r • x.1) = 0 := congrArg Subtype.val hrx
      have hE : (algebraMap (𝓞 E) E r) • x.1 = 0 := hval
      have hEnz : algebraMap (𝓞 E) E r ≠ 0 :=
        fun h0 => hr (IsFractionRing.injective (𝓞 E) E (by simpa using h0))
      rw [← IsScalarTower.algebraMap_smul C'.field (algebraMap (𝓞 E) E r) x.1] at hE
      have hK_nz : algebraMap E C'.field (algebraMap (𝓞 E) E r) ≠ 0 := by
        simpa using (algebraMap E C'.field).injective.ne hEnz
      exact (smul_eq_zero.mp hE).resolve_left hK_nz
  obtain ⟨ω, hω_ne⟩ := (@rank_pos_iff_exists_ne_zero (𝓞 E) _ _ _ _ _ hTorsFree1).mp hPos1
  let e₁ : (⨂[C'.field]^1 Ω[C'.field⁄E]) ≃ₗ[C'.field] Ω[C'.field⁄E] :=
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  have hω1_ne : ω.1 ≠ 0 := fun h0 => hω_ne (Subtype.ext h0)
  have hω₀_ne : e₁ ω.1 ≠ 0 := fun h0 => hω1_ne (e₁.injective (by simpa using h0))
  let η : alpogeBmyGlobalSections C' f i m :=
    ⟨alpogeBmyPower E m (e₁ ω.1), alpogeBmyGlobalSections_power_mem C' f i hModel ω m⟩
  have hη_ne : η.1 ≠ 0 := alpogeBmyPower_ne_zero m hω₀_ne
  let ι : (𝓞 E) →ₗ[𝓞 E] alpogeBmyGlobalSections C' f i m :=
    LinearMap.toSpanSingleton (𝓞 E) (alpogeBmyGlobalSections C' f i m) η
  have hι_inj : Function.Injective ι := by
    intro r₁ r₂ hr
    have hsub : (r₁ - r₂) • η.1 = 0 := by
      have := congrArg Subtype.val (sub_eq_zero.mpr hr)
      simpa [ι, sub_smul] using this
    by_contra hne
    have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hEnz : algebraMap (𝓞 E) E (r₁ - r₂) ≠ 0 :=
      fun h0 => hsub_ne (IsFractionRing.injective (𝓞 E) E (by simpa using h0))
    have hKnz : algebraMap E C'.field (algebraMap (𝓞 E) E (r₁ - r₂)) ≠ 0 := by
      simpa using (algebraMap E C'.field).injective.ne hEnz
    have hKsmul : (algebraMap E C'.field (algebraMap (𝓞 E) E (r₁ - r₂))) • η.1 = 0 := by
      rw [IsScalarTower.algebraMap_smul C'.field]
      exact hsub
    exact hη_ne ((smul_eq_zero.mp hKsmul).resolve_left hKnz)
  have hrank_le : Module.rank (𝓞 E) (𝓞 E) ≤
      Module.rank (𝓞 E) (alpogeBmyGlobalSections C' f i m) :=
    LinearMap.rank_le_of_injective ι hι_inj
  have hfin_lt : Module.rank (𝓞 E) (alpogeBmyGlobalSections C' f i m) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 (𝓞 E) (alpogeBmyGlobalSections C' f i m)
  have h1le : 1 ≤ finrank (𝓞 E) (alpogeBmyGlobalSections C' f i m) := by
    have hself : finrank (𝓞 E) (𝓞 E) = 1 := CommSemiring.finrank_self (𝓞 E)
    rw [← hself]
    exact finrank_le_finrank_of_rank_le_rank (by simpa using hrank_le) hfin_lt
  refine ⟨h1le, fun _ hzero => ?_⟩
  simp at hzero
  omega

/-! ## 5. Unconditional 5-to-3 collapse of `BoundsWith` & `ComputableBounds` and master reduction -/

/-- For `2 ≤ g` and `0 ≤ s`, `0 ≤ alpogeBmyRho g s`. -/
theorem alpogeBmyRho_nonneg {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ alpogeBmyRho g s := by
  unfold alpogeBmyRho
  split_ifs with hle
  · linarith
  · have hg1 : (1 : ℝ) ≤ (g : ℝ) - 1 := by
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    have hs_pos : 0 < 3 * s := by linarith
    have hdiv_le : ((g : ℝ) - 1) ^ 2 / (3 * s) ≤ (g : ℝ) - 1 := by
      rw [div_le_iff₀ hs_pos]
      nlinarith
    linarith

/-- Monotonicity of `alpogeBmyRho g` on `[0, ∞)` for `2 ≤ g`. -/
theorem alpogeBmyRho_mono_nonneg {g : ℕ} (hg : 2 ≤ g) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) :
    alpogeBmyRho g s₁ ≤ alpogeBmyRho g s₂ := by
  unfold alpogeBmyRho
  have hg_real : (2 : ℝ) ≤ g := by exact_mod_cast hg
  split_ifs with h1 h2 h2
  · linarith
  · have hs₂_pos : 0 < 3 * s₂ := by linarith
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hs₂_pos]
    have hsq : 0 ≤ (3 * s₂ - ((g : ℝ) - 1)) ^ 2 := sq_nonneg _
    nlinarith
  · exfalso
    linarith
  · have hs₁_pos : 0 < 3 * s₁ := by linarith
    have hs₂_pos : 0 < 3 * s₂ := by linarith
    have hdiv : ((g : ℝ) - 1) ^ 2 / (3 * s₂) ≤ ((g : ℝ) - 1) ^ 2 / (3 * s₁) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs₁_pos (by linarith)
    linarith

/-- Upper envelope `alpogeBmyRho g s ≤ min (2 * g - 2) (3 * s)` for `2 ≤ g` and `0 ≤ s`. -/
theorem alpogeBmyRho_le_min {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (_hs : 0 ≤ s) :
    alpogeBmyRho g s ≤ 2 * (g : ℝ) - 2 ∧ alpogeBmyRho g s ≤ 3 * s := by
  unfold alpogeBmyRho
  have hg_real : (2 : ℝ) ≤ g := by exact_mod_cast hg
  split_ifs with hle
  · exact ⟨by linarith, le_rfl⟩
  · have hs_pos : 0 < 3 * s := by linarith
    have hdiv_nonneg : 0 ≤ ((g : ℝ) - 1) ^ 2 / (3 * s) :=
      div_nonneg (sq_nonneg _) (le_of_lt hs_pos)
    refine ⟨by linarith, ?_⟩
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs_pos]
    have hsq : 0 ≤ (3 * s - ((g : ℝ) - 1)) ^ 2 := sq_nonneg _
    nlinarith

/-- Unconditional lower and upper bounds `0 ≤ alpogeBmyTau C l ≤ 2 * C.genus - 2` for `2 ≤ C.genus`
(requiring neither `NodeIdentities` nor existence of a local model). -/
theorem alpogeBmyTau_bounds {F : Type} [Field F] [NumberField F]
    (C : AlpogeBmySmoothCurve F) (l : HeightOneSpectrum (𝓞 F)) (hg : 2 ≤ C.genus) :
    0 ≤ alpogeBmyTau C l ∧ alpogeBmyTau C l ≤ 2 * (C.genus : ℝ) - 2 := by
  unfold alpogeBmyTau
  let S : Set ℝ := insert (2 * (C.genus : ℝ) - 2)
    {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (AlpogeBmyLocal l))) (i : C.X ⟶ 𝒳),
      AlpogeBmyIsModel C f i ∧
        r = alpogeBmyRho C.genus
          (∑ᶠ q : AlpogeBmyNode f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))}
  have hne : S.Nonempty := Set.insert_nonempty _ _
  have hbdd_zero : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro r (rfl | ⟨𝒳, f, i, _, rfl⟩)
    · have : (2 : ℝ) ≤ C.genus := by exact_mod_cast hg
      linarith
    · exact alpogeBmyRho_nonneg hg
        (finsum_nonneg fun q => div_nonneg zero_le_one (Nat.cast_nonneg q.1.2))
  exact ⟨le_csInf hne hbdd_zero, csInf_le ⟨0, hbdd_zero⟩ (Set.mem_insert _ _)⟩

/-- **Unconditional Scheme-Level Comparison `alpogeBmyTau C l ≤ min(2g - 2, 3 nu C l)`**:
for every `C : AlpogeBmySmoothCurve F` with `2 ≤ C.genus` and every prime `l` with
`alpogeBmyNu C l ≠ 0`, `1 ≤ (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat` and
`alpogeBmyTau C l ≤ ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat : ℝ)`. -/
theorem alpogeBmyTau_le_min_toNat_of_nu_ne_zero {F : Type} [Field F] [NumberField F]
    (C : AlpogeBmySmoothCurve F) (l : HeightOneSpectrum (𝓞 F))
    (hg : 2 ≤ C.genus) (hnu_ne : alpogeBmyNu C l ≠ 0) :
    1 ≤ (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat ∧
      alpogeBmyTau C l ≤
        ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat : ℝ) := by
  cases hnu : alpogeBmyNu C l with
  | top =>
      have htop_min : min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * (⊤ : ℕ∞)) =
          ((2 * C.genus - 2 : ℕ) : ℕ∞) := min_eq_left le_top
      rw [htop_min, ENat.toNat_natCast]
      refine ⟨by omega, ?_⟩
      have hcast : ((2 * C.genus - 2 : ℕ) : ℝ) = 2 * (C.genus : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast]
      exact (alpogeBmyTau_bounds C l hg).2
  | coe k =>
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact (hnu_ne hnu).elim
        · exact hpos
      have hcoe_min : min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * (k : ℕ∞)) =
          ((min (2 * C.genus - 2) (3 * k) : ℕ) : ℕ∞) := by
        change min ((2 * C.genus - 2 : ℕ) : ℕ∞) ((3 * k : ℕ) : ℕ∞) = _
        rcases le_total (2 * C.genus - 2) (3 * k) with hle | hle
        · rw [min_eq_left hle, min_eq_left (by exact_mod_cast hle)]
        · rw [min_eq_right hle, min_eq_right (by exact_mod_cast hle)]
      rw [hcoe_min, ENat.toNat_natCast]
      refine ⟨by omega, ?_⟩
      have hex_model : ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (AlpogeBmyLocal l)))
          (i : C.X ⟶ 𝒳), AlpogeBmyIsModel C f i ∧
          ENat.card (AlpogeBmyNode f (IsLocalRing.maximalIdeal _)) = (k : ℕ∞) := by
        let T : Set ℕ∞ :=
          {c | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (AlpogeBmyLocal l))) (i : C.X ⟶ 𝒳),
            AlpogeBmyIsModel C f i ∧
              c = ENat.card (AlpogeBmyNode f (IsLocalRing.maximalIdeal _))}
        have hnu_eq_sInf : alpogeBmyNu C l = sInf T := by
          unfold alpogeBmyNu
          apply le_antisymm
          · refine le_csInf ?_ ?_
            · by_contra hempty
              rw [Set.not_nonempty_iff_eq_empty] at hempty
              have htop : alpogeBmyNu C l = ⊤ := by
                unfold alpogeBmyNu
                refine eq_top_iff.mpr (le_iInf fun 𝒳 => le_iInf fun f => le_iInf fun i =>
                  le_iInf fun hM => False.elim ?_)
                have hmem : ENat.card (AlpogeBmyNode f (IsLocalRing.maximalIdeal _)) ∈ T :=
                  ⟨𝒳, f, i, hM, rfl⟩
                rw [hempty] at hmem
                exact hmem
              rw [hnu] at htop
              exact ENat.natCast_ne_top k htop
            · rintro _ ⟨𝒳, f, i, hM, rfl⟩
              exact iInf_le_of_le 𝒳 (iInf_le_of_le f (iInf_le_of_le i (iInf_le _ hM)))
          · refine le_iInf fun 𝒳 => le_iInf fun f => le_iInf fun i => le_iInf fun hM =>
              csInf_le (OrderBot.bddBelow T) ⟨𝒳, f, i, hM, rfl⟩
        have hT_ne : T.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, sInf_empty] at hnu_eq_sInf
          rw [hnu] at hnu_eq_sInf
          exact ENat.natCast_ne_top k hnu_eq_sInf
        have hmem : sInf T ∈ T := csInf_mem hT_ne
        rw [← hnu_eq_sInf, hnu] at hmem
        rcases hmem with ⟨𝒳, f, i, hM, hcard⟩
        exact ⟨𝒳, f, i, hM, hcard.symm⟩
      obtain ⟨𝒳, f, i, hM, hcard⟩ := hex_model
      have : Finite (AlpogeBmyNode f (IsLocalRing.maximalIdeal _)) :=
        ENat.card_lt_top.mp (by rw [hcard]; exact ENat.natCast_lt_top k)
      cases nonempty_fintype (AlpogeBmyNode f (IsLocalRing.maximalIdeal _))
      have hcard_eq : Fintype.card (AlpogeBmyNode f (IsLocalRing.maximalIdeal _)) = k := by
        rw [ENat.card_eq_coe_fintype_card] at hcard
        exact Nat.cast_injective hcard
      let s_val : ℝ :=
        ∑ᶠ q : AlpogeBmyNode f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ))
      have hs_nonneg : 0 ≤ s_val :=
        finsum_nonneg fun q => div_nonneg zero_le_one (Nat.cast_nonneg q.1.2)
      have hs_le_k : s_val ≤ (k : ℝ) := by
        dsimp [s_val]
        rw [finsum_eq_sum_of_fintype]
        calc (∑ q : AlpogeBmyNode f (IsLocalRing.maximalIdeal _), (1 / (q.1.2 : ℝ)))
            ≤ ∑ _ : AlpogeBmyNode f (IsLocalRing.maximalIdeal _), (1 : ℝ) := by
              refine Finset.sum_le_sum fun q _ => ?_
              rcases Nat.eq_zero_or_pos q.1.2 with hz | hpos
              · rw [hz]
                norm_num
              · have h1 : (1 : ℝ) ≤ (q.1.2 : ℝ) := by exact_mod_cast hpos
                exact div_le_one_of_le₀ h1 (Nat.cast_nonneg q.1.2)
          _ = (k : ℝ) := by simp [hcard_eq]
      have htau_le_rho : alpogeBmyTau C l ≤ alpogeBmyRho C.genus s_val := by
        unfold alpogeBmyTau
        refine csInf_le ⟨0, ?_⟩ (Set.mem_insert_of_mem _ ⟨𝒳, f, i, hM, rfl⟩)
        rintro r (rfl | ⟨𝒳', f', i', _, rfl⟩)
        · have : (2 : ℝ) ≤ C.genus := by exact_mod_cast hg
          linarith
        · exact alpogeBmyRho_nonneg hg
            (finsum_nonneg fun q => div_nonneg zero_le_one (Nat.cast_nonneg q.1.2))
      have hrho_le_k : alpogeBmyRho C.genus s_val ≤ alpogeBmyRho C.genus (k : ℝ) :=
        alpogeBmyRho_mono_nonneg hg hs_nonneg hs_le_k
      obtain ⟨hle2g, hle3k⟩ := alpogeBmyRho_le_min hg (Nat.cast_nonneg k)
      rw [Nat.cast_min]
      refine le_min ?_ ?_
      · have hcast : ((2 * C.genus - 2 : ℕ) : ℝ) = 2 * (C.genus : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast]
        linarith
      · push_cast
        linarith

/-- For every number field `F`, `0 ≤ Real.log |(NumberField.discr F : ℝ)|`. -/
theorem numberField_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs hne
  have hcast : (|(NumberField.discr F : ℝ)|) = ((|NumberField.discr F| : ℤ) : ℝ) := by
    rw [Int.cast_abs]
  rw [hcast]
  exact_mod_cast h1

/-- Reduced 3-clause Zhang–Miyaoka–Yau `tau`-version of `BogomolovMiyaokaYau.BoundsWith`
(omitting the two classical Parshin `nu`-clauses). -/
def AlpogeBmyBoundsTauOnly (g d : ℕ) (ε A : ℝ) : Prop :=
  AlpogeBmyForCurves fun {F E} _ _ _ _ _ C C' _ f i =>
    finrank ℚ F ≤ d → C.genus = g → AlpogeBmyIsStable C' f i →
      ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → alpogeBmyGlobalSections C' f i 1)
        (ξ₂ : Fin n₂ → alpogeBmyGlobalSections C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
        (N : HeightOneSpectrum (𝓞 F) → ℝ),
        AlpogeBmyIsFrame C' f i 1 ξ₁ s₁ t₁ →
        AlpogeBmyIsFrame C' f i 2 ξ₂ s₂ t₂ →
        κ = alpogeBmyDetDegree C' 2 ξ₂ s₂ t₂ / finrank F E -
            alpogeBmyDetDegree C' 2 ξ₁ s₁ t₁ / finrank F E →
        δ = alpogeBmyNodeSum f / finrank F E →
        Δ = Real.log |(discr F : ℝ)| →
        (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
        {l | alpogeBmyNu C l ≠ 0}.Finite ∧
        κ ≤ (2 * g - 2 + ε) * Δ +
            ∑ᶠ (l) (_ : alpogeBmyNu C l ≠ 0), (alpogeBmyTau C l + ε) * N l + A ∧
        δ ≤ (4 * g + 2 + ε) * Δ +
            ∑ᶠ (l) (_ : alpogeBmyNu C l ≠ 0),
              ((2 * g + 1) / (g - 1) * alpogeBmyTau C l + ε) * N l + A

/-- **Unconditional 5-to-3 Non-Weakening Collapse of `BogomolovMiyaokaYau.BoundsWith`**:
for every `2 ≤ g`, `d : ℕ`, `0 ≤ ε`, and `A : ℝ`, `AlpogeBmyBoundsWith g d ε A` is unconditionally
equivalent (`↔`) to the 3-clause `AlpogeBmyBoundsTauOnly g d ε A` (without assuming
`NodeIdentities`). -/
theorem alpogeBmyBoundsWith_iff_three_clauses {g d : ℕ} {ε A : ℝ}
    (hg : 2 ≤ g) (hε : 0 ≤ ε) :
    AlpogeBmyBoundsWith g d ε A ↔ AlpogeBmyBoundsTauOnly g d ε A := by
  constructor
  · intro h F E _ _ _ _ _ C C' p 𝒳 f i hBC hd hgen hSt n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
      hFr1 hFr2 hκ hδ hΔ hN
    obtain ⟨hFin, _, _, hκ_tau, hδ_tau⟩ :=
      h F E C C' p 𝒳 f i hBC hd hgen hSt n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
        hFr1 hFr2 hκ hδ hΔ hN
    exact ⟨hFin, hκ_tau, hδ_tau⟩
  · intro h F E _ _ _ _ _ C C' p 𝒳 f i hBC hd hgen hSt n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
      hFr1 hFr2 hκ hδ hΔ hN
    obtain ⟨hFin, hκ_tau, hδ_tau⟩ :=
      h F E C C' p 𝒳 f i hBC hd hgen hSt n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N
        hFr1 hFr2 hκ hδ hΔ hN
    classical
    have hgC : 2 ≤ C.genus := by omega
    have hN_nonneg : ∀ l : HeightOneSpectrum (𝓞 F), 0 ≤ N l := by
      intro l
      rw [hN l]
      refine Real.log_nonneg ?_
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp l.ne_bot)
    -- Compare the `κ` sum over `{l | nu C l ≠ 0}` against the full `finsum`:
    have hκ_nu :
        κ ≤ (2 * g - 2 + ε) * Δ +
            (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat * N l + A := by
      have hsum_le :
          (∑ᶠ (l : HeightOneSpectrum (𝓞 F)) (_ : alpogeBmyNu C l ≠ 0),
              (alpogeBmyTau C l + ε) * N l) ≤
            (1 + ε) * ∑ᶠ l : HeightOneSpectrum (𝓞 F),
              (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat * N l := by
        have hsuppL :
            (Function.support fun l : HeightOneSpectrum (𝓞 F) =>
              ∑ᶠ (_ : alpogeBmyNu C l ≠ 0), (alpogeBmyTau C l + ε) * N l).Finite := by
          refine hFin.subset fun l hl => ?_
          by_contra h0
          apply hl
          exact @finsum_of_isEmpty _ _ _ ⟨h0⟩ _
        have hsuppR :
            (Function.support fun l : HeightOneSpectrum (𝓞 F) =>
              ((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat : ℝ) * N l).Finite := by
          refine hFin.subset fun l hl => ?_
          by_contra h0
          change ¬ alpogeBmyNu C l ≠ 0 at h0
          rw [not_not] at h0
          apply hl
          dsimp
          rw [h0]
          simp
        rw [finsum_eq_sum _ hsuppL, finsum_eq_sum _ hsuppR]
        let U := hsuppL.toFinset ∪ hsuppR.toFinset
        rw [Finset.sum_subset (Finset.subset_union_left : hsuppL.toFinset ⊆ U)
              (fun x _ hx => by rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx; exact hx),
            Finset.sum_subset (Finset.subset_union_right : hsuppR.toFinset ⊆ U)
              (fun x _ hx => by rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx; exact hx),
            Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hnu0 : alpogeBmyNu C l = 0
        · have hlhs0 : (∑ᶠ (_ : alpogeBmyNu C l ≠ 0), (alpogeBmyTau C l + ε) * N l) = 0 :=
            @finsum_of_isEmpty _ _ _ ⟨fun hne => hne hnu0⟩ _
          rw [hlhs0, hnu0]
          simp
        · have hlhs_eq :
              (∑ᶠ (_ : alpogeBmyNu C l ≠ 0), (alpogeBmyTau C l + ε) * N l) =
                (alpogeBmyTau C l + ε) * N l :=
            @finsum_unique ℝ (alpogeBmyNu C l ≠ 0) _
              { default := hnu0, uniq := fun _ => Subsingleton.elim _ _ } _
          rw [hlhs_eq, ← mul_assoc]
          have hNl : 0 ≤ N l := hN_nonneg l
          obtain ⟨h1leM, htau_leM⟩ := alpogeBmyTau_le_min_toNat_of_nu_ne_zero C l hgC hnu0
          rw [← hgen]
          have h1leM_real : (1 : ℝ) ≤
              ((min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * alpogeBmyNu C l)).toNat : ℝ) := by
            exact_mod_cast h1leM
          refine mul_le_mul_of_nonneg_right ?_ hNl
          nlinarith
      linarith
    -- Compare the `δ` `tau`-bound against the classical `(4g + 2 + ε) * (Δ + ∑_{nu ≠ 0} N l) + A`:
    have hδ_nu :
        δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : alpogeBmyNu C l ≠ 0), N l) + A := by
      have hsum_le :
          (∑ᶠ (l : HeightOneSpectrum (𝓞 F)) (_ : alpogeBmyNu C l ≠ 0),
              ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * alpogeBmyTau C l + ε) * N l) ≤
            (4 * (g : ℝ) + 2 + ε) *
              ∑ᶠ (l : HeightOneSpectrum (𝓞 F)) (_ : alpogeBmyNu C l ≠ 0), N l := by
        have hsuppL :
            (Function.support fun l : HeightOneSpectrum (𝓞 F) =>
              ∑ᶠ (_ : alpogeBmyNu C l ≠ 0),
                ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * alpogeBmyTau C l + ε) * N l).Finite := by
          refine hFin.subset fun l hl => ?_
          by_contra h0
          apply hl
          exact @finsum_of_isEmpty _ _ _ ⟨h0⟩ _
        have hsuppR :
            (Function.support fun l : HeightOneSpectrum (𝓞 F) =>
              ∑ᶠ (_ : alpogeBmyNu C l ≠ 0), N l).Finite := by
          refine hFin.subset fun l hl => ?_
          by_contra h0
          apply hl
          exact @finsum_of_isEmpty _ _ _ ⟨h0⟩ _
        rw [finsum_eq_sum _ hsuppL, finsum_eq_sum _ hsuppR]
        let U := hsuppL.toFinset ∪ hsuppR.toFinset
        rw [Finset.sum_subset (Finset.subset_union_left : hsuppL.toFinset ⊆ U)
              (fun x _ hx => by rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx; exact hx),
            Finset.sum_subset (Finset.subset_union_right : hsuppR.toFinset ⊆ U)
              (fun x _ hx => by rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx; exact hx),
            Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hnu0 : alpogeBmyNu C l = 0
        · have hl0 : (∑ᶠ (_ : alpogeBmyNu C l ≠ 0),
              ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * alpogeBmyTau C l + ε) * N l) = 0 :=
            @finsum_of_isEmpty _ _ _ ⟨fun hne => hne hnu0⟩ _
          have hr0 : (∑ᶠ (_ : alpogeBmyNu C l ≠ 0), N l) = 0 :=
            @finsum_of_isEmpty _ _ _ ⟨fun hne => hne hnu0⟩ _
          rw [hl0, hr0, mul_zero]
        · have hlhs_eq :
              (∑ᶠ (_ : alpogeBmyNu C l ≠ 0),
                ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * alpogeBmyTau C l + ε) * N l) =
              ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * alpogeBmyTau C l + ε) * N l :=
            @finsum_unique ℝ (alpogeBmyNu C l ≠ 0) _
              { default := hnu0, uniq := fun _ => Subsingleton.elim _ _ } _
          have hrhs_eq : (∑ᶠ (_ : alpogeBmyNu C l ≠ 0), N l) = N l :=
            @finsum_unique ℝ (alpogeBmyNu C l ≠ 0) _
              { default := hnu0, uniq := fun _ => Subsingleton.elim _ _ } _
          rw [hlhs_eq, hrhs_eq]
          refine mul_le_mul_of_nonneg_right ?_ (hN_nonneg l)
          have htau_le : alpogeBmyTau C l ≤ 2 * (g : ℝ) - 2 := by
            rw [← hgen]
            exact (alpogeBmyTau_bounds C l hgC).2
          have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
            have : (2 : ℝ) ≤ g := by exact_mod_cast hg
            linarith
          have hg_num_nonneg : (0 : ℝ) ≤ (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) := by positivity
          calc (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * alpogeBmyTau C l + ε
              ≤ (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) * (2 * (g : ℝ) - 2) + ε := by
                nlinarith
            _ = 4 * (g : ℝ) + 2 + ε := by
                have h2g : 2 * (g : ℝ) - 2 = 2 * ((g : ℝ) - 1) := by ring
                rw [h2g, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt hg1_pos)]
                ring
      linarith
    exact ⟨hFin, hκ_nu, hδ_nu, hκ_tau, hδ_tau⟩

/-- Reduced `tau`-only `ComputableBounds`. -/
def AlpogeBmyComputableTauBounds : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧
    ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
      AlpogeBmyBoundsTauOnly g d ε (A (g, d, n))

/-- Non-weakening equivalence `AlpogeBmyComputableBounds ↔ AlpogeBmyComputableTauBounds`. -/
theorem alpogeBmyComputableBounds_iff_tauOnly :
    AlpogeBmyComputableBounds ↔ AlpogeBmyComputableTauBounds := by
  refine exists_congr fun A => and_congr_right fun _ =>
    forall_congr' fun g => forall_congr' fun d => forall_congr' fun n =>
      forall_congr' fun ε => imp_congr_right fun hg => imp_congr_right fun hε => ?_
  have hε_nonneg : 0 ≤ ε := le_trans (by positivity) hε
  exact alpogeBmyBoundsWith_iff_three_clauses hg hε_nonneg

/-- Reduced master form of `BogomolovMiyaokaYau.Statement` incorporating all three unconditional
simplifications (`ComputableTauBounds`, 4-clause `SectionIdentitiesReduced`, and
`NodeIdentitiesReduced`). -/
def AlpogeBmyStatementReduced : Prop :=
  AlpogeBmyComputableTauBounds ∧
  AlpogeBmySectionIdentitiesReduced ∧
  AlpogeBmyDegreeIdentities ∧
  AlpogeBmyNodeIdentitiesReduced ∧
  AlpogeBmyRankEq ∧
  AlpogeBmyFibreIdentities ∧
  AlpogeBmyGlobalModel

/-- **Master Non-Weakening Top-Level Equivalence for `BogomolovMiyaokaYau.Statement`**:
`AlpogeBmyStatement ↔ AlpogeBmyStatementReduced`. -/
theorem alpogeBmyStatement_iff_reduced :
    AlpogeBmyStatement ↔ AlpogeBmyStatementReduced := by
  unfold AlpogeBmyStatement AlpogeBmyStatementReduced
  rw [alpogeBmyComputableBounds_iff_tauOnly,
      alpogeBmySectionIdentities_iff_four_clauses,
      alpogeBmyNodeIdentities_iff_without_pos]

end TruthMines.BmyDualisingNodalChartsAndBoundsCollapse
