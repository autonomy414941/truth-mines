/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Cover.Directed
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Valuation.ValuationSubring
import TruthMines.HyperellipticRiemannRochAndPlaneGenus.HyperellipticValuativeRiemannRoch

/-!
# Two-Chart Smooth Proper Hyperelliptic Curves and Kähler Differential Genus Comparison

This module formalizes the `Scheme.{0}` geometric half of `EffectiveMordell.lean` (lines 45–123)
for all hyperelliptic function fields `HyperField H` (`H : OddHyperPoly g`, arbitrary genus
`g ≥ 0`):

1. **Verbatim `EffectiveMordell.lean` `SmoothCurve`, `forms`, `genus`, `PlaneGenus`, `HasModel`,
   and Proper-Curve Valuative Center Bridge (`smoothCurve_exists_center_localRing_le`,
   `smoothCurve_forms_le_formsOn_valuationSubring`)**:
   Applies `AlgebraicGeometry.IsProper.eq_valuativeCriterion` (`@[stacks 0BX5]`) to prove that for
   every `C : SmoothCurve F` over any field `F`, global regular differentials in `C.forms` lie in
   `SmoothCurve.formsOn F (O : Set C.field)` for every `F`-valuation subring `O` of `C.field`.
2. **Explicit Derivation `∂/∂x` on `HyperField H` and Universal Kähler Genus Upper Bound
   (`smoothCurve_genus_le_of_algEquiv_hyperField`)**:
   Constructs `H.hyperDeriv : Derivation AlgebraicNumbers (HyperField H) (HyperField H)` extending
   `d/dX` on `RatFunc AlgebraicNumbers` via `∂(a + b y)/∂x = a' + b' y + b f'(x)/(2 y)`, proves the
   universal Kähler rank-one identity `D u = e.symm (H.hyperDeriv (e u)) • D (e.symm H.hyperX)` on
   `Ω[C.field⁄AlgebraicNumbers]`, and bounds `2 y · Φ_e(ω)` across all split, ramified, and
   infinite places of `HyperField H` to establish `C.genus ≤ g` for **every**
   `C : SmoothCurve AlgebraicNumbers` with `C.field ≃ₐ[AlgebraicNumbers] HyperField H`.
3. **Explicit Two-Chart `Scheme.{0}` `SmoothCurve AlgebraicNumbers` Construction
   (`hyperSmoothCurve H`, `hyperSmoothCurve_genus_eq`)**:
   Glues the affine charts `U₀ = Spec(k[X₀, X₁] / (X₁² - f(X₀)))` and
   `U_∞ = Spec(k[U₀, U₁] / (U₁² - f_∞(U₀)))` (`f_∞(U) = ∑_{i=0}^{2g+1} f.coeff(i) U^{2g+2-i}`)
   along `U_{0∞} = Spec(Localization.Away x₀)` via `u₀ = x₀⁻¹`, `u₁ = y₀ / x₀^{g+1}` using
   `Limits.pushout` in `Scheme.{0}`, proves `[SmoothOfRelativeDimension 1]`, `[IsProper]`, and
   `[GeometricallyIntegral]`, exhibits `(hyperSmoothCurve H).field ≃ₐ[AlgebraicNumbers] HyperField H`,
   verifies global regularity of `(x^j / (2 y)) d x` (`0 ≤ j < g`) on both charts via Bézout
   identities, and concludes `(hyperSmoothCurve H).genus = g` for every `g ≥ 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.HyperellipticRiemannRochAndPlaneGenus

open scoped BigOperators Classical TensorProduct WithZero
open AlgebraicGeometry CategoryTheory IntermediateField IsDedekindDomain Limits Module MvPolynomial
  NumberField Polynomial

/-! ## 1. Verbatim `EffectiveMordell.lean` `Scheme.{0}` & top-level declarations -/

namespace EffectiveMordellReleased

namespace AbcStatement
open Height

/-- Verbatim `AbcStatement.absoluteLogHeight` (`EffectiveMordell.lean` line 13). -/
noncomputable def absoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
  logHeight₁ x / finrank ℚ F

end AbcStatement

namespace Arithmetic.CurveHeights

/-- Verbatim `Arithmetic.CurveHeights.Plane` (`EffectiveMordell.lean` line 45). -/
def Plane : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    Module.finrank ℚ K = d → G.totalDegree ≤ δ →
      PlaneModel.HasLargeHeight (MvPolynomial.map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
            (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic.CurveHeights

noncomputable section
namespace Arithmetic

/-- Verbatim `SmoothCurve.formsOn` (`EffectiveMordell.lean` line 59). -/
def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) :
    Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

/-- Verbatim `SmoothCurve.constants` (`EffectiveMordell.lean` line 62). -/
def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- Verbatim `SmoothCurve.localRing` (`EffectiveMordell.lean` line 66). -/
def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- Verbatim `SmoothCurve` (`EffectiveMordell.lean` line 69). -/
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

/-- Verbatim `SmoothCurve.forms` (`EffectiveMordell.lean` line 86). -/
def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

/-- Verbatim `SmoothCurve.genus` (`EffectiveMordell.lean` line 88). -/
def genus : ℕ := finrank F C.forms

end SmoothCurve
end Arithmetic
end

namespace Arithmetic.SmoothCurve
open PlaneModel

/-- Verbatim `SmoothCurve.PlaneGenus` (`EffectiveMordell.lean` line 101). -/
def PlaneGenus : Prop :=
  ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers,
    HasLargeHeight G ↔
      Irreducible G ∧
        ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field),
          Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
            MvPolynomial.aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

end Arithmetic.SmoothCurve

/-- Verbatim `EffectiveMordell.Statement` (`EffectiveMordell.lean` line 106). -/
def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus

/-- Verbatim `EffectiveMordell.HasModel` (`EffectiveMordell.lean` line 110). -/
def HasModel (G : MvPolynomial (Fin 2) Arithmetic.PlaneModel.AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (C : Arithmetic.SmoothCurve Arithmetic.PlaneModel.AlgebraicNumbers) (x y : C.field),
      Transcendental Arithmetic.PlaneModel.AlgebraicNumbers x ∧
        Arithmetic.PlaneModel.AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
          MvPolynomial.aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

/-- Verbatim `EffectiveMordell.JointStatement` (`EffectiveMordell.lean` line 114). -/
def JointStatement : Prop :=
  ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ),
    Module.finrank ℚ K = d → G.totalDegree ≤ δ →
      HasModel (MvPolynomial.map i G) →
      (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
        AbcStatement.absoluteLogHeight (P j) ≤
          (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
            (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end EffectiveMordellReleased

open EffectiveMordellReleased
open EffectiveMordellReleased.Arithmetic
open EffectiveMordellReleased.Arithmetic.PlaneModel

/-- Pointwise instance of `EffectiveMordell.PlaneGenus` at a specific plane curve `G`. -/
def PlaneGenusAt (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  HasLargeHeight G ↔ HasModel G

theorem planeGenus_iff_forall_planeGenusAt :
    SmoothCurve.PlaneGenus ↔ ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, PlaneGenusAt G :=
  Iff.rfl

theorem effectiveMordell_plane_iff_jointStatement (hPG : SmoothCurve.PlaneGenus) :
    CurveHeights.Plane ↔ JointStatement := by
  constructor
  · intro hPlane d δ K _ _ i G H hd hδ hMod hH P hP j
    exact hPlane d δ K i G H hd hδ ((hPG (MvPolynomial.map i G)).mpr hMod) hH P hP j
  · intro hJoint d δ K _ _ i G H hd hδ hLarge hH P hP j
    exact hJoint d δ K i G H hd hδ ((hPG (MvPolynomial.map i G)).mp hLarge) hH P hP j

theorem effectiveMordell_statement_iff_joint_and_planeGenus :
    EffectiveMordellReleased.Statement ↔ JointStatement ∧ SmoothCurve.PlaneGenus :=
  ⟨fun ⟨hP, hPG⟩ => ⟨(effectiveMordell_plane_iff_jointStatement hPG).mp hP, hPG⟩,
   fun ⟨hJ, hPG⟩ => ⟨(effectiveMordell_plane_iff_jointStatement hPG).mpr hJ, hPG⟩⟩

/-! ## 2. Proper-curve valuative center bridge (`IsProper.eq_valuativeCriterion`) -/

theorem formsOn_mono (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    {A B : Set K} (hAB : A ⊆ B) :
    SmoothCurve.formsOn k A ≤ SmoothCurve.formsOn k B := by
  apply Submodule.span_mono
  rintro _ ⟨c, hc, u, hu, rfl⟩
  exact ⟨c, hAB hc, u, hAB hu, rfl⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Valuative Center Theorem for `SmoothCurve F`**:
for every field `F`, every proper curve `C : SmoothCurve F`, and every valuation subring
`O : ValuationSubring C.field` containing `F`, there exists a scheme point `x : C.X` such that
`SmoothCurve.localRing x ≤ O.toSubring`. -/
theorem smoothCurve_exists_center_localRing_le {F : Type} [Field F] (C : SmoothCurve F)
    (O : ValuationSubring C.field) (hF : ∀ a : F, algebraMap F C.field a ∈ O) :
    ∃ x : C.X, SmoothCurve.localRing x ≤ O.toSubring := by
  have hVC : ValuativeCriterion C.hom := by
    have hEq := congrFun (congrFun (congrFun IsProper.eq_valuativeCriterion C.X) (Spec (.of F)))
      C.hom
    exact ((hEq.mp inferInstance).1.1).1
  let φ : F →+* O := (algebraMap F C.field).codRestrict O.toSubring hF
  have hφ_comp : CommRingCat.ofHom φ ≫ CommRingCat.ofHom (algebraMap O C.field) =
      (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
        C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
    ext a
    rfl
  let i₁ : Spec (.of C.field) ⟶ C.X := C.X.fromSpecStalk (genericPoint C.X)
  let i₂ : Spec (.of O) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom φ)
  have hw : i₁ ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap O C.field)) ≫ i₂ := by
    rw [← Spec.map_comp]
    apply ext_of_isAffine
    rw [← cancel_epi (Scheme.ΓSpecIso (.of F)).inv]
    rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, hφ_comp]
    erw [← Scheme.ΓSpecIso_inv_naturality]
    have hid : (Spec (C.X.presheaf.stalk (genericPoint C.X))).presheaf.map (homOfLE le_top).op =
        𝟙 _ :=
      (Spec (C.X.presheaf.stalk (genericPoint C.X))).presheaf.map_id _
    erw [hid]
    simp only [Category.assoc, Category.comp_id]
    rfl
  let sq : ValuativeCommSq C.hom :=
    { R := O
      K := C.field
      i₁ := i₁
      i₂ := i₂
      commSq := ⟨hw⟩ }
  obtain ⟨⟨l, hl₁, _⟩⟩ := (ValuativeCriterion.existence hVC sq).exists_lift
  dsimp [sq, i₁] at hl₁
  let p : C.X := l (IsLocalRing.closedPoint O)
  refine ⟨p, ?_⟩
  have hspec : genericPoint C.X ⤳ p := (genericPoint_spec C.X).specializes trivial
  have hfactor : Spec.map (Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap O C.field)) ≫
      C.X.fromSpecStalk p = Spec.map (C.X.presheaf.stalkSpecializes hspec) ≫ C.X.fromSpecStalk p := by
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl₁,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hhom : Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap O C.field) =
      C.X.presheaf.stalkSpecializes hspec :=
    Spec.map_inj.mp ((cancel_mono (C.X.fromSpecStalk p)).mp hfactor)
  rintro _ ⟨s, rfl⟩
  have hs : algebraMap O C.field (Scheme.stalkClosedPointTo l s) =
      algebraMap (C.X.presheaf.stalk p) C.field s :=
    ConcreteCategory.congr_hom hhom s
  rw [← hs]
  exact (Scheme.stalkClosedPointTo l s).2

set_option maxHeartbeats 600000 in
theorem smoothCurve_forms_le_formsOn_valuationSubring {F : Type} [Field F] (C : SmoothCurve F)
    (O : ValuationSubring C.field) (hF : ∀ a : F, algebraMap F C.field a ∈ O) :
    C.forms ≤ SmoothCurve.formsOn F (O : Set C.field) := by
  obtain ⟨x, hx⟩ := smoothCurve_exists_center_localRing_le C O hF
  intro ω hω
  rw [SmoothCurve.forms, Submodule.mem_iInf] at hω
  exact formsOn_mono F hx (hω x)

/-! ## 3. Explicit `∂/∂x` derivation on `HyperField H` and universal genus upper bound `C.genus ≤ g` -/

/-- Explicit quotient-rule derivative `d/dX` on `RatFunc k`. -/
noncomputable def ratFuncDerivFun {k : Type} [Field k] (f : RatFunc k) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
    (algebraMap k[X] (RatFunc k) f.denom) ^ 2

theorem ratFuncDerivFun_div {k : Type} [Field k] (p q : k[X]) (hq : q ≠ 0) :
    ratFuncDerivFun (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
      algebraMap k[X] (RatFunc k) (p.derivative * q - p * q.derivative) /
        (algebraMap k[X] (RatFunc k) q) ^ 2 := by
  let f : RatFunc k := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q
  change algebraMap k[X] (RatFunc k) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
      (algebraMap k[X] (RatFunc k) f.denom) ^ 2 = _
  have hden_ne : algebraMap k[X] (RatFunc k) f.denom ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr f.denom_ne_zero
  have hq_ne : algebraMap k[X] (RatFunc k) q ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq
  have hdiv : algebraMap k[X] (RatFunc k) f.num / algebraMap k[X] (RatFunc k) f.denom =
      algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q := f.num_div_denom
  have hcross_rat : algebraMap k[X] (RatFunc k) (f.num * q) =
      algebraMap k[X] (RatFunc k) (p * f.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden_ne hq_ne).mp hdiv
  have hcross : f.num * q = p * f.denom :=
    FaithfulSMul.algebraMap_injective _ _ hcross_rat
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have hd := congrArg Polynomial.derivative hcross
    simpa only [Polynomial.derivative_mul] using hd
  have hpoly_id :
      (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 -
        (p.derivative * q - p * q.derivative) * f.denom ^ 2 =
      (f.num.derivative * q + f.num * q.derivative -
          (p.derivative * f.denom + p * f.denom.derivative)) * (f.denom * q) +
        (f.denom.derivative * q + q.derivative * f.denom) * (p * f.denom - f.num * q) := by
    ring
  rw [sub_eq_zero.mpr hderiv, sub_eq_zero.mpr hcross.symm, zero_mul, mul_zero, add_zero] at hpoly_id
  have hpoly_eq := sub_eq_zero.mp hpoly_id
  rw [div_eq_div_iff (pow_ne_zero 2 hden_ne) (pow_ne_zero 2 hq_ne)]
  simpa only [map_mul, map_pow] using congrArg (algebraMap k[X] (RatFunc k)) hpoly_eq

theorem ratFuncDerivFun_algebraMap {k : Type} [Field k] (p : k[X]) :
    ratFuncDerivFun (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) p.derivative := by
  have h1 : algebraMap k[X] (RatFunc k) p =
      algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) 1 := by simp
  conv_lhs => rw [h1]
  rw [ratFuncDerivFun_div p 1 one_ne_zero]
  simp

/-- The standard `k`-derivation `d/dX : Derivation k (RatFunc k) (RatFunc k)`. -/
noncomputable def ratFuncDeriv (k : Type) [Field k] :
    Derivation k (RatFunc k) (RatFunc k) where
  toFun := ratFuncDerivFun
  map_add' f₁ f₂ := by
    let p₁ := f₁.num; let q₁ := f₁.denom
    let p₂ := f₂.num; let q₂ := f₂.denom
    have hq₁ : q₁ ≠ 0 := f₁.denom_ne_zero
    have hq₂ : q₂ ≠ 0 := f₂.denom_ne_zero
    have hq₁_rat : algebraMap k[X] (RatFunc k) q₁ ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq₁
    have hq₂_rat : algebraMap k[X] (RatFunc k) q₂ ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq₂
    have hf₁ : f₁ = algebraMap k[X] (RatFunc k) p₁ / algebraMap k[X] (RatFunc k) q₁ :=
      f₁.num_div_denom.symm
    have hf₂ : f₂ = algebraMap k[X] (RatFunc k) p₂ / algebraMap k[X] (RatFunc k) q₂ :=
      f₂.num_div_denom.symm
    have hsum : f₁ + f₂ =
        algebraMap k[X] (RatFunc k) (p₁ * q₂ + q₁ * p₂) /
          algebraMap k[X] (RatFunc k) (q₁ * q₂) := by
      conv_lhs => rw [hf₁, hf₂]
      rw [div_add_div _ _ hq₁_rat hq₂_rat, ← map_mul, ← map_mul, ← map_add, ← map_mul]
    rw [hsum, ratFuncDerivFun_div _ _ (mul_ne_zero hq₁ hq₂)]
    conv_rhs => rw [hf₁, hf₂, ratFuncDerivFun_div p₁ q₁ hq₁, ratFuncDerivFun_div p₂ q₂ hq₂]
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
    field_simp [hq₁_rat, hq₂_rat]
    ring
  map_smul' c f := by
    let p := f.num; let q := f.denom
    have hq : q ≠ 0 := f.denom_ne_zero
    have hf : f = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q :=
      f.num_div_denom.symm
    have hcf : c • f =
        algebraMap k[X] (RatFunc k) (Polynomial.C c * p) / algebraMap k[X] (RatFunc k) q := by
      rw [Algebra.smul_def, hf]
      have hC : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := rfl
      rw [hC, mul_div_assoc', map_mul]
    rw [RingHom.id_apply, hcf, ratFuncDerivFun_div _ _ hq]
    conv_rhs => rw [hf, ratFuncDerivFun_div p q hq]
    have hC : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := rfl
    simp only [Algebra.smul_def, hC, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, map_sub, map_mul]
    ring
  map_one_eq_zero' := by
    show ratFuncDerivFun 1 = 0
    rw [← map_one (algebraMap k[X] (RatFunc k)), ratFuncDerivFun_algebraMap]
    simp
  leibniz' f₁ f₂ := by
    let p₁ := f₁.num; let q₁ := f₁.denom
    let p₂ := f₂.num; let q₂ := f₂.denom
    have hq₁ : q₁ ≠ 0 := f₁.denom_ne_zero
    have hq₂ : q₂ ≠ 0 := f₂.denom_ne_zero
    have hq₁_rat : algebraMap k[X] (RatFunc k) q₁ ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq₁
    have hq₂_rat : algebraMap k[X] (RatFunc k) q₂ ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq₂
    have hf₁ : f₁ = algebraMap k[X] (RatFunc k) p₁ / algebraMap k[X] (RatFunc k) q₁ :=
      f₁.num_div_denom.symm
    have hf₂ : f₂ = algebraMap k[X] (RatFunc k) p₂ / algebraMap k[X] (RatFunc k) q₂ :=
      f₂.num_div_denom.symm
    have hprod : f₁ * f₂ =
        algebraMap k[X] (RatFunc k) (p₁ * p₂) /
          algebraMap k[X] (RatFunc k) (q₁ * q₂) := by
      conv_lhs => rw [hf₁, hf₂]
      rw [div_mul_div_comm, ← map_mul, ← map_mul]
    change ratFuncDerivFun (f₁ * f₂) = f₁ * ratFuncDerivFun f₂ + f₂ * ratFuncDerivFun f₁
    rw [hprod, ratFuncDerivFun_div _ _ (mul_ne_zero hq₁ hq₂)]
    conv_rhs => rw [hf₁, hf₂, ratFuncDerivFun_div p₂ q₂ hq₂, ratFuncDerivFun_div p₁ q₁ hq₁]
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
    field_simp [hq₁_rat, hq₂_rat]
    ring

theorem finitePlace_ratFuncDeriv_le_one (α : AlgebraicNumbers) {r : RatFunc AlgebraicNumbers}
    (hr : (finitePlace α).1 r ≤ 1) :
    (finitePlace α).1 (ratFuncDeriv AlgebraicNumbers r) ≤ 1 := by
  let p := r.num
  let q := r.denom
  have hq : q ≠ 0 := r.denom_ne_zero
  have hr_eq : r = algebraMap _ _ p / algebraMap _ _ q := r.num_div_denom.symm
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom r
  have hvq_eq_one : (finitePlace α).1 (algebraMap _ _ q) = 1 := by
    have hvq_le : (finitePlace α).1 (algebraMap _ _ q) ≤ 1 :=
      HeightOneSpectrum.valuation_le_one (linearSpectrum α) q
    by_contra hne
    have hvq_lt : (finitePlace α).1 (algebraMap _ _ q) < 1 := lt_of_le_of_ne hvq_le hne
    obtain ⟨a, b, hab⟩ := hcop
    have hvp_eq_one : (finitePlace α).1 (algebraMap _ _ p) = 1 := by
      have hvp_le : (finitePlace α).1 (algebraMap _ _ p) ≤ 1 :=
        HeightOneSpectrum.valuation_le_one (linearSpectrum α) p
      by_contra hp_ne
      have hvp_lt : (finitePlace α).1 (algebraMap _ _ p) < 1 := lt_of_le_of_ne hvp_le hp_ne
      have ha_le : (finitePlace α).1 (algebraMap _ _ a) ≤ 1 :=
        HeightOneSpectrum.valuation_le_one (linearSpectrum α) a
      have hb_le : (finitePlace α).1 (algebraMap _ _ b) ≤ 1 :=
        HeightOneSpectrum.valuation_le_one (linearSpectrum α) b
      have h1 : (1 : ℤᵐ⁰) = (finitePlace α).1 (algebraMap _ _ (a * p + b * q)) := by
        rw [hab, map_one, map_one]
      have hlt1 : (finitePlace α).1 (algebraMap _ _ (a * p + b * q)) < 1 := by
        rw [map_add, map_mul, map_mul]
        refine lt_of_le_of_lt ((finitePlace α).1.map_add _ _) (max_lt ?_ ?_)
        · rw [(finitePlace α).1.map_mul]
          exact lt_of_le_of_lt (mul_le_mul' ha_le (le_refl _)) (by simpa using hvp_lt)
        · rw [(finitePlace α).1.map_mul]
          exact lt_of_le_of_lt (mul_le_mul' hb_le (le_refl _)) (by simpa using hvq_lt)
      exact lt_irrefl _ (h1.trans_lt hlt1)
    have hvq_ne0 : (finitePlace α).1 (algebraMap _ _ q) ≠ 0 :=
      ((Valuation.ne_zero_iff _).mpr ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq))
    have hmul : (finitePlace α).1 (algebraMap _ _ p) =
        (finitePlace α).1 r * (finitePlace α).1 (algebraMap _ _ q) := by
      have hpeq : algebraMap _ (RatFunc AlgebraicNumbers) p = r * algebraMap _ _ q := by
        rw [hr_eq, div_mul_cancel₀ _ ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq)]
      rw [hpeq, (finitePlace α).1.map_mul]
    have hlt : (finitePlace α).1 r * (finitePlace α).1 (algebraMap _ _ q) < 1 := by
      calc (finitePlace α).1 r * (finitePlace α).1 (algebraMap _ _ q)
          ≤ 1 * (finitePlace α).1 (algebraMap _ _ q) := mul_le_mul' hr (le_refl _)
        _ = (finitePlace α).1 (algebraMap _ _ q) := one_mul _
        _ < 1 := hvq_lt
    exact ne_of_lt (hmul ▸ hlt) hvp_eq_one
  change (finitePlace α).1
    (algebraMap _ _ (p.derivative * q - p * q.derivative) / (algebraMap _ _ q) ^ 2) ≤ 1
  rw [Valuation.map_div, map_pow, hvq_eq_one, one_pow, div_one]
  exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) _

theorem infinitePlace_ratFuncDeriv_le_of_le_exp {k : ℤ} {r : RatFunc AlgebraicNumbers}
    (hr : infinitePlace.1 r ≤ WithZero.exp k) :
    infinitePlace.1 (ratFuncDeriv AlgebraicNumbers r) ≤ WithZero.exp (k - 1) := by
  let p := r.num
  let q := r.denom
  have hq : q ≠ 0 := r.denom_ne_zero
  have hr_eq : r = algebraMap _ _ p / algebraMap _ _ q := r.num_div_denom.symm
  by_cases hp : p = 0
  · have hr0 : r = 0 := by simp [hr_eq, hp]
    simp [hr0]
  · have hvp : infinitePlace.1 (algebraMap _ _ p) = WithZero.exp (p.natDegree : ℤ) :=
      RatFunc.inftyValuation.polynomial AlgebraicNumbers hp
    have hvq : infinitePlace.1 (algebraMap _ _ q) = WithZero.exp (q.natDegree : ℤ) :=
      RatFunc.inftyValuation.polynomial AlgebraicNumbers hq
    have hvr : infinitePlace.1 r = WithZero.exp ((p.natDegree : ℤ) - (q.natDegree : ℤ)) := by
      rw [hr_eq, Valuation.map_div, hvp, hvq, ← WithZero.exp_sub]
    rw [hvr, WithZero.exp_le_exp] at hr
    let N := p.derivative * q - p * q.derivative
    change infinitePlace.1 (algebraMap _ _ N / (algebraMap _ _ q) ^ 2) ≤ WithZero.exp (k - 1)
    by_cases hN : N = 0
    · simp [hN]
    · have hvN : infinitePlace.1 (algebraMap _ _ N) = WithZero.exp (N.natDegree : ℤ) :=
        RatFunc.inftyValuation.polynomial AlgebraicNumbers hN
      rw [Valuation.map_div, hvN, map_pow, hvq, exp_npow_eq, ← WithZero.exp_sub,
        WithZero.exp_le_exp]
      have hN_deg : (N.natDegree : ℤ) ≤ (p.natDegree : ℤ) + (q.natDegree : ℤ) - 1 := by
        have hle_max : N.natDegree ≤ max (p.derivative * q).natDegree (p * q.derivative).natDegree :=
          Polynomial.natDegree_sub_le _ _
        have ht1 : ((p.derivative * q).natDegree : ℤ) ≤
            (p.natDegree : ℤ) + (q.natDegree : ℤ) - 1 ∨ p.derivative * q = 0 := by
          by_cases h1 : p.derivative = 0
          · exact .inr (by simp [h1])
          · left
            have hpd_pos : 1 ≤ p.natDegree := by
              by_contra h0
              have hp0 : p.natDegree = 0 := by omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C] at h1
              exact h1 rfl
            rw [Polynomial.natDegree_mul h1 hq]
            have hpd_le : p.derivative.natDegree ≤ p.natDegree - 1 :=
              Polynomial.natDegree_derivative_le p
            omega
        have ht2 : ((p * q.derivative).natDegree : ℤ) ≤
            (p.natDegree : ℤ) + (q.natDegree : ℤ) - 1 ∨ p * q.derivative = 0 := by
          by_cases h2 : q.derivative = 0
          · exact .inr (by simp [h2])
          · left
            have hqd_pos : 1 ≤ q.natDegree := by
              by_contra h0
              have hq0 : q.natDegree = 0 := by omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C] at h2
              exact h2 rfl
            rw [Polynomial.natDegree_mul hp h2]
            have hqd_le : q.derivative.natDegree ≤ q.natDegree - 1 :=
              Polynomial.natDegree_derivative_le q
            omega
        rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
        · omega
        · rw [h2, Polynomial.natDegree_zero] at hle_max; omega
        · rw [h1, Polynomial.natDegree_zero] at hle_max; omega
        · exfalso; exact hN (by dsimp only [N]; rw [h1, h2, sub_zero])
      push_cast
      omega

theorem infinitePlace_ratFuncDeriv_le_exp_neg_two {r : RatFunc AlgebraicNumbers}
    (hr : infinitePlace.1 r ≤ 1) :
    infinitePlace.1 (ratFuncDeriv AlgebraicNumbers r) ≤ WithZero.exp (-2) := by
  let p := r.num
  let q := r.denom
  have hq : q ≠ 0 := r.denom_ne_zero
  have hr_eq : r = algebraMap _ _ p / algebraMap _ _ q := r.num_div_denom.symm
  by_cases hp : p = 0
  · have hr0 : r = 0 := by simp [hr_eq, hp]
    simp [hr0]
  · have hvp : infinitePlace.1 (algebraMap _ _ p) = WithZero.exp (p.natDegree : ℤ) :=
      RatFunc.inftyValuation.polynomial AlgebraicNumbers hp
    have hvq : infinitePlace.1 (algebraMap _ _ q) = WithZero.exp (q.natDegree : ℤ) :=
      RatFunc.inftyValuation.polynomial AlgebraicNumbers hq
    have hvr : infinitePlace.1 r = WithZero.exp ((p.natDegree : ℤ) - (q.natDegree : ℤ)) := by
      rw [hr_eq, Valuation.map_div, hvp, hvq, ← WithZero.exp_sub]
    rw [hvr, ← WithZero.exp_zero, WithZero.exp_le_exp] at hr
    by_cases hlt : p.natDegree < q.natDegree
    · have hr1 : infinitePlace.1 r ≤ WithZero.exp (-1) := by
        rw [hvr, WithZero.exp_le_exp]; omega
      simpa using infinitePlace_ratFuncDeriv_le_of_le_exp hr1
    · have heq_deg : p.natDegree = q.natDegree := by omega
      let c : AlgebraicNumbers := p.leadingCoeff / q.leadingCoeff
      let p₁ : AlgebraicNumbers[X] := p - Polynomial.C c * q
      let r₁ : RatFunc AlgebraicNumbers := r - algebraMap AlgebraicNumbers _ c
      have hr₁_eq : r₁ = algebraMap _ _ p₁ / algebraMap _ _ q := by
        dsimp only [r₁, p₁]
        have hC : algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) c =
            algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) (Polynomial.C c) := rfl
        have hq_rat : algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) q ≠ 0 :=
          (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq
        rw [hr_eq, hC, div_sub' hq_rat, ← map_mul, mul_comm q (Polynomial.C c), ← map_sub]
      have hvr₁ : infinitePlace.1 r₁ ≤ WithZero.exp (-1) := by
        by_cases hp₁ : p₁ = 0
        · simp [hr₁_eq, hp₁]
        · have hvp₁ : infinitePlace.1 (algebraMap _ _ p₁) = WithZero.exp (p₁.natDegree : ℤ) :=
            RatFunc.inftyValuation.polynomial AlgebraicNumbers hp₁
          rw [hr₁_eq, Valuation.map_div, hvp₁, hvq, ← WithZero.exp_sub, WithZero.exp_le_exp]
          have hp₁_lt : p₁.natDegree < q.natDegree := by
            by_contra hge
            have hle : p₁.natDegree ≤ q.natDegree := by
              dsimp only [p₁]
              refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq heq_deg) ?_)
              exact Polynomial.natDegree_C_mul_le c q
            have hp₁_deg : p₁.natDegree = q.natDegree := by omega
            have hcoeff : p₁.coeff q.natDegree = 0 := by
              dsimp only [p₁, c]
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
              have hplc : p.coeff q.natDegree = p.leadingCoeff := by
                rw [← heq_deg, Polynomial.leadingCoeff]
              have hqc : q.coeff q.natDegree = q.leadingCoeff := rfl
              rw [hplc, hqc, div_mul_cancel₀ _ hqlc, sub_self]
            have hlc : p₁.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, hp₁_deg, hcoeff]
            exact hp₁ (Polynomial.leadingCoeff_eq_zero.mp hlc)
          omega
      have hder_eq : ratFuncDeriv AlgebraicNumbers r = ratFuncDeriv AlgebraicNumbers r₁ := by
        dsimp only [r₁]
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [hder_eq]
      simpa using infinitePlace_ratFuncDeriv_le_of_le_exp hvr₁

namespace OddHyperPoly

variable {g : ℕ} (H : OddHyperPoly g)

theorem hyperY_ne_zero : H.hyperY ≠ 0 := by
  intro h0
  have hsq : H.hyperY ^ 2 = 0 := by rw [h0, sq, zero_mul]
  rw [H.hyperY_sq] at hsq
  have hf0 : algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) H.poly = 0 :=
    (map_eq_zero_iff H.ofRat H.ofRat.injective).mp hsq
  exact H.poly_ne_zero ((FaithfulSMul.algebraMap_eq_zero_iff _ _).mp hf0)

theorem two_mul_hyperY_ne_zero : (2 : HyperField H) * H.hyperY ≠ 0 := by
  have h2 : (2 : HyperField H) ≠ 0 := by
    have h2eq : (2 : HyperField H) = algebraMap AlgebraicNumbers (HyperField H) 2 :=
      (map_ofNat (algebraMap AlgebraicNumbers (HyperField H)) 2).symm
    rw [h2eq]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr two_ne_zero
  exact mul_ne_zero h2 H.hyperY_ne_zero

theorem coordA_add (z₁ z₂ : HyperField H) :
    H.coordA (z₁ + z₂) = H.coordA z₁ + H.coordA z₂ := by
  have hsum : z₁ + z₂ =
      H.ofRat (H.coordA z₁ + H.coordA z₂) +
        H.ofRat (H.coordB z₁ + H.coordB z₂) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z₁, H.hyper_decomp z₂]
    simp only [map_add]
    ring
  rw [hsum, H.coordA_ofRat_add_mul_Y]

theorem coordB_add (z₁ z₂ : HyperField H) :
    H.coordB (z₁ + z₂) = H.coordB z₁ + H.coordB z₂ := by
  have hsum : z₁ + z₂ =
      H.ofRat (H.coordA z₁ + H.coordA z₂) +
        H.ofRat (H.coordB z₁ + H.coordB z₂) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z₁, H.hyper_decomp z₂]
    simp only [map_add]
    ring
  rw [hsum, H.coordB_ofRat_add_mul_Y]

theorem coordA_smul (c : AlgebraicNumbers) (z : HyperField H) :
    H.coordA (c • z) = c • H.coordA z := by
  have hcz : c • z =
      H.ofRat (c • H.coordA z) + H.ofRat (c • H.coordB z) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z]
    have hsm : ∀ r : RatFunc AlgebraicNumbers,
        H.ofRat (c • r) = c • H.ofRat r := by
      intro r
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      rfl
    rw [Algebra.smul_def, mul_add, ← mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def,
      ← hsm, ← hsm]
  rw [hcz, H.coordA_ofRat_add_mul_Y]

theorem coordB_smul (c : AlgebraicNumbers) (z : HyperField H) :
    H.coordB (c • z) = c • H.coordB z := by
  have hcz : c • z =
      H.ofRat (c • H.coordA z) + H.ofRat (c • H.coordB z) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z]
    have hsm : ∀ r : RatFunc AlgebraicNumbers,
        H.ofRat (c • r) = c • H.ofRat r := by
      intro r
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      rfl
    rw [Algebra.smul_def, mul_add, ← mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def,
      ← hsm, ← hsm]
  rw [hcz, H.coordB_ofRat_add_mul_Y]

/-- Underlying function of `∂/∂x` on `HyperField H`:
`∂(a + b y)/∂x = a' + b' y + b f'(x) / (2 y)`. -/
noncomputable def hyperDerivFun (z : HyperField H) : HyperField H :=
  H.ofRat (ratFuncDeriv AlgebraicNumbers (H.coordA z)) +
    H.ofRat (ratFuncDeriv AlgebraicNumbers (H.coordB z)) * H.hyperY +
    H.ofRat (H.coordB z) * (H.ofPoly H.poly.derivative / (2 * H.hyperY))

theorem hyperDerivFun_ofRat_add_mul_Y (a b : RatFunc AlgebraicNumbers) :
    H.hyperDerivFun (H.ofRat a + H.ofRat b * H.hyperY) =
      H.ofRat (ratFuncDeriv AlgebraicNumbers a) +
        H.ofRat (ratFuncDeriv AlgebraicNumbers b) * H.hyperY +
        H.ofRat b * (H.ofPoly H.poly.derivative / (2 * H.hyperY)) := by
  dsimp only [hyperDerivFun]
  rw [H.coordA_ofRat_add_mul_Y, H.coordB_ofRat_add_mul_Y]

theorem hyperDerivFun_ofRat (a : RatFunc AlgebraicNumbers) :
    H.hyperDerivFun (H.ofRat a) = H.ofRat (ratFuncDeriv AlgebraicNumbers a) := by
  have h0 : H.ofRat a = H.ofRat a + H.ofRat 0 * H.hyperY := by simp
  conv_lhs => rw [h0]
  rw [H.hyperDerivFun_ofRat_add_mul_Y]
  simp

theorem hyperDerivFun_ofPoly (P : AlgebraicNumbers[X]) :
    H.hyperDerivFun (H.ofPoly P) = H.ofPoly P.derivative := by
  dsimp only [ofPoly]
  rw [H.hyperDerivFun_ofRat]
  change H.ofRat (ratFuncDerivFun (algebraMap _ _ P)) = _
  rw [ratFuncDerivFun_algebraMap]

theorem hyperDerivFun_hyperX : H.hyperDerivFun H.hyperX = 1 := by
  change H.hyperDerivFun (H.ofPoly Polynomial.X) = 1
  rw [H.hyperDerivFun_ofPoly, Polynomial.derivative_X]
  simp [ofPoly]

theorem hyperDerivFun_hyperY :
    H.hyperDerivFun H.hyperY = H.ofPoly H.poly.derivative / (2 * H.hyperY) := by
  have hy : H.hyperY = H.ofRat 0 + H.ofRat 1 * H.hyperY := by simp
  conv_lhs => rw [hy]
  rw [H.hyperDerivFun_ofRat_add_mul_Y]
  simp

private theorem hyperDeriv_leibniz_ring_aux {R : Type*} [CommRing R]
    (a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' f fp' y q : R)
    (hy : y ^ 2 = f) (hq : q * (2 * y) = fp') :
    ((a₁ * a₂' + a₂ * a₁' + (b₁ * b₂' + b₂ * b₁') * f + b₁ * b₂ * fp') +
      (a₁ * b₂' + b₂ * a₁' + b₁ * a₂' + a₂ * b₁') * y +
      (a₁ * b₂ + b₁ * a₂) * q) * (2 * y) =
    ((a₁ + b₁ * y) * (a₂' + b₂' * y + b₂ * q) +
      (a₂ + b₂ * y) * (a₁' + b₁' * y + b₁ * q)) * (2 * y) := by
  linear_combination
    ((a₁ * b₂ + b₁ * a₂) - ((a₁ + b₁ * y) * b₂ + (a₂ + b₂ * y) * b₁)) * hq +
    (2 * b₁ * b₂' * y + 2 * b₂ * b₁' * y) * hy.symm

private theorem hyper_mul_ring_aux {R : Type*} [CommRing R]
    (a₁ b₁ a₂ b₂ f y : R) (hy : y ^ 2 = f) :
    (a₁ + b₁ * y) * (a₂ + b₂ * y) = (a₁ * a₂ + b₁ * b₂ * f) + (a₁ * b₂ + b₁ * a₂) * y := by
  linear_combination b₁ * b₂ * hy

/-- The explicit `AlgebraicNumbers`-derivation `∂/∂x` on `HyperField H`. -/
noncomputable def hyperDeriv :
    Derivation AlgebraicNumbers (HyperField H) (HyperField H) where
  toFun := H.hyperDerivFun
  map_add' z₁ z₂ := by
    dsimp only [hyperDerivFun]
    rw [H.coordA_add, H.coordB_add, map_add, map_add, map_add, map_add, map_add]
    ring
  map_smul' c z := by
    dsimp only [hyperDerivFun]
    have hsm : ∀ r : RatFunc AlgebraicNumbers,
        H.ofRat (c • r) = c • H.ofRat r := by
      intro r
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      rfl
    rw [RingHom.id_apply, H.coordA_smul, H.coordB_smul,
      (ratFuncDeriv AlgebraicNumbers).map_smul, (ratFuncDeriv AlgebraicNumbers).map_smul,
      hsm, hsm, hsm]
    simp only [Algebra.smul_def]
    ring
  map_one_eq_zero' := by
    show H.hyperDerivFun 1 = 0
    rw [← map_one H.ofRat, H.hyperDerivFun_ofRat, Derivation.map_one_eq_zero, map_zero]
  leibniz' z₁ z₂ := by
    show H.hyperDerivFun (z₁ * z₂) = z₁ • H.hyperDerivFun z₂ + z₂ • H.hyperDerivFun z₁
    rw [smul_eq_mul, smul_eq_mul]
    let a₁ := H.coordA z₁
    let b₁ := H.coordB z₁
    let a₂ := H.coordA z₂
    let b₂ := H.coordB z₂
    have hz₁ : z₁ = H.ofRat a₁ + H.ofRat b₁ * H.hyperY := H.hyper_decomp z₁
    have hz₂ : z₂ = H.ofRat a₂ + H.ofRat b₂ * H.hyperY := H.hyper_decomp z₂
    have hprod : z₁ * z₂ =
        H.ofRat (a₁ * a₂ + b₁ * b₂ * H.fRat) + H.ofRat (a₁ * b₂ + b₁ * a₂) * H.hyperY := by
      rw [hz₁, hz₂, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul]
      exact hyper_mul_ring_aux (H.ofRat a₁) (H.ofRat b₁) (H.ofRat a₂) (H.ofRat b₂)
        (H.ofRat H.fRat) H.hyperY H.hyperY_sq
    rw [hprod, hz₁, hz₂,
      H.hyperDerivFun_ofRat_add_mul_Y,
      H.hyperDerivFun_ofRat_add_mul_Y,
      H.hyperDerivFun_ofRat_add_mul_Y]
    have hf_der : ratFuncDeriv AlgebraicNumbers H.fRat =
        algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) H.poly.derivative := by
      dsimp only [fRat]
      exact ratFuncDerivFun_algebraMap H.poly
    have hdA : ratFuncDeriv AlgebraicNumbers (a₁ * a₂ + b₁ * b₂ * H.fRat) =
        (a₁ * ratFuncDeriv AlgebraicNumbers a₂ + a₂ * ratFuncDeriv AlgebraicNumbers a₁) +
        ((b₁ * ratFuncDeriv AlgebraicNumbers b₂ + b₂ * ratFuncDeriv AlgebraicNumbers b₁) * H.fRat +
          b₁ * b₂ * algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) H.poly.derivative) := by
      rw [map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hf_der]
      simp only [smul_eq_mul]
      ring
    have hdB : ratFuncDeriv AlgebraicNumbers (a₁ * b₂ + b₁ * a₂) =
        (a₁ * ratFuncDeriv AlgebraicNumbers b₂ + b₂ * ratFuncDeriv AlgebraicNumbers a₁) +
        (b₁ * ratFuncDeriv AlgebraicNumbers a₂ + a₂ * ratFuncDeriv AlgebraicNumbers b₁) := by
      rw [map_add, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
    rw [hdA, hdB]
    let fp' : HyperField H := H.ofPoly H.poly.derivative
    have hmapA : H.ofRat ((a₁ * ratFuncDeriv AlgebraicNumbers a₂ + a₂ * ratFuncDeriv AlgebraicNumbers a₁) +
        ((b₁ * ratFuncDeriv AlgebraicNumbers b₂ + b₂ * ratFuncDeriv AlgebraicNumbers b₁) * H.fRat +
          b₁ * b₂ * algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) H.poly.derivative)) =
        H.ofRat a₁ * H.ofRat (ratFuncDeriv AlgebraicNumbers a₂) +
        H.ofRat a₂ * H.ofRat (ratFuncDeriv AlgebraicNumbers a₁) +
        (H.ofRat b₁ * H.ofRat (ratFuncDeriv AlgebraicNumbers b₂) +
          H.ofRat b₂ * H.ofRat (ratFuncDeriv AlgebraicNumbers b₁)) * H.ofRat H.fRat +
        H.ofRat b₁ * H.ofRat b₂ * fp' := by
      dsimp only [fp', ofPoly]
      repeat rw [map_add]
      repeat rw [map_mul]
      rw [map_add, map_mul, map_mul, ← add_assoc]
    have hmapB : H.ofRat ((a₁ * ratFuncDeriv AlgebraicNumbers b₂ + b₂ * ratFuncDeriv AlgebraicNumbers a₁) +
        (b₁ * ratFuncDeriv AlgebraicNumbers a₂ + a₂ * ratFuncDeriv AlgebraicNumbers b₁)) =
        H.ofRat a₁ * H.ofRat (ratFuncDeriv AlgebraicNumbers b₂) +
        H.ofRat b₂ * H.ofRat (ratFuncDeriv AlgebraicNumbers a₁) +
        H.ofRat b₁ * H.ofRat (ratFuncDeriv AlgebraicNumbers a₂) +
        H.ofRat a₂ * H.ofRat (ratFuncDeriv AlgebraicNumbers b₁) := by
      repeat rw [map_add]
      repeat rw [map_mul]
      rw [← add_assoc]
    have hmapC : H.ofRat (a₁ * b₂ + b₁ * a₂) =
        H.ofRat a₁ * H.ofRat b₂ + H.ofRat b₁ * H.ofRat a₂ := by
      rw [map_add, map_mul, map_mul]
    rw [hmapA, hmapB, hmapC]
    have h2y : (2 : HyperField H) * H.hyperY ≠ 0 := H.two_mul_hyperY_ne_zero
    apply mul_right_cancel₀ h2y
    exact hyperDeriv_leibniz_ring_aux
      (H.ofRat a₁) (H.ofRat a₂) (H.ofRat b₁) (H.ofRat b₂)
      (H.ofRat (ratFuncDeriv AlgebraicNumbers a₁))
      (H.ofRat (ratFuncDeriv AlgebraicNumbers a₂))
      (H.ofRat (ratFuncDeriv AlgebraicNumbers b₁))
      (H.ofRat (ratFuncDeriv AlgebraicNumbers b₂))
      (H.ofRat H.fRat) fp' H.hyperY (fp' / (2 * H.hyperY))
      H.hyperY_sq (div_mul_cancel₀ fp' h2y)

/-- Transported derivation `∂/∂x` on any field `L` equipped with `e : L ≃ₐ[AlgebraicNumbers] HyperField H`. -/
noncomputable def pulledHyperDeriv {L : Type*} [Field L] [Algebra AlgebraicNumbers L]
    (e : L ≃ₐ[AlgebraicNumbers] HyperField H) :
    Derivation AlgebraicNumbers L L where
  toFun u := e.symm (H.hyperDeriv (e u))
  map_add' u₁ u₂ := by simp only [map_add]
  map_smul' c u := by
    rw [RingHom.id_apply, map_smul, H.hyperDeriv.map_smul, map_smul]
  map_one_eq_zero' := by
    show e.symm (H.hyperDeriv (e 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' u₁ u₂ := by
    show e.symm (H.hyperDeriv (e (u₁ * u₂))) =
      u₁ • e.symm (H.hyperDeriv (e u₂)) + u₂ • e.symm (H.hyperDeriv (e u₁))
    rw [smul_eq_mul, smul_eq_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply]

@[simp]
theorem pulledHyperDeriv_apply {L : Type*} [Field L] [Algebra AlgebraicNumbers L]
    (e : L ≃ₐ[AlgebraicNumbers] HyperField H) (u : L) :
    H.pulledHyperDeriv e u = e.symm (H.hyperDerivFun (e u)) :=
  rfl

/-- Universal rank-one Kähler identity on any field `L ≃ₐ[AlgebraicNumbers] HyperField H`:
every `D u ∈ Ω[L⁄AlgebraicNumbers]` equals `(H.pulledHyperDeriv e u) • D (e.symm H.hyperX)`. -/
theorem kaehler_D_eq_pulledHyperDeriv_smul {L : Type*} [Field L] [Algebra AlgebraicNumbers L]
    (e : L ≃ₐ[AlgebraicNumbers] HyperField H) (u : L) :
    KaehlerDifferential.D AlgebraicNumbers L u =
      (H.pulledHyperDeriv e u) • KaehlerDifferential.D AlgebraicNumbers L (e.symm H.hyperX) := by
  let xL : L := e.symm H.hyperX
  let yL : L := e.symm H.hyperY
  have hpoly : ∀ P : AlgebraicNumbers[X],
      KaehlerDifferential.D AlgebraicNumbers L (e.symm (H.ofPoly P)) =
        e.symm (H.ofPoly P.derivative) • KaehlerDifferential.D AlgebraicNumbers L xL := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
        have hC : e.symm (H.ofPoly (Polynomial.C a)) = algebraMap AlgebraicNumbers L a :=
          e.symm.commutes a
        rw [hC, (KaehlerDifferential.D AlgebraicNumbers L).map_algebraMap,
          Polynomial.derivative_C]
        simp [ofPoly]
    | add P₁ P₂ h₁ h₂ =>
        dsimp only [ofPoly] at h₁ h₂ ⊢
        rw [map_add, map_add, map_add, map_add, h₁, h₂, Polynomial.derivative_add,
          map_add, map_add, map_add, add_smul]
    | monomial n a ih =>
        have hsplit : Polynomial.C a * Polynomial.X ^ (n + 1) =
            (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
          rw [pow_succ, ← mul_assoc]
        have hX : e.symm (H.ofPoly Polynomial.X) = xL := rfl
        have hmul : ∀ Q₁ Q₂ : AlgebraicNumbers[X],
            e.symm (H.ofPoly (Q₁ * Q₂)) = e.symm (H.ofPoly Q₁) * e.symm (H.ofPoly Q₂) := by
          intro Q₁ Q₂
          dsimp only [ofPoly]
          rw [map_mul, map_mul, map_mul]
        have hadd : ∀ Q₁ Q₂ : AlgebraicNumbers[X],
            e.symm (H.ofPoly (Q₁ + Q₂)) = e.symm (H.ofPoly Q₁) + e.symm (H.ofPoly Q₂) := by
          intro Q₁ Q₂
          dsimp only [ofPoly]
          rw [map_add, map_add, map_add]
        rw [hsplit, hmul, hX, Derivation.leibniz, ih]
        conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
        rw [hadd, hmul (Polynomial.derivative _) Polynomial.X, hX,
          smul_smul, add_smul, add_comm]
        congr 2
        rw [mul_comm]
  have hrat : ∀ r : RatFunc AlgebraicNumbers,
      KaehlerDifferential.D AlgebraicNumbers L (e.symm (H.ofRat r)) =
        e.symm (H.ofRat (ratFuncDeriv AlgebraicNumbers r)) •
          KaehlerDifferential.D AlgebraicNumbers L xL := by
    intro r
    let p := r.num
    let q := r.denom
    have hq : q ≠ 0 := r.denom_ne_zero
    have hq_rat : algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) q ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hq
    have hqL_ne : e.symm (H.ofPoly q) ≠ 0 := by
      intro h0
      have : H.ofPoly q = 0 := e.symm.injective (by simpa using h0)
      exact hq_rat ((map_eq_zero_iff H.ofRat H.ofRat.injective).mp this)
    have hmul_eq : e.symm (H.ofRat r) * e.symm (H.ofPoly q) = e.symm (H.ofPoly p) := by
      rw [← map_mul]
      congr 1
      dsimp only [ofPoly]
      rw [← map_mul, ← r.num_div_denom, div_mul_cancel₀ _ hq_rat]
    have hD := congrArg (KaehlerDifferential.D AlgebraicNumbers L) hmul_eq
    rw [Derivation.leibniz, hpoly p, hpoly q] at hD
    have hsolve : e.symm (H.ofPoly q) • KaehlerDifferential.D AlgebraicNumbers L (e.symm (H.ofRat r)) =
        (e.symm (H.ofPoly p.derivative) - e.symm (H.ofRat r) * e.symm (H.ofPoly q.derivative)) •
          KaehlerDifferential.D AlgebraicNumbers L xL := by
      rw [sub_smul, mul_smul]
      exact eq_sub_of_add_eq' hD
    have hcancel := congrArg ((e.symm (H.ofPoly q))⁻¹ • ·) hsolve
    rw [inv_smul_smul₀ hqL_ne, smul_smul] at hcancel
    rw [hcancel]
    congr 1
    apply e.injective
    simp only [map_mul, map_inv₀, map_sub, e.apply_symm_apply]
    change (H.ofPoly q)⁻¹ * (H.ofPoly p.derivative - H.ofRat r * H.ofPoly q.derivative) =
      H.ofRat (algebraMap _ _ (p.derivative * q - p * q.derivative) / (algebraMap _ _ q) ^ 2)
    have hr_div : r = algebraMap _ _ p / algebraMap _ _ q := r.num_div_denom.symm
    dsimp only [ofPoly]
    rw [hr_div]
    simp only [map_div₀, map_sub, map_mul, map_pow]
    have hqH_ne : H.ofRat (algebraMap _ _ q) ≠ 0 :=
      (map_ne_zero_iff H.ofRat H.ofRat.injective).mpr hq_rat
    field_simp [hqH_ne]
  have hyL : KaehlerDifferential.D AlgebraicNumbers L yL =
      e.symm (H.ofPoly H.poly.derivative / (2 * H.hyperY)) •
        KaehlerDifferential.D AlgebraicNumbers L xL := by
    have hsq : yL * yL = e.symm (H.ofPoly H.poly) := by
      dsimp only [yL, ofPoly]
      rw [← map_mul, ← sq, H.hyperY_sq]
      rfl
    have hD := congrArg (KaehlerDifferential.D AlgebraicNumbers L) hsq
    rw [Derivation.leibniz, hpoly H.poly] at hD
    have h2yL_ne : (2 : L) * yL ≠ 0 := by
      intro h0
      have : (2 : HyperField H) * H.hyperY = 0 := by
        have hm := congrArg e h0
        rw [map_mul, map_ofNat, map_zero] at hm
        simpa [yL] using hm
      exact H.two_mul_hyperY_ne_zero this
    have h2sm : ((2 : L) * yL) • KaehlerDifferential.D AlgebraicNumbers L yL =
        e.symm (H.ofPoly H.poly.derivative) • KaehlerDifferential.D AlgebraicNumbers L xL := by
      rw [two_mul, add_smul]
      exact hD
    have hcancel := congrArg (((2 : L) * yL)⁻¹ • ·) h2sm
    rw [inv_smul_smul₀ h2yL_ne, smul_smul] at hcancel
    rw [hcancel]
    congr 1
    apply e.injective
    dsimp only [yL]
    rw [map_mul, map_inv₀, map_mul, map_ofNat, e.apply_symm_apply, e.apply_symm_apply,
      e.apply_symm_apply, div_eq_inv_mul]
  have hu_decomp : u = e.symm (H.ofRat (H.coordA (e u))) +
      e.symm (H.ofRat (H.coordB (e u))) * yL := by
    apply e.injective
    simp only [map_add, map_mul, e.apply_symm_apply, yL]
    exact H.hyper_decomp (e u)
  conv_lhs => rw [hu_decomp]
  rw [map_add, Derivation.leibniz, hrat, hrat, hyL, smul_smul, smul_smul, ← add_smul, ← add_smul,
    H.pulledHyperDeriv_apply]
  congr 1
  dsimp only [hyperDerivFun, yL]
  simp only [map_add, map_mul]
  ring

theorem kaehler_eq_lift_pulledHyperDeriv_smul {L : Type*} [Field L] [Algebra AlgebraicNumbers L]
    (e : L ≃ₐ[AlgebraicNumbers] HyperField H) (ω : Ω[L⁄AlgebraicNumbers]) :
    ω = ((H.pulledHyperDeriv e).liftKaehlerDifferential ω) •
      KaehlerDifferential.D AlgebraicNumbers L (e.symm H.hyperX) := by
  have htop : ω ∈ (⊤ : Submodule L Ω[L⁄AlgebraicNumbers]) := Submodule.mem_top
  rw [← KaehlerDifferential.span_range_derivation] at htop
  induction htop using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact H.kaehler_D_eq_pulledHyperDeriv_smul e u
  | zero => simp
  | add x y _ _ hx hy =>
      rw [map_add, add_smul, ← hx, ← hy]
  | smul c x _ hx =>
      rw [map_smul, smul_eq_mul, mul_smul, ← hx]

theorem injective_lift_pulledHyperDeriv {L : Type*} [Field L] [Algebra AlgebraicNumbers L]
    (e : L ≃ₐ[AlgebraicNumbers] HyperField H) :
    Function.Injective ((H.pulledHyperDeriv e).liftKaehlerDifferential) := by
  intro ω₁ ω₂ hEq
  rw [H.kaehler_eq_lift_pulledHyperDeriv_smul e ω₁,
    H.kaehler_eq_lift_pulledHyperDeriv_smul e ω₂, hEq]

private theorem two_mul_y_deriv_ring_aux {R : Type*} [CommRing R]
    (a' b b' f fp' y q : R) (hy : y ^ 2 = f) (hq : q * (2 * y) = fp') :
    (2 : R) * y * (a' + b' * y + b * q) =
      (2 * b' * f + b * fp') + (2 * a') * y := by
  linear_combination b * hq + 2 * b' * hy

theorem two_mul_hyperY_mul_hyperDeriv (u : HyperField H) :
    (2 : HyperField H) * H.hyperY * H.hyperDeriv u =
      H.ofRat (2 * ratFuncDeriv AlgebraicNumbers (H.coordB u) * H.fRat +
          H.coordB u * algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) H.poly.derivative) +
        H.ofRat (2 * ratFuncDeriv AlgebraicNumbers (H.coordA u)) * H.hyperY := by
  change (2 : HyperField H) * H.hyperY * H.hyperDerivFun u = _
  dsimp only [hyperDerivFun, ofPoly]
  have h2y : (2 : HyperField H) * H.hyperY ≠ 0 := H.two_mul_hyperY_ne_zero
  let fp' : HyperField H :=
    H.ofRat (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) H.poly.derivative)
  simp only [map_add, map_mul, map_ofNat]
  exact two_mul_y_deriv_ring_aux
    (H.ofRat (ratFuncDeriv AlgebraicNumbers (H.coordA u)))
    (H.ofRat (H.coordB u))
    (H.ofRat (ratFuncDeriv AlgebraicNumbers (H.coordB u)))
    (H.ofRat H.fRat) fp' H.hyperY (fp' / (2 * H.hyperY))
    H.hyperY_sq (div_mul_cancel₀ fp' h2y)

private theorem withZero_le_of_sq_mul_exp_le_one {v : ℤᵐ⁰} {c k : ℤ}
    (h : v ^ 2 * WithZero.exp c ≤ 1) (hk : ∀ m : ℤ, 2 * m + c ≤ 0 → m ≤ k) :
    v ≤ WithZero.exp k := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · lift v to Multiplicative ℤ using hv0 with m
    change (WithZero.coe m) ^ 2 * WithZero.exp c ≤ WithZero.exp 0 at h
    have hcoe : (WithZero.coe m : ℤᵐ⁰) = WithZero.exp (Multiplicative.toAdd m) := rfl
    rw [hcoe, exp_npow_eq, ← WithZero.exp_add, WithZero.exp_le_exp] at h
    rw [hcoe, WithZero.exp_le_exp]
    exact hk (Multiplicative.toAdd m) (by omega)

theorem hyperRamPlace_ofRat_add_mul_Y (α : AlgebraicNumbers) (hα : H.poly.IsRoot α)
    (a b : RatFunc AlgebraicNumbers) :
    (H.hyperRamPlace α hα).1 (H.ofRat a + H.ofRat b * H.hyperY) =
      max ((finitePlace α).1 a ^ 2) ((finitePlace α).1 b ^ 2 * WithZero.exp (-1)) := by
  rw [H.hyperRamPlace_apply, H.coordA_ofRat_add_mul_Y, H.coordB_ofRat_add_mul_Y]

theorem hyperInfPlace_ofRat_add_mul_Y (a b : RatFunc AlgebraicNumbers) :
    H.hyperInfPlace.1 (H.ofRat a + H.ofRat b * H.hyperY) =
      max (infinitePlace.1 a ^ 2) (infinitePlace.1 b ^ 2 * WithZero.exp (2 * (g : ℤ) + 1)) := by
  rw [H.hyperInfPlace_apply, H.coordA_ofRat_add_mul_Y, H.coordB_ofRat_add_mul_Y]

theorem hyperRamPlace_two_mul_Y_mul_hyperDeriv_le_one (α : AlgebraicNumbers)
    (hα : H.poly.IsRoot α) {u : HyperField H}
    (hu : (H.hyperRamPlace α hα).1 u ≤ 1) :
    (H.hyperRamPlace α hα).1 ((2 : HyperField H) * H.hyperY * H.hyperDeriv u) ≤ 1 := by
  rw [H.hyperRamPlace_apply] at hu
  have ha_sq : (finitePlace α).1 (H.coordA u) ^ 2 * WithZero.exp 0 ≤ 1 := by
    simpa using (le_max_left _ _).trans hu
  have hb_sq : (finitePlace α).1 (H.coordB u) ^ 2 * WithZero.exp (-1) ≤ 1 :=
    (le_max_right _ _).trans hu
  have ha_le : (finitePlace α).1 (H.coordA u) ≤ 1 := by
    simpa only [WithZero.exp_zero] using
      withZero_le_of_sq_mul_exp_le_one (k := 0) ha_sq (fun m hm => by omega)
  have hb_le : (finitePlace α).1 (H.coordB u) ≤ 1 := by
    simpa only [WithZero.exp_zero] using
      withZero_le_of_sq_mul_exp_le_one (k := 0) hb_sq (fun m hm => by omega)
  have ha'_le : (finitePlace α).1 (ratFuncDeriv AlgebraicNumbers (H.coordA u)) ≤ 1 :=
    finitePlace_ratFuncDeriv_le_one α ha_le
  have hb'_le : (finitePlace α).1 (ratFuncDeriv AlgebraicNumbers (H.coordB u)) ≤ 1 :=
    finitePlace_ratFuncDeriv_le_one α hb_le
  have hv2 : (finitePlace α).1 (2 : RatFunc AlgebraicNumbers) ≤ 1 := by
    have h2 : (2 : RatFunc AlgebraicNumbers) =
        algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) 2 :=
      (map_ofNat (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) 2).symm
    rw [h2, (finitePlace α).2.2 2 two_ne_zero]
  have hvf : (finitePlace α).1 H.fRat ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (linearSpectrum α) H.poly
  have hvf' : (finitePlace α).1 (algebraMap _ _ H.poly.derivative) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (linearSpectrum α) H.poly.derivative
  rw [H.two_mul_hyperY_mul_hyperDeriv, H.hyperRamPlace_ofRat_add_mul_Y]
  refine max_le ?_ ?_
  · have h1 : (finitePlace α).1
        (2 * ratFuncDeriv AlgebraicNumbers (H.coordB u) * H.fRat +
          H.coordB u * algebraMap _ _ H.poly.derivative) ≤ 1 := by
      refine le_trans ((finitePlace α).1.map_add _ _) (max_le ?_ ?_)
      · rw [(finitePlace α).1.map_mul, (finitePlace α).1.map_mul]
        calc (finitePlace α).1 2 * (finitePlace α).1 (ratFuncDeriv _ (H.coordB u)) *
              (finitePlace α).1 H.fRat
            ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hv2 hb'_le) hvf
          _ = 1 := by simp
      · rw [(finitePlace α).1.map_mul]
        calc (finitePlace α).1 (H.coordB u) * (finitePlace α).1 (algebraMap _ _ H.poly.derivative)
            ≤ 1 * 1 := mul_le_mul' hb_le hvf'
          _ = 1 := one_mul 1
    calc (finitePlace α).1 _ ^ 2
        ≤ (1 : ℤᵐ⁰) ^ 2 := pow_le_pow_left' h1 2
      _ = 1 := one_pow 2
  · have h2 : (finitePlace α).1 (2 * ratFuncDeriv AlgebraicNumbers (H.coordA u)) ≤ 1 := by
      rw [(finitePlace α).1.map_mul]
      calc (finitePlace α).1 2 * (finitePlace α).1 (ratFuncDeriv _ (H.coordA u))
          ≤ 1 * 1 := mul_le_mul' hv2 ha'_le
        _ = 1 := one_mul 1
    calc (finitePlace α).1 _ ^ 2 * WithZero.exp (-1)
        ≤ (1 : ℤᵐ⁰) ^ 2 * WithZero.exp (-1) := mul_le_mul' (pow_le_pow_left' h2 2) (le_refl _)
      _ ≤ 1 := by rw [one_pow, one_mul, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem hyperInfPlace_two_mul_Y_mul_hyperDeriv_le_exp {u : HyperField H}
    (hu : H.hyperInfPlace.1 u ≤ 1) :
    H.hyperInfPlace.1 ((2 : HyperField H) * H.hyperY * H.hyperDeriv u) ≤
      WithZero.exp (2 * (g : ℤ) - 2) := by
  rw [H.hyperInfPlace_apply] at hu
  have ha_sq : infinitePlace.1 (H.coordA u) ^ 2 * WithZero.exp 0 ≤ 1 := by
    simpa using (le_max_left _ _).trans hu
  have hb_sq : infinitePlace.1 (H.coordB u) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) ≤ 1 :=
    (le_max_right _ _).trans hu
  have ha_le : infinitePlace.1 (H.coordA u) ≤ 1 := by
    simpa only [WithZero.exp_zero] using
      withZero_le_of_sq_mul_exp_le_one (k := 0) ha_sq (fun m hm => by omega)
  have hb_le : infinitePlace.1 (H.coordB u) ≤ WithZero.exp (-((g : ℤ) + 1)) :=
    withZero_le_of_sq_mul_exp_le_one hb_sq (fun m hm => by omega)
  have ha'_le : infinitePlace.1 (ratFuncDeriv AlgebraicNumbers (H.coordA u)) ≤
      WithZero.exp (-2) :=
    infinitePlace_ratFuncDeriv_le_exp_neg_two ha_le
  have hb'_le : infinitePlace.1 (ratFuncDeriv AlgebraicNumbers (H.coordB u)) ≤
      WithZero.exp (-((g : ℤ) + 2)) := by
    refine (infinitePlace_ratFuncDeriv_le_of_le_exp hb_le).trans ?_
    rw [WithZero.exp_le_exp]
    omega
  have hv2 : infinitePlace.1 (2 : RatFunc AlgebraicNumbers) = 1 := by
    have h2 : (2 : RatFunc AlgebraicNumbers) =
        algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) 2 :=
      (map_ofNat (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) 2).symm
    rw [h2]
    exact infinitePlace.2.2 2 two_ne_zero
  have hvf : infinitePlace.1 H.fRat = WithZero.exp (2 * (g : ℤ) + 1) :=
    H.infinitePlace_fRat
  have hvf' : infinitePlace.1 (algebraMap _ _ H.poly.derivative) ≤
      WithZero.exp (2 * (g : ℤ)) := by
    by_cases h0 : H.poly.derivative = 0
    · simp [h0]
    · have hv : infinitePlace.1 (algebraMap _ _ H.poly.derivative) =
          WithZero.exp (H.poly.derivative.natDegree : ℤ) :=
        RatFunc.inftyValuation.polynomial AlgebraicNumbers h0
      rw [hv, WithZero.exp_le_exp]
      have hdeg := Polynomial.natDegree_derivative_le H.poly
      rw [H.natDegree_eq] at hdeg
      omega
  rw [H.two_mul_hyperY_mul_hyperDeriv, H.hyperInfPlace_ofRat_add_mul_Y]
  refine max_le ?_ ?_
  · have h1 : infinitePlace.1
        (2 * ratFuncDeriv AlgebraicNumbers (H.coordB u) * H.fRat +
          H.coordB u * algebraMap _ _ H.poly.derivative) ≤ WithZero.exp ((g : ℤ) - 1) := by
      refine le_trans (infinitePlace.1.map_add _ _) (max_le ?_ ?_)
      · rw [infinitePlace.1.map_mul, infinitePlace.1.map_mul, hv2, one_mul, hvf]
        calc infinitePlace.1 (ratFuncDeriv _ (H.coordB u)) * WithZero.exp (2 * (g : ℤ) + 1)
            ≤ WithZero.exp (-((g : ℤ) + 2)) * WithZero.exp (2 * (g : ℤ) + 1) :=
              mul_le_mul' hb'_le (le_refl _)
          _ = WithZero.exp ((g : ℤ) - 1) := by
              rw [← WithZero.exp_add]; congr 1; ring
      · rw [infinitePlace.1.map_mul]
        calc infinitePlace.1 (H.coordB u) * infinitePlace.1 (algebraMap _ _ H.poly.derivative)
            ≤ WithZero.exp (-((g : ℤ) + 1)) * WithZero.exp (2 * (g : ℤ)) :=
              mul_le_mul' hb_le hvf'
          _ = WithZero.exp ((g : ℤ) - 1) := by
              rw [← WithZero.exp_add]; congr 1; ring
    calc infinitePlace.1 _ ^ 2
        ≤ (WithZero.exp ((g : ℤ) - 1)) ^ 2 := pow_le_pow_left' h1 2
      _ = WithZero.exp (2 * (g : ℤ) - 2) := by
          rw [exp_npow_eq]; congr 1; ring
  · rw [infinitePlace.1.map_mul, hv2, one_mul]
    calc infinitePlace.1 (ratFuncDeriv _ (H.coordA u)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1)
        ≤ (WithZero.exp (-2)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) :=
          mul_le_mul' (pow_le_pow_left' ha'_le 2) (le_refl _)
      _ = WithZero.exp (2 * (g : ℤ) - 3) := by
          rw [exp_npow_eq, ← WithZero.exp_add]; congr 1; ring
      _ ≤ WithZero.exp (2 * (g : ℤ) - 2) := WithZero.exp_le_exp.mpr (by omega)

private theorem exists_nat_mul_exp_neg_le_one (v₁ v₂ : ℤᵐ⁰) :
    ∃ n : ℕ, v₁ * WithZero.exp (-(n : ℤ)) ≤ 1 ∧
      v₂ * WithZero.exp (-((n : ℤ) + 1)) ≤ 1 := by
  have hbound : ∀ v : ℤᵐ⁰, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → v * WithZero.exp (-(n : ℤ)) ≤ 1 := by
    intro v
    by_cases hv0 : v = 0
    · exact ⟨0, fun _ _ => by simp [hv0]⟩
    · lift v to Multiplicative ℤ using hv0 with m
      refine ⟨(Multiplicative.toAdd m).toNat, fun n hn => ?_⟩
      have hcoe : (WithZero.coe m : ℤᵐ⁰) = WithZero.exp (Multiplicative.toAdd m) := rfl
      rw [hcoe, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
  obtain ⟨N₁, hN₁⟩ := hbound v₁
  obtain ⟨N₂, hN₂⟩ := hbound v₂
  refine ⟨max N₁ N₂, hN₁ _ (le_max_left _ _), ?_⟩
  have hle : WithZero.exp (-(((max N₁ N₂ : ℕ) : ℤ) + 1)) ≤
      WithZero.exp (-((max N₁ N₂ : ℕ) : ℤ)) :=
    WithZero.exp_le_exp.mpr (by omega)
  exact (mul_le_mul' (le_refl v₂) hle).trans (hN₂ _ (le_max_right _ _))

theorem hyperSplitPlace_hyperY_eq_one (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) :
    (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY = 1 := by
  let w := H.hyperSplitPlace α β hβ0 hfα
  have hlt : w.1 (H.hyperY - H.ofPoly (Polynomial.C β)) < 1 :=
    H.hyperSplitPlace_sub_beta_lt_one hβ0 hfα
  have hβ1 : w.1 (H.ofPoly (Polynomial.C β)) = 1 := by
    change w.1 (algebraMap AlgebraicNumbers (HyperField H) β) = 1
    exact w.2.2 β hβ0
  have heq : H.hyperY = (H.hyperY - H.ofPoly (Polynomial.C β)) + H.ofPoly (Polynomial.C β) := by
    ring
  rw [heq, w.1.map_add_eq_of_lt_right (hβ1.symm ▸ hlt), hβ1]

theorem hyperSplitPlace_hyperY_add_hensel_eq_one (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (n : ℕ) :
    (H.hyperSplitPlace α β hβ0 hfα).1
      (H.hyperY + H.ofPoly (henselSqrtPoly H.poly α β n)) = 1 := by
  let w := H.hyperSplitPlace α β hβ0 hfα
  let P := henselSqrtPoly H.poly α β n
  have hlt1 : w.1 (H.hyperY - H.ofPoly (Polynomial.C β)) < 1 :=
    H.hyperSplitPlace_sub_beta_lt_one hβ0 hfα
  have hlt2 : w.1 (H.hyperY - H.ofPoly P) < 1 := by
    calc w.1 (H.hyperY - H.ofPoly P)
        ≤ WithZero.exp (-((n : ℤ) + 1)) := H.hyperSplitPlace_sub_hensel_le hβ0 hfα n
      _ < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hv2 : w.1 (2 : HyperField H) = 1 := by
    have h2 : (2 : HyperField H) = algebraMap AlgebraicNumbers (HyperField H) 2 :=
      (map_ofNat (algebraMap AlgebraicNumbers (HyperField H)) 2).symm
    rw [h2]
    exact w.2.2 2 two_ne_zero
  have hv2β : w.1 (H.ofPoly (Polynomial.C (2 * β))) = 1 := by
    change w.1 (algebraMap AlgebraicNumbers (HyperField H) (2 * β)) = 1
    exact w.2.2 (2 * β) (mul_ne_zero two_ne_zero hβ0)
  let err : HyperField H :=
    2 * (H.hyperY - H.ofPoly (Polynomial.C β)) - (H.hyperY - H.ofPoly P)
  have herr_lt : w.1 err < 1 := by
    dsimp only [err]
    refine lt_of_le_of_lt (w.1.map_sub _ _) (max_lt ?_ hlt2)
    rw [w.1.map_mul, hv2, one_mul]
    exact hlt1
  have hid : H.hyperY + H.ofPoly P = err + H.ofPoly (Polynomial.C (2 * β)) := by
    dsimp only [err, ofPoly]
    simp only [map_mul, map_ofNat]
    ring
  rw [hid, w.1.map_add_eq_of_lt_right (hv2β.symm ▸ herr_lt), hv2β]

theorem hyperSplitPlace_two_mul_Y_mul_hyperDeriv_le_one (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) {u : HyperField H}
    (hu : (H.hyperSplitPlace α β hβ0 hfα).1 u ≤ 1) :
    (H.hyperSplitPlace α β hβ0 hfα).1 ((2 : HyperField H) * H.hyperY * H.hyperDeriv u) ≤ 1 := by
  let w := H.hyperSplitPlace α β hβ0 hfα
  let a := H.coordA u
  let b := H.coordB u
  obtain ⟨n, hbn, hb'n⟩ :=
    exists_nat_mul_exp_neg_le_one ((finitePlace α).1 b)
      ((finitePlace α).1 (ratFuncDeriv AlgebraicNumbers b))
  let P := henselSqrtPoly H.poly α β n
  let r : RatFunc AlgebraicNumbers := a + b * algebraMap _ _ P
  have hu_eq : u = H.ofRat r + H.ofRat b * (H.hyperY - H.ofPoly P) := by
    conv_lhs => rw [H.hyper_decomp u]
    dsimp only [a, b, r, ofPoly]
    simp only [map_add, map_mul]
    ring
  have hhen_le : w.1 (H.hyperY - H.ofPoly P) ≤ WithZero.exp (-((n : ℤ) + 1)) :=
    H.hyperSplitPlace_sub_hensel_le hβ0 hfα n
  have hrem_le : w.1 (H.ofRat b * (H.hyperY - H.ofPoly P)) ≤ 1 := by
    rw [w.1.map_mul]
    have hvb : w.1 (H.ofRat b) = (finitePlace α).1 b := H.hyperSplitPlace_ofRat hβ0 hfα b
    rw [hvb]
    have hexp_le : WithZero.exp (-((n : ℤ) + 1)) ≤ WithZero.exp (-(n : ℤ)) :=
      WithZero.exp_le_exp.mpr (by omega)
    exact (mul_le_mul' (le_refl _) (hhen_le.trans hexp_le)).trans hbn
  have hvr_le : (finitePlace α).1 r ≤ 1 := by
    have hsub : H.ofRat r = u - H.ofRat b * (H.hyperY - H.ofPoly P) := by
      rw [hu_eq]; ring
    have hw_r : w.1 (H.ofRat r) ≤ 1 := by
      rw [hsub]
      exact (w.1.map_sub _ _).trans (max_le hu hrem_le)
    rwa [H.hyperSplitPlace_ofRat hβ0 hfα r] at hw_r
  have hvr'_le : (finitePlace α).1 (ratFuncDeriv AlgebraicNumbers r) ≤ 1 :=
    finitePlace_ratFuncDeriv_le_one α hvr_le
  -- Bound w(hyperDeriv (hyperY - ofPoly P)) ≤ exp (-n)
  have hder_hen_le : w.1 (H.hyperDeriv (H.hyperY - H.ofPoly P)) ≤ WithZero.exp (-(n : ℤ)) := by
    obtain ⟨G, hG⟩ := (henselSqrtPoly_spec hβ0 hfα n).2
    have hprod_eq : (H.hyperY - H.ofPoly P) * (H.hyperY + H.ofPoly P) =
        H.ofPoly (H.poly - P ^ 2) := by
      have hsub : H.hyperY ^ 2 - (H.ofPoly P) ^ 2 = H.ofPoly (H.poly - P ^ 2) := by
        dsimp only [ofPoly]
        rw [H.hyperY_sq, map_sub, map_sub, map_pow, map_pow]
        rfl
      calc (H.hyperY - H.ofPoly P) * (H.hyperY + H.ofPoly P)
          = H.hyperY ^ 2 - (H.ofPoly P) ^ 2 := by ring
        _ = H.ofPoly (H.poly - P ^ 2) := hsub
    have hder_prod := congrArg H.hyperDeriv hprod_eq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hder_prod
    have hrhs_der : H.hyperDeriv (H.ofPoly (H.poly - P ^ 2)) =
        H.ofPoly (H.poly - P ^ 2).derivative := H.hyperDerivFun_ofPoly _
    rw [hrhs_der] at hder_prod
    have hdvd_der : (Polynomial.X - Polynomial.C α) ^ n ∣ (H.poly - P ^ 2).derivative := by
      rw [hG, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one]
      refine dvd_add ?_ ?_
      · refine dvd_mul_of_dvd_left ?_ G
        refine ⟨Polynomial.C ((n + 1 : ℕ) : AlgebraicNumbers), ?_⟩
        have hexp : n + 1 - 1 = n := by omega
        simp only [hexp, mul_comm]
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ n)) G.derivative
    have hrhs_le : w.1 (H.ofPoly (H.poly - P ^ 2).derivative) ≤ WithZero.exp (-(n : ℤ)) := by
      dsimp only [w, ofPoly]
      rw [H.hyperSplitPlace_ofRat]
      exact finitePlace_poly_le_of_pow_dvd hdvd_der
    have hvy_eq1 : w.1 H.hyperY = 1 := H.hyperSplitPlace_hyperY_eq_one α β hβ0 hfα
    have hv2_eq1 : w.1 (2 : HyperField H) = 1 := by
      have h2 : (2 : HyperField H) = algebraMap AlgebraicNumbers (HyperField H) 2 :=
        (map_ofNat (algebraMap AlgebraicNumbers (HyperField H)) 2).symm
      rw [h2]
      exact w.2.2 2 two_ne_zero
    have hder_plus_le : w.1 (H.hyperDeriv (H.hyperY + H.ofPoly P)) ≤ 1 := by
      rw [map_add]
      change w.1 (H.hyperDerivFun H.hyperY + H.hyperDerivFun (H.ofPoly P)) ≤ 1
      rw [H.hyperDerivFun_hyperY, H.hyperDerivFun_ofPoly]
      refine (w.1.map_add _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_div, w.1.map_mul, hv2_eq1, hvy_eq1, one_mul, div_one]
        dsimp only [w, ofPoly]
        rw [H.hyperSplitPlace_ofRat]
        exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) _
      · dsimp only [w, ofPoly]
        rw [H.hyperSplitPlace_ofRat]
        exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) _
    have hterm1_le : w.1 ((H.hyperY - H.ofPoly P) * H.hyperDeriv (H.hyperY + H.ofPoly P)) ≤
        WithZero.exp (-(n : ℤ)) := by
      rw [w.1.map_mul]
      calc w.1 (H.hyperY - H.ofPoly P) * w.1 (H.hyperDeriv (H.hyperY + H.ofPoly P))
          ≤ WithZero.exp (-((n : ℤ) + 1)) * 1 := mul_le_mul' hhen_le hder_plus_le
        _ = WithZero.exp (-((n : ℤ) + 1)) := mul_one _
        _ ≤ WithZero.exp (-(n : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    have hterm2_eq : (H.hyperY + H.ofPoly P) * H.hyperDeriv (H.hyperY - H.ofPoly P) =
        H.ofPoly (H.poly - P ^ 2).derivative -
          (H.hyperY - H.ofPoly P) * H.hyperDeriv (H.hyperY + H.ofPoly P) :=
      eq_sub_of_add_eq' hder_prod
    have hprod_le : w.1 ((H.hyperY + H.ofPoly P) * H.hyperDeriv (H.hyperY - H.ofPoly P)) ≤
        WithZero.exp (-(n : ℤ)) := by
      rw [hterm2_eq]
      exact (w.1.map_sub _ _).trans (max_le hrhs_le hterm1_le)
    rw [w.1.map_mul, H.hyperSplitPlace_hyperY_add_hensel_eq_one α β hβ0 hfα n, one_mul] at hprod_le
    exact hprod_le
  -- Conclude w(hyperDeriv u) ≤ 1 and w(2 * hyperY * hyperDeriv u) ≤ 1
  have hder_u_le : w.1 (H.hyperDeriv u) ≤ 1 := by
    have hdu : H.hyperDeriv u =
        H.ofRat (ratFuncDeriv AlgebraicNumbers r) +
          (H.ofRat b * H.hyperDeriv (H.hyperY - H.ofPoly P) +
            (H.hyperY - H.ofPoly P) * H.ofRat (ratFuncDeriv AlgebraicNumbers b)) := by
      conv_lhs => rw [hu_eq]
      rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hdr : H.hyperDeriv (H.ofRat r) = H.ofRat (ratFuncDeriv AlgebraicNumbers r) :=
        H.hyperDerivFun_ofRat r
      have hdb : H.hyperDeriv (H.ofRat b) = H.ofRat (ratFuncDeriv AlgebraicNumbers b) :=
        H.hyperDerivFun_ofRat b
      rw [hdr, hdb]
    rw [hdu]
    refine (w.1.map_add _ _).trans (max_le ?_ ((w.1.map_add _ _).trans (max_le ?_ ?_)))
    · dsimp only [w]; rw [H.hyperSplitPlace_ofRat]; exact hvr'_le
    · rw [w.1.map_mul]
      have hvb : w.1 (H.ofRat b) = (finitePlace α).1 b := H.hyperSplitPlace_ofRat hβ0 hfα b
      rw [hvb]
      exact (mul_le_mul' (le_refl _) hder_hen_le).trans hbn
    · rw [mul_comm, w.1.map_mul]
      have hvb' : w.1 (H.ofRat (ratFuncDeriv AlgebraicNumbers b)) =
          (finitePlace α).1 (ratFuncDeriv AlgebraicNumbers b) :=
        H.hyperSplitPlace_ofRat hβ0 hfα _
      rw [hvb']
      exact (mul_le_mul' (le_refl _) hhen_le).trans hb'n
  rw [w.1.map_mul, w.1.map_mul]
  have hv2 : w.1 (2 : HyperField H) = 1 := by
    have h2 : (2 : HyperField H) = algebraMap AlgebraicNumbers (HyperField H) 2 :=
      (map_ofNat (algebraMap AlgebraicNumbers (HyperField H)) 2).symm
    rw [h2]
    exact w.2.2 2 two_ne_zero
  rw [hv2, H.hyperSplitPlace_hyperY_eq_one α β hβ0 hfα, one_mul, one_mul]
  exact hder_u_le

set_option maxHeartbeats 600000 in
/-- **Universal Kähler Differential Genus Upper Bound `C.genus ≤ g`**:
for every `C : SmoothCurve AlgebraicNumbers` whose function field is `AlgebraicNumbers`-algebra
isomorphic to `HyperField H` (`H : OddHyperPoly g`), `C.genus ≤ g`. -/
theorem smoothCurve_genus_le_of_algEquiv_hyperField (C : SmoothCurve AlgebraicNumbers)
    (e : C.field ≃ₐ[AlgebraicNumbers] HyperField H) :
    C.genus ≤ g := by
  -- Map `ω ∈ Ω[C.field⁄AlgebraicNumbers]` to `2 * y * e (liftKaehlerDifferential ω) ∈ HyperField H`
  let ΦC : Ω[C.field⁄AlgebraicNumbers] →ₗ[AlgebraicNumbers] C.field :=
    ((H.pulledHyperDeriv e).liftKaehlerDifferential).restrictScalars AlgebraicNumbers
  let mult2Y : HyperField H →ₗ[AlgebraicNumbers] HyperField H :=
    { toFun := fun z => (2 : HyperField H) * H.hyperY * z
      map_add' := fun z₁ z₂ => mul_add _ z₁ z₂
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        ring }
  let Ψ : Ω[C.field⁄AlgebraicNumbers] →ₗ[AlgebraicNumbers] HyperField H :=
    mult2Y.comp (e.toLinearMap.comp ΦC)
  have hΨ_inj : Function.Injective Ψ := by
    intro ω₁ ω₂ hEq
    have h1 : e (ΦC ω₁) = e (ΦC ω₂) :=
      mul_left_cancel₀ H.two_mul_hyperY_ne_zero hEq
    exact H.injective_lift_pulledHyperDeriv e (e.injective h1)
  -- Show `Ψ '' C.forms` lies in the `g`-dimensional image of `degreeLT AlgebraicNumbers g`
  let polyEmbed : Polynomial.degreeLT AlgebraicNumbers g →ₗ[AlgebraicNumbers] HyperField H :=
    { toFun := fun P => H.ofPoly P.1
      map_add' := fun P₁ P₂ => by
        dsimp only [ofPoly]
        change H.ofRat (algebraMap _ _ (P₁.1 + P₂.1)) = _
        rw [map_add, map_add]
      map_smul' := fun c P => H.ofPoly_smul c P.1 }
  have hsub : Submodule.map Ψ C.forms ≤ LinearMap.range polyEmbed := by
    rintro _ ⟨ω, hω, rfl⟩
    -- First show `w (Ψ ω) ≤ 1` at every finite place `w ≠ H.hyperInfPlace`
    have hval_bound : ∀ (w : Place (HyperField H)) (B : ℤᵐ⁰),
        (∀ u : HyperField H, w.1 u ≤ 1 →
          w.1 ((2 : HyperField H) * H.hyperY * H.hyperDeriv u) ≤ B) →
        w.1 (Ψ ω) ≤ B := by
      intro w B hB
      let wC : Place C.field := placeEquivOfAlgEquiv e.symm w
      have hF : ∀ a : AlgebraicNumbers, algebraMap AlgebraicNumbers C.field a ∈ wC.1.valuationSubring := by
        intro a
        change wC.1 (algebraMap AlgebraicNumbers C.field a) ≤ 1
        by_cases ha : a = 0
        · simp [ha]
        · rw [wC.2.2 a ha]
      have hmem := smoothCurve_forms_le_formsOn_valuationSubring C wC.1.valuationSubring hF hω
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨c, hc, u, hu, rfl⟩
        have hc' : w.1 (e c) ≤ 1 := by
          change wC.1 c ≤ 1 at hc
          exact hc
        have hu' : w.1 (e u) ≤ 1 := by
          change wC.1 u ≤ 1 at hu
          exact hu
        have hΨ_gen : Ψ (c • KaehlerDifferential.D AlgebraicNumbers C.field u) =
            e c * ((2 : HyperField H) * H.hyperY * H.hyperDeriv (e u)) := by
          dsimp only [Ψ, mult2Y, ΦC, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
            LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk]
          have hsm : ((H.pulledHyperDeriv e).liftKaehlerDifferential)
              (c • KaehlerDifferential.D AlgebraicNumbers C.field u) =
              c * H.pulledHyperDeriv e u := by
            rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
          rw [hsm, map_mul, H.pulledHyperDeriv_apply, e.apply_symm_apply]
          change (2 : HyperField H) * H.hyperY * (e c * H.hyperDerivFun (e u)) =
            e c * ((2 : HyperField H) * H.hyperY * H.hyperDerivFun (e u))
          ring
        rw [hΨ_gen, w.1.map_mul]
        calc w.1 (e c) * w.1 ((2 : HyperField H) * H.hyperY * H.hyperDeriv (e u))
            ≤ 1 * B := mul_le_mul' hc' (hB (e u) hu')
          _ = B := one_mul B
      · simp
      · intro x y _ _ hx hy
        rw [map_add]
        exact (w.1.map_add _ _).trans (max_le hx hy)
      · intro a x _ hx
        rw [map_smul, Algebra.smul_def, w.1.map_mul]
        by_cases ha : a = 0
        · simp [ha]
        · rw [w.2.2 a ha, one_mul]; exact hx
    have hfin : ∀ w : Place (HyperField H), w ≠ H.hyperInfPlace → w.1 (Ψ ω) ≤ 1 := by
      intro w hw
      rcases H.hyperPlace_classification w with rfl | ⟨α, hα, rfl⟩ | ⟨α, β, hβ0, hfα, rfl⟩
      · exact False.elim (hw rfl)
      · exact hval_bound _ 1 (fun _ hu => H.hyperRamPlace_two_mul_Y_mul_hyperDeriv_le_one α hα hu)
      · exact hval_bound _ 1
          (fun _ hu => H.hyperSplitPlace_two_mul_Y_mul_hyperDeriv_le_one α β hβ0 hfα hu)
    have hinf : H.hyperInfPlace.1 (Ψ ω) ≤ WithZero.exp (2 * (g : ℤ) - 2) :=
      hval_bound _ _ (fun _ hu => H.hyperInfPlace_two_mul_Y_mul_hyperDeriv_le_exp hu)
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := (H.mem_poly_coords_iff_forall_finite_le_one (Ψ ω)).mp hfin
    rw [H.hyperInfPlace_apply, ← hA, ← hB] at hinf
    have hB0 : B = 0 := by
      by_contra hB_ne
      have hvB : infinitePlace.1 (algebraMap _ _ B) = WithZero.exp (B.natDegree : ℤ) :=
        RatFunc.inftyValuation.polynomial AlgebraicNumbers hB_ne
      have hle := (le_max_right _ _).trans hinf
      rw [hvB, exp_npow_eq, ← WithZero.exp_add, WithZero.exp_le_exp] at hle
      omega
    have hA_mem : A ∈ Polynomial.degreeLT AlgebraicNumbers g := by
      rw [Polynomial.mem_degreeLT]
      by_cases hA_ne : A = 0
      · subst hA_ne
        cases g with
        | zero => simp
        | succ m => exact WithBot.bot_lt_coe _
      · have hvA : infinitePlace.1 (algebraMap _ _ A) = WithZero.exp (A.natDegree : ℤ) :=
          RatFunc.inftyValuation.polynomial AlgebraicNumbers hA_ne
        have hle := (le_max_left _ _).trans hinf
        rw [hvA, exp_npow_eq, WithZero.exp_le_exp] at hle
        rw [Polynomial.degree_eq_natDegree hA_ne]
        norm_cast
        omega
    refine ⟨⟨A, hA_mem⟩, ?_⟩
    dsimp only [polyEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [H.hyper_decomp (Ψ ω), ← hA, ← hB, hB0]
    simp [ofPoly]
  let _ : Module.Finite AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers g) :=
    Module.Finite.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers g)
  let _ : Module.Finite AlgebraicNumbers (LinearMap.range polyEmbed) :=
    Module.Finite.range polyEmbed
  have hfin_eq : finrank AlgebraicNumbers C.forms =
      finrank AlgebraicNumbers (Submodule.map Ψ C.forms) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ψ hΨ_inj C.forms)
  have hle1 : finrank AlgebraicNumbers (Submodule.map Ψ C.forms) ≤
      finrank AlgebraicNumbers (LinearMap.range polyEmbed) :=
    Submodule.finrank_mono hsub
  have hle2 : finrank AlgebraicNumbers (LinearMap.range polyEmbed) ≤
      finrank AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers g) :=
    LinearMap.finrank_range_le polyEmbed
  have hdeg_dim : finrank AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers g) = g := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis AlgebraicNumbers g),
      Fintype.card_fin]
  change finrank AlgebraicNumbers C.forms ≤ g
  omega

end OddHyperPoly

/-! ## 4. Two-chart affine hyperelliptic `SmoothCurve AlgebraicNumbers` and `(hyperSmoothCurve H).genus = g` -/

theorem irreducibleSpace_of_open_union {Y : Type*} [TopologicalSpace Y]
    {W₀ W₁ : Set Y} (hopen₀ : IsOpen W₀) (_hopen₁ : IsOpen W₁)
    (hpre₀ : IsPreirreducible W₀) (hpre₁ : IsPreirreducible W₁)
    (hcov : W₀ ∪ W₁ = Set.univ) (hinter : (W₀ ∩ W₁).Nonempty) :
    IrreducibleSpace Y := by
  have hpre : IsPreirreducible (Set.univ : Set Y) := by
    intro O₁ O₂ hO₁ hO₂ hne₁ hne₂
    obtain ⟨y₁, _, hy₁⟩ := hne₁
    obtain ⟨y₂, _, hy₂⟩ := hne₂
    have hmeet₀ : ∀ {O : Set Y}, IsOpen O → O.Nonempty → (W₀ ∩ O).Nonempty := by
      intro O hO ⟨y, hy⟩
      have hyu : y ∈ W₀ ∪ W₁ := hcov.symm ▸ Set.mem_univ y
      rcases hyu with hyW₀ | hyW₁
      · exact ⟨y, hyW₀, hy⟩
      · obtain ⟨z, _, hzW₀, hzO⟩ :=
          hpre₁ W₀ O hopen₀ hO ⟨hinter.some, hinter.some_mem.2, hinter.some_mem.1⟩ ⟨y, hyW₁, hy⟩
        exact ⟨z, hzW₀, hzO⟩
    obtain ⟨z, _, hz₁, hz₂⟩ :=
      hpre₀ O₁ O₂ hO₁ hO₂ (hmeet₀ hO₁ ⟨y₁, hy₁⟩) (hmeet₀ hO₂ ⟨y₂, hy₂⟩)
    exact ⟨z, Set.mem_univ z, hz₁, hz₂⟩
  exact { isPreirreducible_univ := hpre, toNonempty := ⟨hinter.some⟩ }

noncomputable section

def chartRel {k : Type} [Field k] (h : k[X]) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 - h.eval₂ MvPolynomial.C (MvPolynomial.X 0)

def chartRelFn {k : Type} [Field k] (h : k[X]) : Unit → MvPolynomial (Fin 2) k :=
  fun _ => chartRel h

abbrev ChartRing {k : Type} [Field k] (h : k[X]) : Type :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span (Set.range (chartRelFn h))

def cX {k : Type} [Field k] (h : k[X]) : ChartRing h :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

def cY {k : Type} [Field k] (h : k[X]) : ChartRing h :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

theorem mk_eval₂_X0 {k : Type} [Field k] (h q : k[X]) :
    Ideal.Quotient.mk (Ideal.span (Set.range (chartRelFn h)))
      (q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = Polynomial.aeval (cX h) q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      rw [Polynomial.eval₂_add, map_add, map_add, hp₁, hp₂]
  | monomial n a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
      rfl

theorem cY_sq {k : Type} [Field k] (h : k[X]) :
    (cY h) ^ 2 = Polynomial.aeval (cX h) h := by
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (chartRelFn h))) (chartRel h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(), rfl⟩)
  change Ideal.Quotient.mk _ (MvPolynomial.X 1 ^ 2 - h.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = 0
    at h0
  rw [map_sub, sub_eq_zero, mk_eval₂_X0, map_pow] at h0
  exact h0

theorem chartRing_algHom_ext {k : Type} [Field k] {h : k[X]} {B : Type*} [CommRing B]
    [Algebra k B] {φ₁ φ₂ : ChartRing h →ₐ[k] B}
    (hx : φ₁ (cX h) = φ₂ (cX h)) (hy : φ₁ (cY h) = φ₂ (cY h)) :
    φ₁ = φ₂ := by
  let qmk : MvPolynomial (Fin 2) k →ₐ[k] ChartRing h := Ideal.Quotient.mkₐ k _
  suffices φ₁.comp qmk = φ₂.comp qmk by
    ext z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun this p
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

def chartRingLift {k : Type} [Field k] (h : k[X]) {B : Type*} [CommRing B] [Algebra k B]
    (x y : B) (hy : y ^ 2 = Polynomial.aeval x h) :
    ChartRing h →ₐ[k] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (chartRelFn h)))
    (MvPolynomial.aeval ![x, y]) <| by
      have hev_all : ∀ q : k[X],
          MvPolynomial.aeval ![x, y] (q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
            Polynomial.aeval x q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
            rw [Polynomial.eval₂_add, map_add, map_add, hp₁, hp₂]
        | monomial n a =>
            simp [Polynomial.eval₂_monomial, Polynomial.aeval_monomial]
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨⟨⟩, rfl⟩
        dsimp only [chartRelFn, chartRel]
        rw [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          hev_all h, hy, sub_self]
      · exact map_zero _
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro r a _ ha; rw [Algebra.smul_def, map_mul, ha, mul_zero]

@[simp]
theorem chartRingLift_cX {k : Type} [Field k] (h : k[X]) {B : Type*} [CommRing B] [Algebra k B]
    (x y : B) (hy : y ^ 2 = Polynomial.aeval x h) :
    chartRingLift h x y hy (cX h) = x := by
  change MvPolynomial.aeval ![x, y] (MvPolynomial.X 0) = x
  simp

@[simp]
theorem chartRingLift_cY {k : Type} [Field k] (h : k[X]) {B : Type*} [CommRing B] [Algebra k B]
    (x y : B) (hy : y ^ 2 = Polynomial.aeval x h) :
    chartRingLift h x y hy (cY h) = y := by
  change MvPolynomial.aeval ![x, y] (MvPolynomial.X 1) = y
  simp

theorem pderiv0_eval₂_X0 {k : Type} [Field k] (p : k[X]) :
    MvPolynomial.pderiv (0 : Fin 2) (p.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) =
      p.derivative.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      rw [Polynomial.eval₂_add, Polynomial.derivative_add, Polynomial.eval₂_add, map_add, hp₁, hp₂]
  | monomial n a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
      cases n with
      | zero => simp
      | succ n =>
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
            Derivation.leibniz_pow]
          simp [Pi.single_eq_same, smul_eq_mul, mul_comm, mul_assoc]

theorem pderiv1_eval₂_X0 {k : Type} [Field k] (p : k[X]) :
    MvPolynomial.pderiv (1 : Fin 2) (p.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      rw [Polynomial.eval₂_add, map_add, hp₁, hp₂, add_zero]
  | monomial n a =>
      simp only [Polynomial.eval₂_monomial]
      cases n with
      | zero => simp
      | succ n =>
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
            Derivation.leibniz_pow]
          simp

theorem isStandardSmooth_away_twoY {k : Type} [Field k] (h : k[X]) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away (2 * cY h)) := by
  have hinj1 : Function.Injective (fun _ : Unit => (1 : Fin 2)) :=
    fun a b _ => Subsingleton.elim a b
  let P₁ : Algebra.PreSubmersivePresentation k (ChartRing h) (Fin 2) Unit :=
    Algebra.PreSubmersivePresentation.naive (v := chartRelFn h) (fun _ => (1 : Fin 2)) hinj1
  let Q₁ : Algebra.PreSubmersivePresentation (ChartRing h)
      (Localization.Away (2 * cY h)) Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway (Localization.Away (2 * cY h)) (2 * cY h)
  have hP₁_jac : P₁.jacobian = 2 * cY h := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique]
    dsimp only [P₁]
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
    dsimp only [chartRelFn, chartRel]
    rw [map_sub, pderiv1_eval₂_X0, sub_zero, Derivation.leibniz_pow]
    simp [cY, two_mul]
  have hQ₁_jac : Q₁.jacobian = algebraMap (ChartRing h) (Localization.Away (2 * cY h)) (2 * cY h) :=
    Algebra.PreSubmersivePresentation.localizationAway_jacobian _
  let SP : Algebra.SubmersivePresentation k (Localization.Away (2 * cY h))
      (Unit ⊕ Fin 2) (Unit ⊕ Unit) :=
    { toPreSubmersivePresentation := Q₁.comp P₁
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def, hP₁_jac, hQ₁_jac]
        have hu : IsUnit (algebraMap (ChartRing h) (Localization.Away (2 * cY h)) (2 * cY h)) :=
          IsLocalization.Away.algebraMap_isUnit (2 * cY h)
        exact hu.mul hu }
  refine SP.isStandardSmoothOfRelativeDimension ?_
  simp [Algebra.Presentation.dimension]

theorem isStandardSmooth_away_derivX {k : Type} [Field k] (h : k[X]) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k
      (Localization.Away (Polynomial.aeval (cX h) h.derivative)) := by
  have hinj0 : Function.Injective (fun _ : Unit => (0 : Fin 2)) :=
    fun a b _ => Subsingleton.elim a b
  let P₀ : Algebra.PreSubmersivePresentation k (ChartRing h) (Fin 2) Unit :=
    Algebra.PreSubmersivePresentation.naive (v := chartRelFn h) (fun _ => (0 : Fin 2)) hinj0
  let t : ChartRing h := Polynomial.aeval (cX h) h.derivative
  let Q₀ : Algebra.PreSubmersivePresentation (ChartRing h) (Localization.Away t) Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway (Localization.Away t) t
  have hP₀_jac : P₀.jacobian = -t := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique]
    dsimp only [P₀]
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
    dsimp only [chartRelFn, chartRel]
    have hp0 : MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.X (1 : Fin 2) ^ 2 - h.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
        -h.derivative.eval₂ MvPolynomial.C (MvPolynomial.X 0) := by
      rw [map_sub, Derivation.leibniz_pow, pderiv0_eval₂_X0]
      simp
    rw [hp0, Algebra.Generators.algebraMap_apply, map_neg]
    congr 1
    have hval0 : MvPolynomial.aeval (R := k) P₀.val (MvPolynomial.X (0 : Fin 2)) = cX h := by
      simp [P₀, cX]
    have hev : ∀ q : k[X],
        MvPolynomial.aeval (R := k) P₀.val (q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
          Polynomial.aeval (cX h) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
          rw [Polynomial.eval₂_add, map_add, map_add, hp₁, hp₂]
      | monomial n a =>
          simp only [Polynomial.eval₂_monomial, Polynomial.aeval_monomial, map_mul, map_pow, hval0]
          simp
    exact hev h.derivative
  have hQ₀_jac : Q₀.jacobian = algebraMap (ChartRing h) (Localization.Away t) t :=
    Algebra.PreSubmersivePresentation.localizationAway_jacobian _
  let SP : Algebra.SubmersivePresentation k (Localization.Away t)
      (Unit ⊕ Fin 2) (Unit ⊕ Unit) :=
    { toPreSubmersivePresentation := Q₀.comp P₀
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def, hP₀_jac, hQ₀_jac, map_neg, neg_mul]
        have hu : IsUnit (algebraMap (ChartRing h) (Localization.Away t) t) :=
          IsLocalization.Away.algebraMap_isUnit t
        exact (hu.mul hu).neg }
  refine SP.isStandardSmoothOfRelativeDimension ?_
  simp [Algebra.Presentation.dimension]

theorem smoothOfRelDim1_chart {k : Type} [Field k] [CharZero k] (h : k[X])
    (hcop : IsCoprime h h.derivative) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing h)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine ⟨{2 * cY h, Polynomial.aeval (cX h) h.derivative}, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    obtain ⟨a, b, hab⟩ := hcop
    have hab_ev := congrArg (Polynomial.aeval (cX h)) hab
    simp only [map_add, map_mul, map_one, ← cY_sq h] at hab_ev
    have h1 : (1 : ChartRing h) =
        (algebraMap k (ChartRing h) (2⁻¹ ^ 2) * Polynomial.aeval (cX h) a * (2 * cY h)) *
          (2 * cY h) +
        Polynomial.aeval (cX h) b * Polynomial.aeval (cX h) h.derivative := by
      rw [← hab_ev]
      have h2inv : algebraMap k (ChartRing h) (2⁻¹ ^ 2) * 4 = 1 := by
        rw [← map_ofNat (algebraMap k (ChartRing h)) 4, ← map_mul]
        norm_num
      linear_combination (Polynomial.aeval (cX h) a * (cY h) ^ 2) * h2inv.symm
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rw [CommRingCat.hom_ofHom, ← IsScalarTower.algebraMap_eq k (ChartRing h) (Localization.Away t),
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    rcases ht with rfl | rfl
    · exact isStandardSmooth_away_twoY h
    · exact isStandardSmooth_away_derivX h

end

noncomputable section

/-- Quadratic polynomial `Y² - C h_K ∈ K[X][Y]`. -/
def quadChartPoly {K : Type} [Field K] (h_K : K[X]) : K[X][X] :=
  Polynomial.X ^ 2 - Polynomial.C h_K

theorem quadChartPoly_monic {K : Type} [Field K] (h_K : K[X]) :
    (quadChartPoly h_K).Monic := by
  dsimp only [quadChartPoly]
  exact Polynomial.monic_X_pow_sub_C h_K (by decide)

theorem quadChartPoly_degree {K : Type} [Field K] (h_K : K[X]) :
    (quadChartPoly h_K).degree = 2 := by
  dsimp only [quadChartPoly]
  exact Polynomial.degree_X_pow_sub_C (by decide) h_K

abbrev AdjoinChart (K : Type) [Field K] (h_K : K[X]) : Type :=
  AdjoinRoot (quadChartPoly h_K)

theorem adjoinChart_of_add_mul_root_eq_zero {K : Type} [Field K] {h_K : K[X]}
    {a b : K[X]}
    (h0 : AdjoinRoot.of (quadChartPoly h_K) a +
      AdjoinRoot.of (quadChartPoly h_K) b * AdjoinRoot.root (quadChartPoly h_K) = 0) :
    a = 0 ∧ b = 0 := by
  let q := quadChartPoly h_K
  let P : K[X][X] := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hmk : AdjoinRoot.mk q P = 0 := by
    simpa [P, q] using h0
  have hdvd : q ∣ P := AdjoinRoot.mk_eq_zero.mp hmk
  have hmod0 : P %ₘ q = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (quadChartPoly_monic h_K)).mpr hdvd
  have hdeg_lt : P.degree < q.degree := by
    rw [quadChartPoly_degree]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide)
  have hP0 : P = 0 := by
    rwa [(Polynomial.modByMonic_eq_self_iff (quadChartPoly_monic h_K)).mpr hdeg_lt] at hmod0
  have ha0 : a = P.coeff 0 := by simp [P]
  have hb0 : b = P.coeff 1 := by simp [P]
  rw [hP0] at ha0 hb0
  exact ⟨by simpa using ha0, by simpa using hb0⟩

theorem adjoinChart_exists_decomp {K : Type} [Field K] (h_K : K[X])
    (z : AdjoinChart K h_K) :
    ∃ a b : K[X], z = AdjoinRoot.of (quadChartPoly h_K) a +
      AdjoinRoot.of (quadChartPoly h_K) b * AdjoinRoot.root (quadChartPoly h_K) := by
  let q := quadChartPoly h_K
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
  let R := Q %ₘ q
  have hR_deg : R.degree < (2 : WithBot ℕ) := by
    rw [← quadChartPoly_degree h_K]
    exact Polynomial.degree_modByMonic_lt Q (quadChartPoly_monic h_K)
  have hmk_eq : AdjoinRoot.mk q Q = AdjoinRoot.mk q R := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨Q /ₘ q, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div Q q
    dsimp only [R]
    linear_combination -hdiv
  have hR_expand : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ m =>
        cases m with
        | zero => simp
        | succ k =>
            have hcoeff0 : R.coeff (k + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_degree_lt
                (lt_of_lt_of_le hR_deg (by exact_mod_cast (show 2 ≤ k + 2 by omega)))
            have hrhs0 : (Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X).coeff
                (k + 2) = 0 := by
              rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
                Polynomial.coeff_X]
              simp
            exact hcoeff0.trans hrhs0.symm
  refine ⟨R.coeff 0, R.coeff 1, ?_⟩
  rw [hmk_eq]
  conv_lhs => rw [hR_expand]
  simp [q]

theorem adjoinChart_isDomain {K : Type} [Field K] {h_K : K[X]}
    (h_no_sq : ∀ a b : K[X], a ^ 2 = b ^ 2 * h_K → a = 0 ∧ b = 0) :
    IsDomain (AdjoinChart K h_K) := by
  let q := quadChartPoly h_K
  let _ : Nontrivial (AdjoinChart K h_K) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have heq : AdjoinRoot.of q 1 + AdjoinRoot.of q 0 * AdjoinRoot.root q = 0 := by
      simpa using h10
    exact one_ne_zero (adjoinChart_of_add_mul_root_eq_zero heq).1
  let _ : NoZeroDivisors (AdjoinChart K h_K) :=
    ⟨fun {z₁ z₂} hz => by
    obtain ⟨a₁, b₁, rfl⟩ := adjoinChart_exists_decomp h_K z₁
    obtain ⟨a₂, b₂, rfl⟩ := adjoinChart_exists_decomp h_K z₂
    have hroot_sq : (AdjoinRoot.root q) ^ 2 = AdjoinRoot.of q h_K := by
      have h0 : AdjoinRoot.mk q (Polynomial.X ^ 2 - Polynomial.C h_K) = 0 := AdjoinRoot.mk_self
      rw [map_sub, sub_eq_zero, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
      exact h0
    let z₁' := AdjoinRoot.of q a₁ - AdjoinRoot.of q b₁ * AdjoinRoot.root q
    let z₂' := AdjoinRoot.of q a₂ - AdjoinRoot.of q b₂ * AdjoinRoot.root q
    have hnorm₁ : (AdjoinRoot.of q a₁ + AdjoinRoot.of q b₁ * AdjoinRoot.root q) * z₁' =
        AdjoinRoot.of q (a₁ ^ 2 - b₁ ^ 2 * h_K) := by
      dsimp only [z₁']
      calc (AdjoinRoot.of q a₁ + AdjoinRoot.of q b₁ * AdjoinRoot.root q) *
            (AdjoinRoot.of q a₁ - AdjoinRoot.of q b₁ * AdjoinRoot.root q)
          = (AdjoinRoot.of q a₁) ^ 2 - (AdjoinRoot.of q b₁) ^ 2 * (AdjoinRoot.root q) ^ 2 := by ring
        _ = AdjoinRoot.of q (a₁ ^ 2 - b₁ ^ 2 * h_K) := by
            rw [hroot_sq, map_sub, map_pow, map_mul, map_pow]
    have hnorm₂ : (AdjoinRoot.of q a₂ + AdjoinRoot.of q b₂ * AdjoinRoot.root q) * z₂' =
        AdjoinRoot.of q (a₂ ^ 2 - b₂ ^ 2 * h_K) := by
      dsimp only [z₂']
      calc (AdjoinRoot.of q a₂ + AdjoinRoot.of q b₂ * AdjoinRoot.root q) *
            (AdjoinRoot.of q a₂ - AdjoinRoot.of q b₂ * AdjoinRoot.root q)
          = (AdjoinRoot.of q a₂) ^ 2 - (AdjoinRoot.of q b₂) ^ 2 * (AdjoinRoot.root q) ^ 2 := by ring
        _ = AdjoinRoot.of q (a₂ ^ 2 - b₂ ^ 2 * h_K) := by
            rw [hroot_sq, map_sub, map_pow, map_mul, map_pow]
    have hprod_norm : AdjoinRoot.of q ((a₁ ^ 2 - b₁ ^ 2 * h_K) * (a₂ ^ 2 - b₂ ^ 2 * h_K)) = 0 := by
      rw [map_mul, ← hnorm₁, ← hnorm₂]
      calc ((AdjoinRoot.of q a₁ + AdjoinRoot.of q b₁ * AdjoinRoot.root q) * z₁') *
            ((AdjoinRoot.of q a₂ + AdjoinRoot.of q b₂ * AdjoinRoot.root q) * z₂')
          = ((AdjoinRoot.of q a₁ + AdjoinRoot.of q b₁ * AdjoinRoot.root q) *
              (AdjoinRoot.of q a₂ + AdjoinRoot.of q b₂ * AdjoinRoot.root q)) * (z₁' * z₂') := by ring
        _ = 0 := by rw [hz, zero_mul]
    have hpoly0 : (a₁ ^ 2 - b₁ ^ 2 * h_K) * (a₂ ^ 2 - b₂ ^ 2 * h_K) = 0 :=
      (adjoinChart_of_add_mul_root_eq_zero (b := 0) (by simpa using hprod_norm)).1
    rcases mul_eq_zero.mp hpoly0 with h1 | h2
    · obtain ⟨ha, hb⟩ := h_no_sq a₁ b₁ (sub_eq_zero.mp h1)
      left; simp [ha, hb]
    · obtain ⟨ha, hb⟩ := h_no_sq a₂ b₂ (sub_eq_zero.mp h2)
      right; simp [ha, hb]⟩
  exact NoZeroDivisors.to_isDomain (AdjoinChart K h_K)

/-- Explicit `K`-algebra isomorphism `K ⊗[k] ChartRing h ≃ₐ[K] AdjoinChart K (h.map (algebraMap k K))`. -/
def tensorChartEquivAdjoin {k : Type} [Field k] (h : k[X])
    (K : Type) [Field K] [Algebra k K] :
    (K ⊗[k] ChartRing h) ≃ₐ[K] AdjoinChart K (h.map (algebraMap k K)) := by
  let hK : K[X] := h.map (algebraMap k K)
  let q : K[X][X] := quadChartPoly hK
  have hy_rel : (AdjoinRoot.root q) ^ 2 =
      Polynomial.aeval (AdjoinRoot.of q Polynomial.X) h := by
    have h0 : AdjoinRoot.mk q (Polynomial.X ^ 2 - Polynomial.C hK) = 0 := AdjoinRoot.mk_self
    rw [map_sub, sub_eq_zero, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
    rw [h0]
    have hof_map : ∀ p : k[X],
        AdjoinRoot.of q (p.map (algebraMap k K)) =
          Polynomial.aeval (AdjoinRoot.of q Polynomial.X) p := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
          rw [Polynomial.map_C, Polynomial.aeval_C]
          rfl
      | add p₁ p₂ hp₁ hp₂ =>
          rw [Polynomial.map_add, map_add, map_add, hp₁, hp₂]
      | monomial n a ih =>
          rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X,
            map_mul, map_mul, ih, Polynomial.aeval_X]
    exact hof_map h
  let ψ_chart : ChartRing h →ₐ[k] AdjoinChart K hK :=
    chartRingLift h (AdjoinRoot.of q Polynomial.X) (AdjoinRoot.root q) hy_rel
  let algK : K →ₐ[k] AdjoinChart K hK :=
    { toRingHom := (AdjoinRoot.of q).comp Polynomial.C
      commutes' := fun _ => rfl }
  let fwd_k : (K ⊗[k] ChartRing h) →ₐ[k] AdjoinChart K hK :=
    Algebra.TensorProduct.lift algK ψ_chart (fun _ _ => Commute.all _ _)
  let fwd : (K ⊗[k] ChartRing h) →ₐ[K] AdjoinChart K hK :=
    { toRingHom := fwd_k.toRingHom
      commutes' := fun c => by
        show fwd_k (c ⊗ₜ[k] 1) = (AdjoinRoot.of q) (Polynomial.C c)
        dsimp only [fwd_k]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  -- Backward map `AdjoinChart K hK →ₐ[K] K ⊗[k] ChartRing h`
  let polyToTensor : K[X] →+* (K ⊗[k] ChartRing h) :=
    Polynomial.eval₂RingHom Algebra.TensorProduct.includeLeftRingHom ((1 : K) ⊗ₜ[k] cX h)
  have hroot_tensor : ((1 : K) ⊗ₜ[k] cY h) ^ 2 - polyToTensor hK = 0 := by
    have h1 : ((1 : K) ⊗ₜ[k] cY h) ^ 2 = (1 : K) ⊗ₜ[k] ((cY h) ^ 2) := by
      rw [sq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sq]
    rw [h1, cY_sq h]
    have h2 : ∀ p : k[X],
        polyToTensor (p.map (algebraMap k K)) = (1 : K) ⊗ₜ[k] Polynomial.aeval (cX h) p := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
          dsimp only [polyToTensor]
          rw [Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.aeval_C]
          change (algebraMap k K a) ⊗ₜ[k] (1 : ChartRing h) =
            (1 : K) ⊗ₜ[k] (algebraMap k (ChartRing h) a)
          have ha1 : algebraMap k K a = a • (1 : K) := by
            rw [Algebra.smul_def, mul_one]
          have ha2 : algebraMap k (ChartRing h) a = a • (1 : ChartRing h) := by
            rw [Algebra.smul_def, mul_one]
          rw [ha1, ha2, TensorProduct.smul_tmul]
      | add p₁ p₂ hp₁ hp₂ =>
          rw [Polynomial.map_add, map_add, map_add, TensorProduct.tmul_add, hp₁, hp₂]
      | monomial n a ih =>
          rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X,
            map_mul, map_mul, ih, Polynomial.aeval_X]
          have hX : polyToTensor Polynomial.X = (1 : K) ⊗ₜ[k] cX h := by
            dsimp only [polyToTensor]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          rw [hX, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h2 h, sub_self]
  let bwd : AdjoinChart K hK →+* (K ⊗[k] ChartRing h) :=
    AdjoinRoot.lift polyToTensor ((1 : K) ⊗ₜ[k] cY h) (by
      dsimp only [q, quadChartPoly]
      simpa using hroot_tensor)
  let bwd_alg : AdjoinChart K hK →ₐ[K] (K ⊗[k] ChartRing h) :=
    { toRingHom := bwd
      commutes' := fun c => by
        change bwd (AdjoinRoot.of q (Polynomial.C c)) = c ⊗ₜ[k] 1
        rw [AdjoinRoot.lift_of]
        dsimp only [polyToTensor]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl }
  refine AlgEquiv.ofAlgHom fwd bwd_alg ?_ ?_
  · apply AlgHom.ext
    intro z
    obtain ⟨a, b, rfl⟩ := adjoinChart_exists_decomp hK z
    have hof : ∀ p : K[X], fwd (bwd_alg (AdjoinRoot.of q p)) = AdjoinRoot.of q p := by
      intro p
      change fwd (bwd (AdjoinRoot.of q p)) = AdjoinRoot.of q p
      rw [AdjoinRoot.lift_of]
      induction p using Polynomial.induction_on with
      | C c =>
          dsimp only [polyToTensor]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          exact fwd.commutes c
      | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add, map_add, map_add, hp₁, hp₂]
      | monomial n c ih =>
          rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih]
          have hX : polyToTensor Polynomial.X = (1 : K) ⊗ₜ[k] cX h := by
            dsimp only [polyToTensor]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          have hx : fwd ((1 : K) ⊗ₜ[k] cX h) = AdjoinRoot.of q Polynomial.X := by
            change fwd_k ((1 : K) ⊗ₜ[k] cX h) = _
            dsimp only [fwd_k]
            rw [Algebra.TensorProduct.lift_tmul, chartRingLift_cX]
            change algK 1 * AdjoinRoot.of q Polynomial.X = _
            rw [map_one, one_mul]
          rw [hX, hx, ← map_mul]
    have hrt : fwd (bwd_alg (AdjoinRoot.root q)) = AdjoinRoot.root q := by
      change fwd (bwd (AdjoinRoot.root q)) = AdjoinRoot.root q
      rw [AdjoinRoot.lift_root]
      change fwd_k ((1 : K) ⊗ₜ[k] cY h) = AdjoinRoot.root q
      dsimp only [fwd_k]
      rw [Algebra.TensorProduct.lift_tmul, chartRingLift_cY, map_one, one_mul]
    show fwd (bwd_alg (AdjoinRoot.of q a + AdjoinRoot.of q b * AdjoinRoot.root q)) =
      AdjoinRoot.of q a + AdjoinRoot.of q b * AdjoinRoot.root q
    simp only [map_add, map_mul, hof, hrt]
  · have h_bwd_k : ∀ c : k, bwd (algebraMap k (AdjoinChart K hK) c) =
        algebraMap k (K ⊗[k] ChartRing h) c := by
      intro c
      change bwd (AdjoinRoot.of q (Polynomial.C (algebraMap k K c))) = _
      rw [AdjoinRoot.lift_of]
      dsimp only [polyToTensor]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    let bwd_k : AdjoinChart K hK →ₐ[k] (K ⊗[k] ChartRing h) :=
      { toRingHom := bwd, commutes' := h_bwd_k }
    suffices bwd_k.comp fwd_k = AlgHom.id k (K ⊗[k] ChartRing h) by
      apply AlgHom.ext
      intro x
      exact AlgHom.congr_fun this x
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro c
      show bwd (fwd_k (c ⊗ₜ[k] 1)) = c ⊗ₜ[k] 1
      dsimp only [fwd_k]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change bwd (AdjoinRoot.of q (Polynomial.C c)) = c ⊗ₜ[k] 1
      rw [AdjoinRoot.lift_of]
      dsimp only [polyToTensor]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · apply chartRing_algHom_ext
      · show bwd (fwd_k (1 ⊗ₜ[k] cX h)) = 1 ⊗ₜ[k] cX h
        dsimp only [fwd_k]
        rw [Algebra.TensorProduct.lift_tmul, chartRingLift_cX, map_one, one_mul, AdjoinRoot.lift_of]
        dsimp only [polyToTensor]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      · show bwd (fwd_k (1 ⊗ₜ[k] cY h)) = 1 ⊗ₜ[k] cY h
        dsimp only [fwd_k]
        rw [Algebra.TensorProduct.lift_tmul, chartRingLift_cY, map_one, one_mul, AdjoinRoot.lift_root]

end
