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
/-- **Universal Kähler Differential Finite-Dimensionality and Genus Upper Bound `C.genus ≤ g`**:
for every `C : SmoothCurve AlgebraicNumbers` whose function field is `AlgebraicNumbers`-algebra
isomorphic to `HyperField H` (`H : OddHyperPoly g`), `C.forms` is finite-dimensional over
`AlgebraicNumbers` and `C.genus ≤ g`. -/
theorem smoothCurve_forms_finite_and_genus_le_of_algEquiv_hyperField
    (C : SmoothCurve AlgebraicNumbers)
    (e : C.field ≃ₐ[AlgebraicNumbers] HyperField H) :
    Module.Finite AlgebraicNumbers C.forms ∧ C.genus ≤ g := by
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
  have hfin_forms : Module.Finite AlgebraicNumbers C.forms :=
    FiniteDimensional.of_injective
      ((Submodule.inclusion hsub).comp (Submodule.equivMapOfInjective Ψ hΨ_inj C.forms).toLinearMap)
      ((Submodule.inclusion_injective hsub).comp
        (Submodule.equivMapOfInjective Ψ hΨ_inj C.forms).injective)
  refine ⟨hfin_forms, ?_⟩
  change finrank AlgebraicNumbers C.forms ≤ g
  omega

theorem smoothCurve_forms_finite_of_algEquiv_hyperField (C : SmoothCurve AlgebraicNumbers)
    (e : C.field ≃ₐ[AlgebraicNumbers] HyperField H) :
    Module.Finite AlgebraicNumbers C.forms :=
  (H.smoothCurve_forms_finite_and_genus_le_of_algEquiv_hyperField C e).1

/-- **Universal Kähler Differential Genus Upper Bound `C.genus ≤ g`**:
for every `C : SmoothCurve AlgebraicNumbers` whose function field is `AlgebraicNumbers`-algebra
isomorphic to `HyperField H` (`H : OddHyperPoly g`), `C.genus ≤ g`. -/
theorem smoothCurve_genus_le_of_algEquiv_hyperField (C : SmoothCurve AlgebraicNumbers)
    (e : C.field ≃ₐ[AlgebraicNumbers] HyperField H) :
    C.genus ≤ g :=
  (H.smoothCurve_forms_finite_and_genus_le_of_algEquiv_hyperField C e).2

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

set_option maxSynthPendingDepth 3

theorem isCoprime_of_no_common_root {p q : AlgebraicNumbers[X]}
    (h : ∀ β : AlgebraicNumbers, ¬ (p.eval β = 0 ∧ q.eval β = 0)) :
    IsCoprime p q := by
  let d := EuclideanDomain.gcd p q
  have hd_dvd_p : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hd_dvd_q : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_dvd_iff] at hd_dvd_p hd_dvd_q
    exact h 0 ⟨by simp [hd_dvd_p], by simp [hd_dvd_q]⟩
  have hd_unit : IsUnit d := by
    by_contra hnu
    have hd_deg : d.degree ≠ 0 := fun hd0 =>
      hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root d hd_deg
    obtain ⟨p₁, hp₁⟩ := hd_dvd_p
    obtain ⟨q₁, hq₁⟩ := hd_dvd_q
    have hβ0 : d.eval β = 0 := Polynomial.IsRoot.def.mp hβ
    exact h β ⟨by rw [hp₁, Polynomial.eval_mul, hβ0, zero_mul],
      by rw [hq₁, Polynomial.eval_mul, hβ0, zero_mul]⟩
  obtain ⟨u, hu⟩ := hd_unit
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA p q, ↑u⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
  have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
    EuclideanDomain.gcd_eq_gcd_ab p q
  calc ↑u⁻¹ * EuclideanDomain.gcdA p q * p + ↑u⁻¹ * EuclideanDomain.gcdB p q * q
      = ↑u⁻¹ * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
    _ = ↑u⁻¹ * ↑u := by rw [← hbez, ← hu]
    _ = 1 := Units.inv_mul u

/-- Explicit `K`-algebra isomorphism
`K ⊗[k] Localization.Away t ≃ₐ[K] Localization.Away ((1 : K) ⊗ₜ[k] t)`. -/
noncomputable def tensorLocAwayEquiv {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]
    (t : A) (K : Type) [Field K] [Algebra k K] :
    (K ⊗[k] Localization.Away t) ≃ₐ[K] Localization.Away ((1 : K) ⊗ₜ[k] t) := by
  let tK : K ⊗[k] A := (1 : K) ⊗ₜ[k] t
  let L := Localization.Away tK
  let algK : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  let mapA_k : A →ₐ[k] (K ⊗[k] A) := Algebra.TensorProduct.includeRight
  let mapA_L : A →ₐ[k] L := (IsScalarTower.toAlgHom k (K ⊗[k] A) L).comp mapA_k
  have ht_unit : IsUnit (mapA_L t) := by
    change IsUnit (algebraMap (K ⊗[k] A) L tK)
    exact IsLocalization.Away.algebraMap_isUnit tK
  let liftLoc_ring : Localization.Away t →+* L :=
    IsLocalization.Away.lift t ht_unit
  let liftLoc_k : Localization.Away t →ₐ[k] L :=
    { toRingHom := liftLoc_ring
      commutes' := fun c => by
        change liftLoc_ring (algebraMap A (Localization.Away t) (algebraMap k A c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact mapA_L.commutes c }
  let fwd_k : (K ⊗[k] Localization.Away t) →ₐ[k] L :=
    Algebra.TensorProduct.lift algK liftLoc_k (fun _ _ => Commute.all _ _)
  let fwd : (K ⊗[k] Localization.Away t) →ₐ[K] L :=
    { toRingHom := fwd_k.toRingHom
      commutes' := fun c => by
        show fwd_k (c ⊗ₜ[k] 1) = algebraMap K L c
        dsimp only [fwd_k]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  let baseToTensorLoc : (K ⊗[k] A) →ₐ[K] (K ⊗[k] Localization.Away t) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom k A (Localization.Away t))
  have htK_unit : IsUnit (baseToTensorLoc tK) := by
    refine ⟨⟨(1 : K) ⊗ₜ[k] algebraMap A (Localization.Away t) t,
      (1 : K) ⊗ₜ[k] IsLocalization.Away.invSelf t, ?_, ?_⟩, rfl⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsLocalization.Away.mul_invSelf]
      rfl
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm,
        IsLocalization.Away.mul_invSelf]
      rfl
  let bwd_ring : L →+* (K ⊗[k] Localization.Away t) :=
    IsLocalization.Away.lift tK htK_unit
  let bwd : L →ₐ[K] (K ⊗[k] Localization.Away t) :=
    { toRingHom := bwd_ring
      commutes' := fun c => by
        change bwd_ring (algebraMap (K ⊗[k] A) L (algebraMap K (K ⊗[k] A) c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact baseToTensorLoc.commutes c }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext
    intro z
    suffices (fwd.toRingHom.comp bwd_ring) z = RingHom.id L z from this
    have hcomp : fwd.toRingHom.comp bwd_ring = RingHom.id L := by
      apply IsLocalization.ringHom_ext (Submonoid.powers tK)
      apply RingHom.ext
      intro x
      change fwd (bwd_ring (algebraMap (K ⊗[k] A) L x)) = algebraMap (K ⊗[k] A) L x
      rw [IsLocalization.Away.lift_eq]
      induction x using TensorProduct.inductionOn with
      | tmul c a =>
          change fwd_k (c ⊗ₜ[k] algebraMap A (Localization.Away t) a) =
            algebraMap (K ⊗[k] A) L (c ⊗ₜ[k] a)
          dsimp only [fwd_k]
          rw [Algebra.TensorProduct.lift_tmul]
          have hl : liftLoc_k (algebraMap A (Localization.Away t) a) =
              algebraMap (K ⊗[k] A) L ((1 : K) ⊗ₜ[k] a) := by
            change liftLoc_ring (algebraMap A (Localization.Away t) a) = _
            exact IsLocalization.Away.lift_eq t ht_unit a
          have hc : algK c = algebraMap (K ⊗[k] A) L (c ⊗ₜ[k] 1) := rfl
          rw [hl, hc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    exact RingHom.congr_fun hcomp z
  · have hbwd_k : ∀ c : k, bwd_ring (algebraMap k L c) =
        algebraMap k (K ⊗[k] Localization.Away t) c := by
      intro c
      change bwd_ring (algebraMap (K ⊗[k] A) L (algebraMap k (K ⊗[k] A) c)) = _
      rw [IsLocalization.Away.lift_eq]
      change baseToTensorLoc ((algebraMap k K c) ⊗ₜ[k] 1) = (algebraMap k K c) ⊗ₜ[k] 1
      simp [baseToTensorLoc]
    let bwd_k : L →ₐ[k] (K ⊗[k] Localization.Away t) :=
      { toRingHom := bwd_ring, commutes' := hbwd_k }
    suffices bwd_k.comp fwd_k = AlgHom.id k (K ⊗[k] Localization.Away t) by
      apply AlgHom.ext
      intro x
      exact AlgHom.congr_fun this x
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro c
      show bwd_ring (fwd_k (c ⊗ₜ[k] 1)) = c ⊗ₜ[k] 1
      dsimp only [fwd_k]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact bwd.commutes c
    · apply AlgHom.ext
      intro z
      show bwd_ring (fwd_k ((1 : K) ⊗ₜ[k] z)) = (1 : K) ⊗ₜ[k] z
      dsimp only [fwd_k]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change (bwd_ring.comp liftLoc_ring) z =
        (Algebra.TensorProduct.includeRight : Localization.Away t →ₐ[k] _).toRingHom z
      have hcomp : bwd_ring.comp liftLoc_ring =
          (Algebra.TensorProduct.includeRight : Localization.Away t →ₐ[k] _).toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers t)
        apply RingHom.ext
        intro a
        change bwd_ring (liftLoc_ring (algebraMap A (Localization.Away t) a)) =
          (1 : K) ⊗ₜ[k] algebraMap A (Localization.Away t) a
        rw [IsLocalization.Away.lift_eq]
        change bwd_ring (algebraMap (K ⊗[k] A) L ((1 : K) ⊗ₜ[k] a)) = _
        rw [IsLocalization.Away.lift_eq]
        rfl
      exact RingHom.congr_fun hcomp z

/-- In any valuation ring `R` with fraction field `K`, if `v ^ 2 ∈ range (algebraMap R K)` then
`v ∈ range (algebraMap R K)`. -/
theorem valuationRing_mem_of_sq_mem {R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {v : K}
    (hv2 : v ^ 2 ∈ Set.range (algebraMap R K)) :
    v ∈ Set.range (algebraMap R K) := by
  rcases ValuationRing.isInteger_or_isInteger R v with hv | hvinv
  · exact hv
  · by_cases hv0 : v = 0
    · subst hv0; exact ⟨0, map_zero _⟩
    · obtain ⟨a, ha⟩ := hv2
      obtain ⟨b, hb⟩ := hvinv
      refine ⟨a * b, ?_⟩
      rw [map_mul, ha, hb, sq, mul_assoc, mul_inv_cancel₀ hv0, mul_one]

theorem affine_spec_map_injective_of_algebraMap_injective
    {R K A : Type} [CommRing R] [CommRing K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) [CommRing A]
    {g₁ g₂ : Spec (.of R) ⟶ Spec (.of A)}
    (heq : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g₂) :
    g₁ = g₂ := by
  obtain ⟨φ₁, rfl⟩ := Spec.map_surjective g₁
  obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp] at heq
  have hhom : φ₁ ≫ CommRingCat.ofHom (algebraMap R K) =
      φ₂ ≫ CommRingCat.ofHom (algebraMap R K) :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective heq)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact hinj (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hhom) a)

namespace OddHyperPoly

variable {g : ℕ} (H : OddHyperPoly g)

theorem isCoprime_poly_derivative : IsCoprime H.poly H.poly.derivative := by
  refine isCoprime_of_no_common_root fun α ⟨h1, h2⟩ => ?_
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hder : H.poly.derivative = q + (Polynomial.X - Polynomial.C α) * q.derivative := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
  have hq0 : q.eval α = 0 := by
    have hev := congrArg (Polynomial.eval α) hder
    simpa [h2] using hev.symm
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  have hsq : (Polynomial.X - Polynomial.C α) ^ 2 ∣ H.poly :=
    ⟨r, by rw [hq, hr]; ring⟩
  exact Polynomial.not_isUnit_X_sub_C α
    (H.squarefree (Polynomial.X - Polynomial.C α) (by simpa [sq] using hsq))

/-- The reciprocal chart polynomial at infinity
`f_∞(U) = ∑_{i=0}^{2g+1} f.coeff(i) · U^{2g+2-i} ∈ AlgebraicNumbers[X]`. -/
noncomputable def infPoly : AlgebraicNumbers[X] :=
  ∑ i ∈ Finset.range (2 * g + 2), Polynomial.monomial (2 * g + 2 - i) (H.poly.coeff i)

theorem infPoly_coeff_zero : H.infPoly.coeff 0 = 0 := by
  dsimp only [infPoly]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Polynomial.coeff_monomial]
  have hi_lt : i < 2 * g + 2 := Finset.mem_range.mp hi
  have hne : 2 * g + 2 - i ≠ 0 := by omega
  simp [hne]

theorem infPoly_coeff_one : H.infPoly.coeff 1 = 1 := by
  dsimp only [infPoly]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (2 * g + 1)]
  · have hsub : 2 * g + 2 - (2 * g + 1) = 1 := by omega
    rw [hsub, Polynomial.coeff_monomial_same, ← H.natDegree_eq]
    exact H.monic.leadingCoeff
  · intro i hi hne
    rw [Polynomial.coeff_monomial]
    have hi_lt : i < 2 * g + 2 := Finset.mem_range.mp hi
    have hsub_ne : 2 * g + 2 - i ≠ 1 := by omega
    simp [hsub_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

theorem infPoly_eval_zero : H.infPoly.eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, H.infPoly_coeff_zero]

theorem infPoly_derivative_eval_zero : H.infPoly.derivative.eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    zero_add, Nat.cast_zero, zero_add, mul_one, H.infPoly_coeff_one]

theorem aeval_infPoly_mul_pow {B : Type*} [CommRing B] [Algebra AlgebraicNumbers B]
    (x u : B) (hxu : x * u = 1) :
    x ^ (2 * g + 2) * Polynomial.aeval u H.infPoly = Polynomial.aeval x H.poly := by
  have hpoly_sum : H.poly =
      ∑ i ∈ Finset.range (2 * g + 2), Polynomial.C (H.poly.coeff i) * Polynomial.X ^ i := by
    have hdeg : H.poly.natDegree + 1 = 2 * g + 2 := by rw [H.natDegree_eq]
    rw [← hdeg]
    exact Polynomial.as_sum_range_C_mul_X_pow H.poly
  dsimp only [infPoly]
  conv_rhs => rw [hpoly_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ 2 * g + 2 := Nat.le_of_lt (Finset.mem_range.mp hi)
  rw [Polynomial.aeval_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  let m := 2 * g + 2 - i
  have hsplit : 2 * g + 2 = i + m := (Nat.add_sub_cancel' hi_le).symm
  have hpow_cancel : x ^ (2 * g + 2) * u ^ m = x ^ i := by
    rw [hsplit, pow_add, mul_assoc, ← mul_pow, hxu, one_pow, mul_one]
  calc x ^ (2 * g + 2) * (algebraMap AlgebraicNumbers B (H.poly.coeff i) * u ^ m)
      = algebraMap AlgebraicNumbers B (H.poly.coeff i) * (x ^ (2 * g + 2) * u ^ m) := by ring
    _ = algebraMap AlgebraicNumbers B (H.poly.coeff i) * x ^ i := by rw [hpow_cancel]

theorem aeval_poly_mul_pow {B : Type*} [CommRing B] [Algebra AlgebraicNumbers B]
    (x u : B) (hxu : x * u = 1) :
    u ^ (2 * g + 2) * Polynomial.aeval x H.poly = Polynomial.aeval u H.infPoly := by
  rw [← H.aeval_infPoly_mul_pow x u hxu, ← mul_assoc, ← mul_pow, mul_comm u x, hxu, one_pow,
    one_mul]

theorem infPoly_derivative_eval_of_ne_zero {β : AlgebraicNumbers} (hβ : β ≠ 0) :
    β * H.infPoly.derivative.eval β =
      ((2 * g + 2 : ℕ) : AlgebraicNumbers) * H.infPoly.eval β -
        β ^ (2 * g + 1) * H.poly.derivative.eval β⁻¹ := by
  have hpoly_sum : H.poly =
      ∑ i ∈ Finset.range (2 * g + 2), Polynomial.monomial i (H.poly.coeff i) := by
    have hdeg : H.poly.natDegree + 1 = 2 * g + 2 := by rw [H.natDegree_eq]
    simpa only [Polynomial.C_mul_X_pow_eq_monomial, hdeg] using
      Polynomial.as_sum_range_C_mul_X_pow H.poly
  have hder_inf : H.infPoly.derivative =
      ∑ i ∈ Finset.range (2 * g + 2),
        Polynomial.monomial (2 * g + 2 - i - 1)
          (H.poly.coeff i * ((2 * g + 2 - i : ℕ) : AlgebraicNumbers)) := by
    dsimp only [infPoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => Polynomial.derivative_monomial _ _
  have hder_poly : H.poly.derivative =
      ∑ i ∈ Finset.range (2 * g + 2),
        Polynomial.monomial (i - 1) (H.poly.coeff i * (i : AlgebraicNumbers)) := by
    conv_lhs => rw [hpoly_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => Polynomial.derivative_monomial _ _
  rw [hder_inf, hder_poly]
  dsimp only [infPoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < 2 * g + 2 := Finset.mem_range.mp hi
  have hsub1 : (2 * g + 2 - i - 1) + 1 = 2 * g + 2 - i := by omega
  have hlhs_pow : β * β ^ (2 * g + 2 - i - 1) = β ^ (2 * g + 2 - i) := by
    conv_rhs => rw [← hsub1, pow_succ, mul_comm]
  have hcast : ((2 * g + 2 - i : ℕ) : AlgebraicNumbers) =
      ((2 * g + 2 : ℕ) : AlgebraicNumbers) - (i : AlgebraicNumbers) := by
    rw [Nat.cast_sub (Nat.le_of_lt hi_lt)]
  cases i with
  | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      calc β * (H.poly.coeff 0 * ((2 * g + 2 - 0 : ℕ) : AlgebraicNumbers) *
              β ^ (2 * g + 2 - 0 - 1))
          = H.poly.coeff 0 * ((2 * g + 2 : ℕ) : AlgebraicNumbers) *
              (β * β ^ (2 * g + 2 - 0 - 1)) := by simp; ring
        _ = ((2 * g + 2 : ℕ) : AlgebraicNumbers) * (H.poly.coeff 0 * β ^ (2 * g + 2 - 0)) := by
            rw [hlhs_pow]; ring
  | succ m =>
      have hpow_inv : β ^ (2 * g + 1) * (β⁻¹) ^ m = β ^ (2 * g + 2 - (m + 1)) := by
        have hsplit : 2 * g + 1 = (2 * g + 2 - (m + 1)) + m := by omega
        conv_lhs => rw [hsplit, pow_add]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ, one_pow, mul_one]
      have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm1, hcast]
      calc β * (H.poly.coeff (m + 1) * (((2 * g + 2 : ℕ) : AlgebraicNumbers) - ↑(m + 1)) *
              β ^ (2 * g + 2 - (m + 1) - 1))
          = H.poly.coeff (m + 1) * (((2 * g + 2 : ℕ) : AlgebraicNumbers) - ↑(m + 1)) *
              (β * β ^ (2 * g + 2 - (m + 1) - 1)) := by ring
        _ = ((2 * g + 2 : ℕ) : AlgebraicNumbers) *
              (H.poly.coeff (m + 1) * β ^ (2 * g + 2 - (m + 1))) -
            H.poly.coeff (m + 1) * ↑(m + 1) * (β ^ (2 * g + 2 - (m + 1))) := by
            rw [hlhs_pow]; ring
        _ = ((2 * g + 2 : ℕ) : AlgebraicNumbers) *
              (H.poly.coeff (m + 1) * β ^ (2 * g + 2 - (m + 1))) -
            β ^ (2 * g + 1) * (H.poly.coeff (m + 1) * ↑(m + 1) * β⁻¹ ^ m) := by
            rw [← hpow_inv]; ring

theorem isCoprime_infPoly_derivative : IsCoprime H.infPoly H.infPoly.derivative := by
  refine isCoprime_of_no_common_root fun β ⟨h1, h2⟩ => ?_
  by_cases hβ : β = 0
  · subst hβ
    rw [H.infPoly_derivative_eval_zero] at h2
    exact one_ne_zero h2
  · have hpoly0 : H.poly.eval β⁻¹ = 0 := by
      have hrec := H.aeval_infPoly_mul_pow β⁻¹ β (inv_mul_cancel₀ hβ)
      rw [Polynomial.coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] at hrec
      rw [← hrec, h1, mul_zero]
    have hder0 : H.poly.derivative.eval β⁻¹ = 0 := by
      have hrec := H.infPoly_derivative_eval_of_ne_zero hβ
      rw [h1, h2, mul_zero, mul_zero, zero_sub, eq_comm, neg_eq_zero] at hrec
      exact (mul_eq_zero.mp hrec).resolve_left (pow_ne_zero _ hβ)
    obtain ⟨a, b, hab⟩ := H.isCoprime_poly_derivative
    have hev := congrArg (Polynomial.eval β⁻¹) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      hpoly0, hder0, mul_zero, add_zero] at hev
    exact zero_ne_one hev

theorem isDomain_tensor_chartRing_poly (K : Type) [Field K] [Algebra AlgebraicNumbers K] :
    IsDomain (K ⊗[AlgebraicNumbers] ChartRing H.poly) := by
  let hK : K[X] := H.poly.map (algebraMap AlgebraicNumbers K)
  have hdeg : hK.natDegree = 2 * g + 1 := by
    rw [H.monic.natDegree_map, H.natDegree_eq]
  have hhK_ne : hK ≠ 0 := (H.monic.map (algebraMap AlgebraicNumbers K)).ne_zero
  have h_no_sq : ∀ a b : K[X], a ^ 2 = b ^ 2 * hK → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sq_eq_zero_iff] at hab
      exact ⟨hab, rfl⟩
    · have hrhs_ne : b ^ 2 * hK ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hhK_ne
      have ha : a ≠ 0 := fun ha0 => hrhs_ne (by rw [← hab, ha0]; simp)
      have hdeg_eq := congrArg Polynomial.natDegree hab
      rw [Polynomial.natDegree_pow a 2,
        Polynomial.natDegree_mul (pow_ne_zero 2 hb) hhK_ne,
        Polynomial.natDegree_pow b 2, hdeg] at hdeg_eq
      omega
  have : IsDomain (AdjoinChart K hK) := adjoinChart_isDomain h_no_sq
  exact (tensorChartEquivAdjoin H.poly K).toMulEquiv.isDomain _

theorem isDomain_tensor_chartRing_infPoly (K : Type) [Field K] [Algebra AlgebraicNumbers K] :
    IsDomain (K ⊗[AlgebraicNumbers] ChartRing H.infPoly) := by
  let hK : K[X] := H.infPoly.map (algebraMap AlgebraicNumbers K)
  have hc0 : hK.coeff 0 = 0 := by
    dsimp only [hK]
    rw [Polynomial.coeff_map, H.infPoly_coeff_zero, map_zero]
  have hc1 : hK.coeff 1 = 1 := by
    dsimp only [hK]
    rw [Polynomial.coeff_map, H.infPoly_coeff_one, map_one]
  obtain ⟨gK, hgK⟩ : Polynomial.X ∣ hK :=
    Polynomial.X_dvd_iff.mpr hc0
  have hgK0 : gK.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have h1 : hK.coeff 1 = gK.coeff 0 := by
      rw [hgK, Polynomial.coeff_X_mul]
    rw [← h1, hc1]
  have hdescent : ∀ (n : ℕ) (a b : K[X]), b.natDegree ≤ n → a ^ 2 = b ^ 2 * hK → a = 0 ∧ b = 0 := by
    intro n
    induction n with
    | zero =>
        intro a b hdeg hab
        by_cases hb0 : b = 0
        · subst hb0
          simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sq_eq_zero_iff] at hab
          exact ⟨hab, rfl⟩
        · have hb_eq : b = Polynomial.C (b.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
          have hb_c0 : b.coeff 0 ≠ 0 := fun h0 => hb0 (by rw [hb_eq, h0, map_zero])
          have hev0 := congrArg (Polynomial.eval 0) hab
          rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero hK, hc0, mul_zero, sq_eq_zero_iff] at hev0
          obtain ⟨a₁, ha₁⟩ := Polynomial.X_dvd_iff.mpr
            (by rwa [Polynomial.coeff_zero_eq_eval_zero a])
          have hcancel : Polynomial.X * a₁ ^ 2 = b ^ 2 * gK := by
            apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : K[X]) ≠ 0)
            calc Polynomial.X * (Polynomial.X * a₁ ^ 2)
                = (Polynomial.X * a₁) ^ 2 := by ring
              _ = b ^ 2 * (Polynomial.X * gK) := by rw [← ha₁, hab, hgK]
              _ = Polynomial.X * (b ^ 2 * gK) := by ring
          have hev1 := congrArg (Polynomial.eval 0) hcancel
          rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_mul,
            Polynomial.eval_pow, hgK0, mul_one, hb_eq, Polynomial.eval_C,
            eq_comm, sq_eq_zero_iff] at hev1
          exact False.elim (hb_c0 hev1)
    | succ m ih =>
        intro a b hdeg hab
        by_cases hb0 : b = 0
        · subst hb0
          simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sq_eq_zero_iff] at hab
          exact ⟨hab, rfl⟩
        · have hev0 := congrArg (Polynomial.eval 0) hab
          rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero hK, hc0, mul_zero, sq_eq_zero_iff] at hev0
          obtain ⟨a₁, ha₁⟩ := Polynomial.X_dvd_iff.mpr
            (by rwa [Polynomial.coeff_zero_eq_eval_zero a])
          have hcancel : Polynomial.X * a₁ ^ 2 = b ^ 2 * gK := by
            apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : K[X]) ≠ 0)
            calc Polynomial.X * (Polynomial.X * a₁ ^ 2)
                = (Polynomial.X * a₁) ^ 2 := by ring
              _ = b ^ 2 * (Polynomial.X * gK) := by rw [← ha₁, hab, hgK]
              _ = Polynomial.X * (b ^ 2 * gK) := by ring
          have hev1 := congrArg (Polynomial.eval 0) hcancel
          rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_mul,
            Polynomial.eval_pow, hgK0, mul_one, eq_comm, sq_eq_zero_iff] at hev1
          obtain ⟨b₁, hb₁⟩ := Polynomial.X_dvd_iff.mpr
            (by rwa [Polynomial.coeff_zero_eq_eval_zero b])
          have hb₁_ne : b₁ ≠ 0 := fun h0 => hb0 (by rw [hb₁, h0, mul_zero])
          have hb_deg : b.natDegree = b₁.natDegree + 1 := by
            rw [hb₁, mul_comm, Polynomial.natDegree_mul_X hb₁_ne]
          have ha₁_eq : a₁ ^ 2 = b₁ ^ 2 * hK := by
            apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : K[X]) ≠ 0)
            calc Polynomial.X * a₁ ^ 2
                = (Polynomial.X * b₁) ^ 2 * gK := by rw [← hb₁, hcancel]
              _ = Polynomial.X * (b₁ ^ 2 * (Polynomial.X * gK)) := by ring
              _ = Polynomial.X * (b₁ ^ 2 * hK) := by rw [← hgK]
          obtain ⟨_, hb₁0⟩ := ih a₁ b₁ (by omega) ha₁_eq
          exact False.elim (hb₁_ne hb₁0)
  have : IsDomain (AdjoinChart K hK) :=
    adjoinChart_isDomain (fun a b hab => hdescent b.natDegree a b (le_refl _) hab)
  exact (tensorChartEquivAdjoin H.infPoly K).toMulEquiv.isDomain _

instance isDomain_chartRing_poly : IsDomain (ChartRing H.poly) := by
  have : IsDomain (AlgebraicNumbers ⊗[AlgebraicNumbers] ChartRing H.poly) :=
    H.isDomain_tensor_chartRing_poly AlgebraicNumbers
  exact (Algebra.TensorProduct.lid AlgebraicNumbers (ChartRing H.poly)).symm.toMulEquiv.isDomain _

instance isDomain_chartRing_infPoly : IsDomain (ChartRing H.infPoly) := by
  have : IsDomain (AlgebraicNumbers ⊗[AlgebraicNumbers] ChartRing H.infPoly) :=
    H.isDomain_tensor_chartRing_infPoly AlgebraicNumbers
  exact (Algebra.TensorProduct.lid AlgebraicNumbers (ChartRing H.infPoly)).symm.toMulEquiv.isDomain _

theorem isDomain_tensor_locAway_of_isDomain {h : AlgebraicNumbers[X]}
    (K : Type) [Field K] [Algebra AlgebraicNumbers K]
    [IsDomain (K ⊗[AlgebraicNumbers] ChartRing h)] :
    IsDomain (K ⊗[AlgebraicNumbers] Localization.Away (cX h)) := by
  have htK_ne : ((1 : K) ⊗ₜ[AlgebraicNumbers] cX h) ≠ 0 := by
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 2 - Polynomial.C (h.eval 1))
      (by rw [Polynomial.degree_X_pow_sub_C (by decide) _]; decide)
    have hβ_sq : β ^ 2 = Polynomial.aeval (1 : AlgebraicNumbers) h := by
      have h0 : (Polynomial.X ^ 2 - Polynomial.C (h.eval 1)).eval β = 0 :=
        Polynomial.IsRoot.def.mp hβ
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at h0
      rwa [Polynomial.coe_aeval_eq_eval]
    let ev_k : ChartRing h →ₐ[AlgebraicNumbers] K :=
      (IsScalarTower.toAlgHom AlgebraicNumbers AlgebraicNumbers K).comp
        (chartRingLift h 1 β hβ_sq)
    let idK : K →ₐ[AlgebraicNumbers] K :=
      { toRingHom := RingHom.id K, commutes' := fun _ => rfl }
    let evK : (K ⊗[AlgebraicNumbers] ChartRing h) →ₐ[AlgebraicNumbers] K :=
      Algebra.TensorProduct.lift idK ev_k (fun _ _ => Commute.all _ _)
    intro h0
    have hev0 : evK ((1 : K) ⊗ₜ[AlgebraicNumbers] cX h) = 0 := by rw [h0, map_zero]
    have hev1 : evK ((1 : K) ⊗ₜ[AlgebraicNumbers] cX h) = 1 := by
      dsimp only [evK, ev_k, idK]
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, chartRingLift_cX, map_one, map_one,
        mul_one]
    exact one_ne_zero (hev1.symm.trans hev0)
  have hle : Submonoid.powers ((1 : K) ⊗ₜ[AlgebraicNumbers] cX h) ≤
      nonZeroDivisors (K ⊗[AlgebraicNumbers] ChartRing h) := by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n htK_ne
  have : IsDomain (Localization.Away ((1 : K) ⊗ₜ[AlgebraicNumbers] cX h)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  exact (tensorLocAwayEquiv (k := AlgebraicNumbers) (cX h) K).toMulEquiv.isDomain _

theorem isDomain_tensor_locAway_cX (K : Type) [Field K] [Algebra AlgebraicNumbers K] :
    IsDomain (K ⊗[AlgebraicNumbers] Localization.Away (cX H.poly)) := by
  have : IsDomain (K ⊗[AlgebraicNumbers] ChartRing H.poly) :=
    H.isDomain_tensor_chartRing_poly K
  exact isDomain_tensor_locAway_of_isDomain K

instance isDomain_locAway_cX : IsDomain (Localization.Away (cX H.poly)) := by
  have : IsDomain (AlgebraicNumbers ⊗[AlgebraicNumbers] Localization.Away (cX H.poly)) :=
    H.isDomain_tensor_locAway_cX AlgebraicNumbers
  exact (Algebra.TensorProduct.lid AlgebraicNumbers
    (Localization.Away (cX H.poly))).symm.toMulEquiv.isDomain _

instance isDomain_locAway_cX_infPoly : IsDomain (Localization.Away (cX H.infPoly)) := by
  have : IsDomain (AlgebraicNumbers ⊗[AlgebraicNumbers] ChartRing H.infPoly) :=
    H.isDomain_tensor_chartRing_infPoly AlgebraicNumbers
  have : IsDomain (AlgebraicNumbers ⊗[AlgebraicNumbers] Localization.Away (cX H.infPoly)) :=
    isDomain_tensor_locAway_of_isDomain AlgebraicNumbers
  exact (Algebra.TensorProduct.lid AlgebraicNumbers
    (Localization.Away (cX H.infPoly))).symm.toMulEquiv.isDomain _

/-! ### Overlap gluing `U₀ ⊔_{U_{0∞}} U_∞` in `Scheme.{0}` -/

abbrev Chart0 : Type := ChartRing H.poly
abbrev ChartInf : Type := ChartRing H.infPoly
abbrev OverlapRing : Type := Localization.Away (cX H.poly)

noncomputable def overlapU : H.OverlapRing :=
  IsLocalization.Away.invSelf (cX H.poly)

theorem overlapX_mul_overlapU :
    algebraMap H.Chart0 H.OverlapRing (cX H.poly) * H.overlapU = 1 :=
  IsLocalization.Away.mul_invSelf (cX H.poly)

noncomputable def overlapV : H.OverlapRing :=
  algebraMap H.Chart0 H.OverlapRing (cY H.poly) * H.overlapU ^ (g + 1)

theorem overlapV_sq :
    H.overlapV ^ 2 = Polynomial.aeval H.overlapU H.infPoly := by
  dsimp only [overlapV]
  have hy2 : (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) ^ 2 =
      Polynomial.aeval (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) H.poly := by
    rw [← map_pow, cY_sq]
    have hcomp : (IsScalarTower.toAlgHom AlgebraicNumbers H.Chart0 H.OverlapRing).comp
        (Polynomial.aeval (cX H.poly)) =
        Polynomial.aeval (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) := by
      apply Polynomial.algHom_ext
      simp
    exact AlgHom.congr_fun hcomp H.poly
  calc (algebraMap H.Chart0 H.OverlapRing (cY H.poly) * H.overlapU ^ (g + 1)) ^ 2
      = H.overlapU ^ (2 * g + 2) * (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) ^ 2 := by
        have hexp : (g + 1) * 2 = 2 * g + 2 := by omega
        rw [mul_pow, ← pow_mul, hexp, mul_comm]
    _ = H.overlapU ^ (2 * g + 2) *
          Polynomial.aeval (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) H.poly := by
        rw [hy2]
    _ = Polynomial.aeval H.overlapU H.infPoly :=
        H.aeval_poly_mul_pow _ _ H.overlapX_mul_overlapU

noncomputable def glueHom0 : H.Chart0 →ₐ[AlgebraicNumbers] H.OverlapRing :=
  IsScalarTower.toAlgHom AlgebraicNumbers H.Chart0 H.OverlapRing

noncomputable def glueHomInf : H.ChartInf →ₐ[AlgebraicNumbers] H.OverlapRing :=
  chartRingLift H.infPoly H.overlapU H.overlapV H.overlapV_sq

@[simp]
theorem glueHomInf_cX : H.glueHomInf (cX H.infPoly) = H.overlapU :=
  chartRingLift_cX _ _ _ _

@[simp]
theorem glueHomInf_cY : H.glueHomInf (cY H.infPoly) = H.overlapV :=
  chartRingLift_cY _ _ _ _

theorem glueHomInf_cX_isUnit : IsUnit (H.glueHomInf.toRingHom (cX H.infPoly)) := by
  change IsUnit (H.glueHomInf (cX H.infPoly))
  rw [H.glueHomInf_cX]
  exact ⟨⟨H.overlapU, algebraMap H.Chart0 H.OverlapRing (cX H.poly),
    by rw [mul_comm]; exact H.overlapX_mul_overlapU, H.overlapX_mul_overlapU⟩, rfl⟩

/-- Symmetric isomorphism `Localization.Away (cX H.infPoly) ≃+* H.OverlapRing` witnessing that
`H.glueHomInf` is an open-immersion localization. -/
noncomputable def locAwayInfEquivOverlap :
    Localization.Away (cX H.infPoly) ≃+* H.OverlapRing := by
  let x_inf : Localization.Away (cX H.infPoly) := IsLocalization.Away.invSelf (cX H.infPoly)
  have hu_mul_x :
      algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cX H.infPoly) * x_inf = 1 :=
    IsLocalization.Away.mul_invSelf (cX H.infPoly)
  let y_inf : Localization.Away (cX H.infPoly) :=
    algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cY H.infPoly) * x_inf ^ (g + 1)
  have hy_inf_sq : y_inf ^ 2 = Polynomial.aeval x_inf H.poly := by
    dsimp only [y_inf]
    have hv2 : (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cY H.infPoly)) ^ 2 =
        Polynomial.aeval
          (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cX H.infPoly)) H.infPoly := by
      rw [← map_pow, cY_sq]
      have hcomp : (IsScalarTower.toAlgHom AlgebraicNumbers H.ChartInf
          (Localization.Away (cX H.infPoly))).comp (Polynomial.aeval (cX H.infPoly)) =
          Polynomial.aeval
            (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cX H.infPoly)) := by
        apply Polynomial.algHom_ext
        simp
      exact AlgHom.congr_fun hcomp H.infPoly
    calc (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cY H.infPoly) *
            x_inf ^ (g + 1)) ^ 2
        = x_inf ^ (2 * g + 2) *
            (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cY H.infPoly)) ^ 2 := by
          have hexp : (g + 1) * 2 = 2 * g + 2 := by omega
          rw [mul_pow, ← pow_mul, hexp, mul_comm]
      _ = x_inf ^ (2 * g + 2) *
            Polynomial.aeval
              (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cX H.infPoly))
              H.infPoly := by
          rw [hv2]
      _ = Polynomial.aeval x_inf H.poly :=
          H.aeval_infPoly_mul_pow _ _ (by rw [mul_comm]; exact hu_mul_x)
  let ψ0 : H.Chart0 →ₐ[AlgebraicNumbers] Localization.Away (cX H.infPoly) :=
    chartRingLift H.poly x_inf y_inf hy_inf_sq
  have hx_unit : IsUnit (ψ0.toRingHom (cX H.poly)) := by
    change IsUnit (ψ0 (cX H.poly))
    rw [show ψ0 (cX H.poly) = x_inf from chartRingLift_cX _ _ _ _]
    exact ⟨⟨x_inf, algebraMap H.ChartInf _ (cX H.infPoly),
      by rw [mul_comm]; exact hu_mul_x, hu_mul_x⟩, rfl⟩
  let fwd : Localization.Away (cX H.infPoly) →+* H.OverlapRing :=
    IsLocalization.Away.lift (cX H.infPoly) H.glueHomInf_cX_isUnit
  let bwd : H.OverlapRing →+* Localization.Away (cX H.infPoly) :=
    IsLocalization.Away.lift (cX H.poly) hx_unit
  have hx_inf_ne : x_inf ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hu_mul_x; exact zero_ne_one hu_mul_x
  have hoverlapU_ne : H.overlapU ≠ 0 := fun h0 => by
    have h1 := H.overlapX_mul_overlapU; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hb_x : bwd (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) = x_inf := by
    rw [IsLocalization.Away.lift_eq]
    exact chartRingLift_cX _ _ _ _
  have hb_u : bwd H.overlapU =
      algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cX H.infPoly) := by
    apply mul_right_cancel₀ hx_inf_ne
    calc bwd H.overlapU * x_inf
        = bwd (H.overlapU * algebraMap H.Chart0 H.OverlapRing (cX H.poly)) := by
          rw [map_mul, hb_x]
      _ = 1 := by rw [mul_comm H.overlapU, H.overlapX_mul_overlapU, map_one]
      _ = algebraMap H.ChartInf _ (cX H.infPoly) * x_inf := hu_mul_x.symm
  have hf_u : fwd (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) (cX H.infPoly)) =
      H.overlapU := by
    rw [IsLocalization.Away.lift_eq]
    exact H.glueHomInf_cX
  have hf_x : fwd x_inf = algebraMap H.Chart0 H.OverlapRing (cX H.poly) := by
    apply mul_right_cancel₀ hoverlapU_ne
    calc fwd x_inf * H.overlapU
        = fwd (x_inf * algebraMap H.ChartInf _ (cX H.infPoly)) := by
          rw [map_mul, hf_u]
      _ = 1 := by rw [mul_comm x_inf, hu_mul_x, map_one]
      _ = algebraMap H.Chart0 H.OverlapRing (cX H.poly) * H.overlapU :=
          H.overlapX_mul_overlapU.symm
  have h_bwd_fwd : bwd.comp fwd = RingHom.id (Localization.Away (cX H.infPoly)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (cX H.infPoly))
    have h_alg : ∀ c : AlgebraicNumbers,
        bwd (fwd (algebraMap H.ChartInf _ (algebraMap AlgebraicNumbers H.ChartInf c))) =
          algebraMap AlgebraicNumbers (Localization.Away (cX H.infPoly)) c := by
      intro c
      rw [IsLocalization.Away.lift_eq]
      change bwd (H.glueHomInf (algebraMap AlgebraicNumbers H.ChartInf c)) = _
      rw [H.glueHomInf.commutes]
      change bwd (algebraMap H.Chart0 H.OverlapRing (algebraMap AlgebraicNumbers H.Chart0 c)) = _
      rw [IsLocalization.Away.lift_eq]
      exact ψ0.commutes c
    let comp_alg : H.ChartInf →ₐ[AlgebraicNumbers] Localization.Away (cX H.infPoly) :=
      { toRingHom := (bwd.comp fwd).comp (algebraMap H.ChartInf _)
        commutes' := h_alg }
    suffices comp_alg = IsScalarTower.toAlgHom AlgebraicNumbers H.ChartInf _ by
      apply RingHom.ext
      intro r
      exact AlgHom.congr_fun this r
    apply chartRing_algHom_ext
    · show bwd (fwd (algebraMap H.ChartInf _ (cX H.infPoly))) =
        algebraMap H.ChartInf _ (cX H.infPoly)
      rw [hf_u, hb_u]
    · show bwd (fwd (algebraMap H.ChartInf _ (cY H.infPoly))) =
        algebraMap H.ChartInf _ (cY H.infPoly)
      rw [IsLocalization.Away.lift_eq]
      change bwd (H.glueHomInf (cY H.infPoly)) = _
      rw [H.glueHomInf_cY]
      dsimp only [overlapV]
      rw [map_mul, map_pow, hb_u]
      have hb_y : bwd (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) = y_inf := by
        rw [IsLocalization.Away.lift_eq]
        exact chartRingLift_cY _ _ _ _
      rw [hb_y]
      dsimp only [y_inf]
      rw [mul_assoc, ← mul_pow, mul_comm x_inf, hu_mul_x, one_pow, mul_one]
  have h_fwd_bwd : fwd.comp bwd = RingHom.id H.OverlapRing := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (cX H.poly))
    have h_alg : ∀ c : AlgebraicNumbers,
        fwd (bwd (algebraMap H.Chart0 H.OverlapRing (algebraMap AlgebraicNumbers H.Chart0 c))) =
          algebraMap AlgebraicNumbers H.OverlapRing c := by
      intro c
      rw [IsLocalization.Away.lift_eq]
      change fwd (ψ0 (algebraMap AlgebraicNumbers H.Chart0 c)) = _
      rw [ψ0.commutes]
      change fwd (algebraMap H.ChartInf _ (algebraMap AlgebraicNumbers H.ChartInf c)) = _
      rw [IsLocalization.Away.lift_eq]
      exact H.glueHomInf.commutes c
    let comp_alg : H.Chart0 →ₐ[AlgebraicNumbers] H.OverlapRing :=
      { toRingHom := (fwd.comp bwd).comp (algebraMap H.Chart0 H.OverlapRing)
        commutes' := h_alg }
    suffices comp_alg = IsScalarTower.toAlgHom AlgebraicNumbers H.Chart0 H.OverlapRing by
      apply RingHom.ext
      intro r
      exact AlgHom.congr_fun this r
    apply chartRing_algHom_ext
    · show fwd (bwd (algebraMap H.Chart0 H.OverlapRing (cX H.poly))) =
        algebraMap H.Chart0 H.OverlapRing (cX H.poly)
      rw [hb_x, hf_x]
    · show fwd (bwd (algebraMap H.Chart0 H.OverlapRing (cY H.poly))) =
        algebraMap H.Chart0 H.OverlapRing (cY H.poly)
      rw [IsLocalization.Away.lift_eq]
      change fwd (ψ0 (cY H.poly)) = _
      rw [show ψ0 (cY H.poly) = y_inf from chartRingLift_cY _ _ _ _]
      dsimp only [y_inf]
      rw [map_mul, map_pow, hf_x]
      have hf_v : fwd (algebraMap H.ChartInf _ (cY H.infPoly)) = H.overlapV := by
        rw [IsLocalization.Away.lift_eq]
        exact H.glueHomInf_cY
      rw [hf_v]
      dsimp only [overlapV]
      rw [mul_assoc, ← mul_pow, mul_comm H.overlapU, H.overlapX_mul_overlapU, one_pow, mul_one]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z => RingHom.congr_fun h_bwd_fwd z
      right_inv := fun z => RingHom.congr_fun h_fwd_bwd z
      map_mul' := fwd.map_mul'
      map_add' := fwd.map_add' }

theorem locAwayInfEquivOverlap_algebraMap (r : H.ChartInf) :
    H.locAwayInfEquivOverlap (algebraMap H.ChartInf (Localization.Away (cX H.infPoly)) r) =
      H.glueHomInf r :=
  IsLocalization.Away.lift_eq (cX H.infPoly) H.glueHomInf_cX_isUnit r

noncomputable def j0 : Spec (.of H.OverlapRing) ⟶ Spec (.of H.Chart0) :=
  Spec.map (CommRingCat.ofHom (algebraMap H.Chart0 H.OverlapRing))

noncomputable def jInf : Spec (.of H.OverlapRing) ⟶ Spec (.of H.ChartInf) :=
  Spec.map (CommRingCat.ofHom H.glueHomInf.toRingHom)

instance isOpenImmersion_j0 : IsOpenImmersion H.j0 :=
  IsOpenImmersion.of_isLocalization (cX H.poly)

instance isOpenImmersion_jInf : IsOpenImmersion H.jInf := by
  let j_loc : Spec (.of (Localization.Away (cX H.infPoly))) ⟶ Spec (.of H.ChartInf) :=
    Spec.map (CommRingCat.ofHom (algebraMap H.ChartInf (Localization.Away (cX H.infPoly))))
  have : IsOpenImmersion j_loc := IsOpenImmersion.of_isLocalization (cX H.infPoly)
  let e_iso : CommRingCat.of (Localization.Away (cX H.infPoly)) ≅ CommRingCat.of H.OverlapRing :=
    H.locAwayInfEquivOverlap.toCommRingCatIso
  have hfac : H.jInf = (Scheme.Spec.mapIso e_iso.op).hom ≫ j_loc := by
    dsimp only [jInf, j_loc, Scheme.Spec_map, Quiver.Hom.unop_op]
    change Spec.map (CommRingCat.ofHom H.glueHomInf.toRingHom) =
      Spec.map e_iso.hom ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (H.locAwayInfEquivOverlap_algebraMap r).symm
  rw [hfac]
  infer_instance

/-- The glued two-chart hyperelliptic curve `X_H = U₀ ⊔_{U_{0∞}} U_∞` in `Scheme.{0}`. -/
noncomputable def hyperScheme : Scheme.{0} :=
  pushout H.j0 H.jInf

noncomputable def inl : Spec (.of H.Chart0) ⟶ H.hyperScheme :=
  pushout.inl H.j0 H.jInf

noncomputable def inr : Spec (.of H.ChartInf) ⟶ H.hyperScheme :=
  pushout.inr H.j0 H.jInf

instance isOpenImmersion_inl : IsOpenImmersion H.inl := by
  dsimp only [inl, hyperScheme, pushout, Limits.pushout.inl]
  infer_instance

instance isOpenImmersion_inr : IsOpenImmersion H.inr := by
  dsimp only [inr, hyperScheme, pushout, Limits.pushout.inr]
  infer_instance

noncomputable def toBase0 : Spec (.of H.Chart0) ⟶ Spec (.of AlgebraicNumbers) :=
  Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers H.Chart0))

noncomputable def toBaseInf : Spec (.of H.ChartInf) ⟶ Spec (.of AlgebraicNumbers) :=
  Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers H.ChartInf))

theorem j0_toBase0_eq_jInf_toBaseInf : H.j0 ≫ H.toBase0 = H.jInf ≫ H.toBaseInf := by
  dsimp only [j0, jInf, toBase0, toBaseInf]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (H.glueHom0.commutes c).trans (H.glueHomInf.commutes c).symm

/-- Structure morphism `X_H ⟶ Spec(AlgebraicNumbers)`. -/
noncomputable def hyperHom : H.hyperScheme ⟶ Spec (.of AlgebraicNumbers) :=
  pushout.desc H.toBase0 H.toBaseInf H.j0_toBase0_eq_jInf_toBaseInf

@[simp, reassoc]
theorem inl_hyperHom : H.inl ≫ H.hyperHom = H.toBase0 :=
  pushout.inl_desc H.toBase0 H.toBaseInf H.j0_toBase0_eq_jInf_toBaseInf

@[simp, reassoc]
theorem inr_hyperHom : H.inr ≫ H.hyperHom = H.toBaseInf :=
  pushout.inr_desc H.toBase0 H.toBaseInf H.j0_toBase0_eq_jInf_toBaseInf

theorem hyperScheme_eq_inl_or_inr (p : H.hyperScheme) :
    (∃ x : Spec (.of H.Chart0), H.inl x = p) ∨ (∃ y : Spec (.of H.ChartInf), H.inr y = p) := by
  obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span H.j0 H.jInf) p
  cases i with
  | none =>
      left
      refine ⟨H.j0 xi, ?_⟩
      have hw := colimit.w (span H.j0 H.jInf) WalkingSpan.Hom.fst
      exact congrArg (fun f : Spec (.of H.OverlapRing) ⟶ H.hyperScheme => f xi) hw
  | some b =>
      cases b with
      | left => left; exact ⟨xi, rfl⟩
      | right => right; exact ⟨xi, rfl⟩

theorem range_inl_union_range_inr :
    Set.range H.inl ∪ Set.range H.inr = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  exact H.hyperScheme_eq_inl_or_inr p

theorem inl_eq_inr_iff {x : Spec (.of H.Chart0)} {y : Spec (.of H.ChartInf)} :
    H.inl x = H.inr y ↔ ∃ z : Spec (.of H.OverlapRing), H.j0 z = x ∧ H.jInf z = y := by
  constructor
  · intro hxy
    have hcol : colimit.ι (span H.j0 H.jInf) WalkingSpan.left x =
        colimit.ι (span H.j0 H.jInf) WalkingSpan.right y := hxy
    obtain ⟨k, fi, fj, z, hzx, hzy⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := span H.j0 H.jInf)).mp hcol
    cases k with
    | none =>
        have hfi : fi = WalkingSpan.Hom.fst := Subsingleton.elim _ _
        have hfj : fj = WalkingSpan.Hom.snd := Subsingleton.elim _ _
        subst hfi; subst hfj
        exact ⟨z, hzx, hzy⟩
    | some b =>
        cases b with
        | left => exact nomatch fj
        | right => exact nomatch fi
  · rintro ⟨z, rfl, rfl⟩
    have hw : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
    change (H.j0 ≫ H.inl) z = (H.jInf ≫ H.inr) z
    rw [hw]

theorem range_inl_inter_range_inr :
    Set.range H.inl ∩ Set.range H.inr = Set.range (H.j0 ≫ H.inl) := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨z, rfl, _⟩ := H.inl_eq_inr_iff.mp hy.symm
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨⟨H.j0 z, rfl⟩, ⟨H.jInf z, ?_⟩⟩
    have hw : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
    change (H.jInf ≫ H.inr) z = (H.j0 ≫ H.inl) z
    rw [hw]

instance smoothOfRelDim1_hyperHom : SmoothOfRelativeDimension 1 H.hyperHom := by
  let 𝒰 := Scheme.IsLocallyDirected.openCover (span H.j0 H.jInf)
  have hAff : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := by
    intro i
    cases i with
    | none => change IsAffine (Spec (.of H.OverlapRing)); infer_instance
    | some b =>
        cases b
        · change IsAffine (Spec (.of H.Chart0)); infer_instance
        · change IsAffine (Spec (.of H.ChartInf)); infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 1) 𝒰 fun i => ?_
  have : IsAffine (𝒰.X i) := hAff i
  rw [← HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)]
  cases i with
  | none =>
      have hw : colimit.ι (span H.j0 H.jInf) WalkingSpan.zero = H.j0 ≫ H.inl :=
        (colimit.w (span H.j0 H.jInf) WalkingSpan.Hom.fst).symm
      change SmoothOfRelativeDimension 1
        (colimit.ι (span H.j0 H.jInf) WalkingSpan.zero ≫ H.hyperHom)
      have hsm : SmoothOfRelativeDimension 1 ((H.j0 ≫ H.inl) ≫ H.hyperHom) := by
        rw [Category.assoc, H.inl_hyperHom]
        exact HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension 1)
          H.j0 H.toBase0 (smoothOfRelDim1_chart H.poly H.isCoprime_poly_derivative)
      simp only [hw]
      exact hsm
  | some b =>
      cases b with
      | left =>
          change SmoothOfRelativeDimension 1 (H.inl ≫ H.hyperHom)
          rw [H.inl_hyperHom]
          exact smoothOfRelDim1_chart H.poly H.isCoprime_poly_derivative
      | right =>
          change SmoothOfRelativeDimension 1 (H.inr ≫ H.hyperHom)
          rw [H.inr_hyperHom]
          exact smoothOfRelDim1_chart H.infPoly H.isCoprime_infPoly_derivative

instance smooth_hyperHom : Smooth H.hyperHom :=
  SmoothOfRelativeDimension.smooth (n := 1) (f := H.hyperHom)

instance locallyOfFiniteType_hyperHom : LocallyOfFiniteType H.hyperHom :=
  inferInstance

instance compactSpace_hyperScheme : CompactSpace H.hyperScheme := by
  rw [← isCompact_univ_iff, ← H.range_inl_union_range_inr]
  exact (isCompact_range H.inl.continuous).union (isCompact_range H.inr.continuous)

instance quasiCompact_hyperHom : QuasiCompact H.hyperHom :=
  inferInstance

instance quasiSeparatedSpace_hyperScheme : QuasiSeparatedSpace H.hyperScheme := by
  let U : Bool → H.hyperScheme.Opens := fun b =>
    if b then H.inr.opensRange else H.inl.opensRange
  have hcov : TopologicalSpace.IsOpenCover U := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro p _
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases H.hyperScheme_eq_inl_or_inr p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨false, ⟨x, rfl⟩⟩
    · exact ⟨true, ⟨y, rfl⟩⟩
  refine Scheme.quasiSeparatedSpace_of_isOpenCover U hcov (fun b => ?_) (fun b₁ b₂ => ?_)
  · cases b
    · exact isAffineOpen_opensRange H.inl
    · exact isAffineOpen_opensRange H.inr
  · cases b₁ <;> cases b₂
    · change IsCompact (Set.range H.inl ∩ Set.range H.inl)
      rw [Set.inter_self]
      exact isCompact_range H.inl.continuous
    · change IsCompact (Set.range H.inl ∩ Set.range H.inr)
      rw [H.range_inl_inter_range_inr]
      exact isCompact_range (H.j0 ≫ H.inl).continuous
    · change IsCompact (Set.range H.inr ∩ Set.range H.inl)
      rw [Set.inter_comm, H.range_inl_inter_range_inr]
      exact isCompact_range (H.j0 ≫ H.inl).continuous
    · change IsCompact (Set.range H.inr ∩ Set.range H.inr)
      rw [Set.inter_self]
      exact isCompact_range H.inr.continuous

instance quasiSeparated_hyperHom : QuasiSeparated H.hyperHom :=
  (quasiSeparated_iff_quasiSeparatedSpace H.hyperHom).mpr inferInstance

end OddHyperPoly


/-! ### 4c. `GeometricallyIntegral`, `IsProper`, `hyperSmoothCurve`, and exact genus `g` -/

theorem isIntegral_of_two_openImmersions {Z U₀ U₁ : Scheme.{0}}
    (u₀ : U₀ ⟶ Z) (u₁ : U₁ ⟶ Z) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    [IsIntegral U₀] [IsIntegral U₁]
    (hcov : Set.range u₀ ∪ Set.range u₁ = Set.univ)
    (hov : (Set.range u₀ ∩ Set.range u₁).Nonempty) :
    IsIntegral Z := by
  have hstalk : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := by
    intro z
    have hz : z ∈ Set.range u₀ ∪ Set.range u₁ := hcov ▸ Set.mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact isReduced_of_injective (u₀.stalkMap x).hom
        (ConcreteCategory.bijective_of_isIso (u₀.stalkMap x)).injective
    · exact isReduced_of_injective (u₁.stalkMap y).hom
        (ConcreteCategory.bijective_of_isIso (u₁.stalkMap y)).injective
  have hred : IsReduced Z := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
  have hne : Nonempty Z := ⟨u₀ (Nonempty.some inferInstance)⟩
  have hpre : PreirreducibleSpace Z := by
    refine ⟨fun s t hs ht hsn htn => ?_⟩
    rw [Set.univ_inter] at hsn htn ⊢
    have hpre_ne : ∀ {W : Scheme.{0}} (w : W ⟶ Z) [IsOpenImmersion w] {A : Set Z},
        (A ∩ Set.range w).Nonempty → (Set.univ ∩ w ⁻¹' A).Nonempty := by
      rintro W w _ A ⟨_, hzA, x, rfl⟩
      exact ⟨x, trivial, hzA⟩
    have hU₀_inter : ∀ {A B : Set Z}, IsOpen A → IsOpen B →
        (A ∩ Set.range u₀).Nonempty → (B ∩ Set.range u₀).Nonempty →
        ∃ x : U₀, u₀ x ∈ A ∧ u₀ x ∈ B := by
      intro A B hA hB hAu hBu
      obtain ⟨x, _, hxA, hxB⟩ := PreirreducibleSpace.isPreirreducible_univ (X := U₀)
        (u₀ ⁻¹' A) (u₀ ⁻¹' B) (hA.preimage u₀.continuous) (hB.preimage u₀.continuous)
        (hpre_ne u₀ hAu) (hpre_ne u₀ hBu)
      exact ⟨x, hxA, hxB⟩
    have hU₁_inter : ∀ {A B : Set Z}, IsOpen A → IsOpen B →
        (A ∩ Set.range u₁).Nonempty → (B ∩ Set.range u₁).Nonempty →
        ∃ y : U₁, u₁ y ∈ A ∧ u₁ y ∈ B := by
      intro A B hA hB hAu hBu
      obtain ⟨y, _, hyA, hyB⟩ := PreirreducibleSpace.isPreirreducible_univ (X := U₁)
        (u₁ ⁻¹' A) (u₁ ⁻¹' B) (hA.preimage u₁.continuous) (hB.preimage u₁.continuous)
        (hpre_ne u₁ hAu) (hpre_ne u₁ hBu)
      exact ⟨y, hyA, hyB⟩
    have hmem_other : ∀ {A : Set Z}, A.Nonempty → ¬ (A ∩ Set.range u₀).Nonempty →
        (A ∩ Set.range u₁).Nonempty := by
      intro A ⟨z, hzA⟩ hn0
      have hz : z ∈ Set.range u₀ ∪ Set.range u₁ := hcov ▸ Set.mem_univ z
      rcases hz with h0 | h1
      · exact False.elim (hn0 ⟨z, hzA, h0⟩)
      · exact ⟨z, hzA, h1⟩
    by_cases hs0 : (s ∩ Set.range u₀).Nonempty <;> by_cases ht0 : (t ∩ Set.range u₀).Nonempty
    · obtain ⟨x, hxs, hxt⟩ := hU₀_inter hs ht hs0 ht0
      exact ⟨u₀ x, hxs, hxt⟩
    · have ht1 : (t ∩ Set.range u₁).Nonempty := hmem_other htn ht0
      by_cases hs1 : (s ∩ Set.range u₁).Nonempty
      · obtain ⟨y, hys, hyt⟩ := hU₁_inter hs ht hs1 ht1
        exact ⟨u₁ y, hys, hyt⟩
      · exfalso
        have hov0 : ((Set.range u₀ ∩ Set.range u₁) ∩ Set.range u₀).Nonempty := by
          obtain ⟨z, hz0, hz1⟩ := hov
          exact ⟨z, ⟨hz0, hz1⟩, hz0⟩
        have hopen01 : IsOpen (Set.range u₀ ∩ Set.range u₁) :=
          u₀.isOpenEmbedding.isOpen_range.inter u₁.isOpenEmbedding.isOpen_range
        obtain ⟨x, hxs, _, hx1⟩ := hU₀_inter hs hopen01 hs0 hov0
        exact hs1 ⟨u₀ x, hxs, hx1⟩
    · have hs1 : (s ∩ Set.range u₁).Nonempty := hmem_other hsn hs0
      by_cases ht1 : (t ∩ Set.range u₁).Nonempty
      · obtain ⟨y, hys, hyt⟩ := hU₁_inter hs ht hs1 ht1
        exact ⟨u₁ y, hys, hyt⟩
      · exfalso
        have hov0 : ((Set.range u₀ ∩ Set.range u₁) ∩ Set.range u₀).Nonempty := by
          obtain ⟨z, hz0, hz1⟩ := hov
          exact ⟨z, ⟨hz0, hz1⟩, hz0⟩
        have hopen01 : IsOpen (Set.range u₀ ∩ Set.range u₁) :=
          u₀.isOpenEmbedding.isOpen_range.inter u₁.isOpenEmbedding.isOpen_range
        obtain ⟨x, hxt, _, hx1⟩ := hU₀_inter ht hopen01 ht0 hov0
        exact ht1 ⟨u₀ x, hxt, hx1⟩
    · have hs1 : (s ∩ Set.range u₁).Nonempty := hmem_other hsn hs0
      have ht1 : (t ∩ Set.range u₁).Nonempty := hmem_other htn ht0
      obtain ⟨y, hys, hyt⟩ := hU₁_inter hs ht hs1 ht1
      exact ⟨u₁ y, hys, hyt⟩
  have hirr : IrreducibleSpace Z := { toPreirreducibleSpace := hpre, toNonempty := hne }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

namespace OddHyperPoly

variable {g : ℕ} (H : OddHyperPoly g)

instance geometricallyIntegral_hyperHom : GeometricallyIntegral H.hyperHom := by
  rw [GeometricallyIntegral.eq_geometrically]
  intro K _ y Z₀ fst₀ snd₀ hpbZ
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let _ : Algebra AlgebraicNumbers K := φ.hom.toAlgebra
  let Z := pullback H.hyperHom (Spec.map φ)
  let pZ : Z ⟶ H.hyperScheme := pullback.fst H.hyperHom (Spec.map φ)
  let qZ : Z ⟶ Spec (.of K) := pullback.snd H.hyperHom (Spec.map φ)
  let U₀ := pullback H.inl pZ
  let u₀ : U₀ ⟶ Z := pullback.snd H.inl pZ
  let U₁ := pullback H.inr pZ
  let u₁ : U₁ ⟶ Z := pullback.snd H.inr pZ
  have hpb0 : IsPullback (u₀ ≫ qZ) (pullback.fst H.inl pZ) (Spec.map φ) H.toBase0 := by
    have hp := (IsPullback.of_hasPullback H.inl pZ).paste_vert
      (IsPullback.of_hasPullback H.hyperHom (Spec.map φ))
    rw [H.inl_hyperHom] at hp
    exact hp.flip
  have e0 : U₀ ≅ Spec (.of (K ⊗[AlgebraicNumbers] H.Chart0)) :=
    hpb0.isoPullback ≪≫ pullbackSpecIso AlgebraicNumbers K H.Chart0
  have hdom0 : IsDomain (K ⊗[AlgebraicNumbers] H.Chart0) := H.isDomain_tensor_chartRing_poly K
  have hint0_spec : IsIntegral (Spec (.of (K ⊗[AlgebraicNumbers] H.Chart0))) :=
    (affine_isIntegral_iff _).mpr hdom0
  have hne0 : Nonempty U₀ := ⟨e0.inv (Nonempty.some inferInstance)⟩
  have hint0 : IsIntegral U₀ := isIntegral_of_isOpenImmersion e0.hom
  have hpb1 : IsPullback (u₁ ≫ qZ) (pullback.fst H.inr pZ) (Spec.map φ) H.toBaseInf := by
    have hp := (IsPullback.of_hasPullback H.inr pZ).paste_vert
      (IsPullback.of_hasPullback H.hyperHom (Spec.map φ))
    rw [H.inr_hyperHom] at hp
    exact hp.flip
  have e1 : U₁ ≅ Spec (.of (K ⊗[AlgebraicNumbers] H.ChartInf)) :=
    hpb1.isoPullback ≪≫ pullbackSpecIso AlgebraicNumbers K H.ChartInf
  have hdom1 : IsDomain (K ⊗[AlgebraicNumbers] H.ChartInf) := H.isDomain_tensor_chartRing_infPoly K
  have hint1_spec : IsIntegral (Spec (.of (K ⊗[AlgebraicNumbers] H.ChartInf))) :=
    (affine_isIntegral_iff _).mpr hdom1
  have hne1 : Nonempty U₁ := ⟨e1.inv (Nonempty.some inferInstance)⟩
  have hint1 : IsIntegral U₁ := isIntegral_of_isOpenImmersion e1.hom
  have hcov : Set.range u₀ ∪ Set.range u₁ = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases H.hyperScheme_eq_inl_or_inr (pZ z) with ⟨x, hx⟩ | ⟨y', hy'⟩
    · left
      change z ∈ Set.range (pullback.snd H.inl pZ)
      rw [IsOpenImmersion.range_pullbackSnd]
      exact ⟨x, hx⟩
    · right
      change z ∈ Set.range (pullback.snd H.inr pZ)
      rw [IsOpenImmersion.range_pullbackSnd]
      exact ⟨y', hy'⟩
  have hov : (Set.range u₀ ∩ Set.range u₁).Nonempty := by
    let U₀₁ := pullback (H.j0 ≫ H.inl) pZ
    let u₀₁ : U₀₁ ⟶ Z := pullback.snd (H.j0 ≫ H.inl) pZ
    have hpb01 : IsPullback (u₀₁ ≫ qZ) (pullback.fst (H.j0 ≫ H.inl) pZ)
        (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers H.OverlapRing))) := by
      have hp := (IsPullback.of_hasPullback (H.j0 ≫ H.inl) pZ).paste_vert
        (IsPullback.of_hasPullback H.hyperHom (Spec.map φ))
      rw [Category.assoc, H.inl_hyperHom] at hp
      have hj0_base : H.j0 ≫ H.toBase0 =
          Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers H.OverlapRing)) := by
        dsimp only [OddHyperPoly.j0, OddHyperPoly.toBase0]
        rw [← Spec.map_comp]
        rfl
      rw [hj0_base] at hp
      exact hp.flip
    have e01 : U₀₁ ≅ Spec (.of (K ⊗[AlgebraicNumbers] H.OverlapRing)) :=
      hpb01.isoPullback ≪≫ pullbackSpecIso AlgebraicNumbers K H.OverlapRing
    have hdom01 : IsDomain (K ⊗[AlgebraicNumbers] H.OverlapRing) := H.isDomain_tensor_locAway_cX K
    have hne01 : Nonempty (Spec (.of (K ⊗[AlgebraicNumbers] H.OverlapRing))) := inferInstance
    obtain ⟨w⟩ := hne01
    let z := u₀₁ (e01.inv w)
    refine ⟨z, ?_, ?_⟩
    · change z ∈ Set.range (pullback.snd H.inl pZ)
      rw [IsOpenImmersion.range_pullbackSnd]
      have hw : pZ z = (H.j0 ≫ H.inl) (pullback.fst (H.j0 ≫ H.inl) pZ (e01.inv w)) := by
        dsimp only [z, u₀₁]
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      change pZ z ∈ Set.range H.inl
      rw [hw]
      exact ⟨H.j0 _, rfl⟩
    · change z ∈ Set.range (pullback.snd H.inr pZ)
      rw [IsOpenImmersion.range_pullbackSnd]
      have hw : pZ z = (H.j0 ≫ H.inl) (pullback.fst (H.j0 ≫ H.inl) pZ (e01.inv w)) := by
        dsimp only [z, u₀₁]
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      change pZ z ∈ Set.range H.inr
      rw [hw]
      have hcomm : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
      have hpt : (H.j0 ≫ H.inl) (pullback.fst (H.j0 ≫ H.inl) pZ (e01.inv w)) =
          (H.jInf ≫ H.inr) (pullback.fst (H.j0 ≫ H.inl) pZ (e01.inv w)) :=
        congrArg (fun f : Spec (.of H.OverlapRing) ⟶ H.hyperScheme =>
          f (pullback.fst (H.j0 ≫ H.inl) pZ (e01.inv w))) hcomm
      rw [hpt]
      exact ⟨H.jInf _, rfl⟩
  have hintZ : IsIntegral Z := isIntegral_of_two_openImmersions u₀ u₁ hcov hov
  have hneZ₀ : Nonempty Z₀ := ⟨hpbZ.isoPullback.inv (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion hpbZ.isoPullback.hom

theorem spec_local_factor_of_mem_range {R : Type} [CommRing R] [IsLocalRing R]
    {U Z : Scheme.{0}} (u : U ⟶ Z) [IsOpenImmersion u]
    (f : Spec (.of R) ⟶ Z) (hf : f (IsLocalRing.closedPoint R) ∈ Set.range u) :
    ∃ g : Spec (.of R) ⟶ U, g ≫ u = f := by
  have hsub : Set.range f ⊆ Set.range u := by
    have hmem : IsLocalRing.closedPoint R ∈ f ⁻¹ᵁ u.opensRange := hf
    have htop : f ⁻¹ᵁ u.opensRange = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp hmem
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ (⊤ : (Spec (.of R)).Opens) := trivial
    rw [← htop] at hx
    exact hx
  exact ⟨IsOpenImmersion.lift u f hsub, IsOpenImmersion.lift_fac u f hsub⟩

theorem aeval_infPoly_eq {K : Type} [CommRing K] [Algebra AlgebraicNumbers K]
    (H : OddHyperPoly g) {x u y : K} (hxu : x * u = 1)
    (hy : y ^ 2 = Polynomial.aeval x H.poly) :
    (y * u ^ (g + 1)) ^ 2 = Polynomial.aeval u H.infPoly := by
  calc (y * u ^ (g + 1)) ^ 2
      = u ^ (2 * g + 2) * y ^ 2 := by ring
    _ = u ^ (2 * g + 2) * Polynomial.aeval x H.poly := by rw [hy]
    _ = Polynomial.aeval u H.infPoly := H.aeval_poly_mul_pow x u hxu

theorem aeval_poly_eq {K : Type} [CommRing K] [Algebra AlgebraicNumbers K]
    (H : OddHyperPoly g) {u x v : K} (hux : u * x = 1)
    (hv : v ^ 2 = Polynomial.aeval u H.infPoly) :
    (v * x ^ (g + 1)) ^ 2 = Polynomial.aeval x H.poly := by
  calc (v * x ^ (g + 1)) ^ 2
      = x ^ (2 * g + 2) * v ^ 2 := by ring
    _ = x ^ (2 * g + 2) * Polynomial.aeval u H.infPoly := by rw [hv]
    _ = Polynomial.aeval x H.poly := H.aeval_infPoly_mul_pow x u (by rw [mul_comm, hux])

theorem valuationRing_mem_of_sq_aeval {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra AlgebraicNumbers R] [Algebra AlgebraicNumbers K]
    [IsScalarTower AlgebraicNumbers R K]
    (p : AlgebraicNumbers[X]) {x y : K}
    (hx : ∃ rx : R, algebraMap R K rx = x)
    (hy : y ^ 2 = Polynomial.aeval x p) :
    ∃ ry : R, algebraMap R K ry = y := by
  obtain ⟨rx, rfl⟩ := hx
  let pR : R[X] := p.map (algebraMap AlgebraicNumbers R)
  have hyR : y ^ 2 = algebraMap R K (Polynomial.aeval rx pR) := by
    rw [hy]
    simp only [pR, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    ext c
    exact IsScalarTower.algebraMap_apply AlgebraicNumbers R K c
  exact valuationRing_mem_of_sq_mem ⟨Polynomial.aeval rx pR, hyR.symm⟩

theorem exists_lift_from_chart0 {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra AlgebraicNumbers R] [Algebra AlgebraicNumbers K]
    [IsScalarTower AlgebraicNumbers R K]
    (H : OddHyperPoly g) (φ₀ : H.Chart0 →ₐ[AlgebraicNumbers] K) :
    ∃ l : Spec (.of R) ⟶ H.hyperScheme,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l =
        Spec.map (CommRingCat.ofHom φ₀.toRingHom) ≫ H.inl ∧
      l ≫ H.hyperHom = Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R)) := by
  let x : K := φ₀ (cX H.poly)
  let y : K := φ₀ (cY H.poly)
  have hy : y ^ 2 = Polynomial.aeval x H.poly := by
    have hsq : cY H.poly ^ 2 = Polynomial.aeval (cX H.poly) H.poly := cY_sq H.poly
    have hmap := congrArg φ₀ hsq
    rw [map_pow, ← Polynomial.aeval_algHom_apply] at hmap
    exact hmap
  by_cases hx : ∃ rx : R, algebraMap R K rx = x
  · obtain ⟨rx, hrx⟩ := hx
    obtain ⟨ry, hry⟩ := valuationRing_mem_of_sq_aeval H.poly ⟨rx, hrx⟩ hy
    have hry_sq : ry ^ 2 = Polynomial.aeval rx H.poly := by
      apply IsFractionRing.injective R K
      rw [map_pow, hry, Polynomial.aeval_def, Polynomial.hom_eval₂]
      change y ^ 2 = Polynomial.eval₂ (RingHom.comp (algebraMap R K) (algebraMap AlgebraicNumbers R))
        (algebraMap R K rx) H.poly
      rw [← IsScalarTower.algebraMap_eq AlgebraicNumbers R K, hrx]
      exact hy
    let ψ₀ : H.Chart0 →ₐ[AlgebraicNumbers] R := chartRingLift H.poly rx ry hry_sq
    refine ⟨Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ H.inl, ?_, ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      let lhs : H.Chart0 →ₐ[AlgebraicNumbers] K :=
        (IsScalarTower.toAlgHom AlgebraicNumbers R K).comp ψ₀
      have heq : lhs = φ₀ := by
        apply chartRing_algHom_ext
        · show algebraMap R K (ψ₀ (cX H.poly)) = x
          rw [chartRingLift_cX, hrx]
        · show algebraMap R K (ψ₀ (cY H.poly)) = y
          rw [chartRingLift_cY, hry]
      exact congrArg AlgHom.toRingHom heq
    · rw [Category.assoc, H.inl_hyperHom]
      dsimp only [OddHyperPoly.toBase0]
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact ψ₀.commutes c
  · have hx_ne : x ≠ 0 := fun hx0 => hx ⟨0, by rw [map_zero, hx0]⟩
    have hu_mem : ∃ ru : R, algebraMap R K ru = x⁻¹ := by
      rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact False.elim (hx ⟨r, hr⟩)
      · exact ⟨r, hr⟩
    obtain ⟨ru, hru⟩ := hu_mem
    have hxu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_ne
    let v : K := y * (x⁻¹) ^ (g + 1)
    have hv : v ^ 2 = Polynomial.aeval (x⁻¹) H.infPoly :=
      aeval_infPoly_eq H hxu hy
    obtain ⟨rv, hrv⟩ := valuationRing_mem_of_sq_aeval H.infPoly ⟨ru, hru⟩ hv
    have hrv_sq : rv ^ 2 = Polynomial.aeval ru H.infPoly := by
      apply IsFractionRing.injective R K
      rw [map_pow, hrv, Polynomial.aeval_def, Polynomial.hom_eval₂]
      change v ^ 2 = Polynomial.eval₂ (RingHom.comp (algebraMap R K) (algebraMap AlgebraicNumbers R))
        (algebraMap R K ru) H.infPoly
      rw [← IsScalarTower.algebraMap_eq AlgebraicNumbers R K, hru]
      exact hv
    let ψInf : H.ChartInf →ₐ[AlgebraicNumbers] R := chartRingLift H.infPoly ru rv hrv_sq
    refine ⟨Spec.map (CommRingCat.ofHom ψInf.toRingHom) ≫ H.inr, ?_, ?_⟩
    · have hx_unit : IsUnit (φ₀ (cX H.poly)) := isUnit_iff_ne_zero.mpr hx_ne
      let φov_ring : H.OverlapRing →+* K := IsLocalization.Away.lift (cX H.poly) hx_unit
      let φov : H.OverlapRing →ₐ[AlgebraicNumbers] K :=
        { toRingHom := φov_ring
          commutes' := fun c => by
            change φov_ring (algebraMap H.Chart0 H.OverlapRing (algebraMap AlgebraicNumbers H.Chart0 c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact φ₀.commutes c }
      have h0 : Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.j0 =
          Spec.map (CommRingCat.ofHom φ₀.toRingHom) := by
        dsimp only [OddHyperPoly.j0]
        rw [← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact IsLocalization.Away.lift_eq (cX H.poly) hx_unit r
      have hxov : φov (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) = x :=
        IsLocalization.Away.lift_eq (cX H.poly) hx_unit (cX H.poly)
      have huov : φov H.overlapU = x⁻¹ := by
        apply mul_left_cancel₀ hx_ne
        have hmul := congrArg φov H.overlapX_mul_overlapU
        rw [map_mul, map_one, hxov] at hmul
        rw [hmul, hxu]
      have hyov : φov (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) = y :=
        IsLocalization.Away.lift_eq (cX H.poly) hx_unit (cY H.poly)
      have hInf : Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.jInf =
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            Spec.map (CommRingCat.ofHom ψInf.toRingHom) := by
        dsimp only [OddHyperPoly.jInf]
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        let lhs : H.ChartInf →ₐ[AlgebraicNumbers] K := φov.comp H.glueHomInf
        let rhs : H.ChartInf →ₐ[AlgebraicNumbers] K :=
          (IsScalarTower.toAlgHom AlgebraicNumbers R K).comp ψInf
        suffices lhs = rhs from congrArg AlgHom.toRingHom this
        apply chartRing_algHom_ext
        · show φov (H.glueHomInf (cX H.infPoly)) = algebraMap R K (ψInf (cX H.infPoly))
          rw [H.glueHomInf_cX, chartRingLift_cX, hru, huov]
        · show φov (H.glueHomInf (cY H.infPoly)) = algebraMap R K (ψInf (cY H.infPoly))
          rw [H.glueHomInf_cY, chartRingLift_cY, hrv]
          dsimp only [OddHyperPoly.overlapV, v]
          rw [map_mul, map_pow, huov, hyov, mul_comm]
      calc Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            (Spec.map (CommRingCat.ofHom ψInf.toRingHom) ≫ H.inr)
          = (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
              Spec.map (CommRingCat.ofHom ψInf.toRingHom)) ≫ H.inr := by rw [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.jInf) ≫ H.inr := by rw [← hInf]
        _ = Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ (H.jInf ≫ H.inr) := by rw [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ (H.j0 ≫ H.inl) := by
          have hcomm : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
          rw [← hcomm]
        _ = (Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.j0) ≫ H.inl := by rw [← Category.assoc]
        _ = Spec.map (CommRingCat.ofHom φ₀.toRingHom) ≫ H.inl := by rw [h0]
    · rw [Category.assoc, H.inr_hyperHom]
      dsimp only [OddHyperPoly.toBaseInf]
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact ψInf.commutes c

theorem exists_lift_from_chartInf {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra AlgebraicNumbers R] [Algebra AlgebraicNumbers K]
    [IsScalarTower AlgebraicNumbers R K]
    (H : OddHyperPoly g) (φInf : H.ChartInf →ₐ[AlgebraicNumbers] K) :
    ∃ l : Spec (.of R) ⟶ H.hyperScheme,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l =
        Spec.map (CommRingCat.ofHom φInf.toRingHom) ≫ H.inr ∧
      l ≫ H.hyperHom = Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R)) := by
  let u : K := φInf (cX H.infPoly)
  let v : K := φInf (cY H.infPoly)
  have hv : v ^ 2 = Polynomial.aeval u H.infPoly := by
    have hsq : cY H.infPoly ^ 2 = Polynomial.aeval (cX H.infPoly) H.infPoly := cY_sq H.infPoly
    have hmap := congrArg φInf hsq
    rw [map_pow, ← Polynomial.aeval_algHom_apply] at hmap
    exact hmap
  by_cases hu : ∃ ru : R, algebraMap R K ru = u
  · obtain ⟨ru, hru⟩ := hu
    obtain ⟨rv, hrv⟩ := valuationRing_mem_of_sq_aeval H.infPoly ⟨ru, hru⟩ hv
    have hrv_sq : rv ^ 2 = Polynomial.aeval ru H.infPoly := by
      apply IsFractionRing.injective R K
      rw [map_pow, hrv, Polynomial.aeval_def, Polynomial.hom_eval₂]
      change v ^ 2 = Polynomial.eval₂ (RingHom.comp (algebraMap R K) (algebraMap AlgebraicNumbers R))
        (algebraMap R K ru) H.infPoly
      rw [← IsScalarTower.algebraMap_eq AlgebraicNumbers R K, hru]
      exact hv
    let ψInf : H.ChartInf →ₐ[AlgebraicNumbers] R := chartRingLift H.infPoly ru rv hrv_sq
    refine ⟨Spec.map (CommRingCat.ofHom ψInf.toRingHom) ≫ H.inr, ?_, ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      congr 2
      apply CommRingCat.hom_ext
      let lhs : H.ChartInf →ₐ[AlgebraicNumbers] K :=
        (IsScalarTower.toAlgHom AlgebraicNumbers R K).comp ψInf
      have heq : lhs = φInf := by
        apply chartRing_algHom_ext
        · show algebraMap R K (ψInf (cX H.infPoly)) = u
          rw [chartRingLift_cX, hru]
        · show algebraMap R K (ψInf (cY H.infPoly)) = v
          rw [chartRingLift_cY, hrv]
      exact congrArg AlgHom.toRingHom heq
    · rw [Category.assoc, H.inr_hyperHom]
      dsimp only [OddHyperPoly.toBaseInf]
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact ψInf.commutes c
  · have hu_ne : u ≠ 0 := fun hu0 => hu ⟨0, by rw [map_zero, hu0]⟩
    have hx_mem : ∃ rx : R, algebraMap R K rx = u⁻¹ := by
      rcases ValuationRing.isInteger_or_isInteger R u with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact False.elim (hu ⟨r, hr⟩)
      · exact ⟨r, hr⟩
    obtain ⟨rx, hrx⟩ := hx_mem
    have hux : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
    let y : K := v * (u⁻¹) ^ (g + 1)
    have hy : y ^ 2 = Polynomial.aeval (u⁻¹) H.poly :=
      aeval_poly_eq H hux hv
    obtain ⟨ry, hry⟩ := valuationRing_mem_of_sq_aeval H.poly ⟨rx, hrx⟩ hy
    have hry_sq : ry ^ 2 = Polynomial.aeval rx H.poly := by
      apply IsFractionRing.injective R K
      rw [map_pow, hry, Polynomial.aeval_def, Polynomial.hom_eval₂]
      change y ^ 2 = Polynomial.eval₂ (RingHom.comp (algebraMap R K) (algebraMap AlgebraicNumbers R))
        (algebraMap R K rx) H.poly
      rw [← IsScalarTower.algebraMap_eq AlgebraicNumbers R K, hrx]
      exact hy
    let ψ₀ : H.Chart0 →ₐ[AlgebraicNumbers] R := chartRingLift H.poly rx ry hry_sq
    refine ⟨Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ H.inl, ?_, ?_⟩
    · have hx_unit : IsUnit (((algebraMap R K).comp ψ₀.toRingHom) (cX H.poly)) := by
        change IsUnit (algebraMap R K (ψ₀ (cX H.poly)))
        rw [chartRingLift_cX, hrx]
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hu_ne)
      let φov_ring : H.OverlapRing →+* K :=
        IsLocalization.Away.lift (cX H.poly) hx_unit
      let φov : H.OverlapRing →ₐ[AlgebraicNumbers] K :=
        { toRingHom := φov_ring
          commutes' := fun c => by
            change φov_ring (algebraMap H.Chart0 H.OverlapRing (algebraMap AlgebraicNumbers H.Chart0 c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact IsScalarTower.algebraMap_apply AlgebraicNumbers R K c ▸
              congrArg (algebraMap R K) (ψ₀.commutes c) }
      have h0 : Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.j0 =
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            Spec.map (CommRingCat.ofHom ψ₀.toRingHom) := by
        dsimp only [OddHyperPoly.j0]
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact IsLocalization.Away.lift_eq (cX H.poly) hx_unit r
      have hxov : φov (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) = u⁻¹ := by
        change φov_ring (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) = u⁻¹
        rw [IsLocalization.Away.lift_eq (cX H.poly) hx_unit, RingHom.comp_apply]
        change algebraMap R K (ψ₀ (cX H.poly)) = u⁻¹
        rw [chartRingLift_cX, hrx]
      have huov : φov H.overlapU = u := by
        apply mul_left_cancel₀ (inv_ne_zero hu_ne)
        have hmul := congrArg φov H.overlapX_mul_overlapU
        rw [map_mul, map_one, hxov] at hmul
        rw [hmul, inv_mul_cancel₀ hu_ne]
      have hyov : φov (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) = y := by
        change φov_ring (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) = y
        rw [IsLocalization.Away.lift_eq (cX H.poly) hx_unit, RingHom.comp_apply]
        change algebraMap R K (ψ₀ (cY H.poly)) = y
        rw [chartRingLift_cY, hry]
      have hInf : Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.jInf =
          Spec.map (CommRingCat.ofHom φInf.toRingHom) := by
        dsimp only [OddHyperPoly.jInf]
        rw [← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        let lhs : H.ChartInf →ₐ[AlgebraicNumbers] K := φov.comp H.glueHomInf
        suffices lhs = φInf from congrArg AlgHom.toRingHom this
        apply chartRing_algHom_ext
        · show φov (H.glueHomInf (cX H.infPoly)) = u
          rw [H.glueHomInf_cX, huov]
        · show φov (H.glueHomInf (cY H.infPoly)) = v
          rw [H.glueHomInf_cY]
          dsimp only [OddHyperPoly.overlapV]
          rw [map_mul, map_pow, huov, hyov]
          dsimp only [y]
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hu_ne, one_pow, mul_one]
      calc Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
            (Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ H.inl)
          = (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
              Spec.map (CommRingCat.ofHom ψ₀.toRingHom)) ≫ H.inl := by rw [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.j0) ≫ H.inl := by rw [← h0]
        _ = Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ (H.j0 ≫ H.inl) := by rw [Category.assoc]
        _ = Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ (H.jInf ≫ H.inr) := by
          have hcomm : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
          rw [hcomm]
        _ = (Spec.map (CommRingCat.ofHom φov.toRingHom) ≫ H.jInf) ≫ H.inr := by rw [← Category.assoc]
        _ = Spec.map (CommRingCat.ofHom φInf.toRingHom) ≫ H.inr := by rw [hInf]
    · rw [Category.assoc, H.inl_hyperHom]
      dsimp only [OddHyperPoly.toBase0]
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact ψ₀.commutes c

theorem valuative_existence_hyperHom : ValuativeCriterion.Existence H.hyperHom := by
  intro S
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective S.i₂
  let _ : Algebra AlgebraicNumbers S.R := φ₂.hom.toAlgebra
  let _ : Algebra AlgebraicNumbers S.K := (RingHom.comp (algebraMap S.R S.K) φ₂.hom).toAlgebra
  let _ : IsScalarTower AlgebraicNumbers S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (by ext c; rfl)
  have hi₂ : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers S.R)) := hφ₂.symm
  let ptK : Spec (.of S.K) := IsLocalRing.closedPoint S.K
  rcases H.hyperScheme_eq_inl_or_inr (S.i₁ ptK) with h0 | hInf
  · obtain ⟨g₀, hg₀⟩ := spec_local_factor_of_mem_range H.inl S.i₁ h0
    obtain ⟨φ₀_cat, hφ₀⟩ := Spec.map_surjective g₀
    have halg : ∀ c : AlgebraicNumbers,
        φ₀_cat.hom (algebraMap AlgebraicNumbers H.Chart0 c) = algebraMap AlgebraicNumbers S.K c := by
      have hw : g₀ ≫ H.toBase0 = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂ := by
        rw [← H.inl_hyperHom, ← Category.assoc, hg₀, S.commSq.w]
      rw [← hφ₀, hi₂] at hw
      dsimp only [OddHyperPoly.toBase0] at hw
      rw [← Spec.map_comp, ← Spec.map_comp] at hw
      have hhom := Quiver.Hom.op_inj (Scheme.Spec.map_injective hw)
      intro c
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hhom) c
    let φ₀ : H.Chart0 →ₐ[AlgebraicNumbers] S.K :=
      { toRingHom := φ₀_cat.hom, commutes' := halg }
    obtain ⟨l, hl1, hl2⟩ := exists_lift_from_chart0 (R := S.R) (K := S.K) H φ₀
    refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
    · rw [hl1]
      change Spec.map φ₀_cat ≫ H.inl = S.i₁
      rw [hφ₀, hg₀]
    · rw [hl2, ← hi₂]
  · obtain ⟨gInf, hgInf⟩ := spec_local_factor_of_mem_range H.inr S.i₁ hInf
    obtain ⟨φInf_cat, hφInf⟩ := Spec.map_surjective gInf
    have halg : ∀ c : AlgebraicNumbers,
        φInf_cat.hom (algebraMap AlgebraicNumbers H.ChartInf c) = algebraMap AlgebraicNumbers S.K c := by
      have hw : gInf ≫ H.toBaseInf = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂ := by
        rw [← H.inr_hyperHom, ← Category.assoc, hgInf, S.commSq.w]
      rw [← hφInf, hi₂] at hw
      dsimp only [OddHyperPoly.toBaseInf] at hw
      rw [← Spec.map_comp, ← Spec.map_comp] at hw
      have hhom := Quiver.Hom.op_inj (Scheme.Spec.map_injective hw)
      intro c
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hhom) c
    let φInf : H.ChartInf →ₐ[AlgebraicNumbers] S.K :=
      { toRingHom := φInf_cat.hom, commutes' := halg }
    obtain ⟨l, hl1, hl2⟩ := exists_lift_from_chartInf (R := S.R) (K := S.K) H φInf
    refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
    · rw [hl1]
      change Spec.map φInf_cat ≫ H.inr = S.i₁
      rw [hφInf, hgInf]
    · rw [hl2, ← hi₂]

theorem valuative_uniqueness_hyperHom : ValuativeCriterion.Uniqueness H.hyperHom := by
  intro S
  refine ⟨fun l₁ l₂ => ?_⟩
  suffices h : l₁.l = l₂.l by
    cases l₁; cases l₂; congr 1
  have hcompat : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ l₁.l =
      Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ l₂.l :=
    l₁.fac_left.trans l₂.fac_left.symm
  let s₀ : Spec (.of S.R) := IsLocalRing.closedPoint S.R
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  have hsame0 : ∀ g₁ g₂ : Spec (.of S.R) ⟶ Spec (.of H.Chart0),
      g₁ ≫ H.inl = l₁.l → g₂ ≫ H.inl = l₂.l → l₁.l = l₂.l := by
    intro g₁ g₂ hg₁ hg₂
    have heq : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ g₁ =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ g₂ := by
      apply (inferInstance : Mono H.inl).right_cancellation
      rw [Category.assoc, hg₁, Category.assoc, hg₂, hcompat]
    rw [← hg₁, ← hg₂, affine_spec_map_injective_of_algebraMap_injective hinj heq]
  have hsameInf : ∀ g₁ g₂ : Spec (.of S.R) ⟶ Spec (.of H.ChartInf),
      g₁ ≫ H.inr = l₁.l → g₂ ≫ H.inr = l₂.l → l₁.l = l₂.l := by
    intro g₁ g₂ hg₁ hg₂
    have heq : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ g₁ =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ g₂ := by
      apply (inferInstance : Mono H.inr).right_cancellation
      rw [Category.assoc, hg₁, Category.assoc, hg₂, hcompat]
    rw [← hg₁, ← hg₂, affine_spec_map_injective_of_algebraMap_injective hinj heq]
  have hcross : ∀ (a b : Spec (.of S.R) ⟶ H.hyperScheme),
      Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ a =
        Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ b →
      a s₀ ∈ Set.range H.inl → b s₀ ∈ Set.range H.inr →
      ∃ g_inf : Spec (.of S.R) ⟶ Spec (.of H.ChartInf), g_inf ≫ H.inr = a := by
    intro a b hab ha0 hbInf
    obtain ⟨ga, hga⟩ := spec_local_factor_of_mem_range H.inl a ha0
    obtain ⟨gb, hgb⟩ := spec_local_factor_of_mem_range H.inr b hbInf
    obtain ⟨φa, hφa⟩ := Spec.map_surjective ga
    obtain ⟨φb, hφb⟩ := Spec.map_surjective gb
    let ptK : Spec (.of S.K) := IsLocalRing.closedPoint S.K
    have hpt : H.inl ((Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ ga) ptK) =
        H.inr ((Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ gb) ptK) := by
      have h1 : H.inl ((Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ ga) ptK) =
          (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ a) ptK := by
        rw [← hga, ← Category.assoc]; rfl
      have h2 : H.inr ((Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ gb) ptK) =
          (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ b) ptK := by
        rw [← hgb, ← Category.assoc]; rfl
      rw [h1, h2, hab]
    obtain ⟨z, hz0, hzInf⟩ := H.inl_eq_inr_iff.mp hpt
    have hrange0 : Set.range (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ ga) ⊆
        Set.range H.j0 := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w ptK, ← hz0]
      exact ⟨z, rfl⟩
    have hrangeInf : Set.range (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ gb) ⊆
        Set.range H.jInf := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w ptK, ← hzInf]
      exact ⟨z, rfl⟩
    let gov0 := IsOpenImmersion.lift H.j0 (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ ga)
      hrange0
    let govInf := IsOpenImmersion.lift H.jInf (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ gb)
      hrangeInf
    have hgov_eq : gov0 = govInf := by
      apply (inferInstance : Mono (H.j0 ≫ H.inl)).right_cancellation
      have hl : gov0 ≫ H.j0 ≫ H.inl = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ a := by
        rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hga]
      have hr : govInf ≫ H.j0 ≫ H.inl = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ b := by
        have hcomm : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
        rw [hcomm, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hgb]
      rw [hl, hr, hab]
    obtain ⟨ψov, hψov⟩ := Spec.map_surjective gov0
    have hx_eq : ψov.hom (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) =
        algebraMap S.R S.K (φa.hom (cX H.poly)) := by
      have hfac := IsOpenImmersion.lift_fac H.j0
        (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ ga) hrange0
      change gov0 ≫ H.j0 = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ ga at hfac
      rw [← hψov, ← hφa] at hfac
      dsimp only [OddHyperPoly.j0] at hfac
      rw [← Spec.map_comp, ← Spec.map_comp] at hfac
      have hhom := Quiver.Hom.op_inj (Scheme.Spec.map_injective hfac)
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hhom) (cX H.poly)
    have hu_eq : ψov.hom (H.glueHomInf (cX H.infPoly)) =
        algebraMap S.R S.K (φb.hom (cX H.infPoly)) := by
      have hfac := IsOpenImmersion.lift_fac H.jInf
        (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ gb) hrangeInf
      change govInf ≫ H.jInf = Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ gb at hfac
      rw [← hgov_eq, ← hψov, ← hφb] at hfac
      dsimp only [OddHyperPoly.jInf] at hfac
      rw [← Spec.map_comp, ← Spec.map_comp] at hfac
      have hhom := Quiver.Hom.op_inj (Scheme.Spec.map_injective hfac)
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hhom) (cX H.infPoly)
    have hunit_K : algebraMap S.R S.K (φa.hom (cX H.poly) * φb.hom (cX H.infPoly)) = 1 := by
      rw [map_mul, ← hx_eq, ← hu_eq, H.glueHomInf_cX, ← map_mul, H.overlapX_mul_overlapU, map_one]
    have hunit_R : φa.hom (cX H.poly) * φb.hom (cX H.infPoly) = 1 :=
      hinj (by rw [hunit_K, map_one])
    have hx_unit : IsUnit (φa.hom (cX H.poly)) :=
      ⟨⟨φa.hom (cX H.poly), φb.hom (cX H.infPoly), hunit_R,
        (mul_comm (φb.hom (cX H.infPoly)) (φa.hom (cX H.poly))).trans hunit_R⟩, rfl⟩
    let ψR : H.OverlapRing →+* S.R := IsLocalization.Away.lift (cX H.poly) hx_unit
    let g_ov_R : Spec (.of S.R) ⟶ Spec (.of H.OverlapRing) := Spec.map (CommRingCat.ofHom ψR)
    have hga_fac : g_ov_R ≫ H.j0 = ga := by
      dsimp only [g_ov_R, OddHyperPoly.j0]
      rw [← Spec.map_comp, ← hφa]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact IsLocalization.Away.lift_eq (cX H.poly) hx_unit r
    refine ⟨g_ov_R ≫ H.jInf, ?_⟩
    have hcomm : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
    rw [Category.assoc, ← hcomm, ← Category.assoc, hga_fac, hga]
  rcases H.hyperScheme_eq_inl_or_inr (l₁.l s₀) with h10 | h1Inf <;>
    rcases H.hyperScheme_eq_inl_or_inr (l₂.l s₀) with h20 | h2Inf
  · obtain ⟨g₁, hg₁⟩ := spec_local_factor_of_mem_range H.inl l₁.l h10
    obtain ⟨g₂, hg₂⟩ := spec_local_factor_of_mem_range H.inl l₂.l h20
    exact hsame0 g₁ g₂ hg₁ hg₂
  · obtain ⟨g₁, hg₁⟩ := hcross l₁.l l₂.l hcompat h10 h2Inf
    obtain ⟨g₂, hg₂⟩ := spec_local_factor_of_mem_range H.inr l₂.l h2Inf
    exact hsameInf g₁ g₂ hg₁ hg₂
  · obtain ⟨g₂, hg₂⟩ := hcross l₂.l l₁.l hcompat.symm h20 h1Inf
    obtain ⟨g₁, hg₁⟩ := spec_local_factor_of_mem_range H.inr l₁.l h1Inf
    exact hsameInf g₁ g₂ hg₁ hg₂
  · obtain ⟨g₁, hg₁⟩ := spec_local_factor_of_mem_range H.inr l₁.l h1Inf
    obtain ⟨g₂, hg₂⟩ := spec_local_factor_of_mem_range H.inr l₂.l h2Inf
    exact hsameInf g₁ g₂ hg₁ hg₂

instance isProper_hyperHom : IsProper H.hyperHom :=
  IsProper.of_valuativeCriterion H.hyperHom
    (ValuativeCriterion.iff.mpr ⟨H.valuative_existence_hyperHom, H.valuative_uniqueness_hyperHom⟩)

/-! ### 4d. `hyperSmoothCurve`, `(hyperSmoothCurve H).field ≃ₐ[AlgebraicNumbers] HyperField H`, and `(hyperSmoothCurve H).genus = g` -/

noncomputable def hyperSmoothCurve : SmoothCurve AlgebraicNumbers :=
  ⟨H.hyperScheme, H.hyperHom⟩

instance isIntegral_hyperScheme : IsIntegral H.hyperScheme :=
  GeometricallyIntegral.isIntegral_of_subsingleton H.hyperHom

theorem ofPoly_eq_aeval (P : AlgebraicNumbers[X]) :
    H.ofPoly P = Polynomial.aeval H.hyperX P := by
  dsimp only [ofPoly, hyperX]
  have h1 : Polynomial.aeval (RatFunc.X : RatFunc AlgebraicNumbers) P =
      algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) P := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
        simp only [Polynomial.aeval_monomial]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
        rfl
  rw [← h1]
  have h2 := Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom AlgebraicNumbers (RatFunc AlgebraicNumbers) (HyperField H))
    (RatFunc.X : RatFunc AlgebraicNumbers) P
  exact h2.symm

theorem hyperY_sq_aeval : H.hyperY ^ 2 = Polynomial.aeval H.hyperX H.poly := by
  rw [H.hyperY_sq, ← H.ofPoly_eq_aeval H.poly]
  rfl

theorem chartRing_exists_decomp {k : Type} [Field k] (h : k[X]) (r : ChartRing h) :
    ∃ A B : k[X], r = Polynomial.aeval (cX h) A + Polynomial.aeval (cX h) B * cY h := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨Polynomial.C a, 0, ?_⟩
      simp only [map_zero, zero_mul, add_zero, Polynomial.aeval_C]
      rfl
  | add p q hp hq =>
      obtain ⟨A₁, B₁, h₁⟩ := hp
      obtain ⟨A₂, B₂, h₂⟩ := hq
      refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
      rw [map_add, h₁, h₂, map_add, map_add]
      ring
  | mul_X p i hp =>
      obtain ⟨A, B, hAB⟩ := hp
      rw [map_mul, hAB]
      fin_cases i
      · refine ⟨A * Polynomial.X, B * Polynomial.X, ?_⟩
        change _ * cX h = _
        simp only [map_mul, Polynomial.aeval_X]
        ring
      · refine ⟨B * h, A, ?_⟩
        change _ * cY h = _
        rw [add_mul, mul_assoc, ← sq, cY_sq h, map_mul]
        ring

theorem chartRingLift_poly_injective :
    Function.Injective (chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨A, B, rfl⟩ := chartRing_exists_decomp H.poly r
  have haeval : ∀ P : AlgebraicNumbers[X],
      chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval (Polynomial.aeval (cX H.poly) P) =
        H.ofPoly P := by
    intro P
    rw [← Polynomial.aeval_algHom_apply (chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval)
      (cX H.poly) P, chartRingLift_cX, H.ofPoly_eq_aeval]
  rw [map_add, map_mul, haeval A, haeval B, chartRingLift_cY] at hr
  have hAB : H.ofRat (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) A) +
      H.ofRat (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers) B) * H.hyperY = 0 := hr
  have hA0 : A = 0 := by
    have hca := congrArg H.coordA hAB
    rw [H.coordA_ofRat_add_mul_Y,
      show (0 : HyperField H) = H.ofRat 0 + H.ofRat 0 * H.hyperY by simp,
      H.coordA_ofRat_add_mul_Y,
      ← map_zero (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers))] at hca
    exact RatFunc.algebraMap_injective _ hca
  have hB0 : B = 0 := by
    have hcb := congrArg H.coordB hAB
    rw [H.coordB_ofRat_add_mul_Y,
      show (0 : HyperField H) = H.ofRat 0 + H.ofRat 0 * H.hyperY by simp,
      H.coordB_ofRat_add_mul_Y,
      ← map_zero (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers))] at hcb
    exact RatFunc.algebraMap_injective _ hcb
  rw [hA0, hB0]
  simp

noncomputable def chart0ToOpensIso :
    CommRingCat.of H.Chart0 ≅ Γ(H.hyperScheme, H.inl.opensRange) :=
  let _ : IsIso (H.inl.app H.inl.opensRange) := Scheme.Hom.isIso_app H.inl H.inl.opensRange le_rfl
  (Scheme.ΓSpecIso (.of H.Chart0)).symm ≪≫
    (Spec (.of H.Chart0)).presheaf.mapIso (eqToIso H.inl.preimage_opensRange).op ≪≫
    (asIso (H.inl.app H.inl.opensRange)).symm

theorem chart0ToOpensIso_algebraMap (a : AlgebraicNumbers) :
    H.hyperScheme.presheaf.germ H.inl.opensRange (genericPoint H.hyperScheme)
      ((genericPoint_eq_of_isOpenImmersion H.inl) ▸
        ⟨genericPoint (Spec (.of H.Chart0)), rfl⟩)
      (H.chart0ToOpensIso.hom (algebraMap AlgebraicNumbers H.Chart0 a)) =
    SmoothCurve.constants H.hyperHom a := by
  let U₀ := H.inl.opensRange
  have hgen : genericPoint H.hyperScheme ∈ U₀ :=
    (genericPoint_eq_of_isOpenImmersion H.inl) ▸
      ⟨genericPoint (Spec (.of H.Chart0)), rfl⟩
  let _ : IsIso (H.inl.app U₀) := Scheme.Hom.isIso_app H.inl U₀ le_rfl
  have happ : H.hyperHom.appTop ≫ H.hyperScheme.presheaf.map (homOfLE le_top).op ≫
      H.chart0ToOpensIso.inv =
      H.toBase0.appTop ≫ (Scheme.ΓSpecIso (.of H.Chart0)).hom := by
    dsimp only [chart0ToOpensIso, Iso.trans_inv, Iso.symm_inv, Iso.op, Functor.mapIso_inv,
      asIso_inv]
    rw [← Category.assoc, ← Category.assoc]
    have hnat : H.hyperScheme.presheaf.map (homOfLE le_top).op ≫ H.inl.app U₀ =
        H.inl.appTop ≫ (Spec (.of H.Chart0)).presheaf.map
          (homOfLE (le_top : H.inl ⁻¹ᵁ U₀ ≤ ⊤)).op :=
      H.inl.naturality (homOfLE (le_top : U₀ ≤ ⊤)).op
    have hpre_id : (Spec (.of H.Chart0)).presheaf.map
          (homOfLE (le_top : H.inl ⁻¹ᵁ U₀ ≤ ⊤)).op ≫
        ((Spec (.of H.Chart0)).presheaf.mapIso (eqToIso H.inl.preimage_opensRange).op).inv =
        𝟙 _ := by
      change (Spec (.of H.Chart0)).presheaf.map (homOfLE (le_top : H.inl ⁻¹ᵁ U₀ ≤ ⊤)).op ≫
        (Spec (.of H.Chart0)).presheaf.map (eqToIso H.inl.preimage_opensRange).op.inv = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp]
      have hhom : (homOfLE (le_top : H.inl ⁻¹ᵁ U₀ ≤ ⊤)).op ≫
          (eqToIso H.inl.preimage_opensRange).op.inv = 𝟙 (Opposite.op ⊤) := Subsingleton.elim _ _
      rw [hhom, CategoryTheory.Functor.map_id]
    calc H.hyperHom.appTop ≫ H.hyperScheme.presheaf.map (homOfLE le_top).op ≫
          H.inl.app U₀ ≫ ((Spec (.of H.Chart0)).presheaf.mapIso (eqToIso H.inl.preimage_opensRange).op).inv ≫
          (Scheme.ΓSpecIso (.of H.Chart0)).hom
        = H.hyperHom.appTop ≫ (H.hyperScheme.presheaf.map (homOfLE le_top).op ≫ H.inl.app U₀) ≫
            ((Spec (.of H.Chart0)).presheaf.mapIso (eqToIso H.inl.preimage_opensRange).op).inv ≫
            (Scheme.ΓSpecIso (.of H.Chart0)).hom := by
          simp only [Category.assoc]
      _ = H.hyperHom.appTop ≫ H.inl.appTop ≫
            ((Spec (.of H.Chart0)).presheaf.map (homOfLE (le_top : H.inl ⁻¹ᵁ U₀ ≤ ⊤)).op ≫
              ((Spec (.of H.Chart0)).presheaf.mapIso (eqToIso H.inl.preimage_opensRange).op).inv) ≫
            (Scheme.ΓSpecIso (.of H.Chart0)).hom := by
          rw [hnat]
          simp only [Category.assoc]
      _ = (H.inl ≫ H.hyperHom).appTop ≫ 𝟙 _ ≫ (Scheme.ΓSpecIso (.of H.Chart0)).hom := by
          rw [Scheme.Hom.comp_appTop, hpre_id]
          simp only [Category.assoc]
      _ = H.toBase0.appTop ≫ (Scheme.ΓSpecIso (.of H.Chart0)).hom := by
          rw [H.inl_hyperHom, Category.id_comp]
  have hbase : (Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv ≫ H.toBase0.appTop ≫
      (Scheme.ΓSpecIso (.of H.Chart0)).hom =
      CommRingCat.ofHom (algebraMap AlgebraicNumbers H.Chart0) := by
    dsimp only [OddHyperPoly.toBase0]
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hsec : H.chart0ToOpensIso.hom (algebraMap AlgebraicNumbers H.Chart0 a) =
      H.hyperScheme.presheaf.map (homOfLE le_top).op
        (H.hyperHom.appTop ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv a)) := by
    have h1 := congrArg (fun f : CommRingCat.of AlgebraicNumbers ⟶ Γ(H.hyperScheme, U₀) => f a)
      (show CommRingCat.ofHom (algebraMap AlgebraicNumbers H.Chart0) ≫ H.chart0ToOpensIso.hom =
          (Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv ≫ H.hyperHom.appTop ≫
            H.hyperScheme.presheaf.map (homOfLE le_top).op by
        rw [← hbase]
        simp only [Category.assoc, ← happ]
        simp only [Iso.inv_hom_id, Category.comp_id])
    exact h1
  rw [hsec]
  have hgerm : H.hyperScheme.presheaf.germ U₀ (genericPoint H.hyperScheme) hgen
      (H.hyperScheme.presheaf.map (homOfLE le_top).op
        (H.hyperHom.appTop ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv a))) =
      H.hyperScheme.presheaf.germ ⊤ (genericPoint H.hyperScheme) trivial
        (H.hyperHom.appTop ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv a)) :=
    congrArg (fun f : Γ(H.hyperScheme, ⊤) ⟶ H.hyperScheme.presheaf.stalk (genericPoint H.hyperScheme) =>
      f (H.hyperHom.appTop ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv a)))
      (H.hyperScheme.presheaf.germ_res (homOfLE le_top) (genericPoint H.hyperScheme) hgen)
  exact hgerm

noncomputable def hyperSmoothCurveToHyperField :
    (H.hyperSmoothCurve).field →ₐ[AlgebraicNumbers] HyperField H :=
  let U₀ := H.inl.opensRange
  letI : Nonempty (Spec (.of H.Chart0)) := inferInstance
  letI : Nonempty U₀ := ⟨⟨H.inl (Classical.arbitrary (Spec (.of H.Chart0))),
    Classical.arbitrary (Spec (.of H.Chart0)), rfl⟩⟩
  have hU₀_aff : IsAffineOpen U₀ := isAffineOpen_opensRange H.inl
  letI : IsFractionRing Γ(H.hyperScheme, U₀) H.hyperScheme.functionField :=
    functionField_isFractionRing_of_isAffineOpen H.hyperScheme U₀ hU₀_aff
  let φ₀ : Γ(H.hyperScheme, U₀) →+* HyperField H :=
    (chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval).toRingHom.comp
      H.chart0ToOpensIso.inv.hom
  have hφ₀_inj : Function.Injective φ₀ := by
    refine H.chartRingLift_poly_injective.comp ?_
    intro x y hxy
    have h := congrArg H.chart0ToOpensIso.hom hxy
    simpa using h
  { toRingHom := IsFractionRing.lift (A := Γ(H.hyperScheme, U₀))
      (K := H.hyperScheme.functionField) hφ₀_inj
    commutes' := fun a => by
      change (IsFractionRing.lift (A := Γ(H.hyperScheme, U₀))
        (K := H.hyperScheme.functionField) hφ₀_inj) (SmoothCurve.constants H.hyperHom a) =
        algebraMap AlgebraicNumbers (HyperField H) a
      rw [← H.chart0ToOpensIso_algebraMap a]
      change (IsFractionRing.lift (A := Γ(H.hyperScheme, U₀))
        (K := H.hyperScheme.functionField) hφ₀_inj)
        (algebraMap Γ(H.hyperScheme, U₀) H.hyperScheme.functionField
          (H.chart0ToOpensIso.hom (algebraMap AlgebraicNumbers H.Chart0 a))) = _
      rw [← IsLocalization.mk'_one (M := nonZeroDivisors Γ(H.hyperScheme, U₀))
        H.hyperScheme.functionField _, IsFractionRing.lift_mk']
      simp only [Submonoid.coe_one, map_one, div_one]
      dsimp only [φ₀, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hinv : H.chart0ToOpensIso.inv (H.chart0ToOpensIso.hom (algebraMap AlgebraicNumbers H.Chart0 a)) =
          algebraMap AlgebraicNumbers H.Chart0 a := by
        change (H.chart0ToOpensIso.hom ≫ H.chart0ToOpensIso.inv) (algebraMap AlgebraicNumbers H.Chart0 a) = _
        simp
      rw [hinv, AlgHom.commutes] }

theorem hyperSmoothCurveToHyperField_germ (s : Γ(H.hyperScheme, H.inl.opensRange))
    (hgen : genericPoint H.hyperScheme ∈ H.inl.opensRange) :
    H.hyperSmoothCurveToHyperField
      (H.hyperScheme.presheaf.germ H.inl.opensRange (genericPoint H.hyperScheme) hgen s) =
      chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval (H.chart0ToOpensIso.inv s) := by
  let U₀ := H.inl.opensRange
  have hU₀_ne : Nonempty U₀ :=
    ⟨⟨H.inl (Classical.arbitrary (Spec (.of H.Chart0))),
      Classical.arbitrary (Spec (.of H.Chart0)), rfl⟩⟩
  have hU₀_aff : IsAffineOpen U₀ := isAffineOpen_opensRange H.inl
  have hfrac : IsFractionRing Γ(H.hyperScheme, U₀) H.hyperScheme.functionField :=
    @functionField_isFractionRing_of_isAffineOpen H.hyperScheme _ U₀ hU₀_aff hU₀_ne
  let φ₀ : Γ(H.hyperScheme, U₀) →+* HyperField H :=
    (chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval).toRingHom.comp
      H.chart0ToOpensIso.inv.hom
  have hφ₀_inj : Function.Injective φ₀ := by
    refine H.chartRingLift_poly_injective.comp ?_
    intro x y hxy
    have h := congrArg H.chart0ToOpensIso.hom hxy
    simpa using h
  change (@IsFractionRing.lift Γ(H.hyperScheme, U₀) _ H.hyperScheme.functionField _
      (HyperField H) _ (@Scheme.germToFunctionField H.hyperScheme _ U₀ hU₀_ne).hom.toAlgebra
      hfrac φ₀ hφ₀_inj)
    ((@Scheme.germToFunctionField H.hyperScheme _ U₀ hU₀_ne).hom.toAlgebra.algebraMap s) = _
  rw [← @IsLocalization.mk'_one Γ(H.hyperScheme, U₀) _ (nonZeroDivisors Γ(H.hyperScheme, U₀))
    H.hyperScheme.functionField _ (@Scheme.germToFunctionField H.hyperScheme _ U₀ hU₀_ne).hom.toAlgebra
    hfrac s,
    @IsFractionRing.lift_mk' Γ(H.hyperScheme, U₀) _ H.hyperScheme.functionField _
      (HyperField H) _ (@Scheme.germToFunctionField H.hyperScheme _ U₀ hU₀_ne).hom.toAlgebra
      hfrac φ₀ hφ₀_inj s 1]
  simp [φ₀]

noncomputable def hyperSmoothCurve_field_equiv :
    (H.hyperSmoothCurve).field ≃ₐ[AlgebraicNumbers] HyperField H := by
  refine AlgEquiv.ofBijective H.hyperSmoothCurveToHyperField
    ⟨H.hyperSmoothCurveToHyperField.injective, ?_⟩
  intro z
  let U₀ := H.inl.opensRange
  have hgen : genericPoint H.hyperScheme ∈ U₀ :=
    (genericPoint_eq_of_isOpenImmersion H.inl) ▸
      ⟨genericPoint (Spec (.of H.Chart0)), rfl⟩
  have hofPoly_mem : ∀ P : AlgebraicNumbers[X],
      H.ofPoly P ∈ Set.range H.hyperSmoothCurveToHyperField := by
    intro P
    refine ⟨H.hyperScheme.presheaf.germ U₀ (genericPoint H.hyperScheme) hgen
      (H.chart0ToOpensIso.hom (Polynomial.aeval (cX H.poly) P)), ?_⟩
    rw [H.hyperSmoothCurveToHyperField_germ]
    have hinv : H.chart0ToOpensIso.inv (H.chart0ToOpensIso.hom (Polynomial.aeval (cX H.poly) P)) =
        Polynomial.aeval (cX H.poly) P := by
      change (H.chart0ToOpensIso.hom ≫ H.chart0ToOpensIso.inv) _ = _
      simp
    rw [hinv, ← Polynomial.aeval_algHom_apply
      (chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval) (cX H.poly) P,
      chartRingLift_cX, ← H.ofPoly_eq_aeval]
  have hofRat_mem : ∀ r : RatFunc AlgebraicNumbers,
      H.ofRat r ∈ Set.range H.hyperSmoothCurveToHyperField := by
    intro r
    induction r using RatFunc.induction_on with
    | f P Q hQ =>
        obtain ⟨a, ha⟩ := hofPoly_mem P
        obtain ⟨b, hb⟩ := hofPoly_mem Q
        refine ⟨a / b, ?_⟩
        rw [map_div₀, ha, hb]
        dsimp only [ofPoly]
        rw [← map_div₀]
  have hy_mem : H.hyperY ∈ Set.range H.hyperSmoothCurveToHyperField := by
    refine ⟨H.hyperScheme.presheaf.germ U₀ (genericPoint H.hyperScheme) hgen
      (H.chart0ToOpensIso.hom (cY H.poly)), ?_⟩
    rw [H.hyperSmoothCurveToHyperField_germ]
    have hinv : H.chart0ToOpensIso.inv (H.chart0ToOpensIso.hom (cY H.poly)) = cY H.poly := by
      change (H.chart0ToOpensIso.hom ≫ H.chart0ToOpensIso.inv) _ = _
      simp
    rw [hinv, chartRingLift_cY]
  obtain ⟨za, hza⟩ := hofRat_mem (H.coordA z)
  obtain ⟨zb, hzb⟩ := hofRat_mem (H.coordB z)
  obtain ⟨zy, hzy⟩ := hy_mem
  refine ⟨za + zb * zy, ?_⟩
  rw [map_add, map_mul, hza, hzb, hzy, ← H.hyper_decomp z]

/-! ### 4e. Exact scheme genus `(H.hyperSmoothCurve).genus = g` -/

noncomputable def openImmersionToOpensIso {R : Type} [CommRing R]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι] :
    CommRingCat.of R ≅ Γ(H.hyperScheme, ι.opensRange) :=
  let _ : IsIso (ι.app ι.opensRange) := Scheme.Hom.isIso_app ι ι.opensRange le_rfl
  (Scheme.ΓSpecIso (.of R)).symm ≪≫
    (Spec (.of R)).presheaf.mapIso (eqToIso ι.preimage_opensRange).op ≪≫
    (asIso (ι.app ι.opensRange)).symm

noncomputable def openImmersionToFieldRingHom {R : Type} [CommRing R] [IsDomain R]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι] :
    R →+* (H.hyperSmoothCurve).field :=
  letI : Nonempty ι.opensRange :=
    ⟨⟨ι (genericPoint (Spec (.of R))), genericPoint (Spec (.of R)), rfl⟩⟩
  (H.hyperScheme.germToFunctionField ι.opensRange).hom.comp
    (H.openImmersionToOpensIso ι).hom.hom

theorem openImmersionToField_algebraMap {R : Type} [CommRing R] [IsDomain R]
    [Algebra AlgebraicNumbers R]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι]
    (hcomm : ι ≫ H.hyperHom = Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R)))
    (a : AlgebraicNumbers) :
    H.openImmersionToFieldRingHom ι (algebraMap AlgebraicNumbers R a) =
      algebraMap AlgebraicNumbers (H.hyperSmoothCurve).field a := by
  let U := ι.opensRange
  let _ : Nonempty U :=
    ⟨⟨ι (genericPoint (Spec (.of R))), genericPoint (Spec (.of R)), rfl⟩⟩
  have hgen : genericPoint H.hyperScheme ∈ U :=
    (genericPoint_eq_of_isOpenImmersion ι) ▸
      ⟨genericPoint (Spec (.of R)), rfl⟩
  let _ : IsIso (ι.app U) := Scheme.Hom.isIso_app ι U le_rfl
  have happ : H.hyperHom.appTop ≫ H.hyperScheme.presheaf.map (homOfLE le_top).op ≫
      (H.openImmersionToOpensIso ι).inv =
      (Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R))).appTop ≫
        (Scheme.ΓSpecIso (.of R)).hom := by
    dsimp only [openImmersionToOpensIso, Iso.trans_inv, Iso.symm_inv, Iso.op, Functor.mapIso_inv,
      asIso_inv]
    rw [← Category.assoc, ← Category.assoc]
    have hnat : H.hyperScheme.presheaf.map (homOfLE le_top).op ≫ ι.app U =
        ι.appTop ≫ (Spec (.of R)).presheaf.map
          (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op :=
      ι.naturality (homOfLE (le_top : U ≤ ⊤)).op
    have hpre_id : (Spec (.of R)).presheaf.map
          (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op ≫
        ((Spec (.of R)).presheaf.mapIso (eqToIso ι.preimage_opensRange).op).inv =
        𝟙 _ := by
      change (Spec (.of R)).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op ≫
        (Spec (.of R)).presheaf.map (eqToIso ι.preimage_opensRange).op.inv = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp]
      have hhom : (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op ≫
          (eqToIso ι.preimage_opensRange).op.inv = 𝟙 (Opposite.op ⊤) := Subsingleton.elim _ _
      rw [hhom, CategoryTheory.Functor.map_id]
    calc H.hyperHom.appTop ≫ H.hyperScheme.presheaf.map (homOfLE le_top).op ≫
          ι.app U ≫ ((Spec (.of R)).presheaf.mapIso (eqToIso ι.preimage_opensRange).op).inv ≫
          (Scheme.ΓSpecIso (.of R)).hom
        = H.hyperHom.appTop ≫ (H.hyperScheme.presheaf.map (homOfLE le_top).op ≫ ι.app U) ≫
            ((Spec (.of R)).presheaf.mapIso (eqToIso ι.preimage_opensRange).op).inv ≫
            (Scheme.ΓSpecIso (.of R)).hom := by
          simp only [Category.assoc]
      _ = H.hyperHom.appTop ≫ ι.appTop ≫
            ((Spec (.of R)).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op ≫
              ((Spec (.of R)).presheaf.mapIso (eqToIso ι.preimage_opensRange).op).inv) ≫
            (Scheme.ΓSpecIso (.of R)).hom := by
          rw [hnat]
          simp only [Category.assoc]
      _ = (ι ≫ H.hyperHom).appTop ≫ 𝟙 _ ≫ (Scheme.ΓSpecIso (.of R)).hom := by
          rw [Scheme.Hom.comp_appTop, hpre_id]
          simp only [Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R))).appTop ≫
            (Scheme.ΓSpecIso (.of R)).hom := by
          rw [hcomm, Category.id_comp]
  have hbase : (Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R))).appTop ≫
      (Scheme.ΓSpecIso (.of R)).hom =
      CommRingCat.ofHom (algebraMap AlgebraicNumbers R) := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hsec : (H.openImmersionToOpensIso ι).hom (algebraMap AlgebraicNumbers R a) =
      H.hyperScheme.presheaf.map (homOfLE le_top).op
        (H.hyperHom.appTop ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv a)) := by
    exact congrArg (fun f : CommRingCat.of AlgebraicNumbers ⟶ Γ(H.hyperScheme, U) => f a)
      (show CommRingCat.ofHom (algebraMap AlgebraicNumbers R) ≫ (H.openImmersionToOpensIso ι).hom =
          (Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv ≫ H.hyperHom.appTop ≫
            H.hyperScheme.presheaf.map (homOfLE le_top).op by
        rw [← hbase]
        simp only [Category.assoc, ← happ]
        simp only [Iso.inv_hom_id, Category.comp_id])
  change H.hyperScheme.presheaf.germ U (genericPoint H.hyperScheme) _
    ((H.openImmersionToOpensIso ι).hom (algebraMap AlgebraicNumbers R a)) =
    SmoothCurve.constants H.hyperHom a
  rw [hsec]
  exact congrArg (fun f : Γ(H.hyperScheme, ⊤) ⟶ H.hyperScheme.presheaf.stalk (genericPoint H.hyperScheme) =>
    f (H.hyperHom.appTop ((Scheme.ΓSpecIso (.of AlgebraicNumbers)).inv a)))
    (H.hyperScheme.presheaf.germ_res (homOfLE le_top) (genericPoint H.hyperScheme) _)

noncomputable def openImmersionToFieldAlgHom {R : Type} [CommRing R] [IsDomain R]
    [Algebra AlgebraicNumbers R]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι]
    (hcomm : ι ≫ H.hyperHom = Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers R))) :
    R →ₐ[AlgebraicNumbers] (H.hyperSmoothCurve).field :=
  { toRingHom := H.openImmersionToFieldRingHom ι
    commutes' := H.openImmersionToField_algebraMap ι hcomm }

theorem openImmersionToField_mem_localRing {R : Type} [CommRing R] [IsDomain R]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι]
    {pt : (H.hyperSmoothCurve).X} (hpt : pt ∈ ι.opensRange) (r : R) :
    H.openImmersionToFieldRingHom ι r ∈ SmoothCurve.localRing pt := by
  have hne : Nonempty ι.opensRange :=
    ⟨⟨ι (genericPoint (Spec (.of R))), genericPoint (Spec (.of R)), rfl⟩⟩
  refine ⟨H.hyperScheme.presheaf.germ ι.opensRange pt hpt ((H.openImmersionToOpensIso ι).hom r), ?_⟩
  exact @Scheme.algebraMap_germ_eq_germToFunctionField H.hyperScheme _ ι.opensRange hne pt hpt
    ((H.openImmersionToOpensIso ι).hom r)

theorem openImmersionToField_bezout_inv_mem_localRing {R : Type} [CommRing R] [IsDomain R]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι]
    {pt : (H.hyperSmoothCurve).X} (hpt : pt ∈ ι.opensRange)
    {a₁ d₁ a₂ d₂ : R} (hbez : a₁ * d₁ + a₂ * d₂ = 1) :
    (∃ w ∈ SmoothCurve.localRing pt, H.openImmersionToFieldRingHom ι d₁ * w = 1) ∨
      (∃ w ∈ SmoothCurve.localRing pt, H.openImmersionToFieldRingHom ι d₂ * w = 1) := by
  have hne : Nonempty ι.opensRange :=
    ⟨⟨ι (genericPoint (Spec (.of R))), genericPoint (Spec (.of R)), rfl⟩⟩
  let ρ : R →+* ((H.hyperSmoothCurve).X.presheaf.stalk pt) :=
    (H.hyperScheme.presheaf.germ ι.opensRange pt hpt).hom.comp (H.openImmersionToOpensIso ι).hom.hom
  have hρ_alg : ∀ r : R,
      algebraMap ((H.hyperSmoothCurve).X.presheaf.stalk pt) (H.hyperSmoothCurve).field (ρ r) =
        H.openImmersionToFieldRingHom ι r := fun r =>
    @Scheme.algebraMap_germ_eq_germToFunctionField H.hyperScheme _ ι.opensRange hne pt hpt
      ((H.openImmersionToOpensIso ι).hom r)
  have hunit : IsUnit (ρ d₁) ∨ IsUnit (ρ d₂) := by
    by_contra hnot
    obtain ⟨hnot1, hnot2⟩ := not_or.mp hnot
    have hm1 : ρ d₁ ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnot1)
    have hm2 : ρ d₂ ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnot2)
    have hsum_mem : ρ a₁ * ρ d₁ + ρ a₂ * ρ d₂ ∈ IsLocalRing.maximalIdeal _ :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ (ρ a₁) hm1) (Ideal.mul_mem_left _ (ρ a₂) hm2)
    have hone_mem : (1 : (H.hyperSmoothCurve).X.presheaf.stalk pt) ∈ IsLocalRing.maximalIdeal _ := by
      rwa [← map_mul, ← map_mul, ← map_add, hbez, map_one] at hsum_mem
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      ((Ideal.eq_top_iff_one _).mpr hone_mem)
  rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
  · left
    refine ⟨algebraMap ((H.hyperSmoothCurve).X.presheaf.stalk pt) (H.hyperSmoothCurve).field ↑(u⁻¹),
      ⟨↑(u⁻¹), rfl⟩, ?_⟩
    rw [← hρ_alg d₁, ← hu, ← map_mul, Units.mul_inv, map_one]
  · right
    refine ⟨algebraMap ((H.hyperSmoothCurve).X.presheaf.stalk pt) (H.hyperSmoothCurve).field ↑(u⁻¹),
      ⟨↑(u⁻¹), rfl⟩, ?_⟩
    rw [← hρ_alg d₂, ← hu, ← map_mul, Units.mul_inv, map_one]

theorem openImmersionToField_comp {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (ψ : R →+* S) (j : Spec (.of S) ⟶ Spec (.of R))
    (hj : j = Spec.map (CommRingCat.ofHom ψ)) [IsOpenImmersion j]
    (ι : Spec (.of R) ⟶ H.hyperScheme) [IsOpenImmersion ι] (r : R) :
    H.openImmersionToFieldRingHom (j ≫ ι) (ψ r) = H.openImmersionToFieldRingHom ι r := by
  let U := ι.opensRange
  let W := (j ≫ ι).opensRange
  have hU_ne : Nonempty U :=
    ⟨⟨ι (genericPoint (Spec (.of R))), genericPoint (Spec (.of R)), rfl⟩⟩
  have hW_ne : Nonempty W :=
    ⟨⟨(j ≫ ι) (genericPoint (Spec (.of S))), genericPoint (Spec (.of S)), rfl⟩⟩
  have hWU : W ≤ U := by
    rintro _ ⟨z, rfl⟩
    exact ⟨j z, rfl⟩
  let _ : IsIso (ι.app U) := Scheme.Hom.isIso_app ι U le_rfl
  let _ : IsIso ((j ≫ ι).app W) := Scheme.Hom.isIso_app (j ≫ ι) W le_rfl
  have hsec_eq : H.hyperScheme.presheaf.map (homOfLE hWU).op
      ((H.openImmersionToOpensIso ι).hom r) =
      (H.openImmersionToOpensIso (j ≫ ι)).hom (ψ r) := by
    have hrhs : CommRingCat.ofHom ψ ≫ (H.openImmersionToOpensIso (j ≫ ι)).hom ≫ (j ≫ ι).app W =
        CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
          (Spec (.of S)).presheaf.map (eqToIso (j ≫ ι).preimage_opensRange).op.hom := by
      dsimp only [W, openImmersionToOpensIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        asIso_inv]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hlhs : (H.openImmersionToOpensIso ι).hom ≫
        H.hyperScheme.presheaf.map (homOfLE hWU).op ≫ (j ≫ ι).app W =
        CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
          (Spec (.of S)).presheaf.map (eqToIso (j ≫ ι).preimage_opensRange).op.hom := by
      have hnat_ι : H.hyperScheme.presheaf.map (homOfLE hWU).op ≫ ι.app W =
          ι.app U ≫ (Spec (.of R)).presheaf.map
            (homOfLE ((TopologicalSpace.Opens.map ι.base).monotone hWU)).op :=
        ι.naturality (homOfLE hWU).op
      have hiso_ι : (H.openImmersionToOpensIso ι).hom ≫ ι.app U =
          (Scheme.ΓSpecIso (.of R)).inv ≫
            (Spec (.of R)).presheaf.map (eqToIso ι.preimage_opensRange).op.hom := by
        dsimp only [U, openImmersionToOpensIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
          asIso_inv]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      have hmap_R : (Spec (.of R)).presheaf.map (eqToIso ι.preimage_opensRange).op.hom ≫
          (Spec (.of R)).presheaf.map
            (homOfLE ((TopologicalSpace.Opens.map ι.base).monotone hWU)).op =
          (Spec (.of R)).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ W ≤ ⊤)).op := by
        rw [← CategoryTheory.Functor.map_comp]
        congr 1
      have hnat_j : (Spec (.of R)).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ W ≤ ⊤)).op ≫
          j.app (ι ⁻¹ᵁ W) =
          j.appTop ≫ (Spec (.of S)).presheaf.map
            (homOfLE (le_top : j ⁻¹ᵁ (ι ⁻¹ᵁ W) ≤ ⊤)).op :=
        j.naturality (homOfLE (le_top : ι ⁻¹ᵁ W ≤ ⊤)).op
      have hbase_j : (Scheme.ΓSpecIso (.of R)).inv ≫ j.appTop =
          CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
        rw [hj, Scheme.ΓSpecIso_inv_naturality]
      have hmap_S : (Spec (.of S)).presheaf.map (eqToIso (j ≫ ι).preimage_opensRange).op.hom =
          (Spec (.of S)).presheaf.map (homOfLE (le_top : (j ≫ ι) ⁻¹ᵁ W ≤ ⊤)).op := by
        congr 1
      rw [hmap_S]
      change (H.openImmersionToOpensIso ι).hom ≫
        (H.hyperScheme.presheaf.map (homOfLE hWU).op ≫ ι.app W) ≫ j.app (ι ⁻¹ᵁ W) =
        CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
          (Spec (.of S)).presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (ι ⁻¹ᵁ W) ≤ ⊤)).op
      rw [hnat_ι]
      calc (H.openImmersionToOpensIso ι).hom ≫
            (ι.app U ≫ (Spec (.of R)).presheaf.map
              (homOfLE ((TopologicalSpace.Opens.map ι.base).monotone hWU)).op) ≫
            j.app (ι ⁻¹ᵁ W)
          = ((H.openImmersionToOpensIso ι).hom ≫ ι.app U) ≫
              ((Spec (.of R)).presheaf.map
                (homOfLE ((TopologicalSpace.Opens.map ι.base).monotone hWU)).op ≫
              j.app (ι ⁻¹ᵁ W)) := by
            simp only [Category.assoc]
        _ = (Scheme.ΓSpecIso (.of R)).inv ≫
              ((Spec (.of R)).presheaf.map (eqToIso ι.preimage_opensRange).op.hom ≫
                (Spec (.of R)).presheaf.map
                  (homOfLE ((TopologicalSpace.Opens.map ι.base).monotone hWU)).op) ≫
              j.app (ι ⁻¹ᵁ W) := by
            rw [hiso_ι]
            simp only [Category.assoc]
        _ = ((Scheme.ΓSpecIso (.of R)).inv ≫ j.appTop) ≫
              (Spec (.of S)).presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (ι ⁻¹ᵁ W) ≤ ⊤)).op := by
            rw [hmap_R, Category.assoc, hnat_j, ← Category.assoc]
        _ = CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of S)).inv ≫
              (Spec (.of S)).presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (ι ⁻¹ᵁ W) ≤ ⊤)).op := by
            rw [hbase_j, Category.assoc]
    have hmor : (H.openImmersionToOpensIso ι).hom ≫
        H.hyperScheme.presheaf.map (homOfLE hWU).op =
        CommRingCat.ofHom ψ ≫ (H.openImmersionToOpensIso (j ≫ ι)).hom := by
      rw [← cancel_mono ((j ≫ ι).app W), Category.assoc, Category.assoc]
      exact hlhs.trans hrhs.symm
    exact congrArg (fun f : CommRingCat.of R ⟶ Γ(H.hyperScheme, W) => f r) hmor
  change (@Scheme.germToFunctionField H.hyperScheme _ W hW_ne)
    ((H.openImmersionToOpensIso (j ≫ ι)).hom (ψ r)) =
    (@Scheme.germToFunctionField H.hyperScheme _ U hU_ne) ((H.openImmersionToOpensIso ι).hom r)
  rw [← hsec_eq]
  exact congrArg (fun f : Γ(H.hyperScheme, U) ⟶ H.hyperScheme.presheaf.stalk (genericPoint H.hyperScheme) =>
    f ((H.openImmersionToOpensIso ι).hom r))
    (H.hyperScheme.presheaf.germ_res (homOfLE hWU) (genericPoint H.hyperScheme) _)

theorem openImmersionToFieldRingHom_congr {S : Type} [CommRing S] [IsDomain S]
    (f₁ f₂ : Spec (.of S) ⟶ H.hyperScheme) [h₁ : IsOpenImmersion f₁] [h₂ : IsOpenImmersion f₂]
    (heq : f₁ = f₂) (s : S) :
    H.openImmersionToFieldRingHom f₁ s = H.openImmersionToFieldRingHom f₂ s := by
  subst heq
  have hinst : h₁ = h₂ := Subsingleton.elim _ _
  subst hinst
  rfl

theorem kaehler_D_aeval {k L : Type} [Field k] [Field L] [Algebra k L]
    (u : L) (p : k[X]) :
    KaehlerDifferential.D k L (Polynomial.aeval u p) =
      (Polynomial.aeval u p.derivative) • KaehlerDifferential.D k L u := by
  induction p using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_smul,
        Derivation.map_algebraMap]
  | add p q hp hq =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, add_smul, hp, hq]
  | monomial n a ih =>
      let p := Polynomial.C a * Polynomial.X ^ n
      have hsplit : Polynomial.C a * Polynomial.X ^ (n + 1) = p * Polynomial.X := by
        dsimp only [p]; ring
      have hder : (p * Polynomial.X).derivative = p.derivative * Polynomial.X + p := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      change KaehlerDifferential.D k L (Polynomial.aeval u (Polynomial.C a * Polynomial.X ^ (n + 1))) = _
      rw [hsplit, hder]
      have haev_mul : Polynomial.aeval u (p * Polynomial.X) = Polynomial.aeval u p * u := by
        rw [map_mul, Polynomial.aeval_X]
      have haev_der : Polynomial.aeval u (p.derivative * Polynomial.X + p) =
          u * Polynomial.aeval u p.derivative + Polynomial.aeval u p := by
        rw [map_add, map_mul, Polynomial.aeval_X, mul_comm]
      rw [haev_mul, Derivation.leibniz, ih, smul_smul, haev_der, add_smul, add_comm]

theorem chart_regular_form_of_coprime {h : AlgebraicNumbers[X]} [IsDomain (ChartRing h)]
    (hcop : IsCoprime h h.derivative)
    (ι : Spec (.of (ChartRing h)) ⟶ H.hyperScheme) [IsOpenImmersion ι]
    (hcomm : ι ≫ H.hyperHom = Spec.map (CommRingCat.ofHom (algebraMap AlgebraicNumbers (ChartRing h))))
    (h2v : (2 : (H.hyperSmoothCurve).field) *
      H.openImmersionToFieldRingHom ι (cY h) ≠ 0)
    (P : AlgebraicNumbers[X])
    {pt : (H.hyperSmoothCurve).X} (hpt : pt ∈ ι.opensRange) :
    ((Polynomial.aeval (H.openImmersionToFieldRingHom ι (cX h)) P) /
      ((2 : (H.hyperSmoothCurve).field) * H.openImmersionToFieldRingHom ι (cY h))) •
      KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field
        (H.openImmersionToFieldRingHom ι (cX h)) ∈
      SmoothCurve.formsOn AlgebraicNumbers (SmoothCurve.localRing pt : Set (H.hyperSmoothCurve).field) := by
  let φ : ChartRing h →ₐ[AlgebraicNumbers] (H.hyperSmoothCurve).field :=
    H.openImmersionToFieldAlgHom ι hcomm
  let u : (H.hyperSmoothCurve).field := φ (cX h)
  let v : (H.hyperSmoothCurve).field := φ (cY h)
  have h2v' : (2 : (H.hyperSmoothCurve).field) * v ≠ 0 := h2v
  have hv_sq : v ^ 2 = Polynomial.aeval u h := by
    dsimp only [u, v]
    rw [← map_pow, cY_sq, Polynomial.aeval_algHom_apply]
  have hD_rel : ((2 : (H.hyperSmoothCurve).field) * v) •
      KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field v =
      (Polynomial.aeval u h.derivative) •
        KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field u := by
    have h1 := congrArg (KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field) hv_sq
    rw [sq, Derivation.leibniz, kaehler_D_aeval] at h1
    rw [two_mul, add_smul]
    exact h1
  obtain ⟨A, B, hAB⟩ := hcop
  have h2_ne : (2 : AlgebraicNumbers) ≠ 0 := two_ne_zero
  let halfR : ChartRing h := algebraMap AlgebraicNumbers (ChartRing h) ((2 : AlgebraicNumbers)⁻¹)
  let a₁ : ChartRing h := halfR * (Polynomial.aeval (cX h) A * cY h)
  let d₁ : ChartRing h := (2 : ChartRing h) * cY h
  let a₂ : ChartRing h := Polynomial.aeval (cX h) B
  let d₂ : ChartRing h := Polynomial.aeval (cX h) h.derivative
  have hbez : a₁ * d₁ + a₂ * d₂ = 1 := by
    dsimp only [a₁, d₁, a₂, d₂]
    have hhalf_two : halfR * (2 : ChartRing h) = 1 := by
      dsimp only [halfR]
      rw [← map_ofNat (algebraMap AlgebraicNumbers (ChartRing h)) 2, ← map_mul,
        inv_mul_cancel₀ h2_ne, map_one]
    have hsm : halfR * (Polynomial.aeval (cX h) A * cY h) * ((2 : ChartRing h) * cY h) =
        Polynomial.aeval (cX h) A * (cY h) ^ 2 := by
      calc halfR * (Polynomial.aeval (cX h) A * cY h) * ((2 : ChartRing h) * cY h)
          = (halfR * (2 : ChartRing h)) * (Polynomial.aeval (cX h) A * (cY h) ^ 2) := by ring
        _ = Polynomial.aeval (cX h) A * (cY h) ^ 2 := by rw [hhalf_two, one_mul]
    rw [hsm, cY_sq, ← map_mul, ← map_mul, ← map_add, hAB, map_one]
  have hu_mem : u ∈ SmoothCurve.localRing pt :=
    H.openImmersionToField_mem_localRing ι hpt (cX h)
  have hv_mem : v ∈ SmoothCurve.localRing pt :=
    H.openImmersionToField_mem_localRing ι hpt (cY h)
  have hP_mem : Polynomial.aeval u P ∈ SmoothCurve.localRing pt := by
    have heq : Polynomial.aeval u P = H.openImmersionToFieldRingHom ι (Polynomial.aeval (cX h) P) :=
      Polynomial.aeval_algHom_apply φ (cX h) P
    rw [heq]
    exact H.openImmersionToField_mem_localRing ι hpt _
  rcases H.openImmersionToField_bezout_inv_mem_localRing ι hpt hbez with
    ⟨w, hw_mem, hw_eq⟩ | ⟨w, hw_mem, hw_eq⟩
  · have hd₁ : H.openImmersionToFieldRingHom ι d₁ = (2 : (H.hyperSmoothCurve).field) * v := by
      dsimp only [d₁, v, φ, openImmersionToFieldAlgHom, AlgHom.coe_mk]
      rw [map_mul, map_ofNat]
    rw [hd₁] at hw_eq
    have hdiv : Polynomial.aeval u P / ((2 : (H.hyperSmoothCurve).field) * v) =
        Polynomial.aeval u P * w := by
      rw [div_eq_iff h2v']
      calc Polynomial.aeval u P = Polynomial.aeval u P * (((2 : (H.hyperSmoothCurve).field) * v) * w) := by
            rw [hw_eq, mul_one]
        _ = Polynomial.aeval u P * w * ((2 : (H.hyperSmoothCurve).field) * v) := by ring
    change (Polynomial.aeval u P / ((2 : (H.hyperSmoothCurve).field) * v)) •
      KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field u ∈ _
    rw [hdiv]
    exact Submodule.subset_span ⟨Polynomial.aeval u P * w,
      (SmoothCurve.localRing pt).mul_mem hP_mem hw_mem, u, hu_mem, rfl⟩
  · have hd₂ : H.openImmersionToFieldRingHom ι d₂ = Polynomial.aeval u h.derivative := by
      change φ (Polynomial.aeval (cX h) h.derivative) = _
      exact (Polynomial.aeval_algHom_apply φ (cX h) h.derivative).symm
    rw [hd₂] at hw_eq
    have hDu : KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field u =
        (w * ((2 : (H.hyperSmoothCurve).field) * v)) •
          KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field v := by
      have h1 := congrArg (w • ·) hD_rel
      rw [smul_smul, smul_smul, mul_comm w (Polynomial.aeval u h.derivative), hw_eq, one_smul] at h1
      exact h1.symm
    change (Polynomial.aeval u P / ((2 : (H.hyperSmoothCurve).field) * v)) •
      KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field u ∈ _
    rw [hDu, smul_smul]
    have hsc : (Polynomial.aeval u P / ((2 : (H.hyperSmoothCurve).field) * v)) *
        (w * ((2 : (H.hyperSmoothCurve).field) * v)) =
        Polynomial.aeval u P * w := by
      calc (Polynomial.aeval u P / ((2 : (H.hyperSmoothCurve).field) * v)) *
            (w * ((2 : (H.hyperSmoothCurve).field) * v))
          = (Polynomial.aeval u P / ((2 : (H.hyperSmoothCurve).field) * v) *
              ((2 : (H.hyperSmoothCurve).field) * v)) * w := by ring
        _ = Polynomial.aeval u P * w := by rw [div_mul_cancel₀ _ h2v']
    rw [hsc]
    exact Submodule.subset_span ⟨Polynomial.aeval u P * w,
      (SmoothCurve.localRing pt).mul_mem hP_mem hw_mem, v, hv_mem, rfl⟩

set_option maxHeartbeats 600000 in
theorem hyperSmoothCurve_genus_eq_of_finite
    [Module.Finite AlgebraicNumbers (H.hyperSmoothCurve).forms] :
    (H.hyperSmoothCurve).genus = g := by
  let e := H.hyperSmoothCurve_field_equiv
  have hle : (H.hyperSmoothCurve).genus ≤ g :=
    H.smoothCurve_genus_le_of_algEquiv_hyperField H.hyperSmoothCurve e
  let xF : (H.hyperSmoothCurve).field := H.openImmersionToFieldRingHom H.inl (cX H.poly)
  let yF : (H.hyperSmoothCurve).field := H.openImmersionToFieldRingHom H.inl (cY H.poly)
  let uF : (H.hyperSmoothCurve).field := H.openImmersionToFieldRingHom H.inr (cX H.infPoly)
  let vF : (H.hyperSmoothCurve).field := H.openImmersionToFieldRingHom H.inr (cY H.infPoly)
  have hinl_apply : ∀ r : H.Chart0,
      e (H.openImmersionToFieldRingHom H.inl r) =
        chartRingLift H.poly H.hyperX H.hyperY H.hyperY_sq_aeval r := by
    intro r
    have hgen : genericPoint H.hyperScheme ∈ H.inl.opensRange :=
      (genericPoint_eq_of_isOpenImmersion H.inl) ▸
        ⟨genericPoint (Spec (.of H.Chart0)), rfl⟩
    have hg := H.hyperSmoothCurveToHyperField_germ ((H.openImmersionToOpensIso H.inl).hom r) hgen
    have heq_arg : H.openImmersionToFieldRingHom H.inl r =
        H.hyperScheme.presheaf.germ H.inl.opensRange (genericPoint H.hyperScheme) hgen
          ((H.openImmersionToOpensIso H.inl).hom r) := rfl
    change H.hyperSmoothCurveToHyperField (H.openImmersionToFieldRingHom H.inl r) = _
    rw [heq_arg, hg]
    have hinv : H.chart0ToOpensIso.inv ((H.openImmersionToOpensIso H.inl).hom r) = r := by
      change (H.chart0ToOpensIso.hom ≫ H.chart0ToOpensIso.inv) r = r
      simp
    rw [hinv]
  have hexF : e xF = H.hyperX := by
    dsimp only [xF]
    rw [hinl_apply, chartRingLift_cX]
  have heyF : e yF = H.hyperY := by
    dsimp only [yF]
    rw [hinl_apply, chartRingLift_cY]
  have h2yF : (2 : (H.hyperSmoothCurve).field) * yF ≠ 0 := by
    intro h0
    have hm := congrArg e h0
    rw [map_mul, map_ofNat, heyF, map_zero] at hm
    exact H.two_mul_hyperY_ne_zero hm
  have hpush : H.j0 ≫ H.inl = H.jInf ≫ H.inr := pushout.condition
  have hu_ov : uF = H.openImmersionToFieldRingHom (H.j0 ≫ H.inl) H.overlapU := by
    have h1 := (H.openImmersionToField_comp H.glueHomInf.toRingHom H.jInf rfl H.inr
      (cX H.infPoly)).symm
    have h2 := H.openImmersionToFieldRingHom_congr (H.j0 ≫ H.inl) (H.jInf ≫ H.inr) hpush
      (H.glueHomInf.toRingHom (cX H.infPoly))
    dsimp only [uF]
    rw [h1, ← h2]
    congr 1
    exact H.glueHomInf_cX
  have hxu : xF * uF = 1 := by
    have hx_ov : xF = H.openImmersionToFieldRingHom (H.j0 ≫ H.inl)
        (algebraMap H.Chart0 H.OverlapRing (cX H.poly)) :=
      (H.openImmersionToField_comp (algebraMap H.Chart0 H.OverlapRing) H.j0 rfl H.inl
        (cX H.poly)).symm
    rw [hx_ov, hu_ov, ← map_mul, H.overlapX_mul_overlapU, map_one]
  have hv_eq : vF = yF * uF ^ (g + 1) := by
    have hy_ov : yF = H.openImmersionToFieldRingHom (H.j0 ≫ H.inl)
        (algebraMap H.Chart0 H.OverlapRing (cY H.poly)) :=
      (H.openImmersionToField_comp (algebraMap H.Chart0 H.OverlapRing) H.j0 rfl H.inl
        (cY H.poly)).symm
    have hv_ov : vF = H.openImmersionToFieldRingHom (H.j0 ≫ H.inl) H.overlapV := by
      have h1 := (H.openImmersionToField_comp H.glueHomInf.toRingHom H.jInf rfl H.inr
        (cY H.infPoly)).symm
      have h2 := H.openImmersionToFieldRingHom_congr (H.j0 ≫ H.inl) (H.jInf ≫ H.inr) hpush
        (H.glueHomInf.toRingHom (cY H.infPoly))
      dsimp only [vF]
      rw [h1, ← h2]
      congr 1
      exact H.glueHomInf_cY
    rw [hv_ov, hy_ov, hu_ov, ← map_pow, ← map_mul]
    rfl
  have huF_ne : uF ≠ 0 := right_ne_zero_of_mul_eq_one hxu
  have h2vF : (2 : (H.hyperSmoothCurve).field) * vF ≠ 0 := by
    rw [hv_eq, ← mul_assoc]
    exact mul_ne_zero h2yF (pow_ne_zero (g + 1) huF_ne)
  have hDx_du : KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field xF =
      (- (xF ^ 2)) • KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field uF := by
    have hD1 : KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field (xF * uF) = 0 := by
      rw [hxu, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at hD1
    have hmul := congrArg (xF • ·) hD1
    rw [smul_add, smul_zero, smul_smul, smul_smul, hxu, one_smul,
      ← sq, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at hmul
    exact hmul
  let ω : Fin g → Ω[(H.hyperSmoothCurve).field⁄AlgebraicNumbers] := fun j =>
    ((xF ^ (j : ℕ)) / ((2 : (H.hyperSmoothCurve).field) * yF)) •
      KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field xF
  have hω_mem : ∀ j : Fin g, ω j ∈ (H.hyperSmoothCurve).forms := by
    intro j
    rw [SmoothCurve.forms, Submodule.mem_iInf]
    intro pt
    rcases H.hyperScheme_eq_inl_or_inr pt with ⟨q, hq⟩ | ⟨q, hq⟩
    · subst hq
      have hpt : (H.inl q : (H.hyperSmoothCurve).X) ∈ H.inl.opensRange := ⟨q, rfl⟩
      have hPj : xF ^ (j : ℕ) = Polynomial.aeval xF ((Polynomial.X : AlgebraicNumbers[X]) ^ (j : ℕ)) := by
        simp
      dsimp only [ω]
      rw [hPj]
      exact H.chart_regular_form_of_coprime H.isCoprime_poly_derivative H.inl H.inl_hyperHom
        h2yF ((Polynomial.X : AlgebraicNumbers[X]) ^ (j : ℕ)) hpt
    · subst hq
      have hpt : (H.inr q : (H.hyperSmoothCurve).X) ∈ H.inr.opensRange := ⟨q, rfl⟩
      have hω_inf : ω j =
          ((Polynomial.aeval uF (- ((Polynomial.X : AlgebraicNumbers[X]) ^ (g - 1 - (j : ℕ))))) /
            ((2 : (H.hyperSmoothCurve).field) * vF)) •
            KaehlerDifferential.D AlgebraicNumbers (H.hyperSmoothCurve).field uF := by
        dsimp only [ω]
        rw [hDx_du, smul_smul]
        congr 1
        have haev : Polynomial.aeval uF (- ((Polynomial.X : AlgebraicNumbers[X]) ^ (g - 1 - (j : ℕ)))) =
            - (uF ^ (g - 1 - (j : ℕ))) := by simp
        rw [haev, div_mul_eq_mul_div, div_eq_div_iff h2yF h2vF, hv_eq]
        have hexp : g + 1 = ((j : ℕ) + 2) + (g - 1 - (j : ℕ)) := by omega
        have hu_split : uF ^ (g + 1) = uF ^ ((j : ℕ) + 2) * uF ^ (g - 1 - (j : ℕ)) := by
          rw [hexp, pow_add]
        have hxu_pow : xF ^ (j : ℕ) * xF ^ 2 * uF ^ ((j : ℕ) + 2) = 1 := by
          rw [← pow_add, ← mul_pow, hxu, one_pow]
        calc xF ^ (j : ℕ) * (- (xF ^ 2)) * (2 * (yF * uF ^ (g + 1)))
            = - ((xF ^ (j : ℕ) * xF ^ 2 * uF ^ ((j : ℕ) + 2)) *
                (uF ^ (g - 1 - (j : ℕ)) * (2 * yF))) := by
              rw [hu_split]; ring
          _ = - (uF ^ (g - 1 - (j : ℕ))) * (2 * yF) := by
              rw [hxu_pow, one_mul]; ring
      rw [hω_inf]
      exact H.chart_regular_form_of_coprime H.isCoprime_infPoly_derivative H.inr H.inr_hyperHom
        h2vF (- (Polynomial.X ^ (g - 1 - (j : ℕ)))) hpt
  let ωSub : Fin g → (H.hyperSmoothCurve).forms := fun j => ⟨ω j, hω_mem j⟩
  have hli : LinearIndependent AlgebraicNumbers ωSub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_val : (∑ j : Fin g, c j • ω j) = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa using h1
    let ΦC : Ω[(H.hyperSmoothCurve).field⁄AlgebraicNumbers] →ₗ[AlgebraicNumbers]
        (H.hyperSmoothCurve).field :=
      ((H.pulledHyperDeriv e).liftKaehlerDifferential).restrictScalars AlgebraicNumbers
    have hΦ_ω : ∀ j : Fin g, e (ΦC (ω j)) = (H.hyperX ^ (j : ℕ)) / ((2 : HyperField H) * H.hyperY) := by
      intro j
      dsimp only [ΦC, ω, LinearMap.coe_restrictScalars]
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul,
        map_div₀, map_pow, map_mul, map_ofNat, hexF, heyF, H.pulledHyperDeriv_apply,
        e.apply_symm_apply, hexF, H.hyperDerivFun_hyperX, mul_one]
    have hsum_hyper : ∑ j : Fin g, c j • H.ofPoly (Polynomial.X ^ (j : ℕ)) = 0 := by
      have happ := congrArg (fun η => ((2 : HyperField H) * H.hyperY) * e (ΦC η)) hc_val
      simp only [map_zero, mul_zero, map_sum, LinearMap.map_smul_of_tower, Finset.mul_sum] at happ
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) happ
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes, hΦ_ω j]
      have hcancel : ((2 : HyperField H) * H.hyperY) *
          (algebraMap AlgebraicNumbers (HyperField H) (c j) *
            (H.hyperX ^ (j : ℕ) / ((2 : HyperField H) * H.hyperY))) =
          algebraMap AlgebraicNumbers (HyperField H) (c j) * H.hyperX ^ (j : ℕ) := by
        calc ((2 : HyperField H) * H.hyperY) *
              (algebraMap AlgebraicNumbers (HyperField H) (c j) *
                (H.hyperX ^ (j : ℕ) / ((2 : HyperField H) * H.hyperY)))
            = algebraMap AlgebraicNumbers (HyperField H) (c j) *
                (((2 : HyperField H) * H.hyperY) *
                  (H.hyperX ^ (j : ℕ) / ((2 : HyperField H) * H.hyperY))) := by ring
          _ = algebraMap AlgebraicNumbers (HyperField H) (c j) * H.hyperX ^ (j : ℕ) := by
              rw [mul_div_cancel₀ _ H.two_mul_hyperY_ne_zero]
      rw [hcancel, H.ofPoly_eq_aeval, map_pow, Polynomial.aeval_X]
    have hpoly_zero : (∑ j : Fin g, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) = 0 := by
      have hof : H.ofPoly (∑ j : Fin g, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) =
          ∑ j : Fin g, c j • H.ofPoly (Polynomial.X ^ (j : ℕ)) := by
        simp only [H.ofPoly_eq_aeval, map_sum, map_mul, Polynomial.aeval_C, Algebra.smul_def]
      rw [← hof] at hsum_hyper
      have hca := congrArg H.coordA
        (show H.ofRat (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers)
              (∑ j : Fin g, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))) +
            H.ofRat 0 * H.hyperY =
            H.ofRat 0 + H.ofRat 0 * H.hyperY by
          simpa [ofPoly] using hsum_hyper)
      rw [H.coordA_ofRat_add_mul_Y, H.coordA_ofRat_add_mul_Y,
        ← map_zero (algebraMap AlgebraicNumbers[X] (RatFunc AlgebraicNumbers))] at hca
      exact RatFunc.algebraMap_injective _ hca
    intro i
    have hcoeff := congrArg (fun P : AlgebraicNumbers[X] => P.coeff (i : ℕ)) hpoly_zero
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
    have hfin_sum : (∑ x : Fin g, if (i : ℕ) = (x : ℕ) then c x else 0) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        exact ite_eq_right_iff.mpr (fun hEq => False.elim (hbi (Fin.ext hEq.symm)))
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hfin_sum] at hcoeff
  have hge : g ≤ (H.hyperSmoothCurve).genus := by
    simpa [SmoothCurve.genus] using hli.fintype_card_le_finrank
  exact le_antisymm hle hge

instance moduleFinite_hyperSmoothCurve_forms :
    Module.Finite AlgebraicNumbers (H.hyperSmoothCurve).forms :=
  H.smoothCurve_forms_finite_of_algEquiv_hyperField H.hyperSmoothCurve
    H.hyperSmoothCurve_field_equiv

/-- **Exact Scheme Genus Theorem for Arbitrary-Genus Hyperelliptic Curves**:
for every `g : ℕ` and every `H : OddHyperPoly g`, the glued two-chart smooth proper curve
`H.hyperSmoothCurve : SmoothCurve AlgebraicNumbers` satisfies
`(H.hyperSmoothCurve).genus = g`. -/
theorem hyperSmoothCurve_genus_eq : (H.hyperSmoothCurve).genus = g :=
  H.hyperSmoothCurve_genus_eq_of_finite

end OddHyperPoly

end TruthMines.HyperellipticRiemannRochAndPlaneGenus
