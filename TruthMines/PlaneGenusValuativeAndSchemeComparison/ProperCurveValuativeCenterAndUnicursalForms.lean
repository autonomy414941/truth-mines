/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import TruthMines.PlaneGenusValuativeAndSchemeComparison.ValuativeRiemannRochAndUnicursalPlaneGenus

/-!
# Proper-Scheme Valuative Center Bridge and Unicursal Kähler Differential Vanishing

This module formalizes the `Scheme.{0}` geometric half of `EffectiveMordell.lean` (lines 1–123),
bridges Alpöge's scheme-theoretic differential space `SmoothCurve.forms` to valuation subrings via
the valuative criterion of properness, and establishes the master Lüroth–Ostrowski–properness
criterion for `EffectiveMordell.PlaneGenus`:

1. **Verbatim `EffectiveMordell` Top-Level Reductions (`effectiveMordell_plane_iff_jointStatement`,
   `effectiveMordell_statement_iff_joint_and_planeGenus`)**:
   Embeds the verbatim `EffectiveMordell.lean` declarations (`SmoothCurve`, `formsOn`, `forms`,
   `genus`, `PlaneGenus`, `HasModel`, `CurveHeights.Plane`, `Statement`, `JointStatement`) and
   proves `CurveHeights.Plane ↔ JointStatement` under `PlaneGenus`.
2. **Proper-Curve Valuative Center Theorem (`smoothCurve_exists_center_localRing_le`,
   `smoothCurve_forms_le_iInf_valuationSubring`)**:
   Applies `AlgebraicGeometry.IsProper.eq_valuativeCriterion` (`@[stacks 0BX5]`) to
   `C.hom : C.X ⟶ Spec (.of F)` on every `C : SmoothCurve F` over every field `F`, proving that
   every `F`-valuation subring `O : ValuationSubring C.field` admits a scheme point `x : C.X` whose
   stalk image satisfies `SmoothCurve.localRing x ≤ O.toSubring`, and consequently
   `C.forms ≤ ⨅ (O : ValuationSubring C.field) (_ : ∀ a : F, algebraMap F C.field a ∈ O), formsOn F O`.
3. **Unicursal Kähler Vanishing `C.forms = ⊥` and `C.genus = 0` Over Arbitrary Fields
   (`smoothCurve_forms_eq_bot_of_algEquiv_ratFunc`,
   `smoothCurve_genus_eq_zero_of_algEquiv_ratFunc`)**:
   Constructs the explicit `k`-derivation `ratFuncDeriv k : Derivation k (RatFunc k) (RatFunc k)`
   and the involutive `k`-algebra automorphism `invRatFuncEquiv k : RatFunc k ≃ₐ[k] RatFunc k`
   (`X ↦ X⁻¹`), proves finite-place `HeightOneSpectrum k[X]` integrality of global regular
   1-forms, and compares the local expansions at `X` and `X⁻¹` (`d(X⁻¹) = -X⁻² dX`) to prove
   `C.forms = ⊥` and `C.genus = 0` over **every** field `k` (arbitrary characteristic).
4. **Master `PlaneGenusAt` Criterion (`planeGenusAt_of_exists_nonconst_ratFunc_point`)**:
   Combines Module 1's Ostrowski–Riemann–Roch and Gauss–Lüroth theorems with `C.genus = 0` to
   prove `PlaneGenusAt G` unconditionally whenever `G` admits a non-constant rational point in
   `RatFunc AlgebraicNumbers`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.PlaneGenusValuativeAndSchemeComparison

open scoped BigOperators Classical
open AlgebraicGeometry CategoryTheory IntermediateField IsDedekindDomain Module MvPolynomial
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

/-- Under `SmoothCurve.PlaneGenus`, `CurveHeights.Plane` and `JointStatement` are equivalent. -/
theorem effectiveMordell_plane_iff_jointStatement (hPG : SmoothCurve.PlaneGenus) :
    CurveHeights.Plane ↔ JointStatement := by
  constructor
  · intro hPlane d δ K _ _ i G H hd hδ hMod hH P hP j
    exact hPlane d δ K i G H hd hδ ((hPG (MvPolynomial.map i G)).mpr hMod) hH P hP j
  · intro hJoint d δ K _ _ i G H hd hδ hLarge hH P hP j
    exact hJoint d δ K i G H hd hδ ((hPG (MvPolynomial.map i G)).mp hLarge) hH P hP j

/-- Exact reformulation `EffectiveMordell.Statement ↔ JointStatement ∧ PlaneGenus`. -/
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
/-- Every global regular differential in `C.forms` lies in `formsOn F (O : Set C.field)` for every
`F`-valuation subring `O` of `C.field`. -/
theorem smoothCurve_forms_le_formsOn_valuationSubring {F : Type} [Field F] (C : SmoothCurve F)
    (O : ValuationSubring C.field) (hF : ∀ a : F, algebraMap F C.field a ∈ O) :
    C.forms ≤ SmoothCurve.formsOn F (O : Set C.field) := by
  obtain ⟨x, hx⟩ := smoothCurve_exists_center_localRing_le C O hF
  intro ω hω
  rw [SmoothCurve.forms, Submodule.mem_iInf] at hω
  exact formsOn_mono F hx (hω x)

set_option maxHeartbeats 600000 in
theorem smoothCurve_forms_le_iInf_valuationSubring {F : Type} [Field F] (C : SmoothCurve F) :
    C.forms ≤
      ⨅ (O : ValuationSubring C.field) (_ : ∀ a : F, algebraMap F C.field a ∈ O),
        SmoothCurve.formsOn F (O : Set C.field) :=
  le_iInf₂ fun O hF => smoothCurve_forms_le_formsOn_valuationSubring C O hF

/-! ## 3. Kähler differential vanishing `C.forms = ⊥` & `C.genus = 0` on `RatFunc k` -/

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
    have hmul : f₁ * f₂ =
        algebraMap k[X] (RatFunc k) (p₁ * p₂) / algebraMap k[X] (RatFunc k) (q₁ * q₂) := by
      conv_lhs => rw [hf₁, hf₂]
      rw [div_mul_div_comm, ← map_mul, ← map_mul]
    change ratFuncDerivFun (f₁ * f₂) = f₁ * ratFuncDerivFun f₂ + f₂ * ratFuncDerivFun f₁
    rw [hmul, ratFuncDerivFun_div _ _ (mul_ne_zero hq₁ hq₂)]
    conv_rhs => rw [hf₁, hf₂, ratFuncDerivFun_div p₁ q₁ hq₁, ratFuncDerivFun_div p₂ q₂ hq₂]
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
    field_simp [hq₁_rat, hq₂_rat]
    ring

@[simp]
theorem ratFuncDeriv_X (k : Type) [Field k] :
    ratFuncDeriv k RatFunc.X = 1 := by
  change ratFuncDerivFun (algebraMap k[X] (RatFunc k) Polynomial.X) = 1
  rw [ratFuncDerivFun_algebraMap, Polynomial.derivative_X, map_one]

/-- `ratFuncDeriv k` preserves the valuation subring of every `u : HeightOneSpectrum k[X]`. -/
theorem ratFuncDeriv_mem_adic_valuationSubring {k : Type} [Field k]
    (u : HeightOneSpectrum k[X]) {f : RatFunc k}
    (hf : f ∈ (u.valuation (RatFunc k)).valuationSubring) :
    ratFuncDeriv k f ∈ (u.valuation (RatFunc k)).valuationSubring := by
  change u.valuation (RatFunc k) f ≤ 1 at hf
  change u.valuation (RatFunc k) (ratFuncDerivFun f) ≤ 1
  have hden_not_mem : f.denom ∉ u.asIdeal := by
    intro hmem
    have hnum_not_mem : f.num ∉ u.asIdeal := by
      intro hnum
      obtain ⟨a, b, hab⟩ := f.isCoprime_num_denom
      have h1 : (1 : k[X]) ∈ u.asIdeal :=
        hab ▸ u.asIdeal.add_mem (u.asIdeal.mul_mem_left a hnum) (u.asIdeal.mul_mem_left b hmem)
      exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem u.asIdeal h1 isUnit_one)
    have hv_num : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.num) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hnum_not_mem
    have hv_den_lt : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      apply (HeightOneSpectrum.intValuation_lt_one_iff_dvd u f.denom).mpr
      rwa [Ideal.dvd_span_singleton]
    have hv_den_ne0 : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr
        ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr f.denom_ne_zero)
    have hvf : u.valuation (RatFunc k) f =
        (u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom))⁻¹ := by
      conv_lhs => rw [← f.num_div_denom]
      rw [Valuation.map_div, hv_num, one_div]
    rw [hvf] at hf
    exact not_lt_of_ge hf (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv_den_ne0, hv_den_lt⟩)
  have hv_den : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hden_not_mem
  unfold ratFuncDerivFun
  rw [Valuation.map_div, map_pow, hv_den, one_pow, div_one]
  exact HeightOneSpectrum.valuation_le_one u _

/-- Involutive `k`-algebra automorphism `X ↦ X⁻¹` of `RatFunc k`. -/
noncomputable def invRatFuncHom (k : Type) [Field k] : RatFunc k →ₐ[k] RatFunc k := by
  let φ : k[X] →ₐ[k] RatFunc k := Polynomial.aeval (RatFunc.X⁻¹ : RatFunc k)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hp
    by_contra hne
    let p := p₁ - p₂
    have hp0 : p ≠ 0 := sub_ne_zero.mpr hne
    have hφp : φ p = 0 := by
      dsimp only [p]
      rw [map_sub, hp, sub_self]
    let d := p.natDegree
    have hsum_eq : p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow p
    have hmul : (RatFunc.X : RatFunc k) ^ d * φ p =
        algebraMap k[X] (RatFunc k)
          (∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)) := by
      conv_lhs => rw [hsum_eq]
      simp only [φ, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hC : algebraMap k (RatFunc k) (p.coeff i) =
          algebraMap k[X] (RatFunc k) (Polynomial.C (p.coeff i)) := rfl
      have hX : (RatFunc.X : RatFunc k) = algebraMap k[X] (RatFunc k) Polynomial.X := rfl
      have hx_ne : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
      have hpow_cancel : (RatFunc.X : RatFunc k) ^ d * ((RatFunc.X : RatFunc k)⁻¹ ^ i) =
          (RatFunc.X : RatFunc k) ^ (d - i) := by
        have hd_split : d = (d - i) + i := (Nat.sub_add_cancel hid).symm
        conv_lhs => rw [hd_split, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx_ne, one_pow,
          mul_one]
      rw [hC]
      calc (RatFunc.X : RatFunc k) ^ d *
              (algebraMap k[X] (RatFunc k) (Polynomial.C (p.coeff i)) * (RatFunc.X : RatFunc k)⁻¹ ^ i)
          = algebraMap k[X] (RatFunc k) (Polynomial.C (p.coeff i)) *
              ((RatFunc.X : RatFunc k) ^ d * (RatFunc.X : RatFunc k)⁻¹ ^ i) := by ring
        _ = algebraMap k[X] (RatFunc k) (Polynomial.C (p.coeff i)) *
              (RatFunc.X : RatFunc k) ^ (d - i) := by rw [hpow_cancel]
        _ = algebraMap k[X] (RatFunc k) (Polynomial.C (p.coeff i)) *
              (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (d - i) := by rw [hX]
    rw [hφp, mul_zero] at hmul
    have hpoly0 : (∑ i ∈ Finset.range (d + 1),
        Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)) = 0 :=
      FaithfulSMul.algebraMap_injective k[X] (RatFunc k)
        (hmul.symm.trans (map_zero (algebraMap k[X] (RatFunc k))).symm)
    have hcoeff0 := congrArg (fun q : k[X] => q.coeff 0) hpoly0
    simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff0
    have hsum_coeff : (∑ x ∈ Finset.range (d + 1),
        p.coeff x * if 0 = d - x then (1 : k) else 0) = p.coeff d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro b hb hbd
        have hbd_le : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hne0 : 0 ≠ d - b := by omega
        simp [hne0]
      · intro hd_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_not
    rw [hsum_coeff] at hcoeff0
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hcoeff0
  exact IsFractionRing.liftAlgHom hφ_inj

theorem invRatFuncHom_algebraMap {k : Type} [Field k] (p : k[X]) :
    invRatFuncHom k (algebraMap k[X] (RatFunc k) p) =
      Polynomial.aeval (RatFunc.X⁻¹ : RatFunc k) p :=
  IsLocalization.lift_eq (M := nonZeroDivisors k[X]) (S := RatFunc k) _ p

@[simp]
theorem invRatFuncHom_X (k : Type) [Field k] :
    invRatFuncHom k RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ := by
  change invRatFuncHom k (algebraMap k[X] (RatFunc k) Polynomial.X) = _
  rw [invRatFuncHom_algebraMap, Polynomial.aeval_X]

theorem invRatFuncHom_involutive (k : Type) [Field k] :
    (invRatFuncHom k).comp (invRatFuncHom k) = AlgHom.id k (RatFunc k) := by
  have hpoly : ∀ p : k[X],
      invRatFuncHom k (invRatFuncHom k (algebraMap k[X] (RatFunc k) p)) =
        algebraMap k[X] (RatFunc k) p := by
    intro p
    let ψ₁ : k[X] →ₐ[k] RatFunc k :=
      ((invRatFuncHom k).comp (invRatFuncHom k)).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    let ψ₂ : k[X] →ₐ[k] RatFunc k := IsScalarTower.toAlgHom k k[X] (RatFunc k)
    have hψ : ψ₁ = ψ₂ := by
      apply Polynomial.algHom_ext
      change invRatFuncHom k (invRatFuncHom k RatFunc.X) = RatFunc.X
      rw [invRatFuncHom_X, map_inv₀, invRatFuncHom_X, inv_inv]
    exact AlgHom.congr_fun hψ p
  ext f
  conv_lhs => rw [← f.num_div_denom]
  conv_rhs => rw [← f.num_div_denom]
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, map_div₀, hpoly]

/-- The `k`-algebra automorphism `X ↦ X⁻¹` of `RatFunc k`. -/
noncomputable def invRatFuncEquiv (k : Type) [Field k] : RatFunc k ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofAlgHom (invRatFuncHom k) (invRatFuncHom k)
    (invRatFuncHom_involutive k) (invRatFuncHom_involutive k)

/-- Transported derivation `∂_e` on `K` along `e : K ≃ₐ[k] RatFunc k`. -/
noncomputable def transportedDeriv {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]
    (e : K ≃ₐ[k] RatFunc k) : Derivation k K K where
  toFun u := e.symm (ratFuncDeriv k (e u))
  map_add' u v := by simp [map_add]
  map_smul' c u := by simp [map_smul]
  map_one_eq_zero' := by simp
  leibniz' u v := by
    show e.symm (ratFuncDeriv k (e (u * v))) =
      u • e.symm (ratFuncDeriv k (e v)) + v • e.symm (ratFuncDeriv k (e u))
    rw [map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, AlgEquiv.symm_apply_apply]

theorem adjoin_symm_X_eq_top {k K : Type} [Field k] [Field K] [Algebra k K]
    (e : K ≃ₐ[k] RatFunc k) :
    k⟮e.symm RatFunc.X⟯ = (⊤ : IntermediateField k K) := by
  rw [eq_top_iff]
  intro u _
  have hpoly : ∀ p : k[X], e.symm (algebraMap k[X] (RatFunc k) p) ∈ k⟮e.symm RatFunc.X⟯ := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
        have hC : algebraMap k[X] (RatFunc k) (Polynomial.C c) = algebraMap k (RatFunc k) c := rfl
        rw [hC, AlgEquiv.commutes]
        exact IntermediateField.algebraMap_mem _ c
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add]; exact add_mem ih₁ ih₂
    | monomial n c ih =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul]
        exact mul_mem ih (IntermediateField.mem_adjoin_simple_self k (e.symm RatFunc.X))
  have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
  rw [hu, ← (e u).num_div_denom, map_div₀]
  exact div_mem (hpoly (e u).num) (hpoly (e u).denom)

theorem kaehler_D_eq_transportedDeriv_smul {k K : Type} [Field k] [Field K] [Algebra k K]
    (e : K ≃ₐ[k] RatFunc k) (u : K) :
    KaehlerDifferential.D k K u =
      (transportedDeriv e u) • KaehlerDifferential.D k K (e.symm RatFunc.X) := by
  let t : K := e.symm RatFunc.X
  have hdt : transportedDeriv e t = 1 := by
    change e.symm (ratFuncDeriv k (e (e.symm RatFunc.X))) = 1
    simp
  let S : Subfield K :=
    { carrier := {w : K | KaehlerDifferential.D k K w =
        (transportedDeriv e w) • KaehlerDifferential.D k K t}
      one_mem' := by
        change KaehlerDifferential.D k K 1 = (transportedDeriv e 1) • KaehlerDifferential.D k K t
        rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, zero_smul]
      zero_mem' := by
        change KaehlerDifferential.D k K 0 = (transportedDeriv e 0) • KaehlerDifferential.D k K t
        rw [map_zero, map_zero, zero_smul]
      add_mem' := fun {a b} ha hb => by
        change KaehlerDifferential.D k K (a + b) = _
        rw [map_add, map_add, ha, hb, add_smul]
      neg_mem' := fun {a} ha => by
        change KaehlerDifferential.D k K (-a) = _
        rw [map_neg, map_neg, ha, neg_smul]
      mul_mem' := fun {a b} ha hb => by
        change KaehlerDifferential.D k K (a * b) = _
        rw [Derivation.leibniz, Derivation.leibniz, ha, hb, smul_eq_mul, smul_eq_mul,
          smul_smul, smul_smul, ← add_smul]
      inv_mem' := fun {a} ha => by
        change KaehlerDifferential.D k K a⁻¹ = _
        by_cases ha0 : a = 0
        · subst ha0; simp
        · have hprod1 : KaehlerDifferential.D k K (a * a⁻¹) = 0 := by
            rw [mul_inv_cancel₀ ha0, Derivation.map_one_eq_zero]
          have hprod2 : transportedDeriv e (a * a⁻¹) = 0 := by
            rw [mul_inv_cancel₀ ha0, Derivation.map_one_eq_zero]
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hprod2
          rw [Derivation.leibniz, ha] at hprod1
          have hinv_der : transportedDeriv e a⁻¹ = -(a⁻¹ ^ 2 * transportedDeriv e a) := by
            apply mul_left_cancel₀ ha0
            calc a * transportedDeriv e a⁻¹
                = (a * transportedDeriv e a⁻¹ + a⁻¹ * transportedDeriv e a) -
                    a⁻¹ * transportedDeriv e a := by ring
              _ = 0 - a⁻¹ * transportedDeriv e a := by rw [hprod2]
              _ = a * -(a⁻¹ ^ 2 * transportedDeriv e a) := by field_simp [ha0]; ring
          apply (smul_right_injective _ ha0)
          dsimp only
          have hstep : a • KaehlerDifferential.D k K a⁻¹ +
              (a⁻¹ * transportedDeriv e a) • KaehlerDifferential.D k K t = 0 := by
            simpa [smul_smul] using hprod1
          rw [hinv_der, smul_smul]
          have hcoef : a * -(a⁻¹ ^ 2 * transportedDeriv e a) = -(a⁻¹ * transportedDeriv e a) := by
            field_simp [ha0]
          rw [hcoef, neg_smul]
          exact eq_neg_of_add_eq_zero_left hstep }
  let L : IntermediateField k K :=
    { S with
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D k K (algebraMap k K c) = _
        rw [Derivation.map_algebraMap, Derivation.map_algebraMap, zero_smul] }
  have ht_mem : t ∈ L := by
    change KaehlerDifferential.D k K t = (transportedDeriv e t) • KaehlerDifferential.D k K t
    rw [hdt, one_smul]
  have hL_top : L = ⊤ :=
    eq_top_iff.mpr (le_trans (le_of_eq (adjoin_symm_X_eq_top e).symm)
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ht_mem)))
  have huL : u ∈ L := hL_top.symm ▸ IntermediateField.mem_top
  exact huL

theorem kaehler_omega_eq_lift_smul {k K : Type} [Field k] [Field K] [Algebra k K]
    (e : K ≃ₐ[k] RatFunc k) (ω : Ω[K⁄k]) :
    ω = ((transportedDeriv e).liftKaehlerDifferential ω) •
      KaehlerDifferential.D k K (e.symm RatFunc.X) := by
  have hmem : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨u, rfl⟩
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact kaehler_D_eq_transportedDeriv_smul e u
  · simp
  · intro η₁ η₂ _ _ ih₁ ih₂
    rw [map_add, add_smul, ← ih₁, ← ih₂]
  · intro c η _ ih
    rw [LinearMap.map_smul, smul_eq_mul, mul_smul, ← ih]

/-- Key finite-place integrality lemma: for every `C : SmoothCurve k`, every `e : C.field ≃ₐ[k]
RatFunc k`, and every `ω ∈ C.forms`, `e ((transportedDeriv e).liftKaehlerDifferential ω)` is a
polynomial in `k[X]`. -/
theorem smoothCurve_forms_coeff_is_polynomial {k : Type} [Field k] (C : SmoothCurve k)
    (e : C.field ≃ₐ[k] RatFunc k) {ω : Ω[C.field⁄k]} (hω : ω ∈ C.forms) :
    ∃ P : k[X], algebraMap k[X] (RatFunc k) P =
      e ((transportedDeriv e).liftKaehlerDifferential ω) := by
  let r : C.field := (transportedDeriv e).liftKaehlerDifferential ω
  let f : RatFunc k := e r
  have hf_mem : ∀ u : HeightOneSpectrum k[X],
      f ∈ (u.valuation (RatFunc k)).valuationSubring := by
    intro u
    let Ou_rat : ValuationSubring (RatFunc k) := (u.valuation (RatFunc k)).valuationSubring
    let Ou : ValuationSubring C.field := Ou_rat.comap e.toRingHom
    have hk_mem : ∀ a : k, algebraMap k C.field a ∈ Ou := by
      intro a
      change e (algebraMap k C.field a) ∈ Ou_rat
      rw [AlgEquiv.commutes]
      change u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) (Polynomial.C a)) ≤ 1
      exact HeightOneSpectrum.valuation_le_one u (Polynomial.C a)
    have hω_Ou : ω ∈ SmoothCurve.formsOn k (Ou : Set C.field) :=
      smoothCurve_forms_le_formsOn_valuationSubring C Ou hk_mem hω
    have hr_Ou : ∀ η ∈ SmoothCurve.formsOn k (Ou : Set C.field),
        (transportedDeriv e).liftKaehlerDifferential η ∈ Ou := by
      intro η hη
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
      · rintro _ ⟨c, hc, w, hw, rfl⟩
        rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
        refine mul_mem hc ?_
        change e (e.symm (ratFuncDeriv k (e w))) ∈ Ou_rat
        rw [AlgEquiv.apply_symm_apply]
        exact ratFuncDeriv_mem_adic_valuationSubring u hw
      · rw [map_zero]; exact zero_mem Ou
      · intro η₁ η₂ _ _ ih₁ ih₂; rw [map_add]; exact add_mem ih₁ ih₂
      · intro a η₁ _ ih
        rw [← algebraMap_smul C.field a η₁, LinearMap.map_smul, smul_eq_mul]
        exact mul_mem (hk_mem a) ih
    exact hr_Ou ω hω_Ou
  have hden_unit : IsUnit f.denom := by
    by_contra hnu
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu f.denom_ne_zero
    let uπ : HeightOneSpectrum k[X] :=
      { asIdeal := Ideal.span {π}
        isPrime := Ideal.IsMaximal.isPrime (PrincipalIdealRing.isMaximal_of_irreducible hπ_irr)
        ne_bot := (Ideal.span_singleton_eq_bot.not).mpr hπ_irr.ne_zero }
    have hnot_dvd_num : ¬ (π ∣ f.num) := fun hdvd_num =>
      hπ_irr.not_isUnit (f.isCoprime_num_denom.isUnit_of_dvd' hdvd_num hπ_dvd)
    have hv_num : uπ.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.num) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
      rwa [Ideal.mem_span_singleton]
    have hv_den_lt : uπ.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      apply (HeightOneSpectrum.intValuation_lt_one_iff_dvd uπ f.denom).mpr
      rw [Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
      exact hπ_dvd
    have hv_den_ne0 : uπ.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr
        ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr f.denom_ne_zero)
    have hvf : uπ.valuation (RatFunc k) f =
        (uπ.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f.denom))⁻¹ := by
      conv_lhs => rw [← f.num_div_denom]
      rw [Valuation.map_div, hv_num, one_div]
    have hle1 : uπ.valuation (RatFunc k) f ≤ 1 := hf_mem uπ
    rw [hvf] at hle1
    exact not_lt_of_ge hle1 (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv_den_ne0, hv_den_lt⟩)
  have hden_eq1 : f.denom = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero f.monic_denom
      (Polynomial.natDegree_eq_zero_of_isUnit hden_unit)
  refine ⟨f.num, ?_⟩
  change algebraMap k[X] (RatFunc k) f.num = f
  conv_rhs => rw [← f.num_div_denom, hden_eq1, map_one, div_one]

/-- **Unconditional Vanishing of Global Regular 1-Forms on Every Unicursal `SmoothCurve k`**:
over **any** field `k`, if `C : SmoothCurve k` satisfies `C.field ≃ₐ[k] RatFunc k`, then
`C.forms = ⊥`. -/
theorem smoothCurve_forms_eq_bot_of_algEquiv_ratFunc {k : Type} [Field k] (C : SmoothCurve k)
    (e : C.field ≃ₐ[k] RatFunc k) :
    C.forms = ⊥ := by
  rw [eq_bot_iff]
  intro ω hω
  rw [Submodule.mem_bot]
  obtain ⟨P, hP⟩ := smoothCurve_forms_coeff_is_polynomial C e hω
  let e' : C.field ≃ₐ[k] RatFunc k := e.trans (invRatFuncEquiv k)
  obtain ⟨Q, hQ⟩ := smoothCurve_forms_coeff_is_polynomial C e' hω
  let t : C.field := e.symm RatFunc.X
  have ht_ne : t ≠ 0 := by
    intro h0
    have hX0 : (RatFunc.X : RatFunc k) = 0 := by
      rw [← e.apply_symm_apply RatFunc.X]
      change e t = 0
      rw [h0, map_zero]
    exact RatFunc.X_ne_zero hX0
  have ht'_eq : e'.symm RatFunc.X = t⁻¹ := by
    apply e.injective
    change e ((invRatFuncEquiv k).symm RatFunc.X |> e.symm) = e t⁻¹
    rw [e.apply_symm_apply, map_inv₀, show e t = RatFunc.X from e.apply_symm_apply _]
    exact invRatFuncHom_X k
  have hDt' : KaehlerDifferential.D k C.field t⁻¹ =
      -(t⁻¹ ^ 2) • KaehlerDifferential.D k C.field t := by
    rw [kaehler_D_eq_transportedDeriv_smul e t⁻¹]
    have hder_inv : transportedDeriv e t⁻¹ = -(t⁻¹ ^ 2) := by
      have h1 : transportedDeriv e (t * t⁻¹) = 0 := by
        rw [mul_inv_cancel₀ ht_ne, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
      have hdt : transportedDeriv e t = 1 := by
        change e.symm (ratFuncDeriv k (e (e.symm RatFunc.X))) = 1
        simp
      rw [hdt, mul_one] at h1
      apply mul_left_cancel₀ ht_ne
      calc t * transportedDeriv e t⁻¹
          = (t * transportedDeriv e t⁻¹ + t⁻¹) - t⁻¹ := by ring
        _ = 0 - t⁻¹ := by rw [h1]
        _ = t * -(t⁻¹ ^ 2) := by field_simp [ht_ne]; ring
    rw [hder_inv]
  have hω_eq1 := kaehler_omega_eq_lift_smul e ω
  have hω_eq2 := kaehler_omega_eq_lift_smul e' ω
  rw [ht'_eq, hDt', smul_smul] at hω_eq2
  let r : C.field := (transportedDeriv e).liftKaehlerDifferential ω
  let r' : C.field := (transportedDeriv e').liftKaehlerDifferential ω
  have hrr' : r = r' * -(t⁻¹ ^ 2) := by
    have heq_dt : r • KaehlerDifferential.D k C.field t =
        (r' * -(t⁻¹ ^ 2)) • KaehlerDifferential.D k C.field t :=
      hω_eq1.symm.trans hω_eq2
    have hlift := congrArg ((transportedDeriv e).liftKaehlerDifferential) heq_dt
    have hdt1 : (transportedDeriv e).liftKaehlerDifferential (KaehlerDifferential.D k C.field t) = 1 := by
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change e.symm (ratFuncDeriv k (e (e.symm RatFunc.X))) = 1
      simp
    simpa [LinearMap.map_smul, hdt1] using hlift
  have hr'_eq : r' = -(t ^ 2 * r) := by
    rw [hrr']
    field_simp [ht_ne]
  have hQ_eq : algebraMap k[X] (RatFunc k) Q =
      -((RatFunc.X : RatFunc k)⁻¹ ^ 2 *
        invRatFuncHom k (algebraMap k[X] (RatFunc k) P)) := by
    rw [hQ]
    change invRatFuncHom k (e r') = _
    rw [hr'_eq, map_neg, map_mul, map_pow, show e t = RatFunc.X from e.apply_symm_apply _,
      ← hP, map_neg, map_mul, map_pow, invRatFuncHom_X]
  have hP0 : P = 0 := by
    by_contra hP_ne
    let d := P.natDegree
    have hsum_P : P = ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow P
    have hinv_mul : (RatFunc.X : RatFunc k) ^ (d + 2) *
        (-((RatFunc.X : RatFunc k)⁻¹ ^ 2 * invRatFuncHom k (algebraMap k[X] (RatFunc k) P))) =
        algebraMap k[X] (RatFunc k)
          (-(∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i))) := by
      rw [invRatFuncHom_algebraMap]
      conv_lhs => rw [hsum_P]
      simp only [map_neg, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hx_ne : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
      rw [mul_neg, ← mul_assoc]
      have hx2 : (RatFunc.X : RatFunc k) ^ (d + 2) * (RatFunc.X : RatFunc k)⁻¹ ^ 2 =
          (RatFunc.X : RatFunc k) ^ d := by
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx_ne, one_pow, mul_one]
      rw [hx2, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hC : algebraMap k (RatFunc k) (P.coeff i) =
          algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff i)) := rfl
      have hX : (RatFunc.X : RatFunc k) = algebraMap k[X] (RatFunc k) Polynomial.X := rfl
      have hpow_cancel : (RatFunc.X : RatFunc k) ^ d * ((RatFunc.X : RatFunc k)⁻¹ ^ i) =
          (RatFunc.X : RatFunc k) ^ (d - i) := by
        have hd_split : d = (d - i) + i := (Nat.sub_add_cancel hid).symm
        conv_lhs => rw [hd_split, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx_ne, one_pow,
          mul_one]
      rw [hC]
      calc (RatFunc.X : RatFunc k) ^ d *
              (algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff i)) * (RatFunc.X : RatFunc k)⁻¹ ^ i)
          = algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff i)) *
              ((RatFunc.X : RatFunc k) ^ d * (RatFunc.X : RatFunc k)⁻¹ ^ i) := by ring
        _ = algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff i)) *
              (RatFunc.X : RatFunc k) ^ (d - i) := by rw [hpow_cancel]
        _ = algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff i)) *
              (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (d - i) := by rw [hX]
    have hlhs : (RatFunc.X : RatFunc k) ^ (d + 2) * algebraMap k[X] (RatFunc k) Q =
        algebraMap k[X] (RatFunc k) (Polynomial.X ^ (d + 2) * Q) := by
      simp [map_mul, map_pow]
    rw [← hQ_eq, hlhs] at hinv_mul
    have hpoly_eq : Polynomial.X ^ (d + 2) * Q =
        -(∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)) :=
      FaithfulSMul.algebraMap_injective _ _ hinv_mul
    have hcoeff0 := congrArg (fun q : k[X] => q.coeff 0) hpoly_eq
    have hlhs0 : (Polynomial.X ^ (d + 2) * Q).coeff 0 = 0 := by
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
      simp
    rw [hlhs0, Polynomial.coeff_neg, Polynomial.finsetSum_coeff] at hcoeff0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff0
    have hsum_coeff : (∑ x ∈ Finset.range (d + 1),
        P.coeff x * if 0 = d - x then (1 : k) else 0) = P.coeff d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro b hb hbd
        have hbd_le : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hne0 : 0 ≠ d - b := by omega
        simp [hne0]
      · intro hd_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_not
    rw [hsum_coeff, eq_comm, neg_eq_zero] at hcoeff0
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hcoeff0
  rw [hP0, map_zero] at hP
  have hr0 : r = 0 := e.injective (hP.symm.trans (map_zero e).symm)
  rw [hω_eq1]
  change r • _ = 0
  rw [hr0, zero_smul]

/-- Over **any** field `k`, `C.field ≃ₐ[k] RatFunc k` forces `C.genus = 0`. -/
theorem smoothCurve_genus_eq_zero_of_algEquiv_ratFunc {k : Type} [Field k] (C : SmoothCurve k)
    (e : C.field ≃ₐ[k] RatFunc k) :
    C.genus = 0 := by
  unfold SmoothCurve.genus
  rw [smoothCurve_forms_eq_bot_of_algEquiv_ratFunc C e]
  exact finrank_bot k Ω[C.field⁄k]

/-! ## 4. Master Lüroth–Ostrowski–Properness `PlaneGenusAt` theorem -/

theorem not_hasModel_of_exists_nonconst_ratFunc_point
    {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    {f₀ g₀ : RatFunc AlgebraicNumbers}
    (hnonconst : f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
      g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)))
    (hG₀ : MvPolynomial.aeval ![f₀, g₀] G = 0) :
    ¬ HasModel G := by
  rintro ⟨hIrr, C, x, y, hx, hgen, hG, hg2⟩
  obtain ⟨e⟩ := realization_algEquiv_ratFunc_of_nonconst_ratFunc_point
    hIrr hnonconst hG₀ hx hgen hG
  have hg0 : C.genus = 0 := smoothCurve_genus_eq_zero_of_algEquiv_ratFunc C e
  omega

theorem planeGenusAt_of_not_irreducible {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (h : ¬ Irreducible G) : PlaneGenusAt G :=
  ⟨fun hL => absurd hL.1 h, fun hM => absurd hM.1 h⟩

/-- **Master `PlaneGenusAt` Theorem for Rationally-Pointed Plane Curves**:
if `G : MvPolynomial (Fin 2) AlgebraicNumbers` admits any non-constant point
`(f₀, g₀) ∈ (RatFunc AlgebraicNumbers)²`, then `PlaneGenusAt G` holds unconditionally. -/
theorem planeGenusAt_of_exists_nonconst_ratFunc_point
    {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    {f₀ g₀ : RatFunc AlgebraicNumbers}
    (hnonconst : f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
      g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)))
    (hG₀ : MvPolynomial.aeval ![f₀, g₀] G = 0) :
    PlaneGenusAt G :=
  ⟨fun hL => absurd hL (not_hasLargeHeight_of_exists_nonconst_ratFunc_point hnonconst hG₀),
   fun hM => absurd hM (not_hasModel_of_exists_nonconst_ratFunc_point hnonconst hG₀)⟩

end TruthMines.PlaneGenusValuativeAndSchemeComparison
