import CasselsWeierstrassAnyTranslationScratch
import CasselsWeierstrassTranslationScratch
import CasselsWeierstrassInfinityValuationScratch
import CasselsWeierstrassFunctionFieldMapScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassAnyTranslationNaturalityScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassInfinityValuationScratch
open scoped Classical Polynomial.Bivariate WithZero

variable {F : Type} [Field F] (V : WeierstrassCurve.Affine F) [V.IsElliptic]
local notation "L" => V.FunctionField

private theorem genericX_ne_constant (a : F) :
    genericX V ≠ algebraMap F L a := by
  intro he
  have h := genericX_transcendental V
  rw [he] at h
  exact h (isIntegral_algebraMap (A := L) (x := a)).isAlgebraic

/-- Coordinates after pullback by translation are exactly the secant
formulas at the actual generic point and the given actual point. -/
theorem translation_coordinates {a b : F} (h : V.Nonsingular a b) :
    let A := algebraMap F L a
    let B := algebraMap F L b
    let X₀ := genericX V
    let Y₀ := genericY V
    let s := (Y₀-B)/(X₀-A)
    translationHom V (Point.some a b h) X₀ = (V.baseChange L).addX X₀ A s ∧
    translationHom V (Point.some a b h) Y₀ = (V.baseChange L).addY X₀ A Y₀ s := by
  let X₀ := genericX V
  let Y₀ := genericY V
  let A := algebraMap F L a
  let B := algebraMap F L b
  have hXA : X₀ ≠ A := genericX_ne_constant V a
  letI : (V.baseChange L).IsElliptic :=
    inferInstanceAs (V.map (algebraMap F L)).IsElliptic
  have hN : (V.baseChange L).Nonsingular X₀ Y₀ :=
    equation_iff_nonsingular.mp (generic_equation V)
  have hAB : (V.baseChange L).Nonsingular A B :=
    (V.baseChange_nonsingular (Algebra.ofId F L).injective a b).mpr h
  have ha := translationHom_on_generic V (Point.some a b h)
  change Point.some (translationHom V (Point.some a b h) X₀)
    (translationHom V (Point.some a b h) Y₀) _ =
      Point.some X₀ Y₀ hN + Point.some A B hAB at ha
  rw [Point.add_some (fun hh => hXA hh.1)] at ha
  obtain ⟨hx,hy⟩ := Point.some.inj ha
  simpa only [(V.baseChange L).slope_of_X_ne hXA] using And.intro hx hy

/-- The arbitrary-field formula agrees with the original
algebraically-closed translation on the genuine function field. -/
theorem translationHom_eq_closed [IsAlgClosed F] (P : V.Point) :
    translationHom V P = CasselsWeierstrassTranslationScratch.translationHom V P := by
  apply rationalHom_ext V
  · exact (Point.some.inj
      ((translationHom_on_generic V P).trans
        (CasselsWeierstrassTranslationScratch.translationHom_on_generic V P).symm)).1
  · exact (Point.some.inj
      ((translationHom_on_generic V P).trans
        (CasselsWeierstrassTranslationScratch.translationHom_on_generic V P).symm)).2

variable {K T : Type} [Field K] [Field T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "V₁" => W.baseChange F
local notation "V₂" => W.baseChange T
local notation "L₁" => Affine.FunctionField V₁
local notation "L₂" => Affine.FunctionField V₂

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic

local instance : (W.baseChange T).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K T)).IsElliptic


set_option maxHeartbeats 550000 in
/-- Scalar transport commutes with the genuine Weierstrass translation
over both extensions and automorphisms of the coefficients. -/
theorem functionFieldMap_translation (g : F →ₐ[K] T) (P : (V₁).Point) :
    (functionFieldMap W g).comp (translationHom V₁ P).toRingHom =
      (translationHom V₂ (Point.map (W' := W) g P)).toRingHom.comp (functionFieldMap W g) := by
  cases P with
  | zero =>
    change (functionFieldMap W g).comp (translationHom V₁ 0).toRingHom =
      (translationHom V₂ (Point.map (W' := W) g 0)).toRingHom.comp (functionFieldMap W g)
    rw [map_zero,translationHom_zero,translationHom_zero]
    rfl
  | some a b h =>
    let Lmap := functionFieldMap W g
    let h' : (V₂).Nonsingular (g a) (g b) := (W.baseChange_nonsingular g.injective a b).mpr h
    change (functionFieldMap W g).comp (translationHom V₁ (Point.some a b h)).toRingHom =
      (translationHom V₂ (Point.some (g a) (g b) h')).toRingHom.comp (functionFieldMap W g)
    have c₁ := translation_coordinates V₁ h
    have c₂ := translation_coordinates V₂ h'
    have hcoef (c : K) (cF : F) (cT : T)
        (hF : cF = algebraMap K F c) (hT : cT = algebraMap K T c) :
        Lmap (algebraMap F L₁ cF) = algebraMap T L₂ cT := by
      rw [hF,hT,show Lmap = functionFieldMap W g from rfl,functionFieldMap_coefficient,g.commutes]
    have h₁ : Lmap (((V₁).baseChange L₁).a₁) = ((V₂).baseChange L₂).a₁ :=
      hcoef W.a₁ (V₁).a₁ (V₂).a₁ rfl rfl
    have h₂ : Lmap (((V₁).baseChange L₁).a₂) = ((V₂).baseChange L₂).a₂ :=
      hcoef W.a₂ (V₁).a₂ (V₂).a₂ rfl rfl
    have h₃ : Lmap (((V₁).baseChange L₁).a₃) = ((V₂).baseChange L₂).a₃ :=
      hcoef W.a₃ (V₁).a₃ (V₂).a₃ rfl rfl
    apply fieldMap_ext W
    · intro c
      change Lmap (translationHom V₁ (Point.some a b h) (algebraMap F L₁ c)) =
        translationHom V₂ (Point.some (g a) (g b) h') (Lmap (algebraMap F L₁ c))
      rw [AlgHom.commutes,show Lmap = functionFieldMap W g from rfl,
        functionFieldMap_coefficient,AlgHom.commutes]
    · change Lmap (translationHom V₁ (Point.some a b h) (genericX V₁)) =
        translationHom V₂ (Point.some (g a) (g b) h') (Lmap (genericX V₁))
      have hX : Lmap (genericX V₁) = genericX V₂ := functionFieldMap_X W g
      have hY : Lmap (genericY V₁) = genericY V₂ := functionFieldMap_Y W g
      have hA : Lmap (algebraMap F L₁ a) = algebraMap T L₂ (g a) := functionFieldMap_coefficient W g a
      have hB : Lmap (algebraMap F L₁ b) = algebraMap T L₂ (g b) := functionFieldMap_coefficient W g b
      rw [hX,c₁.1,c₂.1]
      simp only [addX,map_sub,map_add,map_mul,map_pow,map_div₀,hX,hY,hA,hB,h₁,h₂]
    · change Lmap (translationHom V₁ (Point.some a b h) (genericY V₁)) =
        translationHom V₂ (Point.some (g a) (g b) h') (Lmap (genericY V₁))
      have hX : Lmap (genericX V₁) = genericX V₂ := functionFieldMap_X W g
      have hY : Lmap (genericY V₁) = genericY V₂ := functionFieldMap_Y W g
      have hA : Lmap (algebraMap F L₁ a) = algebraMap T L₂ (g a) := functionFieldMap_coefficient W g a
      have hB : Lmap (algebraMap F L₁ b) = algebraMap T L₂ (g b) := functionFieldMap_coefficient W g b
      rw [hY,c₁.2,c₂.2]
      simp only [addY,negY,negAddY,addX,map_sub,map_neg,map_add,map_mul,map_pow,map_div₀,
        hX,hY,hA,hB,h₁,h₂,h₃]

local notation "C₁" => Affine.CoordinateRing V₁
local notation "C₂" => Affine.CoordinateRing V₂

private theorem norm_degree_coordinateMap (g : F →ₐ[K] T) (z : C₁) :
    (Algebra.norm T[X] (coordinateMap W g z)).degree = (Algebra.norm F[X] z).degree := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  simp only [map_add,coordinateMap_smul,map_one]
  change (Algebra.norm T[X] (p.map g.toRingHom • (1 : C₂) +
    q.map g.toRingHom • coordinateMap W g (AdjoinRoot.root (V₁).polynomial))).degree = _
  rw [coordinateMap_Y]
  change (Algebra.norm T[X] (p.map g.toRingHom • (1 : C₂) +
    q.map g.toRingHom • CoordinateRing.mk V₂ Y)).degree =
      (Algebra.norm F[X] (p • (1 : C₁) + q • CoordinateRing.mk V₁ Y)).degree
  simp only [CoordinateRing.degree_norm_smul_basis,Polynomial.degree_map_eq_of_injective g.injective]

private theorem infinity_coordinateMap_apply (g : F →ₐ[K] T) (z : C₁) :
    infinityValuation V₂ (functionFieldMap W g (algebraMap C₁ L₁ z)) =
      infinityValuation V₁ (algebraMap C₁ L₁ z) := by
  rw [functionFieldMap_coord]
  by_cases hz : z = 0
  · rw [hz,map_zero,map_zero,map_zero,map_zero,map_zero]
  have hg : coordinateMap W g z ≠ 0 :=
    ((injective_iff_map_eq_zero (coordinateMap W g)).mp (coordinateMap_injective W g) z).mt hz
  rw [infinity_coordinate_eq_exp_natDegree V₂ _ hg,infinity_coordinate_eq_exp_natDegree V₁ _ hz,
    Polynomial.natDegree_eq_of_degree_eq (norm_degree_coordinateMap W g z)]

/-- The order at infinity is unchanged by coefficient extension. -/
theorem infinity_functionFieldMap (g : F →ₐ[K] T) (f : L₁) :
    infinityValuation V₂ (functionFieldMap W g f) = infinityValuation V₁ f := by
  obtain ⟨a,b,_,hq⟩ := IsFractionRing.div_surjective C₁ f
  rw [← hq,map_div₀,map_div₀,map_div₀,infinity_coordinateMap_apply,infinity_coordinateMap_apply]

#print axioms functionFieldMap_translation
#print axioms infinity_functionFieldMap

end CasselsWeierstrassAnyTranslationNaturalityScratch
