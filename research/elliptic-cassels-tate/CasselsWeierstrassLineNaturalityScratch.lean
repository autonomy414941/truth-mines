import CasselsFiniteWeierstrassLineDivisorScratch
import CasselsWeierstrassFunctionFieldMapScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassLineNaturalityScratch

open WeierstrassCurve Affine CoordinateRing Polynomial
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassFunctionFieldMapScratch
open scoped Classical Polynomial.Bivariate

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic] (ν : F →ₐ[K] T)
local notation "V₁" => W.baseChange F
local notation "V₂" => W.baseChange T
local notation "C₁" => Affine.CoordinateRing V₁
local notation "C₂" => Affine.CoordinateRing V₂
local notation "L₁" => Affine.FunctionField V₁
local notation "L₂" => Affine.FunctionField V₂

local instance : (W.baseChange F).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K F)).IsElliptic
local instance : (W.baseChange T).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K T)).IsElliptic

private theorem coordinateMap_XClass (a : F) :
    coordinateMap W ν (XClass V₁ a) = XClass V₂ (ν a) := by
  change coordinateMap W ν (algebraMap F[X] C₁ (X-C a)) =
    algebraMap T[X] C₂ (X-C (ν a))
  rw [coordinateMap_poly,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

private theorem coordinateMap_YClass (p : F[X]) :
    coordinateMap W ν (YClass V₁ p) = YClass V₂ (p.map ν.toRingHom) := by
  simp only [YClass,map_sub]
  change coordinateMap W ν (AdjoinRoot.root (W.baseChange F).polynomial) -
      coordinateMap W ν (algebraMap F[X] C₁ p) =
    AdjoinRoot.root (W.baseChange T).polynomial - algebraMap T[X] C₂ (p.map ν.toRingHom)
  rw [coordinateMap_Y,coordinateMap_poly]

private theorem coordinateUnit_XClass (a : F) :
    Units.map (functionFieldMap W ν).toMonoidHom
      (coordUnit V₁ (XClass V₁ a) (XClass_ne_zero a)) =
        coordUnit V₂ (XClass V₂ (ν a)) (XClass_ne_zero (ν a)) := by
  apply Units.ext
  change functionFieldMap W ν (algebraMap C₁ L₁ (XClass V₁ a)) =
    algebraMap C₂ L₂ (XClass V₂ (ν a))
  rw [functionFieldMap_coord,coordinateMap_XClass]

private theorem coordinateUnit_YClass (p : F[X]) :
    Units.map (functionFieldMap W ν).toMonoidHom
      (coordUnit V₁ (YClass V₁ p) (YClass_ne_zero p)) =
        coordUnit V₂ (YClass V₂ (p.map ν.toRingHom)) (YClass_ne_zero _) := by
  apply Units.ext
  change functionFieldMap W ν (algebraMap C₁ L₁ (YClass V₁ p)) =
    algebraMap C₂ L₂ (YClass V₂ (p.map ν.toRingHom))
  rw [functionFieldMap_coord,coordinateMap_YClass]

/-- Coefficient extension commutes with the actual rational line
function, including both the tangent and vertical cases. -/
theorem lineUnit_natural (P Q : Affine.Point V₁) :
    Units.map (functionFieldMap W ν).toMonoidHom (lineUnit V₁ P Q) =
      lineUnit V₂ (Point.map (W' := W) ν P) (Point.map (W' := W) ν Q) := by
  cases P with
  | zero =>
    change Units.map (functionFieldMap W ν).toMonoidHom 1 = 1
    exact map_one _
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change Units.map (functionFieldMap W ν).toMonoidHom 1 = 1
      exact map_one _
    | some x₂ y₂ h₂ =>
      have hNeg : (W.baseChange T).negY (ν x₂) (ν y₂) = ν ((W.baseChange F).negY x₂ y₂) :=
        W.baseChange_negY ν x₂ y₂
      have he : (ν x₁ = ν x₂ ∧ ν y₁ = (W.baseChange T).negY (ν x₂) (ν y₂)) ↔
          (x₁ = x₂ ∧ y₁ = (W.baseChange F).negY x₂ y₂) := by
        rw [hNeg]
        exact ⟨fun h => ⟨ν.injective h.1,ν.injective h.2⟩,
          fun h => ⟨congrArg ν h.1,congrArg ν h.2⟩⟩
      simp only [Point.map_some,lineUnit]
      by_cases hxy : x₁ = x₂ ∧ y₁ = (W.baseChange F).negY x₂ y₂
      · rw [if_pos hxy,if_pos (he.2 hxy)]
        exact coordinateUnit_XClass W ν x₂
      · rw [if_neg hxy,if_neg (fun h => hxy (he.1 h))]
        let s := (W.baseChange F).slope x₁ x₂ y₁ y₂
        have hS : (W.baseChange T).slope (ν x₁) (ν x₂) (ν y₁) (ν y₂) = ν s :=
          W.baseChange_slope ν x₁ x₂ y₁ y₂
        have hX : (W.baseChange T).addX (ν x₁) (ν x₂) (ν s) = ν ((W.baseChange F).addX x₁ x₂ s) :=
          W.baseChange_addX ν x₁ x₂ s
        rw [_root_.map_div]
        apply congrArg₂ (fun p q : L₂ˣ => p/q)
        · apply Units.ext
          change functionFieldMap W ν (algebraMap C₁ L₁ (YClass V₁ (linePolynomial x₁ y₁ s))) =
            algebraMap C₂ L₂ (YClass V₂ (linePolynomial (ν x₁) (ν y₁)
              ((W.baseChange T).slope (ν x₁) (ν x₂) (ν y₁) (ν y₂))))
          have hℓ : linePolynomial (ν x₁) (ν y₁) (ν s) =
              (linePolynomial x₁ y₁ s).map ν.toRingHom :=
            map_linePolynomial ν.toRingHom x₁ y₁ s
          rw [functionFieldMap_coord,coordinateMap_YClass,hS,hℓ]
        · apply Units.ext
          change functionFieldMap W ν
            (algebraMap C₁ L₁ (XClass V₁ ((W.baseChange F).addX x₁ x₂ s))) =
              algebraMap C₂ L₂ (XClass V₂ ((W.baseChange T).addX (ν x₁) (ν x₂)
                ((W.baseChange T).slope (ν x₁) (ν x₂) (ν y₁) (ν y₂))))
          rw [functionFieldMap_coord,coordinateMap_XClass,hS,hX]

#print axioms lineUnit_natural

end CasselsWeierstrassLineNaturalityScratch
