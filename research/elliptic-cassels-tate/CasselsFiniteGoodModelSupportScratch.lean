import CasselsIntegralCompletionPointScratch
import CasselsCompletionUnitProjectionScratch
import CasselsWeierstrassCompletionTwistScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteGoodModelSupportScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsCompletionUnitProjectionScratch CasselsIntegralCompletionModelScratch
open CasselsIntegralCompletionPointScratch CasselsWeierstrassCompletionTwistScratch
open WeierstrassCurve Affine Filter
open scoped Classical

section FiniteSets

variable {L : Type} [Field L]

private def asUnit (S : Finset L)
    (a : {x : L // x ∈ S.filter (fun t : L => t ≠ 0)}) : Lˣ :=
  Units.mk0 a.val (Finset.mem_filter.1 a.prop).2

/-- Only nonzero members of a finite set need be excluded from the
maximal ideals at the places in question. -/
def nonzeroUnits (S : Finset L) : Finset Lˣ :=
  (S.filter (fun t : L => t ≠ 0)).attach.image (asUnit S)

/-- A chosen nonzero member is represented by its genuine scalar
unit, with the same value in the field. -/
theorem nonzeroUnits_mem (S : Finset L) (a : L) (ha : a ∈ S) (hn : a ≠ 0) :
    Units.mk0 a hn ∈ nonzeroUnits S := by
  let x : {x : L // x ∈ S.filter (fun t : L => t ≠ 0)} :=
    ⟨a,Finset.mem_filter.2 ⟨ha,hn⟩⟩
  change Units.mk0 a hn ∈ (S.filter (fun t : L => t ≠ 0)).attach.image (asUnit S)
  exact Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩

def curveCoefficients (C : WeierstrassCurve.Affine L) : Finset L :=
  {C.a₁,C.a₂,C.a₃,C.a₄,C.a₆,C.Δ}

def affineCoordinates (C : WeierstrassCurve.Affine L) : C.Point → Finset L
  | .zero => ∅
  | .some x y _ => {x,y}

end FiniteSets

section Places

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [IsGalois K L]

theorem finiteGood_cofinite (S : Finset Lˣ) :
    ∀ᶠ w : FinPlace L in cofinite, Good (K := K) S (Place.fin w) := by
  apply Set.Finite.of_finite_image ?_ (Place.fin_injective (K := L)).injOn
  exact (show {u : Place L | ¬ Good (K := K) S u}.Finite from good_eventually S).subset
    (by rintro u ⟨w, hw, rfl⟩; exact hw)

variable (w : FinPlace L)
local notation "P" => Place.fin w
local notation "F" => Place.Completion (Place.fin w)

attribute [local instance] completionAlg

theorem good_norm_unit (S : Finset Lˣ) (h : Good (K := K) S P) (a : Lˣ) (ha : a ∈ S) :
    ‖completionInclusion (K := K) P a.val‖ = 1 := by
  have hu := h.2 a ha
  rw [Place.mem_subgroup_fin] at hu
  exact hu

theorem good_norm_le_one (S : Finset Lˣ) (T : Finset L) (hT : nonzeroUnits T ⊆ S)
    (h : Good (K := K) S P) (a : L) (ha : a ∈ T) :
    ‖completionInclusion (K := K) P a‖ ≤ 1 := by
  by_cases h0 : a = 0
  · rw [h0,map_zero,norm_zero]
    exact zero_le_one
  exact (good_norm_unit w S h (Units.mk0 a h0) (hT (nonzeroUnits_mem T a ha h0))).le

variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "C" => WeierstrassCurve.baseChange W L
local notation "V" => WeierstrassCurve.baseChange W F

theorem integral_coefficients_of_values
    (h : ∀ a ∈ curveCoefficients C, ‖completionInclusion (K := K) P a‖ ≤ 1) :
    IntegralCoefficients V := by
  exact ⟨h (C).a₁ (by simp [curveCoefficients]),h (C).a₂ (by simp [curveCoefficients]),
    h (C).a₃ (by simp [curveCoefficients]),h (C).a₄ (by simp [curveCoefficients]),
    h (C).a₆ (by simp [curveCoefficients])⟩

theorem discriminant_norm_of_values
    (h : ‖completionInclusion (K := K) P (C).Δ‖ = 1) : ‖(V).Δ‖ = 1 := by
  letI : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f := completionInclusion (K := K) P
  have hEq := W.map_baseChange f
  have hΔ : f (C).Δ = (V).Δ :=
    ((C).map_Δ f.toRingHom).symm.trans (congrArg WeierstrassCurve.Δ hEq)
  exact (congrArg norm hΔ).symm.trans h

theorem integral_point_map_of_values (Q : Affine.Point C)
    (h : ∀ a ∈ affineCoordinates C Q, ‖completionInclusion (K := K) P a‖ ≤ 1) :
    IntegralPoint V (Affine.Point.map (W' := W) (completionInclusion (K := K) P) Q) := by
  cases Q with
  | zero => trivial
  | some a b _ =>
    exact ⟨h a (by simp [affineCoordinates]),h b (by simp [affineCoordinates])⟩

end Places

#print axioms finiteGood_cofinite
#print axioms integral_coefficients_of_values
#print axioms integral_point_map_of_values

end CasselsFiniteGoodModelSupportScratch
