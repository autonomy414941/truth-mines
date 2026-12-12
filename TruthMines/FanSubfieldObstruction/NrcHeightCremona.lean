import TruthMines.FanSubfieldObstruction.NrcSecantFrame
import TruthMines.FanSubfieldObstruction.NrcHeightSyndrome

/-! Cremona coordinates of the five heights remaining after subtracting interpolation on the first five nodes. -/
namespace TruthMines.FanSubfieldObstruction.NrcSecant
open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary
variable {K : Type*} [Field K]

namespace HeightCremona

def pointIndex (i : Fin 5) : Fin 10 := ⟨5+i.val, by omega⟩
def residual (φ : F9 →+* K) (h : Fin 10 → K) (p : Fin 10) : K :=
  h p - ∑ i, φ (weights 0 p i) * h (label 0 i)

private def coeff (φ : F9 →+* K) (h : Fin 10 → K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun p => Fin.cons (residual φ h p) (fun i => φ (weights 0 p i)))

private theorem in_basis (φ : F9 →+* K) (h : Fin 10 → K) (i : Fin 11) :
    normalLift φ h i = ∑ j : Fin 6, coeff φ h i j • normalLift φ h ⟨j.val, by omega⟩ := by
  have hl : ∀ k : Fin 5, label 0 k = ⟨k.val,by omega⟩ := by decide
  cases i using Fin.cases with
  | zero => simp [coeff,Pi.single_apply,ite_smul]
  | succ p =>
    rw [Fin.sum_univ_succ]
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
      change h p = residual φ h p * 1 + ∑ i : Fin 5, φ (weights 0 p i) * h ⟨i.val,by omega⟩
      simp [residual,hl]
    | succ j =>
      have hw := congrArg φ (weights_ok 0 p j)
      simp only [point_eq, map_sum, map_mul,hl] at hw
      simp only [Pi.add_apply,Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
      change φ (base p j) = residual φ h p * 0 + ∑ i : Fin 5, φ (weights 0 p i) * φ (base ⟨i.val,by omega⟩ j)
      rw [mul_zero,zero_add]
      exact hw.symm

private def ratios (p j : Fin 5) := weights 0 5 j / weights 0 (pointIndex p) j

def ratioSlope (p : Fin 5) : F9 := (ratios p 1-ratios p 0)/(ratios 1 1-ratios 1 0)
def ratioIntercept (p : Fin 5) : F9 := ratios p 0-ratioSlope p*ratios 1 0

theorem linear_ratios (φ : F9 →+* K) (h : Fin 10 → K) (ha : IsArc (normalLift φ h))
    (hn : LiesOnNRC (normalLift φ h)) :
    let r := fun p => residual φ h (pointIndex p)
    (∀ p, r p ≠ 0) ∧ ∀ p, r 0 / r p = φ (ratioIntercept p) + φ (ratioSlope p) * (r 0/r 1) := by
  obtain ⟨hnz,hr⟩ := frame_ratio_relations ha hn (coeff φ h) (in_basis φ h)
  have ne (p : Fin 5) : residual φ h (pointIndex p) ≠ 0 := hnz (pointIndex p).succ (by simp [pointIndex]) 0
  refine ⟨ne,fun p => ?_⟩
  by_cases hp : p=0
  · subst p
    rw [div_self (ne 0),show ratioIntercept 0=1 by decide +kernel,show ratioSlope 0=0 by decide +kernel,map_one,map_zero,zero_mul,add_zero]
  obtain ⟨a,b,he⟩ := hr (pointIndex p).succ (by simp [pointIndex]; omega)
  have e (j : Fin 5) : φ (ratios p j) = a + b * φ (ratios 1 j) := by
    have eq := he j.succ
    change φ (weights 0 5 j) / φ (weights 0 (pointIndex p) j) = a + b*(φ (weights 0 5 j)/φ (weights 0 6 j)) at eq
    simp only [ratios,map_div₀]
    exact eq
  have distinct := (map_ne_zero φ).mpr (show ratios 1 1-ratios 1 0 ≠ 0 by decide +kernel)
  have eb : b = φ (ratioSlope p) := by
    rw [ratioSlope,map_div₀,eq_div_iff distinct,map_sub,map_sub]
    linear_combination e 0-e 1
  have ea : a = φ (ratioIntercept p) := by
    rw [ratioIntercept,map_sub,map_mul,← eb]
    linear_combination -(e 0)
  rw [← ea,← eb]
  exact he 0

theorem mapped_syndrome (φ : F9 →+* K) (h : Fin 10 → K) (j : Fin 5) :
    syndrome φ h j = ∑ p, φ (base (pointIndex p) j) * residual φ h (pointIndex p) := by
  have ident : ∀ (i j : Fin 5), ∑ p, base (pointIndex p) j * weights 0 (pointIndex p) i =
      -base (label 0 i) j := by decide +kernel
  have eq (i : Fin 5) := congrArg φ (ident i j)
  simp only [map_sum,map_mul,map_neg] at eq
  change (∑ u : Fin 10, φ (base u j) * h u) = _
  change (∑ u : Fin (5+5), φ (base u j) * h u) = _
  rw [Fin.sum_univ_add]
  simp only [residual,mul_sub,sum_sub_distrib,mul_sum]
  have hcoord : ∀ (i : Fin 5), label 0 i = i.castAdd 5 := by decide
  conv_rhs => rw [Finset.sum_comm (f := fun (p i : Fin 5) => φ (base (pointIndex p) j) * (φ (weights 0 (pointIndex p) i) * h (label 0 i)))]
  simp_rw [← mul_assoc, ← Finset.sum_mul, eq, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, hcoord]
  exact add_comm _ _

end HeightCremona
end TruthMines.FanSubfieldObstruction.NrcSecant
