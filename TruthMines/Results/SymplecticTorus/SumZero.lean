module

public import TruthMines.Results.SymplecticTorus.Four
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.SumZero


/-! A concrete action on the sum-zero subspace of three copies of ℝ⁴. -/

abbrev Q := EuclideanSpace ℝ (Fin 4)
abbrev Ambient := PiLp 2 (fun _ : Fin 3 => Q)

def iMap : Q →ₗ[ℝ] Q where
  toFun a := WithLp.toLp 2 ![-a 1,a 0,-a 3,a 2]
  map_add' u v := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [PiLp.add_apply,add_comm]
  map_smul' c u := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [PiLp.smul_apply]

def jMap : Q →ₗ[ℝ] Q where
  toFun a := WithLp.toLp 2 ![-a 2,a 3,a 0,-a 1]
  map_add' u v := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [PiLp.add_apply,add_comm]
  map_smul' c u := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [PiLp.smul_apply]

lemma sqI (a : Q) : iMap (iMap a) = -a := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [iMap,PiLp.neg_apply]

lemma sqJ (a : Q) : jMap (jMap a) = -a := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [jMap,PiLp.neg_apply]

lemma anti (a : Q) : iMap (jMap a) = -jMap (iMap a) := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [iMap,jMap,PiLp.neg_apply]

lemma orthI (a b : Q) : ⟪iMap a,iMap b⟫ = ⟪a,b⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [iMap]
  ring

lemma orthJ (a b : Q) : ⟪jMap a,jMap b⟫ = ⟪a,b⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [jMap]
  ring

def space : Submodule ℝ Ambient where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change ∑ i, (u + v) i = 0
    simp only [PiLp.add_apply,Finset.sum_add_distrib,show ∑ i, u i = 0 from hu,
      show ∑ i, v i = 0 from hv,add_zero]
  smul_mem' := by
    intro c u hu
    change ∑ i, (c • u) i = 0
    simp only [PiLp.smul_apply,← Finset.smul_sum,show ∑ i,u i = 0 from hu,smul_zero]

abbrev T := ↥space

lemma row_sum (x : T) : x.val 0 + x.val 1 + x.val 2 = 0 := by
  rw [← Fin.sum_univ_three x.val.ofLp]
  exact x.property

lemma head (x : T) : x.val 0 = -(x.val 1) - x.val 2 := by
  have h := row_sum x
  calc
    _ = (x.val 0 + x.val 1 + x.val 2) - x.val 1 - x.val 2 := by abel
    _ = _ := by rw [h,zero_sub]

def chart : T ≃ₗ[ℝ] (Q × Q) where
  toFun x := (x.val 1,x.val 2)
  invFun t := ⟨WithLp.toLp 2 ![-t.1 - t.2,t.1,t.2],by
    change ∑ i, (![-t.1 - t.2,t.1,t.2]) i = 0
    rw [Fin.sum_univ_three]
    change -t.1 - t.2 + t.1 + t.2 = 0
    abel⟩
  left_inv x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (head x).symm
    · rfl
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dim : finrank ℝ T = 8 := by
  rw [chart.finrank_eq,finrank_prod,finrank_euclideanSpace_fin]

def columns (f : Q →ₗ[ℝ] Q) : T →ₗ[ℝ] T where
  toFun x := ⟨WithLp.toLp 2 (fun i => f (x.val i)), by
    change ∑ i, f (x.val i) = 0
    rw [← map_sum,show ∑ i, x.val i = 0 from x.property,map_zero]⟩
  map_add' x y := Subtype.ext (PiLp.ext fun i => map_add f (x.val i) (y.val i))
  map_smul' c x := Subtype.ext (PiLp.ext fun i => map_smul f c (x.val i))

lemma columns_sq (f : Q →ₗ[ℝ] Q) (hf : ∀ x, f (f x) = -x) (x : T) :
    columns f (columns f x) = -x := Subtype.ext (PiLp.ext fun i => hf (x.val i))

def rotation (f : Q →ₗ[ℝ] Q) (hf : ∀ x, f (f x) = -x)
    (ho : ∀ x y : Q, ⟪f x,f y⟫ = ⟪x,y⟫) : T ≃ₗᵢ[ℝ] T where
  toLinearEquiv :=
    { toLinearMap := columns f
      invFun := fun x => -columns f x
      left_inv := by
        intro x
        change -(columns f (columns f x)) = x
        rw [columns_sq f hf,neg_neg]
      right_inv := by
        intro x
        change columns f (-(columns f x)) = x
        rw [map_neg,columns_sq f hf,neg_neg] }
  norm_map' x := by
    have h : ⟪columns f x,columns f x⟫ = ⟪x,x⟫ := by
      change ⟪(columns f x).val,(columns f x).val⟫ = ⟪x.val,x.val⟫
      rw [PiLp.inner_apply,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => ho _ _
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    change ‖columns f x‖ = ‖x‖
    nlinarith [norm_nonneg (columns f x),norm_nonneg x]

end TruthMines.Results.SymplecticTorus.SumZero
