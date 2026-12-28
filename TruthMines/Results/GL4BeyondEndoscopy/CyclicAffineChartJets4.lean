-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalPartitionIntegral4
public import TruthMines.Results.GL4BeyondEndoscopy.InversePolynomialJetBound4

/-! # The coefficient direction of each true cyclic orbital chart is affine,
and its only frame singularity is one inverse determinant. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set Filter MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.Operator Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

def companionCoeffLinearMap4 : V3→ₗ[ℝ]M4 where
  toFun h i j := if j=3 then (![0,h 2,-h 1,h 0] : Fin 4→ℝ) i else 0
  map_add' a b := by
    ext i j
    change (if j=3 then (![0,(a+b) 2,-(a+b) 1,(a+b) 0] : Fin 4→ℝ) i else 0) =
      (if j=3 then (![0,a 2,-a 1,a 0] : Fin 4→ℝ) i else 0)+(if j=3 then (![0,b 2,-b 1,b 0] : Fin 4→ℝ) i else 0)
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' a b := by
    ext i j
    change (if j=3 then (![0,(a • b) 2,-(a • b) 1,(a • b) 0] : Fin 4→ℝ) i else 0) =
      a*(if j=3 then (![0,b 2,-b 1,b 0] : Fin 4→ℝ) i else 0)
    fin_cases i <;> fin_cases j <;> simp

def companionCoeffLinear4 : V3→L[ℝ]M4 :=
  companionCoeffLinearMap4.toContinuousLinearMap

theorem companionMatrix4_affine (b : V3) (c : ℝ) :
    companionMatrix4 (quarticCompanionCoeff4 b c)=
      companionMatrix4 (quarticCompanionCoeff4 (0:V3) c)+companionCoeffLinear4 b := by
  change companionMatrix4 (quarticCompanionCoeff4 b c)=
    companionMatrix4 (quarticCompanionCoeff4 (0:V3) c)+companionCoeffLinearMap4 b
  ext i j
  change companionMatrix4 (quarticCompanionCoeff4 b c) i j=companionMatrix4 (quarticCompanionCoeff4 (0:V3) c) i j+(if j=3 then (![0,b 2,-b 1,b 0] : Fin 4→ℝ) i else 0)
  fin_cases i <;> fin_cases j <;> simp [companionMatrix4,quarticCompanionCoeff4]

def scaledOrbitSlope4 (j : Fin 13) (u : U4) : V3→L[ℝ]M4 :=
  (ContinuousLinearMap.mulLeftRight ℝ M4
    ((gridChange4 j).val*freeFrame4 u)
    ((freeFrame4 u).adjugate*(gridChange4 j)⁻¹.val)).comp companionCoeffLinear4

def orbitSlope4 (j : Fin 13) (u : U4) : V3→L[ℝ]M4 :=
  (freeFrame4 u).det⁻¹ • scaledOrbitSlope4 j u

theorem orbitSlope4_apply (j : Fin 13) (u : U4) (b : V3) :
    orbitSlope4 j u b=(freeFrame4 u).det⁻¹ •
      ((gridChange4 j).val*freeFrame4 u*companionCoeffLinear4 b*((freeFrame4 u).adjugate*(gridChange4 j)⁻¹.val)) := by
  rfl

theorem scaledOrbitSlope4_continuous (j : Fin 13) : Continuous (scaledOrbitSlope4 j) := by
  unfold scaledOrbitSlope4
  have hL : Continuous (fun u : U4=>(gridChange4 j).val*freeFrame4 u) := continuous_const.mul continuous_freeFrame4
  have hR : Continuous (fun u : U4=>(freeFrame4 u).adjugate*(gridChange4 j)⁻¹.val) :=
    continuous_freeFrame4.matrix_adjugate.mul continuous_const
  exact (((ContinuousLinearMap.mulLeftRight ℝ M4).continuous.comp hL).clm_apply hR).clm_comp continuous_const

theorem orbitChart4_val_affine (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4)
    (hu : (freeFrame4 u).det≠0) :
    (orbitChart4 j b c hc u).val=(orbitChart4 j 0 c hc u).val+orbitSlope4 j u b := by
  simp only [orbitChart4,companionFrameOrbit4,Units.val_mul,quarticCompanionGL4_val]
  rw [Matrix.GeneralLinearGroup.coe_inv,unitsOfMatrix4_val _ hu]
  rw [companionMatrix4_affine b c]
  rw [orbitSlope4_apply j u b]
  simp only [Matrix.GeneralLinearGroup.coe_inv,unitsOfMatrix4_val _ hu]
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,smul_add]
  noncomm_ring

theorem orbitChart4_val_contDiff (j : Fin 13) (c : ℝ) (hc : c≠0) (u : U4) (hu : (freeFrame4 u).det≠0) :
    ContDiff ℝ (⊤:ℕ∞) (fun b : V3=>(orbitChart4 j b c hc u).val) := by
  rw [show (fun b : V3=>(orbitChart4 j b c hc u).val)=(fun b : V3=>(orbitChart4 j 0 c hc u).val+orbitSlope4 j u b) from funext fun b=>orbitChart4_val_affine j b c hc u hu]
  exact contDiff_const.add (orbitSlope4 j u).contDiff

section NormedAffine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def slopeNorm4 (L : E→L[ℝ]F) : ℝ := ‖L‖

private theorem slopeNorm4_continuous : Continuous (slopeNorm4 (E:=E) (F:=F)) := continuous_norm

private theorem slopeNorm4_smul (r : ℝ) (L : E→L[ℝ]F) :
    slopeNorm4 (r • L)= |r| * slopeNorm4 L := by rw [slopeNorm4,slopeNorm4,norm_smul,Real.norm_eq_abs]

private theorem affine_iteratedFDeriv_bound4 (A : F) (L : E→L[ℝ]F)
    (i : ℕ) (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i (fun z=>A+L z) x‖≤(max 1 (slopeNorm4 L))^i := by
  let f := fun z : E=>A+L z
  have hL : fderiv ℝ f=fun _=>L := by
    funext z
    exact (L.hasFDerivAt.const_add A).fderiv
  have h1 : iteratedFDeriv ℝ 1 f=fun _=>iteratedFDeriv ℝ 1 f 0 := by
    funext z
    ext1 v
    rw [iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,hL]
  have h0 (n : ℕ) : iteratedFDeriv ℝ (n+2) f=0 := by
    induction n with
    | zero =>
      rw [show (0+2:ℕ)=1+1 from rfl,iteratedFDeriv_succ_eq_comp_left,h1]
      funext z
      rw [Function.comp_apply,show fderiv ℝ (fun _ : E=>iteratedFDeriv ℝ 1 f 0) z=0 from congrFun (fderiv_const _) z]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2=>E) F).symm.toLinearEquiv.map_zero
    | succ n ih =>
      rw [show n+1+2=(n+2)+1 by omega,iteratedFDeriv_succ_eq_comp_left,ih]
      funext z
      rw [Function.comp_apply,fderiv_zero]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+2+1)=>E) F).symm.toLinearEquiv.map_zero
  by_cases h : i=1
  · subst i
    change ‖iteratedFDeriv ℝ 1 f x‖≤_
    rw [norm_iteratedFDeriv_one,hL,pow_one]
    exact le_max_right _ _
  · have h' : i=i-2+2 := by omega
    change ‖iteratedFDeriv ℝ i f x‖≤_
    rw [h',h0,Pi.zero_apply,norm_zero]
    positivity

end NormedAffine

theorem exists_scaledOrbitSlope4_bound (K : Set U4) (hK : IsCompact K) :
    ∃ A : ℝ,1≤A ∧ ∀ j : Fin 13,∀ u∈K,slopeNorm4 (scaledOrbitSlope4 j u)≤A := by
  have h (j : Fin 13) := hK.bddAbove_image (slopeNorm4_continuous.comp (scaledOrbitSlope4_continuous j)).continuousOn
  let B j := (h j).choose
  have hB j := (h j).choose_spec
  refine ⟨1+∑ j : Fin 13,max 0 (B j),le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>le_max_left _ _),fun j u hu=>?_⟩
  exact ((hB j ⟨u,hu,rfl⟩).trans (le_max_right _ _)).trans
    ((Finset.single_le_sum (f:=fun j : Fin 13=>max 0 (B j)) (fun j _=>le_max_left _ _) (Finset.mem_univ j)).trans (by linarith))

/-- For every positive derivative order the chart map is controlled by
a compact-frame constant times a single inverse free-frame determinant. -/
theorem orbitChart4_val_jetBound (K : Set U4) (hK : IsCompact K) :
    ∃ A : ℝ,1≤A ∧ ∀ (j : Fin 13) (c : ℝ) (hc : c≠0) (u : U4),u∈K→
      (freeFrame4 u).det≠0→∀ (b : V3) (i : ℕ),1≤ i→
      ‖iteratedFDeriv ℝ i (fun x : V3=>(orbitChart4 j x c hc u).val) b‖≤
        (A*(max 1 |(freeFrame4 u).det|⁻¹))^i := by
  obtain ⟨A,hA,hAb⟩ := exists_scaledOrbitSlope4_bound K hK
  refine ⟨A,hA,fun j c hc u hu hd b i hi=>?_⟩
  rw [show (fun x : V3=>(orbitChart4 j x c hc u).val)=(fun x : V3=>(orbitChart4 j 0 c hc u).val+orbitSlope4 j u x) from funext fun x=>orbitChart4_val_affine j x c hc u hd]
  apply (affine_iteratedFDeriv_bound4 _ _ i hi b).trans
  apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
  apply max_le
  · exact le_trans hA (le_mul_of_one_le_right (zero_le_one.trans hA) (le_max_left _ _))
  · unfold orbitSlope4
    calc
      _ = |(freeFrame4 u).det⁻¹| * slopeNorm4 (scaledOrbitSlope4 j u) := slopeNorm4_smul (E:=V3) (F:=M4) _ _
      _ ≤ _ := by rw [abs_inv,mul_comm]; exact mul_le_mul (hAb j u hu) (le_max_right _ _) (by positivity) (zero_le_one.trans hA)

end TruthMines.Results.GL4BeyondEndoscopy
