/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.CellBlochCertificate
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Actual cell Bloch gradient majorant and weighted Schur bound

There is no momentum grid. The five true incidence blocks give the
operator at arbitrary unit complex Bloch phases. The diagonal Gram
coefficients share exponent zero; the remaining twenty terms have
distinct signed shifts. Combining the zero terms first gives exactly
the integer majorant verified in the preceding module. A weighted
quadratic-form Schur estimate turns the certified positive witness
into a uniform squared norm bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def blochPhase (z : Axis→ℂ) : Fin 5→ℂ := Fin.cases 1 z

theorem blochPhase_norm {z : Axis→ℂ} (hz : ∀ a,‖z a‖=1) (a : Fin 5) :
    ‖blochPhase z a‖=1 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [blochPhase]
  · exact hz i

def blochMatrix (z : Axis→ℂ) : Matrix CellEdge Nonroot ℂ :=
  fun e j => ∑ a : Fin 5, blochPhase z a*(blochCoefficient a e j:ℂ)

def interiorGradient (z : Axis→ℂ) : Matrix CellEdge Nonroot ℂ :=
  fun e j =>
    (if cellStep e.1 e.2=j.succ then if vertexBit e.1 e.2 then z e.2 else 1 else 0) -
      (if e.1=j.succ then 1 else 0)

def complexTreePathMatrix : Matrix Nonroot Nonroot ℂ :=
  fun i j => (treePathMatrix i j:ℂ)

theorem interiorGradient_tree (z : Axis→ℂ) (i j : Nonroot) :
    interiorGradient z (treeEdge i) j = (treeIncidence i j:ℂ) := by
  unfold interiorGradient
  rw [treeEdge_target,treeEdge_internal]
  simp [treeIncidence,treeEdge,Fin.succ_inj]
  split <;> simp_all

theorem vertexPath_sum (v : Vertex) (j : Nonroot) :
    (∑ i : Nonroot, (if v=i.succ then (1:ℂ) else 0)*complexTreePathMatrix i j)
      = (vertexPathEntry v j:ℂ) := by
  refine Fin.cases ?_ (fun i => ?_) v
  · rw [vertexPathEntry_root]
    simp only [Int.cast_zero]
    apply Finset.sum_eq_zero
    intro i _
    simp [Ne.symm (Fin.succ_ne_zero i)]
  · simp only [Fin.succ_inj,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · simp [complexTreePathMatrix,treePathMatrix,vertexPathEntry]
    · intro j _ h
      simp [Ne.symm h]
    · simp

theorem blochMatrix_eq_gradient_path (z : Axis→ℂ) :
    blochMatrix z = interiorGradient z * complexTreePathMatrix := by
  ext e j
  rw [Matrix.mul_apply]
  unfold blochMatrix interiorGradient
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [vertexPath_sum]
  have ht :
      (∑ i : Nonroot, (if cellStep e.1 e.2=i.succ then
        if vertexBit e.1 e.2 then z e.2 else 1 else 0)*complexTreePathMatrix i j)
        = (if vertexBit e.1 e.2 then z e.2 else 1)*(vertexPathEntry (cellStep e.1 e.2) j:ℂ) := by
    rw [← vertexPath_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [ht,Fin.sum_univ_succ]
  by_cases hb : vertexBit e.1 e.2=true
  · simp [blochPhase,blochCoefficient,hb,Fin.succ_ne_zero,Fin.succ_inj]
    ring
  · have hb' : vertexBit e.1 e.2=false := Bool.eq_false_iff.mpr hb
    simp [blochPhase,blochCoefficient,hb',Fin.succ_ne_zero,Fin.succ_inj]

def blochGram (z : Axis→ℂ) (i j : Nonroot) : ℂ :=
  ∑ e : CellEdge, star (blochMatrix z e i)*blochMatrix z e j

theorem blochGram_coefficients (z : Axis→ℂ) (i j : Nonroot) :
    blochGram z i j =
      ∑ a : Fin 5, ∑ b : Fin 5, star (blochPhase z a)*blochPhase z b*
        (gramCoefficient a b i j:ℂ) := by
  unfold blochGram blochMatrix
  simp_rw [star_sum,star_mul,star_intCast,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [gramCoefficient,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem blochPhase_star_mul_self {z : Axis→ℂ} (hz : ∀ a,‖z a‖=1) (a : Fin 5) :
    star (blochPhase z a)*blochPhase z a=1 := by
  change starRingEnd ℂ (blochPhase z a)*blochPhase z a=1
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,blochPhase_norm hz]
  norm_num

theorem blochGram_split {z : Axis→ℂ} (hz : ∀ a,‖z a‖=1) (i j : Nonroot) :
    blochGram z i j = (gramZeroCoefficient i j:ℂ)+
      ∑ a : Fin 5, ∑ b : Fin 5, if a=b then 0 else
        star (blochPhase z a)*blochPhase z b*(gramCoefficient a b i j:ℂ) := by
  rw [blochGram_coefficients]
  let f (a b : Fin 5) := star (blochPhase z a)*blochPhase z b*(gramCoefficient a b i j:ℂ)
  have h (a : Fin 5) : (∑ b : Fin 5, f a b)=f a a+
      ∑ b : Fin 5, if a=b then 0 else f a b := by
    have he (b : Fin 5) : f a b = (if a=b then f a b else 0) + (if a=b then 0 else f a b) := by
      split <;> simp
    calc
      (∑ b, f a b) = ∑ b, ((if a=b then f a b else 0)+(if a=b then 0 else f a b)) :=
        Finset.sum_congr rfl fun b _ => he b
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
  change (∑ a : Fin 5,∑ b : Fin 5,f a b)=_+∑ a : Fin 5,∑ b : Fin 5,if a=b then 0 else f a b
  simp_rw [h,Finset.sum_add_distrib]
  congr 1
  rw [gramZeroCoefficient,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold f
  rw [blochPhase_star_mul_self hz,one_mul]

theorem blochGram_norm_le {z : Axis→ℂ} (hz : ∀ a,‖z a‖=1) (i j : Nonroot) :
    ‖blochGram z i j‖≤(gramAbsMajorant i j:ℝ) := by
  rw [blochGram_split hz,gramAbsMajorant,Int.cast_add,Int.cast_abs,Int.cast_sum]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_intCast]
  apply add_le_add_right
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_abs]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro b _
  by_cases h : a=b
  · simp [h]
  · simp [h,blochPhase_norm hz,Complex.norm_intCast]

private theorem weighted_young {v w r s : ℝ} (hv : 0<v) (hw : 0<w) :
    2*(r*s)≤r^2/v*w+s^2/w*v := by
  apply (mul_le_mul_iff_right₀ (mul_pos hv hw)).mp
  field_simp
  nlinarith [sq_nonneg (r*w-s*v)]

/-- A symmetric nonnegative majorant with a strictly positive weighted
row bound controls its quadratic form. -/
theorem symmetric_weighted_row_quadratic {I : Type*} [Fintype I]
    (A : I→I→ℝ) (v r : I→ℝ) (Λ : ℝ)
    (hA : ∀ i j,0≤A i j) (hsym : ∀ i j,A i j=A j i)
    (hv : ∀ i,0<v i) (hrow : ∀ i,(∑ j,A i j*v j)≤Λ*v i) :
    (∑ i,∑ j,A i j*r i*r j)≤Λ*(∑ i,(r i)^2) := by
  classical
  have h (i j : I) : 2*(A i j*r i*r j)≤
      A i j*(r i^2/v i*v j)+A i j*(r j^2/v j*v i) := by
    have hh := mul_le_mul_of_nonneg_left (weighted_young (r:=r i) (s:=r j) (hv i) (hv j)) (hA i j)
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => h i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hrev : (∑ i,∑ j,A i j*(r j^2/v j*v i)) =
      ∑ i,∑ j,A i j*(r i^2/v i*v j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym]
  rw [hrev] at hsum
  have hmid : (∑ i,∑ j,A i j*(r i^2/v i*v j)) ≤ Λ*(∑ i,r i^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hh : (∑ j,A i j*(r i^2/v i*v j)) = (r i^2/v i)*(∑ j,A i j*v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hh]
    refine (mul_le_mul_of_nonneg_left (hrow i)
      (div_nonneg (sq_nonneg _) (hv i).le)).trans_eq ?_
    field_simp [(hv i).ne']
  linarith

theorem gramAbsMajorant_real_row (i : Nonroot) :
    (∑ j : Nonroot, (gramAbsMajorant i j:ℝ)*(perronWitness j:ℝ)) ≤
      (12649957871511/153103587724:ℝ)*(perronWitness i:ℝ) := by
  have h := gramAbsMajorant_perron i
  have hc : (153103587724:ℝ)*(∑ j : Nonroot, (gramAbsMajorant i j:ℝ)*(perronWitness j:ℝ))
      ≤ (12649957871511:ℝ)*(perronWitness i:ℝ) := by exact_mod_cast h
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<153103587724)).mp
  convert hc using 1
  ring

theorem gramAbsMajorant_quadratic (r : Nonroot→ℝ) :
    (∑ i,∑ j,(gramAbsMajorant i j:ℝ)*r i*r j) ≤
      (12649957871511/153103587724:ℝ)*(∑ i,r i^2) :=
  symmetric_weighted_row_quadratic (fun i j => gramAbsMajorant i j)
    (fun i => perronWitness i) r _
    (by intro i j; exact_mod_cast gramAbsMajorant_nonneg i j)
    (by intro i j; exact_mod_cast gramAbsMajorant_symm i j)
    (by intro i; exact_mod_cast perronWitness_pos i) gramAbsMajorant_real_row

/-- The true squared norm of the Bloch gradient times the integer tree
path inverse is bounded by the certified rational constant, uniformly
over every unit phase, not merely over a selected grid. -/
theorem blochMatrix_energy_bound {z : Axis→ℂ} (hz : ∀ a,‖z a‖=1)
    (x : Nonroot→ℂ) :
    (∑ e : CellEdge, ‖∑ j : Nonroot,blochMatrix z e j*x j‖^2) ≤
      (12649957871511/153103587724:ℝ)*(∑ i : Nonroot,‖x i‖^2) := by
  have he :
      (((∑ e : CellEdge, ‖∑ j : Nonroot,blochMatrix z e j*x j‖^2):ℝ):ℂ) =
        ∑ i : Nonroot,∑ j : Nonroot, star (x i)*blochGram z i j*x j := by
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    unfold blochGram
    simp only [map_sum,map_mul]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    change starRingEnd ℂ (blochMatrix z e i)*starRingEnd ℂ (x i)*(blochMatrix z e j*x j) =
      starRingEnd ℂ (x i)*(starRingEnd ℂ (blochMatrix z e i)*blochMatrix z e j)*x j
    ring
  have hn : 0≤∑ e : CellEdge, ‖∑ j : Nonroot,blochMatrix z e j*x j‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ‖(((∑ e : CellEdge, ‖∑ j : Nonroot,blochMatrix z e j*x j‖^2):ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    _ ≤ ∑ i : Nonroot,∑ j : Nonroot, (gramAbsMajorant i j:ℝ)*‖x i‖*‖x j‖ := by
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul,norm_star]
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (blochGram_norm_le hz i j) (norm_nonneg (x i))) (norm_nonneg (x j)) using 1; ring
    _ ≤ _ := gramAbsMajorant_quadratic (fun i=>‖x i‖)

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
