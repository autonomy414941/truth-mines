/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianGauge
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.CellAliasNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The actual 49-coordinate balanced-tree Hessian

The native root-deleted gradient and the verified integer path inverse
give the oblique projection onto the literal tree-zero links. Its
squared norm is bounded by the exact Bloch-Gram constant, not by a
different choice of gauge or a momentum grid. The stabilization is
essential at zero momentum.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def indexedEnergy {I : Type*} [Fintype I] (v : I→ℂ) : ℝ :=
  ∑ i,Complex.normSq (v i)

def treeRead (x : FourierCell) : Nonroot→ℂ :=
  fun j=>x (treeEdge j).1 (treeEdge j).2

def chordRead (x : FourierCell) : Chord→ℂ :=
  fun e=>x e.1.1 e.1.2

def cellGradient (z : FourierLink) (u : Nonroot→ℂ) : FourierCell :=
  fun v i=>∑ j,interiorGradient z (v,i) j*u j

def cellBlochApply (z : FourierLink) (u : Nonroot→ℂ) : FourierCell :=
  fun v i=>∑ j,blochMatrix z (v,i) j*u j

def complexTreeIncidence : Matrix Nonroot Nonroot ℂ :=
  fun i j=>(treeIncidence i j:ℂ)

theorem complexPath_mul_incidence : complexTreePathMatrix*complexTreeIncidence=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have h := congrFun (congrFun treePath_mul_incidence i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  simpa [complexTreePathMatrix,complexTreeIncidence] using
    (show (∑ k,(treePathMatrix i k:ℂ)*(treeIncidence k j:ℂ))=(if i=j then 1 else 0) by exact_mod_cast h)

theorem complexIncidence_mul_path : complexTreeIncidence*complexTreePathMatrix=1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have h := congrFun (congrFun treeIncidence_mul_path i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  simpa [complexTreeIncidence,complexTreePathMatrix] using
    (show (∑ k,(treeIncidence i k:ℂ)*(treePathMatrix k j:ℂ))=(if i=j then 1 else 0) by exact_mod_cast h)

theorem treeRead_gradient (z : FourierLink) (u : Nonroot→ℂ) :
    treeRead (cellGradient z u)=complexTreeIncidence.mulVec u := by
  funext i
  unfold treeRead cellGradient
  change (∑ j,interiorGradient z (treeEdge i) j*u j)=_
  simp_rw [interiorGradient_tree]
  rfl

theorem treeRead_blochApply (z : FourierLink) (u : Nonroot→ℂ) :
    treeRead (cellBlochApply z u)=u := by
  have h (i j : Nonroot) : blochMatrix z (treeEdge i) j=(complexTreeIncidence*complexTreePathMatrix) i j := by
    rw [blochMatrix_eq_gradient_path,Matrix.mul_apply,Matrix.mul_apply]
    simp_rw [interiorGradient_tree]
    rfl
  funext i
  unfold treeRead cellBlochApply
  change (∑ j,blochMatrix z (treeEdge i) j*u j)=u i
  simp_rw [h,complexIncidence_mul_path,Matrix.one_apply]
  simp

theorem cellBlochApply_gradient (z : FourierLink) (u : Nonroot→ℂ) :
    cellBlochApply z (treeRead (cellGradient z u))=cellGradient z u := by
  rw [treeRead_gradient]
  funext v i
  unfold cellBlochApply cellGradient
  change ((blochMatrix z).mulVec (complexTreeIncidence.mulVec u)) (v,i) =
    ((interiorGradient z).mulVec u) (v,i)
  rw [blochMatrix_eq_gradient_path,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    complexPath_mul_incidence,Matrix.mul_one]

theorem cellEnergy_partition (v : FourierCell) :
    cellEnergy v=indexedEnergy (treeRead v)+indexedEnergy (chordRead v) := by
  unfold indexedEnergy treeRead chordRead cellEnergy fourierEnergy
  rw [← Fintype.sum_prod_type (fun e : CellEdge=>Complex.normSq (v e.1 e.2))]
  have ht : (∑ j,Complex.normSq (v (treeEdge j).1 (treeEdge j).2)) =
      ∑ e∈treeEdges,Complex.normSq (v e.1 e.2) := by
    rw [treeEdges,Finset.sum_image treeEdge_injective.injOn]
  have hc : (∑ e : Chord,Complex.normSq (v e.1.1 e.1.2)) =
      ∑ e∈Finset.univ.filter (fun e : CellEdge=>e∉treeEdges),Complex.normSq (v e.1 e.2) := by
    symm
    exact Finset.sum_subtype _ (by simp) _
  rw [ht,hc,Finset.sum_filter]
  have he (e : CellEdge) : Complex.normSq (v e.1 e.2)=
      (if e∈treeEdges then Complex.normSq (v e.1 e.2) else 0)+
      (if e∉treeEdges then Complex.normSq (v e.1 e.2) else 0) := by
    by_cases hh : e∈treeEdges <;> simp [hh]
  calc
    _=∑ e : CellEdge,((if e∈treeEdges then Complex.normSq (v e.1 e.2) else 0)+
      (if e∉treeEdges then Complex.normSq (v e.1 e.2) else 0)) := Finset.sum_congr rfl fun e _=>he e
    _=_ := by rw [Finset.sum_add_distrib,← Finset.sum_filter]; simp

theorem indexedEnergy_zero {I : Type*} [Fintype I] :
    indexedEnergy (0:I→ℂ)=0 := by simp [indexedEnergy]

theorem indexedEnergy_nonneg {I : Type*} [Fintype I] (u : I→ℂ) :
    0 ≤ indexedEnergy u := Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _

theorem indexedEnergy_neg {I : Type*} [Fintype I] (u : I→ℂ) :
    indexedEnergy (-u)=indexedEnergy u := by simp [indexedEnergy]

def treeGramBound : ℝ := 12649957871511/153103587724

theorem treeGramBound_gt_one : 1<treeGramBound := by norm_num [treeGramBound]

theorem cellBlochApply_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) (u : Nonroot→ℂ) :
    cellEnergy (cellBlochApply z u)≤treeGramBound*indexedEnergy u := by
  unfold cellEnergy fourierEnergy indexedEnergy cellBlochApply treeGramBound
  rw [← Fintype.sum_prod_type (fun e : CellEdge=>Complex.normSq (∑ j,blochMatrix z e j*u j))]
  simp_rw [Complex.normSq_eq_norm_sq]
  exact blochMatrix_energy_bound hz u

theorem cellBlochApply_chord_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) (u : Nonroot→ℂ) :
    indexedEnergy (chordRead (cellBlochApply z u))≤(treeGramBound-1)*indexedEnergy u := by
  have h := cellBlochApply_energy hz u
  rw [cellEnergy_partition,treeRead_blochApply] at h
  nlinarith

private theorem chordYoung (a b : ℂ) :
    Complex.normSq (a+b)≤treeGramBound*Complex.normSq a+
      treeGramBound/(treeGramBound-1)*Complex.normSq b := by
  have h : 0<treeGramBound-1 := by linarith [treeGramBound_gt_one]
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_add]
  have he : (treeGramBound-1)*(treeGramBound/(treeGramBound-1)*Complex.normSq b)=
      treeGramBound*Complex.normSq b := by field_simp
  rw [he]
  simp [Complex.normSq_apply]
  nlinarith [sq_nonneg ((treeGramBound-1)*a.re-b.re),sq_nonneg ((treeGramBound-1)*a.im-b.im)]

theorem treeRead_add (v w : FourierCell) : treeRead (v+w)=treeRead v+treeRead w := rfl

theorem chordRead_add (v w : FourierCell) : chordRead (v+w)=chordRead v+chordRead w := rfl

/-- Exact squared oblique projection bound on literal tree-zero links. -/
theorem cellTreeProjection_bound {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (y : FourierCell) (u : Nonroot→ℂ) (h : treeRead (y+cellGradient z u)=0) :
    cellEnergy (y+cellGradient z u)≤treeGramBound*cellEnergy y := by
  let t := treeRead (cellGradient z u)
  have hB : cellGradient z u=cellBlochApply z t := (cellBlochApply_gradient z u).symm
  have ht : t= -treeRead y := by
    rw [treeRead_add] at h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hT : indexedEnergy t=indexedEnergy (treeRead y) := by rw [ht,indexedEnergy_neg]
  rw [cellEnergy_partition,h,indexedEnergy_zero,zero_add,cellEnergy_partition,hB,chordRead_add]
  have hsum : indexedEnergy (chordRead y+chordRead (cellBlochApply z t))≤
      treeGramBound*indexedEnergy (chordRead y)+
        treeGramBound/(treeGramBound-1)*indexedEnergy (chordRead (cellBlochApply z t)) := by
    unfold indexedEnergy
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _=>chordYoung _ _)
  have hquot : 0≤treeGramBound/(treeGramBound-1) := by
    exact div_nonneg (by linarith [treeGramBound_gt_one]) (by linarith [treeGramBound_gt_one])
  have hb := mul_le_mul_of_nonneg_left (cellBlochApply_chord_energy hz t) hquot
  rw [hT] at hb
  have he : treeGramBound/(treeGramBound-1)*((treeGramBound-1)*indexedEnergy (treeRead y))=
      treeGramBound*indexedEnergy (treeRead y) := by
    field_simp [show treeGramBound-1≠0 by linarith [treeGramBound_gt_one]]
  rw [he] at hb
  linarith

private theorem rootPotential_sum (q : Vertex→ℂ) (h0 : q 0=0) (v : Vertex) :
    (∑ j : Nonroot,(if v=j.succ then (1:ℂ) else 0)*q j.succ)=q v := by
  refine Fin.cases ?_ (fun i=>?_) v
  · rw [h0]
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm (Fin.succ_ne_zero j)]
  · simp only [Fin.succ_inj,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

theorem aliasInverse_gaugeVariation (z : FourierLink) (u : Vertex→ℂ) (hu : ∑ l,u l=0) :
    aliasInverse z (gaugeVariation z u)=cellGradient (fun i=>z i^2)
      (fun j=>scalarAliasInverse z u j.succ) := by
  let q := scalarAliasInverse z u
  have h0 : q 0=0 := by unfold q; rw [scalarAliasInverse_root,hu,mul_zero]
  funext v i
  have h := aliasInverse_gradient z u v i
  change aliasInverse z (gaugeVariation z u) v i=(if vertexBit v i then z i^2 else 1)*q (cellStep v i)-q v at h
  rw [h]
  unfold cellGradient interiorGradient
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [rootPotential_sum q h0 v]
  have hsum : (∑ j : Nonroot,(if cellStep v i=j.succ then if vertexBit v i then z i^2 else 1 else 0)*q j.succ)=
     (if vertexBit v i then z i^2 else 1)*q (cellStep v i) := by
    rw [← rootPotential_sum q h0 (cellStep v i),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [hsum]

/-- Literal injection of the 49 chords: the fifteen tree links are zero. -/
def chordEmbed (u : Chord→ℂ) : FourierCell :=
  fun v i=>if h : (v,i)∉treeEdges then u ⟨(v,i),h⟩ else 0

theorem chordEmbed_tree (u : Chord→ℂ) : treeRead (chordEmbed u)=0 := by
  funext j
  unfold treeRead chordEmbed
  simp [treeEdge_mem j]

theorem chordRead_embed (u : Chord→ℂ) : chordRead (chordEmbed u)=u := by
  funext e
  rcases e with ⟨⟨v,i⟩,h⟩
  simp [chordRead,chordEmbed,h]

/-- The genuine stabilized stiffness-sixteen Hessian as a form on the
literal tree-zero 49 complex link coordinates of the cell. -/
def treeFixedHessian (z : FourierLink) (u : Chord→ℂ) : ℝ :=
  stabilizedHessian 2 z (aliasForward z (chordEmbed u))

theorem treeFixedHessian_floor {z : FourierLink} (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re)
    (u : Chord→ℂ) : (2449657403584/189749368072665:ℝ)*indexedEnergy u≤treeFixedHessian z u := by
  let x := chordEmbed u
  let X := aliasForward z x
  obtain ⟨η,hη,hm⟩ := exists_longitudinalMatched hz hRe X
  let Y := X-gaugeVariation z η
  let y := aliasInverse z Y
  have hX : X=Y+gaugeVariation z η := by unfold Y; abel
  have hH : treeFixedHessian z u=stabilizedHessian 2 z Y := by
    change stabilizedHessian 2 z X=_
    rw [hX,stabilizedHessian_gauge hz 2 Y η hη]
  have hy : x=y+cellGradient (fun i=>z i^2) (fun j=>scalarAliasInverse z η j.succ) := by
    have h := aliasInverse_forward hz x
    change aliasInverse z X=x at h
    rw [← h,hX,aliasInverse_add,aliasInverse_gaugeVariation z η hη]
  have htree : treeRead x=0 := chordEmbed_tree u
  have huE : cellEnergy x=indexedEnergy u := by
    rw [cellEnergy_partition,htree,indexedEnergy_zero,zero_add]
    exact congrArg indexedEnergy (chordRead_embed u)
  have hz2 (i : Axis) : ‖z i^2‖=1 := by rw [norm_pow,hz]; norm_num
  have hproj := cellTreeProjection_bound hz2 y (fun j=>scalarAliasInverse z η j.succ)
    (hy ▸ htree)
  rw [← hy,huE] at hproj
  have hE : cellEnergy y=cellEnergy Y := aliasInverse_energy hz Y
  rw [hE] at hproj
  have hbase := actualHessian_stiff16 hz hRe Y hm
  have hcw : 0<treeGramBound := by linarith [treeGramBound_gt_one]
  have hdiv : indexedEnergy u/treeGramBound≤cellEnergy Y := (div_le_iff₀ hcw).2 (by simpa [mul_comm] using hproj)
  rw [hH]
  have hrat : (2449657403584/189749368072665:ℝ)= (16/15:ℝ)/treeGramBound := by norm_num [treeGramBound]
  rw [hrat]
  have h := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ)≤16/15)
  exact (by convert h using 1; ring : (16/15:ℝ)/treeGramBound*indexedEnergy u≤(16/15:ℝ)*cellEnergy Y) |>.trans hbase

/-- The exact coefficient is strictly stronger than the rational
129/10000 target. -/
theorem treeFixedHessian_floor_simple {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (u : Chord→ℂ) :
    (129/10000:ℝ)*indexedEnergy u≤treeFixedHessian z u :=
  (mul_le_mul_of_nonneg_right (by norm_num) (indexedEnergy_nonneg u)).trans
    (treeFixedHessian_floor hz hRe u)

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
