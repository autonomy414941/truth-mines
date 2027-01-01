/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PeriodicFourier

/-!
# The actual nonflat tree-fixed periodic Hessian floor

The flat Hessian is identified with the native genuine active-path
49-chord symbol on every character fiber, including zero momentum.
Its proved floor and the physical perturbation estimate imply a
uniform positive Hessian on small nonflat interpolated backgrounds.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell
open TruthMines.Core.LinearAlgebra

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]

def TreeZero {A : Type*} [Zero A] (f : FineLink K→A) : Prop :=
  ∀ (c : Site4D K) (e : CellEdge),e∈treeEdges→f (c,e)=0

theorem modeCoeff_treeZero (f : FineLink K→ℂ) (h : TreeZero K f)
    (ψ : CellChar K) (e : CellEdge) (he : e∈treeEdges) :
    modeCoeff K f ψ e.1 e.2=0 := by
  unfold modeCoeff
  rw [show (fun c : Site4D K=>f (c,(e.1,e.2)))=0 by
    funext c; exact h c e he]
  simp

theorem modeCoeff_chordEmbed (f : FineLink K→ℂ) (h : TreeZero K f)
    (ψ : CellChar K) :
    chordEmbed (chordRead (modeCoeff K f ψ))=modeCoeff K f ψ := by
  funext v i
  unfold chordEmbed
  split
  · rfl
  · rename_i hh
    exact (modeCoeff_treeZero K f h ψ (v,i) (not_not.mp hh)).symm

theorem modeCoeff_energy_chord (f : FineLink K→ℂ) (h : TreeZero K f)
    (ψ : CellChar K) :
    cellEnergy (modeCoeff K f ψ)=indexedEnergy (chordRead (modeCoeff K f ψ)) := by
  have ht : treeRead (modeCoeff K f ψ)=0 := by
    funext i
    exact modeCoeff_treeZero K f h ψ (treeEdge i) (treeEdge_mem i)
  rw [cellEnergy_partition,ht,indexedEnergy_zero,zero_add]

/-- The complete true finite periodic scalar Hessian, rather than a
single-mode or a proxy quadratic form, has the same uniform floor. -/
theorem scalarFlatForm_floor (f : FineLink K→ℂ) (h : TreeZero K f) :
    (2449657403584/189749368072665:ℝ)*scalarFieldEnergy K f≤scalarFlatForm K f := by
  rw [scalarFieldEnergy_parseval,scalarFlatForm,scalarWilsonForm_parseval,
    scalarBlockingForm_parseval,← mul_add,← Finset.sum_add_distrib]
  rw [mul_left_comm,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ψ _
  rw [modeCoeff_energy_chord K f h ψ]
  have hh := genuineTreeFixedHessian_floor (modePhase_unit K ψ) (modePhase_re K ψ)
    (chordRead (modeCoeff K f ψ))
  unfold genuineTreeFixedHessian at hh
  rw [modeCoeff_chordEmbed K f h ψ] at hh
  exact hh

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

omit [DecidableEq J] [Nonempty J] in
theorem fieldEnergy_entries (X : FineLink K→Mat J) :
    fieldEnergy K X=∑ i : J,∑ j : J,scalarFieldEnergy K (fun e=>X e i j) := by
  unfold fieldEnergy cellRowEnergy physicalEnergy scalarFieldEnergy
  simp_rw [hsLength_sq,hsNormSq,Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ p : CellEdge×Site4D K,∑ q : J×J,‖X (p.2,p.1) q.1 q.2‖^2 := by
      simp [Fintype.sum_prod_type]
    _ = ∑ q : J×J,∑ p : CellEdge×Site4D K,‖X (p.2,p.1) q.1 q.2‖^2 :=
      Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

omit [Nonempty J] in
/-- Positive flat periodic stiffness in actual matrix Hilbert--Schmidt
coordinates, with all fifteen rooted-tree links in each cell zero. -/
theorem periodicFlatHessian_floor (X : FineLink K→Mat J)
    (hX : ∀ e,X e∈skewAdjoint (Mat J)) (hT : TreeZero K X) :
    (2449657403584/189749368072665:ℝ)*fieldEnergy K X≤periodicFlatHessian K X := by
  rw [fieldEnergy_entries,periodicFlatHessian_entries K X hX]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply scalarFlatForm_floor K
  intro c e he
  exact congrArg (fun M : Mat J=>M i j) (hT c e he)

/-- Nonzero-background coercivity for the very same ordered Wilson and
coarse blocking action, at every finite periodic volume. -/
theorem periodicHessian_floor (U : FineLink K→unitary (Mat J))
    (X : FineLink K→Mat J) (T : CoarseLink K→Mat J) (ε : ℝ)
    (he : 0≤ε) (hU : ∀ e,‖(U e:Mat J)-1‖≤ε/2) (hT : ∀ e,‖T e-1‖≤ε)
    (hX : ∀ e,X e∈skewAdjoint (Mat J)) (hTree : TreeZero K X) :
    ((2449657403584/189749368072665:ℝ)-2148*ε)*fieldEnergy K X≤
      periodicHessian K U X T := by
  have hflat := periodicFlatHessian_floor K X hX hTree
  have hdiff := (abs_le.mp (periodicHessian_difference K U X T ε he hU hT)).1
  linear_combination hflat+hdiff

/-- The actual small-amplitude dyadic background has a lower bound of
one half of the exact flat constant. No volume factor or unstabilized
Wilson-gap claim is used. -/
theorem interpolatedHessian_floor (A : CoarseLink K→Mat J)
    (hA : ∀ e,A e∈skewAdjoint (Mat J)) (X : FineLink K→Mat J)
    (hX : ∀ e,X e∈skewAdjoint (Mat J)) (hTree : TreeZero K X)
    (ε : ℝ) (he : 0≤ε) (h : ∀ e,‖A e‖≤ε)
    (hsmall : ε≤(2449657403584/189749368072665:ℝ)/4296) :
    ((2449657403584/189749368072665:ℝ)/2)*fieldEnergy K X≤
      periodicHessian K (backgroundUnitary K A hA) X (fun e=>exp (A e)) := by
  have hh := periodicHessian_floor K (backgroundUnitary K A hA) X (fun e=>exp (A e)) ε he
    (backgroundUnitary_chord K A hA ε h)
    (fun e=>(norm_exp_skew_sub_one _ (hA e)).trans (h e)) hX hTree
  apply (mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg K X)).trans hh
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
