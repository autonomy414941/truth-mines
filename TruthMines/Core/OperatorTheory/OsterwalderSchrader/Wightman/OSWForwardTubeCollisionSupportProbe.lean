import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCollisionTaylorProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWSmoothCutoffForCovarianceProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardTubeCollisionTaylor OSWCompactCutoff

namespace OSWForwardTubeCollisionSupport

def collapseSlot {n : ℕ} (X : Tuples n) (i j : Fin n) : Tuples n := Function.update X i (X j)

theorem collapseSlot_collides {n : ℕ} (X : Tuples n) {i j : Fin n} (hij : i≠j) :
    ∃ l m : Fin n,l≠m ∧ collapseSlot X i j l=collapseSlot X i j m := by
  refine ⟨i,j,hij,?_⟩
  simp [collapseSlot,Function.update_of_ne hij.symm]

theorem norm_sub_collapse_le {n : ℕ} (X : Tuples n) (i j : Fin n) :
    ‖X-collapseSlot X i j‖≤‖X j-X i‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro l
  by_cases hl : l=i
  · subst l
    rw [Pi.sub_apply,collapseSlot,Function.update_self,norm_sub_rev]
  · simpa only [Pi.sub_apply,collapseSlot,Function.update_of_ne hl,sub_self,norm_zero] using norm_nonneg (X j-X i)

def pairGap {n : ℕ} (i j : Fin n) : Tuples n→L[ℝ]Euclidean4 :=
  (ContinuousLinearMap.proj j : Tuples n→L[ℝ]Euclidean4)-(ContinuousLinearMap.proj i : Tuples n→L[ℝ]Euclidean4)

@[simp] theorem pairGap_apply {n : ℕ} (i j : Fin n) (X : Tuples n) :
    pairGap i j X=X j-X i := rfl

theorem norm_pairGap_le {n : ℕ} (i j : Fin n) : ‖pairGap i j‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  change ‖X j-X i‖ ≤ 2*‖X‖
  exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm X i,norm_le_pi_norm X j])

theorem collisionFlat_of_mul {n : ℕ} {q f : Test n} (hf : CollisionFlat f)
    {g : Tuples n→ℂ} (hg : ContDiff ℝ ∞ g) (hq : ∀ X,q X=g X*f X) :
    CollisionFlat q := by
  intro X hX
  obtain ⟨h₀,hDer⟩ := hf X hX
  refine ⟨by rw [hq,h₀,mul_zero],fun l=>norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  have e : (q : Tuples n→ℂ)=(fun X=>g X*f X) := funext hq
  rw [e]
  have hB := norm_iteratedFDeriv_mul_le (f:=g) (g:=(f:Tuples n→ℂ))
    hg f.smooth' X (n:=l) (mod_cast (le_top : (l : ℕ∞) ≤ ⊤))
  refine hB.trans (le_of_eq (Finset.sum_eq_zero fun a _=>?_))
  rw [hDer,norm_zero,mul_zero]

private theorem gapMask_temp {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ) :
    (fun X=>a ((s • pairGap i j) X)).HasTemperateGrowth :=
  a.hasTemperateGrowth.comp ((s • pairGap i j).hasTemperateGrowth)

def maskedPart {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (f : Test n) : Test n :=
  SchwartzMap.smulLeftCLM ℂ (fun X=>a ((s • pairGap i j) X)) f

@[simp] theorem maskedPart_apply {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (f : Test n) (X : Tuples n) :
    maskedPart a i j s f X=a (s • (X j-X i))*f X := by
  rw [maskedPart,SchwartzMap.smulLeftCLM_apply_apply (gapMask_temp a i j s)]
  rfl

def removePair {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (f : Test n) : Test n := f-maskedPart a i j s f

theorem removePair_apply {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (f : Test n) (X : Tuples n) :
    removePair a i j s f X=(1-a (s • (X j-X i)))*f X := by
  simp [removePair,sub_mul]

theorem removePair_collisionFlat {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (f : Test n) (hf : CollisionFlat f) : CollisionFlat (removePair a i j s f) := by
  refine collisionFlat_of_mul hf
    (g:=fun X=>1-a ((s • pairGap i j) X)) (contDiff_const.sub (a.smooth'.comp (s • pairGap i j).contDiff)) ?_
  simpa only [ContinuousLinearMap.smul_apply,pairGap_apply] using removePair_apply a i j s f

theorem removePair_support {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (f : Test n) :
    tsupport (removePair a i j s f : Tuples n→ℂ)⊆tsupport (f : Tuples n→ℂ) := by
  apply closure_mono
  intro X hX
  simp only [Function.mem_support,removePair_apply] at hX ⊢
  exact right_ne_zero_of_mul hX

theorem removePair_separates {n : ℕ} (a : 𝓢(Euclidean4,ℂ))
    (ha : EqOn (a:Euclidean4→ℂ) (fun _=>1) (Metric.closedBall 0 1))
    (i j : Fin n) (s : ℝ) (f : Test n) :
    tsupport (removePair a i j s f : Tuples n→ℂ)⊆{X | X i≠X j} := by
  let U : Set (Tuples n) := (s • pairGap i j) ⁻¹' Metric.ball 0 1
  have hU : IsOpen U := (s • pairGap i j).continuous.isOpen_preimage _ Metric.isOpen_ball
  have hS : tsupport (removePair a i j s f : Tuples n→ℂ)⊆Uᶜ := by
    apply closure_minimal _ hU.isClosed_compl
    intro X hX
    intro hx
    have hx' : s • (X j-X i)∈Metric.ball 0 1 := by
      simpa only [U,Set.mem_preimage,smul_apply,pairGap_apply] using hx
    have he : a (s • (X j-X i))=1 := ha (Metric.ball_subset_closedBall hx')
    exact hX (by rw [removePair_apply,he,sub_self,zero_mul])
  intro X hx hEq
  exact hS hx (by simp [U,hEq,Metric.mem_ball,norm_zero])

theorem gapMask_support {n : ℕ} (a : 𝓢(Euclidean4,ℂ))
    (hA : tsupport (a:Euclidean4→ℂ)⊆Metric.closedBall 0 2) (i j : Fin n) (s : ℝ) :
    tsupport (fun X=>a ((s • pairGap i j) X))⊆(s • pairGap i j)⁻¹' Metric.closedBall 0 2 := by
  apply closure_minimal _ (Metric.isClosed_closedBall.preimage (s • pairGap i j).continuous)
  intro X hX
  apply hA
  exact subset_tsupport _ hX

theorem gapMask_iterated_bound {n : ℕ} (a : 𝓢(Euclidean4,ℂ)) (i j : Fin n) (s : ℝ)
    (hs : 0≤s) (l : ℕ) (X : Tuples n) :
    ‖iteratedFDeriv ℝ l (fun X=>a ((s • pairGap i j) X)) X‖≤
      SchwartzMap.seminorm ℂ 0 l a*(2*s)^l := by
  let g := s • pairGap i j
  have h := g.iteratedFDeriv_comp_right (f:=(a:Euclidean4→ℂ)) a.smooth' X (i:=l)
    (mod_cast (le_top : (l : ℕ∞) ≤ ⊤))
  rw [show (fun X=>a ((s • pairGap i j) X))=(a:Euclidean4→ℂ) ∘ g by rfl,h]
  have hComp := (iteratedFDeriv ℝ l (a:Euclidean4→ℂ) (g X)).norm_compContinuousLinearMap_le (fun _=>g)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hComp
  refine hComp.trans (mul_le_mul ?_ ?_ (by positivity) (apply_nonneg _ _))
  · simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℂ 0 l a (g X)
  · apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_pairGap_le i j) hs

theorem gapMask_eventually_zero {n : ℕ} (a : 𝓢(Euclidean4,ℂ))
    (hA : tsupport (a:Euclidean4→ℂ)⊆Metric.closedBall 0 2)
    {i j : Fin n} {X : Tuples n} (hX : X i≠X j) :
    ∀ᶠ s : ℝ in atTop,a (s • (X j-X i))=0 := by
  have hd : 0<‖X j-X i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hX.symm)
  filter_upwards [eventually_gt_atTop ((2:ℝ)/‖X j-X i‖)] with s hs
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have H := hA hx
  have hp : 0<s := (by positivity : 0<(2:ℝ)/‖X j-X i‖).trans hs
  have hM := (div_lt_iff₀ hd).mp hs
  exact (not_lt_of_ge (by simpa only [Metric.mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hp] using H)) hM

#print axioms removePair_collisionFlat
#print axioms gapMask_iterated_bound
end OSWForwardTubeCollisionSupport
