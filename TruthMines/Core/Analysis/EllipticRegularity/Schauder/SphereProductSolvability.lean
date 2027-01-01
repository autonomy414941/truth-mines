/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductPolynomialApprox
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductFiniteSolve
public import TruthMines.Core.OperatorTheory.Fredholm.Atkinson
import TruthMines.Core.Analysis.HolderSpaces.CompactSupportJets
import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonalOperator
import TruthMines.Core.Analysis.HolderSpaces.PeriodicCompactInclusion

/-! # Solvability and Fredholm alternative on the full sphere product

Bounded polynomial approximation, finite-dimensional exact solutions,
the maximum principle and compactness of supported Hölder jets give
surjectivity at positive shift. The strict lower-order inclusion is
compact; Atkinson's theorem therefore yields all real shifts of index
zero on the actual nonzonal Hölder spaces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.OperatorTheory.Fredholm

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "P" => AngularAmbient i j
local notation "S" => sphereProduct (i:=i) (j:=j) k

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

theorem exists_subseq_sphereJets (hα : 0<α) (hα₁ : α≤1)
    (u : ℕ→SphereProductHolder χ m α) (C : ℝ≥0)
    (hC : ∀ n,‖u n‖≤(C:ℝ)) :
    ∃ (v : SphereProductHolder χ m α) (φ : ℕ→ℕ),StrictMono φ ∧ ‖v‖≤(C:ℝ) ∧
      ∀ j : Fin (m+1),Tendsto (fun n=>(u (φ n)).val.val.1 j) atTop (𝓝 (v.val.val.1 j)) := by
  have hs (n : ℕ) (z : P) (hz : z∉tsupport χ.toFun) : (u n).val z=0 := by
    rw [radial_formula (u n) z,χ.zero_off hz,zero_mul]
  obtain ⟨v,φ,hφ,hv,hjet⟩ :=
    exists_subseq_compactSupportJets hα hα₁ (fun n=>(u n).val) C hC (tsupport χ.toFun) χ.compact hs
  have hrad : v∈χ.holderSubmodule m α := by
    intro z
    have h₁ := BoundedHolder.tendsto_eval_from_zeroJet (hjet 0) z
    have h₂ := (BoundedHolder.tendsto_eval_from_zeroJet (hjet 0) (sphereRadialProjection k z)).const_mul (χ.toFun z)
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n=>
      (radial_formula (u (φ n)) z).symm))
  exact ⟨⟨v,hrad⟩,φ,hφ,hv,hjet⟩

/-- Compactness converts any uniformly Hölder-bounded sequence of
exact solutions with pointwise convergent data into an exact solution. -/
theorem exists_solution_of_bounded_approximation (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (ν : ℝ) (f : SphereProductHolder χ m α)
    (u : ℕ→SphereProductHolder χ (m+2) α) (C : ℝ≥0) (hC : ∀ n,‖u n‖≤(C:ℝ))
    (hf : ∀ z : S,Tendsto (fun n=>(laplaceCLM hk hα₁ χ ν (u n)).val z.val) atTop (𝓝 (f.val z.val))) :
    ∃ v : SphereProductHolder χ (m+2) α,laplaceCLM hk hα₁ χ ν v=f := by
  obtain ⟨v,φ,hφ,hv,hjet⟩ := exists_subseq_sphereJets hα hα₁ u C hC
  refine ⟨v,restrict_injective hk ?_⟩
  funext z
  change (laplaceCLM hk hα₁ χ ν v).val z.val=f.val z.val
  have ht := ambientAngular_tendsto_jets k ν hjet z.val
  rw [← laplaceCLM_at_sphere χ hk hα₁ ν v z.property] at ht
  exact tendsto_nhds_unique ht ((hf z).comp hφ.tendsto_atTop |>.congr' (Eventually.of_forall fun n=>
    laplaceCLM_at_sphere χ hk hα₁ ν (u (φ n)) z.property))

/-- Surjectivity at every strictly positive shift on the full compact
round sphere product. -/
theorem positiveShift_surjective (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) {ν : ℝ} (hν : 0<ν) :
    Surjective (laplaceCLM (m:=m) hk hα₁.le χ ν) := by
  intro f
  obtain ⟨v,D,hD,hv,hbound,hlim⟩ := exists_boundedPowerApproximation hk hα hα₁.le χ f
  choose u hu using fun n=>positiveShift_solve_powerSpace hα hα₁ hk χ (n+1) hν (v n) (hv n)
  obtain ⟨A,hA,hA'⟩ := exists_positiveShift_coercive m α hα hα₁ hk χ hν
  refine exists_solution_of_bounded_approximation hk hα hα₁.le ν f u (A*D).toNNReal ?_ ?_
  · intro n
    rw [Real.coe_toNNReal _ (mul_nonneg hA.le hD)]
    have hh := hA' (u n)
    rw [hu n] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hbound n) hA.le)
  · intro z
    simpa only [hu] using hlim z

/-- The genuine bounded linear isomorphism at positive shift. -/
def positiveShiftEquiv (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) {ν : ℝ} (hν : 0<ν) :
    SphereProductHolder χ (m+2) α ≃L[ℝ] SphereProductHolder χ m α :=
  ContinuousLinearEquiv.ofBijective (laplaceCLM hk hα₁.le χ ν)
    (LinearMap.ker_eq_bot.mpr (positiveShift_injective hα hα₁ hk χ hν))
    (LinearMap.range_eq_top.mpr (positiveShift_surjective hk hα hα₁ χ hν))

theorem positiveShiftEquiv_apply (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) {ν : ℝ} (hν : 0<ν)
    (u : SphereProductHolder χ (m+2) α) :
    positiveShiftEquiv hk hα hα₁ χ hν u=laplaceCLM hk hα₁.le χ ν u := rfl

variable {n : ℕ}

/-- The actual inclusion at lower Hölder order, preserving sphere values. -/
def lowerCLM (χ : SphereProductCutoff i j k) (hn : m≤n) (hα : α≤1) :
    SphereProductHolder χ n α →L[ℝ] SphereProductHolder χ m α :=
  ((BoundedHolder.lowerCLM hn hα).comp (χ.holderSubmodule n α).subtypeL).codRestrict _
    (fun u z=>by simp only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
      BoundedHolder.lowerCLM_apply]; exact radial_formula u z)

theorem lowerCLM_apply (χ : SphereProductCutoff i j k) (hn : m≤n) (hα : α≤1)
    (u : SphereProductHolder χ n α) (z : P) : (lowerCLM χ hn hα u).val z=u.val z :=
  BoundedHolder.lowerCLM_apply _ _ _ _

/-- One-order loss is compact in the genuine big Hölder norm. -/
theorem isCompactOperator_lower_succ (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) :
    IsCompactOperator (lowerCLM χ (Nat.le_succ m) hα₁.le) := by
  let L := lowerCLM χ (Nat.le_succ m) hα₁.le
  change IsCompactOperator L.toLinearMap
  apply (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap (r:=1) one_pos).2
  refine ⟨L '' Metric.closedBall 0 1,IsSeqCompact.isCompact ?_,subset_rfl⟩
  intro x hx
  choose u hu he using hx
  have hb (l : ℕ) : ‖u l‖≤(1:ℝ) := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu l
  obtain ⟨v,φ,hφ,hv,hj⟩ := exists_subseq_sphereJets hα hα₁.le u 1
    (by simpa only [NNReal.coe_one] using hb)
  have hv' : ‖v‖≤(1:ℝ) := by simpa only [NNReal.coe_one] using hv
  refine ⟨L v,⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv',rfl⟩,φ,hφ,?_⟩
  let d (l : ℕ) : BoundedHolder P ℝ (m+1) α := (u (φ l)).val-v.val
  have hd (l : ℕ) : ‖d l‖≤((2:ℝ≥0):ℝ) := by
    change ‖(u (φ l)).val-v.val‖≤_
    apply (_root_.norm_sub_le _ _).trans
    calc
      _ ≤ (1:ℝ)+1 := add_le_add (show ‖(u (φ l)).val‖≤1 from hb _) (show ‖v.val‖≤1 from hv')
      _ = ((2:ℝ≥0):ℝ) := by norm_num
  have hdj (j : Fin (m+1)) : Tendsto (fun l=>(d l).val.1 j.castSucc) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 (hj j.castSucc) ε hε
    refine ⟨N,fun l hl=>?_⟩
    have hh := hN l hl
    change dist ((u (φ l)).val.val.1 j.castSucc-v.val.val.1 j.castSucc) 0<ε
    rw [BoundedContinuousFunction.dist_eq_iSup]
    rw [BoundedContinuousFunction.dist_eq_iSup] at hh
    simp only [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.coe_zero,Pi.zero_apply]
    simpa only [dist_eq_norm,sub_zero] using hh
  have ht := lowerHolder_tendsto_zero hα₁ d 2 hd hdj
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hn := continuous_norm.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,norm_zero] at hn
  have heq (l : ℕ) : ‖x (φ l)-L v‖=‖(d l).lowerHolder (Nat.le_succ m) hα₁.le‖ := by
    rw [← he (φ l),← map_sub]
    rfl
  simpa only [Function.comp_apply,heq] using hn

theorem lowerCLM_comp (χ : SphereProductCutoff i j k) {l : ℕ}
    (hml : m≤l) (hln : l≤n) (hα : α≤1) :
    (lowerCLM χ hml hα).comp (lowerCLM χ hln hα)=lowerCLM χ (hml.trans hln) hα := by
  ext u z
  simp only [ContinuousLinearMap.comp_apply,lowerCLM_apply]

/-- Every strict order loss is compact. -/
theorem isCompactOperator_lower (hmn : m<n) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) :
    IsCompactOperator (lowerCLM χ hmn.le hα₁.le) := by
  rw [← lowerCLM_comp χ (Nat.le_succ m) (Nat.succ_le_of_lt hmn) hα₁.le]
  exact (isCompactOperator_lower_succ hα hα₁ χ).comp_clm _

theorem laplaceCLM_shift_difference (hk : 0<k) (hα : α≤1) (ν μ : ℝ)
    (χ : SphereProductCutoff i j k) :
    laplaceCLM (m:=m) hk hα χ ν = laplaceCLM hk hα χ μ +
      (μ-ν) • lowerCLM χ (by omega : m≤m+2) hα := by
  apply ContinuousLinearMap.ext
  intro u
  apply restrict_injective hk
  funext z
  change (laplaceCLM hk hα χ ν u).val z.val =
    (laplaceCLM hk hα χ μ u).val z.val+(μ-ν)*(lowerCLM χ _ hα u).val z.val
  rw [laplaceCLM_at_sphere χ hk hα ν u z.property,laplaceCLM_at_sphere χ hk hα μ u z.property,
    lowerCLM_apply]
  unfold ambientAngular
  ring

/-- Every real constant shift is Fredholm of index zero on the full
actual sphere Hölder spaces. -/
theorem sphereProduct_fredholm_index_zero (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) (ν : ℝ) :
    (laplaceCLM (m:=m) hk hα₁.le χ ν).IsFredholm ∧
      (laplaceCLM (m:=m) hk hα₁.le χ ν).index=0 := by
  let A := laplaceCLM (m:=m) hk hα₁.le χ 1
  let K := (1-ν) • lowerCLM χ (by omega : m≤m+2) hα₁.le
  have hA : A.IsFredholm := (positiveShiftEquiv (m:=m) hk hα hα₁ χ zero_lt_one).isFredholm
  have hi : A.index=0 := (positiveShiftEquiv (m:=m) hk hα hα₁ χ zero_lt_one).index_eq_zero
  have hK : IsCompactOperator K := by
    change IsCompactOperator ((1-ν) • (⇑(lowerCLM χ (by omega : m≤m+2) hα₁.le)))
    exact (isCompactOperator_lower (m:=m) (n:=m+2) (by omega) hα hα₁ χ).smul (1-ν)
  rw [laplaceCLM_shift_difference hk hα₁.le ν 1 χ]
  exact ⟨isFredholm_add_compact hA hK,(index_add_compact hA hK).trans hi⟩

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
