/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.TorusCurvaturePullback5
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open Filter Finset Function Set Matrix MeasureTheory
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace IKFive

lemma continuous_torusPull13_5
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContinuousOn (fun z=>F z i j k l) S.collarDomain5)
    {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    Continuous (fun θ : ℝ×ℝ=>torusPull13_5 θ.1 θ.2 F x i j k l) := by
  let Φ := fun θ : ℝ×ℝ=>rotT2_5 θ.1 θ.2 x
  have hΦ : Continuous Φ :=
    contDiff_rotT2_5.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hm : MapsTo Φ univ S.collarDomain5 := by
    intro θ _
    change proj4 (rotT2_5 θ.1 θ.2 x)∈S.U_shell
    unfold rotT2_5
    rw [proj4_embed4_5]
    exact S.rot_invariant_shell _ _ hx
  have ht (p q r s : Fin 5) : Continuous (fun θ=>F (Φ θ) p q r s) := by
    rw [←continuousOn_univ]
    exact (hF p q r s).comp hΦ.continuousOn hm
  have hJ (p q : Fin 5) : Continuous (fun θ : ℝ×ℝ=>rotT2Matrix5 θ.1 θ.2 p q) :=
    (contDiff_rotT2Matrix5_entry p q).continuous
  unfold torusPull13_5
  apply continuous_finsetSum
  intro p _
  apply continuous_finsetSum
  intro q _
  apply continuous_finsetSum
  intro r _
  apply continuous_finsetSum
  intro s _
  exact ((((ht p q r s).mul (hJ p i)).mul (hJ q j)).mul (hJ r k)).mul (hJ s l)

lemma lieDeriv13_smooth5
    {U : Set Vec5} (hU : IsOpen U) {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>F z i j k l) U)
    {Z : VecField5} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U) (i j k l : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>lieDeriv13_5 Z F z i j k l) U := by
  have hZ' := smoothComponent5 hZ
  unfold lieDeriv13_5
  exact ((((ContDiffOn.sum fun m _=>(hZ' m).mul (contDiffOn_pderiv5_of_isOpen hU (hF i j k l) m)).sub
    (ContDiffOn.sum fun m _=>(hF m j k l).mul (contDiffOn_pderiv5_of_isOpen hU (hZ' i) m))).add
    (ContDiffOn.sum fun m _=>(hF i m k l).mul (contDiffOn_pderiv5_of_isOpen hU (hZ' m) j))).add
    (ContDiffOn.sum fun m _=>(hF i j m l).mul (contDiffOn_pderiv5_of_isOpen hU (hZ' m) k))).add
    (ContDiffOn.sum fun m _=>(hF i j k m).mul (contDiffOn_pderiv5_of_isOpen hU (hZ' m) l))

/-- A genuine once continuously differentiable tensor suffices for
the continuity of its torus Lie derivative. -/
lemma lieDeriv13_continuous5
    {U : Set Vec5} (hU : IsOpen U) {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) U)
    {Z : VecField5} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U) (i j k l : Fin 5) :
    ContinuousOn (fun z=>lieDeriv13_5 Z F z i j k l) U := by
  have hZ' := smoothComponent5 hZ
  have hp (a b c d μ : Fin 5) : ContinuousOn (pderiv5 μ (fun z=>F z a b c d)) U := by
    have hd : ContDiffOn ℝ (0 : ℕ∞) (fderiv ℝ (fun z=>F z a b c d)) U :=
      (hF a b c d).fderiv_of_isOpen hU (by simp)
    exact (hd.clm_apply contDiffOn_const).continuousOn
  unfold lieDeriv13_5
  exact ((((continuousOn_finsetSum _ fun m _=>(hZ' m).continuousOn.mul (hp i j k l m)).sub
    (continuousOn_finsetSum _ fun m _=>(hF m j k l).continuousOn.mul (contDiffOn_pderiv5_of_isOpen hU (hZ' i) m).continuousOn)).add
    (continuousOn_finsetSum _ fun m _=>(hF i m k l).continuousOn.mul (contDiffOn_pderiv5_of_isOpen hU (hZ' m) j).continuousOn)).add
    (continuousOn_finsetSum _ fun m _=>(hF i j m l).continuousOn.mul (contDiffOn_pderiv5_of_isOpen hU (hZ' m) k).continuousOn)).add
    (continuousOn_finsetSum _ fun m _=>(hF i j k m).continuousOn.mul (contDiffOn_pderiv5_of_isOpen hU (hZ' m) l).continuousOn)

lemma torusPull13_partial_left
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    (c d : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    HasDerivAt (fun z=>torusPull13_5 z d F x i j k l)
      (torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 1 0) F) x i j k l) c := by
  have h := hasDerivAt_torusPull13_5_shift hF 1 0 c d hx i j k l
  have hs : HasDerivAt (fun t : ℝ => t-c) 1 c := (hasDerivAt_id' (x:=c)).sub_const c
  have h' := h.comp_of_eq c hs (by simp)
  convert h' using 1
  · ext t
    change _=torusPull13_5 (1*(t-c)+c) (0*(t-c)+d) F x i j k l
    rw [show 1*(t-c)+c=t by ring,zero_mul,zero_add]
  · ring

lemma torusPull13_partial_right
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    (c d : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    HasDerivAt (fun z=>torusPull13_5 c z F x i j k l)
      (torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 0 1) F) x i j k l) d := by
  have h := hasDerivAt_torusPull13_5_shift hF 0 1 c d hx i j k l
  have hs : HasDerivAt (fun t : ℝ => t-d) 1 d := (hasDerivAt_id' (x:=d)).sub_const d
  have h' := h.comp_of_eq d hs (by simp)
  convert h' using 1
  · ext t
    change _=torusPull13_5 (0*(t-d)+c) (1*(t-d)+d) F x i j k l
    rw [show 1*(t-d)+d=t by ring,zero_mul,zero_add]
  · ring

lemma box_integral_swap5 {f : ℝ→ℝ→ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),f a b)=
      ∫ b in (0:ℝ)..(2*Real.pi),∫ a in (0:ℝ)..(2*Real.pi),f a b := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact integral_integral_swap hi

lemma torusPull13_axis_means_zero
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    UnadaptedReslicing.boxAverage (fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 1 0) F) x i j k l)=0 ∧
    UnadaptedReslicing.boxAverage (fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 0 1) F) x i j k l)=0 := by
  let f := fun c d=>torusPull13_5 c d F x i j k l
  let f₁ := fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 1 0) F) x i j k l
  let f₂ := fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 0 1) F) x i j k l
  have hc₁ : Continuous (Function.uncurry f₁) :=
    continuous_torusPull13_5 (fun p q r s=>(lieDeriv13_continuous5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 1 0).contDiffOn p q r s)) hx i j k l
  have hc₂ : Continuous (Function.uncurry f₂) :=
    continuous_torusPull13_5 (fun p q r s=>(lieDeriv13_continuous5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 0 1).contDiffOn p q r s)) hx i j k l
  have hz₁ (d : ℝ) : (∫ c in (0:ℝ)..(2*Real.pi), f₁ c d)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun c _=>torusPull13_partial_left hF c d hx i j k l)
      ((hc₁.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    change f (2*Real.pi) d-f 0 d=0
    rw [show f (2*Real.pi) d=f 0 d from by simpa only [zero_add] using torusPull13_5_periodic_left F 0 d x i j k l]
    ring
  have hz₂ (c : ℝ) : (∫ d in (0:ℝ)..(2*Real.pi), f₂ c d)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun d _=>torusPull13_partial_right hF c d hx i j k l)
      ((hc₂.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    change f c (2*Real.pi)-f c 0=0
    rw [show f c (2*Real.pi)=f c 0 from by simpa only [zero_add] using torusPull13_5_periodic_right F c 0 x i j k l]
    ring
  change UnadaptedReslicing.boxAverage f₁=0 ∧ UnadaptedReslicing.boxAverage f₂=0
  unfold UnadaptedReslicing.boxAverage
  rw [box_integral_swap5 hc₁]
  simp_rw [hz₁,hz₂]
  simp

lemma lieDeriv13_torus_linear5 (F : Tensor13Field5) (a b : ℝ) (x : Vec5) (i j k l : Fin 5) :
    lieDeriv13_5 (torusLinGen5 a b) F x i j k l=
      a*lieDeriv13_5 (torusLinGen5 1 0) F x i j k l+
      b*lieDeriv13_5 (torusLinGen5 0 1) F x i j k l := by
  have hv (m : Fin 5) : torusLinGen5 a b x m=
      a*torusLinGen5 1 0 x m+b*torusLinGen5 0 1 x m := by
    simp [torusLinGen5,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hd (m n : Fin 5) : pderiv5 n (fun z=>torusLinGen5 a b z m) x=
      a*pderiv5 n (fun z=>torusLinGen5 1 0 z m) x+
      b*pderiv5 n (fun z=>torusLinGen5 0 1 z m) x := by
    have h₁ := congr_fun (congr_fun (pderiv5_torusLinComb_eq a b x) m) n
    have h₂ := congr_fun (congr_fun (pderiv5_torusLinComb_eq 1 0 x) m) n
    have h₃ := congr_fun (congr_fun (pderiv5_torusLinComb_eq 0 1 x) m) n
    change pderiv5 n (fun z=>torusLinGen5 a b z m) x=_ at h₁
    change pderiv5 n (fun z=>torusLinGen5 1 0 z m) x=_ at h₂
    change pderiv5 n (fun z=>torusLinGen5 0 1 z m) x=_ at h₃
    rw [h₁,h₂,h₃]
    fin_cases m <;> fin_cases n <;> simp
  unfold lieDeriv13_5
  simp_rw [hv,hd]
  simp only [Fin.sum_univ_five]
  ring

lemma torusPull13_lie_linear5 (F : Tensor13Field5) (a b c d : ℝ) (x : Vec5) (i j k l : Fin 5) :
    torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 a b) F) x i j k l=
      a*torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 1 0) F) x i j k l+
      b*torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 0 1) F) x i j k l := by
  unfold torusPull13_5
  simp_rw [lieDeriv13_torus_linear5 F a b,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;>
    refine Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>
      Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun s _=>?_
  all_goals ring

lemma boxAverage_linear5 {f g : ℝ→ℝ→ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (a b : ℝ) :
    UnadaptedReslicing.boxAverage (fun c d=>a*f c d+b*g c d)=
      a*UnadaptedReslicing.boxAverage f+b*UnadaptedReslicing.boxAverage g := by
  unfold UnadaptedReslicing.boxAverage
  have hInner (c : ℝ) :
      (∫ d in (0:ℝ)..(2*Real.pi),a*f c d+b*g c d)=
        a*(∫ d in (0:ℝ)..(2*Real.pi),f c d)+b*(∫ d in (0:ℝ)..(2*Real.pi),g c d) := by
    have hfc : Continuous (fun d=>a*f c d) := continuous_const.mul (hf.comp (continuous_const.prodMk continuous_id))
    have hgc : Continuous (fun d=>b*g c d) := continuous_const.mul (hg.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [hInner]
  have ha := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hf 0 (2*Real.pi)
  have hb := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hg 0 (2*Real.pi)
  have hfa : Continuous (fun c=>a*(∫ d in (0:ℝ)..(2*Real.pi),f c d)) := continuous_const.mul ha
  have hga : Continuous (fun c=>b*(∫ d in (0:ℝ)..(2*Real.pi),g c d)) := continuous_const.mul hb
  rw [intervalIntegral.integral_add (hfa.intervalIntegrable _ _) (hga.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

/-- Zero-mode vanishing is now for the actual arbitrary torus
generator, not merely for a coordinate scalar or one axial action. -/
theorem boxAverage_torusPull_lieDeriv13_zero
    {S : CompactT2HorizonShell3} {F : Tensor13Field5}
    (hF : ∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    UnadaptedReslicing.boxAverage (fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 a b) F) x i j k l)=0 := by
  let f := fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 1 0) F) x i j k l
  let g := fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 0 1) F) x i j k l
  have hf : Continuous (Function.uncurry f) :=
    continuous_torusPull13_5 (fun p q r s=>(lieDeriv13_continuous5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 1 0).contDiffOn p q r s)) hx i j k l
  have hg : Continuous (Function.uncurry g) :=
    continuous_torusPull13_5 (fun p q r s=>(lieDeriv13_continuous5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 0 1).contDiffOn p q r s)) hx i j k l
  have hz := torusPull13_axis_means_zero hF hx i j k l
  rw [show (fun c d=>torusPull13_5 c d (lieDeriv13_5 (torusLinGen5 a b) F) x i j k l)=
    (fun c d=>a*f c d+b*g c d) from funext fun c=>funext fun d=>torusPull13_lie_linear5 F a b c d x i j k l,
    boxAverage_linear5 hf hg,show UnadaptedReslicing.boxAverage f=0 from hz.1,
    show UnadaptedReslicing.boxAverage g=0 from hz.2]
  ring


end IKFive
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
