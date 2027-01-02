/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSuperharmonicL1Limit
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Weak passage from a common scalar-gradient limit

The approximating superharmonic field need not converge in value.
If its first derivatives differ negligibly in local (L^1) from a
scalar reference field converging locally in value, compact Green
tests have the same limit. In the constant-limit case genuine
cutoffs force the nonnegative Laplacian source mass to vanish on
each interior compact set. All eventual local hypotheses are explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private structure CompactGreenData (q φ : Plane→ℝ) : Prop where
  lap_integrable : Integrable (fun x=>Laplacian.laplacian q x*φ x) volume
  partial_integrable : ∀ i : Fin 2,
    Integrable (fun x=>partialDeriv i q x*partialDeriv i φ x) volume
  second : (∫ x,q x*Laplacian.laplacian φ x)=∫ x,Laplacian.laplacian q x*φ x
  first : (∫ x,q x*Laplacian.laplacian φ x)=
    -(∑ i : Fin 2,∫ x,partialDeriv i q x*partialDeriv i φ x)

private theorem compact_green_open {U : Set Plane} (hU : IsOpen U)
    {q φ : Plane→ℝ} (hq : ∀ x∈U,ContDiffAt ℝ ∞ q x)
    (hφ : IsSmoothTestOn U φ) : CompactGreenData q φ := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  obtain ⟨Q,hQ,_,hE⟩ := exists_compact_smooth_extension hK hU hφ.2.2 hq
  have φ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have EqV (x : Plane) (hx : x∈K) : Q x=q x := (hE x hx).eq_of_nhds
  have EqL (x : Plane) (hx : x∈K) : Laplacian.laplacian Q x=Laplacian.laplacian q x :=
    (InnerProductSpace.laplacian_congr_nhds (hE x hx)).eq_of_nhds
  have EqD (i : Fin 2) (x : Plane) (hx : x∈K) : partialDeriv i Q x=partialDeriv i q x := by
    have H := ((hE x hx).fderiv (𝕜:=ℝ)).eq_of_nhds
    unfold partialDeriv
    rw [H]
  have eV (x : Plane) : q x*Laplacian.laplacian φ x=Q x*Laplacian.laplacian φ x := by
    by_cases hx : x∈K
    · rw [EqV x hx]
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h=>hx (weakSchauder_laplacian_tsupport_subset φ h)),mul_zero,mul_zero]
  have eL (x : Plane) : Laplacian.laplacian q x*φ x=Laplacian.laplacian Q x*φ x := by
    by_cases hx : x∈K
    · rw [EqL x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  have eD (i : Fin 2) (x : Plane) :
      partialDeriv i q x*partialDeriv i φ x=partialDeriv i Q x*partialDeriv i φ x := by
    by_cases hx : x∈K
    · rw [EqD i x hx]
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h=>hx (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ i h)),
        mul_zero,mul_zero]
  have hLc : Continuous (fun x=>Laplacian.laplacian Q x*φ x) :=
    (weakSchauder_laplacian_continuous (hQ.of_le (by simp))).mul hφ.continuous
  have hQL : Integrable (fun x=>Laplacian.laplacian Q x*φ x) volume :=
    hLc.integrable_of_hasCompactSupport hφ.2.1.mul_left
  have hQD (i : Fin 2) :
      Integrable (fun x=>partialDeriv i Q x*partialDeriv i φ x) volume := by
    have hDc : Continuous (fun x=>partialDeriv i Q x*partialDeriv i φ x) :=
      (weakSchauder_partial_continuous (hQ.of_le (by simp)) i).mul (hφ.continuous_partialDeriv i)
    exact hDc.integrable_of_hasCompactSupport (hφ.hasCompactSupport_partialDeriv i).mul_left
  refine ⟨hQL.congr (Eventually.of_forall fun x=>(eL x).symm),
    fun i=>(hQD i).congr (Eventually.of_forall fun x=>(eD i x).symm),?_,?_⟩
  · rw [integral_congr_ae (Eventually.of_forall eV),integral_congr_ae (Eventually.of_forall eL)]
    exact weakSchauder_integral_green_second (hQ.of_le (by simp)) φ2 hφ.2.1
  · calc
      (∫ x,q x*Laplacian.laplacian φ x) = ∫ x,Q x*Laplacian.laplacian φ x :=
        integral_congr_ae (Eventually.of_forall eV)
      _ = -(∑ i : Fin 2,∫ x,partialDeriv i Q x*partialDeriv i φ x) :=
        weakSchauder_integral_green_first (hQ.of_le (by simp)) φ2 hφ.2.1
      _ = -(∑ i : Fin 2,∫ x,partialDeriv i q x*partialDeriv i φ x) :=
        congrArg Neg.neg (Finset.sum_congr rfl fun i _=>
          (integral_congr_ae (Eventually.of_forall (eD i))).symm)

private theorem eventually_compact_green {U : Set Plane} (hU : IsOpen U)
    (q : ℕ→Plane→ℝ)
    (hq : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      ∀ x∈K,ContDiffAt ℝ ∞ (q n) x ∧ Laplacian.laplacian (q n) x≤0)
    {φ : Plane→ℝ} (hφ : IsSmoothTestOn U φ) :
    ∀ᶠ n in atTop,CompactGreenData (q n) φ ∧
      ∀ x∈tsupport φ,Laplacian.laplacian (q n) x≤0 := by
  obtain ⟨O,hO,hKO,hOU,hOc⟩ :=
    exists_open_between_and_isCompact_closure hφ.2.1 hU hφ.2.2
  filter_upwards [hq (closure O) hOc hOU] with n hn
  have hφO : IsSmoothTestOn O φ := ⟨hφ.1,hφ.2.1,hKO⟩
  exact ⟨compact_green_open hO (fun x hx=>(hn x (subset_closure hx)).1) hφO,
    fun x hx=>(hn x (subset_closure (hKO hx))).2⟩

private theorem gradient_pairing_difference_le {U : Set Plane}
    {q s φ : Plane→ℝ} (_hφ : IsSmoothTestOn U φ)
    (gq : CompactGreenData q φ) (gs : CompactGreenData s φ)
    (hD : IntegrableOn (fun x=>‖planarGradient q x-planarGradient s x‖) (tsupport φ) volume)
    (B : Fin 2→ℝ) (hB : ∀ i x,|partialDeriv i φ x|≤B i) :
    |(∫ x,q x*Laplacian.laplacian φ x)-(∫ x,s x*Laplacian.laplacian φ x)|≤
      (B 0+B 1)*(∫ x in tsupport φ,‖planarGradient q x-planarGradient s x‖) := by
  let K := tsupport φ
  let D := fun x=>‖planarGradient q x-planarGradient s x‖
  have hK : MeasurableSet K := isClosed_closure.measurableSet
  let A (i : Fin 2) := ∫ x,partialDeriv i q x*partialDeriv i φ x
  let C (i : Fin 2) := ∫ x,partialDeriv i s x*partialDeriv i φ x
  have bound (i : Fin 2) : |A i-C i|≤B i*(∫ x in K,D x) := by
    let e := fun x=>(partialDeriv i q x-partialDeriv i s x)*partialDeriv i φ x
    have ee : (fun x=>partialDeriv i q x*partialDeriv i φ x-
        partialDeriv i s x*partialDeriv i φ x)=e := by
      funext x
      dsimp [e]
      ring
    have ie : Integrable e volume := by
      have H := (gq.partial_integrable i).sub (gs.partial_integrable i)
      change Integrable (fun x=>partialDeriv i q x*partialDeriv i φ x-
        partialDeriv i s x*partialDeriv i φ x) volume at H
      rw [ee] at H
      exact H
    have E : (∫ x in K,e x)=∫ x,e x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx=>by
        have hz := image_eq_zero_of_notMem_tsupport
          (fun h=>hx (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ i h))
        change (partialDeriv i q x-partialDeriv i s x)*partialDeriv i φ x=0
        rw [hz,mul_zero]
    have ee' : A i-C i = ∫ x in K,e x := by
      rw [E]
      change (∫ x,partialDeriv i q x*partialDeriv i φ x)-
        (∫ x,partialDeriv i s x*partialDeriv i φ x)=_
      rw [←integral_sub (gq.partial_integrable i) (gs.partial_integrable i),ee]
    rw [ee']
    have L := norm_integral_le_integral_norm (μ:=(volume:Measure Plane).restrict K) e
    simp only [Real.norm_eq_abs] at L
    have J := setIntegral_mono_on ie.integrableOn.abs (hD.const_mul (B i)) hK
      (fun x _=>by
        have H : |partialDeriv i q x-partialDeriv i s x|≤D x := by
          simpa [D,Real.norm_eq_abs,planarGradient,PiLp.sub_apply] using
            PiLp.norm_apply_le (planarGradient q x-planarGradient s x) i
        change |(partialDeriv i q x-partialDeriv i s x)*partialDeriv i φ x|≤B i*D x
        rw [abs_mul,mul_comm (B i)]
        exact mul_le_mul H (hB i x) (abs_nonneg _) (norm_nonneg _))
    rw [integral_const_mul] at J
    exact L.trans J
  have X := gq.first
  have Y := gs.first
  change (∫ x,q x*Laplacian.laplacian φ x)=-(∑i : Fin 2,A i) at X
  change (∫ x,s x*Laplacian.laplacian φ x)=-(∑i : Fin 2,C i) at Y
  rw [X,Y,Fin.sum_univ_two,Fin.sum_univ_two]
  rw [show -(A 0+A 1)-(-(C 0+C 1))=-((A 0-C 0)+(A 1-C 1)) by ring,abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add (bound 0) (bound 1)).trans_eq (by ring))

/-- Every genuine compact Laplacian test has the same limit for the
eventually locally smooth fields and their scalar references, provided
the actual common-gradient error tends to zero. No convergence of the
values of the first field is assumed. -/
theorem common_gradient_compact_test_limit {U : Set Plane} (hU : IsOpen U)
    (σ q : ℕ→Plane→ℝ) (v : Plane→ℝ) (hσ : ∀ n,ContDiff ℝ ∞ (σ n))
    (hq : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      ∀x∈K,ContDiffAt ℝ ∞ (q n) x ∧ Laplacian.laplacian (q n) x≤0)
    (hv : ∀ K : Set Plane,IsCompact K→K⊆U→IntegrableOn v K volume)
    (hval : ∀ K : Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,|σ n x-v x|) atTop (𝓝 0))
    (hDint : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      IntegrableOn (fun x=>‖planarGradient (q n) x-planarGradient (σ n) x‖) K volume)
    (hDlim : ∀ K : Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,‖planarGradient (q n) x-planarGradient (σ n) x‖) atTop (𝓝 0))
    {φ : Plane→ℝ} (hφ : IsSmoothTestOn U φ) :
    Tendsto (fun n=>∫x,q n x*Laplacian.laplacian φ x) atTop
      (𝓝 (∫x,v x*Laplacian.laplacian φ x)) := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K⊆U := hφ.2.2
  have σlim := integral_weighted_L1_limit hK.measurableSet σ v (Laplacian.laplacian φ)
    (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    (weakSchauder_laplacian_compact hφ.2.1) (weakSchauder_laplacian_tsupport_subset φ)
    (fun n=>(hσ n).continuous.continuousOn.integrableOn_compact hK)
    (hv K hK hKU) (hval K hK hKU)
  have hB (i : Fin 2) : ∃ B : ℝ,0≤B ∧ ∀x,|partialDeriv i φ x|≤B :=
    (hφ.partialDeriv_test i).exists_bound
  choose B hBn hB' using hB
  have ev : ∀ᶠ n in atTop,
      |(∫ x,q n x*Laplacian.laplacian φ x)-(∫ x,σ n x*Laplacian.laplacian φ x)|≤
        (B 0+B 1)*(∫x in K,‖planarGradient (q n) x-planarGradient (σ n) x‖) := by
    filter_upwards [eventually_compact_green hU q hq hφ,hDint K hK hKU] with n hn hDn
    exact gradient_pairing_difference_le hφ hn.1
      (compact_green_open hU (fun _ _=>(hσ n).contDiffAt) hφ) hDn B hB'
  have J : Tendsto (fun n=>(B 0+B 1)*
      (∫x in K,‖planarGradient (q n) x-planarGradient (σ n) x‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hDlim K hK hKU).const_mul (B 0+B 1)
  have A : Tendsto (fun n=>|(∫ x,q n x*Laplacian.laplacian φ x)-
      (∫ x,σ n x*Laplacian.laplacian φ x)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) ev J
  have H : Tendsto (fun n=>(∫x,q n x*Laplacian.laplacian φ x)-
      (∫x,σ n x*Laplacian.laplacian φ x)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq,sub_zero] using A)
  simpa only [sub_add_cancel,zero_add] using H.add σlim

/-- The common scalar local (L^1) limit is distributionally
superharmonic, even without local zeroth-order convergence of the
superharmonic fields themselves. -/
theorem weak_superharmonic_of_common_gradient_L1 {U : Set Plane} (hU : IsOpen U)
    (σ q : ℕ→Plane→ℝ) (v : Plane→ℝ) (hσ : ∀ n,ContDiff ℝ ∞ (σ n))
    (hq : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      ∀x∈K,ContDiffAt ℝ ∞ (q n) x ∧ Laplacian.laplacian (q n) x≤0)
    (hv : ∀ K : Set Plane,IsCompact K→K⊆U→IntegrableOn v K volume)
    (hval : ∀ K : Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,|σ n x-v x|) atTop (𝓝 0))
    (hDint : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      IntegrableOn (fun x=>‖planarGradient (q n) x-planarGradient (σ n) x‖) K volume)
    (hDlim : ∀ K : Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,‖planarGradient (q n) x-planarGradient (σ n) x‖) atTop (𝓝 0)) :
    ∀ φ : Plane→ℝ,IsSmoothTestOn U φ→(∀x,0≤φ x)→
      (∫x,v x*Laplacian.laplacian φ x)≤0 := by
  intro φ hφ hφpos
  apply le_of_tendsto (common_gradient_compact_test_limit hU σ q v hσ hq hv hval hDint hDlim hφ)
  filter_upwards [eventually_compact_green hU q hq hφ] with n hn
  rw [hn.1.second]
  apply integral_nonpos
  intro x
  change Laplacian.laplacian (q n) x*φ x≤0
  by_cases hx : x∈tsupport φ
  · exact mul_nonpos_of_nonpos_of_nonneg (hn.2 x hx) (hφpos x)
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- If the common scalar local limit is almost everywhere constant,
the genuine nonnegative source mass of the eventual locally
superharmonic fields vanishes on every interior compact set. A true
smooth cutoff equal to one on the compact set tests that mass. -/
theorem compact_source_mass_vanish_of_common_gradient_L1 {U : Set Plane} (hU : IsOpen U)
    (σ q : ℕ→Plane→ℝ) (v : Plane→ℝ) (hσ : ∀ n,ContDiff ℝ ∞ (σ n))
    (hq : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      ∀x∈K,ContDiffAt ℝ ∞ (q n) x ∧ Laplacian.laplacian (q n) x≤0)
    (hv : ∀ K : Set Plane,IsCompact K→K⊆U→IntegrableOn v K volume)
    (hval : ∀ K : Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,|σ n x-v x|) atTop (𝓝 0))
    (hDint : ∀ K : Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      IntegrableOn (fun x=>‖planarGradient (q n) x-planarGradient (σ n) x‖) K volume)
    (hDlim : ∀ K : Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫x in K,‖planarGradient (q n) x-planarGradient (σ n) x‖) atTop (𝓝 0))
    {c : ℝ} (hconst : v=ᵐ[(volume : Measure Plane).restrict U] (fun _=>c))
    {K : Set Plane} (hK : IsCompact K) (hKU : K⊆U) :
    Tendsto (fun n=>∫x in K,-Laplacian.laplacian (q n) x) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hφpos,_,hφone⟩ := exists_smoothCutoff_of_isCompact_subset_isOpen hK hU hKU
  have hKφ : K⊆tsupport φ := by
    intro x hx
    apply subset_tsupport
    rw [mem_support,hφone x hx]
    norm_num
  let g := Laplacian.laplacian φ
  have hs : tsupport g⊆U := (weakSchauder_laplacian_tsupport_subset φ).trans hφ.2.2
  have eq (w : Plane→ℝ) : (∫x in U,w x*g x)=∫x,w x*g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx=>by
      rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hs h)),mul_zero]
  have Z : (∫x,v x*g x)=0 := by
    rw [←eq v]
    have E : (fun x=>v x*g x)=ᵐ[(volume : Measure Plane).restrict U] (fun x=>c*g x) :=
      hconst.mono fun x hx=>by
        change v x*g x=c*g x
        change v x=c at hx
        rw [hx]
    rw [integral_congr_ae E,eq (fun _=>c),integral_const_mul]
    have H := weakSchauder_integral_green_second (a:=fun _=>(1:ℝ))
      contDiff_const (hφ.1.of_le (by simp)) hφ.2.1
    have hZ : (∫x,g x)=0 := by simpa [g] using H
    rw [hZ,mul_zero]
  have L := common_gradient_compact_test_limit hU σ q v hσ hq hv hval hDint hDlim hφ
  change Tendsto (fun n=>∫x,q n x*g x) atTop (𝓝 (∫x,v x*g x)) at L
  rw [Z] at L
  have H : Tendsto (fun n=>-(∫x,q n x*g x)) atTop (𝓝 0) := by simpa using L.neg
  have nonneg : ∀ᶠ n in atTop,0≤∫x in K,-Laplacian.laplacian (q n) x := by
    filter_upwards [eventually_compact_green hU q hq hφ] with n hn
    exact setIntegral_nonneg hK.measurableSet fun x hx=>neg_nonneg.mpr (hn.2 x (hKφ hx))
  apply squeeze_zero' nonneg ?_ H
  filter_upwards [eventually_compact_green hU q hq hφ] with n hn
  have hi : Integrable (fun x=>-Laplacian.laplacian (q n) x*φ x) volume := by
    simp_rw [neg_mul]
    exact hn.1.lap_integrable.neg
  have nn (x : Plane) : 0≤-Laplacian.laplacian (q n) x*φ x := by
    by_cases hx : x∈tsupport φ
    · exact mul_nonneg (neg_nonneg.mpr (hn.2 x hx)) (hφpos x)
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have J := setIntegral_le_integral hi (Eventually.of_forall nn) (s:=K)
  have E : (∫x in K,-Laplacian.laplacian (q n) x*φ x)=∫x in K,-Laplacian.laplacian (q n) x :=
    setIntegral_congr_fun hK.measurableSet (fun x hx=>by rw [hφone x hx,mul_one])
  rw [E] at J
  have Q : (∫x,-Laplacian.laplacian (q n) x*φ x)=-(∫x,q n x*g x) := by
    simp_rw [neg_mul,integral_neg]
    exact congrArg Neg.neg hn.1.second.symm
  exact J.trans_eq Q

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
