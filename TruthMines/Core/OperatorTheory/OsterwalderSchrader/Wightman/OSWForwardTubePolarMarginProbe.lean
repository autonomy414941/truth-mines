import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeJointMomentumProbe

noncomputable section
open Set Complex MeasureTheory Filter
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open WightmanLightConeProbe OSWForwardTubeSupportCovariance OSWForwardTubeJointMomentum

namespace OSWForwardTubePolarMargin

def spatialPart (x : Euclidean4) : SpatialGap := WithLp.toLp 2 (fun j=> x j.succ)

def StrictFuture (x : Euclidean4) : Prop := ‖spatialPart x‖ < x 0

def ForwardImaginary (k : ℕ) (y : Flat (k+1)) : Prop :=
  ∀ j : Fin k, StrictFuture ((flat (k+1)).symm y j.succ-(flat (k+1)).symm y j.castSucc)

private theorem spatial_norm_sq (x : Euclidean4) :
    ‖spatialPart x‖^2=∑ j : Fin 3, x j.succ^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [spatialPart,Real.norm_eq_abs,sq_abs]

private theorem inner_split (x y : Euclidean4) :
    inner ℝ x y=x 0*y 0+inner ℝ (spatialPart x) (spatialPart y) := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  simp only [spatialPart,PiLp.toLp_apply]
  have e : inner ℝ (x 0) (y 0)=x 0*y 0 := by simp [mul_comm]
  rw [e]

private theorem polar_nonneg_strict {x y : Euclidean4} (hx : x∈forwardCone) (hy : StrictFuture y) :
    0 ≤ inner ℝ x y ∧ (x≠0 → 0 < inner ℝ x y) := by
  have h0 : 0≤ x 0 := hx.1
  have hn : ‖spatialPart x‖ ≤ x 0 := by
    apply (sq_le_sq₀ (norm_nonneg _) h0).mp
    rw [spatial_norm_sq]
    have h := hx.2
    unfold intervalSquare at h
    linarith
  have hy' : 0 < y 0-‖spatialPart y‖ := sub_pos.mpr hy
  have hI : ‖inner ℝ (spatialPart x) (spatialPart y)‖≤‖spatialPart x‖*‖spatialPart y‖ :=
    norm_inner_le_norm (spatialPart x) (spatialPart y)
  rw [Real.norm_eq_abs] at hI
  have hBound : (x 0)*(y 0-‖spatialPart y‖)≤ inner ℝ x y := by
    rw [inner_split]
    have hM := mul_le_mul_of_nonneg_right hn (norm_nonneg (spatialPart y))
    nlinarith [(abs_le.mp hI).1]
  refine ⟨(mul_nonneg h0 hy'.le).trans hBound,fun hx0=>?_⟩
  have h0' : 0< x 0 := by
    by_contra H
    have hzero : x 0=0 := le_antisymm (not_lt.mp H) h0
    have hzN : ‖spatialPart x‖=0 := le_antisymm (hn.trans_eq hzero) (norm_nonneg _)
    have hz := norm_eq_zero.mp hzN
    apply hx0
    ext j
    refine Fin.cases hzero (fun i=>?_ ) j
    exact congrArg (fun u : SpatialGap=> u i) hz
  exact (mul_pos h0' hy').trans_le hBound

private def tailMomentum (n m : ℕ) (p : Flat n) : Euclidean4 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n=> m ≤ i.val), (flat n).symm p i

private theorem tail_zero (n : ℕ) (p : Flat n) : tailMomentum n 0 p=totalMomentum n p := by
  simp [tailMomentum,totalMomentum]

private theorem tail_last (n : ℕ) (p : Flat n) : tailMomentum n n p=0 := by
  have h : Finset.univ.filter (fun i : Fin n=> n ≤ i.val)=∅ := by
    ext i
    simp [not_le_of_gt i.isLt]
  simp [tailMomentum,h]

private theorem tail_suffix {k : ℕ} (j : Fin k) (p : Flat (k+1)) :
    tailMomentum (k+1) (j.val+1) p=suffixMomentum j p := by
  rfl

private theorem tail_step {n : ℕ} (i : Fin n) (p : Flat n) :
    tailMomentum n i.val p-tailMomentum n (i.val+1) p=(flat n).symm p i := by
  classical
  have he : Finset.univ.filter (fun j : Fin n=> i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin n=> i.val+1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  unfold tailMomentum
  rw [he,Finset.sum_insert (by simp)]
  exact add_sub_cancel_right _ _

theorem polar_pairing_eq (k : ℕ) (p y : Flat (k+1)) :
    inner ℝ p y = inner ℝ (totalMomentum (k+1) p) ((flat (k+1)).symm y 0) +
      ∑ j : Fin k, inner ℝ (suffixMomentum j p)
        ((flat (k+1)).symm y j.succ-(flat (k+1)).symm y j.castSucc) := by
  rw [flat_inner_sum]
  let Y (i : Fin (k+1)) := (flat (k+1)).symm y i
  let U (i : Fin (k+1)) := inner ℝ (tailMomentum (k+1) i.val p) (Y i)
  let V (i : Fin (k+1)) := inner ℝ (tailMomentum (k+1) (i.val+1) p) (Y i)
  have h : (∑ i : Fin (k+1),inner ℝ ((flat (k+1)).symm p i) (Y i)) =
      ∑ i : Fin (k+1),(U i-V i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show U i - V i = inner ℝ (tailMomentum (k+1) i.val p-tailMomentum (k+1) (i.val+1) p) (Y i)
      by simp [U,V,inner_sub_left],tail_step]
  rw [h,Finset.sum_sub_distrib,Fin.sum_univ_succ U,Fin.sum_univ_castSucc V]
  simp only [U,V,Y,Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,tail_zero,tail_last,tail_suffix,
    inner_zero_left,add_zero,inner_sub_right,Finset.sum_sub_distrib]
  abel

private theorem momentum_zero_of_total_suffix_zero {k : ℕ} (p : Flat (k+1))
    (h0 : totalMomentum (k+1) p=0) (hS : ∀ j : Fin k,suffixMomentum j p=0) : p=0 := by
  apply (flat (k+1)).symm.injective
  rw [map_zero]
  funext i
  have ha : tailMomentum (k+1) i.val p=0 := by
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [Fin.val_zero,tail_zero] using h0
    · simpa only [Fin.val_succ,tail_suffix] using hS j
  have hb : tailMomentum (k+1) (i.val+1) p=0 := by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.val_last,tail_last]
    · simpa only [Fin.val_castSucc,tail_suffix] using hS j
  rw [←tail_step i p,ha,hb,sub_self]
  rfl

/-- Strict polar separation on nonzero allowed momenta at every arity.
A compact unit-sphere argument then supplies a positive uniform
exponential margin in a neighbourhood of each forward tube point. -/
theorem positive_polar_on_absoluteSpectrum {k : ℕ} {p y : Flat (k+1)}
    (hp : p∈absoluteSpectrum k) (hy : ForwardImaginary k y) (hp0 : p≠0) :
    0 < inner ℝ p y := by
  rw [polar_pairing_eq,hp.1,inner_zero_left,zero_add]
  have he : ∃ j : Fin k,suffixMomentum j p≠0 := by
    by_contra h
    push_neg at h
    exact hp0 (momentum_zero_of_total_suffix_zero p hp.1 h)
  obtain ⟨j,hj⟩ := he
  exact Finset.sum_pos' (fun i _=>(polar_nonneg_strict (hp.2 i) (hy i)).1)
    ⟨j,Finset.mem_univ _,(polar_nonneg_strict (hp.2 j) (hy j)).2 hj⟩

private theorem cone_closed : IsClosed forwardCone := by
  change IsClosed ({x : Euclidean4 | 0 ≤ x 0} ∩ {x : Euclidean4 | 0 ≤ intervalSquare x})
  have h₀ : Continuous (fun x : Euclidean4=> x 0) := PiLp.continuous_apply 2 _ 0
  have hQ : Continuous intervalSquare := by
    apply h₀.pow _ |>.sub
    exact continuous_finset_sum _ (fun j _=>(PiLp.continuous_apply 2 _ j.succ).pow _)
  exact (isClosed_le continuous_const h₀).inter (isClosed_le continuous_const hQ)

theorem absoluteSpectrum_closed (k : ℕ) : IsClosed (absoluteSpectrum k) := by
  have h₀ : Continuous (totalMomentum (k+1)) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).comp (flat (k+1)).symm.continuous)
  have hS (j : Fin k) : Continuous (suffixMomentum j) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).comp (flat (k+1)).symm.continuous)
  have he : absoluteSpectrum k = {p | totalMomentum (k+1) p=0} ∩
      ⋂ j : Fin k, (suffixMomentum j) ⁻¹' forwardCone := by ext p; simp [absoluteSpectrum]
  rw [he]
  exact (isClosed_eq h₀ continuous_const).inter (isClosed_iInter fun j=> cone_closed.preimage (hS j))

theorem absoluteSpectrum_smul {k : ℕ} {p : Flat (k+1)} (hp : p∈absoluteSpectrum k)
    {a : ℝ} (ha : 0≤ a) : a • p ∈ absoluteSpectrum k := by
  refine ⟨?_,fun j=>?_⟩
  · simpa only [totalMomentum,map_smul,Finset.smul_sum,Pi.smul_apply] using
      (show a • totalMomentum (k+1) p=0 by rw [hp.1,smul_zero])
  have hS : suffixMomentum j (a • p)=a • suffixMomentum j p := by
    simp only [suffixMomentum,map_smul,Finset.smul_sum,Pi.smul_apply]
  rw [hS]
  refine ⟨?_,?_⟩
  · change 0≤ a*(suffixMomentum j p) 0
    exact mul_nonneg ha (hp.2 j).1
  · have hQ (x : Euclidean4) : intervalSquare (a • x) = a^2*intervalSquare x := by
      simp only [intervalSquare,PiLp.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
      ring
    rw [hQ]
    exact mul_nonneg (sq_nonneg _) (hp.2 j).2

/-- Any fixed interior direction has a uniform open exponential
margin over the actual full joint momentum support. No estimate
depending on an individual spectral point is substituted for it. -/
theorem absoluteSpectrum_uniform_margin {k : ℕ} {y : Flat (k+1)} (hy : ForwardImaginary k y) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈absoluteSpectrum k, δ*‖p‖≤ inner ℝ p y := by
  let C := absoluteSpectrum k ∩ Metric.sphere (0:Flat (k+1)) 1
  have hc : IsCompact C :=
    (isCompact_sphere _ _).of_isClosed_subset ((absoluteSpectrum_closed k).inter Metric.isClosed_sphere) inter_subset_right
  have hnorm (p : Flat (k+1)) (hp : p∈C) : ‖p‖=1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hp.2
  have hpos (p : Flat (k+1)) (hp : p∈C) : 0< inner ℝ p y := by
    apply positive_polar_on_absoluteSpectrum hp.1 hy
    intro h
    have e := hnorm p hp
    rw [h,norm_zero] at e
    norm_num at e
  obtain ⟨δ,hδ,hC⟩ : ∃ δ : ℝ, 0<δ ∧ ∀ p∈C,δ≤ inner ℝ p y := by
    by_cases hn : C.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn
        (f:=fun p=> inner ℝ p y) ((continuous_id.inner continuous_const).continuousOn)
      exact ⟨inner ℝ p y,hpos p hp,fun q hq=> hmin hq⟩
    · exact ⟨1,zero_lt_one,fun p hp=>(hn ⟨p,hp⟩).elim⟩
  refine ⟨δ,hδ,fun p hp=>?_⟩
  by_cases hz : p=0
  · simp [hz]
  · have hl : 0<‖p‖ := norm_pos_iff.mpr hz
    let q := ‖p‖⁻¹ • p
    have hq : q∈C := by
      refine ⟨absoluteSpectrum_smul hp (inv_nonneg.mpr hl.le),?_⟩
      rw [Metric.mem_sphere,dist_zero_right]
      change ‖‖p‖⁻¹ • p‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.le),inv_mul_cancel₀ hl.ne']
    have h := hC q hq
    change δ≤ inner ℝ (‖p‖⁻¹ • p) y at h
    rw [real_inner_smul_left,mul_comm,←div_eq_mul_inv] at h
    exact (le_div_iff₀ hl).mp h

#print axioms polar_pairing_eq
#print axioms positive_polar_on_absoluteSpectrum
#print axioms absoluteSpectrum_uniform_margin
end OSWForwardTubePolarMargin
