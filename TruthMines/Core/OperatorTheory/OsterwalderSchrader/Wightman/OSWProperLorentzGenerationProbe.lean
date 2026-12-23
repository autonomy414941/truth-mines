
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWLightConePreCovarianceProbe
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Set Filter WightmanLightConeProbe
open scoped BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWProperLorentzGeneration
set_option maxHeartbeats 550000

private def rest : M := point 1 0

private theorem rest_time : rest 0=1 := rfl
private theorem rest_space : sp rest=0 := rfl

private theorem rest_interval : intervalSquare rest=1 := by
  simp [intervalSquare,rest,point]

private theorem rest_future : rest∈forwardCone := by
  change 0≤rest 0 ∧ 0 ≤ intervalSquare rest
  rw [rest_time,rest_interval]
  exact ⟨zero_le_one,zero_le_one⟩

private theorem interval_add_rest (x : M) :
    intervalSquare (x+rest)=intervalSquare x+2*x 0+1 := by
  unfold intervalSquare
  have e (i : Fin 3) : rest i.succ=0 := rfl
  simp only [PiLp.add_apply,rest_time,e,add_zero]
  ring

private theorem stable_rest_isometry (L : M≃ₗ[ℝ]M)
    (hL : ∀ x,intervalSquare (L x)=intervalSquare x) (hE : L rest=rest) :
    ∃ R : M≃ₗᵢ[ℝ]M, R.toLinearEquiv=L ∧ ∀ x : M, R x 0=x 0 := by
  have ht (x : M) : L x 0=x 0 := by
    have he := hL (x+rest)
    rw [map_add,hE,interval_add_rest,interval_add_rest,hL] at he
    linarith
  have hN (x : M) : ‖L x‖=‖x‖ := by
    have hI := hL x
    simp only [intervalSquare,ht] at hI
    have hh : (∑ i : Fin 3,(L x) i.succ^2)=∑ i : Fin 3,x i.succ^2 := by linarith
    have e : ‖L x‖^2=‖x‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,hh,ht]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e
  exact ⟨{ toLinearEquiv := L, norm_map' := hN },rfl,ht⟩

private def standardDirection : Spatial := Pi.single 0 1

private theorem standardDirection_unit : dot standardDirection standardDirection=1 := by
  simp [standardDirection,dot,Fin.sum_univ_three]

private theorem boost_one (u : Spatial) (hu : dot u u=1) :
    boost u hu 1 one_ne_zero=LinearEquiv.refl ℝ M := by
  apply LinearEquiv.ext
  intro x
  change _ = x
  apply (splitLight u hu).injective
  rw [split_boost]
  simp

private theorem boost_sends_rest_to_future_unit (p : M)
    (hp : p∈forwardCone) (hpQ : intervalSquare p=1) :
    ∃ (u : Spatial) (hu : dot u u=1) (s : ℝ),
      boost u hu (Real.exp s) (Real.exp_pos s).ne' rest=p := by
  let t := p 0
  let z := sp p
  have hT : 0≤t := hp.1
  have hP : t^2-(∑ i : Fin 3,z i^2)=1 := hpQ
  by_cases hz : z=0
  · have hP' := hP
    rw [hz] at hP'
    simp only [Pi.zero_apply,zero_pow (by decide : 2≠0), Finset.sum_const_zero,sub_zero] at hP'
    have ht : t=1 := (sq_eq_sq₀ hT zero_le_one).1 (by simpa using hP')
    have ep : p=rest := by
      rw [←point_decompose p]
      change point t z=point 1 0
      rw [ht,hz]
    refine ⟨standardDirection,standardDirection_unit,0,?_⟩
    rw [ep]
    simp [Real.exp_zero,boost_one]
  have hSum : 0 < ∑ i : Fin 3,z i^2 := by
    apply Finset.sum_pos' (fun i _=>sq_nonneg _)
    obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by
      by_contra! e
      exact hz (funext e)
    exact ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  let ρ := Real.sqrt (∑ i : Fin 3,z i^2)
  have hρ : 0<ρ := Real.sqrt_pos.2 hSum
  have hρ2 : ρ^2=∑ i : Fin 3,z i^2 := Real.sq_sqrt hSum.le
  let u : Spatial := fun i=>z i / ρ
  have d₁ : dot u u=(∑ i : Fin 3,z i^2)/ρ^2 := by
    unfold dot
    change (∑ i : Fin 3,(z i/ρ)*(z i/ρ))=(∑ i : Fin 3,z i^2)/ρ^2
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have d₂ : dot u z=(∑ i : Fin 3,z i^2)/ρ := by
    unfold dot
    change (∑ i : Fin 3,(z i/ρ)*z i)=(∑ i : Fin 3,z i^2)/ρ
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hu : dot u u=1 := by rw [d₁,←hρ2,div_self (pow_ne_zero _ hρ.ne')]
  have huz : dot u z=ρ := by rw [d₂,←hρ2]; field_simp
  let r := t+ρ
  have hr : 0<r := add_pos_of_nonneg_of_pos hT hρ
  have hprod : r*(t-ρ)=1 := by dsimp [r]; nlinarith [hρ2,hP]
  have hinv : r⁻¹=t-ρ := by
    calc
      r⁻¹ = r⁻¹*(r*(t-ρ)) := by rw [hprod,mul_one]
      _ = t-ρ := by rw [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have hchop : chop u hu z=0 := by
    apply Subtype.ext
    change z-dot u z • u=0
    rw [huz]
    ext j
    change z j-ρ*(z j/ρ)=0
    field_simp
    ring
  have hsplit : splitLight u hu p=(((t+ρ)/2,(t-ρ)/2),0) := by
    change (((t+dot u z)/2,(t-dot u z)/2),chop u hu z)=_
    rw [huz,hchop]
  have hsR : splitLight u hu rest=((1/2,1/2),0) := by
    change (((1+dot u 0)/2,(1-dot u 0)/2),chop u hu 0) = _
    have e : chop u hu 0=0 := by apply Subtype.ext; simp [chop]
    simp [e]
  refine ⟨u,hu,Real.log r,?_⟩
  apply (splitLight u hu).injective
  rw [split_boost,hsR,hsplit,Real.exp_log hr,hinv]
  apply Prod.ext
  · apply Prod.ext <;> dsimp [r] <;> ring
  · rfl

/-- Every proper future-preserving Lorentz linear map is a genuine
one-parameter boost after an ordinary proper spatial rotation. -/
theorem decompose_proper_lorentz (L : M≃ₗ[ℝ]M)
    (hdet : LinearMap.det L.toLinearMap=1)
    (hQ : ∀ x,intervalSquare (L x)=intervalSquare x)
    (hF : ∀ x,L x∈forwardCone ↔ x∈forwardCone) :
    ∃ (u : Spatial) (hu : dot u u=1) (s : ℝ) (R : M≃ₗᵢ[ℝ]M),
      LinearMap.det R.toLinearEquiv.toLinearMap=1 ∧
      (∀ x : M,R x 0=x 0) ∧
      L=R.toLinearEquiv.trans (boost u hu (Real.exp s) (Real.exp_pos s).ne') := by
  obtain ⟨u,hu,s,hP⟩ := boost_sends_rest_to_future_unit (L rest) ((hF rest).2 rest_future)
    ((hQ rest).trans rest_interval)
  let B := boost u hu (Real.exp s) (Real.exp_pos s).ne'
  let S := L.trans B.symm
  have hS0 : S rest=rest := by
    change B.symm (L rest)=rest
    rw [←hP,LinearEquiv.symm_apply_apply]
  have hQS (x : M) : intervalSquare (S x)=intervalSquare x := by
    have e := boost_interval u hu (Real.exp s) (Real.exp_pos s).ne' (S x)
    have eL : B (S x)=L x := B.apply_symm_apply _
    change intervalSquare (B (S x))=intervalSquare (S x) at e
    rw [eL,hQ] at e
    exact e.symm
  obtain ⟨R,hRS,hRt⟩ := stable_rest_isometry S hQS hS0
  have hB : B.toLinearMap.det=1 := boost_det u hu _ _
  have hSB : S.trans B=L := by apply LinearEquiv.ext; intro x; exact B.apply_symm_apply _
  have hS : S.toLinearMap.det=1 := by
    have e := congrArg (fun l : M≃ₗ[ℝ]M=>l.toLinearMap.det) hSB
    change (B.toLinearMap.comp S.toLinearMap).det=L.toLinearMap.det at e
    rwa [LinearMap.det_comp,hB,one_mul,hdet] at e
  exact ⟨u,hu,s,R,by rw [hRS,hS],hRt,by rw [hRS,hSB]⟩

#print axioms decompose_proper_lorentz
end OSWProperLorentzGeneration



namespace OSWProperLorentzGeneration
private theorem norm_direction_for_spacelike {z : Spatial} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ρ^2 = ∑ i : Fin 3, z i^2) :
    let u : Spatial := fun i => z i / ρ
    dot u u = 1 ∧ dot u z = ρ := by
  intro u
  have h₁ : dot u u = (∑ i : Fin 3, z i^2) / ρ^2 := by
    change (∑ i : Fin 3, u i * u i) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (z i / ρ) * (z i / ρ) = z i^2 / ρ^2
    ring
  have h₂ : dot u z = (∑ i : Fin 3, z i^2) / ρ := by
    change (∑ i : Fin 3, u i * z i) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (z i / ρ) * z i = z i^2 / ρ
    ring
  rw [h₁,h₂,← hs]
  constructor
  · exact div_self (pow_ne_zero _ hρ.ne')
  · field_simp [hρ.ne']


/-- Every strictly spacelike direction admits a zero-time frame, using an exact
proper boost rather than a change of Euclidean variables. -/
theorem boost_sends_spacelike_to_spatial (p : M) (hp : intervalSquare p < 0) :
    ∃ (u : Spatial) (hu : dot u u=1) (r : ℝ) (hr : 0<r),
      boost u hu r hr.ne' p 0=0 := by
  let z : Spatial := sp p
  let ρ := Real.sqrt (∑ i : Fin 3,z i^2)
  have hq : p 0^2 - (∑ i : Fin 3,z i^2) < 0 := hp
  have hz : 0 < ∑ i : Fin 3,z i^2 := by linarith [sq_nonneg (p 0)]
  have hρ : 0<ρ := Real.sqrt_pos.mpr hz
  have hρ2 : ρ^2=∑ i : Fin 3,z i^2 := Real.sq_sqrt hz.le
  have hlower : -ρ<p 0 := by rw [←hρ2] at hq; nlinarith
  have hupper : p 0<ρ := by rw [←hρ2] at hq; nlinarith
  let u : Spatial := fun i=>z i/ρ
  obtain ⟨hu,huz⟩ := norm_direction_for_spacelike hρ hρ2
  let a := (splitLight u hu p).1.1
  let b := (splitLight u hu p).1.2
  have ha : 0<a := by change 0<(p 0+dot u z)/2; rw [huz]; linarith
  have hb : b<0 := by change (p 0-dot u z)/2<0; rw [huz]; linarith
  let r := Real.sqrt ((-b)/a)
  have hr : 0<r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hb) ha)
  have hsq : r^2=(-b)/a := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hb.le) ha.le)
  refine ⟨u,hu,r,hr,?_⟩
  rw [time_split u hu (boost u hu r hr.ne' p),split_boost]
  change r*a+r⁻¹*b=0
  apply (mul_right_inj' hr.ne').mp
  rw [mul_zero]
  calc
    r*(r*a+r⁻¹*b) = r^2*a+(r*r⁻¹)*b := by ring
    _ = ((-b)/a)*a+b := by rw [hsq,mul_inv_cancel₀ hr.ne',one_mul]
    _ = 0 := by rw [div_mul_cancel₀ _ ha.ne',neg_add_cancel]

/-- Every future timelike direction is a positive multiple of the image
of the actual unit time vector under a proper boost. -/
theorem future_timelike_as_boosted_time (p : M) (ht : 0<p 0) (hq : 0 < intervalSquare p) :
    ∃ (u : Spatial) (hu : dot u u=1) (s a : ℝ), 0<a ∧
      p=a • boost u hu (Real.exp s) (Real.exp_pos s).ne' (point 1 0) := by
  let a := Real.sqrt (intervalSquare p)
  have ha : 0<a := Real.sqrt_pos.mpr hq
  have ha2 : a^2=intervalSquare p := Real.sq_sqrt hq.le
  let v := a⁻¹ • p
  have hvQ : intervalSquare v=1 := by
    unfold intervalSquare at ha2 ⊢
    simp only [v,PiLp.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
    rw [←mul_sub,←ha2]
    rw [←mul_pow, inv_mul_cancel₀ ha.ne',one_pow]
  have hvT : 0≤v 0 := by change 0≤a⁻¹*p 0; positivity
  obtain ⟨u,hu,s,hs⟩ := boost_sends_rest_to_future_unit v ⟨hvT,by rw [hvQ]; norm_num⟩ hvQ
  refine ⟨u,hu,s,a,ha,?_⟩
  rw [show point 1 0=rest from rfl,hs,show a • v = p by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]]

#print axioms boost_sends_spacelike_to_spatial
#print axioms future_timelike_as_boosted_time
end OSWProperLorentzGeneration
