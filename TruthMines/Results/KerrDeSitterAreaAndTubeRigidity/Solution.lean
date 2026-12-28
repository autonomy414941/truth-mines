module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReflectedHorizonData
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonMetric
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeometricKernel
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RodTraceEstimate
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ExactGeometricExterior

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.WeylNonvanishing
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.EquatorialAnchor
import Mathlib.Tactic

/-! # Explicit metric positivity, exact-background realization, and curvature rigidity -/
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Gauge FourCurrent Complex Set
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

public theorem curvatureRigidity : Claim.curvatureRigidity := by
  intro l M a rm rp rc hl h0 hrp hpc ha m p c
  have rig : RigidInTube l M a rp rc:=by
    intro x₀ x₁ y₀ y₁ N xx yy hn b r u domain regular nearby current edge
    obtain ⟨N',hn',bounds⟩:=edge.toBounds hn regular
    have q:=curvature_tube hl h0 hrp hpc ha m p c xx yy hn' b r u domain regular nearby current bounds
    let Ω := Ioo x₀ x₁ ×ˢ Ioo y₀ y₁
    let D:Set ℂ:=equivRealProdCLM ⁻¹' Ω
    have cv:Convex ℝ D:=((convex_Ioo x₀ x₁).prod (convex_Ioo y₀ y₁)).linear_preimage
      equivRealProdCLM.toLinearEquiv.toLinearMap
    have data (z:ℂ) (iz:z∈D) : b.Regular z ∧ b.Equations (3*l) z ∧
        b.T z=0 ∧ b.Udefect z=0 ∧ b.Np z= -b.E z ∧ b.Nm z= -b.E z := by
      have a:=regular (equivRealProdCLM z) iz
      have b':=q (equivRealProdCLM z) iz
      simp only [ContinuousLinearEquiv.symm_apply_apply] at a b'
      exact ⟨a.2.2.1,a.2.2.2,b'⟩
    have iD (p : ℝ×ℝ) (i:p∈Ω) : equivRealProdCLM.symm p∈D := by
      change equivRealProdCLM (equivRealProdCLM.symm p)∈Ω
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using i
    have scale (p) (ip:p∈Ω) (w) (iw:w∈Ω) := weyl_mass_on_chord cv data (iD p ip) (iD w iw)
    refine ⟨q,scale,?_⟩
    by_cases ex : ∃p∈Ω, b.E (equivRealProdCLM.symm p)=0
    · obtain ⟨p₀,i₀,e₀⟩:=ex
      have vanish (p₁) (i₁:p₁∈Ω) : b.E (equivRealProdCLM.symm p₁)=0 := by
        have sq:=scale p₀ i₀ p₁ i₁
        rw [e₀,map_zero,mul_zero] at sq
        exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp sq).resolve_left (Real.exp_ne_zero _))
      refine Or.inr ⟨vanish,?_⟩
      rintro ⟨v,iv,uv,crit⟩
      have rp0:=h0.trans_lt hrp
      let s:=r v
      have hs : s∈Ioo rp rc:=⟨(domain v iv).1,(domain v iv).2.1⟩
      obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp hpc m p c
      have hm : 0≤M:=by
        nlinarith only [mass,mul_nonneg hl.le (mul_nonneg (mul_nonneg
          (add_nonneg rp0.le (rp0.trans hpc).le) (add_nonneg h0 rp0.le))
          (add_nonneg h0 (rp0.trans hpc).le))]
      have hd : 0<Radial.delta l M a s:=by
        rw [Background.rootFactor hrp hpc m p c]
        exact mul_pos (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr (hrp.trans hs.1))) (sub_pos.mpr hs.1))
          (sub_pos.mpr hs.2)) (by linarith [hs.1,hs.2])
      have ac:=equatorial_pair hl.le hm (rp0.trans hs.1) hd crit
      obtain ⟨npos,_,ab,_,_,_,pair⟩:=metric_reference hl h0 hrp.le rp0 hs.1 hs.2 ha asq mass V
        (by norm_num : |(0:ℝ)|<1)
      have ab' := congrArg Prod.fst (pair.symm.trans ac)
      dsimp only at ab';rw [ab'] at ab
      have close:=nearby v iv
      dsimp only [CoefficientClose] at close
      rw [uv,ac] at close
      have bad:=equatorial_gauss_obstruction npos ab close.1 close.2.2.1 close.2.2.2.1
      apply bad
      simpa only [vanish v iv,mul_zero,sub_zero] using (regular v iv).2.2.2.gauss
    · exact Or.inl fun p₁ i₁ e₁=>ex ⟨p₁,i₁,e₁⟩
  have fluxBound : InteriorFluxBound l M a rp rc:=by
    intro r u hr hc hu b pt z f j pu pv regular eq close
    obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp hpc m p c
    obtain ⟨npos,lg,aa,cc,bb,margin,pair⟩:=metric_reference hl h0 hrp.le (h0.trans_lt hrp)
      hr hc ha asq mass V hu
    dsimp only [CoefficientClose] at close
    rw [pair] at close
    obtain ⟨dn,dl,da,dc,db⟩:=close
    let h:Near f z:=⟨_,_,_,_,npos,lg,aa,cc,bb,margin,dn,dl,da,dc,db⟩
    have x:=h.flux_lower_bound (OrbitFrame.toJet regular (mul_pos pu pv) eq)
      (Real.sqrt_pos.mpr (mul_pos pu pv))
    have d0 : directions (0:Fin 2)=(1,0):=rfl
    have d1 : directions (1:Fin 2)=(0,1):=rfl
    simpa only [weightedDivergence,directional,Fin.sum_univ_two,one_smul,d0,d1,z,f,h,j,
      OrbitFrame.fields] using x
  refine ⟨Background.exact_geometric_exterior hl h0 hrp hpc ha m p c,?_,fluxBound,rig⟩
  intro r u hr hc hu
  obtain ⟨asq,mass,V⟩:=Radial.vieta_of_three_horizons hrp hpc m p c
  obtain ⟨pos,_,_,_,_,margin,pair⟩:=metric_reference hl h0 hrp.le (h0.trans_lt hrp) hr hc ha asq mass V hu
  have npos : 0<physicalEnergy l M a r u:=Real.sqrt_pos.mp pos
  rw [Real.sq_sqrt npos.le] at margin
  have minors:=positive_minors (by norm_num : (0:ℝ)≤1/128) npos.le margin
  dsimp only
  rw [pair]
  exact ⟨minors.1,minors.2,margin.1,margin.2.1,margin.2.2⟩



private theorem matchedArea : MatchedAreaComparison := by
  intro μ Λ a b c d C hm hl hx hy hc F G hF hG rF rG h
  exact ⟨Routhian.physical_horizon_rigidity hm hl hx hy hc hF hG rF rG h,
      fun q iq eq => Routhian.normalized_lapse_at_one_point hm hl hx hy hc hF hG rF rG h iq eq,
      Routhian.metric_reconstruction hm hl hx hy hc hF hG rF rG h⟩

/-- A single sign test on field traces determines the Lorentzian metric on the coordinate
cover. The potential comparison itself is strictly negative unless the fields agree
up to their clock gauge. -/
public theorem horizonEntropyRigidity : Claim.horizonEntropyRigidity := by
  refine ⟨?_,matchedArea,?_⟩
  · intro μ Λ a b c d C hm hl hx hy hc F G hF hG rF rG h L R tr
    have result := Routhian.signed_horizon_rigidity hm hl hx hy hc hF hG rF rG h L R tr
    have metric := fun hn => Routhian.metric_reconstruction_of_fields hm hF hG (result.2 hn)
    refine ⟨result.1, metric, fun dom=>metric (Routhian.horizonEntropy_nonneg_of_domination hy.le dom),
      fun eq => result.2 eq.ge, ?_⟩
    rintro ⟨_,_,eq⟩
    apply Routhian.horizonEntropy_zero_of_equal_density hx hy (by linarith : 0≤C) tr
    intro p ip
    obtain ⟨ax,_,cf,_⟩ := eq p ip
    simp [Routhian.offset,Routhian.VacuumFields.k,Routhian.logArea,ax,cf]
  · obtain ⟨C⟩:= Routhian.SdS.hasClock
    obtain ⟨N,n,edges,tr⟩:=Routhian.SdS.actual_rods C
    have x : 0<Routhian.SdS.endX C := by simpa only [C.zero,Routhian.SdS.endX] using C.time.strictMono Real.pi_pos
    obtain ⟨sf,rf⟩:=Routhian.SdS.profile_regular C false
    obtain ⟨sg,rg⟩:=Routhian.SdS.profile_regular C true
    refine ⟨_,N,x,n,_,_,_,_,sf,sg,rf,rg,edges,tr,fun _=>⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      Routhian.SdS.reflected_integral,?_⟩
    rw [Routhian.SdS.reflected_integral]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
