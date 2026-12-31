/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPositiveLocalAssembly
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailWeightedIntegral
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCoverAbsorb

/-!
# The coupled cutoff estimate over the finite actual cover

All constants are selected before the phase. The two exact
overlap comparisons remove the squared angular partition from
the full and curvature-only masses. Their separate estimates
close the finite sum of actual signed Carleman and transport
inequalities with only the two genuine annulus errors.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField} {Γ:E4→ℝ}
    {A₀:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i}
    (B:∀ i:Fin p.n,(A₀ i).PositiveCylinder Γ)

theorem covered_cutoff_estimate {δ η:ℝ} {k:E4→ℝ}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8):
    ∃ T₀≥0,∃ L≥1,∃ C≥0,∀ T≥T₀,
      ∀ α β ε:ℝ,0≤α→0<β→0<ε→4*β^2*(HorizonShell4.period Ω)^2≤1/2→
      (∀ t≥T,L≤subsonicLogSlope α β ε t)→∀ N:ℕ,T+1≤(N:ℝ)-1→
      ∀ sgn:ℝ,sgn=1∨sgn= -1→
      (∑ i:Fin p.n,(B i).asPreparedPiece.fullTailMass Γ sgn T (cutoffPhaseWeight α β ε T N))≤
        C*(∑ i:Fin p.n,(B i).asPreparedPiece.tailBoundaryEnergy Γ sgn α β ε T N):=by
  classical
  let A:=fun i=>(B i).asPreparedPiece
  choose Ti hTi Li hLi Ci hCi hlocal using fun i:Fin p.n=>
    (B i).positive_local_coupled_estimates hg hΩ hη hηδ hη8
  obtain ⟨Tf,hTf,Cf,hCf,hfull⟩:=p.finite_tail_integral_compare A hg hΩ
    (fun i=>(A i).P.logFieldEnergy Γ)
    (fun i=>(A i).P.logFieldEnergy_nonneg Γ)
    (fun i _ hs=>(A i).logFieldEnergy_continuousOn hg hΩ hs)
    (p.partition_tail_lintegral_compare A hg hΩ)
  obtain ⟨Tu,hTu,Cu,hCu,hcurv⟩:=p.finite_tail_integral_compare A hg hΩ
    (fun i=>(A i).P.logCurvatureEnergy Γ)
    (fun i=>(A i).P.logCurvatureEnergy_nonneg Γ)
    (fun i _ hs=>(A i).P.logCurvatureEnergy_continuousOn hg hΩ (A i).periodic hs)
    (p.partition_tail_curvature_compare A hg hΩ)
  let T₀:=Tf+Tu+∑ i:Fin p.n,Ti i
  let Lmin:=1+∑ i:Fin p.n,Li i
  let C:=1+Cf+Cu+∑ i:Fin p.n,Ci i
  have hT₀:0≤T₀:=add_nonneg (add_nonneg hTf hTu) (Finset.sum_nonneg fun i _=>hTi i)
  have hLmin:1≤Lmin:=le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hLi i))
  have hC:1≤C:=by
    have hsum:0≤∑ i:Fin p.n,Ci i:=Finset.sum_nonneg fun i _=>zero_le_one.trans (hCi i)
    unfold C;linarith
  have hTf':Tf≤T₀:=by
    have hsum:0≤∑ i:Fin p.n,Ti i:=Finset.sum_nonneg fun i _=>hTi i
    unfold T₀;linarith
  have hTu':Tu≤T₀:=by
    have hsum:0≤∑ i:Fin p.n,Ti i:=Finset.sum_nonneg fun i _=>hTi i
    unfold T₀;linarith
  have hTi'(i:Fin p.n):Ti i≤T₀:=
    (Finset.single_le_sum (fun j _=>hTi j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (add_nonneg hTf hTu))
  have hLi'(i:Fin p.n):Li i≤Lmin:=
    (Finset.single_le_sum (fun j _=>zero_le_one.trans (hLi j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hCi'(i:Fin p.n):Ci i≤C:=
    (Finset.single_le_sum (fun j _=>zero_le_one.trans (hCi j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by linarith))
  have hCf':Cf≤C:=by
    have hsum:0≤∑ i:Fin p.n,Ci i:=Finset.sum_nonneg fun i _=>zero_le_one.trans (hCi i)
    unfold C;linarith
  have hCu':Cu≤C:=by
    have hsum:0≤∑ i:Fin p.n,Ci i:=Finset.sum_nonneg fun i _=>zero_le_one.trans (hCi i)
    unfold C;linarith
  obtain ⟨L,hL,D,hD,habs⟩:=subsonic_cover_absorb C Lmin hC hLmin
  have hL1:1≤L:=hLmin.trans hL
  refine ⟨T₀,hT₀,L,hL1,D,hD,?_⟩
  intro T hT α β ε hα hβ hε hβP hfloor N hN sgn hs
  let w:=cutoffPhaseWeight α β ε T N
  let a:=subsonicLogSlope α β ε
  let zW:=fun t=>a t*w t
  let X:=fun i=>(A i).fullTailMass Γ sgn T w
  let Xχ:=fun i=>(A i).weightedFullTailMass Γ sgn T w
  let U:=fun i=>(A i).curvatureTailMass Γ sgn T w
  let Uχ:=fun i=>(A i).weightedCurvatureTailMass Γ sgn T w
  let Z:=fun i=>(A i).curvatureTailMass Γ sgn T zW
  let Zχ:=fun i=>(A i).weightedCurvatureTailMass Γ sgn T zW
  let R:=fun i=>(A i).tailBoundaryEnergy Γ sgn α β ε T N
  have hw0:∀ t,0≤w t:=cutoffPhaseWeight_nonneg _ _ _ _ _
  have hwz:∀ t>(N:ℝ),w t=0:=fun t ht=>cutoffPhaseWeight_zero_upper _ _ _ _ _ ht
  have hwc:Continuous w:=(cutoffPhaseWeight_smooth _ _ _ _ _ hε).continuous
  have ha0:∀ t,0≤a t:=fun t=>(subsonicLogSlope_bounds (t:=t) hα hβ hε.le).1.le
  have hac:Continuous a:=by
    unfold a subsonicLogSlope
    exact (continuous_const.mul Real.continuous_exp).add
      ((continuous_const.mul Real.continuous_exp).div
        (continuous_const.add (continuous_const.mul Real.continuous_exp))
        (fun t=>(subsonicLog_den_pos (t:=t) hε.le).ne'))
  have hz0:∀ t,0≤zW t:=fun t=>mul_nonneg (ha0 t) (hw0 t)
  have hzc:Continuous zW:=hac.mul hwc
  have hzz:∀ t>(N:ℝ),zW t=0:=fun t ht=>by simp [zW,hwz t ht]
  have hX(i:Fin p.n):0≤X i:=integral_nonneg fun z=>mul_nonneg (hw0 _) ((A i).P.logFieldEnergy_nonneg Γ sgn z)
  have hXχ(i:Fin p.n):0≤Xχ i:=integral_nonneg fun z=>mul_nonneg (mul_nonneg (hw0 _) (sq_nonneg _)) ((A i).P.logFieldEnergy_nonneg Γ sgn z)
  have hU(i:Fin p.n):0≤U i:=integral_nonneg fun z=>mul_nonneg (hw0 _) ((A i).P.logCurvatureEnergy_nonneg Γ sgn z)
  have hUχ(i:Fin p.n):0≤Uχ i:=integral_nonneg fun z=>mul_nonneg (mul_nonneg (hw0 _) (sq_nonneg _)) ((A i).P.logCurvatureEnergy_nonneg Γ sgn z)
  have hZ(i:Fin p.n):0≤Z i:=integral_nonneg fun z=>mul_nonneg (hz0 _) ((A i).P.logCurvatureEnergy_nonneg Γ sgn z)
  have hZχ(i:Fin p.n):0≤Zχ i:=integral_nonneg fun z=>mul_nonneg (mul_nonneg (hz0 _) (sq_nonneg _)) ((A i).P.logCurvatureEnergy_nonneg Γ sgn z)
  have hR(i:Fin p.n):0≤R i:=(A i).tailBoundaryEnergy_nonneg Γ sgn α β ε T N
  choose P hP Q hQ hest using fun i:Fin p.n=>hlocal i T ((hTi' i).trans hT) L ((hLi' i).trans hL)
    α β ε hα hβ hε hβP hfloor N hN sgn hs
  have hcmpX:(∑ i:Fin p.n,X i)≤C*(∑ i:Fin p.n,Xχ i):=
    (hfull T (hTf'.trans hT) N w hwc hw0 hwz sgn hs).trans
      (mul_le_mul_of_nonneg_right hCf' (Finset.sum_nonneg fun i _=>hXχ i))
  have hcmpU:(∑ i:Fin p.n,U i)≤C*(∑ i:Fin p.n,Uχ i):=
    (hcurv T (hTu'.trans hT) N w hwc hw0 hwz sgn hs).trans
      (mul_le_mul_of_nonneg_right hCu' (Finset.sum_nonneg fun i _=>hUχ i))
  have hcmpZ:(∑ i:Fin p.n,Z i)≤C*(∑ i:Fin p.n,Zχ i):=
    (hcurv T (hTu'.trans hT) N zW hzc hz0 hzz sgn hs).trans
      (mul_le_mul_of_nonneg_right hCu' (Finset.sum_nonneg fun i _=>hZχ i))
  have hPsum:(∑ i:Fin p.n,P i)≤C*((∑ i:Fin p.n,X i)+(∑ i:Fin p.n,R i)+(∑ i:Fin p.n,Z i)):=by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>(hest i).1.trans (mul_le_mul_of_nonneg_right (hCi' i)
      (add_nonneg (add_nonneg (hX i) (hR i)) (hZ i)))
  have hQsum:(∑ i:Fin p.n,Q i)≤C*((∑ i:Fin p.n,X i)+(∑ i:Fin p.n,R i)):=by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>(hest i).2.1.trans (mul_le_mul_of_nonneg_right (hCi' i) (add_nonneg (hX i) (hR i)))
  have hL0:0<L:=by linarith
  have hXsum:(∑ i:Fin p.n,Xχ i)≤C*((∑ i:Fin p.n,P i)/L+(∑ i:Fin p.n,Q i)/L^2+
      (∑ i:Fin p.n,U i)+(∑ i:Fin p.n,R i)):=by
    rw [←Finset.sum_div,←Finset.sum_div,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>(hest i).2.2.1.trans (mul_le_mul_of_nonneg_right (hCi' i)
      (add_nonneg (add_nonneg (add_nonneg (div_nonneg (hP i) hL0.le)
        (div_nonneg (hQ i) (sq_nonneg _))) (hU i)) (hR i)))
  have hUsum:(∑ i:Fin p.n,Uχ i)≤(∑ i:Fin p.n,P i)/L^3:=by
    rw [←Finset.sum_div]
    exact Finset.sum_le_sum fun i _=>(hest i).2.2.2.1
  have hZsum:(∑ i:Fin p.n,Zχ i)≤(∑ i:Fin p.n,P i)/L^2:=by
    rw [←Finset.sum_div]
    exact Finset.sum_le_sum fun i _=>(hest i).2.2.2.2
  exact habs _ _ _ _ _ _ _ _ _
    (Finset.sum_nonneg fun i _=>hX i) (Finset.sum_nonneg fun i _=>hXχ i)
    (Finset.sum_nonneg fun i _=>hU i) (Finset.sum_nonneg fun i _=>hUχ i)
    (Finset.sum_nonneg fun i _=>hZ i) (Finset.sum_nonneg fun i _=>hZχ i)
    (Finset.sum_nonneg fun i _=>hP i) (Finset.sum_nonneg fun i _=>hQ i)
    (Finset.sum_nonneg fun i _=>hR i) hcmpX hcmpU hcmpZ hPsum hQsum hXsum hUsum hZsum

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
