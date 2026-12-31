module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RegularMetricPaths
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # A distance-realizing path cannot have a corner in the regular metric

The straight coordinate chord between two nearby points is an admissible
competitor in the original convex orbit rectangle. Its sharply scaled
length upper bound, divided by the time step, converges to the norm of
the difference of the two outgoing unit tangent vectors. The exact
distance lower bound forces these vectors to be antipodal. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def flatNorm (μ:ℝ) (v:Plane) := Real.sqrt ((μ*v.1)^2+v.2^2)

theorem flatNorm_continuous (μ:ℝ) : Continuous (flatNorm μ) :=
  (((continuous_const.mul continuous_fst).pow 2).add (continuous_snd.pow 2)).sqrt

theorem flatNorm_smul (μ:ℝ) (c:ℝ) (v:Plane) (hc:0≤c) :
    flatNorm μ (c•v)=c*flatNorm μ v := by
  unfold flatNorm
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show (μ*(c*v.1))^2+(c*v.2)^2=c^2*((μ*v.1)^2+v.2^2) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

/-- The sharp local upper bound on distance by the length of the actual
straight segment, with the density bound only needed on that segment. -/
theorem straight_chord_distance {μ:ℝ} {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hF:ContinuousOn (completionDensity F) D)
    {x y:Plane} (hx:x∈D) (hy:y∈D) {C:ℝ}
    (bound:∀r∈Icc (0:ℝ) 1,|completionDensity F (x+r•(y-x))|≤C) :
    finiteAreaDistance μ F D x y≤C*flatNorm μ (y-x) := by
  let β:=fun t:ℝ=>x+t•(y-x)
  have reg(t:ℝ):ContDiffAt ℝ 1 β t:=contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have image:MapsTo β (Icc (0:ℝ) 1) D := by
    intro t ht
    have E:β t=(1-t)•x+t•y:=by dsimp [β];module
    rw [E]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have d(t:ℝ):HasDerivAt β (y-x) t:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (y-x)).const_add x
  have L:=areaDistance_le (HasAreaChain.arc (μ:=μ) (F:=F) β (fun t _=>reg t) image)
  have e0:β 0=x:=by simp [β]
  have e1:β 1=y:=by simp [β]
  rw [e0,e1,areaArcLength_eq_integral μ F hF (fun t _=>reg t) image] at L
  have H:=speed_continuous μ F hF (fun t _=>reg t) image
  have A: (∫ t in (0:ℝ)..1,areaSpeed μ F (β t) (deriv β t))≤C*flatNorm μ (y-x) := by
    calc _ ≤ ∫ (_t:ℝ) in 0..1,C*flatNorm μ (y-x) := by
          apply intervalIntegral.integral_mono_on zero_le_one (H.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const
          intro t ht
          rw [(d t).deriv]
          exact mul_le_mul_of_nonneg_right (bound t ht) (Real.sqrt_nonneg _)
         _ = _ := by simp
  have B:=L.trans (ENNReal.ofReal_le_ofReal A)
  have K:=ENNReal.toReal_mono ENNReal.ofReal_ne_top B
  have C0:0≤C:=(abs_nonneg _).trans (bound 0 (left_mem_Icc.2 zero_le_one))
  rwa [ENNReal.toReal_ofReal (show 0≤C*flatNorm μ (y-x) from mul_nonneg C0 (Real.sqrt_nonneg _))] at K

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

theorem isometry_two_rays_antipodal {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hF:ContinuousOn (completionDensity F) D) (hp:p∈D)
    (pos:0<F.axial p) (same:a p=F.k p) {I:Set ℝ} (hI:IsOpen I)
    {γ:ℝ→Plane} (image:MapsTo γ I D)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t:ℝ}(ht:t∈I) {δ:ℝ}(d0:0<δ) {u v:Plane}
    (hu:conformalAreaPair μ a p u u=1) (hv:conformalAreaPair μ a p v v=1)
    (rays:∀s∈Ioo (0:ℝ) δ,γ (t+s)=N.exp (s•u) ∧ γ (t-s)=N.exp (s•v)) :
    u+v=0 := by
  let c:=Real.exp (a p)
  have cp:0<c:=Real.exp_pos _
  have cE:|completionDensity F p|=c := by
    unfold completionDensity
    rw [abs_of_nonneg (mul_nonneg pos.le (Real.exp_nonneg _))]
    dsimp [c]
    rw [same]
    change F.axial p*Real.exp (F.conformal p)=Real.exp (F.conformal p+Real.log (F.axial p))
    rw [Real.exp_add,Real.exp_log pos];ring
  have zS:(0:Plane)∈N.exp.source := by rw [N.source];exact mem_ball_self N.positive
  have de(w:Plane):HasDerivAt (fun s:ℝ=>N.exp (s•w)) w 0 := by
    have h:=((N.smooth.contDiffAt (N.exp.open_source.mem_nhds zS)).differentiableAt (by simp)).hasFDerivAt
    have h' : HasFDerivAt N.exp (ContinuousLinearMap.id ℝ Plane) (0:Plane) := by
      rw [←N.derivative];exact h
    have hw:HasDerivAt (fun s:ℝ=>s•w) w 0:=by simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    have h'' : HasFDerivAt N.exp (ContinuousLinearMap.id ℝ Plane) ((0:ℝ)•w) := by simpa only [zero_smul] using h'
    have T:=h''.comp_hasDerivAt 0 hw
    simpa only [ContinuousLinearMap.id_apply,Function.comp_def] using T
  have raylim(w:Plane):
      Tendsto (fun s:ℝ=>s⁻¹•(N.exp (s•w)-p)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa only [zero_add,zero_smul,N.base] using (de w).tendsto_slope_zero_right
  let z:=fun s:ℝ=>s⁻¹•(N.exp (s•u)-N.exp (s•v))
  have limZ:Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (u-v)) := by
    have h: z=fun s:ℝ=>s⁻¹•(N.exp (s•u)-p)-s⁻¹•(N.exp (s•v)-p):=by
      funext s;dsimp [z];rw [←smul_sub];abel
    rw [h];exact (raylim u).sub (raylim v)
  have limNorm:Tendsto (fun s=>flatNorm μ (z s)) (𝓝[>] (0:ℝ)) (𝓝 (flatNorm μ (u-v))) :=
    (flatNorm_continuous μ).continuousAt.tendsto.comp limZ
  have all(ε:ℝ)(e0:0<ε):2≤(c+ε)*flatNorm μ (u-v) := by
    have N0 : {x:Plane | |completionDensity F x| < c+ε}∈𝓝[D] p :=
      (hF.abs p hp).tendsto.eventually (eventually_lt_nhds (show |completionDensity F p|<c+ε by rw [cE];linarith))
    obtain ⟨U,U0,HU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp N0
    obtain ⟨r,r0,br⟩:=Metric.mem_nhds_iff.mp U0
    have bpos(w:Plane):∀ᶠ s in 𝓝[>] (0:ℝ),N.exp (s•w)∈ball p r := by
      have hc:ContinuousAt (fun s:ℝ=>N.exp (s•w)) 0:=(de w).continuousAt
      have E:N.exp ((0:ℝ)•w)=p:=by simp [N.base]
      exact (hc.tendsto.eventually (show ball p r∈𝓝 (N.exp ((0:ℝ)•w)) by rw [E];exact ball_mem_nhds p r0)).filter_mono nhdsWithin_le_nhds
    have Ipos : ∀ᶠ s in 𝓝[>] (0:ℝ),t+s∈I ∧ t-s∈I := by
      have A:ContinuousAt (fun s:ℝ=>t+s) 0:=continuous_const.add continuous_id |>.continuousAt
      have B:ContinuousAt (fun s:ℝ=>t-s) 0:=continuous_const.sub continuous_id |>.continuousAt
      have D1:=A.preimage_mem_nhds (show I∈𝓝 (t+0) by simpa using hI.mem_nhds ht)
      have D2:=B.preimage_mem_nhds (show I∈𝓝 (t-0) by simpa using hI.mem_nhds ht)
      have H:∀ᶠ s in 𝓝 (0:ℝ),t+s∈I ∧ t-s∈I:=inter_mem D1 D2
      exact H.filter_mono nhdsWithin_le_nhds
    have small : ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 δ :=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds d0).filter_mono nhdsWithin_le_nhds)
    have bd : ∀ᶠ s in 𝓝[>] (0:ℝ),2≤(c+ε)*flatNorm μ (z s) := by
      filter_upwards [small,Ipos,bpos u,bpos v] with s hs hi bu bv
      let x:=N.exp (s•v)
      let y:=N.exp (s•u)
      have E:=rays s hs
      have ex:γ (t-s)=x:=E.2
      have ey:γ (t+s)=y:=E.1
      have hx:x∈D:=by rw [←ex];exact image hi.2
      have hy:y∈D:=by rw [←ey];exact image hi.1
      have chord(r':ℝ)(hr':r'∈Icc (0:ℝ) 1):x+r'•(y-x)∈U∩D := by
        have A:x+r'•(y-x)=(1-r')•x+r'•y:=by module
        have HB: (1-r')•x+r'•y∈ball p r :=
          (convex_ball p r) bv bu (sub_nonneg.mpr hr'.2) hr'.1 (by ring)
        have HD: (1-r')•x+r'•y∈D :=hD hx hy (sub_nonneg.mpr hr'.2) hr'.1 (by ring)
        exact ⟨br (A.symm ▸ HB),A.symm ▸ HD⟩
      have Q:=straight_chord_distance (μ:=μ) hD hF hx hy (C:=c+ε) (fun r' hr'=> (HU (chord r' hr')).le)
      have M:finiteAreaDistance μ F D x y=2*s := by
        rw [←ex,←ey,isom _ hi.2 _ hi.1,abs_of_nonpos (by linarith only [hs.1])]
        ring
      have S: y-x=s•z s := by dsimp [z,x,y];rw [smul_smul,mul_inv_cancel₀ hs.1.ne',one_smul]
      rw [M,S,flatNorm_smul μ s (z s) hs.1.le] at Q
      exact le_of_mul_le_mul_left (show s*2≤s*((c+ε)*flatNorm μ (z s)) by linarith only [Q]) hs.1
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul limNorm) bd
  have limE:Tendsto (fun ε:ℝ=>(c+ε)*flatNorm μ (u-v)) (𝓝[>] (0:ℝ)) (𝓝 (c*flatNorm μ (u-v))) := by
    have H:ContinuousAt (fun ε:ℝ=>(c+ε)*flatNorm μ (u-v)) 0:=
      ((continuous_const.add continuous_id).mul continuous_const).continuousAt
    simpa only [add_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  have positiveE:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),0<ε:=self_mem_nhdsWithin
  have hd:2≤c*flatNorm μ (u-v) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds limE (positiveE.mono fun ε hε=>all ε hε)
  have sq : 4≤conformalAreaPair μ a p (u-v) (u-v) := by
    have E:conformalAreaPair μ a p (u-v) (u-v)=(c*flatNorm μ (u-v))^2 := by
      unfold flatNorm c
      rw [mul_pow,Real.sq_sqrt (by positivity),←Real.exp_nat_mul,pair_eval]
      norm_num;ring
    rw [E]
    nlinarith only [hd,mul_nonneg (show 0≤c*flatNorm μ (u-v) by unfold flatNorm;positivity) (sub_nonneg.mpr hd)]
  have parallelogram:conformalAreaPair μ a p (u+v) (u+v)+conformalAreaPair μ a p (u-v) (u-v)=4 := by
    simp only [pair_eval,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hu hv ⊢
    linear_combination 2*hu+2*hv
  by_contra zne
  have P:=conformalAreaPair_positive hm a p (u+v) zne
  linarith only [P,sq,parallelogram]

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
