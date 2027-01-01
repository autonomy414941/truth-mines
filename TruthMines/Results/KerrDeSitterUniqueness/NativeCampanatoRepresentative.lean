/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCampanatoBallMeans
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic

/-! # Local Campanato representative in actual dimension three

This is the square-oscillation case of Ambrosio, 2009–10 PDE notes,
Theorem 8.9. The means are genuine closed-ball Lebesgue averages.
Dyadic means converge at every point of the smaller ball; their
limit is Hölder by nested-ball comparisons and agrees almost
everywhere with the original function by the differentiation theorem.
No gradient PDE or weak Schauder conclusion is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

abbrev E3:=EuclideanSpace ℝ (Fin 3)

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def ballUnitVolume3:ℝ:=Real.pi*4/3

private theorem ballUnitVolume3_pos:0<ballUnitVolume3:=by unfold ballUnitVolume3;positivity

private theorem ballVolume3_real {x:E3}{r:ℝ}(hr:0≤r):
    volume.real (closedBall x r)=ballUnitVolume3*r^3:=by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
  unfold ballUnitVolume3
  ring

private theorem ballMean_dist_of_oscillation {f:E3→F}{x y:E3}{r s M α:ℝ}
    (hs:0<s)(hM:0≤M)(hcomp:s/2≤r)
    (hsub:closedBall x r⊆closedBall y s)
    (hf:MemLp f 2 (volume.restrict (closedBall y s)))
    (hosc:ballL2Oscillation f y s≤M*s^(3+2*α)):
    dist (ballL2Mean f x r) (ballL2Mean f y s)≤
      Real.sqrt (8*M/ballUnitVolume3)*s^α:=by
  have hr:0<r:=lt_of_lt_of_le (by positivity) hcomp
  have B:= (ballL2Mean_distance_sq hsub hf).trans hosc
  rw [ballVolume3_real hr.le] at B
  let d:=dist (ballL2Mean f x r) (ballL2Mean f y s)
  have hd:0≤d:=dist_nonneg
  rw [←dist_eq_norm] at B
  have hcube:s^3/8≤r^3:=by
    have J:=pow_le_pow_left₀ (by positivity:s/2≥0) hcomp 3
    nlinarith
  have hleft:ballUnitVolume3*s^3/8*d^2≤M*s^(3+2*α):=
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hcube ballUnitVolume3_pos.le]) (sq_nonneg d)).trans B
  have hpow:s^(3+2*α)=s^3*(s^α)^2:=by
    rw [Real.rpow_add hs,show 2*α=α*2 by ring,Real.rpow_mul hs.le]
    norm_num
  have hd2:d^2≤(8*M/ballUnitVolume3)*(s^α)^2:=by
    apply (mul_le_mul_iff_left₀ (show 0<ballUnitVolume3*s^3/8 by exact div_pos (mul_pos ballUnitVolume3_pos (pow_pos hs _)) (by norm_num))).mp
    rw [hpow] at hleft
    calc
      _≤M*s^3*(s^α)^2:=by nlinarith [hleft]
      _=_:=by field_simp [ballUnitVolume3_pos.ne']
  have hK:0≤8*M/ballUnitVolume3:=div_nonneg (mul_nonneg (by norm_num) hM) ballUnitVolume3_pos.le
  have hKsq: (Real.sqrt (8*M/ballUnitVolume3)*s^α)^2=(8*M/ballUnitVolume3)*(s^α)^2:=by
    rw [mul_pow,Real.sq_sqrt hK]
  change d≤_
  nlinarith [Real.sqrt_nonneg (8*M/ballUnitVolume3),Real.rpow_nonneg hs.le α,
    mul_nonneg (Real.sqrt_nonneg (8*M/ballUnitVolume3)) (Real.rpow_nonneg hs.le α)]

private theorem halfPower_radius {T α:ℝ}(hT:0<T)(n:ℕ):
    ((1/2:ℝ)^n*T)^α=T^α*((1/2:ℝ)^α)^n:=by
  rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hT.le]
  have E:(((1/2:ℝ)^n)^α)=((1/2:ℝ)^α)^n:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(1/2:ℝ)),mul_comm,
      Real.rpow_mul (by norm_num:0≤(1/2:ℝ)),Real.rpow_natCast]
  rw [E,mul_comm]

/-- A local Hilbert-valued square Campanato estimate produces an
actual Hölder representative on a smaller closed ball. All source
oscillations are unnormalized Lebesgue integrals over genuine balls.
The domain margin permits the same nested-ball proof at every center. -/
theorem campanato_ball_holder_representative_three_uniform
    {R α M:ℝ}(hR:0<R)(hα:0<α)(_hα1:α≤1)(hM:0≤M):
    ∃D≥0,∃H:ℝ≥0,∀(x₀:E3)(f:E3→F),
      MemLp f 2 (volume.restrict (closedBall x₀ (5*R)))→
      (∀ x ∈ closedBall x₀ R, ∀ (r : ℝ), 0 < r → r ≤ 4*R →
        ballL2Oscillation f x r≤M*r^(3+2*α))→
      ∃g:E3→F,g=ᵐ[volume.restrict (closedBall x₀ R)]f∧
        HolderOnWith H ⟨α,hα.le⟩ g (closedBall x₀ R) ∧
        ∀ x ∈ closedBall x₀ R, ∀ {r : ℝ}, 0 < r → r ≤ 4*R →
          dist (g x) (ballL2Mean f x r)≤D*r^α:=by
  classical
  let τ:ℝ:=(1/2:ℝ)^α
  let K:=Real.sqrt (8*M/ballUnitVolume3)
  have hτ:0<τ:=Real.rpow_pos_of_pos (by norm_num) _
  have hτ1:τ<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hK:0≤K:=Real.sqrt_nonneg _
  let D:ℝ:=2^α*(K+K/(1-τ))
  have hD:0≤D:=by dsimp [D];positivity
  let H:ℝ:=D*2^α+K*2^α+D
  have hH:0≤H:=by dsimp [H];positivity
  let Hnn:ℝ≥0:=⟨H,hH⟩
  refine ⟨D,hD,Hnn,?_⟩
  intro x₀ f hf hO
  let T:=4*R
  let S:=closedBall x₀ R
  let L:=closedBall x₀ (5*R)
  let δ:=fun n:ℕ=>(1/2:ℝ)^n*T
  let B:=K*T^α
  have hT:0<T:=by dsimp [T];positivity
  have hB:0≤B:=mul_nonneg hK (Real.rpow_nonneg hT.le _)
  have hδ(n:ℕ):0<δ n:=mul_pos (pow_pos (by norm_num) _) hT
  have hδT(n:ℕ):δ n≤T:=mul_le_of_le_one_left hT.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hδsucc(n:ℕ):δ (n+1)=δ n/2:=by dsimp [δ];rw [pow_succ];ring
  have hδ0:δ 0=T:=by simp [δ]
  have hδlim:Tendsto δ atTop (𝓝 0):=by
    simpa [δ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_const T
  have hsub{x:E3}(hx:x∈S){r:ℝ}(hr:r≤T):closedBall x r⊆L:=by
    intro z hz
    rw [mem_closedBall] at hx hz ⊢
    exact (dist_triangle z x x₀).trans (by dsimp [T] at hr;linarith)
  have hlocal{x:E3}(hx:x∈S){r:ℝ}(hr:r≤T):
      MemLp f 2 (volume.restrict (closedBall x r)):=hf.mono_measure (Measure.restrict_mono (hsub hx hr) le_rfl)
  let means:=fun x:E3=>fun n:ℕ=>ballL2Mean f x (δ n)
  have hstep(x:E3)(hx:x∈S)(n:ℕ):dist (means x n) (means x (n+1))≤B*τ^n:=by
    rw [dist_comm]
    have H:=ballMean_dist_of_oscillation (hδ n) hM
      (show δ n/2≤δ (n+1) by rw [hδsucc])
      (closedBall_subset_closedBall (by rw [hδsucc]; linarith [hδ n]))
      (hlocal hx (hδT n)) (hO x hx _ (hδ n) (hδT n))
    change dist (means x (n+1)) (means x n)≤B*τ^n
    refine H.trans_eq ?_
    change K*(δ n)^α=B*τ^n
    rw [halfPower_radius hT]
    unfold B τ
    ring
  have hCauchy(x:E3)(hx:x∈S):CauchySeq (means x):=
    cauchySeq_of_le_geometric τ B hτ1 (hstep x hx)
  have hExist(x:E3)(hx:x∈S):∃v:F,Tendsto (means x) atTop (𝓝 v):=
    cauchySeq_tendsto_of_complete (hCauchy x hx)
  let g:=fun x:E3=>if hx:x∈S then Classical.choose (hExist x hx) else 0
  have hglim(x:E3)(hx:x∈S):Tendsto (means x) atTop (𝓝 (g x)):=by
    rw [show g x=Classical.choose (hExist x hx) by simp [g,hx]]
    exact Classical.choose_spec (hExist x hx)
  have hTail(x:E3)(hx:x∈S)(n:ℕ):dist (means x n) (g x)≤B*τ^n/(1-τ):=
    dist_le_of_le_geometric_of_tendsto τ B hτ1 (hstep x hx) (hglim x hx) n
  have hmean(x:E3)(hx:x∈S){r:ℝ}(hr:0<r)(hrT:r≤T):
      dist (g x) (ballL2Mean f x r)≤D*r^α:=by
    obtain ⟨n,hn1,hn2⟩:=exists_nat_pow_near_of_lt_one (div_pos hr hT)
      ((div_le_one hT).2 hrT) (by norm_num:0<(1/2:ℝ)) (by norm_num)
    have hnr:r≤δ n:=(div_le_iff₀ hT).mp hn2
    have hnr':δ (n+1)<r:=(lt_div_iff₀ hT).mp hn1
    have hnratio:δ n/2≤r:=by rw [←hδsucc];exact hnr'.le
    have H:=ballMean_dist_of_oscillation (hδ n) hM hnratio
      (closedBall_subset_closedBall hnr) (hlocal hx (hδT n)) (hO x hx _ (hδ n) (hδT n))
    have Htail:=hTail x hx n
    have hTailEq:B*τ^n=K*(δ n)^α:=by rw [halfPower_radius hT];unfold B τ;ring
    rw [hTailEq] at Htail
    have hpow:(δ n)^α≤2^α*r^α:=by
      rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) hr.le]
      exact Real.rpow_le_rpow (hδ n).le (by linarith) hα.le
    calc
      _≤dist (g x) (means x n)+dist (means x n) (ballL2Mean f x r):=dist_triangle _ _ _
      _≤K*(δ n)^α/(1-τ)+K*(δ n)^α:=by
        rw [dist_comm (g x),dist_comm (means x n) (ballL2Mean f x r)]
        exact add_le_add Htail H
      _=(K+K/(1-τ))*(δ n)^α:=by ring
      _≤D*r^α:=by
        have J:=mul_le_mul_of_nonneg_left hpow (show 0≤K+K/(1-τ) by positivity)
        dsimp [D]
        nlinarith [J]
  have hdist(x:E3)(hx:x∈S)(y:E3)(hy:y∈S):dist (g x) (g y)≤H*(dist x y)^α:=by
    by_cases hxy:x=y
    · subst y
      rw [dist_self]
      exact mul_nonneg hH (Real.rpow_nonneg (by norm_num) _)
    let d:=dist x y
    have hd:0<d:=dist_pos.mpr hxy
    have hdT:2*d≤T:=by
      have A:=dist_triangle_right x y x₀
      change dist x x₀≤R at hx
      change dist y x₀≤R at hy
      dsimp [d,T];linarith
    have hinc:closedBall y d⊆closedBall x (2*d):=by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      exact (dist_triangle z y x).trans (by rw [dist_comm y x];dsimp [d] at *;linarith)
    have Hd:=ballMean_dist_of_oscillation (show 0<2*d by positivity) hM
      (show 2*d/2≤d by linarith) hinc (hlocal hx hdT)
      (hO x hx _ (by positivity) hdT)
    have Hx:=hmean x hx (show 0<2*d by positivity) hdT
    have Hy:=hmean y hy hd (by linarith)
    rw [dist_comm] at Hy
    calc
      _≤dist (g x) (ballL2Mean f x (2*d))+
        (dist (ballL2Mean f x (2*d)) (ballL2Mean f y d)+dist (ballL2Mean f y d) (g y)):=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _≤D*(2*d)^α+(K*(2*d)^α+D*d^α):=by
        rw [dist_comm (ballL2Mean f x (2*d)) (ballL2Mean f y d)]
        exact add_le_add Hx (add_le_add Hd Hy)
      _=H*d^α:=by rw [Real.mul_rpow (by norm_num) hd.le];unfold H;ring
  let fcut:=L.indicator f
  let :IsFiniteMeasure (volume.restrict L):=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hfc:Integrable fcut volume:=(integrable_indicator_iff measurableSet_closedBall).2 (hf.integrable (by norm_num))
  have hdiff:=IsUnifLocDoublingMeasure.ae_tendsto_average (volume:Measure E3) hfc.locallyIntegrable 1
  have hAE:g=ᵐ[volume.restrict S] f:=by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae hdiff] with x hx hdif
    have hδwithin:Tendsto δ atTop (𝓝[>] (0:ℝ)):=
      tendsto_nhdsWithin_iff.mpr ⟨hδlim,Eventually.of_forall hδ⟩
    have J:=hdif (fun _:ℕ=>x) δ hδwithin (Eventually.of_forall fun n=>by simp [(hδ n).le])
    have E(n:ℕ):average (volume.restrict (closedBall x (δ n))) fcut=means x n:=by
      apply average_congr
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact indicator_of_mem (hsub hx (hδT n) hz) f
    have Hconv:Tendsto (means x) atTop (𝓝 (fcut x)):=J.congr (fun n=>E n)
    have he:=tendsto_nhds_unique (hglim x hx) Hconv
    exact he.trans (indicator_of_mem (hsub hx (hδT 0) (by simp [(hδ 0).le])) f)
  refine ⟨g,hAE,?_,hmean⟩
  intro x hx y hy
  rw [edist_nndist,edist_nndist]
  change (↑(nndist (g x) (g y)):ℝ≥0∞)≤(↑Hnn:ℝ≥0∞)*(↑(nndist x y):ℝ≥0∞)^α
  rw [←ENNReal.coe_rpow_of_nonneg _ hα.le,←ENNReal.coe_mul,ENNReal.coe_le_coe]
  have J:=hdist x hx y hy
  change _≤(Hnn:ℝ)*(dist x y)^α at J
  exact_mod_cast J


/-- The original qualitative representative interface, specialized
from the same quantitative mean and Hölder estimates. -/
theorem campanato_ball_holder_representative_three
    {R α M:ℝ}(hR:0<R)(hα:0<α)(_hα1:α≤1)(hM:0≤M)
    (x₀:E3)(f:E3→F)
    (hf:MemLp f 2 (volume.restrict (closedBall x₀ (5*R))))
    (hO : ∀ x ∈ closedBall x₀ R, ∀ (r : ℝ), 0 < r → r ≤ 4*R →
      ballL2Oscillation f x r ≤ M*r^(3+2*α)):
    ∃g:E3→F, g=ᵐ[volume.restrict (closedBall x₀ R)] f∧
      ∃H:ℝ≥0,HolderOnWith H ⟨α,hα.le⟩ g (closedBall x₀ R):=by
  obtain ⟨D,hD,H,Rep⟩:=campanato_ball_holder_representative_three_uniform
    (F:=F) hR hα _hα1 hM
  obtain ⟨g,hg,hgH,_⟩:=Rep x₀ f hf hO
  exact ⟨g,hg,H,hgH⟩

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
