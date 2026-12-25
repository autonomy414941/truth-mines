module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Compact Cauchy coefficient arrays and Vitali convergence

A uniformly bounded holomorphic family on a common closed disk
has compact normalized Cauchy coefficient arrays. A real segment
determines every analytic subsequential limit by the identity principle.
This disk version of the classical Vitali--Porter theorem works for
countably generated directed filters and gives uniform convergence
on each smaller closed disk. It is used below for the genuine
finite-volume Wilson local expectations.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal ENNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

private def cauchyCoeff (f : ℂ→ℂ) (R : ℝ≥0) (k : ℕ) : ℂ :=
  cauchyPowerSeries f 0 R k (fun _=>(R:ℝ))

private theorem norm_cauchyCoeff_le (f : ℂ→ℂ) (R : ℝ≥0) (hR : 0<R)
    (C : ℝ) (hC : 0≤C) (hb : ∀ z∈closedBall (0:ℂ) (R:ℝ),‖f z‖≤C) (k : ℕ) :
    ‖cauchyCoeff f R k‖≤C := by
  have hR' : (0:ℝ)<R := by exact_mod_cast hR
  have hR0 : (R:ℝ)≠0 := hR'.ne'
  have hi : ‖∫ θ in (0:ℝ)..2*Real.pi,‖f (circleMap 0 R θ)‖‖≤C*(2*Real.pi) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*Real.pi) (C:=C)
      (f:=fun θ=>‖f (circleMap 0 (R:ℝ) θ)‖) (fun θ _=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
        exact hb _ (sphere_subset_closedBall (circleMap_mem_sphere 0 R.coe_nonneg θ)))
    simpa [abs_of_nonneg Real.two_pi_pos.le] using h
  have hI : (∫ θ in (0:ℝ)..2*Real.pi,‖f (circleMap 0 R θ)‖)≤C*(2*Real.pi) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hi)
  have hcoeff : ‖cauchyPowerSeries f 0 (R:ℝ) k‖≤C*((R:ℝ)⁻¹)^k := by
    refine (norm_cauchyPowerSeries_le f 0 (R:ℝ) k).trans ?_
    rw [abs_of_nonneg R.coe_nonneg]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _≤(2*Real.pi)⁻¹*(C*(2*Real.pi)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _=C := by field_simp
  calc
    _≤‖cauchyPowerSeries f 0 (R:ℝ) k‖*(R:ℝ)^k := by
      simpa [cauchyCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R.coe_nonneg] using
        ((cauchyPowerSeries f 0 (R:ℝ) k).le_opNorm (fun _=>(R:ℝ)))
    _≤C*((R:ℝ)⁻¹)^k*(R:ℝ)^k :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _=C := by rw [mul_assoc,←mul_pow,inv_mul_cancel₀ hR0,one_pow,mul_one]

private theorem cauchyPowerSeries_scaled_eq (f : ℂ→ℂ) (R : ℝ≥0) (hR : 0<R) (k : ℕ) (z : ℂ) :
    cauchyPowerSeries f 0 R k (fun _=>z)=cauchyCoeff f R k*(z/(R:ℝ))^k := by
  have hR0 : ((R:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hR.ne')
  simp only [cauchyCoeff,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_const,Fintype.card_fin,smul_eq_mul,div_pow]
  field_simp

private theorem cauchy_eq_tsum (f : ℂ→ℂ) (R : ℝ≥0) (hR : 0<R)
    (hf : DifferentiableOn ℂ f (closedBall (0:ℂ) (R:ℝ))) {z : ℂ}
    (hz : z∈ball (0:ℂ) (R:ℝ)) :
    f z=∑' k,cauchyCoeff f R k*(z/(R:ℝ))^k := by
  have hz' : z∈Metric.eball (0:ℂ) (R:ℝ≥0∞) := by
    rw [mem_eball_zero_iff,enorm_lt_coe]
    exact_mod_cast mem_ball_zero_iff.mp hz
  have h := (hf.hasFPowerSeriesOnBall hR).hasSum hz'
  simp only [zero_add,cauchyPowerSeries_scaled_eq f R hR] at h
  exact h.tsum_eq.symm

private theorem norm_scaled_term_le {c : ℂ} {C s R : ℝ}
    (hc : ‖c‖≤C) (hC : 0≤C) (hs : 0≤s) (hR : 0<R)
    {z : ℂ} (hz : ‖z‖≤s) (k : ℕ) :
    ‖c*(z/(R:ℂ))^k‖≤C*(s/R)^k := by
  rw [norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact mul_le_mul hc (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hz hR.le) _) (by positivity) hC

private theorem series_uniform_of_coeff_tendsto {b : ℕ→ℂ} {B : ℕ→ℕ→ℂ}
    (C : ℝ) (hC : 0≤C) (hB : ∀ n k,‖B n k‖≤C) (hb : ∀ k,‖b k‖≤C)
    (hLim : ∀ k,Tendsto (fun n=>B n k) atTop (𝓝 (b k)))
    {R s : ℝ} (hR : 0<R) (hs : 0≤s) (hsR : s<R) :
    TendstoUniformlyOn (fun n z=>∑' k,B n k*(z/(R:ℂ))^k)
      (fun z=>∑' k,b k*(z/(R:ℂ))^k) atTop (closedBall 0 s) := by
  let r := s/R
  have hr : 0≤r := by positivity
  have hr1 : r<1 := (div_lt_one hR).mpr hsR
  have hGeo := summable_geometric_of_lt_one hr hr1
  let m (n k : ℕ) := ‖B n k-b k‖*r^k
  have hmNon (n k : ℕ) : 0≤m n k := by positivity
  have hmLe (n k : ℕ) : m n k≤(2*C)*r^k := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    exact (norm_sub_le _ _).trans (by linarith [hB n k,hb k])
  have hDom (k : ℕ) : Tendsto (fun n=>m n k) atTop (𝓝 0) := by
    have h := ((hLim k).sub (tendsto_const_nhds (x:=b k))).norm.const_mul (r^k)
    simpa [m,mul_comm] using h
  have hTotal : Tendsto (fun n=>∑' k,m n k) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (hGeo.mul_left (2*C)) hDom
        (Eventually.of_forall fun n k=>by rw [Real.norm_eq_abs,abs_of_nonneg (hmNon n k)]; exact hmLe n k)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hTotal.eventually (gt_mem_nhds hε)] with n hn z hz
  have hz' : ‖z‖≤s := mem_closedBall_zero_iff.mp hz
  have hS (v : ℕ→ℂ) (hv : ∀ k,‖v k‖≤C) :
      Summable (fun k=>v k*(z/(R:ℂ))^k) :=
    (hGeo.mul_left C).of_norm_bounded (fun k=>norm_scaled_term_le (hv k) hC hs hR hz' k)
  rw [dist_eq_norm,norm_sub_rev,←(hS (B n) (hB n)).tsum_sub (hS b hb)]
  refine (tsum_of_norm_bounded ((hGeo.mul_left (2*C)).of_nonneg_of_le
    (hmNon n) (hmLe n)).hasSum (fun k=>?_)).trans_lt hn
  rw [←sub_mul,norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz' hR.le) _

private theorem cauchy_subsequence (F : ℕ→ℂ→ℂ) (R : ℝ≥0) (hR : 0<R)
    (C : ℝ) (hC : 0≤C) (hF : ∀ n,DifferentiableOn ℂ (F n) (closedBall 0 (R:ℝ)))
    (hBound : ∀ n,∀ z∈closedBall (0:ℂ) (R:ℝ),‖F n z‖≤C) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ g : ℂ→ℂ,
      DifferentiableOn ℂ g (ball 0 (R:ℝ)) ∧
      ∀ s : ℝ,0≤s→s<(R:ℝ)→TendstoUniformlyOn (F ∘ φ) g atTop (closedBall 0 s) := by
  have hR' : (0:ℝ)<R := by exact_mod_cast hR
  let S := closedBall (0:ℂ) C
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : ℕ→(ℕ→S) := fun n k=>⟨cauchyCoeff (F n) R k,
    mem_closedBall_zero_iff.mpr (norm_cauchyCoeff_le (F n) R hR C hC (hBound n) k)⟩
  have hc : IsSeqCompact (Set.univ : Set (ℕ→S)) := isCompact_univ.isSeqCompact
  obtain ⟨v,_,φ,hφ,hlim⟩ := hc (fun n=>Set.mem_univ (A n))
  let b (k : ℕ) : ℂ := (v k).val
  let B (n k : ℕ) : ℂ := cauchyCoeff (F (φ n)) R k
  let g (z : ℂ) : ℂ := ∑' k,b k*(z/(R:ℝ))^k
  have hb (k : ℕ) : ‖b k‖≤C := mem_closedBall_zero_iff.mp (v k).property
  have hB (n k : ℕ) : ‖B n k‖≤C := norm_cauchyCoeff_le _ _ hR C hC (hBound (φ n)) k
  have hCoeffs (k : ℕ) : Tendsto (fun n=>B n k) atTop (𝓝 (b k)) := by
    have hp : Continuous (fun x : ℕ→S=>(x k).val) :=
      continuous_subtype_val.comp (continuous_apply k)
    exact (hp.tendsto v).comp hlim
  refine ⟨φ,hφ,g,?_,fun s hs hsR=>?_⟩
  · intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    obtain ⟨s,hzs,hsR⟩ := exists_between hz'
    have hs : 0<s := (norm_nonneg z).trans_lt hzs
    have hGeo := summable_geometric_of_lt_one
      (div_nonneg hs.le hR'.le) ((div_lt_one hR').mpr hsR)
    have hD : DifferentiableOn ℂ g (ball 0 s) :=
      Complex.differentiableOn_tsum_of_summable_norm (hGeo.mul_left C) (fun k=>by fun_prop)
        isOpen_ball (fun k w hw=>norm_scaled_term_le (hb k) hC hs.le hR'
          (mem_ball_zero_iff.mp hw).le k)
    exact (hD.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzs))).differentiableWithinAt
  · have hU := series_uniform_of_coeff_tendsto C hC hB hb hCoeffs hR' hs hsR
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with n hn z hz
    have hball : z∈ball (0:ℂ) (R:ℝ) := mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans_lt hsR)
    simpa only [g,Function.comp_apply,cauchy_eq_tsum (F (φ n)) R hR (hF (φ n)) hball] using hn z hz

private theorem eqOn_of_eq_positive_real {f g : ℂ→ℂ} {R : ℝ} (hR : 0<R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (he : ∀ t : ℝ,0<t→t<R→f (t:ℂ)=g (t:ℂ)) :
    EqOn f g (ball 0 R) := by
  refine (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd isOpen_ball) (convex_ball (0:ℂ) R).isPreconnected
    (mem_ball_self hR) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min (R/2) (ε/2)
  have ht : 0<t := lt_min (by linarith) (by linarith)
  have htR : t<R := (min_le_left _ _).trans_lt (by linarith)
  have htε : t<ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨(t:ℂ),⟨he t ht htR,?_⟩,?_⟩
  · simp [Complex.ofReal_ne_zero.mpr ht.ne']
  · simpa [dist_eq_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using htε

/-- A disk Vitali--Porter theorem for countably generated filters.
The analytic limit is uniquely determined by convergence on the
positive real segment, and convergence is uniform on every smaller
closed disk. The domain, norm bound, and real agreement are all
explicit hypotheses of this classical analytic theorem. -/
theorem exists_vitali_limit {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (F : ι→ℂ→ℂ) (R : ℝ≥0) (hR : 0<R) (C : ℝ) (hC : 0≤C)
    (hF : ∀ i,DifferentiableOn ℂ (F i) (closedBall 0 (R:ℝ)))
    (hBound : ∀ i,∀ z∈closedBall (0:ℂ) (R:ℝ),‖F i z‖≤C)
    (v : ℝ→ℂ) (hReal : ∀ t : ℝ,0<t→t<(R:ℝ)→Tendsto (fun i=>F i (t:ℂ)) l (𝓝 (v t))) :
    ∃ g : ℂ→ℂ, DifferentiableOn ℂ g (ball 0 (R:ℝ)) ∧
      (∀ t : ℝ,0<t→t<(R:ℝ)→g (t:ℂ)=v t) ∧
      ∀ s : ℝ,0≤s→s<(R:ℝ)→TendstoUniformlyOn F g l (closedBall 0 s) := by
  have hR' : (0:ℝ)<R := by exact_mod_cast hR
  have hSub (u : ℕ→ι) (hu : Tendsto u atTop l) :
      ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ g : ℂ→ℂ,
        DifferentiableOn ℂ g (ball 0 (R:ℝ)) ∧
        (∀ t : ℝ,0<t→t<(R:ℝ)→g (t:ℂ)=v t) ∧
        ∀ s : ℝ,0≤s→s<(R:ℝ)→TendstoUniformlyOn ((F ∘ u) ∘ φ) g atTop (closedBall 0 s) := by
    obtain ⟨φ,hφ,g,hg,hU⟩ := cauchy_subsequence (F ∘ u) R hR C hC
      (fun n=>hF (u n)) (fun n=>hBound (u n))
    refine ⟨φ,hφ,g,hg,fun t ht htR=>?_,hU⟩
    have hgt := (hU t ht.le htR).tendsto_at (show (t:ℂ)∈closedBall 0 t by
      rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht])
    exact tendsto_nhds_unique hgt ((hReal t ht htR).comp (hu.comp hφ.tendsto_atTop))
  obtain ⟨u,hu,_⟩ := exists_seq_forall_of_frequently (l:=l) (p:=fun _=>True)
    (Frequently.of_forall fun _=>trivial)
  obtain ⟨φ,hφ,g,hg,hgReal,hU⟩ := hSub u hu
  refine ⟨g,hg,hgReal,fun s hs hsR=>?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra h
  have hBad : ∃ᶠ i in l,∃ z∈closedBall (0:ℂ) s, ε≤dist (g z) (F i z) := by
    rw [Filter.Frequently]
    exact fun h' => h (h'.mono fun i hi z hz=>lt_of_not_ge (fun hle=>hi ⟨z,hz,hle⟩))
  obtain ⟨w,hw,hBadw⟩ := exists_seq_forall_of_frequently hBad
  obtain ⟨ψ,hψ,g',hg',hgReal',hU'⟩ := hSub w hw
  have he := eqOn_of_eq_positive_real hR' hg hg' (fun t ht htR=>
    (hgReal t ht htR).trans (hgReal' t ht htR).symm)
  obtain ⟨n,hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hU' s hs hsR)) ε hε).exists
  obtain ⟨z,hz,hbad⟩ := hBadw (ψ n)
  have hzR : z∈ball (0:ℂ) (R:ℝ) := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hz).trans_lt hsR)
  have hgood := hn z hz
  rw [←he hzR] at hgood
  exact (not_lt_of_ge hbad) hgood

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
