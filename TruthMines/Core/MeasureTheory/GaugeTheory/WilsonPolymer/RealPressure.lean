module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.Pressure

/-! # The physical real Wilson pressure and the usual unshifted
normalization

On the real coupling axis the absolutely convergent cluster
logarithm is exactly the real logarithm of the original Wilson
partition function. Restoring the conventional unshifted action
adds the exact linear contribution 6β per site. Thus neither the
normalization nor the complex logarithm branch introduces an
ambiguity in the physical strong-coupling pressure.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset MeasureTheory Metric Filter
open scoped BigOperators Topology Nat
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
open TruthMines.Core.Probability.StatMech

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4→ℕ} [∀ i,NeZero (L i)]

private def realActivity (N : ℕ) (β : ℝ) (A : Finset (Plaquette4D L)) : ℝ :=
  ∫ U : GaugeConfig N L,∏ p∈A,(Real.exp (-β*plaquetteActionDefect U p)-1) ∂configHaar N L

private theorem occupiedActivity_real (N : ℕ) (β : ℝ) (A : Finset (Plaquette4D L)) :
    occupiedActivity N (β:ℂ) A=(realActivity N β A:ℂ) := by
  unfold occupiedActivity realActivity
  calc
    _ = ∫ U : GaugeConfig N L,((∏ p∈A,(Real.exp (-β*plaquetteActionDefect U p)-1):ℝ):ℂ)
        ∂configHaar N L := by
      apply integral_congr_ae
      filter_upwards with U
      simp [occupiedProduct,activePlaquette,Complex.ofReal_exp]
    _ = _ := integral_ofReal

private def realClusterWeight (N : ℕ) (β : ℝ) (c : WilsonCluster L) : ℝ :=
  (ursell (incompatibilityGraph (incompatGraph (faceGraph L)) c.2):ℝ)/c.1!*
    ∏ i,realActivity N β (c.2 i).val

private theorem wilsonClusterWeight_real (N : ℕ) (β : ℝ) (c : WilsonCluster L) :
    wilsonClusterWeight N (β:ℂ) c=(realClusterWeight N β c:ℂ) := by
  simp [wilsonClusterWeight,polymerClusterWeight,realClusterWeight,occupiedActivity_real]

/-- Exact real-axis normalization, using the original shifted
fundamental Wilson partition function. -/
theorem wilsonClusterLog_eq_real_log {N : ℕ} (hN : 1≤N) (β : ℝ)
    (hβ : ‖(β:ℂ)‖≤strongCouplingRadius) :
    wilsonClusterLog N (β:ℂ) (Finset.univ : Finset (Plaquette4D L))=
      (Real.log (partitionFunction N L β):ℂ) := by
  have h := (wilsonClusterLog_correct hN (β:ℂ) hβ
    (Finset.univ : Finset (Plaquette4D L))).2.2
  simp only [wilsonClusterLog,wilsonClusterWeight_real,←Complex.ofReal_tsum,
    ←Complex.ofReal_exp,complexWilsonPartition_real_univ,Complex.ofReal_inj] at h
  simp only [wilsonClusterLog,wilsonClusterWeight_real,←Complex.ofReal_tsum,←h,Real.log_exp]

/-- Finite-volume pressure on the real axis agrees with the native
real logarithmic pressure per site. -/
theorem finitePressure_real {N : ℕ} (hN : 1≤N) (β : ℝ)
    (hβ : ‖(β:ℂ)‖≤strongCouplingRadius) :
    finitePressure N L (β:ℂ)=((Real.log (partitionFunction N L β))/(siteVolume L:ℝ):ℝ) := by
  rw [finitePressure,wilsonClusterLog_eq_real_log hN β hβ]
  push_cast
  rfl

/-- The thermodynamic pressure on the real axis is real, as the
limit of the exact finite-volume real logarithms. -/
theorem infinitePressure_real {N : ℕ} (hN : 1≤N) (β : ℝ)
    (hβ : (β:ℂ)∈ball 0 strongCouplingRadius) :
    infinitePressure N (β:ℂ)=((infinitePressure N (β:ℂ)).re:ℂ) := by
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_finitePressure_cubic hN (β:ℂ) hβ)
  have hz : (Complex.im ∘ fun n=>finitePressure N (cubicPeriods n) (β:ℂ))=fun _ : ℕ=>(0:ℝ) := by
    funext n
    simp [finitePressure_real hN β (mem_ball_zero_iff.mp hβ).le]
  rw [hz] at h
  have hu := tendsto_nhds_unique h tendsto_const_nhds
  apply Complex.ext
  · simp
  · simpa using hu

/-- The ordinary real thermodynamic limit of the original Wilson
pressure along the full positive rectangular net. -/
theorem tendsto_realWilsonPressure {N : ℕ} (hN : 1≤N) (β : ℝ)
    (hβ : (β:ℂ)∈ball 0 strongCouplingRadius) :
    Tendsto (fun n : Fin 4→ℕ=>Real.log (partitionFunction N (positivePeriods n) β)/
      (siteVolume (positivePeriods n):ℝ)) atTop (𝓝 (infinitePressure N (β:ℂ)).re) := by
  have h := (Complex.continuous_re.tendsto _).comp
    ((tendstoUniformlyOn_finitePressure hN).tendsto_at hβ)
  have hf : (Complex.re ∘ fun n : Fin 4→ℕ=>finitePressure N (positivePeriods n) (β:ℂ))=
      (fun n=>Real.log (partitionFunction N (positivePeriods n) β)/(siteVolume (positivePeriods n):ℝ)) := by
    funext n
    simp only [Function.comp_apply,finitePressure_real hN β (mem_ball_zero_iff.mp hβ).le,
      Complex.ofReal_re]
  rw [hf] at h
  exact h

/-- At every point of the common open disk the true pressure is
analytic in a neighborhood. -/
theorem analyticOnNhd_infinitePressure {N : ℕ} (hN : 1≤N) :
    AnalyticOnNhd ℂ (infinitePressure N) (ball 0 strongCouplingRadius) :=
  (differentiableOn_infinitePressure hN).analyticOnNhd isOpen_ball

/-- The usual unshifted Wilson partition, built from the same native
link Haar measure and normalized fundamental real trace. Its
physical real-coupling weight is the positive exponential of the
normalized real trace action. -/
def unshiftedWilsonPartition (N : ℕ) (L : Fin 4→ℕ) [∀ i,NeZero (L i)] (β : ℂ) : ℂ :=
  ∫ U : GaugeConfig N L,∏ p : Plaquette4D L,
    Complex.exp (β*((plaquetteHolonomy U p).val.trace.re/(N:ℝ):ℝ)) ∂configHaar N L

/-- Restoring the unshifted Wilson action multiplies the physical
partition by precisely exp(6β per site), for any complex coupling. -/
theorem unshiftedWilsonPartition_eq (N : ℕ) (β : ℂ) :
    unshiftedWilsonPartition N L β=
      Complex.exp ((6*(siteVolume L:ℂ))*β)*
        complexWilsonPartition N β (Finset.univ : Finset (Plaquette4D L)) := by
  unfold unshiftedWilsonPartition complexWilsonPartition
  have hp (U : GaugeConfig N L) (p : Plaquette4D L) :
      Complex.exp (β*((plaquetteHolonomy U p).val.trace.re/(N:ℝ):ℝ))=
        Complex.exp β*Complex.exp (-β*(plaquetteActionDefect U p:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    simp [plaquetteActionDefect]
    ring
  simp_rw [hp,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←Complex.exp_nat_mul,
    card_plaquette4D,←show siteVolume L=Fintype.card (Site4D L) from rfl,Nat.cast_mul,Nat.cast_ofNat]
  exact integral_const_mul _ _

/-- The normalized analytic logarithm for the unshifted partition.
Its exact linear correction is included, not absorbed into an
unidentified pressure constant. -/
theorem unshiftedWilsonPartition_exp_pressure {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) :
    Complex.exp ((siteVolume L:ℂ)*(finitePressure N L β+6*β))=unshiftedWilsonPartition N L β := by
  have hV : (siteVolume L:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (siteVolume_pos L))
  rw [unshiftedWilsonPartition_eq,finitePressure]
  have h : (siteVolume L:ℂ)*(wilsonClusterLog N β
      (Finset.univ : Finset (Plaquette4D L))/(siteVolume L:ℂ)+6*β)=
      (6*(siteVolume L:ℂ))*β+wilsonClusterLog N β (Finset.univ : Finset (Plaquette4D L)) := by
    field_simp
    ring
  rw [h,Complex.exp_add,(wilsonClusterLog_correct hN β hβ _).2.2]

/-- Classical strong-coupling analytic thermodynamic pressure for the
actual four-dimensional SU(N) Wilson gauge theory. This combined
statement records the physical finite-volume zero-free disk, its
unshifted normalization, the anisotropic uniform limit and holomorphy
of the limit. Neither a correlation nor continuum mass-gap conclusion
is asserted. -/
theorem wilson_strongCoupling_thermodynamic_pressure (N : ℕ) (hN : 1≤N) :
    ∀ L : Fin 4→ℕ, ∀ [∀ i,NeZero (L i)],
    (∀ β∈ball 0 strongCouplingRadius,
      complexWilsonPartition N β (Finset.univ : Finset (Plaquette4D L))≠0 ∧
      Complex.exp ((siteVolume L:ℂ)*(finitePressure N L β+6*β))=unshiftedWilsonPartition N L β ∧
      ‖(finitePressure N L β+6*β)-(infinitePressure N β+6*β)‖≤
        12*∑ i : Fin 4,(1:ℝ)/(L i:ℝ)) ∧
    DifferentiableOn ℂ (fun β=>infinitePressure N β+6*β) (ball 0 strongCouplingRadius) ∧
    TendstoUniformlyOn (fun n : Fin 4→ℕ=>fun β=>finitePressure N (positivePeriods n) β+6*β)
      (fun β=>infinitePressure N β+6*β) atTop (ball 0 strongCouplingRadius) := by
  intro L inst
  refine ⟨fun β hβ=>⟨(wilsonClusterLog_correct hN β (mem_ball_zero_iff.mp hβ).le _).1,
    unshiftedWilsonPartition_exp_pressure hN β (mem_ball_zero_iff.mp hβ).le,?_⟩,
    (differentiableOn_infinitePressure hN).add (by fun_prop),?_⟩
  · simpa only [add_sub_add_right_eq_sub] using
      norm_finitePressure_sub_infinitePressure_le_axes (L:=L) hN β hβ
  · rw [Metric.tendstoUniformlyOn_iff] at ⊢
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_finitePressure hN)) ε hε]
      with n hn β hβ
    simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using hn β hβ

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
