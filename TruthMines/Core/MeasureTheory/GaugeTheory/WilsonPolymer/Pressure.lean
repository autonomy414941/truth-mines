module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.TorusMeasure
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # Strong-coupling thermodynamic pressure of the four-dimensional
SU(N) Wilson lattice theory

For the genuine Wilson partition on arbitrary positive rectangular
periodic lattices, the normalized logarithm on a common complex disk
converges uniformly as all four periods tend to infinity. The limit
is holomorphic and the error is bounded by the explicit surface
correction. The proof combines the exact link-Haar polymer
representation and Kotecký--Preiss bound with exact commensurate
tilings; it does not assume a thermodynamic limit of correlations.

This is the strong-coupling analyticity mechanism of K. Osterwalder
and E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110
(1978), 440--471, doi:10.1016/0003-4916(78)90039-8, for the pressure,
with an explicit conservative disk. It is not a continuum limit,
weak-coupling result or a physical mass-gap proof.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset Metric Filter
open scoped BigOperators Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {K L : Fin 4→ℕ} [∀ i,NeZero (K i)] [∀ i,NeZero (L i)]

/-- Finite-volume pressure per actual lattice site, for the normalized
analytic logarithm of the shifted fundamental Wilson action. -/
def finitePressure (N : ℕ) (L : Fin 4→ℕ) [∀ i,NeZero (L i)] (β : ℂ) : ℂ :=
  wilsonClusterLog N β (Finset.univ : Finset (Plaquette4D L))/(siteVolume L:ℂ)

private def openPressure (N : ℕ) (L : Fin 4→ℕ) [∀ i,NeZero (L i)] (β : ℂ) : ℂ :=
  wilsonClusterLog N β (openFaces L)/(siteVolume L:ℂ)

private theorem norm_pressure_sub_open_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) :
    ‖finitePressure N L β-openPressure N L β‖≤boundaryFraction L := by
  have hV : (0:ℝ)<siteVolume L := Nat.cast_pos.mpr (siteVolume_pos L)
  rw [finitePressure,openPressure,←sub_div,norm_div,Complex.norm_natCast,boundaryFraction]
  exact div_le_div_of_nonneg_right (norm_log_sub_log_le_deleted hN β hβ (Finset.subset_univ _)) hV.le

private theorem log_retained_normalized {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    wilsonClusterLog N β (retainedFaces K L)/(siteVolume (blockPeriods K L):ℂ)=
      openPressure N L β := by
  have hV : (siteVolume K:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (siteVolume_pos K))
  have hL : (siteVolume L:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (siteVolume_pos L))
  rw [wilsonClusterLog_retainedFaces hN β hβ,siteVolume_mul,openPressure]
  push_cast
  field_simp

private theorem norm_pressure_commensurate_sub_open_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    ‖finitePressure N (blockPeriods K L) β-openPressure N L β‖≤boundaryFraction L := by
  have hV : (0:ℝ)<siteVolume (blockPeriods K L) := Nat.cast_pos.mpr (siteVolume_pos _)
  rw [←log_retained_normalized (K:=K) (L:=L) hN β hβ,finitePressure,←sub_div,
    norm_div,Complex.norm_natCast,←retained_deleted_fraction (K:=K) (L:=L)]
  exact div_le_div_of_nonneg_right
    (norm_log_sub_log_le_deleted hN β (mem_ball_zero_iff.mp hβ).le (Finset.subset_univ _)) hV.le

private theorem norm_pressure_commensurate_sub_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    ‖finitePressure N (blockPeriods K L) β-finitePressure N L β‖≤2*boundaryFraction L := by
  have h1 := norm_pressure_commensurate_sub_open_le (K:=K) (L:=L) hN β hβ
  have h2 := norm_pressure_sub_open_le (L:=L) hN β (mem_ball_zero_iff.mp hβ).le
  calc
    _ = ‖(finitePressure N (blockPeriods K L) β-openPressure N L β)+
      (openPressure N L β-finitePressure N L β)‖ := by congr 1; ring
    _≤_ := (norm_add_le _ _).trans (by rw [norm_sub_rev (openPressure N L β)]; linarith)

private theorem finitePressure_congr {M : Fin 4→ℕ} [∀ i,NeZero (M i)] (h : L=M)
    (N : ℕ) (β : ℂ) : finitePressure N L β=finitePressure N M β := by subst M; rfl

/-- Quantitative Cauchy comparison of any two rectangular periodic
volumes through their commensurate refinement. No assumed divisibility
or fixed aspect ratio between the two volumes is needed. -/
theorem norm_finitePressure_sub_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    ‖finitePressure N L β-finitePressure N K β‖≤2*(boundaryFraction L+boundaryFraction K) := by
  have h1 := norm_pressure_commensurate_sub_le (K:=K) (L:=L) hN β hβ
  have h2 := norm_pressure_commensurate_sub_le (K:=L) (L:=K) hN β hβ
  have he : blockPeriods L K=blockPeriods K L := funext fun i=>mul_comm _ _
  rw [finitePressure_congr he N β] at h2
  calc
    _=‖(finitePressure N L β-finitePressure N (blockPeriods K L) β)+
        (finitePressure N (blockPeriods K L) β-finitePressure N K β)‖ := by congr 1; ring
    _≤_ := (norm_add_le _ _).trans (by rw [norm_sub_rev (finitePressure N L β)]; linarith)

/-- The positive periods of a sequence of expanding cubic tori. -/
abbrev cubicPeriods (n : ℕ) : Fin 4→ℕ := fun _=>n+1

instance cubicPeriods_neZero (n : ℕ) (i : Fin 4) : NeZero (cubicPeriods n i) := ⟨Nat.succ_ne_zero n⟩

private theorem boundaryFraction_cubic_le (n : ℕ) :
    boundaryFraction (cubicPeriods n)≤24/((n:ℝ)+1) := by
  refine (boundaryFraction_le _).trans_eq ?_
  simp [cubicPeriods,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem boundaryFraction_cubic_tendsto :
    Tendsto (fun n=>boundaryFraction (cubicPeriods n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=>24*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 24
  exact squeeze_zero (fun n=>boundaryFraction_nonneg _) (fun n=>
    (boundaryFraction_cubic_le n).trans_eq (by ring)) h

private theorem finitePressure_cauchySeq {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    CauchySeq (fun n=>finitePressure N (cubicPeriods n) β) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m,hm⟩ := eventually_atTop.mp (boundaryFraction_cubic_tendsto.eventually (gt_mem_nhds
    (show (0:ℝ)<ε/4 by linarith)))
  refine ⟨m,fun p hp q hq=>?_⟩
  rw [dist_eq_norm]
  refine (norm_finitePressure_sub_le (L:=cubicPeriods p) (K:=cubicPeriods q) hN β hβ).trans_lt ?_
  have hp' := hm p hp
  have hq' := hm q hq
  linarith

/-- The thermodynamic pressure as the canonical complex limit of
cubic tori (the theorem below proves independence of every
rectangular shape). Its values outside the strong coupling disk
are not specified by this result. -/
def infinitePressure (N : ℕ) (β : ℂ) : ℂ :=
  limUnder atTop (fun n=>finitePressure N (cubicPeriods n) β)

theorem tendsto_finitePressure_cubic {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    Tendsto (fun n=>finitePressure N (cubicPeriods n) β) atTop (𝓝 (infinitePressure N β)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (finitePressure_cauchySeq hN β hβ))

/-- Explicit uniform surface estimate for the true thermodynamic
limit, at every complex coupling in the common strong-coupling disk. -/
theorem norm_finitePressure_sub_infinitePressure_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    ‖finitePressure N L β-infinitePressure N β‖≤2*boundaryFraction L := by
  have h1 : Tendsto (fun n=>‖finitePressure N L β-finitePressure N (cubicPeriods n) β‖)
      atTop (𝓝 ‖finitePressure N L β-infinitePressure N β‖) :=
    (tendsto_const_nhds.sub (tendsto_finitePressure_cubic hN β hβ)).norm
  have h2 : Tendsto (fun n=>2*(boundaryFraction L+boundaryFraction (cubicPeriods n))) atTop
      (𝓝 (2*boundaryFraction L)) := by
    simpa using (tendsto_const_nhds.add boundaryFraction_cubic_tendsto).const_mul (2:ℝ)
  exact le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun n=>norm_finitePressure_sub_le (L:=L) (K:=cubicPeriods n) hN β hβ)

/-- The surface bound in explicitly anisotropic form. -/
theorem norm_finitePressure_sub_infinitePressure_le_axes {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    ‖finitePressure N L β-infinitePressure N β‖≤12*∑ i : Fin 4,(1:ℝ)/(L i:ℝ) :=
  (norm_finitePressure_sub_infinitePressure_le hN β hβ).trans (by
    have h := boundaryFraction_le L
    linarith)

private theorem tendstoUniformlyOn_finitePressure_cubic {N : ℕ} (hN : 1≤N) :
    TendstoUniformlyOn (fun n=>finitePressure N (cubicPeriods n)) (infinitePressure N)
      atTop (ball 0 strongCouplingRadius) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [boundaryFraction_cubic_tendsto.eventually (gt_mem_nhds
      (show (0:ℝ)<ε/2 by linarith))] with n hn β hb
  rw [dist_eq_norm,norm_sub_rev]
  exact (norm_finitePressure_sub_infinitePressure_le (L:=cubicPeriods n) hN β hb).trans_lt
    (by linarith)

/-- Analyticity of the infinite-volume pressure on a common
nonzero complex disk, from uniform convergence of the genuine
finite-volume analytic logarithms. -/
theorem differentiableOn_infinitePressure {N : ℕ} (hN : 1≤N) :
    DifferentiableOn ℂ (infinitePressure N) (ball 0 strongCouplingRadius) :=
  (tendstoUniformlyOn_finitePressure_cubic hN).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n=>(differentiableOn_wilsonClusterLog hN _).div_const _) isOpen_ball

/-- All positive rectangular period vectors, parameterized by their
nonnegative predecessors. The ordering of these vectors gives the
net in which each period independently tends to infinity. -/
abbrev positivePeriods (n : Fin 4→ℕ) : Fin 4→ℕ := fun i=>n i+1

instance positivePeriods_neZero (n : Fin 4→ℕ) (i : Fin 4) : NeZero (positivePeriods n i) :=
  ⟨Nat.succ_ne_zero _⟩

/-- Uniform thermodynamic convergence for the full four-parameter
directed net, not just for a cubic sequence or multiples of a fixed
box. In particular convergence is locally uniform on each compact
subdisk of the common complex disk. -/
theorem tendstoUniformlyOn_finitePressure {N : ℕ} (hN : 1≤N) :
    TendstoUniformlyOn (fun n : Fin 4→ℕ=>finitePressure N (positivePeriods n))
      (infinitePressure N) atTop (ball 0 strongCouplingRadius) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun a : ℕ=>48*(1/((a:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 48
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  apply eventually_atTop.mpr
  refine ⟨fun _=>m,fun n hn β hb=>?_⟩
  rw [dist_eq_norm,norm_sub_rev]
  refine (norm_finitePressure_sub_infinitePressure_le_axes (L:=positivePeriods n) hN β hb).trans_lt ?_
  have hsum : ∑ i : Fin 4,(1:ℝ)/(positivePeriods n i:ℝ)≤4*(1/((m:ℝ)+1)) := by
    calc
      _≤∑ _i : Fin 4,(1:ℝ)/((m:ℝ)+1) := Finset.sum_le_sum fun i _=>by
        have hcast : (m:ℝ)≤n i := Nat.cast_le.mpr (hn i)
        push_cast [positivePeriods]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _=_ := by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  have hmb := hm m le_rfl
  simpa using (show 12*(∑ i : Fin 4,(1:ℝ)/(positivePeriods n i:ℝ))<ε by linarith)

theorem infinitePressure_zero {N : ℕ} (hN : 1≤N) : infinitePressure N 0=0 := by
  have h := tendsto_finitePressure_cubic hN 0 (mem_ball_self strongCouplingRadius_pos)
  have hz : (fun n=>finitePressure N (cubicPeriods n) 0)=fun _ : ℕ=>(0:ℂ) := by
    funext n
    simp [finitePressure,wilsonClusterLog_zero]
  rw [hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
