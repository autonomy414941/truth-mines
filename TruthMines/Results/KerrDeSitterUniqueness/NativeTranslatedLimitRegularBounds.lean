/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedCylinderLimits
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalLogJetBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedCylinderLimits
import all TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalLogJetBounds
import Mathlib.Tactic

/-! The uniform regular bounds hold for every actual translated
limit of the same fixed class. Constants precede the representing
sequences and the limit. In particular its genuine area density is
uniformly comparable to sin y, including both collapsed axes. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_translatedLimit_uniform_regular_bounds {Λ J A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(m:ℕ):
    ∃B≥0,∃K≥0,∃M≥0,∀(S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ),
      (∀n,(S n).Λ=Λ)→(∀n,(T n).J=J)→
      (∀n,(S n).horizonAreaLeft≤A)→(∀n,(S n).horizonAreaRight≤A)→
      Tendsto c atTop atTop→Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop→
      ∀v:Fin 4→E₂→ℝ,
      (∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S n) (T n) (c n) i) (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i))
          (iteratedFDeriv ℝ k (v i)) atTop K)→
      ∀z∈translatedCylinderPrincipal,
        v 1 z∈Icc (Real.exp (-K)) (Real.exp K)∧|v 2 z|≤B∧
        ∀(i:Fin 4),i≠0→∀k≤m,‖iteratedFDeriv ℝ k (v i) z‖≤M:=by
  obtain ⟨B,hB,HB⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨K,hK,HK⟩:=fixedSpin_v0_global_range (A:=A) hΛ hJ hδ hδπ
  obtain ⟨M,hM,HM⟩:=fixedSpin_physical_regular_all_jets (A:=A) hΛ hJ hδ hδπ m
  refine ⟨B,hB,K,hK,M,hM,?_⟩
  intro S T c hS hT hAl hAr hleft hright v hconv z hz
  have hzU:z∈nativeCornerStrip (-η) (Real.pi+η):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  have L(i:Fin 4):Tendsto (fun n=>translatedCylinderProfile (S n) (T n) (c n) i z) atTop (𝓝 (v i z)):=
    ((hconv i {z} isCompact_singleton (singleton_subset_iff.mpr hzU)).1).tendsto_at (mem_singleton z)
  have Lk(i:Fin 4)(k:ℕ):Tendsto (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i) z)
      atTop (𝓝 (iteratedFDeriv ℝ k (v i) z)):=
    ((hconv i {z} isCompact_singleton (singleton_subset_iff.mpr hzU)).2 k).tendsto_at (mem_singleton z)
  have hv(n:ℕ):translatedCylinderProfile (S n) (T n) (c n) 1 z∈Icc (Real.exp (-K)) (Real.exp K):=
    HK (S n) (T n) (hS n) (hT n) (hAl n) (hAr n) _
  have ev:∀ᶠ n in atTop,z 0+c n∈Icc 0 ((S n).μ*Real.pi):=by
    filter_upwards [hleft.eventually (eventually_ge_atTop |z 0|),
      hright.eventually (eventually_ge_atTop |z 0|)] with n hn hn'
    exact ⟨by linarith only [hn,neg_abs_le (z 0)],by linarith only [hn',le_abs_self (z 0)]⟩
  have eh:∀ᶠ n in atTop,|translatedCylinderProfile (S n) (T n) (c n) 2 z|≤B:=ev.mono fun n hn=>by
    let p:=translatedCylinderPoint (S n) (c n) z
    have hp:p∈closedOrbitRect2:=by
      rw [show p=((z 0+c n)/(S n).μ,z 1) from translatedCylinderPoint_eq _ _ _]
      exact ⟨⟨div_nonneg hn.1 (S n).μ_pos.le,
        (div_le_iff₀ (S n).μ_pos).2 (by simpa only [mul_comm] using hn.2)⟩,hz⟩
    exact HB (S n) (T n) (hS n) (hT n) (hAl n) (hAr n) p hp
  refine ⟨⟨le_of_tendsto_of_tendsto tendsto_const_nhds (L 1) (Eventually.of_forall fun n=>(hv n).1),
    le_of_tendsto_of_tendsto (L 1) tendsto_const_nhds (Eventually.of_forall fun n=>(hv n).2)⟩,
    le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp (L 2)) tendsto_const_nhds eh,?_⟩
  intro i hi k hk
  apply le_of_tendsto_of_tendsto (Lk i k).norm tendsto_const_nhds
  exact ev.mono fun n hn=>principal_translated_regular_jet_bound (S n) (T n) (c n) i hi m
    (HM (S n) (T n) (hS n) (hT n) (hAl n) (hAr n)) k hk z hn hz

/-- Positive constants common to all realized limits in the fixed
class. The true completion density remains zero at both axes. -/
theorem fixedSpin_translatedLimit_density_comparison {Λ J A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η):
    ∃cmin>0,∃cmax≥cmin,∀(S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ),
      (∀n,(S n).Λ=Λ)→(∀n,(T n).J=J)→
      (∀n,(S n).horizonAreaLeft≤A)→(∀n,(S n).horizonAreaRight≤A)→
      Tendsto c atTop atTop→Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop→
      ∀v:Fin 4→E₂→ℝ,
      (∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S n) (T n) (c n) i) (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i))
          (iteratedFDeriv ℝ k (v i)) atTop K)→
      ∀p∈infiniteAreaStrip,cmin*Real.sin p.2≤completionDensity (translatedCylinderComparisonFields J v) p∧
        completionDensity (translatedCylinderComparisonFields J v) p≤cmax*Real.sin p.2:=by
  obtain ⟨B,hB,K,hK,M,hM,H⟩:=fixedSpin_translatedLimit_uniform_regular_bounds (A:=A)
    hΛ hJ hδ hδπ hη 0
  let cmin:=Real.exp (-K)*Real.exp (-B)
  let cmax:=Real.exp K*Real.exp B
  have hcmin:0<cmin:=by dsimp[cmin];positivity
  have hcc:cmin≤cmax:=mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hK]))
    (Real.exp_le_exp.mpr (by linarith only [hB])) (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨cmin,hcmin,cmax,hcc,?_⟩
  intro S T c hS hT hAl hAr hl hr v hconv p hp
  have hz:microscopicEuclidean p∈translatedCylinderPrincipal:=hp.2
  obtain ⟨hv,hσ,_⟩:=H S T c hS hT hAl hAr hl hr v hconv _ hz
  have hσl:Real.exp (-B)≤Real.exp (v 2 (microscopicEuclidean p)):=
    Real.exp_le_exp.mpr (abs_le.mp hσ).1
  have hσu:Real.exp (v 2 (microscopicEuclidean p))≤Real.exp B:=
    Real.exp_le_exp.mpr (abs_le.mp hσ).2
  have hsin:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  have hlo:cmin≤v 1 (microscopicEuclidean p)*Real.exp (v 2 (microscopicEuclidean p)):=
    mul_le_mul hv.1 hσl (Real.exp_pos _).le ((Real.exp_pos _).le.trans hv.1)
  have hhi:v 1 (microscopicEuclidean p)*Real.exp (v 2 (microscopicEuclidean p))≤cmax:=
    mul_le_mul hv.2 hσu (Real.exp_pos _).le (Real.exp_pos _).le
  change cmin*Real.sin p.2≤v 1 (microscopicEuclidean p)*Real.sin p.2*Real.exp (v 2 (microscopicEuclidean p))∧_
  have E:v 1 (microscopicEuclidean p)*Real.sin p.2*Real.exp (v 2 (microscopicEuclidean p))=
      (v 1 (microscopicEuclidean p)*Real.exp (v 2 (microscopicEuclidean p)))*Real.sin p.2:=by ring
  constructor
  · rw [E];exact mul_le_mul_of_nonneg_right hlo hsin
  · change v 1 (microscopicEuclidean p)*Real.sin p.2*Real.exp (v 2 (microscopicEuclidean p))≤cmax*Real.sin p.2
    rw [E];exact mul_le_mul_of_nonneg_right hhi hsin

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
