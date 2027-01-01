/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisRegularEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisRegularEnergy

/-! # Uniform ordinary-axis small matched-source mass and regular energy

The actual local source has vanishing small-disk mass uniformly over
the original admissible class. The existing signed-axis square
coercivity then controls the two regular Dirichlet terms and the
true target twist energy, without a new trace or normalization premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true arbitrary-small source estimate is uniform over the
original ordinary-axis class. Failure at every shrinking radius
would give a sequence contradicting the actual trace-sup source
theorem. The signed source is pointwise nonnegative on its disk. -/
theorem nativeOpenAxis_matched_small_source_mass_uniform {Λ J A r0 δ B Mmax ε:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)(hε:0<ε):
    ∃r∈Ioo (0:ℝ) (r0/2048),∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      let q:=nativeOpenAxisMatchedWField S T north c r0 B
      IntegrableOn (fun z=>-Δ q z) (ball 0 r)∧
      (∀z∈ball 0 r,0≤-Δ q z)∧(∫z in ball 0 r,-Δ q z)≤ε :=by
  classical
  let R:=r0/2048
  have hR:0<R:=by positivity
  let rad:=fun n:ℕ=>R/((n:ℝ)+2)
  have hrad(n:ℕ):rad n∈Ioo (0:ℝ) R:=by
    dsimp [rad]
    refine ⟨by positivity,(div_lt_iff₀ (by positivity)).2 ?_⟩
    nlinarith [show (0:ℝ)≤n by positivity]
  let Good (r:ℝ)(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):Prop:=
    let q:=nativeOpenAxisMatchedWField S T north c r0 B
    IntegrableOn (fun z=>-Δ q z) (ball 0 r)∧
    (∀z∈ball 0 r,0≤-Δ q z)∧(∫z in ball 0 r,-Δ q z)≤ε
  change ∃r∈Ioo (0:ℝ) R,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
    nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c → Good r S T north c
  by_contra Hfail
  have bad(n:ℕ):∃ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c∧¬Good (rad n) S T north c:=by
    by_contra hbad
    push Not at hbad
    exact Hfail ⟨rad n,hrad n,hbad⟩
  choose S T north c hpar hbad using bad
  have hp:∀ᶠ n in atTop,nativeOpenAxisAdmissible Λ J A r0 δ B Mmax (S n) (T n) (c n):=
    Eventually.of_forall hpar
  obtain ⟨a,ha,haR,D,hD,hsup⟩:=nativeOpenAxis_matched_trace_sup_actual_sequence
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax S T north c hp
  obtain ⟨r,hrr,H⟩:=nativeOpenAxis_matched_small_source_mass_from_trace_sup
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax ha haR hD hε S T north c hp hsup
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (R/r)
  have hTail:∀ᶠ n:ℕ in atTop,n₀≤n:=eventually_ge_atTop n₀
  have hfalse:∀ᶠ n:ℕ in atTop,False:=by
    filter_upwards [H,hTail] with n hn hnt
    have hRn:R/r≤(n:ℝ):=hn₀.le.trans (by exact_mod_cast hnt)
    have hs:rad n≤r:=by
      dsimp [rad]
      apply (div_le_iff₀ (by positivity)).2
      have hmul:R≤(n:ℝ)*r:=(div_le_iff₀ hrr.1).mp hRn
      nlinarith
    have hsub:ball (0:E₂) (rad n)⊆ball 0 r:=ball_subset_ball hs
    obtain ⟨hI,h0,hM⟩:=hn
    have hn0:∀ᵐ z ∂volume.restrict (ball (0:E₂) r),
        0≤-Δ (nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B) z:=
      (ae_restrict_mem measurableSet_ball).mono (fun z hz=>h0 z hz)
    exact hbad n ⟨hI.mono_set hsub,fun z hz=>h0 z (hsub hz),
      (setIntegral_mono_set hI hn0 hsub.eventuallySubset).trans hM⟩
  exact hfalse.exists.choose_spec

/-- Uniform arbitrarily small regular energy in the actual signed
ordinary-axis physical chart. In particular both true Dirichlet
terms and the genuine target twist term are nonnegative and
integrable, with their sum having the prescribed small mass. -/
theorem nativeOpenAxis_regular_small_energy_uniform {Λ J A r0 δ B Mmax ε:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)(hε:0<ε):
    ∃r∈Ioo (0:ℝ) (r0/2048),∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
      let b:=nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c
      let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘nativeOpenAxisChart S north c
      IntegrableOn (gradSq a) (ball 0 r)∧IntegrableOn (gradSq b) (ball 0 r)∧
      IntegrableOn V (ball 0 r)∧
      (∀z∈ball 0 r,0≤gradSq a z∧0≤gradSq b z∧0≤V z)∧
      (∫z in ball 0 r,gradSq a z+gradSq b z+V z)≤ε :=by
  let η:=axisSquareEta B
  have hη:0<η:=axisSquareEta_pos B
  have hδ':0<η/10*ε:=by positivity
  obtain ⟨r,hrr,Hsrc⟩:=nativeOpenAxis_matched_small_source_mass_uniform
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax hδ'
  obtain ⟨N,hN,Hreg⟩:=nativeOpenAxis_regular_disk_energy_bounds
    hr hry hrδ hδ hδπ hB hMmax
  refine ⟨r,hrr,?_⟩
  intro S T north c hp a b V
  let q:=nativeOpenAxisMatchedWField S T north c r0 B
  let W:=nativeOpenAxisReflectedW S T north c B
  let m:=nativeOpenAxisReferenceLogMean S north c r0
  let K:=ball (0:E₂) r
  let E:=fun z=>gradSq a z+gradSq b z+V z
  have hreg:=Hreg S T north c hp.2.2.2.2.1 hp.2.2.2.2.2.1
    hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2
  have hsub:K⊆ball 0 (3*(r0/128)):=ball_subset_ball (by linarith [hrr.2])
  have hG (f:E₂→ℝ)(z:E₂):gradSq f z=‖planarGradient f z‖^2:=by
    rw [planarGradient_norm_fderiv]
    exact (gradientMagnitude_sq_eq_gradSq f z).symm
  have ia:IntegrableOn (gradSq a) K:=by
    rw [show gradSq a=(fun z=>‖planarGradient a z‖^2) from funext (hG a)]
    exact hreg.2.2.2.1.mono_set hsub
  have ib:IntegrableOn (gradSq b) K:=by
    rw [show gradSq b=(fun z=>‖planarGradient b z‖^2) from funext (hG b)]
    exact hreg.2.2.2.2.1.mono_set hsub
  have iV:IntegrableOn V K:=hreg.2.2.2.2.2.1.mono_set hsub
  have iE:IntegrableOn E K:=(ia.add ib).add iV
  have hsrc:=Hsrc S T north c hp
  have hDom(z:E₂)(hz:z∈K):z∈nativeOpenAxisChartDomain S c δ:=by
    have hzN:‖z‖<r:=mem_ball_zero_iff.mp hz
    have hi(i:Fin 2):|z i|<r:=
      lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hzN
    have hh0:=abs_lt.mp (hi 0)
    change 0<c+z 0∧c+z 0<S.μ*Real.pi∧|z 1|<δ
    exact ⟨by linarith [hp.2.2.2.2.2.1,hrr.2,hh0.1],
      by linarith [hp.2.2.2.2.2.2.1,hrr.2,hh0.2],by linarith [hi 1,hrr.2,hrδ]⟩
  have hCo(z:E₂)(hz:z∈K):η/10*E z≤-Δ q z:=by
    have HC:=native_axis_regular_coercive_reflected S T north c hδπ hB
      (hp.2.2.2.2.2.2.2.1 north) (hDom z hz)
    have hW:ContDiffAt ℝ ∞ W z:=nativeOpenAxisReflectedW_smoothAt S T north c B
      ⟨(hDom z hz).1,(hDom z hz).2.1,(hDom z hz).2.2.trans hδπ⟩
    have hqΔ:Δ q z=Δ W z:=by
      have he:q=W-(fun _:E₂=>m):=rfl
      rw [he,(hW.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=m)),
        InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
    rw [hqΔ]
    change η/10*(gradSq a z+gradSq b z+V z)≤-Δ W z
    simp_rw [hG]
    exact HC
  have hE:∀z∈K,0≤gradSq a z∧0≤gradSq b z∧0≤V z:=by
    intro z hz
    refine ⟨by rw [hG];positivity,by rw [hG];positivity,?_⟩
    change 0≤targetTwistEnergy S.μ (actualTargetBackground S T) (nativeOpenAxisChart S north c z)
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hI:(η/10)*(∫z in K,E z)≤η/10*ε:=by
    rw [←integral_const_mul]
    exact (setIntegral_mono_on (iE.const_mul _) hsrc.1 measurableSet_ball hCo).trans hsrc.2.2
  exact ⟨ia,ib,iV,hE,le_of_mul_le_mul_left hI (show 0<η/10 by positivity)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
