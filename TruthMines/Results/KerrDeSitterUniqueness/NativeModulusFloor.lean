/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLimitContradiction
public import TruthMines.Results.KerrDeSitterUniqueness.B1GlobalEndgame
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonC1Exhaustion
import Mathlib.Tactic

/-! # Fixed nonzero spin gives a strict positive modulus floor

The same microscopic centre and common logarithmic subsequence
supply the small L²/L⁴ potential and the positive left trace.
The reflected lapse is locally uniformly bounded and its signed
Laplacian tends to zero. The actual harmonic C¹ limit contradicts
the two Dirichlet boundaries and the normalized surface gravity.
No upper bound on the modulus, gravity lower bound, or separation
between the two horizon areas is used. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem fixedSpin_no_vanishing_modulus {Λ J:ℝ}(hΛ:0<Λ)(hJ:J≠0)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (hS:∀n,(S n).Λ=Λ)(hT:∀n,(T n).J=J)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0)):False:=by
  obtain ⟨c,hc,ψ,pInf,qInf,D⟩ :=
    microscopic_sequence_common_limit (a := Real.pi/8) (b := 7*Real.pi/8)
      (u := Real.pi/4) (v := 3*Real.pi/4)
      hΛ hJ (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) S T hS hT hlim
  let S₁:ℕ→Space:=fun n=>S (ψ n)
  let T₁:∀n,GlobalTwist (S₁ n):=fun n=>T (ψ n)
  let c₁:ℕ→ℝ:=fun n=>c (ψ n)
  let u:ℕ→E₂→ℝ:=fun n=>orientedMicroscopicLapse (S₁ n) (T₁ n) (c₁ n)
  have hlim₁:Tendsto (fun n=>(S₁ n).μ*Real.pi) atTop (𝓝 0):=hlim.comp D.subsequence.tendsto_atTop
  have hc₁:∀n,c₁ n∈Icc (Real.pi/4) (3*Real.pi/4):=fun n=>hc (ψ n)
  have htrace:∀r>0,∃ M≥0,∀ᶠ n in atTop,
      (∫y in Icc (-r) r,Real.exp (orientedMicroscopicQ (S₁ n) (T₁ n) (c₁ n)
        (microscopicEuclidean (0,y))))≤M:=by
    intro r hr
    obtain ⟨M,hm⟩:=D.left_exp_integral_bound hr
    exact ⟨max M 0,le_max_right _ _,hm.mono fun _ hx=>hx.2.trans (le_max_left _ _)⟩
  have hV2:∀R>0,Tendsto (fun n=>lpNorm (orientedMicroscopicPotential (S₁ n) (T₁ n) (c₁ n))
      (ENNReal.ofReal 2) (volume.restrict (ball (0:E₂) R))) atTop (𝓝 0):=fun R hR=>(D.potential R hR 2 (by norm_num)).2
  have hV4:∀R>0,Tendsto (fun n=>lpNorm (orientedMicroscopicPotential (S₁ n) (T₁ n) (c₁ n))
      (ENNReal.ofReal 4) (volume.restrict (ball (0:E₂) R))) atTop (𝓝 0):=fun R hR=>(D.potential R hR 4 (by norm_num)).2
  have hsup:∀R>0,∃ M≥0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) (2*R),|u n z|≤M:=
    fun R hR=>orientedMicroscopicLapse_disk_sup S₁ T₁ c₁ (by positivity)
      (by linarith [Real.pi_pos]) hc₁ hlim₁ htrace hV2 hR
  have hlocal:∀R>0,∃ M≥0,∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (u n) (ball 0 (3*R)) ∧ ∀z∈closedBall (0:E₂) (2*R),|u n z|≤M:=by
    intro R hR
    obtain ⟨M,hM,hm⟩:=hsup R hR
    exact ⟨M,hM,hm.mono fun n hn=>⟨(orientedMicroscopicLapse_smooth (S₁ n) (T₁ n) (c₁ n)).contDiffOn,hn⟩⟩
  have hL4(R:ℝ)(hR:0<R):=
    orientedMicroscopicLapse_laplacian_lp4_zero S₁ T₁ c₁ hsup hV4 hR
  have hmem:∀R>0,∀ᶠ n in atTop,MemLp (Δ (u n)) 4 (volume.restrict (ball (0:E₂) (2*R))) := by
    intro R hR
    exact Eventually.of_forall fun n=>by simpa using (hL4 R hR).1 n
  have hsource:∀R>0,Tendsto (fun n=>lpNorm (Δ (u n)) 4
      (volume.restrict (ball (0:E₂) (2*R)))) atTop (𝓝 0):=by
    intro R hR
    simpa using (hL4 R hR).2
  obtain ⟨φ,hφ,h,hs,_ha,hh,H⟩:=exists_global_signed_poisson_harmonic_C1_limit u hlocal hmem hsource
  let S₂:ℕ→Space:=fun n=>S₁ (φ n)
  let T₂:∀n,GlobalTwist (S₂ n):=fun n=>T₁ (φ n)
  let c₂:ℕ→ℝ:=fun n=>c₁ (φ n)
  have hc₂:∀n,c₂ n∈Icc (Real.pi/4) (3*Real.pi/4):=fun n=>hc₁ (φ n)
  have hlim₂:Tendsto (fun n=>(S₂ n).μ*Real.pi) atTop (𝓝 0):=hlim₁.comp hφ.tendsto_atTop
  refine orientedMicroscopicLapse_harmonic_limit_impossible S₂ T₂ c₂ (by positivity)
    (by linarith [Real.pi_pos]) hc₂ hlim₂ (qInf:=qInf) ?_ hs hh ?_ ?_
  · intro R hR
    exact ⟨hφ.tendsto_atTop.eventually (D.left_trace R hR).1,(D.left_trace R hR).2.comp hφ.tendsto_atTop⟩
  · intro z
    have hz:z∈closedBall (0:E₂) (‖z‖+1):=by rw [mem_closedBall,dist_zero_right];linarith
    exact (H (‖z‖+1) (by positivity)).1.tendsto_at hz
  · intro R hR ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (H R hR).2 ε hε] with n hn z hz
    have h:=hn z hz
    rw [dist_comm,dist_eq_norm] at h
    exact h.le

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- On every fixed nonzero-spin class there is a uniform positive
lower bound on the true physical conformal modulus. -/
theorem fixedSpin_modulus_floor {Λ J:ℝ}(hΛ:0<Λ)(hJ:J≠0):
    ∃ ε>0,∀ S:Space,S.Λ=Λ→actualSpin S=J→ε≤S.μ*Real.pi:=by
  by_contra! h
  choose S hS hT hsmall using fun n:ℕ=>h (1/((n:ℝ)+1)) (by positivity)
  have hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun n=>(mul_pos (S n).μ_pos Real.pi_pos).le)
      (Eventually.of_forall fun n=>(hsmall n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  let T:∀n,GlobalTwist (S n):=fun n=>Classical.choice (globalTwist_exists (S n))
  have heq(n:ℕ):(T n).J=J:=by
    have eq:actualSpin (S n)=(T n).J:=(T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    exact eq.symm.trans (hT n)
  exact RadialLift.fixedSpin_no_vanishing_modulus hΛ hJ S T hS heq hlim

end TruthMines.Results.KerrDeSitterUniqueness
