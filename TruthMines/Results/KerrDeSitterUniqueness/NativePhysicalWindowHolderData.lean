/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStrongQuantitativeHolderPromotion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisFourthTwistC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
import Mathlib.Tactic

/-! Uniform actual finite-order signed meridian representatives.
The local positive density is the normalized original function,
and every representative agrees with its own actual field. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def LocalWindowHolderRep (m:ℕ)(α:ℝ≥0)(u:E₂→ℝ)(r N:ℝ):Prop:=
  ∃U:BoundedHolder E₂ ℝ m α,EqOn (U:E₂→ℝ) u (closedBall 0 r)∧‖U‖≤N

theorem LocalWindowHolderRep.mono {m:ℕ}{α:ℝ≥0}{u:E₂→ℝ}{r r' N N':ℝ}
    (H:LocalWindowHolderRep m α u r N)(hr:r'≤r)(hN:N≤N'):
    LocalWindowHolderRep m α u r' N':=by
  obtain ⟨U,hU,hB⟩:=H
  exact ⟨U,hU.mono (closedBall_subset_closedBall hr),hB.trans hN⟩

structure PhysicalWindowHolderData (m:ℕ)(α:ℝ≥0)(q v z σ:E₂→ℝ)(r N qmin qmax:ℝ):Prop where
  density_range:∀p∈closedBall 0 r,qmin≤q p∧q p≤qmax
  density_rep:LocalWindowHolderRep m α q r N
  axial_rep:LocalWindowHolderRep m α v r N
  twist_rep:LocalWindowHolderRep m α z r N
  sigma_rep:LocalWindowHolderRep m α σ r N

theorem PhysicalWindowHolderData.mono {m:ℕ}{α:ℝ≥0}{q v z σ:E₂→ℝ}{r r' N N' qmin qmax:ℝ}
    (H:PhysicalWindowHolderData m α q v z σ r N qmin qmax)(hr:r'≤r)(hN:N≤N'):
    PhysicalWindowHolderData m α q v z σ r' N' qmin qmax:=by
  exact ⟨fun p hp=>H.density_range p (closedBall_subset_closedBall hr hp),
    H.density_rep.mono hr hN,H.axial_rep.mono hr hN,H.twist_rep.mono hr hN,H.sigma_rep.mono hr hN⟩

theorem physicalWindow_C1_data_restrict {r r':ℝ}{C H α:ℝ≥0}{u:E₂→ℝ}
    (hr:r'≤r)(hr':r'≤1/2)(hC:C≤H)(hα:(1/3:ℝ≥0)≤α)
    (hb:∀p∈closedBall 0 r,|u p|≤C∧‖fderiv ℝ u p‖≤C)
    (hh:HolderOnWith C α (fderiv ℝ u) (closedBall 0 r)):
    SixNormalTwistC1Data u r' H:=by
  have hsub:closedBall (0:E₂) r'⊆closedBall 0 r:=closedBall_subset_closedBall hr
  refine ⟨fun p hp=>⟨(hb p (hsub hp)).1.trans (by exact_mod_cast hC),
    (hb p (hsub hp)).2.trans (by exact_mod_cast hC)⟩,?_⟩
  have hh':=holderOnWith_weaken_closedBall hr' hα (hh.mono hsub)
  apply holder_of_dist
  intro x hx y hy
  exact (hh'.dist_le hx hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

/-- The four first-order actual fields have one uniform bounded
Hölder norm before all fields are chosen. Radius is fixed first,
and the equality is on the same smaller closed ball. -/
theorem physicalWindowHolderData_of_C1 {R:ℝ}(hR:0<R)(H:ℝ≥0):
    ∃N≥0,∀(q v z σ:E₂→ℝ)(qmin qmax:ℝ),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ v→ContDiff ℝ ∞ z→ContDiff ℝ ∞ σ→
      (∀p∈closedBall (0:E₂) R,qmin≤q p∧q p≤qmax)→
      SixNormalTwistC1Data q (3*R/2) H→SixNormalTwistC1Data v (3*R/2) H→
      SixNormalTwistC1Data z (3*R/2) H→SixNormalTwistC1Data σ (3*R/2) H→
      PhysicalWindowHolderData 1 (1/3) q v z σ R N qmin qmax:=by
  obtain ⟨N,hN,HN⟩:=exists_local_C1_boundedHolder_representative_uniform (n:=2) (H:=H)
    (α:=1/3) (by rw [←NNReal.coe_le_coe];norm_num) hR 0 H.coe_nonneg
  refine ⟨N,hN,?_⟩
  intro q v z σ qmin qmax qs vs zs ss hr hq hv hz hs
  have hrep(u:E₂→ℝ)(hu:ContDiff ℝ ∞ u)(H0:SixNormalTwistC1Data u (3*R/2) H):
      LocalWindowHolderRep 1 (1/3) u R N:=by
    obtain ⟨U,hU,hB⟩:=HN u (hu.contDiffOn.of_le (by simp)) H0.value_gradient H0.gradient_holder
    exact ⟨U,hU.mono (closedBall_subset_closedBall (by linarith)),hB⟩
  exact ⟨hr,hrep q qs hq,hrep v vs hv,hrep z zs hz,hrep σ ss hs⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
