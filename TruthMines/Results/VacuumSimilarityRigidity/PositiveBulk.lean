module

public import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coercivity with the base as the only cost -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open NullOptics
variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)
variable (r : Region g D)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
local notation "J" => current g D hs ht r.observer
local notation "ρ" => energy g D hs ht r.observer

/-- This is fixed once the incoming base is chosen. It is independent of
the final cutoff, the zooms, and the derivative of the second time function. -/
def cost (p : M) := |mvfderiv I₄ r.φ p (J p)|

include hc hr in
theorem future_flux {p : M} (hp : p ∈ r.domain) (x : TangentSpace I₄ p)
    (hx : g.FutureCausalAt (r.observer p) x) : 0 ≤ g.form p x (J p) := by
  rw [g.symmetric, current_pair]
  have ht' := r.unit p hp
  have hf := observer_future ht'
  exact BelRobinson.dominant_property g dimension_four (W p) (r.observer p) x _ _ _
    (loweredRiemann_isWeylAt g D hs ht hc p (hr p)) ht' hx hf hf hf

include hc hr in
theorem energy_nonneg {p : M} (hp : p ∈ r.domain) : 0 ≤ ρ p := by
  have h := future_flux hs ht hc hr r hp _ (observer_future (r.unit p hp))
  rw [g.symmetric, current_pair] at h
  exact h

include hc hr in
theorem weighted_bound {p : M} (hp : p ∈ r.domain) :
    (1 - 12*r.c) * ρ p ≤ r.h p * expansion D J p + mvfderiv I₄ r.h p (J p) ∧
    0 ≤ mvfderiv I₄ r.s p (J p) := by
  obtain ⟨v, w, dh, ds, hv, hw, slow⟩ := r.control p hp
  rw [dh, ds]
  refine ⟨?_, future_flux hs ht hc hr r hp w hw⟩
  have h := future_flux hs ht hc hr r hp _ hv
  rw [map_sub, sub_apply, g.symmetric p (r.observer p) (J p), current_pair] at h
  have he : ρ p ≤ g.form p v (J p) := sub_nonneg.mp h
  have hD := divergence_bound g D hs ht hc hr _ r.smooth_T (r.unit p hp) hv slow
  have hb := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr r.rate.2.le)
  linarith only [hb,hD]

private theorem cut_arithmetic {k u h t e d f b : ℝ}
    (k0 : 0 ≤ k) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (t0 : 0 ≤ t) (price : e ≤ h*d + f) :
    k*u*e ≤ k*u*h*d + (k*u*f + h*(k*t + u*b)) + |b| := by
  have hu := mul_nonneg h0 u0
  have hx := mul_le_mul_of_nonneg_left price (mul_nonneg k0 u0)
  have hy := mul_nonneg h0 (mul_nonneg k0 t0)
  have hz : -(h*u*b) ≤ |b| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs b) hu).trans
      (mul_le_of_le_one_left (abs_nonneg b) ((mul_le_of_le_one_left u0 h1).trans u1))
  linarith only [hx,hy,hz]

include hc hr in
theorem bulk_bound {a : ℝ} (ha : 0 < a) {p : M} (hp : p ∈ r.domain) :
    r.φ p * ramp a (r.s p) * ((1-12*r.c) * ρ p) ≤
      expansion D (cut r a • J) p + cost hs ht r p := by
  have nh := r.domain_open.mem_nhds hp
  have ds := ((r.smooth_s p hp).contMDiffAt nh).mdifferentiableAt (by simp)
  have dh := ((r.smooth_h p hp).contMDiffAt nh).mdifferentiableAt (by simp)
  have dk := (r.smooth_φ p).mdifferentiableAt (by simp)
  have du := (((ramp_smooth a).contMDiff (r.s p)).mdifferentiableAt (by simp)).comp p ds
  have dj := (current_smooth g D hs ht r.observer r.smooth_T p).mdifferentiableAt (by simp)
  have local_eq := cut_local r a hp
  have dc := ((dk.mul du).mul dh).congr_of_eventuallyEq local_eq
  rw [expansion_smul D dc dj, same_deriv local_eq, local_eq.eq_of_nhds,
    mvfderiv_mul (dk.mul du) dh, mvfderiv_mul dk du]
  simp only [Pi.mul_apply, Function.comp_apply, add_apply, smul_apply, smul_eq_mul, cost]
  obtain ⟨he,hf⟩ := weighted_bound hs ht hc hr r hp
  obtain ⟨k0,-⟩ := r.φ_range p
  obtain ⟨u0,u1⟩ := ramp_range a (r.s p)
  obtain ⟨h0,h1⟩ := r.h_range p hp
  exact cut_arithmetic k0 u0 u1 h0.le h1 (ramp_deriv ds ha _ hf) he

include hc hr in
theorem nonneg_supply [T2Space M] {a : ℝ} (ha : 0 < a) (p : M) :
    0 ≤ expansion D (cut r a • J) p + cost hs ht r p := by
  by_cases hp : p ∈ r.domain
  · exact (mul_nonneg (mul_nonneg (r.φ_range p).1 (ramp_range _ _).1)
      (mul_nonneg (sub_nonneg.mpr r.rate.2.le) (energy_nonneg hs ht hc hr r hp))).trans
        (bulk_bound hs ht hc hr r ha hp)
  · have hx := mt (@(cut_compact r ha).2 p) hp
    rw [expansion_vanishes D (cut_smooth r ha) (current_smooth g D hs ht _ r.smooth_T) hx,
      zero_add]
    exact abs_nonneg _

end TruthMines.Results.VacuumSimilarityRigidity
