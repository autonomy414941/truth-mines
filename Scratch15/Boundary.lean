module

public import Scratch15.Reality
public import Scratch15.Bridge

/-! Selmer tests directly from the native error bound.
The statements on samples and discrepancies assume finite Sha.
The construction and order calculation do not. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open scoped Classical

namespace Projection.Abel
open Germ

variable {b : ℕ → ℂ} {r : ℕ} {δ C : ℝ} {A : ℂ → ℂ}

theorem logDeriv_branch {D : ℂ → ℂ} (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (D z) z)
    {z : ℂ} (hz : 0 < z.re) :
    logDeriv (branch A) (1+z) = D z := by
  have hp : 0 < (1+z-1).re := by simpa
  have hd := ((hA _ hp).comp (1+z) ((hasDerivAt_id' (1+z)).sub_const 1)).cexp
  rw [logDeriv_apply, div_eq_iff (show branch A (1+z) ≠ 0 from Complex.exp_ne_zero _)]
  refine hd.deriv.trans ?_
  simp [branch,mul_comm]

theorem HasPower.from_right (h : HasPower (polygon b) r δ C)
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (polygon b) z) z) :
    FromRight (branch A) r := by
  unfold FromRight
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (to_zero h.1 (C*Real.Gamma (3-δ)))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  rw [logDeriv_branch hA (show 0 < (u:ℂ).re from hp),
    show (u:ℂ) * laplace (polygon b) u - r = (u:ℂ) * err b r u by
      rw [err,mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (h.real_bound hp) hp.le).trans_eq ?_
  rw [mul_left_comm,Real.rpow_sub_one hp.ne' δ, mul_div_cancel₀ _ hp.ne']

section Field
variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}

theorem HasPower.boundary (h : HasPower (primePolygon W) r δ C) :
    ∃ (L : ℂ → ℂ) (a : ℝ), RightBranch W L ∧ FromRight L r ∧ 0 < a ∧
      Tendsto (fun u : ℝ => L (1+u) / (u:ℂ)^r) (𝓝[>] 0) (𝓝 (a:ℂ)) := by
  obtain ⟨A,hg,hA⟩ := h.make_branch
  have ht := HasPower.leading h hA
  obtain ⟨a,ha,he⟩ := hg.limit_positive (Complex.exp_ne_zero _) ht
  exact ⟨branch A,a,hg,HasPower.from_right h hA,ha,he ▸ ht⟩

theorem HasPower.order [W.IsElliptic]
    (h : HasPower (primePolygon W) (Module.finrank ℤ W.toAffine.Point) δ C)
    {M : ℂ → ℂ} (hm : EulerContinuation W M) :
    meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point : ℤ) ∧
      ∃ a : ℝ, 0 < a ∧ meromorphicTrailingCoeffAt M 1 = a := by
  obtain ⟨L,a,hg,hr,ha,ht⟩ := h.boundary
  have he := (RadialRank.order (W:=W) ⟨L,hg,hr⟩ hm).1
  refine ⟨he,a,ha,tendsto_nhds_unique_of_eventuallyEq
    ((Count.normed_limit hm.has_germ he).comp path) ht ?_⟩
  filter_upwards [hm.common_ray hg] with t ht'
  simp only [Function.comp_apply,Count.normed,Pi.div_apply,Pi.pow_apply,
    add_sub_cancel_left, ht'.eq_of_nhds]
end Field

section Selmer
variable {F : IntermediateField ℚ ℂ} [NumberField F] {W : WeierstrassCurve F}
    [W.IsElliptic] [Finite (pointSha F W)]

theorem HasPower.selmer (h : HasPower (primePolygon W) (Module.finrank ℤ W.toAffine.Point) δ C) :
    ∃ (L : ℂ → ℂ) (a : ℝ), RightBranch W L ∧ 0 < a ∧
      Tendsto (discrepancy F W L) atTop (𝓝 0) ∧
      Tendsto (fun u : ℝ => L (1+u) / (u:ℂ)^Module.finrank ℤ W.toAffine.Point)
        (𝓝[>] 0) (𝓝 (a:ℂ)) ∧
      Tendsto (Count.sample F W L ∘ Nat.factorial) atTop
        (𝓝 ((Count.mass F W:ℂ)*a)) := by
  obtain ⟨L,a,hg,hr,ha,ht⟩ := h.boundary
  have hv := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨L,a,hg,ha,?_,ht,Tendsto.congr' (Count.sample_eventually F W L).symm ?_⟩
  · have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp (Count.slope_tendsto F W)
    unfold FromRight at hr
    unfold discrepancy resval Count.nodes
    simpa [Function.comp_def] using (hr.comp hv).sub hb
  simpa [Count.normed,Count.nodes,Function.comp_def] using
    ((ht.comp (hv.comp factorial_tendsto_atTop)).const_mul (Count.mass F W:ℂ))
end Selmer

end Projection.Abel
