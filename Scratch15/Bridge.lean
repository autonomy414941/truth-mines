module

public import Scratch15.Sample
public import Mathlib.Tactic.NormNum

/-! Three equivalent tests for a meromorphic extension of the actual
Euler product. The analytic order test and the geometric sequence
of logarithmic derivatives use no zero-free half-plane hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open scoped Classical

namespace Projection.Germ

variable {F : Type} [Field F] [NumberField F]
  {W : WeierstrassCurve F} {M : ℂ → ℂ}

theorem EulerContinuation.finite_order (h : EulerContinuation W M) :
    ∃ z : ℤ, meromorphicOrderAt M 1 = z := by
  have hc := (convex_halfSpace_ge Complex.reLm.isLinear (1:ℝ)).isPreconnected
  have hi : meromorphicOrderAt M 1 ≠ ⊤ := by
    intro htop
    have hb := h.2.meromorphicOrderAt_eq_top_of_isPreconnected hc
      (show 1 ≤ (1:ℂ).re by simp) (show 1 ≤ (2:ℂ).re by norm_num) htop
    have ht : ∀ᶠ s : ℂ in 𝓝 2, 3/2 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show 3/2 < (2 : ℂ).re by norm_num)
    obtain ⟨s,hs,he⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
      (meromorphicOrderAt_eq_top_iff.mp hb)).exists
    have h0 : W.LSeries s = M s :=
      (LFunction.hasProd_numberFieldEulerFactor_LSeries W hs).unique (h.1 s hs)
    exact LFunction.weierstrassLSeries_ne_zero W hs (h0.trans he)
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp hi
  exact ⟨z,hz.symm⟩

def resval (M : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * logDeriv M (Count.nodes n)

theorem residue_sequence (h : MeromorphicAt M 1)
    {m : ℤ} (hm : meromorphicOrderAt M 1 = m) :
    Tendsto (resval M) atTop (𝓝 (m:ℂ)) := by
  have t := (residue h hm).comp Count.nodes_limit
  unfold resval
  simpa [Function.comp_def, Count.nodes] using t

end Projection.Germ

namespace Projection
open Germ _root_.Projection.Count

variable {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] {M L : ℂ → ℂ}
    [Finite (pointSha F W)]

def discrepancy (F : IntermediateField ℚ ℂ) [NumberField F] (W : WeierstrassCurve F)
    (M : ℂ → ℂ) (n : ℕ) : ℂ :=
  resval M n - (slope F W n : ℂ)

theorem order_iff_along {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (h : EulerContinuation W M) :
    meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point : ℤ) ↔
      Tendsto (discrepancy F W M ∘ u) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := h.finite_order
  have ht : Tendsto (discrepancy F W M ∘ u) atTop
      (𝓝 ((m:ℂ) - Module.finrank ℤ W.toAffine.Point)) := by
    have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp (slope_tendsto F W)
    push_cast at hb
    exact ((residue_sequence h.has_germ hm).sub hb).comp hu
  rw [hm]
  constructor
  · intro he
    have hh : m = Module.finrank ℤ W.toAffine.Point := WithTop.coe_injective he
    simpa [hh] using ht
  · intro ht'
    have he := sub_eq_zero.mp (tendsto_nhds_unique ht ht')
    have hh : m = Module.finrank ℤ W.toAffine.Point := by exact_mod_cast he
    rw [hh]

theorem sampled_iff_prime_power {p : ℕ} (hp : p.Prime) (h : EulerContinuation W M) :
    (∃ c : ℂ, c ≠ 0 ∧ Tendsto (sample F W M ∘ Nat.factorial) atTop (𝓝 c)) ↔
      Tendsto (fun k : ℕ => discrepancy F W M (p^k)) atTop (𝓝 0) :=
  (order_iff_sample F W h.has_germ).symm.trans
    (order_iff_along (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt) h)

theorem rank_criterion (g : RightBranch W L) (h : EulerContinuation W M) :
    FromRight L (Module.finrank ℤ W.toAffine.Point) ↔
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (sample F W M ∘ Nat.factorial) atTop (𝓝 c) := by
  rw [← order_iff_sample F W h.has_germ]
  constructor
  · intro hr
    have hn : ∀ᶠ u : ℝ in 𝓝[>] 0, M (1 + (u:ℂ)) ≠ 0 := by
      filter_upwards [h.common_ray g,self_mem_nhdsWithin] with u hu hp
      rw [hu.eq_of_nhds]
      exact (g.2 _ (by simpa using (show 0 < u from hp))).2
    exact (identify_near h.has_germ hn (h.radial g hr)).1
  · intro ho
    have ht := (residue h.has_germ ho).comp path
    have hM : FromRight M (Module.finrank ℤ W.toAffine.Point) := by
      simpa [Function.comp_def,FromRight] using ht
    refine Tendsto.congr' ?_ hM
    filter_upwards [h.common_ray g] with u hu
    simp only [logDeriv_apply, hu.eq_of_nhds, hu.deriv_eq]

end Projection
