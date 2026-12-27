module

public import Scratch15.Count
public import Scratch15.Germ
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Tactic.Linarith

/-! Uniqueness from Euler factors. A meromorphic continuation may take
arbitrary values on a discrete set. Only its punctured germ is used.
The rank comparison from the right is an explicit hypothesis. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Filter Topology Set
open TruthMines.Core.NumberTheory.EllipticArithmetic
open scoped Classical

namespace Projection.Germ

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {L M : ℂ → ℂ}

def EulerContinuation (W : WeierstrassCurve F) (M : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 3/2 < s.re → HasProd (LFunction.numberFieldEulerFactor W s) (M s)) ∧
  MeromorphicOn M {s : ℂ | 1 ≤ s.re}

theorem EulerContinuation.has_germ (h : EulerContinuation W M) : MeromorphicAt M 1 :=
  h.2 _ (by simp)

theorem RightBranch.initial (h : RightBranch W L) {s : ℂ} (hs : 3/2 < s.re) :
    HasProd (LFunction.numberFieldEulerFactor W s) (L s) ∧ L s ≠ 0 := by
  rw [h.1 s hs]
  exact ⟨LFunction.hasProd_numberFieldEulerFactor_LSeries _ hs,
    LFunction.weierstrassLSeries_ne_zero _ hs⟩

theorem EulerContinuation.punctured (h : EulerContinuation W M) (g : RightBranch W L)
    {y : ℂ} (hy : 1 < y.re) : M =ᶠ[𝓝[≠] y] L := by
  let U := {s : ℂ | 1 < s.re}
  have hc : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear (1:ℝ)).isPreconnected
  have hm : MeromorphicOn (M-L) U := fun z hz =>
    (h.2 z (le_of_lt (show 1 < z.re from hz))).sub (g.2 z hz).1.meromorphicAt
  have hl : meromorphicOrderAt (M-L) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have ht : ∀ᶠ s : ℂ in 𝓝 2, 3/2 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show 3/2 < (2 : ℂ).re by norm_num)
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with s hs
    exact sub_eq_zero.mpr ((h.1 s hs).unique (g.initial hs).1)
  exact eventuallyEq_iff_sub.mpr (meromorphicOrderAt_eq_top_iff.mp
    (hm.meromorphicOrderAt_eq_top_of_isPreconnected hc
      (show 2 ∈ U by simp [U]) hy hl))

theorem EulerContinuation.common_ray (h : EulerContinuation W M) (g : RightBranch W L) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, M =ᶠ[𝓝 (1 + (u : ℂ))] L := by
  filter_upwards [self_mem_nhdsWithin, path.eventually h.has_germ.eventually_analyticAt]
    with u hu hm
  have hu' : 1 < (1 + (u:ℂ)).re := by simpa using (show 0 < u from hu)
  have he := h.punctured g hu'
  have he' : M (1+(u:ℂ)) = L (1+(u:ℂ)) :=
    tendsto_nhds_unique_of_eventuallyEq
      (hm.continuousAt.continuousWithinAt.tendsto)
      ((g.2 _ hu').1.continuousAt.continuousWithinAt.tendsto) he
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE he he'

theorem EulerContinuation.radial (h : EulerContinuation W M) (g : RightBranch W L)
    {r : ℕ} (hr : FromRight L r) : FromRight M r := by
  refine Tendsto.congr' ?_ hr
  filter_upwards [h.common_ray g] with u hu
  simp only [logDeriv_apply,hu.eq_of_nhds,hu.deriv_eq]

theorem RadialRank.order [W.IsElliptic] (r : RadialRank W) (h : EulerContinuation W M) :
    meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point : ℤ) ∧
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f 1 ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] (1:ℂ), M z = (z-1)^Module.finrank ℤ W.toAffine.Point * f z) ∧
      Tendsto (fun u : ℝ => M (1+u)/(u:ℂ)^Module.finrank ℤ W.toAffine.Point)
        (𝓝[>] 0) (𝓝 (f 1)) := by
  obtain ⟨L,g,hr⟩ := r
  refine identify_near h.has_germ ?_ (h.radial g hr)
  filter_upwards [h.common_ray g,self_mem_nhdsWithin] with u hu hp
  rw [hu.eq_of_nhds]
  exact (g.2 _ (by simpa using (show 0 < u from hp))).2

end Projection.Germ
