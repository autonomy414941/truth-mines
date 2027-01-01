/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TruthMines.Core.GameTheory.NashEquilibrium.Correspondence
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TruthMines.Core.Topology.SchauderFixedPoint.SchauderFixedPoint

/-!
# Kakutani–Fan–Glicksberg Fixed-Point Theorem

This module proves the Kakutani–Fan–Glicksberg fixed-point theorem in arbitrary real normed spaces
(completeness is not required), built directly on top of
`TruthMines.Core.Topology.SchauderFixedPoint.schauder_fixed_point_of_compact_convex` and the
closed-graph correspondence theory in
`TruthMines.Core.GameTheory.NashEquilibrium.Correspondence`.

## Main theorems

* `kakutani_fan_glicksberg`: Let `K` be a nonempty compact convex subset of a real normed space
  `E`, and let `F : E → Set E` be upper hemicontinuous on `K` with nonempty closed convex values
  contained in `K`. Then `F` has a fixed point `x ∈ K` with `x ∈ F x`.
* `kakutani_fixed_point_of_isClosed_graph_subtype` and
  `kakutani_fixed_point_of_isClosed_graph`: Closed-graph formulations (matching Kakutani's
  original 1941 statement) where upper hemicontinuity and closed values are deduced from closedness
  of the graph of `F` on `K`.

## Proof strategy

For each `ε = 1 / (n + 1) > 0`, compactness of `K` yields a finite `ε`-net `A ⊆ K`. Choosing a
point `y a ∈ F a ⊆ K` for each `a ∈ A`, the partition-of-unity approximate selection
`f_n(x) = (∑ a ∈ A, max 0 (ε - ‖x - a‖))⁻¹ • ∑ a ∈ A, max 0 (ε - ‖x - a‖) • y a`
is continuous on `K` and maps `K` into `K` by convexity. Applying
`schauder_fixed_point_of_compact_convex` gives a fixed point `x_n ∈ K` of `f_n`. By compactness of
`K`, a subsequence `x_{φ k}` converges to some `x* ∈ K`. For every `δ > 0`, the open
`(δ / 2)`-neighborhood `U = ⋃ z ∈ F x*, Metric.ball z (δ / 2)` of `F x*` is open and convex;
upper hemicontinuity of `F` at `x*` forces `y a ∈ U` for every active net center `a` at large `k`,
so `x_{φ k} = f_{φ k}(x_{φ k}) ∈ U` by convexity, whence `dist x* (F x*) < δ`. Since `F x*` is
closed, `x* ∈ F x*`.

## References

* S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941),
  457–459.
* H. F. Bohnenblust and S. Karlin, *On a theorem of Ville*, in Contributions to the Theory of
  Games I, Ann. of Math. Stud. 24 (1950), 155–160.
* K. Fan, *Fixed-point and minimax theorems in locally convex topological linear spaces*,
  Proc. Natl. Acad. Sci. USA 38 (1952), 121–126.
* I. L. Glicksberg, *A further generalization of the Kakutani fixed point theorem, with
  application to Nash equilibrium points*, Proc. Amer. Math. Soc. 3 (1952), 170–174.
* K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory*,
  Cambridge University Press (1985), Chapter 15.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer (2006), Chapter 17 (Corollary 17.55).
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter Set
open TruthMines.Core.Topology.SchauderFixedPoint

namespace TruthMines.Core.GameTheory.NashEquilibrium

section KakutaniFanGlicksberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kakutani–Fan–Glicksberg Fixed-Point Theorem (normed spaces):**
Let `K` be a nonempty compact convex subset of a real normed space `E`, and let `F : E → Set E`
be upper hemicontinuous on `K` with nonempty closed convex values contained in `K`. Then there
exists a fixed point `x ∈ K` with `x ∈ F x`. (This is the real normed-space case; the general
locally convex Hausdorff topological vector space generalization is not formalized here.) -/
theorem kakutani_fan_glicksberg
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {F : E → Set E}
    (hF_uhc : UpperHemicontinuousOn F K)
    (hF_ne : ∀ x ∈ K, (F x).Nonempty)
    (hF_conv : ∀ x ∈ K, Convex ℝ (F x))
    (hF_closed : ∀ x ∈ K, IsClosed (F x))
    (hF_sub : ∀ x ∈ K, F x ⊆ K) :
    ∃ x ∈ K, x ∈ F x := by
  classical
  -- Step 1: For each `n : ℕ`, construct an approximate fixed point `x n ∈ K` via a partition-of-unity
  -- continuous selection and `schauder_fixed_point_of_compact_convex`.
  have h_approx : ∀ n : ℕ, ∃ x ∈ K,
      ∀ U : Set E, Convex ℝ U →
        (∀ z ∈ K, dist z x < 1 / ((n : ℝ) + 1) → F z ⊆ U) → x ∈ U := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    -- Cover `K` by finitely many `ε`-balls centered at points of `K`.
    have hcover_all : K ⊆ ⋃ a : K, Metric.ball (a : E) ε := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩
    obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover
      (fun a : K => Metric.ball (a : E) ε) (fun _ => Metric.isOpen_ball) hcover_all
    let A : Finset E := t.image Subtype.val
    have hA_sub : (A : Set E) ⊆ K := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_image] at ha
      obtain ⟨⟨a', ha'⟩, -, rfl⟩ := ha
      exact ha'
    have hA_cover : K ⊆ ⋃ a ∈ A, Metric.ball a ε := by
      intro x hx
      have hx' := ht hx
      simp only [mem_iUnion] at hx' ⊢
      obtain ⟨a, hat, hxa⟩ := hx'
      exact ⟨a.1, Finset.mem_image_of_mem _ hat, hxa⟩
    -- Choose a selector `y a ∈ F a` for each `a ∈ K`.
    let y : E → E := fun a => if h : a ∈ K then (hF_ne a h).choose else 0
    have hy_mem_F : ∀ a ∈ K, y a ∈ F a := fun a ha => by
      simp only [y, dite_eq_left, ha]
      exact (hF_ne a ha).choose_spec
    have hy_mem_K : ∀ a ∈ K, y a ∈ K := fun a ha => hF_sub a ha (hy_mem_F a ha)
    -- Define the partition-of-unity approximate selection `f : E → E`.
    let w : E → E → ℝ := fun a x => max (0 : ℝ) (ε - ‖x - a‖)
    let W : E → ℝ := fun x => ∑ a ∈ A, w a x
    let f : E → E := fun x => (W x)⁻¹ • ∑ a ∈ A, w a x • y a
    have hw_nonneg : ∀ a x, 0 ≤ w a x := fun a x => le_max_left 0 _
    have hW_pos : ∀ x ∈ K, 0 < W x := by
      intro x hx
      have hx' := hA_cover hx
      simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hx'
      obtain ⟨a₀, ha₀A, ha₀⟩ := hx'
      refine Finset.sum_pos' (fun a _ => hw_nonneg a x) ⟨a₀, ha₀A, ?_⟩
      exact lt_of_lt_of_le (sub_pos.mpr ha₀) (le_max_right 0 _)
    have hw_cont : ∀ a : E, Continuous (w a) := fun a =>
      continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
    have hW_cont : Continuous W :=
      continuous_finsetSum A fun a _ => hw_cont a
    have hf_cont : ContinuousOn f K := by
      have hnum : Continuous (fun x : E => ∑ a ∈ A, w a x • y a) :=
        continuous_finsetSum A fun a _ => (hw_cont a).smul continuous_const
      have hinv : ContinuousOn (fun x : E => (W x)⁻¹) K :=
        hW_cont.continuousOn.inv₀ fun x hx => (hW_pos x hx).ne'
      exact hinv.smul hnum.continuousOn
    have hf_maps : MapsTo f K K := by
      intro x hx
      have hcm : f x = A.centerMass (fun a => w a x) y := by
        simp only [Finset.centerMass, f, W]
      rw [hcm]
      exact hK_conv.centerMass_mem (fun a _ => hw_nonneg a x) (hW_pos x hx)
        (fun a ha => hy_mem_K a (hA_sub ha))
    -- Apply Schauder's fixed-point theorem to obtain a fixed point `x ∈ K` of `f`.
    obtain ⟨x, hxK, hfx⟩ :=
      schauder_fixed_point_of_compact_convex hK_ne hK_compact hK_conv hf_cont hf_maps
    refine ⟨x, hxK, ?_⟩
    intro U hU_conv hU_sub
    let Apos : Finset E := A.filter fun a => 0 < w a x
    have hsum_eq : ∑ a ∈ Apos, w a x = W x := by
      refine Finset.sum_subset (Finset.filter_subset _ A) ?_
      intro a haA haNot
      simp only [Apos, Finset.mem_filter, not_and] at haNot
      exact le_antisymm (not_lt.mp (haNot haA)) (hw_nonneg a x)
    have hsum_vec_eq : ∑ a ∈ Apos, w a x • y a = ∑ a ∈ A, w a x • y a := by
      refine Finset.sum_subset (Finset.filter_subset _ A) ?_
      intro a haA haNot
      simp only [Apos, Finset.mem_filter, not_and] at haNot
      have hzero : w a x = 0 := le_antisymm (not_lt.mp (haNot haA)) (hw_nonneg a x)
      simp [hzero]
    have hx_cm : x = Apos.centerMass (fun a => w a x) y := by
      calc x = f x := hfx.symm
        _ = (W x)⁻¹ • ∑ a ∈ A, w a x • y a := rfl
        _ = Apos.centerMass (fun a => w a x) y := by
            simp only [Finset.centerMass, hsum_eq, hsum_vec_eq]
    rw [hx_cm]
    refine hU_conv.centerMass_mem (fun a _ => hw_nonneg a x) (hsum_eq.symm ▸ hW_pos x hxK) ?_
    intro a haPos
    rw [Finset.mem_filter] at haPos
    have haK : a ∈ K := hA_sub haPos.1
    have hdist : dist a x < ε := by
      rw [dist_comm, dist_eq_norm]
      have hpos : 0 < max (0 : ℝ) (ε - ‖x - a‖) := haPos.2
      have hsub_pos : 0 < ε - ‖x - a‖ := by
        rcases max_choice (0 : ℝ) (ε - ‖x - a‖) with h | h
        · linarith
        · linarith
      linarith
    exact hU_sub a haK hdist (hy_mem_F a haK)
  choose x hxK hx_prop using h_approx
  -- Step 2: Extract a convergent subsequence `x (φ k) → x* ∈ K` using compactness of `K`.
  obtain ⟨x_star, hx_star_K, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hxK
  refine ⟨x_star, hx_star_K, ?_⟩
  -- Step 3: Show `x* ∈ closure (F x*) = F x*` using convex open thickenings and upper hemicontinuity.
  rw [← (hF_closed x_star hx_star_K).closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  set U : Set E := ⋃ z ∈ F x_star, Metric.ball z (δ / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU_conv : Convex ℝ U := by
    simpa [U, Metric.thickening_eq_biUnion_ball] using (hF_conv x_star hx_star_K).thickening (δ / 2)
  have hFx_sub_U : F x_star ⊆ U := fun z hz =>
    mem_biUnion hz (Metric.mem_ball_self (half_pos hδ))
  have h_ev_uhc : ∀ᶠ z in 𝓝[K] x_star, F z ⊆ U :=
    UpperHemicontinuousOn.forall_isOpen hF_uhc x_star hx_star_K U hU_open hFx_sub_U
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_uhc
  obtain ⟨η, hη_pos, hη_prop⟩ := h_ev_uhc
  have h_ev_dist : ∀ᶠ k in atTop, dist (x (φ k)) x_star < min (η / 2) (δ / 2) :=
    Metric.tendsto_nhds.mp hφ_tendsto (min (η / 2) (δ / 2)) (lt_min (half_pos hη_pos) (half_pos hδ))
  have h_ev_eps : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < η / 2 := by
    have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h_comp : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      h_inv.comp hφ_mono.tendsto_atTop
    filter_upwards [Metric.tendsto_nhds.mp h_comp (η / 2) (half_pos hη_pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
    exact hk
  obtain ⟨k, hk_dist, hk_eps⟩ := (h_ev_dist.and h_ev_eps).exists
  have hxk_in_U : x (φ k) ∈ U := by
    refine hx_prop (φ k) U hU_conv ?_
    intro z hzK hzx
    have hz_xstar : dist z x_star < η := by
      calc dist z x_star
          ≤ dist z (x (φ k)) + dist (x (φ k)) x_star := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add (lt_trans hzx hk_eps) (lt_of_lt_of_le hk_dist (min_le_left _ _))
        _ = η := add_halves η
    exact hη_prop hz_xstar hzK
  simp only [U, mem_iUnion, Metric.mem_ball] at hxk_in_U
  obtain ⟨z, hzF, hxz⟩ := hxk_in_U
  refine ⟨z, hzF, ?_⟩
  calc dist x_star z
      ≤ dist x_star (x (φ k)) + dist (x (φ k)) z := dist_triangle _ _ _
    _ = dist (x (φ k)) x_star + dist (x (φ k)) z := by rw [dist_comm x_star]
    _ < δ / 2 + δ / 2 := add_lt_add (lt_of_lt_of_le hk_dist (min_le_right _ _)) hxz
    _ = δ := add_halves δ

/-- **Kakutani–Fan–Glicksberg Fixed-Point Theorem (closed-graph form on `K × E`):**
If `K` is a nonempty compact convex subset of a real normed space `E` and `F : E → Set E` has
nonempty convex values contained in `K` with closed graph `{(x, y) : K × E | y ∈ F x}`, then
`F` has a fixed point `x ∈ K` with `x ∈ F x`. -/
theorem kakutani_fixed_point_of_isClosed_graph_subtype
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {F : E → Set E}
    (hF_ne : ∀ x ∈ K, (F x).Nonempty)
    (hF_conv : ∀ x ∈ K, Convex ℝ (F x))
    (hF_sub : ∀ x ∈ K, F x ⊆ K)
    (hF_graph : IsClosed {p : K × E | p.2 ∈ F p.1.1}) :
    ∃ x ∈ K, x ∈ F x := by
  have hF_uhc : UpperHemicontinuousOn F K :=
    upperHemicontinuousOn_of_isClosed_graph_subtype hK_compact hF_sub hF_graph
  have hF_closed : ∀ x ∈ K, IsClosed (F x) := fun x hx => by
    have hcont : Continuous (fun y : E => ((⟨x, hx⟩ : K), y)) :=
      continuous_const.prodMk continuous_id
    simpa using hF_graph.preimage hcont
  exact kakutani_fan_glicksberg hK_ne hK_compact hK_conv hF_uhc hF_ne hF_conv hF_closed hF_sub

/-- **Kakutani's Fixed-Point Theorem (closed-graph form in `E × E`, Kakutani 1941):**
If `K` is a nonempty compact convex subset of a real normed space `E` and `F : E → Set E` has
nonempty convex values contained in `K` with closed graph `{(x, y) : E × E | x ∈ K ∧ y ∈ F x}`,
then `F` has a fixed point `x ∈ K` with `x ∈ F x`. -/
theorem kakutani_fixed_point_of_isClosed_graph
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {F : E → Set E}
    (hF_ne : ∀ x ∈ K, (F x).Nonempty)
    (hF_conv : ∀ x ∈ K, Convex ℝ (F x))
    (hF_sub : ∀ x ∈ K, F x ⊆ K)
    (hF_graph : IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ F p.1}) :
    ∃ x ∈ K, x ∈ F x := by
  refine kakutani_fixed_point_of_isClosed_graph_subtype hK_ne hK_compact hK_conv
    hF_ne hF_conv hF_sub ?_
  have hcont : Continuous (Prod.map (Subtype.val : K → E) (id : E → E)) :=
    continuous_subtype_val.prodMap continuous_id
  convert hF_graph.preimage hcont using 1
  ext ⟨⟨x, hx⟩, y⟩
  simp

end KakutaniFanGlicksberg

end TruthMines.Core.GameTheory.NashEquilibrium
