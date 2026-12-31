/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TruthMines.Core.Topology.SchauderFixedPoint.CompactConvexBrouwer
import TruthMines.Core.Topology.SchauderFixedPoint.SchauderProjection

/-!
# Schauder's Fixed-Point Theorem and Schaefer's Fixed-Point Theorem (Leray–Schauder Alternative)

This module establishes the infinite-dimensional fixed-point theorems of Schauder (1930) and
Schaefer (1955) / Leray–Schauder:

1. **`schauder_fixed_point_of_compact_convex`**: In any real normed space `E` (completeness is not
   required), every continuous self-map of a nonempty compact convex set `K` has a fixed point.
2. **`schauder_fixed_point_of_closed_convex`**: In a real Banach space `E`, every continuous
   self-map `f` of a nonempty closed convex set `C` whose image `f '' C` is relatively compact
   (`IsCompact (closure (f '' C))`) has a fixed point in `C`.
3. **`schaefer_fixed_point_Ioo`**, **`schaefer_fixed_point`**, and
   **`leray_schauder_alternative`**: For a continuous compact operator `T : E → E` on a real
   Banach space `E`, either `T` has a fixed point or the a priori solution set
   `{x : E | ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = t • T x}` is unbounded.

## References

* J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
* H. Schaefer, *Über die Methode der a priori-Schranken*, Math. Ann. 129 (1955), 415–416.
* E. Zeidler, *Nonlinear Functional Analysis and its Applications I: Fixed-Point Theorems*,
  Springer (1986), Chapter 2, Theorem 2.A and Theorem 2.B.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer (2001), Chapter 11, Theorems 11.1, 11.3, 11.4.
* A. Granas and J. Dugundji, *Fixed Point Theory*, Springer (2003), Chapter II, §6.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), §9.2.2, Theorem 4.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter Set

namespace TruthMines.Core.Topology.SchauderFixedPoint

section SchauderCompactConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Schauder's Fixed-Point Theorem (1930, compact-convex form):**
In any real normed space `E` (not necessarily complete), every continuous map `f : E → E` sending
a nonempty compact convex subset `K` into itself has a fixed point in `K`. -/
theorem schauder_fixed_point_of_compact_convex
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {f : E → E} (hf_cont : ContinuousOn f K) (hf_maps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  classical
  have hexists_approx : ∀ n : ℕ, ∃ x ∈ K, ‖x - f x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨F, hF_sub, hcover, hP_cont, hP_hull, hP_dist⟩ :=
      exists_schauderProj_of_isCompact hK_compact hε
    let V : Submodule ℝ E := Submodule.span ℝ (F : Set E)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    let K_amb : Set E := convexHull ℝ (F : Set E)
    have hK_amb_sub_K : K_amb ⊆ K := convexHull_min hF_sub hK_conv
    have hK_amb_sub_V : K_amb ⊆ (V : Set E) := convexHull_min Submodule.subset_span V.convex
    have hK_amb_compact : IsCompact K_amb := F.finite_toSet.isCompact_convexHull ℝ
    have hK_amb_conv : Convex ℝ K_amb := convex_convexHull ℝ (F : Set E)
    have hK_amb_ne : K_amb.Nonempty := by
      rcases hK_ne with ⟨x₀, hx₀⟩
      have hx₀' := hcover hx₀
      simp only [mem_iUnion] at hx₀'
      rcases hx₀' with ⟨a₀, ha₀F, _⟩
      exact ⟨a₀, subset_convexHull ℝ (F : Set E) (Finset.mem_coe.mpr ha₀F)⟩
    let K_V : Set V := Subtype.val ⁻¹' K_amb
    have hKV_image : Subtype.val '' K_V = K_amb := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hy
        exact ⟨⟨y, hK_amb_sub_V hy⟩, hy, rfl⟩
    have hKV_ne : K_V.Nonempty := by
      rcases hK_amb_ne with ⟨y, hy⟩
      exact ⟨⟨y, hK_amb_sub_V hy⟩, hy⟩
    have hKV_compact : IsCompact K_V := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      convert hK_amb_compact
    have hKV_conv : Convex ℝ K_V := hK_amb_conv.linear_preimage V.subtype
    let g : V → V := fun v =>
      if h : schauderProj F ε (f v.1) ∈ V then ⟨schauderProj F ε (f v.1), h⟩ else 0
    have hg_val : ∀ v ∈ K_V, (g v : E) = schauderProj F ε (f v.1) := by
      intro v hv
      have hfv : f v.1 ∈ K := hf_maps (hK_amb_sub_K hv)
      have hmemV : schauderProj F ε (f v.1) ∈ V := hK_amb_sub_V (hP_hull (f v.1) hfv)
      simp [g, hmemV]
    have hg_maps : MapsTo g K_V K_V := by
      intro v hv
      change (g v : E) ∈ K_amb
      rw [hg_val v hv]
      exact hP_hull (f v.1) (hf_maps (hK_amb_sub_K hv))
    have hg_cont : ContinuousOn g K_V := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have hcomp : ContinuousOn (fun v : V => schauderProj F ε (f v.1)) K_V :=
        hP_cont.comp
          (hf_cont.comp continuous_subtype_val.continuousOn (fun v hv => hK_amb_sub_K hv))
          (fun v hv => hf_maps (hK_amb_sub_K hv))
      exact hcomp.congr hg_val
    obtain ⟨v, hv, hgv⟩ :=
      brouwer_fixed_point_of_compact_convex hKV_ne hKV_compact hKV_conv hg_cont hg_maps
    have hxK : (v : E) ∈ K := hK_amb_sub_K hv
    have hfix : schauderProj F ε (f v.1) = v.1 := by
      rw [← hg_val v hv, hgv]
    refine ⟨v.1, hxK, ?_⟩
    simpa [hfix] using hP_dist (f v.1) (hf_maps hxK)
  choose x hxK hx_dist using hexists_approx
  obtain ⟨x₀, hx₀K, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hxK
  have hφ_within : Tendsto (x ∘ φ) atTop (𝓝[K] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (x ∘ φ) hφ_tendsto
      (Eventually.of_forall fun n => hxK (φ n))
  have hf_tendsto : Tendsto (fun n => f (x (φ n))) atTop (𝓝 (f x₀)) :=
    (hf_cont.continuousWithinAt hx₀K).tendsto.comp hφ_within
  have hnorm_tendsto : Tendsto (fun n => ‖x (φ n) - f (x (φ n))‖) atTop (𝓝 ‖x₀ - f x₀‖) :=
    (hφ_tendsto.sub hf_tendsto).norm
  have hzero_tendsto : Tendsto (fun n => ‖x (φ n) - f (x (φ n))‖) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => norm_nonneg _) (fun n => ?_)
    have hle_nat : (n : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
      have hle : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
      linarith
    have hinv_le : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle_nat
    exact le_trans (hx_dist (φ n)).le hinv_le
  have hnorm_zero : ‖x₀ - f x₀‖ = 0 := tendsto_nhds_unique hnorm_tendsto hzero_tendsto
  exact ⟨x₀, hx₀K, (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm⟩

end SchauderCompactConvex

section SchauderBanachAndSchaefer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Schauder's Fixed-Point Theorem (Banach / precompact-image form):**
In a real Banach space `E`, if `C` is a nonempty closed convex set and `f : E → E` is continuous on
`C`, maps `C` into `C`, and has relatively compact image (`IsCompact (closure (f '' C))`), then
`f` has a fixed point in `C`. -/
theorem schauder_fixed_point_of_closed_convex
    {C : Set E} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E} (hf_cont : ContinuousOn f C) (hf_maps : MapsTo f C C)
    (hf_compact : IsCompact (closure (f '' C))) :
    ∃ x ∈ C, f x = x := by
  let K : Set E := closure (convexHull ℝ (f '' C))
  have hfC_tb : TotallyBounded (f '' C) := hf_compact.totallyBounded.subset subset_closure
  have hK_compact : IsCompact K := isCompact_closure_convexHull_of_totallyBounded hfC_tb
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ (f '' C)).closure
  have hK_ne : K.Nonempty := by
    rcases hC_ne with ⟨c₀, hc₀⟩
    exact ⟨f c₀, subset_closure (subset_convexHull ℝ (f '' C) ⟨c₀, hc₀, rfl⟩)⟩
  have hK_sub_C : K ⊆ C :=
    closure_minimal (convexHull_min hf_maps.image_subset hC_conv) hC_closed
  have hf_maps_K : MapsTo f K K := fun x hx =>
    subset_closure (subset_convexHull ℝ (f '' C) ⟨x, hK_sub_C hx, rfl⟩)
  obtain ⟨x, hxK, hfx⟩ :=
    schauder_fixed_point_of_compact_convex hK_ne hK_compact hK_conv (hf_cont.mono hK_sub_C) hf_maps_K
  exact ⟨x, hK_sub_C hxK, hfx⟩

/-- **Schaefer's Fixed-Point Theorem (1955, open-interval form):**
Let `T : E → E` be a continuous compact operator on a real Banach space `E` (i.e., `T` maps bounded
sets to relatively compact sets). If the a priori solution set
`{x : E | ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = t • T x}` is bounded, then `T` has a fixed point. -/
theorem schaefer_fixed_point_Ioo
    {T : E → E} (hT_cont : Continuous T)
    (hT_compact : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s)))
    (h_bdd : Bornology.IsBounded {x : E | ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = t • T x}) :
    ∃ x : E, T x = x := by
  obtain ⟨R, hR⟩ := h_bdd.subset_closedBall (0 : E)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hR_lt_M : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  let B : Set E := Metric.closedBall (0 : E) M
  let F : E → E := fun x => (M / max M ‖T x‖) • T x
  have hdenom_pos : ∀ x : E, 0 < max M ‖T x‖ := fun x =>
    lt_of_lt_of_le hM_pos (le_max_left M ‖T x‖)
  have hF_cont : Continuous F := by
    have hcoeff : Continuous (fun x : E => M / max M ‖T x‖) :=
      continuous_const.div (continuous_const.max hT_cont.norm) fun x => (hdenom_pos x).ne'
    exact hcoeff.smul hT_cont
  have hcoeff_mem : ∀ x : E, M / max M ‖T x‖ ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨div_nonneg hM_pos.le (hdenom_pos x).le, ?_⟩
    exact (div_le_one (hdenom_pos x)).mpr (le_max_left M ‖T x‖)
  have hF_norm : ∀ x : E, ‖F x‖ ≤ M := by
    intro x
    have hpos := hdenom_pos x
    have hle : ‖T x‖ ≤ max M ‖T x‖ := le_max_right M ‖T x‖
    have hnonneg : 0 ≤ M / max M ‖T x‖ := div_nonneg hM_pos.le hpos.le
    calc
      ‖F x‖ = (M / max M ‖T x‖) * ‖T x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hnonneg]
      _ ≤ (M / max M ‖T x‖) * max M ‖T x‖ :=
        mul_le_mul_of_nonneg_left hle hnonneg
      _ = M := div_mul_cancel₀ M hpos.ne'
  have hF_maps : MapsTo F B B := fun x _ => by
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hF_norm x
  have hF_compact : IsCompact (closure (F '' B)) := by
    let A : Set E :=
      (fun p : ℝ × E => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (T '' B))
    have hA_compact : IsCompact A :=
      (isCompact_Icc.prod (hT_compact B Metric.isBounded_closedBall)).image continuous_smul
    have hFB_sub : F '' B ⊆ A := by
      rintro y ⟨x, hxB, rfl⟩
      exact ⟨(M / max M ‖T x‖, T x),
        ⟨hcoeff_mem x, subset_closure ⟨x, hxB, rfl⟩⟩, rfl⟩
    exact hA_compact.of_isClosed_subset isClosed_closure (closure_minimal hFB_sub hA_compact.isClosed)
  obtain ⟨x, _, hFx⟩ := schauder_fixed_point_of_closed_convex
    (Metric.nonempty_closedBall.mpr hM_pos.le)
    Metric.isClosed_closedBall
    (convex_closedBall (0 : E) M)
    hF_cont.continuousOn hF_maps hF_compact
  by_cases hle : ‖T x‖ ≤ M
  · refine ⟨x, ?_⟩
    have hmax : max M ‖T x‖ = M := max_eq_left hle
    have : (M / M) • T x = x := by simpa [F, hmax] using hFx
    simpa [div_self hM_pos.ne'] using this
  · exfalso
    have hlt : M < ‖T x‖ := lt_of_not_ge hle
    have hTx_pos : 0 < ‖T x‖ := lt_trans hM_pos hlt
    have hmax : max M ‖T x‖ = ‖T x‖ := max_eq_right hlt.le
    let t : ℝ := M / ‖T x‖
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hM_pos hTx_pos, (div_lt_one hTx_pos).mpr hlt⟩
    have hx_eq : x = t • T x := by
      simpa [F, hmax, t] using hFx.symm
    have hx_norm_le : ‖x‖ ≤ R := by
      have hmem : x ∈ Metric.closedBall (0 : E) R := hR ⟨t, ht_mem, hx_eq⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hx_norm_eq : ‖x‖ = M := by
      rw [hx_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hM_pos.le hTx_pos.le)]
      exact div_mul_cancel₀ M hTx_pos.ne'
    linarith

/-- **Schaefer's Fixed-Point Theorem (1955, closed-interval form, Evans §9.2.2 Theorem 4):**
Let `T : E → E` be a continuous compact operator on a real Banach space `E`. If the set
`{x : E | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • T x}` is bounded, then `T` has a fixed point. -/
theorem schaefer_fixed_point
    {T : E → E} (hT_cont : Continuous T)
    (hT_compact : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s)))
    (h_bdd : Bornology.IsBounded {x : E | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • T x}) :
    ∃ x : E, T x = x := by
  refine schaefer_fixed_point_Ioo hT_cont hT_compact (h_bdd.subset ?_)
  rintro x ⟨t, ht, hx⟩
  exact ⟨t, Set.Ioo_subset_Icc_self ht, hx⟩

/-- **Leray–Schauder Alternative (Gilbarg–Trudinger Theorem 11.3):**
For a continuous compact operator `T : E → E` on a real Banach space `E`, either `T` has a fixed
point or the set `{x : E | ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = t • T x}` is unbounded. -/
theorem leray_schauder_alternative
    {T : E → E} (hT_cont : Continuous T)
    (hT_compact : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s))) :
    (∃ x : E, T x = x) ∨
      ¬ Bornology.IsBounded {x : E | ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = t • T x} := by
  by_cases h : Bornology.IsBounded {x : E | ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = t • T x}
  · exact Or.inl (schaefer_fixed_point_Ioo hT_cont hT_compact h)
  · exact Or.inr h

end SchauderBanachAndSchaefer

end TruthMines.Core.Topology.SchauderFixedPoint
