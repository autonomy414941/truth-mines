/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Topology.BrouwerDegree.BrouwerDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Determinant

/-!
# Geometric and Analytic Applications of Brouwer Degree

This module derives classical geometric and nonlinear-analysis consequences of the continuous
Brouwer topological degree established in `BrouwerDegree.lean`:

- **Antipodal Degree** (`brouwerDegree_neg`): For bounded open `Ω ⊆ ℝⁿ` with `0 ∈ Ω`,
  `brouwerDegree (fun x => -x) Ω 0 = (-1 : ℤ) ^ n`.
- **Poincaré–Bohl Theorem** (`brouwerDegree_eq_of_convex_homotopy`): Two continuous maps whose
  pointwise convex combinations on `frontier Ω` avoid `y` have the same Brouwer degree.
- **No Antipodal Homotopy on Even-Dimensional Spheres** (`not_exists_homotopy_id_neg_sphere`):
  For every `k : ℕ`, there is no continuous zero-free homotopy on `S^{2k} ⊂ ℝ^{2k+1}` between
  the identity and the antipodal map.
- **Hairy Ball Theorem** (`hairy_ball_theorem`, `hairy_ball_theorem_subtype`):
  For every `k : ℕ` (in particular `k ≥ 1`), there is no continuous everywhere-orthogonal,
  everywhere-nonvanishing tangent vector field on the even-dimensional unit sphere
  `S^{2k} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1`.
- **Brouwer No-Retraction Theorem** (`no_retraction_closedBall_sphere`):
  There is no continuous retraction from the closed unit ball onto the unit sphere in `ℝⁿ`.
- **Acute-Angle Zero Existence** (`exists_zero_of_inner_nonneg`) and
  **Coercive Surjectivity** (`surjective_of_coercive`).

Note: Brouwer's fixed-point theorem on simplices is already formalized independently via
Sperner's lemma in `TruthMines/Core/Topology/BrouwerFixedPoint.lean`; we do not duplicate it here.

## References

- I. Fonseca and W. Gangbo, *Degree Theory in Analysis and Applications*, Chs. 2–3.
- K. Deimling, *Nonlinear Functional Analysis*, Ch. 1, §3.
- J. W. Milnor, *Topology from the Differentiable Viewpoint*.
-/

set_option autoImplicit false

open scoped Classical _root_.Topology InnerProductSpace
open Set Metric Bornology

@[expose] public section

namespace TruthMines.Core.Topology.BrouwerDegree

/-! ### Antipodal Degree and Poincaré–Bohl Theorem -/

/-- **Antipodal Map Degree**: For any bounded open `Ω ⊆ ℝⁿ` containing `0`,
`brouwerDegree (fun x => -x) Ω 0 = (-1 : ℤ) ^ n`. -/
theorem brouwerDegree_neg {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω) :
    brouwerDegree (fun x => -x) Ω 0 = (-1 : ℤ) ^ n := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hA_eq : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun x => -x := by
    ext x i
    simp [A]
  have hA_det : A.det = (-1 : ℝ) ^ n := by
    have hto : (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (-1 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      ext x i
      simp [A]
    change LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (-1 : ℝ) ^ n
    rw [hto, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hA_ne : A.det ≠ 0 := by
    rw [hA_det]
    exact pow_ne_zero n (by norm_num)
  have hdeg := brouwerDegree_continuousLinearMap A hA_ne hΩ_open hΩ_bdd (y := 0) ⟨0, h0, by simp [A]⟩
  rw [hA_eq] at hdeg
  rw [hdeg]
  unfold detSign
  rw [hA_det]
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, hev.neg_one_pow]
    norm_num
  · rw [hodd.neg_one_pow, hodd.neg_one_pow]
    norm_num

/-- **Poincaré–Bohl Theorem**: If `f, g` are continuous on `closure Ω` and for every
`x ∈ frontier Ω` the closed segment connecting `f x` and `g x` avoids `y`, then
`brouwerDegree f Ω y = brouwerDegree g Ω y`. -/
theorem brouwerDegree_eq_of_convex_homotopy {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g (closure Ω))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • f x + t • g x ≠ y) :
    brouwerDegree f Ω y = brouwerDegree g Ω y := by
  let H : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p => (1 - p.1) • f p.2 + p.1 • g p.2
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) := by
    have hf2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => f p.2)
        (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hf_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hg2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => g p.2)
        (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hg_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact ((continuous_const.sub continuous_fst).continuousOn.smul hf2).add
      (continuous_fst.continuousOn.smul hg2)
  have hH_bdry : ∀ t ∈ Icc (0 : ℝ) 1, y ∉ (fun x => H (t, x)) '' frontier Ω := by
    rintro t ht ⟨x, hxfr, hEq⟩
    exact hseg t ht x hxfr hEq
  have hhom := brouwerDegree_homotopy hΩ_open hΩ_bdd hH_cont hH_bdry
  have h0 : (fun x => H (0, x)) = f := by ext x i; simp [H]
  have h1 : (fun x => H (1, x)) = g := by ext x i; simp [H]
  rwa [h0, h1] at hhom

/-! ### Nonexistence of Antipodal Homotopy on Even-Dimensional Spheres -/

/-- No continuous homotopy on `[0, 1] × closedBall 0 1` in odd ambient dimension `2k + 1`
can deform `id` to `-id` on `sphere 0 1` while staying nonzero on `sphere 0 1`. -/
theorem not_exists_homotopy_id_neg_closedBall {k : ℕ}
    {H : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 1))
    (hH_ne : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (t, x) ≠ 0)
    (hH_0 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (0, x) = x)
    (hH_1 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (1, x) = -x) :
    False := by
  let Ω : Set (EuclideanSpace ℝ (Fin (2 * k + 1))) := Metric.ball 0 1
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_bdd : IsBounded Ω := isBounded_ball
  have hcl : closure Ω = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier Ω = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  have hH_cont' : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) := by rwa [hcl]
  have hH_bdry : ∀ t ∈ Icc (0 : ℝ) 1, (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) ∉
      (fun x => H (t, x)) '' frontier Ω := by
    rw [hfr]
    rintro t ht ⟨x, hx, hEq⟩
    exact hH_ne t ht x hx hEq
  have hhom := brouwerDegree_homotopy hΩ_open hΩ_bdd hH_cont' hH_bdry
  have h0_cont : ContinuousOn (fun x => H (0, x)) (closure Ω) :=
    hH_cont'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
  have h1_cont : ContinuousOn (fun x => H (1, x)) (closure Ω) :=
    hH_cont'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
  have h0_bdry : (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) ∉
      (fun x => H (0, x)) '' frontier Ω := hH_bdry 0 ⟨le_rfl, zero_le_one⟩
  have h1_bdry : (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) ∉
      (fun x => H (1, x)) '' frontier Ω := hH_bdry 1 ⟨zero_le_one, le_rfl⟩
  have hdeg0 : brouwerDegree (fun x => H (0, x)) Ω 0 = brouwerDegree id Ω 0 :=
    brouwerDegree_eq_of_eqOn_frontier hΩ_open hΩ_bdd h0_cont continuous_id.continuousOn h0_bdry
      (fun x hx => hH_0 x (hfr ▸ hx))
  have hdeg1 : brouwerDegree (fun x => H (1, x)) Ω 0 = brouwerDegree (fun x => -x) Ω 0 :=
    brouwerDegree_eq_of_eqOn_frontier hΩ_open hΩ_bdd h1_cont continuous_neg.continuousOn h1_bdry
      (fun x hx => hH_1 x (hfr ▸ hx))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) ∈ Ω := mem_ball_self zero_lt_one
  have hid : brouwerDegree id Ω 0 = 1 := brouwerDegree_id_of_mem hΩ_open hΩ_bdd h0_mem
  have hneg : brouwerDegree (fun x => -x) Ω 0 = (-1 : ℤ) ^ (2 * k + 1) :=
    brouwerDegree_neg hΩ_open hΩ_bdd h0_mem
  have hodd : (-1 : ℤ) ^ (2 * k + 1) = -1 := (odd_two_mul_add_one k).neg_one_pow
  rw [hdeg0, hid, hdeg1, hneg, hodd] at hhom
  norm_num at hhom

/-- **No Antipodal Homotopy on `S^{2k}`**: For every `k : ℕ`, there is no continuous homotopy
`H : [0, 1] × S^{2k} → ℝ^{2k+1} \ {0}` connecting `id` to `-id` on the even-dimensional unit
sphere `S^{2k} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1`. -/
theorem not_exists_homotopy_id_neg_sphere {k : ℕ}
    {H : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1))
    (hH_ne : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (t, x) ≠ 0)
    (hH_0 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (0, x) = x)
    (hH_1 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (1, x) = -x) :
    False := by
  -- Extend `H` radially to `Icc 0 1 ×ˢ closedBall 0 1` by positive 1-homogeneity
  let H_ext : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1)) :=
    fun p => if p.2 = 0 then 0 else ‖p.2‖ • H (p.1, ‖p.2‖⁻¹ • p.2)
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hH_cont
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hM_bound : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, ‖H p‖ ≤ M :=
    fun p hp => (hC p hp).trans (le_max_left C 1)
  have hunit : ∀ x : EuclideanSpace ℝ (Fin (2 * k + 1)), x ≠ 0 →
      ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hH_ext_cont : ContinuousOn H_ext (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 1) := by
    intro p hp
    by_cases hp0 : p.2 = 0
    · -- Continuity at `(p.1, 0)` from the bound `‖H_ext (t, x)‖ ≤ M * ‖x‖`
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun q hq hdist => ?_⟩
      have hH_p : H_ext p = 0 := by simp [H_ext, hp0]
      rw [hH_p, dist_zero_right]
      by_cases hq0 : q.2 = 0
      · simp [H_ext, hq0, hε]
      · have hq2_lt : ‖q.2‖ < ε / M := by
          have h1 : dist q.2 p.2 ≤ dist q p := by
            rw [Prod.dist_eq]
            exact le_max_right _ _
          rw [hp0, dist_zero_right] at h1
          exact lt_of_le_of_lt h1 hdist
        have hnorm : ‖H_ext q‖ ≤ ‖q.2‖ * M := by
          simp only [H_ext, hq0, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (hM_bound (q.1, ‖q.2‖⁻¹ • q.2) ⟨hq.1, hunit q.2 hq0⟩) (norm_nonneg _)
        calc ‖H_ext q‖ ≤ ‖q.2‖ * M := hnorm
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hq2_lt hM_pos
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    · -- Continuity at `p` with `p.2 ≠ 0`
      let g : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) →
          ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) := fun q => (q.1, ‖q.2‖⁻¹ • q.2)
      let F : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) →
          EuclideanSpace ℝ (Fin (2 * k + 1)) := fun q => ‖q.2‖ • H (g q)
      have hg_cont : ContinuousAt g p :=
        continuousAt_fst.prodMk
          (((continuous_norm.comp continuous_snd).continuousAt.inv₀ (norm_ne_zero_iff.mpr hp0)).smul
            continuousAt_snd)
      have hU_open : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) | q.2 ≠ 0} :=
        isOpen_ne.preimage continuous_snd
      have hU_mem : {q : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) | q.2 ≠ 0} ∈ 𝓝 p :=
        hU_open.mem_nhds hp0
      have hmaps : MapsTo g ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 1) ∩ {q | q.2 ≠ 0})
          (Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1) :=
        fun q ⟨hq1, hq2⟩ => ⟨hq1.1, hunit q.2 hq2⟩
      have hHg : ContinuousWithinAt (H ∘ g)
          ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 1) ∩ {q | q.2 ≠ 0}) p :=
        (hH_cont (g p) ⟨hp.1, hunit p.2 hp0⟩).comp hg_cont.continuousWithinAt hmaps
      have hF : ContinuousWithinAt F
          ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 1) ∩ {q | q.2 ≠ 0}) p :=
        (continuous_norm.comp continuous_snd).continuousWithinAt.smul hHg
      have hF' : ContinuousWithinAt F (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 1) p :=
        (continuousWithinAt_inter hU_mem).mp hF
      refine hF'.congr_of_eventuallyEq ?_ (by simp [H_ext, F, g, hp0])
      filter_upwards [nhdsWithin_le_nhds hU_mem] with q hq
      simp [H_ext, F, g, show q.2 ≠ 0 from hq]
  have hH_ext_sphere : ∀ t : ℝ,
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1,
        H_ext (t, x) = H (t, x) := by
    intro t x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_norm
      norm_num at hx_norm
    simp [H_ext, hx_ne, hx_norm]
  exact not_exists_homotopy_id_neg_closedBall hH_ext_cont
    (fun t ht x hx => by rw [hH_ext_sphere t x hx]; exact hH_ne t ht x hx)
    (fun x hx => by rw [hH_ext_sphere 0 x hx]; exact hH_0 x hx)
    (fun x hx => by rw [hH_ext_sphere 1 x hx]; exact hH_1 x hx)

/-! ### The Hairy Ball Theorem -/

/-- **Hairy Ball Theorem**: For every `k : ℕ` (in particular for every `k ≥ 1`), there is no
continuous tangent vector field `v` on the even-dimensional unit sphere
`S^{2k} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1` that is everywhere
orthogonal (`⟪x, v x⟫_ℝ = 0`) and everywhere nonvanishing (`v x ≠ 0`). -/
theorem hairy_ball_theorem {k : ℕ}
    {v : EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hv_cont : ContinuousOn v (Metric.sphere 0 1))
    (hv_orth : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1,
      ⟪x, v x⟫_ℝ = 0)
    (hv_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, v x ≠ 0) :
    False := by
  let u : EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1)) :=
    fun x => ‖v x‖⁻¹ • v x
  let H : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1)) :=
    fun p => Real.cos (Real.pi * p.1) • p.2 + Real.sin (Real.pi * p.1) • u p.2
  have hu_cont : ContinuousOn u (Metric.sphere 0 1) :=
    (hv_cont.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hv_ne x hx)).smul hv_cont
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1) := by
    have hcos : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) =>
        Real.cos (Real.pi * p.1)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_fst)
    have hsin : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) =>
        Real.sin (Real.pi * p.1)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_fst)
    have hu2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * k + 1)) => u p.2)
        (Icc (0 : ℝ) 1 ×ˢ Metric.sphere 0 1) :=
      hu_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact (hcos.continuousOn.smul continuous_snd.continuousOn).add
      (hsin.continuousOn.smul hu2)
  have hH_ne : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (t, x) ≠ 0 := by
    intro t _ x hx hEq
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hu_norm : ‖u x‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr (hv_ne x hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne x hx))]
    have horth : ⟪x, u x⟫_ℝ = 0 := by
      simp [u, inner_smul_right, hv_orth x hx]
    have hsq : ‖H (t, x)‖ ^ 2 = 1 := by
      have h1 := norm_add_sq_real (Real.cos (Real.pi * t) • x) (Real.sin (Real.pi * t) • u x)
      have h2 : ⟪Real.cos (Real.pi * t) • x, Real.sin (Real.pi * t) • u x⟫_ℝ = 0 := by
        rw [inner_smul_left, inner_smul_right, horth]
        ring
      change ‖Real.cos (Real.pi * t) • x + Real.sin (Real.pi * t) • u x‖ ^ 2 = 1
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx_norm, hu_norm]
      simp only [mul_one, mul_zero, add_zero, sq_abs]
      exact Real.cos_sq_add_sin_sq (Real.pi * t)
    rw [hEq, norm_zero] at hsq
    norm_num at hsq
  have hH_0 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (0, x) = x := by
    intro x _
    simp [H]
  have hH_1 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1, H (1, x) = -x := by
    intro x _
    simp [H]
  exact not_exists_homotopy_id_neg_sphere hH_cont hH_ne hH_0 hH_1

/-- **Hairy Ball Theorem (Subtype Formulation)**: There is no continuous everywhere-orthogonal,
everywhere-nonvanishing vector field defined directly on the subtype
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1`. -/
theorem hairy_ball_theorem_subtype {k : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * k + 1)))
    (hv_cont : Continuous v)
    (hv_orth : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1,
      ⟪(x : EuclideanSpace ℝ (Fin (2 * k + 1))), v x⟫_ℝ = 0)
    (hv_ne : ∀ x, v x ≠ 0) :
    False := by
  let v' : EuclideanSpace ℝ (Fin (2 * k + 1)) → EuclideanSpace ℝ (Fin (2 * k + 1)) :=
    fun x => if hx : x ∈ Metric.sphere 0 1 then v ⟨x, hx⟩ else 0
  have hv'_cont : ContinuousOn v' (Metric.sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1).domRestrict v' = v := by
      funext ⟨x, hx⟩
      simp only [Set.domRestrict_apply, v', hx, ↓reduceDIte]
    rwa [hEq]
  exact hairy_ball_theorem hv'_cont
    (fun x hx => by simp only [v', hx, ↓reduceDIte]; exact hv_orth ⟨x, hx⟩)
    (fun x hx => by simp only [v', hx, ↓reduceDIte]; exact hv_ne ⟨x, hx⟩)

/-! ### Brouwer No-Retraction Theorem -/

/-- **Brouwer No-Retraction Theorem**: For every `n : ℕ`, there is no continuous retraction from
the closed unit ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1` onto the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. (See also `brouwer_fixed_point_closedBall` in
`TruthMines/Core/Topology/SchauderFixedPoint/CompactConvexBrouwer.lean` for the fixed-point
consequence on closed balls.) -/
theorem no_retraction_closedBall_sphere {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hr_cont : ContinuousOn r (Metric.closedBall 0 1))
    (hr_mem : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      r x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hr_id : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) :
    False := by
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_bdd : IsBounded Ω := isBounded_ball
  have hcl : closure Ω = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier Ω = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  have h0_bdry : (0 : EuclideanSpace ℝ (Fin n)) ∉ r '' frontier Ω := by
    rw [hfr]
    rintro ⟨x, hx, hrx⟩
    have h1 : ‖r x‖ = 1 := mem_sphere_zero_iff_norm.mp (hr_mem x (sphere_subset_closedBall hx))
    rw [hrx, norm_zero] at h1
    norm_num at h1
  have hdeg : brouwerDegree r Ω 0 = 1 := by
    calc brouwerDegree r Ω 0
        = brouwerDegree id Ω 0 :=
          brouwerDegree_eq_of_eqOn_frontier hΩ_open hΩ_bdd (hcl ▸ hr_cont)
            continuous_id.continuousOn h0_bdry (fun x hx => hr_id x (hfr ▸ hx))
      _ = 1 := brouwerDegree_id_of_mem hΩ_open hΩ_bdd (mem_ball_self zero_lt_one)
  obtain ⟨x, hxΩ, hrx⟩ := exists_eq_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd (hcl ▸ hr_cont)
    h0_bdry (by rw [hdeg]; norm_num)
  have h1 : ‖r x‖ = 1 := mem_sphere_zero_iff_norm.mp (hr_mem x (ball_subset_closedBall hxΩ))
  rw [hrx, norm_zero] at h1
  norm_num at h1

/-! ### Acute-Angle Zero Existence and Coercive Surjectivity -/

/-- **Acute-Angle Theorem** (Deimling Ch. 1 §3; Fonseca–Gangbo Ch. 2):
If `f` is continuous on `Metric.closedBall 0 r` (`r > 0`) and `0 ≤ ⟪x, f x⟫_ℝ` for all
`x ∈ Metric.sphere 0 r`, then `f` has a zero in `Metric.closedBall 0 r`. -/
theorem exists_zero_of_inner_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 r))
    (hinner : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ ⟪x, f x⟫_ℝ) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, f x = 0 := by
  by_cases hbdry : ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, f x = 0
  · obtain ⟨x, hx, hfx⟩ := hbdry
    exact ⟨x, sphere_subset_closedBall hx, hfx⟩
  · push Not at hbdry
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r
    have hΩ_open : IsOpen Ω := isOpen_ball
    have hΩ_bdd : IsBounded Ω := isBounded_ball
    have hcl : closure Ω = Metric.closedBall 0 r := closure_ball 0 hr.ne'
    have hfr : frontier Ω = Metric.sphere 0 r := frontier_ball 0 hr.ne'
    have h0_bdry : (0 : EuclideanSpace ℝ (Fin n)) ∉ f '' frontier Ω := by
      rw [hfr]
      rintro ⟨x, hx, hfx⟩
      exact hbdry x hx hfx
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • x + t • f x ≠ 0 := by
      intro t ht x hx hEq
      have hxsph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r := hfr ▸ hx
      rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
      · have hx_norm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hxsph
        have hpos : 0 < ⟪x, (1 - t) • x + t • f x⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hx_norm]
          have h1 : 0 < (1 - t) * r ^ 2 := mul_pos (sub_pos.mpr ht_lt) (sq_pos_of_pos hr)
          have h2 : 0 ≤ t * ⟪x, f x⟫_ℝ := mul_nonneg ht.1 (hinner x hxsph)
          linarith
        rw [hEq, inner_zero_right] at hpos
        exact lt_irrefl 0 hpos
      · simp only [sub_self, zero_smul, zero_add, one_smul] at hEq
        exact hbdry x hxsph hEq
    have hdeg : brouwerDegree f Ω 0 = 1 := by
      have hhom := brouwerDegree_eq_of_convex_homotopy hΩ_open hΩ_bdd
        continuous_id.continuousOn (hcl ▸ hf_cont) hseg
      rw [brouwerDegree_id_of_mem hΩ_open hΩ_bdd (mem_ball_self hr)] at hhom
      exact hhom.symm
    obtain ⟨x, hxΩ, hfx⟩ := exists_eq_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd (hcl ▸ hf_cont)
      h0_bdry (by rw [hdeg]; norm_num)
    exact ⟨x, ball_subset_closedBall hxΩ, hfx⟩

/-- **Coercive Surjectivity**: If `f : ℝⁿ → ℝⁿ` is continuous and satisfies the coercivity
condition `∀ y, ∃ r > 0, ∀ x ∈ Metric.sphere 0 r, 0 ≤ ⟪x, f x - y⟫_ℝ`, then `f` is surjective. -/
theorem surjective_of_coercive {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f)
    (hcoerc : ∀ y : EuclideanSpace ℝ (Fin n),
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        0 ≤ ⟪x, f x - y⟫_ℝ) :
    Function.Surjective f := by
  intro y
  obtain ⟨r, hr, hinner⟩ := hcoerc y
  obtain ⟨x, _, hEq⟩ := exists_zero_of_inner_nonneg hr
    (hf_cont.sub continuous_const).continuousOn hinner
  exact ⟨x, sub_eq_zero.mp hEq⟩

end TruthMines.Core.Topology.BrouwerDegree
