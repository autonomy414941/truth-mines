module

public import TruthMines.Results.TrappedSurfaceVisibility.AreaMeasure
import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cauchy-Anchored Quantitative Retardation-Width Deficit and Asymptotic Exterior Invisibility

This module proves **Clause 2** of `Claim.trappedSurfaceVisibility` from the incoming-sheet bulk
causal-shadow area bound (Clause 1) together with `AreaMeasure` and global-hyperbolic Cauchy
footprint compactness (`MGHD.isCompact_causalPast_inter_cauchy` /
`MGHD.isCompact_causalFuture_inter_cauchy`):

1. **Automatic Cauchy Footprint Compactness & Sheet Upgrade:** For any compact subset `C ⊆ M` (in
   particular `Set.range W.ι` for any compact weakly future trapped `2`-surface `W`) and any
   achronal Cauchy surface `A_cauchy ⊆ M`, `(J^-(C) ∪ J^+(C)) ∩ A_cauchy` is contained in a compact
   subset `K_sup ⊆ M`. Consequently, every `CauchyIncomingNullSheet` whose initial cut on
   `A_cauchy` avoids `K_sup` automatically satisfies `disjoint_surface` and `start_outside` and
   upgrades to an `AchronalIncomingNullSheet`.
2. **Straight-Line Timelike Fan Across `[R_n, 2 R_n]`:** From any visible point
   `χ_n(u_p, R_n, 0) ∈ J^+(S)`, straight coordinate rays across `v ∈ [R_n, 2 R_n]` sweep a future
   timelike fan reaching the outer disk `{u_p + δ, 2 R_n} × closedBall(0, κ √(δ / R_n))` inside
   `B_end ∩ J^+(S)` with induced area at least `π c_met κ² R_n δ`.
3. **Quantitative Width Deficit & Uniform-Margin Asymptotic Invisibility:** Comparing `π c_met κ² R_n δ`
   against `2 Area(S)` yields `R_n * min (u_{+,n} - u_p) (c₀ R_n) ≤ C₀ Area(S)` eventually in `n`,
   and hence eventual non-visibility `χ_n(u_p, R_n, 0) ∉ J^+(S)` whenever `Δu ≤ u_{+,n} - u_p` for
   any fixed margin `Δu > 0`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace TruthMines.Results.TrappedSurfaceVisibility

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₂" => 𝓘(ℝ, V₂)
local notation "I_strip" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) I₂)

/-! ### 1. Explicit Strip Constants and `2 × 2` Symmetric Coercive Determinant Bound -/

theorem stripAperture_pos {r_ang c_lapse C_met : ℝ}
    (hr : 0 < r_ang) (hl : 0 < c_lapse) (hC : 0 < C_met) :
    0 < stripAperture r_ang c_lapse C_met := by
  unfold stripAperture
  exact lt_min (by positivity) (by positivity)

theorem stripTimeScale_pos {c_lapse C_met C_shift : ℝ}
    (hl : 0 < c_lapse) (hC : 0 < C_met) (hs : 0 ≤ C_shift) :
    0 < stripTimeScale c_lapse C_met C_shift := by
  unfold stripTimeScale
  have hs1 : 0 < C_shift + 1 := by linarith
  exact lt_min zero_lt_one (by positivity)

theorem stripTimeScale_le_one (c_lapse C_met C_shift : ℝ) :
    stripTimeScale c_lapse C_met C_shift ≤ 1 :=
  min_le_left _ _

theorem stripAreaConst_pos {r_ang c_lapse c_met C_met : ℝ}
    (hr : 0 < r_ang) (hl : 0 < c_lapse) (hc : 0 < c_met) (hC : c_met ≤ C_met) :
    0 < stripAreaConst r_ang c_lapse c_met C_met := by
  unfold stripAreaConst
  have hκ := stripAperture_pos hr hl (lt_of_lt_of_le hc hC)
  positivity

/-- Coercive `2 × 2` symmetric determinant bound: if `m * ‖ξ‖² ≤ ∑_{a,c} G_{ac} ξ_a ξ_c` for all
`ξ ∈ ℝ²` with `G` symmetric and `0 ≤ m`, then `m² ≤ G₀₀ G₁₁ - G₀₁²`. -/
lemma det2_ge_sq_of_coercive (G : Matrix (Fin 2) (Fin 2) ℝ) (hsym : G.IsSymm)
    {m : ℝ} (hm : 0 ≤ m)
    (hcoer : ∀ ξ : V₂, m * ‖ξ‖ ^ 2 ≤ ∑ a : Fin 2, ∑ c : Fin 2, G a c * ξ a * ξ c) :
    m ^ 2 ≤ G 0 0 * G 1 1 - (G 0 1) ^ 2 := by
  have h10 : G 1 0 = G 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hquad : ∀ x y : ℝ,
      0 ≤ (G 0 0 - m) * x ^ 2 + 2 * G 0 1 * x * y + (G 1 1 - m) * y ^ 2 := by
    intro x y
    let ξ : V₂ := x • axes2 0 + y • axes2 1
    have hξ0 : ξ 0 = x := by simp [ξ, axes2, EuclideanSpace.basisFun_apply]
    have hξ1 : ξ 1 = y := by simp [ξ, axes2, EuclideanSpace.basisFun_apply]
    have hnorm : ‖ξ‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, hξ0, hξ1]
    have hq := hcoer ξ
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hnorm, hξ0, hξ1, h10] at hq
    linarith
  have ha : 0 ≤ G 0 0 - m := by simpa using hquad 1 0
  have hc : 0 ≤ G 1 1 - m := by simpa using hquad 0 1
  let a := G 0 0 - m
  let b := G 0 1
  let c := G 1 1 - m
  have hac_b : 0 ≤ a * c - b ^ 2 := by
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have htest : 0 ≤ a * (-(c + 1) * b) ^ 2 + 2 * b * (-(c + 1) * b) * b ^ 2 + c * (b ^ 2) ^ 2 :=
        hquad (-(c + 1) * b) (b ^ 2)
      have h0 : a = 0 := ha0.symm
      rw [h0] at htest ⊢
      have hb4 : b ^ 4 ≤ 0 := by nlinarith
      have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (b ^ 2), sq_nonneg b]
      linarith
    · have htest : 0 ≤ a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 := hquad (-b) a
      have hprod : 0 ≤ a * (a * c - b ^ 2) := by nlinarith
      exact nonneg_of_mul_nonneg_right hprod hapos
  have hid : G 0 0 * G 1 1 - (G 0 1) ^ 2 = m ^ 2 + m * (a + c) + (a * c - b ^ 2) := by
    dsimp [a, b, c]; ring
  rw [hid]
  nlinarith

/-! ### 2. Compact Cauchy Footprint & Automatic `CauchyIncomingNullSheet` Upgrade -/

/-- For any compact subset `C ⊆ M` in a globally hyperbolic spacetime with achronal Cauchy surface
`A_cauchy`, `(J^-(C) ∪ J^+(C)) ∩ A_cauchy` is contained in a compact subset `K_sup ⊆ M`. -/
theorem exists_compact_cauchy_footprint_superset
    {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (hgh : IsGloballyHyperbolic T)
    {A_cauchy : Set M} (hA_ach : CauchySplitting.Achronal T A_cauchy)
    (hA_cau : T.IsCauchyOn A_cauchy Set.univ)
    {C : Set M} (hC : IsCompact C) :
    ∃ K_sup : Set M, IsCompact K_sup ∧
      (T.causalPast C ∪ T.causalFuture C) ∩ A_cauchy ⊆ K_sup := by
  classical
  have hne_fut : ∀ p : M, {q : M | T.Chronological p q}.Nonempty := fun p =>
    closure_nonempty_iff.mp ⟨p, (T.self_mem_closure_chronological p).1⟩
  have hne_past : ∀ p : M, {q : M | T.Chronological q p}.Nonempty := fun p =>
    closure_nonempty_iff.mp ⟨p, (T.self_mem_closure_chronological p).2⟩
  let q_fut : M → M := fun p => (hne_fut p).some
  let q_past : M → M := fun p => (hne_past p).some
  have hq_fut : ∀ p : M, T.Chronological p (q_fut p) := fun p => (hne_fut p).some_mem
  have hq_past : ∀ p : M, T.Chronological (q_past p) p := fun p => (hne_past p).some_mem
  obtain ⟨t_fut, hcov_fut⟩ := hC.elim_finite_subcover
    (fun p => T.chronologicalPast {q_fut p})
    (fun p => T.isOpen_chronologicalPast {q_fut p})
    (fun p hp => Set.mem_iUnion.mpr ⟨p, q_fut p, rfl, hq_fut p⟩)
  obtain ⟨t_past, hcov_past⟩ := hC.elim_finite_subcover
    (fun p => T.chronologicalFuture {q_past p})
    (fun p => T.isOpen_chronologicalFuture {q_past p})
    (fun p hp => Set.mem_iUnion.mpr ⟨p, q_past p, rfl, hq_past p⟩)
  let K_minus : Set M := ⋃ p ∈ t_fut, (T.causalPast {q_fut p} ∩ A_cauchy)
  let K_plus : Set M := ⋃ p ∈ t_past, (T.causalFuture {q_past p} ∩ A_cauchy)
  have hK_minus : IsCompact K_minus :=
    t_fut.isCompact_biUnion fun p _ =>
      MGHD.isCompact_causalPast_inter_cauchy T hgh.1 hgh.2 hA_ach hA_cau (q_fut p)
  have hK_plus : IsCompact K_plus :=
    t_past.isCompact_biUnion fun p _ =>
      MGHD.isCompact_causalFuture_inter_cauchy T hgh.1 hgh.2 hA_ach hA_cau (q_past p)
  refine ⟨K_minus ∪ K_plus, hK_minus.union hK_plus, ?_⟩
  rintro z ⟨hz_union, hz_A⟩
  rcases hz_union with ⟨w, hwC, hzw⟩ | ⟨w, hwC, hwz⟩
  · have hw_cov := hcov_fut hwC
    rw [Set.mem_iUnion₂] at hw_cov
    obtain ⟨p, hp_mem, _, rfl, hw_q⟩ := hw_cov
    left
    exact Set.mem_biUnion hp_mem ⟨⟨q_fut p, rfl, hzw.trans hw_q.causal⟩, hz_A⟩
  · have hw_cov := hcov_past hwC
    rw [Set.mem_iUnion₂] at hw_cov
    obtain ⟨p, hp_mem, _, rfl, hq_w⟩ := hw_cov
    right
    exact Set.mem_biUnion hp_mem ⟨⟨q_past p, rfl, hq_w.causal.trans hwz⟩, hz_A⟩

/-- Every point on a `CauchyIncomingNullSheet` lies in the causal future of its `τ = 0` start on
`A_cauchy`. -/
lemma CauchyIncomingNullSheet.causal_from_start
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {A_cauchy : Set M} {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : CauchyIncomingNullSheet g T D A_cauchy B₀)
    {y : B₀} {τ : ℝ} (hdom : (y, τ) ∈ sheetDomain N.τ_end) :
    T.Causal (N.Φ (y, 0)) (N.Φ (y, τ)) := by
  rcases eq_or_lt_of_le hdom.1 with rfl | hτ_pos
  · exact Relation.ReflTransGen.refl
  · let c : SmoothCurvePiece I₄ (N.Φ (y, 0)) (N.Φ (y, τ)) :=
      { start := 0
        finish := τ
        ordered := hτ_pos
        curve := fun t => N.Φ (y, t)
        start_eq := rfl
        finish_eq := rfl
        smooth := fun t ht => by
          have hqt : (y, t) ∈ N.U_sheet := N.domain_sub ⟨ht.1, ht.2.trans hdom.2⟩
          have hΦ_at : ContMDiffAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞ N.Φ (y, t) :=
            N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hqt)
          exact hΦ_at.comp t (contMDiffAt_const.prodMk contMDiffAt_id) }
    have hc : c.IsFutureCausal T := by
      intro t ht
      have hqt : (y, t) ∈ N.U_sheet := N.domain_sub ⟨ht.1, ht.2.trans hdom.2⟩
      obtain ⟨hne, hfc, _⟩ := N.future_null_vel (y, t) hqt
      exact ⟨hfc, hne⟩
    exact Relation.ReflTransGen.single ⟨c, hc⟩

/-- Upgrading any `CauchyIncomingNullSheet` whose initial footprint on `A_cauchy` avoids a superset
`K_sup` of `(J^-(S_set) ∪ J^+(S_set)) ∩ A_cauchy` into an `AchronalIncomingNullSheet` with identical
`endCut`. -/
def CauchyIncomingNullSheet.toAchronalIncomingNullSheet
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {A_cauchy S_set K_sup : Set M}
    (hK : (T.causalPast S_set ∪ T.causalFuture S_set) ∩ A_cauchy ⊆ K_sup)
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀]
    [SecondCountableTopology B₀] [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : CauchyIncomingNullSheet g T D A_cauchy B₀)
    (hesc : ∀ y : B₀, N.Φ (y, 0) ∉ K_sup) :
    AchronalIncomingNullSheet g T D S_set B₀ where
  U_sheet := N.U_sheet
  isOpen_U := N.isOpen_U
  τ_end := N.τ_end
  smooth_τ := N.smooth_τ
  nonneg_τ := N.nonneg_τ
  domain_sub := N.domain_sub
  Φ := N.Φ
  smooth_Φ := N.smooth_Φ
  isEmbedding_Φ := N.isEmbedding_Φ
  spacelike_cuts := N.spacelike_cuts
  null_geodesic := N.null_geodesic
  future_null_vel := N.future_null_vel
  orthogonal_cuts := N.orthogonal_cuts
  achronal := N.achronal
  disjoint_surface := by
    rw [Set.disjoint_left]
    rintro p hpS ⟨⟨y, τ⟩, hdom, rfl⟩
    have hc : T.Causal (N.Φ (y, 0)) (N.Φ (y, τ)) := N.causal_from_start hdom
    exact hesc y (hK ⟨Or.inl ⟨N.Φ (y, τ), hpS, hc⟩, N.start_on_cauchy y⟩)
  start_outside := fun y hy =>
    hesc y (hK ⟨Or.inr hy, N.start_on_cauchy y⟩)
  nonpos_initial_expansion := N.nonpos_initial_expansion

/-! ### 3. Lorentzian Cone Sign Lemma and Exterior Strip Fan Geometry -/

/-- If `X` is timelike (`g(X, X) < 0`) and pairs strictly negatively with a nonzero future-causal
vector `Xv`, then `X` itself is future-timelike (`g(T, X) < 0`). -/
lemma future_timelike_of_neg_pair_futureCausal
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (p : M)
    {X Xv : TangentSpace I₄ p}
    (hXX : g.form p X X < 0)
    (hXv_ne : Xv ≠ 0) (hXv_fc : g.FutureCausalAt (T.field p) Xv)
    (hpair : g.form p X Xv < 0) :
    g.form p (T.field p) X < 0 := by
  by_contra hnot
  rw [not_lt] at hnot
  rcases eq_or_lt_of_le hnot with hzero | hpos
  · have hX_ne : X ≠ 0 := fun h0 => by rw [h0] at hXX; simp at hXX
    have hsp := ObserverFrame.positive_perpendicular g (T.timelike p) hX_ne hzero.symm
    exact lt_irrefl 0 (hsp.trans hXX)
  · have hm_sq : g.form p (-X) (-X) < 0 := by simpa using hXX
    have hm_t : g.form p (T.field p) (-X) < 0 := by
      rw [map_neg]; linarith
    have hm_Xv := g.pair_neg_of_future (T.timelike p) hm_sq hm_t hXv_fc hXv_ne
    rw [map_neg, neg_apply] at hm_Xv
    linarith

lemma mfderiv_prod3_curve {f₁ f₂ : ℝ → ℝ} {f₃ : ℝ → V₂} {t : ℝ}
    {d₁ d₂ : ℝ} {d₃ : V₂}
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t)
    (one_t : TangentSpace 𝓘(ℝ, ℝ) t) (hone : id (α := ℝ) one_t = 1) :
    id (α := ℝ × ℝ × V₂)
      (mfderiv 𝓘(ℝ, ℝ) I_strip (fun s => (f₁ s, f₂ s, f₃ s)) t one_t) =
      (d₁, d₂, d₃) := by
  have hm₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f₁ t := h₁.differentiableAt.mdifferentiableAt
  have hm₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f₂ t := h₂.differentiableAt.mdifferentiableAt
  have hm₃ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ f₃ t := h₃.differentiableAt.mdifferentiableAt
  have hp1 := mfderiv_prodMk hm₁ (hm₂.prodMk hm₃)
  have hp2 := mfderiv_prodMk hm₂ hm₃
  have hv₁ : id (α := ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f₁ t one_t) = d₁ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f₁ t (id (α := ℝ) one_t) = d₁
    rw [hone, h₁.hasFDerivAt.fderiv]
    change (1 : ℝ) * d₁ = d₁
    exact one_mul d₁
  have hv₂ : id (α := ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f₂ t one_t) = d₂ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f₂ t (id (α := ℝ) one_t) = d₂
    rw [hone, h₂.hasFDerivAt.fderiv]
    change (1 : ℝ) * d₂ = d₂
    exact one_mul d₂
  have hv₃ : id (α := V₂) (mfderiv 𝓘(ℝ, ℝ) I₂ f₃ t one_t) = d₃ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f₃ t (id (α := ℝ) one_t) = d₃
    rw [hone, h₃.hasFDerivAt.fderiv]
    change (1 : ℝ) • d₃ = d₃
    exact one_smul ℝ d₃
  have happ1 := congrArg (fun L => id (α := ℝ × ℝ × V₂) (L one_t)) hp1
  have happ2 := congrArg (fun L => id (α := ℝ × V₂) (L one_t)) hp2
  change _ = (id (α := ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f₂ t one_t),
    id (α := V₂) (mfderiv 𝓘(ℝ, ℝ) I₂ f₃ t one_t)) at happ2
  rw [hv₂, hv₃] at happ2
  change _ = (id (α := ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f₁ t one_t),
    id (α := ℝ × V₂) (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) I₂)
      (fun s => (f₂ s, f₃ s)) t one_t)) at happ1
  rw [hv₁, happ2] at happ1
  exact happ1

lemma mfderiv_prod3_ang (u₀ v₀ : ℝ) (ϑ : V₂) (w : TangentSpace I₂ ϑ) :
    id (α := ℝ × ℝ × V₂)
      (mfderiv I₂ I_strip (fun ϑ' : V₂ => (u₀, v₀, ϑ')) ϑ w) =
      (0, 0, id (α := V₂) w) := by
  have hm₁ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (fun _ : V₂ => u₀) ϑ := mdifferentiableAt_const
  have hm₂ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (fun _ : V₂ => v₀) ϑ := mdifferentiableAt_const
  have hm₃ : MDifferentiableAt I₂ I₂ (fun ϑ' : V₂ => ϑ') ϑ := mdifferentiableAt_id
  have hp1 := mfderiv_prodMk hm₁ (hm₂.prodMk hm₃)
  have hp2 := mfderiv_prodMk hm₂ hm₃
  have hv₁ : id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : V₂ => u₀) ϑ w) = 0 := by
    rw [mfderiv_const]; rfl
  have hv₂ : id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : V₂ => v₀) ϑ w) = 0 := by
    rw [mfderiv_const]; rfl
  have hv₃ : id (α := V₂) (mfderiv I₂ I₂ (fun ϑ' : V₂ => ϑ') ϑ w) = id (α := V₂) w := by
    change id (α := V₂) (mfderiv I₂ I₂ id ϑ w) = id (α := V₂) w
    rw [mfderiv_id]; rfl
  have happ1 := congrArg (fun L => id (α := ℝ × ℝ × V₂) (L w)) hp1
  have happ2 := congrArg (fun L => id (α := ℝ × V₂) (L w)) hp2
  change _ = (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : V₂ => v₀) ϑ w),
    id (α := V₂) (mfderiv I₂ I₂ (fun ϑ' : V₂ => ϑ') ϑ w)) at happ2
  rw [hv₂, hv₃] at happ2
  change _ = (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : V₂ => u₀) ϑ w),
    id (α := ℝ × V₂) (mfderiv I₂ (ModelWithCorners.prod 𝓘(ℝ, ℝ) I₂)
      (fun ϑ' : V₂ => (v₀, ϑ')) ϑ w)) at happ1
  rw [hv₁, happ2] at happ1
  exact happ1

/-! ### 4. Proof of Clause 2 from Clause 1 -/

/-- **Clause 2 of `Claim.trappedSurfaceVisibility`**, deduced from the incoming-sheet bulk
causal-shadow area bound (Clause 1). -/
theorem cauchy_exterior_strip_censorship.{u, v, w}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hgh : IsGloballyHyperbolic T)
    {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {B₀ : Type w} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (h_shadow : ∀ N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀,
      inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
      inducedAreaMeasure g N.endCut {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)} ≤
        2 * inducedAreaMeasure g W.ι Set.univ)
    (A_cauchy : Set M)
    (hA_ach : CauchySplitting.Achronal T A_cauchy)
    (hA_cau : T.IsCauchyOn A_cauchy Set.univ)
    (F : CauchyExteriorStripFamily g T D A_cauchy B₀) :
    let c₀ := stripTimeScale F.c_lapse F.C_met F.C_shift
    let C₀ := stripAreaConst F.r_ang F.c_lapse F.c_met F.C_met
    let A_S := (inducedAreaMeasure g W.ι Set.univ).toReal
    0 < c₀ ∧ 0 < C₀ ∧
    (∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
      F.χ n (u_p, F.R n, 0) ∈ T.causalFuture (Set.range W.ι) →
        F.R n * min (F.u_plus n - u_p) (c₀ * F.R n) ≤ C₀ * A_S) ∧
    (∀ Δu : ℝ, 0 < Δu → ∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
      Δu ≤ F.u_plus n - u_p →
        F.χ n (u_p, F.R n, 0) ∉ T.causalFuture (Set.range W.ι)) := by
  let c₀ := stripTimeScale F.c_lapse F.C_met F.C_shift
  let C₀ := stripAreaConst F.r_ang F.c_lapse F.c_met F.C_met
  let κ := stripAperture F.r_ang F.c_lapse F.C_met
  let A_S := (inducedAreaMeasure g W.ι Set.univ).toReal
  have hc_met : 0 < F.c_met := F.hc_met
  have hc_lapse : 0 < F.c_lapse := F.hc_lapse
  have hC_shift : 0 ≤ F.C_shift := F.hC_shift
  have hC_met_pos : 0 < F.C_met := lt_of_lt_of_le hc_met F.hC_met
  have hc₀_pos : 0 < c₀ := stripTimeScale_pos hc_lapse hC_met_pos hC_shift
  have hC₀_pos : 0 < C₀ := stripAreaConst_pos F.hr_ang hc_lapse hc_met F.hC_met
  have hκ_pos : 0 < κ := stripAperture_pos F.hr_ang hc_lapse hC_met_pos
  have hA_fin : inducedAreaMeasure g W.ι Set.univ < ⊤ :=
    inducedAreaMeasure_univ_lt_top g W.ι W.smooth_ι W.spacelike
  have hA_S_nn : 0 ≤ A_S := ENNReal.toReal_nonneg
  obtain ⟨K_sup, hK_comp, hK_sub⟩ :=
    exists_compact_cauchy_footprint_superset T hgh hA_ach hA_cau
      (isCompact_range W.smooth_ι.continuous)
  have hwidth : ∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
      F.χ n (u_p, F.R n, 0) ∈ T.causalFuture (Set.range W.ι) →
        F.R n * min (F.u_plus n - u_p) (c₀ * F.R n) ≤ C₀ * A_S := by
    filter_upwards [F.incoming_sheet K_sup hK_comp] with n hn_sheet u_p hu_p hvis
    let R := F.R n
    have hR_pos : 0 < R := F.hR n
    let δ := min (F.u_plus n - u_p) (c₀ * R)
    have hδ_nn : 0 ≤ δ := le_min (sub_nonneg.mpr hu_p.2) (mul_pos hc₀_pos hR_pos).le
    rcases eq_or_lt_of_le hδ_nn with hδ_zero | hδ_pos
    · change R * δ ≤ C₀ * A_S
      rw [← hδ_zero, mul_zero]
      exact mul_nonneg hC₀_pos.le hA_S_nn
    · let u_cut := u_p + δ
      have hu_cut : u_cut ∈ Icc (F.u_minus n) (F.u_plus n) := by
        refine ⟨by linarith [hu_p.1], ?_⟩
        have h1 : δ ≤ F.u_plus n - u_p := min_le_left _ _
        linarith
      obtain ⟨N_c, hN_esc, hN_range⟩ := hn_sheet u_cut hu_cut
      let N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀ :=
        N_c.toAchronalIncomingNullSheet hK_sub hN_esc
      have hδR_pos : 0 < δ / R := div_pos hδ_pos hR_pos
      have hδR_le_c₀ : δ / R ≤ c₀ :=
        (div_le_iff₀ hR_pos).mpr (min_le_right _ _)
      have hδR_le_one : δ / R ≤ 1 := hδR_le_c₀.trans (stripTimeScale_le_one _ _ _)
      have hsqrt_le_one : Real.sqrt (δ / R) ≤ 1 := Real.sqrt_le_one.mpr hδR_le_one
      let r_fan := κ * Real.sqrt (δ / R)
      have hr_fan_pos : 0 < r_fan := mul_pos hκ_pos (Real.sqrt_pos.mpr hδR_pos)
      have hr_fan_lt : r_fan < F.r_ang := by
        have h1 : r_fan ≤ κ * 1 := mul_le_mul_of_nonneg_left hsqrt_le_one hκ_pos.le
        have h2 : κ ≤ F.r_ang / 2 := min_le_left _ _
        linarith [F.hr_ang]
      let K_fan : Set V₂ := Metric.closedBall (0 : V₂) r_fan
      let U_ang : Set V₂ := Metric.ball (0 : V₂) F.r_ang
      have hK_sub_U : K_fan ⊆ U_ang := Metric.closedBall_subset_ball hr_fan_lt
      let ψ : V₂ → M := fun ϑ => F.χ n (u_cut, 2 * R, ϑ)
      have hψ_box : ∀ ϑ ∈ U_ang,
          (u_cut, 2 * R, ϑ) ∈ exteriorStripBox (F.u_minus n) (F.u_plus n) R F.r_ang := by
        intro ϑ hϑ
        exact ⟨hu_cut, ⟨by linarith, le_rfl⟩, Metric.ball_subset_closedBall hϑ⟩
      have hψ_sm : ContMDiffOn I₂ I₄ ∞ ψ U_ang := by
        intro ϑ hϑ
        have hzU : (u_cut, 2 * R, ϑ) ∈ F.U_strip n := F.box_sub n (hψ_box ϑ hϑ)
        have hχ_at : ContMDiffAt I_strip I₄ ∞ (F.χ n) (u_cut, 2 * R, ϑ) :=
          (F.smooth_χ n).contMDiffAt ((F.isOpen_U_strip n).mem_nhds hzU)
        exact (hχ_at.comp ϑ
          (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id))).contMDiffWithinAt
      -- Every `ϑ ∈ K_fan` is reached from `F.χ n (u_p, R, 0)` by a future-timelike straight ray
      have hfan_causal : ∀ ϑ ∈ K_fan, ψ ϑ ∈ T.causalFuture (Set.range W.ι) := by
        intro ϑ hϑ
        have hϑ_norm : ‖ϑ‖ ≤ r_fan := by simpa [K_fan, Metric.mem_closedBall] using hϑ
        let z_ray : ℝ → ℝ × ℝ × V₂ := fun v =>
          (u_p + (δ / R) * (v - R), v, ((v - R) / R) • ϑ)
        have hz_box : ∀ v ∈ Icc R (2 * R),
            z_ray v ∈ exteriorStripBox (F.u_minus n) (F.u_plus n) R F.r_ang := by
          intro v hv
          have hs_nn : 0 ≤ (v - R) / R := div_nonneg (by linarith [hv.1]) hR_pos.le
          have hs_le1 : (v - R) / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith [hv.2])
          have hu_v : u_p + (δ / R) * (v - R) ∈ Icc (F.u_minus n) (F.u_plus n) := by
            have heq : (δ / R) * (v - R) = ((v - R) / R) * δ := by ring
            rw [heq]
            have h0 : 0 ≤ ((v - R) / R) * δ := mul_nonneg hs_nn hδ_pos.le
            have h1 : ((v - R) / R) * δ ≤ 1 * δ :=
              mul_le_mul_of_nonneg_right hs_le1 hδ_pos.le
            have h2 : δ ≤ F.u_plus n - u_p := min_le_left _ _
            exact ⟨by linarith [hu_p.1], by linarith⟩
          have hang_v : ((v - R) / R) • ϑ ∈ Metric.closedBall (0 : V₂) F.r_ang := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hs_nn]
            calc ((v - R) / R) * ‖ϑ‖ ≤ 1 * r_fan :=
                  mul_le_mul hs_le1 hϑ_norm (norm_nonneg _) zero_le_one
              _ ≤ F.r_ang := by linarith
          exact ⟨hu_v, hv, hang_v⟩
        have hstart_ray : F.χ n (z_ray R) = F.χ n (u_p, R, 0) := by
          dsimp [z_ray]; simp
        have hend_ray : F.χ n (z_ray (2 * R)) = ψ ϑ := by
          have h1 : 2 * R - R = R := by ring
          have h2 : (δ / R) * R = δ := div_mul_cancel₀ δ hR_pos.ne'
          have h3 : R / R = (1 : ℝ) := div_self hR_pos.ne'
          dsimp [z_ray, ψ, u_cut]
          rw [h1, h2, h3, one_smul]
        let c_ray : SmoothCurvePiece I₄ (F.χ n (u_p, R, 0)) (ψ ϑ) :=
          { start := R
            finish := 2 * R
            ordered := by linarith
            curve := fun v => F.χ n (z_ray v)
            start_eq := hstart_ray
            finish_eq := hend_ray
            smooth := fun v hv => by
              have hzU : z_ray v ∈ F.U_strip n := F.box_sub n (hz_box v hv)
              have hχ_at : ContMDiffAt I_strip I₄ ∞ (F.χ n) (z_ray v) :=
                (F.smooth_χ n).contMDiffAt ((F.isOpen_U_strip n).mem_nhds hzU)
              have hz_sm : ContMDiffAt 𝓘(ℝ, ℝ) I_strip ∞ z_ray v := by
                have h1 : ContDiff ℝ ∞ (fun s : ℝ => u_p + (δ / R) * (s - R)) :=
                  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
                have h3 : ContDiff ℝ ∞ (fun s : ℝ => ((s - R) / R) • ϑ) :=
                  ((contDiff_id.sub contDiff_const).div_const R).smul contDiff_const
                exact h1.contDiffAt.contMDiffAt.prodMk
                  (contMDiffAt_id.prodMk h3.contDiffAt.contMDiffAt)
              exact hχ_at.comp v hz_sm }
        have hc_time : c_ray.IsFutureTimelike T := by
          refine ⟨fun v hv => (c_ray.smooth v hv).contMDiffWithinAt, fun v hv => ?_⟩
          have hz_in := hz_box v hv
          have hzU : z_ray v ∈ F.U_strip n := F.box_sub n hz_in
          have hχ_md : MDifferentiableAt I_strip I₄ (F.χ n) (z_ray v) :=
            ((F.smooth_χ n).contMDiffAt ((F.isOpen_U_strip n).mem_nhds hzU)).mdifferentiableAt
              (by simp)
          have hd1 : HasDerivAt (fun s : ℝ => u_p + (δ / R) * (s - R)) (δ / R) v := by
            simpa using (((hasDerivAt_id v).sub_const R).const_mul (δ / R)).const_add u_p
          have hd2 : HasDerivAt (fun s : ℝ => s) 1 v := hasDerivAt_id v
          have hd3 : HasDerivAt (fun s : ℝ => ((s - R) / R) • ϑ) ((1 / R) • ϑ) v := by
            have hs : HasDerivAt (fun s : ℝ => (s - R) / R) (1 / R) v := by
              simpa [one_div] using ((hasDerivAt_id v).sub_const R).div_const R
            simpa using hs.smul_const ϑ
          have hz_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_strip z_ray v :=
            hd1.differentiableAt.mdifferentiableAt.prodMk
              (hd2.differentiableAt.mdifferentiableAt.prodMk
                hd3.differentiableAt.mdifferentiableAt)
          let one_v : TangentSpace 𝓘(ℝ, ℝ) v := (1 : ℝ)
          let w_vel : TangentSpace I_strip (z_ray v) := (δ / R, 1, (1 / R) • ϑ)
          have hdz : mfderiv 𝓘(ℝ, ℝ) I_strip z_ray v one_v = w_vel :=
            mfderiv_prod3_curve hd1 hd2 hd3 one_v rfl
          have hvel_eq : curveVelocity (I := I₄) c_ray.curve v =
              mfderiv I_strip I₄ (F.χ n) (z_ray v) w_vel := by
            unfold curveVelocity
            change mfderiv 𝓘(ℝ, ℝ) I₄ ((F.χ n) ∘ z_ray) v one_v = _
            rw [mfderiv_comp_apply v hχ_md hz_md, hdz]
          rw [hvel_eq]
          let X := mfderiv I_strip I₄ (F.χ n) (z_ray v) w_vel
          let Xv := mfderiv I_strip I₄ (F.χ n) (z_ray v) (0, 1, 0)
          -- Bound `g(X, X) < 0`
          have hXX_eq := F.pullback_metric n (z_ray v) hz_in
            (δ / R, 1, (1 / R) • ϑ) (δ / R, 1, (1 / R) • ϑ)
          let ξ : V₂ := (1 / R) • ϑ - (δ / R) • F.b n (z_ray v)
          have hξ_comp : ∀ a : Fin 2, ((1 / R) • ϑ) a - F.b n (z_ray v) a * (δ / R) = ξ a := by
            intro a; simp [ξ, mul_comm]
          have hγ_le : (∑ a : Fin 2, ∑ c : Fin 2,
              F.γ n (z_ray v) a c * (((1 / R) • ϑ) a - F.b n (z_ray v) a * (δ / R)) *
                (((1 / R) • ϑ) c - F.b n (z_ray v) c * (δ / R))) ≤
              F.C_met * R ^ 2 * ‖ξ‖ ^ 2 := by
            simp_rw [hξ_comp]
            exact (F.gamma_bounds n (z_ray v) hz_in ξ).2
          have hRξ : R * ‖ξ‖ ≤ (F.c_lapse / Real.sqrt F.C_met) * Real.sqrt (δ / R) := by
            have htri : ‖ξ‖ ≤ (1 / R) * ‖ϑ‖ + (δ / R) * ‖F.b n (z_ray v)‖ := by
              calc ‖ξ‖ ≤ ‖(1 / R) • ϑ‖ + ‖(δ / R) • F.b n (z_ray v)‖ := norm_sub_le _ _
                _ = (1 / R) * ‖ϑ‖ + (δ / R) * ‖F.b n (z_ray v)‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                      abs_of_pos (one_div_pos.mpr hR_pos), abs_of_pos hδR_pos]
            have hb_le := F.shift_bound n (z_ray v) hz_in
            have hR_mul : R * ‖ξ‖ ≤ r_fan + F.C_shift * (δ / R) := by
              calc R * ‖ξ‖ ≤ R * ((1 / R) * ‖ϑ‖ + (δ / R) * ‖F.b n (z_ray v)‖) :=
                    mul_le_mul_of_nonneg_left htri hR_pos.le
                _ = ‖ϑ‖ + δ * ‖F.b n (z_ray v)‖ := by
                    field_simp [hR_pos.ne']
                _ ≤ r_fan + δ * (F.C_shift / R) :=
                    add_le_add hϑ_norm (mul_le_mul_of_nonneg_left hb_le hδ_pos.le)
                _ = r_fan + F.C_shift * (δ / R) := by ring
            have hrf_le : r_fan ≤ (F.c_lapse / (2 * Real.sqrt F.C_met)) * Real.sqrt (δ / R) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
            have hcs_le : F.C_shift * (δ / R) ≤
                (F.c_lapse / (2 * Real.sqrt F.C_met)) * Real.sqrt (δ / R) := by
              have hsq_c0 : δ / R ≤ (F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met)) ^ 2 :=
                hδR_le_c₀.trans (min_le_right _ _)
              have hrt : Real.sqrt (δ / R) ≤
                  F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met) := by
                have hpos_rhs : 0 ≤ F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met) := by
                  have : 0 < F.C_shift + 1 := by linarith [F.hC_shift]
                  positivity
                simpa [Real.sqrt_sq hpos_rhs] using Real.sqrt_le_sqrt hsq_c0
              have h_id : δ / R = Real.sqrt (δ / R) * Real.sqrt (δ / R) :=
                (Real.mul_self_sqrt hδR_pos.le).symm
              have h_frac : F.C_shift * (F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met)) ≤
                  F.c_lapse / (2 * Real.sqrt F.C_met) := by
                have hs1 : 0 < F.C_shift + 1 := by linarith
                have hle1 : F.C_shift / (F.C_shift + 1) ≤ 1 :=
                  (div_le_one hs1).mpr (by linarith)
                have hsplit_eq :
                    F.C_shift * (F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met)) =
                    (F.C_shift / (F.C_shift + 1)) * (F.c_lapse / (2 * Real.sqrt F.C_met)) := by
                  field_simp [hs1.ne', (Real.sqrt_pos.mpr hC_met_pos).ne']
                calc F.C_shift * (F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met))
                    = (F.C_shift / (F.C_shift + 1)) * (F.c_lapse / (2 * Real.sqrt F.C_met)) :=
                        hsplit_eq
                  _ ≤ 1 * (F.c_lapse / (2 * Real.sqrt F.C_met)) :=
                        mul_le_mul_of_nonneg_right hle1 (by positivity)
                  _ = F.c_lapse / (2 * Real.sqrt F.C_met) := one_mul _
              have h_id_mul : F.C_shift * (δ / R) =
                  (F.C_shift * Real.sqrt (δ / R)) * Real.sqrt (δ / R) := by
                nth_rw 1 [h_id]; ring
              calc F.C_shift * (δ / R)
                  = (F.C_shift * Real.sqrt (δ / R)) * Real.sqrt (δ / R) := h_id_mul
                _ ≤ (F.C_shift * (F.c_lapse / (2 * (F.C_shift + 1) * Real.sqrt F.C_met))) *
                      Real.sqrt (δ / R) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hrt hC_shift) (Real.sqrt_nonneg _)
                _ ≤ (F.c_lapse / (2 * Real.sqrt F.C_met)) * Real.sqrt (δ / R) :=
                      mul_le_mul_of_nonneg_right h_frac (Real.sqrt_nonneg _)
            calc R * ‖ξ‖ ≤ r_fan + F.C_shift * (δ / R) := hR_mul
              _ ≤ (F.c_lapse / (2 * Real.sqrt F.C_met)) * Real.sqrt (δ / R) +
                    (F.c_lapse / (2 * Real.sqrt F.C_met)) * Real.sqrt (δ / R) :=
                    add_le_add hrf_le hcs_le
              _ = (F.c_lapse / Real.sqrt F.C_met) * Real.sqrt (δ / R) := by ring
          have hpos_term : F.C_met * R ^ 2 * ‖ξ‖ ^ 2 ≤ F.c_lapse ^ 2 * (δ / R) := by
            have hsq := mul_self_le_mul_self (by positivity) hRξ
            calc F.C_met * R ^ 2 * ‖ξ‖ ^ 2
                = F.C_met * ((R * ‖ξ‖) * (R * ‖ξ‖)) := by ring
              _ ≤ F.C_met * (((F.c_lapse / Real.sqrt F.C_met) * Real.sqrt (δ / R)) *
                    ((F.c_lapse / Real.sqrt F.C_met) * Real.sqrt (δ / R))) :=
                    mul_le_mul_of_nonneg_left hsq hC_met_pos.le
              _ = F.C_met * ((F.c_lapse ^ 2 / (Real.sqrt F.C_met) ^ 2) *
                    (Real.sqrt (δ / R) * Real.sqrt (δ / R))) := by ring
              _ = F.c_lapse ^ 2 * (δ / R) := by
                    rw [Real.sq_sqrt hC_met_pos.le, Real.mul_self_sqrt hδR_pos.le]
                    field_simp [hC_met_pos.ne']
          have hΩ_sq : F.c_lapse ^ 2 ≤ (F.Ω n (z_ray v)) ^ 2 := by
            have hΩ := F.lapse_lower n (z_ray v) hz_in
            nlinarith [F.hc_lapse]
          have hXX_lt : g.form (F.χ n (z_ray v)) X X < 0 := by
            change g.form (F.χ n (z_ray v)) X X = _ at hXX_eq
            have hneg_term : -2 * (F.Ω n (z_ray v)) ^ 2 * (δ / R * 1 + 1 * (δ / R)) ≤
                -4 * F.c_lapse ^ 2 * (δ / R) := by nlinarith
            have hstrict : 0 < F.c_lapse ^ 2 * (δ / R) := by positivity
            linarith [hXX_eq, hneg_term, hγ_le, hpos_term, hstrict]
          have hXXv_eq := F.pullback_metric n (z_ray v) hz_in
            (δ / R, 1, (1 / R) • ϑ) (0, 1, 0)
          have hXXv_lt : g.form (F.χ n (z_ray v)) X Xv < 0 := by
            change g.form (F.χ n (z_ray v)) X Xv = _ at hXXv_eq
            have hzero_sum : (∑ a : Fin 2, ∑ c : Fin 2,
                F.γ n (z_ray v) a c * (((1 / R) • ϑ) a - F.b n (z_ray v) a * (δ / R)) *
                  ((0 : V₂) c - F.b n (z_ray v) c * 0)) = 0 := by simp
            rw [hzero_sum] at hXXv_eq
            have hstrict : 0 < F.c_lapse ^ 2 * (δ / R) := by positivity
            nlinarith [hXXv_eq, hΩ_sq, hstrict]
          obtain ⟨hXv_ne, hXv_fc⟩ := F.future_dv n (z_ray v) hz_in
          exact ⟨hXX_lt,
            future_timelike_of_neg_pair_futureCausal g T (F.χ n (z_ray v))
              hXX_lt hXv_ne hXv_fc hXXv_lt⟩
        obtain ⟨x_s, hx_s, h_xs_p⟩ := hvis
        exact ⟨x_s, hx_s, h_xs_p.trans (Relation.ReflTransGen.single ⟨c_ray, hc_time.isFutureCausal⟩)⟩
      -- Compare the area of `K_fan` under `ψ` against `2 * Area(S)` via `N.endCut`
      let H_vis : Set B₀ := {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)}
      have hKH : ∀ ϑ ∈ K_fan, ψ ϑ ∈ N.endCut '' H_vis := by
        intro ϑ hϑ
        have h_in_range : ψ ϑ ∈ Set.range N.endCut :=
          hN_range ⟨ϑ, hK_sub_U hϑ, rfl⟩
        obtain ⟨y, hy_eq⟩ := h_in_range
        exact ⟨y, by simpa [H_vis, hy_eq] using hfan_causal ϑ hϑ, hy_eq⟩
      have harea_lo := lintegral_compact_le_inducedAreaMeasure_of_sub_range
        g N.endCut N.smooth_endCut N.isEmbedding_endCut N.spacelike_endCut
        Metric.isOpen_ball hψ_sm (F.inj_outer_cut n u_cut hu_cut) hN_range
        (isCompact_closedBall (0 : V₂) r_fan) hK_sub_U hKH
      have harea_hi : inducedAreaMeasure g N.endCut H_vis ≤
          2 * inducedAreaMeasure g W.ι Set.univ :=
        (h_shadow N).2
      -- Pointwise lower bound `F.c_met * R² ≤ √(gramDet2 ψ)` on `K_fan`
      have hdens_lo : ∀ ϑ ∈ K_fan,
          F.c_met * R ^ 2 ≤
            Real.sqrt (gramDet2 g (ψ ϑ)
              (mfderiv I₂ I₄ ψ ϑ (axes2 0))
              (mfderiv I₂ I₄ ψ ϑ (axes2 1))) := by
        intro ϑ hϑ
        have hz_in := hψ_box ϑ (hK_sub_U hϑ)
        have hzU : (u_cut, 2 * R, ϑ) ∈ F.U_strip n := F.box_sub n hz_in
        have hχ_md : MDifferentiableAt I_strip I₄ (F.χ n) (u_cut, 2 * R, ϑ) :=
          ((F.smooth_χ n).contMDiffAt ((F.isOpen_U_strip n).mem_nhds hzU)).mdifferentiableAt
            (by simp)
        have hdψ : ∀ a : Fin 2,
            mfderiv I₂ I₄ ψ ϑ (axes2 a) =
              mfderiv I_strip I₄ (F.χ n) (u_cut, 2 * R, ϑ) (0, 0, axes2 a) := by
          intro a
          have hang_md : MDifferentiableAt I₂ I_strip (fun ϑ' : V₂ => (u_cut, 2 * R, ϑ')) ϑ :=
            mdifferentiableAt_const.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
          let u_a : TangentSpace I₂ ϑ := axes2 a
          change mfderiv I₂ I₄ ((F.χ n) ∘ fun ϑ' : V₂ => (u_cut, 2 * R, ϑ')) ϑ u_a = _
          rw [mfderiv_comp_apply ϑ hχ_md hang_md u_a]
          have h3 := mfderiv_prod3_ang u_cut (2 * R) ϑ u_a
          change mfderiv I_strip I₄ (F.χ n) (u_cut, 2 * R, ϑ)
            (mfderiv I₂ I_strip (fun ϑ' : V₂ => (u_cut, 2 * R, ϑ')) ϑ u_a) = _
          congr 1
        have hax : ∀ a c : Fin 2,
            g.form (ψ ϑ) (mfderiv I₂ I₄ ψ ϑ (axes2 a)) (mfderiv I₂ I₄ ψ ϑ (axes2 c)) =
              F.γ n (u_cut, 2 * R, ϑ) a c := by
          intro a c
          rw [hdψ a, hdψ c]
          have hp := F.pullback_metric n (u_cut, 2 * R, ϑ) hz_in (0, 0, axes2 a) (0, 0, axes2 c)
          change g.form (ψ ϑ) _ _ = _ at hp
          rw [hp]
          fin_cases a <;> fin_cases c <;>
            simp [axes2, EuclideanSpace.basisFun_apply]
        have hdet_eq : gramDet2 g (ψ ϑ)
            (mfderiv I₂ I₄ ψ ϑ (axes2 0)) (mfderiv I₂ I₄ ψ ϑ (axes2 1)) =
            F.γ n (u_cut, 2 * R, ϑ) 0 0 * F.γ n (u_cut, 2 * R, ϑ) 1 1 -
              (F.γ n (u_cut, 2 * R, ϑ) 0 1) ^ 2 := by
          unfold gramDet2
          rw [hax 0 0, hax 1 1, hax 0 1]
        rw [hdet_eq]
        have hcoer_det := det2_ge_sq_of_coercive (F.γ n (u_cut, 2 * R, ϑ))
          (F.gamma_symm n (u_cut, 2 * R, ϑ) hz_in)
          (by positivity : 0 ≤ F.c_met * R ^ 2)
          (fun ξ => (F.gamma_bounds n (u_cut, 2 * R, ϑ) hz_in ξ).1)
        calc F.c_met * R ^ 2
            = Real.sqrt ((F.c_met * R ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (F.γ n (u_cut, 2 * R, ϑ) 0 0 * F.γ n (u_cut, 2 * R, ϑ) 1 1 -
                (F.γ n (u_cut, 2 * R, ϑ) 0 1) ^ 2) := Real.sqrt_le_sqrt hcoer_det
      have hconst_le : ENNReal.ofReal (Real.pi * F.c_met * κ ^ 2 * (R * δ)) ≤
          2 * inducedAreaMeasure g W.ι Set.univ := by
        have hvol_eq : ENNReal.ofReal (F.c_met * R ^ 2) * volume K_fan =
            ENNReal.ofReal (Real.pi * F.c_met * κ ^ 2 * (R * δ)) := by
          rw [EuclideanSpace.volume_closedBall_fin_two (0 : V₂) r_fan,
            sq (ENNReal.ofReal r_fan), ← ENNReal.ofReal_mul hr_fan_pos.le,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [r_fan]
          have hsq : Real.sqrt (δ / R) * Real.sqrt (δ / R) = δ / R :=
            Real.mul_self_sqrt hδR_pos.le
          calc F.c_met * R ^ 2 * (κ * Real.sqrt (δ / R) * (κ * Real.sqrt (δ / R)) * Real.pi)
              = Real.pi * F.c_met * κ ^ 2 * (R ^ 2 * (Real.sqrt (δ / R) * Real.sqrt (δ / R))) := by
                ring
            _ = Real.pi * F.c_met * κ ^ 2 * (R ^ 2 * (δ / R)) := by rw [hsq]
            _ = Real.pi * F.c_met * κ ^ 2 * (R * δ) := by field_simp [hR_pos.ne']
        rw [← hvol_eq, ← setLIntegral_const K_fan (ENNReal.ofReal (F.c_met * R ^ 2))]
        exact (setLIntegral_mono' measurableSet_closedBall fun ϑ hϑ =>
          ENNReal.ofReal_le_ofReal (hdens_lo ϑ hϑ)).trans (harea_lo.trans harea_hi)
      have hreal_le : Real.pi * F.c_met * κ ^ 2 * (R * δ) ≤ 2 * A_S := by
        have htop : (2 : ℝ≥0∞) * inducedAreaMeasure g W.ι Set.univ ≠ ⊤ :=
          ENNReal.mul_ne_top (by simp) hA_fin.ne
        have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).mpr hconst_le
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
        exact htr
      have hdenom_pos : 0 < Real.pi * F.c_met * κ ^ 2 := by positivity
      calc R * δ = (Real.pi * F.c_met * κ ^ 2 * (R * δ)) / (Real.pi * F.c_met * κ ^ 2) :=
            (mul_div_cancel_left₀ (R * δ) hdenom_pos.ne').symm
        _ ≤ (2 * A_S) / (Real.pi * F.c_met * κ ^ 2) :=
            div_le_div_of_nonneg_right hreal_le hdenom_pos.le
        _ = C₀ * A_S := by
            dsimp [C₀, stripAreaConst, κ]
            ring
  refine ⟨hc₀_pos, hC₀_pos, hwidth, ?_⟩
  intro Δu hΔu
  filter_upwards [hwidth,
    (tendsto_atTop.mp F.tendsto_R (Δu / c₀)),
    (tendsto_atTop.mp F.tendsto_R ((C₀ * A_S) / Δu + 1))] with n hn_w hn_c0 hn_big
    u_p hu_p hΔu_le hvis
  have h1 : Δu ≤ c₀ * F.R n := by
    have h := mul_le_mul_of_nonneg_left hn_c0 hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at h
  have hmin_ge : Δu ≤ min (F.u_plus n - u_p) (c₀ * F.R n) := le_min hΔu_le h1
  have hprod_le : F.R n * Δu ≤ C₀ * A_S :=
    (mul_le_mul_of_nonneg_left hmin_ge (F.hR n).le).trans (hn_w u_p hu_p hvis)
  have hprod_gt : C₀ * A_S < F.R n * Δu := by
    have h := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (lt_add_one ((C₀ * A_S) / Δu)) hn_big) hΔu
    rwa [div_mul_cancel₀ _ hΔu.ne'] at h
  exact not_lt_of_ge hprod_le hprod_gt

end TruthMines.Results.TrappedSurfaceVisibility
