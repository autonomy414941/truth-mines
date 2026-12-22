module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarMetric

/-!
# Step 4C-2: Smooth Parametric Interval Integrals and Hadamard Quotients in `r` and `q₀`

Establishes `RCLike`-free parametric differentiation under interval integrals, smooth radial
Hadamard quotients `hadamardQuotR` across `r = 0`, global continuous `(1 - y²)` pole quotients
`poleOneSubSqQuot`, and smooth single/double `q₀`-quotients `q0Quot` and `evenQ0SqQuot` across
`meridianArc2` (including both poles `q = (0, 0, ±1)`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Section C2B: Smooth Parametric Interval Integrals, Hadamard Quotients in `r` and `q₀`, and Global `S¹`-Averaged Wave Coefficients (`0 sorry`) -/

/-- Elementary 1D differentiation under `∫ s in a..b, φ t s` (`a ≤ b`) via uniform continuity on
compact `[t₀ - δ, t₀ + δ] × [a, b]` (`0 sorry`, zero `RCLike` diamonds). -/
lemma hasDerivAt_intervalIntegral_1d
    {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {φ φ_t : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b))
    (hφt_cont : ContinuousOn (Function.uncurry φ_t) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b))
    (hφ_deriv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ s ∈ Icc a b,
      HasDerivAt (fun z => φ z s) (φ_t t s) t) :
    HasDerivAt (fun t => ∫ s in a..b, φ t s) (∫ s in a..b, φ_t t₀ s) t₀ := by
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let K : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hφt_cont)
  let ε₁ : ℝ := ε / (b - a + 1)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by linarith)
  rcases huc ε₁ hε₁_pos with ⟨η₀, hη₀_pos, hη₀⟩
  let η : ℝ := min δ η₀
  have hη_pos : 0 < η := lt_min hδ hη₀_pos
  refine ⟨η, hη_pos, fun t ht_lt => ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hteq : t = t₀
  · subst hteq; simp [hε]
  · have ht_dist : |t - t₀| < η := by rwa [Real.dist_eq] at ht_lt
    have ht_le_δ : |t - t₀| ≤ δ := (lt_of_lt_of_le ht_dist (min_le_left _ _)).le
    have ht_lt_η₀ : |t - t₀| < η₀ := lt_of_lt_of_le ht_dist (min_le_right _ _)
    have hseg_mem : ∀ u ∈ Icc (0 : ℝ) 1, t₀ + u * (t - t₀) ∈ Icc (t₀ - δ) (t₀ + δ) := by
      intro u hu
      have habs : |u * (t - t₀)| ≤ δ := by
        rw [abs_mul, abs_of_nonneg hu.1]
        calc u * |t - t₀| ≤ 1 * δ := mul_le_mul hu.2 ht_le_δ (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ
      have h1 := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    have ht_mem : t ∈ Icc (t₀ - δ) (t₀ + δ) := by simpa using hseg_mem 1 ⟨zero_le_one, le_rfl⟩
    have ht0_mem : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := by simpa using hseg_mem 0 ⟨le_rfl, zero_le_one⟩
    have hφ_t_int : IntervalIntegrable (fun s => φ t s) volume a b :=
      (hφ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨ht_mem, hs⟩).intervalIntegrable_of_Icc hab
    have hφ_t0_int : IntervalIntegrable (fun s => φ t₀ s) volume a b :=
      (hφ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨ht0_mem, hs⟩).intervalIntegrable_of_Icc hab
    have hφt_t0_int : IntervalIntegrable (fun s => φ_t t₀ s) volume a b :=
      (hφt_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨ht0_mem, hs⟩).intervalIntegrable_of_Icc hab
    have hpt_err : ∀ s ∈ Icc a b,
        |φ t s - φ t₀ s - (t - t₀) * φ_t t₀ s| ≤ |t - t₀| * ε₁ := by
      intro s hs
      have hftc : (t - t₀) * (∫ u in (0 : ℝ)..1, φ_t (t₀ + u * (t - t₀)) s) =
          φ t s - φ t₀ s := by
        have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun w => φ (t₀ + w * (t - t₀)) s)
              ((t - t₀) * φ_t (t₀ + u * (t - t₀)) s) u := by
          rw [Set.uIcc_of_le zero_le_one]
          intro u hu
          have hlin : HasDerivAt (fun w : ℝ => t₀ + w * (t - t₀)) (t - t₀) u := by
            have hm : HasDerivAt (fun w : ℝ => w * (t - t₀)) (1 * (t - t₀)) u :=
              (hasDerivAt_id' u).mul_const (t - t₀)
            have ha := (hasDerivAt_const u t₀).fun_add hm
            rwa [zero_add, one_mul] at ha
          have hc0 := (hφ_deriv (t₀ + u * (t - t₀)) (hseg_mem u hu) s hs).comp u hlin
          change HasDerivAt (fun w => φ (t₀ + w * (t - t₀)) s)
            (φ_t (t₀ + u * (t - t₀)) s * (t - t₀)) u at hc0
          rwa [mul_comm] at hc0
        have hc_u : ContinuousOn (fun u => (t - t₀) * φ_t (t₀ + u * (t - t₀)) s)
            (uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact continuousOn_const.mul
            (hφt_cont.comp ((continuousOn_const.add
              (continuousOn_id.mul continuousOn_const)).prodMk continuousOn_const)
              fun u hu => ⟨hseg_mem u hu, hs⟩)
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_u.intervalIntegrable
        rw [intervalIntegral.integral_const_mul] at hi
        have h1 : t₀ + 1 * (t - t₀) = t := by ring
        have h0 : t₀ + 0 * (t - t₀) = t₀ := by ring
        rwa [h1, h0] at hi
      have hdiff_eq : φ t s - φ t₀ s - (t - t₀) * φ_t t₀ s =
          (t - t₀) * ∫ u in (0 : ℝ)..1, (φ_t (t₀ + u * (t - t₀)) s - φ_t t₀ s) := by
        have hi1 : IntervalIntegrable (fun u => φ_t (t₀ + u * (t - t₀)) s) volume 0 1 :=
          (hφt_cont.comp ((continuousOn_const.add
            (continuousOn_id.mul continuousOn_const)).prodMk continuousOn_const)
            fun u hu => ⟨hseg_mem u hu, hs⟩).intervalIntegrable_of_Icc zero_le_one
        rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, mul_sub, hftc]
      rw [hdiff_eq, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hub : ∀ u ∈ Ioc (0 : ℝ) 1,
          ‖φ_t (t₀ + u * (t - t₀)) s - φ_t t₀ s‖ ≤ ε₁ := by
        intro u hu
        have hu_cc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        have hd_p : dist (t₀ + u * (t - t₀), s) (t₀, s) < η₀ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          have h1 : |(t₀ + u * (t - t₀)) - t₀| = u * |t - t₀| := by
            rw [show (t₀ + u * (t - t₀)) - t₀ = u * (t - t₀) by ring,
                abs_mul, abs_of_nonneg hu_cc.1]
          rw [h1, max_eq_left (mul_nonneg hu_cc.1 (abs_nonneg _))]
          calc u * |t - t₀| ≤ 1 * |t - t₀| := mul_le_mul_of_nonneg_right hu_cc.2 (abs_nonneg _)
            _ < η₀ := by rwa [one_mul]
        have hlt := hη₀ (t₀ + u * (t - t₀), s) ⟨hseg_mem u hu_cc, hs⟩ (t₀, s) ⟨ht0_mem, hs⟩ hd_p
        rw [Real.dist_eq] at hlt
        rw [Real.norm_eq_abs]
        exact hlt.le
      have hin := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε₁) fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact hub u hu
      simpa [Real.norm_eq_abs] using hin
    have hint_eq :
        (∫ s in a..b, φ t s) - (∫ s in a..b, φ t₀ s) - (t - t₀) * (∫ s in a..b, φ_t t₀ s) =
          ∫ s in a..b, (φ t s - φ t₀ s - (t - t₀) * φ_t t₀ s) := by
      rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hφ_t_int hφ_t0_int,
          ← intervalIntegral.integral_sub (hφ_t_int.sub hφ_t0_int) (hφt_t0_int.const_mul _)]
    have hin_tot := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := |t - t₀| * ε₁)
      (f := fun s => φ t s - φ t₀ s - (t - t₀) * φ_t t₀ s) fun s hs => by
        rw [Set.uIoc_of_le hab] at hs
        rw [Real.norm_eq_abs]
        exact hpt_err s ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, ← hint_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at hin_tot
    have hpos_d : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hteq)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs, abs_abs]
    have hmul_le : |t - t₀|⁻¹ * |(∫ s in a..b, φ t s) - (∫ s in a..b, φ t₀ s) -
        (t - t₀) * (∫ s in a..b, φ_t t₀ s)| ≤ (b - a) * ε₁ := by
      have hm := mul_le_mul_of_nonneg_left hin_tot (inv_nonneg.mpr hpos_d.le)
      have hc : |t - t₀|⁻¹ * (|t - t₀| * ε₁ * (b - a)) = (b - a) * ε₁ := by
        field_simp [hpos_d.ne']
      rwa [hc] at hm
    have hlt_eps : (b - a) * ε₁ < ε := by
      dsimp [ε₁]
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < b - a + 1)]
      nlinarith [hε]
    have hrew : (∫ s in a..b, φ t s) - (∫ s in a..b, φ t₀ s) -
        (t - t₀) • (∫ s in a..b, φ_t t₀ s) =
        (∫ s in a..b, φ t s) - (∫ s in a..b, φ t₀ s) -
        (t - t₀) * (∫ s in a..b, φ_t t₀ s) := by simp [smul_eq_mul]
    rw [hrew]
    exact lt_of_le_of_lt hmul_le hlt_eps

/-- Finite-dimensional partial-to-Fréchet differentiability lemma: continuous directional
derivatives along a finite dual spanning frame `(e, proj)` assemble into `HasFDerivAt` (`0 sorry`). -/
lemma hasFDerivAt_of_span_continuous_partials
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (e : Fin m → H) (proj : Fin m → (H →L[ℝ] ℝ))
    (hSpan : ∀ v : H, v = ∑ k : Fin m, (proj k v) • (e k))
    {U : Set H} (hOpen : IsOpen U)
    {g : H → ℝ} {dg : Fin m → H → ℝ}
    (hdg_cont : ∀ k : Fin m, ContinuousOn (dg k) U)
    (hdg_deriv : ∀ x ∈ U, ∀ k : Fin m,
      HasDerivAt (fun t : ℝ => g (x + t • e k)) (dg k x) 0)
    {x₀ : H} (hx₀ : x₀ ∈ U) :
    HasFDerivAt g (∑ k : Fin m, (dg k x₀) • (proj k)) x₀ := by
  rw [hasFDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.isOpen_iff.mp hOpen x₀ hx₀ with ⟨r_U, hrU_pos, hball_U⟩
  let C_frame : ℝ := 1 + ∑ k : Fin m, ‖proj k‖ * ‖e k‖
  have hCf_pos : 0 < C_frame := by
    have hnn : 0 ≤ ∑ k : Fin m, ‖proj k‖ * ‖e k‖ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp [C_frame]; linarith
  let C_proj : ℝ := 1 + ∑ k : Fin m, ‖proj k‖
  have hCp_pos : 0 < C_proj := by
    have hnn : 0 ≤ ∑ k : Fin m, ‖proj k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
    dsimp [C_proj]; linarith
  let ε₁ : ℝ := ε / (2 * C_proj)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  have hdg_contAt : ∀ k : Fin m, ContinuousAt (dg k) x₀ :=
    fun k => (hdg_cont k).continuousAt (hOpen.mem_nhds hx₀)
  have hex_δ : ∀ k : Fin m, ∃ δk > 0, ∀ y : H, dist y x₀ < δk → |dg k y - dg k x₀| < ε₁ := by
    intro k
    rcases Metric.continuousAt_iff.mp (hdg_contAt k) ε₁ hε₁_pos with ⟨δk, hδk, hk⟩
    exact ⟨δk, hδk, fun y hy => by simpa [Real.dist_eq] using hk hy⟩
  choose δ_fn hδ_pos hδ_bd using hex_δ
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨r_U, hrU_pos, fun x _ => ?_⟩
    have hv0 : x - x₀ = 0 := by simpa using hSpan (x - x₀)
    have hx_eq : x = x₀ := sub_eq_zero.mp hv0
    subst hx_eq; simp [hε]
  · have hne : (univ : Finset (Fin m)).Nonempty :=
      univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0))
    let δ_min : ℝ := (univ : Finset (Fin m)).inf' hne δ_fn
    have hδmin_pos : 0 < δ_min := (Finset.lt_inf'_iff hne).mpr fun k _ => hδ_pos k
    let η : ℝ := min (r_U / C_frame) (δ_min / C_frame)
    have hη_pos : 0 < η := lt_min (div_pos hrU_pos hCf_pos) (div_pos hδmin_pos hCf_pos)
    refine ⟨η, hη_pos, fun x hx_lt => ?_⟩
    rw [Real.dist_eq, sub_zero]
    let v : H := x - x₀
    by_cases hv0 : ‖v‖ = 0
    · have hx_eq : x = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hv0)
      subst hx_eq; simp [hε]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hv_lt : ‖v‖ < η := by simpa [dist_eq_norm, v] using hx_lt
      let partSum : ℕ → H := fun j =>
        x₀ + ∑ k : Fin m, if (k : ℕ) < j then (proj k v) • e k else 0
      have hps0 : partSum 0 = x₀ := by simp [partSum]
      have hpsm : partSum m = x := by
        dsimp [partSum]
        have hs : (∑ k : Fin m, if (k : ℕ) < m then (proj k v) • e k else 0) = v := by
          have h1 : (∑ k : Fin m, if (k : ℕ) < m then (proj k v) • e k else 0) =
              ∑ k : Fin m, (proj k v) • e k :=
            Finset.sum_congr rfl fun k _ => by simp [k.isLt]
          rw [h1, ← hSpan v]
        rw [hs]; dsimp [v]; abel
      have hseg_dist : ∀ (k : Fin m) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
          dist (partSum k + (u * proj k v) • e k) x₀ < min r_U δ_min := by
        intro k u hu
        rw [dist_eq_norm]
        have hdiff : (partSum k + (u * proj k v) • e k) - x₀ =
            (∑ j : Fin m, if (j : ℕ) < (k : ℕ) then (proj j v) • e j else 0) +
              (u * proj k v) • e k := by
          dsimp [partSum]; abel
        rw [hdiff]
        have hle1 : ‖(∑ j : Fin m, if (j : ℕ) < (k : ℕ) then (proj j v) • e j else 0) +
              (u * proj k v) • e k‖ ≤
            ∑ j : Fin m, ‖proj j‖ * ‖e j‖ * ‖v‖ := by
          have hrew : (∑ j : Fin m, if (j : ℕ) < (k : ℕ) then (proj j v) • e j else 0) +
                (u * proj k v) • e k =
              ∑ j : Fin m,
                (if (j : ℕ) < (k : ℕ) then (proj j v) • e j
                 else if j = k then (u * proj k v) • e k else 0) := by
            have hsplit : ∀ j : Fin m,
                (if (j : ℕ) < (k : ℕ) then (proj j v) • e j
                 else if j = k then (u * proj k v) • e k else (0 : H)) =
                (if (j : ℕ) < (k : ℕ) then (proj j v) • e j else 0) +
                (if j = k then (u * proj k v) • e k else 0) := by
              intro j
              by_cases hjk : (j : ℕ) < (k : ℕ)
              · have hjne : j ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hjk
                simp [hjk, hjne]
              · simp [hjk]
            rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hrew]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
          by_cases hjk : (j : ℕ) < (k : ℕ)
          · simp only [hjk, ↓reduceIte, norm_smul, Real.norm_eq_abs]
            have hp := (proj j).le_opNorm v
            rw [Real.norm_eq_abs] at hp
            calc |proj j v| * ‖e j‖ ≤ (‖proj j‖ * ‖v‖) * ‖e j‖ :=
                  mul_le_mul_of_nonneg_right hp (norm_nonneg _)
              _ = ‖proj j‖ * ‖e j‖ * ‖v‖ := by ring
          · simp only [hjk, ↓reduceIte]
            by_cases hjeq : j = k
            · subst hjeq
              simp only [↓reduceIte, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
              have hp := (proj j).le_opNorm v
              rw [Real.norm_eq_abs] at hp
              calc u * |proj j v| * ‖e j‖ ≤ 1 * (‖proj j‖ * ‖v‖) * ‖e j‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul hu.2 hp (abs_nonneg _) zero_le_one) (norm_nonneg _)
                _ = ‖proj j‖ * ‖e j‖ * ‖v‖ := by ring
            · simp only [hjeq, ↓reduceIte, norm_zero]
              positivity
        have hle2 : ∑ j : Fin m, ‖proj j‖ * ‖e j‖ * ‖v‖ ≤ C_frame * ‖v‖ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ hv_pos.le
          dsimp [C_frame]; linarith
        have hlt3 : C_frame * ‖v‖ < min r_U δ_min := by
          have hm := mul_lt_mul_of_pos_left hv_lt hCf_pos
          have hmin_eq : C_frame * η = min r_U δ_min := by
            dsimp [η]
            rw [mul_min_of_nonneg _ _ hCf_pos.le,
                mul_div_cancel₀ _ hCf_pos.ne', mul_div_cancel₀ _ hCf_pos.ne']
          rwa [hmin_eq] at hm
        exact lt_of_le_of_lt (le_trans hle1 hle2) hlt3
      -- Telescope g x - g x₀ - ∑ k, (proj k v) * dg k x₀ across k : Fin m
      have hstep_err : ∀ k : Fin m,
          |g (partSum (k + 1)) - g (partSum k) - proj k v * dg k x₀| ≤
            ‖proj k‖ * ‖v‖ * ε₁ := by
        intro k
        have hps_succ : partSum ((k : ℕ) + 1) = partSum k + (proj k v) • e k := by
          dsimp [partSum]
          rw [add_assoc]
          congr 1
          have hsplit : ∀ j : Fin m,
              (if (j : ℕ) < (k : ℕ) + 1 then (proj j v) • e j else (0 : H)) =
              (if (j : ℕ) < (k : ℕ) then (proj j v) • e j else 0) +
              (if j = k then (proj j v) • e j else 0) := by
            intro j
            by_cases hjk : (j : ℕ) < (k : ℕ)
            · have h1 : (j : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt hjk
              have h2 : j ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hjk
              simp [hjk, h1, h2]
            · by_cases hjeq : j = k
              · subst hjeq; simp
              · have h1 : ¬ ((j : ℕ) < (k : ℕ) + 1) := by
                  intro hlt
                  have hle := Nat.le_of_lt_succ hlt
                  rcases lt_or_eq_of_le hle with h | h
                  · exact hjk h
                  · exact hjeq (Fin.ext h)
                simp [hjk, hjeq, h1]
          rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hps_succ]
        let γ : ℝ → H := fun u => partSum k + (u * proj k v) • e k
        have hγ_U : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ U := fun u hu =>
          hball_U (lt_of_lt_of_le (hseg_dist k u hu) (min_le_left _ _))
        have hγ_deriv : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun w => g (γ w)) (proj k v * dg k (γ u)) u := by
          rw [Set.uIcc_of_le zero_le_one]
          intro u hu
          have hd0 := hdg_deriv (γ u) (hγ_U u hu) k
          have hm : HasDerivAt (fun w : ℝ => (w - u) * proj k v) (proj k v) u := by
            have h0 := ((hasDerivAt_id' u).sub_const u).mul_const (proj k v)
            rwa [one_mul] at h0
          have hd0' : HasDerivAt (fun t => g (γ u + t • e k)) (dg k (γ u))
              ((u - u) * proj k v) := by
            simpa only [sub_self, zero_mul] using hd0
          have hcomp := hd0'.comp u hm
          have hfn : ((fun t => g (γ u + t • e k)) ∘ fun w => (w - u) * proj k v) =
              fun w => g (γ w) := by
            ext w; dsimp [γ]; congr 1
            rw [sub_mul, sub_smul]; abel
          change HasDerivAt (((fun t => g (γ u + t • e k)) ∘ fun w => (w - u) * proj k v))
            (dg k (γ u) * proj k v) u at hcomp
          rw [hfn, mul_comm] at hcomp
          exact hcomp
        have hγ_cont : ContinuousOn (fun u => proj k v * dg k (γ u)) (uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          have hγc : Continuous γ :=
            continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
          exact continuousOn_const.mul ((hdg_cont k).comp hγc.continuousOn hγ_U)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ_cont.intervalIntegrable
        rw [intervalIntegral.integral_const_mul] at hftc
        have hγ1 : γ 1 = partSum k + (proj k v) • e k := by dsimp [γ]; rw [one_mul]
        have hγ0 : γ 0 = partSum k := by dsimp [γ]; simp
        rw [hγ1, hγ0] at hftc
        have hdiff_int :
            g (partSum k + (proj k v) • e k) - g (partSum k) - proj k v * dg k x₀ =
            proj k v * ∫ u in (0 : ℝ)..1, (dg k (γ u) - dg k x₀) := by
          have hi1 : IntervalIntegrable (fun u => dg k (γ u)) volume 0 1 := by
            have hγc : Continuous γ :=
              continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
            exact ((hdg_cont k).comp hγc.continuousOn hγ_U).intervalIntegrable_of_Icc zero_le_one
          rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, mul_sub, hftc]
        rw [hdiff_int, abs_mul]
        have hp_le : |proj k v| ≤ ‖proj k‖ * ‖v‖ := by
          simpa [Real.norm_eq_abs] using (proj k).le_opNorm v
        have hint_le : |∫ u in (0 : ℝ)..1, (dg k (γ u) - dg k x₀)| ≤ ε₁ := by
          have hin := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε₁) fun u hu => by
            rw [Set.uIoc_of_le zero_le_one] at hu
            rw [Real.norm_eq_abs]
            have hd_lt : dist (γ u) x₀ < δ_fn k :=
              lt_of_lt_of_le (lt_of_lt_of_le (hseg_dist k u ⟨hu.1.le, hu.2⟩) (min_le_right _ _))
                (Finset.inf'_le _ (mem_univ k))
            exact (hδ_bd k (γ u) hd_lt).le
          simpa [Real.norm_eq_abs] using hin
        calc |proj k v| * |∫ u in (0 : ℝ)..1, (dg k (γ u) - dg k x₀)|
            ≤ (‖proj k‖ * ‖v‖) * ε₁ :=
              mul_le_mul hp_le hint_le (abs_nonneg _) (by positivity)
          _ = ‖proj k‖ * ‖v‖ * ε₁ := by ring
      have htele : g (partSum m) - g (partSum 0) =
          ∑ k : Fin m, (g (partSum ((k : ℕ) + 1)) - g (partSum k)) := by
        rw [← Finset.sum_range_sub (fun j => g (partSum j)) m,
            ← Fin.sum_univ_eq_sum_range (fun j => g (partSum (j + 1)) - g (partSum j)) m]
      have htot_eq :
          g x - g x₀ - (∑ k : Fin m, (dg k x₀) • (proj k)) (x - x₀) =
            ∑ k : Fin m, (g (partSum ((k : ℕ) + 1)) - g (partSum k) - proj k v * dg k x₀) := by
        have hlin_eq : (∑ k : Fin m, (dg k x₀) • (proj k)) (x - x₀) =
            ∑ k : Fin m, proj k v * dg k x₀ := by
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [v]
          simp [smul_eq_mul, mul_comm]
        have gx_sub : g x - g x₀ = g (partSum m) - g (partSum 0) := by
          rw [hpsm, hps0]
        rw [gx_sub, htele, hlin_eq, ← Finset.sum_sub_distrib]
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
      have htot_le : ‖g x - g x₀ - (∑ k : Fin m, (dg k x₀) • (proj k)) (x - x₀)‖ ≤
          (∑ k : Fin m, ‖proj k‖) * ‖v‖ * ε₁ := by
        rw [Real.norm_eq_abs, htot_eq]
        calc |∑ k : Fin m, (g (partSum ((k : ℕ) + 1)) - g (partSum k) - proj k v * dg k x₀)|
            ≤ ∑ k : Fin m, |g (partSum ((k : ℕ) + 1)) - g (partSum k) - proj k v * dg k x₀| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin m, ‖proj k‖ * ‖v‖ * ε₁ :=
              Finset.sum_le_sum fun k _ => hstep_err k
          _ = (∑ k : Fin m, ‖proj k‖) * ‖v‖ * ε₁ := by
              rw [Finset.sum_mul, Finset.sum_mul]
      have hdiv_le : ‖x - x₀‖⁻¹ * ‖g x - g x₀ - (∑ k : Fin m, (dg k x₀) • (proj k)) (x - x₀)‖ ≤
          (∑ k : Fin m, ‖proj k‖) * ε₁ := by
        change ‖v‖⁻¹ * _ ≤ _
        have hm := mul_le_mul_of_nonneg_left htot_le (inv_nonneg.mpr hv_pos.le)
        have hc : ‖v‖⁻¹ * ((∑ k : Fin m, ‖proj k‖) * ‖v‖ * ε₁) =
            (∑ k : Fin m, ‖proj k‖) * ε₁ := by
          field_simp [hv_pos.ne']
        rwa [hc] at hm
      have hlt_eps : (∑ k : Fin m, ‖proj k‖) * ε₁ < ε := by
        have hs_nn : 0 ≤ ∑ k : Fin m, ‖proj k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
        dsimp [ε₁, C_proj]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [hε, hs_nn]
      exact lt_of_le_of_lt hdiv_le hlt_eps

/-- First Fréchet derivative under `∫ s in a..b, F (x, s)` on any open subset `U` of a normed
space `H` admitting a finite dual spanning frame `(e, proj)` (`a ≤ b`, `0 sorry`). -/
lemma hasFDerivAt_intervalIntegral_of_span
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (e : Fin m → H) (proj : Fin m → (H →L[ℝ] ℝ))
    (hSpan : ∀ v : H, v = ∑ k : Fin m, (proj k v) • (e k))
    {U : Set H} (hOpen : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {F : H × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (U ×ˢ Ioo (a - 1) (b + 1)))
    {x₀ : H} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ s in a..b, F (x, s))
      (∑ k : Fin m, (∫ s in a..b, fderiv ℝ F (x₀, s) (e k, 0)) • (proj k)) x₀ ∧
    (∀ v : H, fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ v =
      ∫ s in a..b, fderiv ℝ F (x₀, s) (v, 0)) := by
  have hOpenP : IsOpen (U ×ˢ Ioo (a - 1) (b + 1)) := hOpen.prod isOpen_Ioo
  have hIcc_sub : Icc a b ⊆ Ioo (a - 1) (b + 1) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let dg : Fin m → H → ℝ := fun k x => ∫ s in a..b, fderiv ℝ F (x, s) (e k, 0)
  have hdg_cont : ∀ k : Fin m, ContinuousOn (dg k) U := by
    intro k
    let ev_k : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e k, 0)
    have hFk_c : ContinuousOn (fun p : H × ℝ => fderiv ℝ F p (e k, 0))
        (U ×ˢ Ioo (a - 1) (b + 1)) :=
      ev_k.continuous.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen hOpenP le_rfl)
    intro x hx
    rcases Metric.isOpen_iff.mp hOpen x hx with ⟨ε, hε_pos, hball⟩
    have hB_sub : Metric.ball x ε ⊆ U := hball
    let Hk : Metric.ball x ε × ℝ → ℝ := fun ps => fderiv ℝ F (ps.1.1, ps.2) (e k, 0)
    -- Clamp s to [a, b] so Hk is continuous on Metric.ball x ε × ℝ
    let clampAB : ℝ → ℝ := fun s => max a (min b s)
    have hcl_c : Continuous clampAB := continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ s : ℝ, clampAB s ∈ Icc a b := fun s =>
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hcl_eq : ∀ s ∈ Icc a b, clampAB s = s := fun s hs => by
      dsimp [clampAB]; rw [min_eq_right hs.2, max_eq_right hs.1]
    let Hk_cl : Metric.ball x ε × ℝ → ℝ := fun ps => fderiv ℝ F (ps.1.1, clampAB ps.2) (e k, 0)
    have hHk_c : Continuous Hk_cl :=
      hFk_c.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (hcl_c.comp continuous_snd))
        fun ps => ⟨hB_sub ps.1.2, hIcc_sub (hcl_mem ps.2)⟩
    have hint_c : Continuous (fun y : Metric.ball x ε => ∫ s in a..b, Hk_cl (y, s)) :=
      continuous_parametric_intervalIntegral_of_continuous' hHk_c a b
    have hint_eq : ∀ y : Metric.ball x ε, (∫ s in a..b, Hk_cl (y, s)) = dg k y.1 := by
      intro y
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hab] at hs
      dsimp [Hk_cl]; rw [hcl_eq s hs]
    have hca : ContinuousAt (dg k) x := by
      rw [Metric.continuousAt_iff]
      intro ε' hε'
      rcases Metric.continuousAt_iff.mp
        (hint_c.continuousAt (x := ⟨x, Metric.mem_ball_self hε_pos⟩)) ε' hε' with ⟨δ', hδ', hball'⟩
      refine ⟨min ε δ', lt_min hε_pos hδ', fun y hy => ?_⟩
      have hy_ball : y ∈ Metric.ball x ε := lt_of_lt_of_le hy (min_le_left _ _)
      have hy_δ : dist (⟨y, hy_ball⟩ : Metric.ball x ε) ⟨x, Metric.mem_ball_self hε_pos⟩ < δ' :=
        lt_of_lt_of_le hy (min_le_right _ _)
      simpa [hint_eq] using hball' hy_δ
    exact hca.continuousWithinAt
  have hdg_deriv : ∀ x ∈ U, ∀ k : Fin m,
      HasDerivAt (fun t : ℝ => ∫ s in a..b, F (x + t • e k, s)) (dg k x) 0 := by
    intro x hx k
    rcases Metric.isOpen_iff.mp hOpen x hx with ⟨ε, hε_pos, hball⟩
    let δ : ℝ := ε / (2 * (‖e k‖ + 1))
    have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
    have hseg_U : ∀ t ∈ Icc ((0 : ℝ) - δ) (0 + δ), x + t • e k ∈ U := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have ht_abs : |t| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc |t| * ‖e k‖ ≤ δ * (‖e k‖ + 1) :=
            mul_le_mul ht_abs (by linarith) (norm_nonneg _) hδ_pos.le
        _ = ε / 2 := by dsimp [δ]; field_simp
        _ < ε := half_lt_self hε_pos
    let φ : ℝ → ℝ → ℝ := fun t s => F (x + t • e k, s)
    let φ_t : ℝ → ℝ → ℝ := fun t s => fderiv ℝ F (x + t • e k, s) (e k, 0)
    have hmap : Continuous (fun ts : ℝ × ℝ => (x + ts.1 • e k, ts.2)) :=
      (continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd
    have hφ_c : ContinuousOn (Function.uncurry φ) (Icc (0 - δ) (0 + δ) ×ˢ Icc a b) :=
      hF.continuousOn.comp hmap.continuousOn fun ts hts => ⟨hseg_U ts.1 hts.1, hIcc_sub hts.2⟩
    let ev_k : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e k, 0)
    have hφt_c : ContinuousOn (Function.uncurry φ_t) (Icc (0 - δ) (0 + δ) ×ˢ Icc a b) :=
      (ev_k.continuous.comp_continuousOn
        (hF.continuousOn_fderiv_of_isOpen hOpenP le_rfl)).comp hmap.continuousOn
        fun ts hts => ⟨hseg_U ts.1 hts.1, hIcc_sub hts.2⟩
    have hφ_d : ∀ t ∈ Icc (0 - δ) (0 + δ), ∀ s ∈ Icc a b,
        HasDerivAt (fun z => φ z s) (φ_t t s) t := by
      intro t ht s hs
      have hp : (x + t • e k, s) ∈ U ×ˢ Ioo (a - 1) (b + 1) := ⟨hseg_U t ht, hIcc_sub hs⟩
      have hd : DifferentiableAt ℝ F (x + t • e k, s) :=
        (hF.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt one_ne_zero
      have hγ1 : HasDerivAt (fun z : ℝ => x + z • e k) (e k) t := by
        have h0 := (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const (e k))
        rwa [zero_add, one_smul] at h0
      exact hd.hasFDerivAt.comp_hasDerivAt t (hγ1.prodMk (hasDerivAt_const t s))
    have hmain := hasDerivAt_intervalIntegral_1d hab hδ_pos hφ_c hφt_c hφ_d
    simpa [φ, φ_t, dg] using hmain
  have hfd := hasFDerivAt_of_span_continuous_partials
    (g := fun x => ∫ s in a..b, F (x, s)) e proj hSpan hOpen hdg_cont hdg_deriv hx₀
  refine ⟨hfd, fun v => ?_⟩
  rw [hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
  have hv_eq : (v, (0 : ℝ)) = ∑ k : Fin m, (proj k v) • (e k, (0 : ℝ)) := by
    ext
    · rw [Prod.fst_sum]; simpa using hSpan v
    · rw [Prod.snd_sum]; simp
  have hint_each : ∀ k ∈ (univ : Finset (Fin m)),
      IntervalIntegrable (fun s => (proj k v) * fderiv ℝ F (x₀, s) (e k, 0)) volume a b := by
    intro k _
    let ev_k : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e k, 0)
    have hc : ContinuousOn (fun s => fderiv ℝ F (x₀, s) (e k, 0)) (Icc a b) :=
      (ev_k.continuous.comp_continuousOn
        (hF.continuousOn_fderiv_of_isOpen hOpenP le_rfl)).comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hx₀, hIcc_sub hs⟩
    exact (hc.intervalIntegrable_of_Icc hab).const_mul (proj k v)
  have hterm : ∑ k : Fin m, ((dg k x₀) • (proj k)) v =
      ∑ k : Fin m, ∫ s in a..b, (proj k v) * fderiv ℝ F (x₀, s) (e k, 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [dg]
    rw [_root_.smul_apply, smul_eq_mul, mul_comm,
        ← intervalIntegral.integral_const_mul]
  rw [hterm, ← intervalIntegral.integral_finsetSum hint_each]
  refine intervalIntegral.integral_congr fun s _ => ?_
  conv_rhs => rw [hv_eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `x ↦ ∫ s in a..b, F (x, s)` on any open subset `U`
of a normed space `H` admitting an explicit finite dual spanning frame (`0 sorry`). -/
theorem contDiffOn_intervalIntegral_of_span
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (e : Fin m → H) (proj : Fin m → (H →L[ℝ] ℝ))
    (hSpan : ∀ v : H, v = ∑ k : Fin m, (proj k v) • (e k))
    {U : Set H} (hOpen : IsOpen U) {a b : ℝ} (hab : a ≤ b) :
    ∀ {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - 1) (b + 1)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U := by
  have hOpenP : IsOpen (U ×ˢ Ioo (a - 1) (b + 1)) := hOpen.prod isOpen_Ioo
  have hCLM_eq : ∀ L : H →L[ℝ] ℝ, L = ∑ k : Fin m, (L (e k)) • (proj k) := by
    intro L
    ext v
    conv_lhs => rw [hSpan v]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [smul_eq_mul, mul_comm]
  have hind : ∀ (n : ℕ) {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - 1) (b + 1)) →
      ContDiffOn ℝ n (fun x => ∫ s in a..b, F (x, s)) U := by
    intro n
    induction n with
    | zero =>
        intro F hF
        change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U
        rw [contDiffOn_zero]
        intro x₀ hx₀
        have hd := hasFDerivAt_intervalIntegral_of_span e proj hSpan hOpen hab
          (hF.of_le (by simp)) hx₀
        exact hd.1.continuousAt.continuousWithinAt
    | succ k ih =>
        intro F hF
        change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun x => ∫ s in a..b, F (x, s)) U
        rw [contDiffOn_succ_iff_fderiv_of_isOpen hOpen]
        refine ⟨?_, by simp, ?_⟩
        · intro x₀ hx₀
          exact (hasFDerivAt_intervalIntegral_of_span e proj hSpan hOpen hab
            (hF.of_le (by simp)) hx₀).1.differentiableAt.differentiableWithinAt
        · let g : H → ℝ := fun x => ∫ s in a..b, F (x, s)
          have hfg_eq : EqOn (fderiv ℝ g)
              (fun x => ∑ j : Fin m,
                (∫ s in a..b, fderiv ℝ F (x, s) (e j, 0)) • (proj j)) U := by
            intro x hx
            rw [hCLM_eq (fderiv ℝ g x)]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            exact (hasFDerivAt_intervalIntegral_of_span e proj hSpan hOpen hab
              (hF.of_le (by simp)) hx).2 (e j)
          refine (ContDiffOn.sum fun j _ => ?_).congr hfg_eq
          let ev_j : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e j, 0)
          have hFj_sm : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun p : H × ℝ => fderiv ℝ F p (e j, 0)) (U ×ˢ Ioo (a - 1) (b + 1)) :=
            ev_j.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hOpenP (by simp))
          exact (ih hFj_sm).smul contDiffOn_const
  intro F hF
  exact contDiffOn_infty.mpr fun n => hind n hF

/-- Explicit `4`-element dual spanning frame for `ℝ × Vec3`. -/
lemma exists_dual_span_r_vec3 :
    ∃ (e : Fin 4 → ℝ × Vec3) (proj : Fin 4 → ((ℝ × Vec3) →L[ℝ] ℝ)),
      ∀ v : ℝ × Vec3, v = ∑ k : Fin 4, (proj k v) • (e k) := by
  let e : Fin 4 → ℝ × Vec3 := fun k =>
    match k with
    | ⟨0, _⟩ => (1, 0)
    | ⟨1, _⟩ => (0, basisVec3 0)
    | ⟨2, _⟩ => (0, basisVec3 1)
    | ⟨3, _⟩ => (0, basisVec3 2)
  let proj : Fin 4 → ((ℝ × Vec3) →L[ℝ] ℝ) := fun k =>
    match k with
    | ⟨0, _⟩ => ContinuousLinearMap.fst ℝ ℝ Vec3
    | ⟨1, _⟩ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)
    | ⟨2, _⟩ => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)
    | ⟨3, _⟩ => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)
  refine ⟨e, proj, fun v => ?_⟩
  ext
  · simp [Fin.sum_univ_four, e, proj]
  · rename_i i
    fin_cases i <;> simp [Fin.sum_univ_four, e, proj, basisVec3, EuclideanSpace.single]

/-- Explicit `5`-element dual spanning frame for `ℝ × Vec3 × ℝ` (`DomVec3Phase`). -/
lemma exists_dual_span_domVec3Phase :
    ∃ (e : Fin 5 → DomVec3Phase) (proj : Fin 5 → (DomVec3Phase →L[ℝ] ℝ)),
      ∀ v : DomVec3Phase, v = ∑ k : Fin 5, (proj k v) • (e k) := by
  let snd1 := ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ)
  let pq := (ContinuousLinearMap.fst ℝ Vec3 ℝ).comp snd1
  let ps := (ContinuousLinearMap.snd ℝ Vec3 ℝ).comp snd1
  let e : Fin 5 → DomVec3Phase := fun k =>
    match k with
    | ⟨0, _⟩ => (1, 0, 0)
    | ⟨1, _⟩ => (0, basisVec3 0, 0)
    | ⟨2, _⟩ => (0, basisVec3 1, 0)
    | ⟨3, _⟩ => (0, basisVec3 2, 0)
    | ⟨4, _⟩ => (0, 0, 1)
  let proj : Fin 5 → (DomVec3Phase →L[ℝ] ℝ) := fun k =>
    match k with
    | ⟨0, _⟩ => ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)
    | ⟨1, _⟩ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp pq
    | ⟨2, _⟩ => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp pq
    | ⟨3, _⟩ => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp pq
    | ⟨4, _⟩ => ps
  refine ⟨e, proj, fun v => ?_⟩
  ext
  · simp [Fin.sum_univ_five, e, proj]
  · rename_i i
    fin_cases i <;> simp [Fin.sum_univ_five, e, proj, pq, snd1, basisVec3, EuclideanSpace.single]
  · simp [Fin.sum_univ_five, e, proj, ps, snd1]

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `p ↦ ∫ s in a..b, F (p, s)` on open `U ⊆ ℝ × Vec3`. -/
theorem contDiffOn_intervalIntegral_r_vec3
    {U : Set (ℝ × Vec3)} (hOpen : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {F : (ℝ × Vec3) × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - 1) (b + 1))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∫ s in a..b, F (p, s)) U := by
  rcases exists_dual_span_r_vec3 with ⟨e, proj, hSpan⟩
  exact contDiffOn_intervalIntegral_of_span e proj hSpan hOpen hab hF

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `p ↦ ∫ s in a..b, F (p, s)` on open
`U ⊆ DomVec3Phase`. -/
theorem contDiffOn_intervalIntegral_domVec3Phase
    {U : Set DomVec3Phase} (hOpen : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {F : DomVec3Phase × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - 1) (b + 1))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∫ s in a..b, F (p, s)) U := by
  rcases exists_dual_span_domVec3Phase with ⟨e, proj, hSpan⟩
  exact contDiffOn_intervalIntegral_of_span e proj hSpan hOpen hab hF

/-! ### Smooth Radial Hadamard Quotient across `r = 0` (`0 sorry`) -/

/-- Smooth radial Hadamard quotient `∫ s in 0..1, ∂_r F (s * r, q) ds` on `Ioo (-r_reg) r_reg ×ˢ O_reg`
(using a clamped weight `clampIcc (-1/2) 1 s` outside `[0, 1]` so the integrand maps into
`Ioo (-r_reg) r_reg ×ˢ O_reg` across all `s ∈ Ioo (-1) 2`, or directly on `r ∈ Ioo (-(r_reg/2)) (r_reg/2)`!). -/
def hadamardQuotR (F : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ F (s * p.1, p.2) (1, 0)

/-- On `Ioo (-(r_reg / 3)) (r_reg / 3) ×ˢ O_reg`, `(s * r, q) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg` for all
`s ∈ Ioo (-1) 2`, so `hadamardQuotR F` is `C^∞`, agrees with `F (r, q) / r` whenever `F (0, q) = 0`
and `r ≠ 0`, and preserves evenness in `q₀` (`0 sorry`). -/
theorem hadamardQuotR_properties
    {r_reg : ℝ} (hr_reg : 0 < r_reg) {O_reg : Set Vec3} (hOpen_O : IsOpen O_reg)
    {F : ℝ × Vec3 → ℝ}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    let r_sub := r_reg / 3
    ContDiffOn ℝ (⊤ : ℕ∞) (hadamardQuotR F) (Ioo (-r_sub) r_sub ×ˢ O_reg) ∧
    (∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg, F (0, q) = 0 → r ≠ 0 →
      hadamardQuotR F (r, q) = F (r, q) / r) ∧
    (∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      hadamardQuotR F (0, q) = fderiv ℝ F (0, q) (1, 0)) ∧
    ((∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
        mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
        F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) →
      ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
        mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
        hadamardQuotR F (r, mkVec3 (-u) 0 y) = hadamardQuotR F (r, mkVec3 u 0 y)) := by
  intro r_sub
  have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  have hOpenSub : IsOpen (Ioo (-r_sub) r_sub ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
  let ev1 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hdFr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p (1, 0))
      (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
    ev1.contDiff.comp_contDiffOn (hF_sm.fderiv_of_isOpen hOpenS (by simp))
  refine ⟨?_, ?_, ?_, ?_⟩
  · let Φ : (ℝ × Vec3) × ℝ → ℝ × Vec3 := fun ps => (ps.2 * ps.1.1, ps.1.2)
    have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
    have hΦ_maps : MapsTo Φ ((Ioo (-r_sub) r_sub ×ˢ O_reg) ×ˢ Ioo ((0 : ℝ) - 1) (1 + 1))
        (Ioo (-r_reg) r_reg ×ˢ O_reg) := by
      rintro ⟨⟨r, q⟩, s⟩ ⟨⟨hr, hq⟩, hs⟩
      refine ⟨⟨?_, ?_⟩, hq⟩
      · have hr_abs : |r| < r_reg / 3 := abs_lt.mpr hr
        have hs_abs : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hmul : |s * r| < 2 * (r_reg / 3) := by
          rw [abs_mul]
          calc |s| * |r| ≤ |s| * (r_reg / 3) :=
                mul_le_mul_of_nonneg_left hr_abs.le (abs_nonneg s)
            _ < 2 * (r_reg / 3) :=
                mul_lt_mul_of_pos_right hs_abs (by linarith)
        linarith [(abs_lt.mp hmul).1, hr_reg]
      · have hr_abs : |r| < r_reg / 3 := abs_lt.mpr hr
        have hs_abs : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hmul : |s * r| < 2 * (r_reg / 3) := by
          rw [abs_mul]
          calc |s| * |r| ≤ |s| * (r_reg / 3) :=
                mul_le_mul_of_nonneg_left hr_abs.le (abs_nonneg s)
            _ < 2 * (r_reg / 3) :=
                mul_lt_mul_of_pos_right hs_abs (by linarith)
        linarith [(abs_lt.mp hmul).2, hr_reg]
    have hint_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => fderiv ℝ F (Φ ps) (1, 0))
        ((Ioo (-r_sub) r_sub ×ˢ O_reg) ×ˢ Ioo ((0 : ℝ) - 1) (1 + 1)) :=
      hdFr_sm.comp hΦ_sm.contDiffOn hΦ_maps
    exact contDiffOn_intervalIntegral_r_vec3 hOpenSub zero_le_one hint_sm
  · intro r hr q hq hF0 hr_ne
    have hsr_mem : ∀ s ∈ Icc (0 : ℝ) 1, (s * r, q) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg := by
      intro s hs
      refine ⟨⟨?_, ?_⟩, hq⟩
      · rcases le_total 0 r with h0r | hr0
        · linarith [mul_nonneg hs.1 h0r, hr.1]
        · nlinarith [hs.1, hs.2, hr.1, hr0]
      · rcases le_total 0 r with h0r | hr0
        · nlinarith [hs.1, hs.2, hr.2, h0r]
        · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hr0, hr.2]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => F (u * r, q)) (r * fderiv ℝ F (s * r, q) (1, 0)) s := by
      rw [Set.uIcc_of_le zero_le_one]
      intro s hs
      have hp := hsr_mem s hs
      have hd : DifferentiableAt ℝ F (s * r, q) :=
        (hF_sm.contDiffAt (hOpenS.mem_nhds hp)).differentiableAt (by simp)
      have hγ1 : HasDerivAt (fun u : ℝ => u * r) r s := by
        simpa using (hasDerivAt_id' s).mul_const r
      have hγ : HasDerivAt (fun u : ℝ => (u * r, q)) (r, 0) s :=
        hγ1.prodMk (hasDerivAt_const s q)
      have hc := hd.hasFDerivAt.comp_hasDerivAt s hγ
      have hv : ((r : ℝ), (0 : Vec3)) = r • ((1 : ℝ), (0 : Vec3)) := by ext <;> simp
      rwa [hv, map_smul, smul_eq_mul] at hc
    have hcont : ContinuousOn (fun s => r * fderiv ℝ F (s * r, q) (1, 0)) (uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hc1 : ContinuousOn (fun s => fderiv ℝ F (s * r, q) (1, 0)) (Icc (0 : ℝ) 1) :=
        hdFr_sm.continuousOn.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          fun s hs => hsr_mem s hs
      exact continuousOn_const.mul hc1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
    simp only [one_mul, zero_mul, hF0, sub_zero] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    unfold hadamardQuotR
    field_simp [hr_ne]
    linarith
  · intro _ _ q _
    unfold hadamardQuotR
    simp [intervalIntegral.integral_const]
  · intro hF_even r hr u y hu hnu
    have hd_even := even_q0_fderiv_r hOpen_O hF_sm hF_even
    unfold hadamardQuotR
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hsr : s * r ∈ Ioo (-r_reg) r_reg := by
      constructor
      · rcases le_total 0 r with h0r | hr0
        · linarith [mul_nonneg hs.1 h0r, hr.1]
        · nlinarith [hs.1, hs.2, hr.1, hr0]
      · rcases le_total 0 r with h0r | hr0
        · nlinarith [hs.1, hs.2, hr.2, h0r]
        · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hr0, hr.2]
    exact hd_even (s * r) hsr u y hu hnu

/-! ### Global Continuous `(1 - y²)` Pole Quotient Constructor (`0 sorry`) -/

/-- For any globally `C¹`-in-`y` continuous profile `g : ℝ → ℝ → ℝ` with continuous `y`-derivative
`g_y : ℝ → ℝ → ℝ` vanishing at both poles (`g t 1 = 0` and `g t (-1) = 0` for all `t : ℝ`),
`g t y / (1 - y²)` extends across `y = ±1` to a globally continuous function `q_diff : ℝ → ℝ → ℝ`
(`Continuous (Function.uncurry q_diff)`) satisfying `g t y = (1 - y²) * q_diff t y` everywhere on
`ℝ × ℝ` (`0 sorry`). -/
def poleOneSubSqQuot (g g_y : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  if y = 1 then
    -(1 / 2 : ℝ) * g_y t 1
  else if y = -1 then
    (1 / 2 : ℝ) * g_y t (-1)
  else
    g t y / (1 - y ^ 2)

theorem poleOneSubSqQuot_spec
    {g g_y : ℝ → ℝ → ℝ}
    (hg_cont : Continuous (Function.uncurry g))
    (hgy_cont : Continuous (Function.uncurry g_y))
    (hgy_deriv : ∀ t y : ℝ, HasDerivAt (fun z => g t z) (g_y t y) y)
    (hg_pos1 : ∀ t : ℝ, g t 1 = 0)
    (hg_neg1 : ∀ t : ℝ, g t (-1) = 0) :
    (∀ t y : ℝ, g t y = (1 - y ^ 2) * poleOneSubSqQuot g g_y t y) ∧
    Continuous (Function.uncurry (poleOneSubSqQuot g g_y)) := by
  refine ⟨?_, ?_⟩
  · intro t y
    unfold poleOneSubSqQuot
    by_cases h1 : y = 1
    · subst h1; simp [hg_pos1 t]
    · by_cases hm1 : y = -1
      · subst hm1; simp [hg_neg1 t]
      · simp only [h1, hm1, ↓reduceIte]
        have hne : 1 - y ^ 2 ≠ 0 := by
          intro h0
          have hsq : y ^ 2 = 1 ^ 2 := by linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
          · exact h1 rfl
          · exact hm1 rfl
        field_simp [hne]
  · rw [continuous_iff_continuousAt]
    rintro ⟨t₀, y₀⟩
    by_cases h1 : y₀ = 1
    · subst h1
      let Q₁ : ℝ × ℝ → ℝ :=
        fun p => -(1 / (1 + p.2)) * ∫ s in (0 : ℝ)..1, g_y p.1 (1 + s * (p.2 - 1))
      have hQ₁_contAt : ContinuousAt Q₁ (t₀, 1) := by
        let H₁ : (ℝ × ℝ) × ℝ → ℝ :=
          fun ps => g_y ps.1.1 ((1 : ℝ) + ps.2 * (ps.1.2 - (1 : ℝ)))
        have hH₁_c : Continuous H₁ :=
          hgy_cont.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_const (y := (1 : ℝ))).add (continuous_snd.mul
              ((continuous_snd.comp continuous_fst).sub (continuous_const (y := (1 : ℝ)))))))
        have hint_c : Continuous (fun p : ℝ × ℝ =>
            ∫ s in (0 : ℝ)..1, g_y p.1 (1 + s * (p.2 - 1))) :=
          continuous_parametric_intervalIntegral_of_continuous' hH₁_c 0 1
        have hden_c : ContinuousAt (fun p : ℝ × ℝ => -(1 / (1 + p.2))) (t₀, 1) :=
          ((continuousAt_const.div (continuousAt_const.add continuousAt_snd) (by norm_num)).neg)
        exact hden_c.mul hint_c.continuousAt
      have hev : Function.uncurry (poleOneSubSqQuot g g_y) =ᶠ[nhds (t₀, (1 : ℝ))] Q₁ := by
        have hopen : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
        filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < (t₀, (1 : ℝ)).2)] with ⟨t, y⟩ hy_pos
        dsimp at hy_pos ⊢
        have hym1 : y ≠ -1 := by linarith
        by_cases hy1 : y = 1
        · subst hy1
          unfold poleOneSubSqQuot
          dsimp only [Function.uncurry, Q₁]
          simp only [↓reduceIte, sub_self, mul_zero, add_zero, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul]
          ring
        · unfold poleOneSubSqQuot
          dsimp only [Function.uncurry, Q₁]
          simp only [hy1, hym1, ↓reduceIte]
          have hftc : (y - 1) * (∫ s in (0 : ℝ)..1, g_y t (1 + s * (y - 1))) = g t y := by
            have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
                HasDerivAt (fun u => g t (1 + u * (y - 1)))
                  ((y - 1) * g_y t (1 + s * (y - 1))) s := by
              intro s _
              have hlin : HasDerivAt (fun u : ℝ => 1 + u * (y - 1)) (y - 1) s := by
                have hm : HasDerivAt (fun u : ℝ => u * (y - 1)) (1 * (y - 1)) s :=
                  (hasDerivAt_id' s).mul_const (y - 1)
                have ha := (hasDerivAt_const s (1 : ℝ)).fun_add hm
                rwa [zero_add, one_mul] at ha
              have hc : HasDerivAt (fun u => g t (1 + u * (y - 1)))
                  (g_y t (1 + s * (y - 1)) * (y - 1)) s :=
                (hgy_deriv t (1 + s * (y - 1))).comp s hlin
              rwa [mul_comm] at hc
            have hcont_s : Continuous (fun s => (y - 1) * g_y t (1 + s * (y - 1))) :=
              continuous_const.mul (hgy_cont.comp (continuous_const.prodMk
                (continuous_const.add (continuous_id.mul continuous_const))))
            have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (hcont_s.intervalIntegrable _ _)
            rw [intervalIntegral.integral_const_mul] at hi
            have h1_val : (1 : ℝ) + 1 * (y - 1) = y := by ring
            have h0_val : (1 : ℝ) + 0 * (y - 1) = 1 := by ring
            rw [h1_val, h0_val, hg_pos1 t, sub_zero] at hi
            exact hi
          have h1y_ne : 1 + y ≠ 0 := by linarith
          have hy_sub_ne : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
          have h1y2_ne : 1 - y ^ 2 ≠ 0 := by
            have hf : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
            rw [hf]; exact mul_ne_zero hy_sub_ne h1y_ne
          rw [← hftc]
          field_simp [h1y_ne, hy_sub_ne, h1y2_ne]
          ring
      exact hQ₁_contAt.congr_of_eventuallyEq hev
    · by_cases hm1 : y₀ = -1
      · subst hm1
        let Q₂ : ℝ × ℝ → ℝ :=
          fun p => (1 / (1 - p.2)) * ∫ s in (0 : ℝ)..1, g_y p.1 (-1 + s * (p.2 + 1))
        have hQ₂_contAt : ContinuousAt Q₂ (t₀, -1) := by
          let H₂ : (ℝ × ℝ) × ℝ → ℝ :=
            fun ps => g_y ps.1.1 ((-1 : ℝ) + ps.2 * (ps.1.2 + (1 : ℝ)))
          have hH₂_c : Continuous H₂ :=
            hgy_cont.comp ((continuous_fst.comp continuous_fst).prodMk
              ((continuous_const (y := (-1 : ℝ))).add (continuous_snd.mul
                ((continuous_snd.comp continuous_fst).add (continuous_const (y := (1 : ℝ)))))))
          have hint_c : Continuous (fun p : ℝ × ℝ =>
              ∫ s in (0 : ℝ)..1, g_y p.1 (-1 + s * (p.2 + 1))) :=
            continuous_parametric_intervalIntegral_of_continuous' hH₂_c 0 1
          have hden_c : ContinuousAt (fun p : ℝ × ℝ => (1 : ℝ) / (1 - p.2)) (t₀, -1) :=
            continuousAt_const.div (continuousAt_const.sub continuousAt_snd) (by norm_num)
          exact hden_c.mul hint_c.continuousAt
        have hev : Function.uncurry (poleOneSubSqQuot g g_y) =ᶠ[nhds (t₀, (-1 : ℝ))] Q₂ := by
          have hopen : IsOpen {p : ℝ × ℝ | p.2 < (0 : ℝ)} := isOpen_lt continuous_snd continuous_const
          filter_upwards [hopen.mem_nhds (by norm_num : (t₀, (-1 : ℝ)).2 < (0 : ℝ))] with ⟨t, y⟩ hy_neg
          dsimp at hy_neg ⊢
          have hy1 : y ≠ 1 := by linarith
          by_cases hym1 : y = -1
          · subst hym1
            unfold poleOneSubSqQuot
            dsimp only [Function.uncurry, Q₂]
            have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
            simp only [hne1, ↓reduceIte, neg_add_cancel, mul_zero, add_zero,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            ring
          · unfold poleOneSubSqQuot
            dsimp only [Function.uncurry, Q₂]
            simp only [hy1, hym1, ↓reduceIte]
            have hftc : (y + 1) * (∫ s in (0 : ℝ)..1, g_y t (-1 + s * (y + 1))) = g t y := by
              have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
                  HasDerivAt (fun u => g t (-1 + u * (y + 1)))
                    ((y + 1) * g_y t (-1 + s * (y + 1))) s := by
                intro s _
                have hlin : HasDerivAt (fun u : ℝ => -1 + u * (y + 1)) (y + 1) s := by
                  have hm : HasDerivAt (fun u : ℝ => u * (y + 1)) (1 * (y + 1)) s :=
                    (hasDerivAt_id' s).mul_const (y + 1)
                  have ha := (hasDerivAt_const s (-1 : ℝ)).fun_add hm
                  rwa [zero_add, one_mul] at ha
                have hc : HasDerivAt (fun u => g t (-1 + u * (y + 1)))
                    (g_y t (-1 + s * (y + 1)) * (y + 1)) s :=
                  (hgy_deriv t (-1 + s * (y + 1))).comp s hlin
                rwa [mul_comm] at hc
              have hcont_s : Continuous (fun s => (y + 1) * g_y t (-1 + s * (y + 1))) :=
                continuous_const.mul (hgy_cont.comp (continuous_const.prodMk
                  (continuous_const.add (continuous_id.mul continuous_const))))
              have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
                (hcont_s.intervalIntegrable _ _)
              rw [intervalIntegral.integral_const_mul] at hi
              have h1_val : (-1 : ℝ) + 1 * (y + 1) = y := by ring
              have h0_val : (-1 : ℝ) + 0 * (y + 1) = -1 := by ring
              rw [h1_val, h0_val, hg_neg1 t, sub_zero] at hi
              exact hi
            have h1my_ne : 1 - y ≠ 0 := by linarith
            have hy_add_ne : y + 1 ≠ 0 := by intro h; apply hym1; linarith
            have h1y2_ne : 1 - y ^ 2 ≠ 0 := by
              have hf : 1 - y ^ 2 = (1 - y) * (y + 1) := by ring
              rw [hf]; exact mul_ne_zero h1my_ne hy_add_ne
            rw [← hftc]
            field_simp [h1my_ne, hy_add_ne, h1y2_ne]
            ring
        exact hQ₂_contAt.congr_of_eventuallyEq hev
      · have hne : 1 - y₀ ^ 2 ≠ 0 := by
          intro h0
          have hsq : y₀ ^ 2 = 1 ^ 2 := by linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
          · exact h1 rfl
          · exact hm1 rfl
        have hopen : IsOpen {p : ℝ × ℝ | p.2 ≠ 1 ∧ p.2 ≠ -1} :=
          (isOpen_ne.preimage continuous_snd).inter (isOpen_ne.preimage continuous_snd)
        have hev : Function.uncurry (poleOneSubSqQuot g g_y) =ᶠ[nhds (t₀, y₀)]
            fun p => g p.1 p.2 / (1 - p.2 ^ 2) := by
          filter_upwards [hopen.mem_nhds ⟨h1, hm1⟩] with ⟨t, y⟩ ⟨hy1, hym1⟩
          simp [Function.uncurry, poleOneSubSqQuot, hy1, hym1]
        have hc : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2 / (1 - p.2 ^ 2)) (t₀, y₀) :=
          hg_cont.continuousAt.div
            (continuousAt_const.sub (continuousAt_snd.pow 2)) hne
        exact hc.congr_of_eventuallyEq hev

/-! ### Smooth `q₀`-Hadamard Pole Quotient (`q0Quot` and `evenQ0SqQuot`) on `meridianArc2` (`0 sorry`) -/

/-- Smooth 1D `q₀`-quotient `F(r, q₀, 0, q₂) / q₀` extended across `q₀ = 0` by
`∂_{q₀} F(r, 0, 0, q₂)`. -/
def q0Quot (F : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  if p.2 0 = 0 then
    fderiv ℝ F (p.1, mkVec3 0 0 (p.2 2)) (0, basisVec3 0)
  else
    F (p.1, mkVec3 (p.2 0) 0 (p.2 2)) / (p.2 0)

/-- Double `q₀`-quotient `F(r, q₀, 0, q₂) / q₀²` (`= F / (1 - y²)` on `meridianArc2`). -/
def evenQ0SqQuot (F : ℝ × Vec3 → ℝ) : ℝ × Vec3 → ℝ :=
  q0Quot (q0Quot F)

/-- Constructs an open `q₀`-reflection-symmetric neighborhood `O_merid ⊆ O_reg` containing
`meridianArc2` on which `q0Quot F` is `C^∞`, agrees with `F(r, q₀, 0, q₂) / q₀` for `q₀ ≠ 0`, and
maps odd-in-`q₀` profiles to even-in-`q₀` profiles and axis-vanishing even-in-`q₀` profiles to
odd-in-`q₀` profiles (`0 sorry`). -/
theorem exists_open_meridian_q0Quot
    {r_reg : ℝ} {O_reg : Set Vec3}
    (hOpen_O : IsOpen O_reg)
    (hArc_O : meridianArc2 ⊆ O_reg)
    (hSymm_O : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg) :
    ∃ O_merid : Set Vec3,
      IsOpen O_merid ∧
      O_merid ⊆ O_reg ∧
      meridianArc2 ⊆ O_merid ∧
      (∀ u y : ℝ, mkVec3 u 0 y ∈ O_merid → mkVec3 (-u) 0 y ∈ O_merid) ∧
      (∀ {F : ℝ × Vec3 → ℝ},
        ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg) →
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ y : ℝ, mkVec3 0 0 y ∈ O_reg → F (r, mkVec3 0 0 y) = 0) →
        ContDiffOn ℝ (⊤ : ℕ∞) (q0Quot F) (Ioo (-r_reg) r_reg ×ˢ O_merid)) ∧
      (∀ (F : ℝ × Vec3 → ℝ) (r : ℝ) (q : Vec3), q 0 ≠ 0 →
        q0Quot F (r, q) = F (r, mkVec3 (q 0) 0 (q 2)) / (q 0)) ∧
      (∀ {F : ℝ × Vec3 → ℝ},
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
          mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
          F (r, mkVec3 (-u) 0 y) = -F (r, mkVec3 u 0 y)) →
        ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
          mkVec3 u 0 y ∈ O_merid → mkVec3 (-u) 0 y ∈ O_merid →
          q0Quot F (r, mkVec3 (-u) 0 y) = q0Quot F (r, mkVec3 u 0 y)) ∧
      (∀ {F : ℝ × Vec3 → ℝ},
        ContDiffOn ℝ 1 F (Ioo (-r_reg) r_reg ×ˢ O_reg) →
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
          mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
          F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) →
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
          mkVec3 u 0 y ∈ O_merid → mkVec3 (-u) 0 y ∈ O_merid →
          q0Quot F (r, mkVec3 (-u) 0 y) = -q0Quot F (r, mkVec3 u 0 y)) ∧
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ y : ℝ,
          mkVec3 0 0 y ∈ O_merid → q0Quot F (r, mkVec3 0 0 y) = 0)) := by
  let projPos : Vec3 → Vec3 := fun q => mkVec3 (q 0) 0 (q 2)
  let projNeg : Vec3 → Vec3 := fun q => mkVec3 (-(q 0)) 0 (q 2)
  have hcp0 : Continuous fun q : Vec3 => q 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hcp2 : Continuous fun q : Vec3 => q 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hPos_c : Continuous projPos := continuous_mkVec3_of_coords hcp0 continuous_const hcp2
  have hNeg_c : Continuous projNeg := continuous_mkVec3_of_coords hcp0.neg continuous_const hcp2
  let O_proj : Set Vec3 := O_reg ∩ (projPos ⁻¹' O_reg) ∩ (projNeg ⁻¹' O_reg)
  have hOpen_P : IsOpen O_proj :=
    (hOpen_O.inter (hOpen_O.preimage hPos_c)).inter (hOpen_O.preimage hNeg_c)
  have hArc_P : meridianArc2 ⊆ O_proj := by
    rintro q ⟨y, hy, rfl⟩
    have hq_O : mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y ∈ O_reg :=
      hArc_O (mkVec3_sqrt_mem_meridianArc2 hy)
    have hnq_O : mkVec3 (-Real.sqrt (1 - y ^ 2)) 0 y ∈ O_reg := hSymm_O _ _ hq_O
    refine ⟨⟨hq_O, ?_⟩, ?_⟩ <;> simpa [projPos, projNeg]
  have hp1_P : mkVec3 0 0 1 ∈ O_proj := hArc_P (mkVec3_pole_mem_meridianArc2 1 (Or.inl rfl))
  have hpm1_P : mkVec3 0 0 (-1) ∈ O_proj := hArc_P (mkVec3_pole_mem_meridianArc2 (-1) (Or.inr rfl))
  rcases Metric.isOpen_iff.mp hOpen_P (mkVec3 0 0 1) hp1_P with ⟨ε₁, hε₁, hb₁⟩
  rcases Metric.isOpen_iff.mp hOpen_P (mkVec3 0 0 (-1)) hpm1_P with ⟨ε₂, hε₂, hb₂⟩
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁ hε₂
  let B₁ : Set Vec3 := Metric.ball (mkVec3 0 0 1) (ε / 3)
  let B₂ : Set Vec3 := Metric.ball (mkVec3 0 0 (-1)) (ε / 3)
  let U_nz : Set Vec3 := {q ∈ O_proj | q 0 ≠ 0}
  let O_merid : Set Vec3 := U_nz ∪ (O_proj ∩ B₁) ∪ (O_proj ∩ B₂)
  have hOpen_nz : IsOpen U_nz := hOpen_P.inter (isOpen_ne.preimage hcp0)
  have hOpen_M : IsOpen O_merid :=
    (hOpen_nz.union (hOpen_P.inter Metric.isOpen_ball)).union (hOpen_P.inter Metric.isOpen_ball)
  have hM_sub : O_merid ⊆ O_reg := by
    rintro q ((hq | hq) | hq)
    · exact hq.1.1.1
    · exact hq.1.1.1
    · exact hq.1.1.1
  have hArc_M : meridianArc2 ⊆ O_merid := by
    rintro q ⟨y, hy, rfl⟩
    have hqP : mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y ∈ O_proj := hArc_P ⟨y, hy, rfl⟩
    by_cases hs0 : Real.sqrt (1 - y ^ 2) = 0
    · have hy2 : 1 - y ^ 2 = 0 := by
        have hnn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith [Real.sq_sqrt hnn, hs0]
      have hsq : y ^ 2 = 1 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · refine Or.inl (Or.inr ⟨hqP, ?_⟩)
        rw [hs0]; exact Metric.mem_ball_self (by positivity)
      · refine Or.inr ⟨hqP, ?_⟩
        rw [hs0]; exact Metric.mem_ball_self (by positivity)
    · refine Or.inl (Or.inl ⟨hqP, ?_⟩)
      simpa using hs0
  have hnorm_flip : ∀ u y σ : ℝ,
      dist (mkVec3 (-u) 0 y) (mkVec3 0 0 σ) = dist (mkVec3 u 0 y) (mkVec3 0 0 σ) := by
    intro u y σ
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, mkVec3, PiLp.sub_apply, WithLp.equiv_symm_apply,
      Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hSymm_P : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_proj → mkVec3 (-u) 0 y ∈ O_proj := by
    intro u y h
    refine ⟨⟨hSymm_O u y h.1.1, ?_⟩, ?_⟩
    · simpa [projPos, projNeg] using h.2
    · simpa [projNeg, projPos] using h.1.2
  have hSymm_M : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_merid → mkVec3 (-u) 0 y ∈ O_merid := by
    intro u y h
    rcases h with ((h | h) | h)
    · refine Or.inl (Or.inl ⟨hSymm_P u y h.1, ?_⟩)
      have hu : u ≠ 0 := by simpa using h.2
      simpa using hu
    · refine Or.inl (Or.inr ⟨hSymm_P u y h.1, ?_⟩)
      rw [Metric.mem_ball, hnorm_flip]
      exact h.2
    · refine Or.inr ⟨hSymm_P u y h.1, ?_⟩
      rw [Metric.mem_ball, hnorm_flip]
      exact h.2
  -- Helper: any q ∈ B_σ (σ = ±1) and s ∈ Ioo (-1) 2 has mkVec3 (s * q 0) 0 (q 2) ∈ O_reg
  have hpole_star : ∀ {σ : ℝ},
      Metric.ball (mkVec3 0 0 σ) ε ⊆ O_proj →
      ∀ q ∈ Metric.ball (mkVec3 0 0 σ) (ε / 3), ∀ s ∈ Ioo (-1 : ℝ) 2,
        mkVec3 (s * q 0) 0 (q 2) ∈ O_reg := by
    intro σ hBσ q hq s hs
    have hO : mkVec3 (s * q 0) 0 (q 2) ∈ O_proj := by
      apply hBσ
      rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
      have hs_sq : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
      have hle_sq : ‖mkVec3 (s * q 0) 0 (q 2) - mkVec3 0 0 σ‖ ^ 2 ≤
          4 * ‖q - mkVec3 0 0 σ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, mkVec3, PiLp.sub_apply, WithLp.equiv_symm_apply,
          Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [hs_sq, sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2 - σ)]
      have hle : ‖mkVec3 (s * q 0) 0 (q 2) - mkVec3 0 0 σ‖ ≤ 2 * ‖q - mkVec3 0 0 σ‖ := by
        have h2 : (2 * ‖q - mkVec3 0 0 σ‖) ^ 2 = 4 * ‖q - mkVec3 0 0 σ‖ ^ 2 := by ring
        rw [← h2] at hle_sq
        nlinarith [hle_sq, norm_nonneg (mkVec3 (s * q 0) 0 (q 2) - mkVec3 0 0 σ),
          norm_nonneg (q - mkVec3 0 0 σ)]
      linarith
    exact hO.1.1
  refine ⟨O_merid, hOpen_M, hM_sub, hArc_M, hSymm_M, ?_, ?_, ?_, ?_⟩
  · intro F hF_sm hF_axis
    have hOpenS : IsOpen (Ioo (-r_reg) r_reg ×ˢ O_reg) := isOpen_Ioo.prod hOpen_O
    -- Show local smoothness at each point of Ioo (-r_reg) r_reg ×ˢ O_merid
    apply contDiffOn_of_locally_contDiffOn
    rintro ⟨r₀, q₀⟩ ⟨hr₀, hq₀⟩
    rcases hq₀ with ((hq_nz | hq_b1) | hq_b2)
    · -- Branch 1: q₀ ∈ U_nz (q₀ 0 ≠ 0)
      refine ⟨Ioo (-r_reg) r_reg ×ˢ U_nz, isOpen_Ioo.prod hOpen_nz, ⟨hr₀, hq_nz⟩, ?_⟩
      have hsub : (Ioo (-r_reg) r_reg ×ˢ O_merid) ∩ (Ioo (-r_reg) r_reg ×ˢ U_nz) ⊆
          Ioo (-r_reg) r_reg ×ˢ U_nz := inter_subset_right
      refine ContDiffOn.mono ?_ hsub
      let Φ_pos : ℝ × Vec3 → ℝ × Vec3 := fun p => (p.1, projPos p.2)
      have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_pos := by
        have hrew : (fun p : ℝ × Vec3 => projPos p.2) = fun p =>
            (p.2 0) • basisVec3 0 + (p.2 2) • basisVec3 2 := by
          ext p i; fin_cases i <;> simp [projPos, mkVec3, basisVec3, EuclideanSpace.single]
        refine contDiff_fst.prodMk ?_
        rw [hrew]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).smul
          contDiff_const).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).smul
            contDiff_const)
      have hΦ_maps : MapsTo Φ_pos (Ioo (-r_reg) r_reg ×ˢ U_nz) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        fun p hp => ⟨hp.1, hp.2.1.1.2⟩
      have hnum_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => F (Φ_pos p))
          (Ioo (-r_reg) r_reg ×ˢ U_nz) :=
        hF_sm.comp hΦ_sm.contDiffOn hΦ_maps
      have hden_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 0)
          (Ioo (-r_reg) r_reg ×ˢ U_nz) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).contDiffOn
      have hdiv_sm := hnum_sm.div hden_sm fun p hp => hp.2.2
      refine hdiv_sm.congr fun p hp => ?_
      simp [q0Quot, hp.2.2, Φ_pos, projPos]
    · -- Branch 2: q₀ ∈ O_proj ∩ B₁ (North pole Hadamard integral)
      have hB1_sub : Metric.ball (mkVec3 0 0 1) ε ⊆ O_proj :=
        Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hb₁
      let W₁ : Set (ℝ × Vec3) := Ioo (-r_reg) r_reg ×ˢ (O_proj ∩ B₁)
      have hOpen_W1 : IsOpen W₁ := isOpen_Ioo.prod (hOpen_P.inter Metric.isOpen_ball)
      refine ⟨W₁, hOpen_W1, ⟨hr₀, hq_b1⟩, ?_⟩
      refine ContDiffOn.mono ?_ inter_subset_right
      let ev0 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, basisVec3 0)
      have hdF0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p (0, basisVec3 0))
          (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        ev0.contDiff.comp_contDiffOn (hF_sm.fderiv_of_isOpen hOpenS (by simp))
      let Ψ : (ℝ × Vec3) × ℝ → ℝ × Vec3 :=
        fun ps => (ps.1.1, mkVec3 (ps.2 * ps.1.2 0) 0 (ps.1.2 2))
      have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
        have hrew : Ψ = fun ps : (ℝ × Vec3) × ℝ =>
            (ps.1.1, (ps.2 * ps.1.2 0) • basisVec3 0 + (ps.1.2 2) • basisVec3 2) := by
          ext ps
          · rfl
          · rename_i i
            fin_cases i <;> simp [Ψ, mkVec3, basisVec3, EuclideanSpace.single]
        rw [hrew]
        have cr : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.1) :=
          contDiff_fst.comp contDiff_fst
        have cs : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.2) := contDiff_snd
        have cq0 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
        have cq2 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 2) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
        exact cr.prodMk (((cs.mul cq0).smul contDiff_const).add (cq2.smul contDiff_const))
      have hΨ_maps : MapsTo Ψ (W₁ ×ˢ Ioo ((0 : ℝ) - 1) (1 + 1)) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        fun ps hps => ⟨hps.1.1, hpole_star hB1_sub ps.1.2 hps.1.2.2 ps.2
          ⟨by linarith [hps.2.1], by linarith [hps.2.2]⟩⟩
      have hint_sm := contDiffOn_intervalIntegral_r_vec3 hOpen_W1 zero_le_one
        (hdF0_sm.comp hΨ_sm.contDiffOn hΨ_maps)
      refine hint_sm.congr fun p hp => ?_
      rcases p with ⟨r, q⟩
      by_cases hq0 : q 0 = 0
      · simp [q0Quot, hq0, Ψ, intervalIntegral.integral_const]
      · simp only [q0Quot, hq0, ↓reduceIte, Function.comp_apply, Ψ]
        have hmem_s : ∀ s ∈ Icc (0 : ℝ) 1, (r, mkVec3 (s * q 0) 0 (q 2)) ∈
            Ioo (-r_reg) r_reg ×ˢ O_reg := fun s hs =>
          ⟨hp.1, hpole_star hB1_sub q hp.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
        have h0_axis : F (r, mkVec3 0 0 (q 2)) = 0 :=
          hF_axis r hp.1 (q 2) (by simpa using (hmem_s 0 ⟨le_rfl, zero_le_one⟩).2)
        have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u => F (r, mkVec3 (u * q 0) 0 (q 2)))
              (q 0 * fderiv ℝ F (r, mkVec3 (s * q 0) 0 (q 2)) (0, basisVec3 0)) s := by
          rw [Set.uIcc_of_le zero_le_one]
          intro s hs
          have hps_mem := hmem_s s hs
          have hd : DifferentiableAt ℝ F (r, mkVec3 (s * q 0) 0 (q 2)) :=
            (hF_sm.contDiffAt (hOpenS.mem_nhds hps_mem)).differentiableAt (by simp)
          have hq_d : HasDerivAt (fun u : ℝ => mkVec3 (u * q 0) 0 (q 2))
              ((q 0) • basisVec3 0) s := by
            refine hasDerivAt_vec3_of_coords fun i => ?_
            fin_cases i
            · simpa [mkVec3, basisVec3, EuclideanSpace.single] using
                (hasDerivAt_id' s).mul_const (q 0)
            · simpa [mkVec3, basisVec3, EuclideanSpace.single] using
                hasDerivAt_const s (0 : ℝ)
            · simpa [mkVec3, basisVec3, EuclideanSpace.single] using
                hasDerivAt_const s (q 2)
          have hγ_pair : HasDerivAt (fun u : ℝ => (r, mkVec3 (u * q 0) 0 (q 2)))
              ((0 : ℝ), (q 0) • basisVec3 0) s := by
            simpa using ((hasDerivAt_const s r).hasFDerivAt.prodMk hq_d.hasFDerivAt).hasDerivAt
          have hc := hd.hasFDerivAt.comp_hasDerivAt s hγ_pair
          have hv : ((0 : ℝ), (q 0) • basisVec3 0) = (q 0) • ((0 : ℝ), basisVec3 0) := by
            ext <;> simp
          rwa [hv, map_smul, smul_eq_mul] at hc
        have hcont_s : ContinuousOn
            (fun s => q 0 * fderiv ℝ F (r, mkVec3 (s * q 0) 0 (q 2)) (0, basisVec3 0))
            (uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          have hmap_s : Continuous (fun s : ℝ => (r, mkVec3 (s * q 0) 0 (q 2))) :=
            continuous_const.prodMk (continuous_mkVec3_of_coords
              (continuous_id.mul continuous_const) continuous_const continuous_const)
          exact continuousOn_const.mul (hdF0_sm.continuousOn.comp hmap_s.continuousOn hmem_s)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_s.intervalIntegrable
        simp only [one_mul, zero_mul, h0_axis, sub_zero] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        rw [div_eq_iff hq0]
        linarith
    · -- Branch 3: q₀ ∈ O_proj ∩ B₂ (South pole Hadamard integral, identical to Branch 2)
      have hB2_sub : Metric.ball (mkVec3 0 0 (-1)) ε ⊆ O_proj :=
        Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hb₂
      let W₂ : Set (ℝ × Vec3) := Ioo (-r_reg) r_reg ×ˢ (O_proj ∩ B₂)
      have hOpen_W2 : IsOpen W₂ := isOpen_Ioo.prod (hOpen_P.inter Metric.isOpen_ball)
      refine ⟨W₂, hOpen_W2, ⟨hr₀, hq_b2⟩, ?_⟩
      refine ContDiffOn.mono ?_ inter_subset_right
      let ev0 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, basisVec3 0)
      have hdF0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p (0, basisVec3 0))
          (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        ev0.contDiff.comp_contDiffOn (hF_sm.fderiv_of_isOpen hOpenS (by simp))
      let Ψ : (ℝ × Vec3) × ℝ → ℝ × Vec3 :=
        fun ps => (ps.1.1, mkVec3 (ps.2 * ps.1.2 0) 0 (ps.1.2 2))
      have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
        have hrew : Ψ = fun ps : (ℝ × Vec3) × ℝ =>
            (ps.1.1, (ps.2 * ps.1.2 0) • basisVec3 0 + (ps.1.2 2) • basisVec3 2) := by
          ext ps
          · rfl
          · rename_i i
            fin_cases i <;> simp [Ψ, mkVec3, basisVec3, EuclideanSpace.single]
        rw [hrew]
        have cr : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.1) :=
          contDiff_fst.comp contDiff_fst
        have cs : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.2) := contDiff_snd
        have cq0 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
        have cq2 : ContDiff ℝ (⊤ : ℕ∞) (fun ps : (ℝ × Vec3) × ℝ => ps.1.2 2) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_snd.comp contDiff_fst)
        exact cr.prodMk (((cs.mul cq0).smul contDiff_const).add (cq2.smul contDiff_const))
      have hΨ_maps : MapsTo Ψ (W₂ ×ˢ Ioo ((0 : ℝ) - 1) (1 + 1)) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        fun ps hps => ⟨hps.1.1, hpole_star hB2_sub ps.1.2 hps.1.2.2 ps.2
          ⟨by linarith [hps.2.1], by linarith [hps.2.2]⟩⟩
      have hint_sm := contDiffOn_intervalIntegral_r_vec3 hOpen_W2 zero_le_one
        (hdF0_sm.comp hΨ_sm.contDiffOn hΨ_maps)
      refine hint_sm.congr fun p hp => ?_
      rcases p with ⟨r, q⟩
      by_cases hq0 : q 0 = 0
      · simp [q0Quot, hq0, Ψ, intervalIntegral.integral_const]
      · simp only [q0Quot, hq0, ↓reduceIte, Function.comp_apply, Ψ]
        have hmem_s : ∀ s ∈ Icc (0 : ℝ) 1, (r, mkVec3 (s * q 0) 0 (q 2)) ∈
            Ioo (-r_reg) r_reg ×ˢ O_reg := fun s hs =>
          ⟨hp.1, hpole_star hB2_sub q hp.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
        have h0_axis : F (r, mkVec3 0 0 (q 2)) = 0 :=
          hF_axis r hp.1 (q 2) (by simpa using (hmem_s 0 ⟨le_rfl, zero_le_one⟩).2)
        have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u => F (r, mkVec3 (u * q 0) 0 (q 2)))
              (q 0 * fderiv ℝ F (r, mkVec3 (s * q 0) 0 (q 2)) (0, basisVec3 0)) s := by
          rw [Set.uIcc_of_le zero_le_one]
          intro s hs
          have hps_mem := hmem_s s hs
          have hd : DifferentiableAt ℝ F (r, mkVec3 (s * q 0) 0 (q 2)) :=
            (hF_sm.contDiffAt (hOpenS.mem_nhds hps_mem)).differentiableAt (by simp)
          have hq_d : HasDerivAt (fun u : ℝ => mkVec3 (u * q 0) 0 (q 2))
              ((q 0) • basisVec3 0) s := by
            refine hasDerivAt_vec3_of_coords fun i => ?_
            fin_cases i
            · simpa [mkVec3, basisVec3, EuclideanSpace.single] using
                (hasDerivAt_id' s).mul_const (q 0)
            · simpa [mkVec3, basisVec3, EuclideanSpace.single] using
                hasDerivAt_const s (0 : ℝ)
            · simpa [mkVec3, basisVec3, EuclideanSpace.single] using
                hasDerivAt_const s (q 2)
          have hγ_pair : HasDerivAt (fun u : ℝ => (r, mkVec3 (u * q 0) 0 (q 2)))
              ((0 : ℝ), (q 0) • basisVec3 0) s := by
            simpa using ((hasDerivAt_const s r).hasFDerivAt.prodMk hq_d.hasFDerivAt).hasDerivAt
          have hc := hd.hasFDerivAt.comp_hasDerivAt s hγ_pair
          have hv : ((0 : ℝ), (q 0) • basisVec3 0) = (q 0) • ((0 : ℝ), basisVec3 0) := by
            ext <;> simp
          rwa [hv, map_smul, smul_eq_mul] at hc
        have hcont_s : ContinuousOn
            (fun s => q 0 * fderiv ℝ F (r, mkVec3 (s * q 0) 0 (q 2)) (0, basisVec3 0))
            (uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          have hmap_s : Continuous (fun s : ℝ => (r, mkVec3 (s * q 0) 0 (q 2))) :=
            continuous_const.prodMk (continuous_mkVec3_of_coords
              (continuous_id.mul continuous_const) continuous_const continuous_const)
          exact continuousOn_const.mul (hdF0_sm.continuousOn.comp hmap_s.continuousOn hmem_s)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_s.intervalIntegrable
        simp only [one_mul, zero_mul, h0_axis, sub_zero] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        rw [div_eq_iff hq0]
        linarith
  · intro F r q hq0
    simp [q0Quot, hq0]
  · intro F hF_odd r hr u y huM hnuM
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
      have huO : mkVec3 u 0 y ∈ O_reg := hM_sub huM
      have hnuO : mkVec3 (-u) 0 y ∈ O_reg := hM_sub hnuM
      simp only [q0Quot, mkVec3_zero, mkVec3_two, hu0, hnu0, ↓reduceIte]
      rw [hF_odd r hr u y huO hnuO]
      ring
  · intro F hF_C1 hF_even
    have hzero_axis : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ y : ℝ,
        mkVec3 0 0 y ∈ O_merid → q0Quot F (r, mkVec3 0 0 y) = 0 := by
      intro r hr y h0M
      simp only [q0Quot, mkVec3_zero, mkVec3_two, ↓reduceIte]
      exact fderiv_even_q0_eq_zero_at_axis hOpen_O hF_C1 hF_even hr (hM_sub h0M)
    refine ⟨?_, hzero_axis⟩
    intro r hr u y huM hnuM
    by_cases hu0 : u = 0
    · subst hu0
      simp only [neg_zero]
      rw [hzero_axis r hr y huM, neg_zero]
    · have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
      have huO : mkVec3 u 0 y ∈ O_reg := hM_sub huM
      have hnuO : mkVec3 (-u) 0 y ∈ O_reg := hM_sub hnuM
      simp only [q0Quot, mkVec3_zero, mkVec3_two, hu0, hnu0, ↓reduceIte]
      rw [hF_even r hr u y huO hnuO]
      ring

/-- **Double `q₀`-Quotient Theorem (`evenQ0SqQuot F = F / (1 - y²)` on `meridianArc2`, `0 sorry`)**:
Applies `exists_open_meridian_q0Quot` twice to produce an open `q₀`-symmetric neighborhood
`O_merid2 ⊆ O_reg` containing `meridianArc2` on which `evenQ0SqQuot F` is `C^∞`, even in `q₀`,
agrees with `F(r, mkVec3 (√(1 - y²)) 0 y) / (1 - y²)` on `y ∈ (-1, 1)`, and vanishes on
`{0} ×ˢ meridianArc2` whenever `F` vanishes on `{0} ×ˢ meridianArc2`. -/
theorem exists_open_meridian_evenQ0SqQuot
    {r_reg : ℝ} (hr_reg : 0 < r_reg) {O_reg : Set Vec3}
    (hOpen_O : IsOpen O_reg)
    (hArc_O : meridianArc2 ⊆ O_reg)
    (hSymm_O : ∀ u y : ℝ, mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg) :
    ∃ O_merid2 : Set Vec3,
      IsOpen O_merid2 ∧
      O_merid2 ⊆ O_reg ∧
      meridianArc2 ⊆ O_merid2 ∧
      (∀ u y : ℝ, mkVec3 u 0 y ∈ O_merid2 → mkVec3 (-u) 0 y ∈ O_merid2) ∧
      (∀ {F : ℝ × Vec3 → ℝ},
        ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r_reg) r_reg ×ˢ O_reg) →
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
          mkVec3 u 0 y ∈ O_reg → mkVec3 (-u) 0 y ∈ O_reg →
          F (r, mkVec3 (-u) 0 y) = F (r, mkVec3 u 0 y)) →
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ y : ℝ, mkVec3 0 0 y ∈ O_reg → F (r, mkVec3 0 0 y) = 0) →
        ContDiffOn ℝ (⊤ : ℕ∞) (evenQ0SqQuot F) (Ioo (-r_reg) r_reg ×ˢ O_merid2) ∧
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
          mkVec3 u 0 y ∈ O_merid2 → mkVec3 (-u) 0 y ∈ O_merid2 →
          evenQ0SqQuot F (r, mkVec3 (-u) 0 y) = evenQ0SqQuot F (r, mkVec3 u 0 y)) ∧
        (∀ r ∈ Ioo (-r_reg) r_reg, ∀ y ∈ Ioo (-1 : ℝ) 1,
          evenQ0SqQuot F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
            F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) / (1 - y ^ 2)) ∧
        ((∀ y ∈ Icc (-1 : ℝ) 1, F (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0) →
          ∀ y ∈ Icc (-1 : ℝ) 1,
            evenQ0SqQuot F (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) = 0)) := by
  rcases exists_open_meridian_q0Quot (r_reg := r_reg) hOpen_O hArc_O hSymm_O with
    ⟨O₁, hOpen₁, hO₁_sub, hArc₁, hSymm₁, hSm₁, hDiv₁, _hOddToEven₁, hEvenToOdd₁⟩
  rcases exists_open_meridian_q0Quot (r_reg := r_reg) hOpen₁ hArc₁ hSymm₁ with
    ⟨O₂, hOpen₂, hO₂_sub, hArc₂, hSymm₂, hSm₂, hDiv₂, hOddToEven₂, _hEvenToOdd₂⟩
  refine ⟨O₂, hOpen₂, Subset.trans hO₂_sub hO₁_sub, hArc₂, hSymm₂, ?_⟩
  intro F hF_sm hF_even hF_axis
  have hQ1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (q0Quot F) (Ioo (-r_reg) r_reg ×ˢ O₁) :=
    hSm₁ hF_sm hF_axis
  have hQ1_odd_and_axis := hEvenToOdd₁ (hF_sm.of_le (by simp)) hF_even
  have hQ2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (evenQ0SqQuot F) (Ioo (-r_reg) r_reg ×ˢ O₂) :=
    hSm₂ hQ1_sm hQ1_odd_and_axis.2
  have hQ2_even : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O₂ → mkVec3 (-u) 0 y ∈ O₂ →
      evenQ0SqQuot F (r, mkVec3 (-u) 0 y) = evenQ0SqQuot F (r, mkVec3 u 0 y) :=
    hOddToEven₂ hQ1_odd_and_axis.1
  have hQ2_div : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ y ∈ Ioo (-1 : ℝ) 1,
      evenQ0SqQuot F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
        F (r, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) / (1 - y ^ 2) := by
    intro r _ y hy
    have hs_pos : 0 < Real.sqrt (1 - y ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
    have hs_ne : (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) 0 ≠ 0 := by
      simpa using hs_pos.ne'
    unfold evenQ0SqQuot
    rw [hDiv₂ (q0Quot F) r _ hs_ne]
    simp only [mkVec3_zero, mkVec3_two]
    rw [hDiv₁ F r _ hs_ne]
    simp only [mkVec3_zero, mkVec3_two]
    have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
      Real.sq_sqrt (by nlinarith [hy.1, hy.2])
    rw [div_div, ← sq, hsq]
  refine ⟨hQ2_sm, hQ2_even, hQ2_div, fun hF0 y hy => ?_⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-r_reg) r_reg := ⟨by linarith, hr_reg⟩
  -- On (-1, 1), evenQ0SqQuot F (0, q_y) = 0 / (1 - y^2) = 0; extend to [-1, 1] by continuity!
  let g0 : ℝ → ℝ := fun z =>
    evenQ0SqQuot F (0, mkVec3 (Real.sqrt (1 - (clampLat1 z) ^ 2)) 0 (clampLat1 z))
  have hg0_cont : Continuous g0 := by
    have hmap : Continuous (fun z : ℝ =>
        ((0 : ℝ), mkVec3 (Real.sqrt (1 - (clampLat1 z) ^ 2)) 0 (clampLat1 z))) :=
      continuous_const.prodMk (continuous_mkVec3_of_coords
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_clampLat1.pow 2)))
        continuous_const continuous_clampLat1)
    exact hQ2_sm.continuousOn.comp_continuous hmap
      fun z => ⟨h0_mem, hArc₂ (mkVec3_sqrt_mem_meridianArc2 (clampLat1_mem_Icc z))⟩
  have hg0_ioo : ∀ z ∈ Ioo (-1 : ℝ) 1, g0 z = 0 := by
    intro z hz
    dsimp [g0]
    rw [clampLat1_eq_of_mem ⟨hz.1.le, hz.2.le⟩, hQ2_div 0 h0_mem z hz,
        hF0 z ⟨hz.1.le, hz.2.le⟩, zero_div]
  have hle1 := le_on_Icc_of_le_on_Ioo_continuous hg0_cont continuous_const
    (fun z hz => (hg0_ioo z hz).le) y hy
  have hle2 := le_on_Icc_of_le_on_Ioo_continuous continuous_const hg0_cont
    (fun z hz => (hg0_ioo z hz).ge) y hy
  have heq0 : g0 y = 0 := le_antisymm hle1 hle2
  dsimp [g0] at heq0
  rwa [clampLat1_eq_of_mem hy] at heq0

end TruthMines.RotatingDegenerateHawkingRigidity
