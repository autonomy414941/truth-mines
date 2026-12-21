module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TruthMines.VacuumApparentHorizonPenrose.ConformalGeometry

/-!
# Geometric Maximum Principle for Null Expansions and Outermost-MOTS Foliation Criterion

This module proves:
1. **`futureOuterExpansion3_conformal_le_of_local_max`**: Coordinate-free second-order parabola
   comparison for `futureOuterExpansion3 (conformalMetric3 Ψ) k` at any interior/boundary touching
   point `x_*` where `F z ≤ F x_* → Φ z ≤ Φ x_*` locally, valid for arbitrary `k : Sym2Field3`
   (including non-time-symmetric initial data) and arbitrary `C²` defining functions `F, Φ`
   without any symmetry, convexity, or graphicality restriction and without the Implicit Function
   Theorem.
2. **`WeakOuterDomain.le_of_barrier`**: Confinement of every weak outer domain inside any regular
   `θ_+ > 0` barrier `Φ ≤ 0`.
3. **`isOutermostFutureMOTSP3_of_confinement`**: Any future MOTS `S_H` (`θ_+ = 0`) that confines
   all weakly future outer trapped `BoundingSurfaceP3` surfaces (`S.definingFn x ≤ 0 →
   S_H.definingFn x ≤ 0` on `ℝ³ \ {0}`) satisfies all four conditions of `IsOutermostFutureMOTSP3`,
   including `futureOuterTrappedRegionP3 g k = S_H.interiorRegion` and
   `S_H.carrier = puncturedSpace3 ∩ frontier (futureOuterTrappedRegionP3 g k)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Metric Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Euclidean gradient vector `gradVec3` -/

/-- Euclidean gradient vector `∇F(x) = ∑_i (∂_i F(x)) e_i` in `Vec3`. -/
def gradVec3 (F : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  ∑ i : Fin 3, (pderiv3 i F x) • basisVec3 i

@[simp]
lemma gradVec3_apply (F : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    gradVec3 F x i = pderiv3 i F x := by
  simp [gradVec3, basisVec3_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

lemma norm_sq_gradVec3 (F : Vec3 → ℝ) (x : Vec3) :
    ‖gradVec3 F x‖ ^ 2 = ∑ i : Fin 3, (pderiv3 i F x) ^ 2 := by
  rw [norm_sq_eq_sum_fin3, Fin.sum_univ_three]
  simp

lemma gradVec3_ne_zero_iff (F : Vec3 → ℝ) (x : Vec3) :
    gradVec3 F x ≠ 0 ↔ ∑ i : Fin 3, (pderiv3 i F x) ^ 2 ≠ 0 := by
  rw [← norm_pos_iff]
  constructor
  · intro h
    exact (pow_pos h 2).ne' ∘ (norm_sq_gradVec3 F x).trans
  · intro h
    have hpos : 0 < ‖gradVec3 F x‖ ^ 2 := by
      rw [norm_sq_gradVec3]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm h)
    nlinarith [norm_nonneg (gradVec3 F x)]

lemma fderiv_apply_eq_inner_gradVec3 (F : Vec3 → ℝ) (x v : Vec3) :
    fderiv ℝ F x v = @inner ℝ Vec3 _ (gradVec3 F x) v := by
  rw [fderiv_apply_eq_sum_pderiv3 F x v, inner_vec3_eq, Fin.sum_univ_three]
  simp [mul_comm]

/-! ### 2. 1D first- and second-order right-hand derivative sign lemmas -/

private lemma eventually_lt_of_hasDerivAt_neg {h : ℝ → ℝ} {d : ℝ}
    (hh : HasDerivAt h d 0) (hd : d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, h t < h 0 := by
  have htend : Tendsto (slope h 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hh).2
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope h 0 t < 0 :=
    htend.eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  have hsl : slope h 0 t < 0 := hδ hdist ht.1
  rw [slope_def_field, sub_zero] at hsl
  have hsub : h t - h 0 < 0 := by
    have := mul_lt_mul_of_pos_right hsl ht.1
    rwa [div_mul_cancel₀ _ ht.1.ne', zero_mul] at this
  linarith

private lemma eventually_gt_of_hasDerivAt_pos {h : ℝ → ℝ} {d : ℝ}
    (hh : HasDerivAt h d 0) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, h 0 < h t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := eventually_lt_of_hasDerivAt_neg hh.neg (neg_lt_zero.mpr hd)
  exact ⟨δ, hδ_pos, fun t ht => neg_lt_neg_iff.mp (hδ t ht)⟩

private lemma deriv_nonpos_of_eventually_le {h : ℝ → ℝ} {d : ℝ}
    (hh : HasDerivAt h d 0)
    (hle : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, h t ≤ h 0) :
    d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hle
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := eventually_gt_of_hasDerivAt_pos hh hpos
  let t : ℝ := min δ₁ δ₂ / 2
  have ht1 : t ∈ Ioo (0 : ℝ) δ₁ :=
    ⟨half_pos (lt_min hδ₁_pos hδ₂_pos),
      lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)⟩
  have ht2 : t ∈ Ioo (0 : ℝ) δ₂ :=
    ⟨half_pos (lt_min hδ₁_pos hδ₂_pos),
      lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)⟩
  linarith [hδ₁ t ht1, hδ₂ t ht2]

private lemma eventually_lt_of_deriv_zero_second_neg
    {h h' : ℝ → ℝ} {d₂ : ℝ}
    (h_deriv_near : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ t : ℝ, |t| < δ₀ → HasDerivAt h (h' t) t)
    (h'0 : h' 0 = 0)
    (hd2 : HasDerivAt h' d₂ 0)
    (hd2_neg : d₂ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, h t < h 0 := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_deriv_near
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := eventually_lt_of_hasDerivAt_neg hd2 hd2_neg
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have hcont : ContinuousOn h (Icc 0 t) := by
    intro s hs
    have habs : |s| < δ₀ := by
      rw [abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_lt_of_le ht.2 (min_le_left _ _))
    exact (hδ₀ s habs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (Ioo 0 t) := by
    intro s hs
    have habs : |s| < δ₀ := by
      rw [abs_of_pos hs.1]
      exact lt_trans hs.2 (lt_of_lt_of_le ht.2 (min_le_left _ _))
    exact (hδ₀ s habs).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope h ht.1 hcont hdiff
  have hc_abs : |c| < δ₀ := by
    rw [abs_of_pos hc_mem.1]
    exact lt_trans hc_mem.2 (lt_of_lt_of_le ht.2 (min_le_left _ _))
  rw [(hδ₀ c hc_abs).deriv, sub_zero] at hc_eq
  have hc_lt : h' c < 0 := by
    have hc1 : c ∈ Ioo (0 : ℝ) δ₁ :=
      ⟨hc_mem.1, lt_trans hc_mem.2 (lt_of_lt_of_le ht.2 (min_le_right _ _))⟩
    linarith [hδ₁ c hc1]
  have hsub : h t - h 0 < 0 := by
    have := mul_lt_mul_of_pos_right (hc_eq ▸ hc_lt) ht.1
    rwa [div_mul_cancel₀ _ ht.1.ne', zero_mul] at this
  linarith

/-! ### 3. First- and second-order touching comparison at a local constrained maximum -/

private lemma tendsto_ray3_zero (x v : Vec3) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
  have h : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  simpa using h.tendsto

private lemma hasDerivAt_ray3 (F : Vec3 → ℝ) {x : Vec3} (v : Vec3)
    (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (@inner ℝ Vec3 _ (gradVec3 F x) v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa using hd
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have hF' : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := hx0.symm ▸ hF.hasFDerivAt
  have hcomp := hF'.comp_hasDerivAt (0 : ℝ) hγ
  rw [fderiv_apply_eq_inner_gradVec3] at hcomp
  exact hcomp

private lemma differentiableAt_pderiv3_of_contDiffAt2
    (i : Fin 3) {F : Vec3 → ℝ} {x : Vec3} (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (pderiv3 i F) x := by
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ 2 := by norm_num
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have heq : pderiv3 i F = (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)) ∘ (fderiv ℝ F) := by
    ext z; rfl
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).differentiableAt).comp x hfd

private lemma parabola_composition_derivs
    {F : Vec3 → ℝ} {x : Vec3} (hF : ContDiffAt ℝ 2 F x) (w u : Vec3) (α : ℝ) :
    let γ : ℝ → Vec3 := fun t => x + t • w - (α * t ^ 2) • u
    let h' : ℝ → ℝ := fun t =>
      ∑ i : Fin 3, (w i - 2 * α * t * u i) * pderiv3 i F (γ t)
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ t : ℝ, |t| < δ₀ → HasDerivAt (fun s => F (γ s)) (h' t) t) ∧
    h' 0 = @inner ℝ Vec3 _ (gradVec3 F x) w ∧
    HasDerivAt h'
      ((∑ i : Fin 3, ∑ j : Fin 3, pderiv3 j (pderiv3 i F) x * w i * w j) -
        2 * α * @inner ℝ Vec3 _ (gradVec3 F x) u) 0 := by
  intro γ h'
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w - (2 * α * t) • u) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have hd2 : HasDerivAt (fun s : ℝ => (α * s ^ 2) • u) ((2 * α * t) • u) t := by
      have hp : HasDerivAt (fun s : ℝ => α * s ^ 2) (2 * α * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul α) using 1; ring
      exact hp.smul_const u
    exact hd1.sub hd2
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_tendsto : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ0 ▸ hγ_cont.continuousAt
  have hF_diff_near : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ F z :=
    (hF.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have ht_diff_near : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (γ t) :=
    hγ_tendsto.eventually hF_diff_near
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp ht_diff_near
  refine ⟨⟨δ₀, hδ₀_pos, fun t ht => ?_⟩, ?_, ?_⟩
  · have hdist : dist t 0 < δ₀ := by rwa [Real.dist_eq, sub_zero]
    have hcomp := (hδ₀ hdist).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    change HasDerivAt (F ∘ γ) (h' t) t
    convert hcomp using 1
    dsimp [h']
    rw [fderiv_apply_eq_sum_pderiv3 F (γ t) (w - (2 * α * t) • u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_assoc]
  · dsimp [h']
    rw [hγ0, inner_vec3_eq, Fin.sum_univ_three]
    simp [mul_comm]
  · have hsum_deriv : ∀ i : Fin 3,
        HasDerivAt (fun t : ℝ => (w i - 2 * α * t * u i) * pderiv3 i F (γ t))
          ((-2 * α * u i) * pderiv3 i F x +
            w i * (∑ j : Fin 3, w j * pderiv3 j (pderiv3 i F) x)) 0 := by
      intro i
      have hd_lin : HasDerivAt (fun t : ℝ => w i - 2 * α * t * u i) (-2 * α * u i) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => w i - t * (2 * α * u i)) (-(1 * (2 * α * u i))) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const (2 * α * u i)).const_sub (w i)
        convert h1 using 1
        · ext t; ring
        · ring
      have hd_pd : HasDerivAt (fun t : ℝ => pderiv3 i F (γ t))
          (∑ j : Fin 3, w j * pderiv3 j (pderiv3 i F) x) 0 := by
        have hp_at : HasFDerivAt (pderiv3 i F) (fderiv ℝ (pderiv3 i F) x) (γ 0) :=
          hγ0.symm ▸ (differentiableAt_pderiv3_of_contDiffAt2 i hF).hasFDerivAt
        have hγ0_deriv : HasDerivAt γ w 0 := by simpa using hγ_deriv 0
        have hc := hp_at.comp_hasDerivAt (0 : ℝ) hγ0_deriv
        rwa [fderiv_apply_eq_sum_pderiv3 (pderiv3 i F) x w] at hc
      have hmul := hd_lin.mul hd_pd
      rw [hγ0] at hmul
      convert hmul using 1
      ring
    have htot := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => hsum_deriv i
    convert htot using 1
    · ext t; simp [h']
    · rw [inner_vec3_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [gradVec3_apply, Fin.sum_univ_three]
      ring

private lemma touching_gradient_and_hessian_le
    {F Φ : Vec3 → ℝ} {x : Vec3}
    (hF : ContDiffAt ℝ 2 F x) (hΦ : ContDiffAt ℝ 2 Φ x)
    (ha_ne : gradVec3 F x ≠ 0) (hb_ne : gradVec3 Φ x ≠ 0)
    (htouch : ∀ᶠ z in 𝓝 x, F z ≤ F x → Φ z ≤ Φ x) :
    ∃ lam : ℝ, 0 < lam ∧
      (∀ i : Fin 3, pderiv3 i Φ x = lam * pderiv3 i F x) ∧
      (∀ w : Vec3, @inner ℝ Vec3 _ (gradVec3 F x) w = 0 →
        (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 j (pderiv3 i Φ) x * w i * w j) ≤
          lam * (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 j (pderiv3 i F) x * w i * w j)) := by
  let a : Vec3 := gradVec3 F x
  let b : Vec3 := gradVec3 Φ x
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := pow_pos ha_pos 2
  have hF1 : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have hΦ1 : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  -- Step 1: First-order directional cone `<a, v> < 0 ⟹ <b, v> ≤ 0`
  have hcone : ∀ v : Vec3, @inner ℝ Vec3 _ a v < 0 → @inner ℝ Vec3 _ b v ≤ 0 := by
    intro v hv
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := eventually_lt_of_hasDerivAt_neg (hasDerivAt_ray3 F v hF1) hv
    have hev_t : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), F (x + t • v) ≤ F x → Φ (x + t • v) ≤ Φ x :=
      (tendsto_ray3_zero x v).eventually htouch
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_t
    refine deriv_nonpos_of_eventually_le (hasDerivAt_ray3 Φ v hΦ1)
      ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht => ?_⟩
    have ht1 : t ∈ Ioo (0 : ℝ) δ₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hdist2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hFt : F (x + t • v) ≤ F x := by simpa using (hδ₁ t ht1).le
    simpa using hδ₂ hdist2 hFt
  -- Step 2: Collinearity `b = lam • a` with `lam > 0`
  let lam : ℝ := @inner ℝ Vec3 _ b a / ‖a‖ ^ 2
  let r : Vec3 := b - lam • a
  have har : @inner ℝ Vec3 _ a r = 0 := by
    dsimp [r, lam]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm b a]
    field_simp [ha_sq_pos.ne']
    ring
  have hbr : @inner ℝ Vec3 _ b r = ‖r‖ ^ 2 := by
    have hb_eq : b = r + lam • a := by dsimp [r]; abel
    nth_rw 1 [hb_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, har]
    ring
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_sq_pos : 0 < ‖r‖ ^ 2 := pow_pos (norm_pos_iff.mpr hr_ne) 2
    let D : ℝ := |@inner ℝ Vec3 _ b a| + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let ε : ℝ := ‖r‖ ^ 2 / (2 * D)
    have hε_pos : 0 < ε := div_pos hr_sq_pos (mul_pos two_pos hD_pos)
    have hav : @inner ℝ Vec3 _ a (r - ε • a) < 0 := by
      rw [inner_sub_right, real_inner_smul_right, har, real_inner_self_eq_norm_sq]
      linarith [mul_pos hε_pos ha_sq_pos]
    have hbv := hcone (r - ε • a) hav
    rw [inner_sub_right, real_inner_smul_right, hbr] at hbv
    have hle_D : @inner ℝ Vec3 _ b a ≤ D := by
      dsimp [D]; linarith [le_abs_self (@inner ℝ Vec3 _ b a)]
    have hmul : ε * @inner ℝ Vec3 _ b a ≤ ε * D :=
      mul_le_mul_of_nonneg_left hle_D hε_pos.le
    have hεD : ε * D = ‖r‖ ^ 2 / 2 := by
      dsimp [ε]; field_simp [hD_pos.ne']
    linarith
  have hb_eq : b = lam • a := sub_eq_zero.mp hr_zero
  have hlam_ne : lam ≠ 0 := by
    intro h0; apply hb_ne; change b = 0; rw [hb_eq, h0, zero_smul]
  have hlam_nonneg : 0 ≤ lam := by
    have hav : @inner ℝ Vec3 _ a (-a) < 0 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]; linarith
    have hbv := hcone (-a) hav
    rw [hb_eq, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq] at hbv
    nlinarith
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam_ne)
  have hgrad_scale : ∀ i : Fin 3, pderiv3 i Φ x = lam * pderiv3 i F x := by
    intro i
    have := congr_arg (fun z : Vec3 => z i) hb_eq
    simpa [a, b] using this
  -- Step 3: Second-order parabola comparison along `γ(t) = x + t w - α t² u`
  refine ⟨lam, hlam_pos, hgrad_scale, fun w haw => ?_⟩
  let S_F : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, pderiv3 j (pderiv3 i F) x * w i * w j
  let S_Φ : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, pderiv3 j (pderiv3 i Φ) x * w i * w j
  change S_Φ ≤ lam * S_F
  by_contra hgt
  push Not at hgt
  let u : Vec3 := (‖a‖ ^ 2)⁻¹ • a
  have hau : @inner ℝ Vec3 _ a u = 1 := by
    dsimp [u]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ ha_sq_pos.ne']
  have hbu : @inner ℝ Vec3 _ b u = lam := by
    rw [hb_eq, real_inner_smul_left, hau, mul_one]
  let α : ℝ := (S_F + (S_Φ - lam * S_F) / (2 * lam)) / 2
  have hd2_F_neg : S_F - 2 * α * @inner ℝ Vec3 _ a u < 0 := by
    rw [hau, mul_one]
    have hpos_diff : 0 < (S_Φ - lam * S_F) / (2 * lam) :=
      div_pos (by linarith) (by positivity)
    dsimp [α]; linarith
  have hd2_Φ_pos : 0 < S_Φ - 2 * α * @inner ℝ Vec3 _ b u := by
    rw [hbu]
    have hcancel : 2 * α * lam = lam * S_F + (S_Φ - lam * S_F) / 2 := by
      dsimp [α]; field_simp [hlam_pos.ne']
    linarith
  let γ : ℝ → Vec3 := fun t => x + t • w - (α * t ^ 2) • u
  obtain ⟨hF_d1, hF_0, hF_d2⟩ := parabola_composition_derivs hF w u α
  obtain ⟨hΦ_d1, hΦ_0, hΦ_d2⟩ := parabola_composition_derivs hΦ w u α
  rw [haw] at hF_0
  have hbw : @inner ℝ Vec3 _ b w = 0 := by
    rw [hb_eq, real_inner_smul_left, haw, mul_zero]
  rw [hbw] at hΦ_0
  obtain ⟨δ_F, hδ_F_pos, hδ_F⟩ :=
    eventually_lt_of_deriv_zero_second_neg hF_d1 hF_0 hF_d2 hd2_F_neg
  have hγ_cont : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).sub
      ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_tendsto : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ0 ▸ hγ_cont.continuousAt
  have hev_touch : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), F (γ t) ≤ F x → Φ (γ t) ≤ Φ x :=
    hγ_tendsto.eventually htouch
  obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := Metric.eventually_nhds_iff.mp hev_touch
  -- Negate `Φ ∘ γ` to get `Φ(γ(t)) > Φ(x)` for small `t > 0`, contradicting `Φ(γ(t)) ≤ Φ(x)`
  obtain ⟨δ₀_Φ, hδ₀_Φ_pos, hδ₀_Φ⟩ := hΦ_d1
  let hΦ' : ℝ → ℝ := fun t => ∑ i : Fin 3, (w i - 2 * α * t * u i) * pderiv3 i Φ (γ t)
  have hneg_d1 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ t : ℝ, |t| < δ₀ →
      HasDerivAt (fun s => -Φ (γ s)) (-hΦ' t) t :=
    ⟨δ₀_Φ, hδ₀_Φ_pos, fun t ht => (hδ₀_Φ t ht).neg⟩
  have hneg_0 : -hΦ' 0 = 0 := by dsimp [hΦ'] at *; linarith [hΦ_0]
  have hneg_d2 : HasDerivAt (fun t => -hΦ' t) (-(S_Φ - 2 * α * @inner ℝ Vec3 _ b u)) 0 :=
    hΦ_d2.neg
  obtain ⟨δ_Φ, hδ_Φ_pos, hδ_Φ⟩ :=
    eventually_lt_of_deriv_zero_second_neg hneg_d1 hneg_0 hneg_d2 (by linarith)
  let δ_all : ℝ := min (min δ_F δ_U) δ_Φ
  have hδ_all_pos : 0 < δ_all := lt_min (lt_min hδ_F_pos hδ_U_pos) hδ_Φ_pos
  let t_star : ℝ := δ_all / 2
  have ht_pos : 0 < t_star := half_pos hδ_all_pos
  have ht_lt : t_star < δ_all := half_lt_self hδ_all_pos
  have ht_F : t_star ∈ Ioo (0 : ℝ) δ_F :=
    ⟨ht_pos, lt_of_lt_of_le ht_lt ((min_le_left _ _).trans (min_le_left _ _))⟩
  have ht_Φ : t_star ∈ Ioo (0 : ℝ) δ_Φ :=
    ⟨ht_pos, lt_of_lt_of_le ht_lt (min_le_right _ _)⟩
  have hdist_U : dist t_star 0 < δ_U := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_lt_of_le ht_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hF_le : F (γ t_star) ≤ F x := by
    have := hδ_F t_star ht_F; simpa [hγ0] using this.le
  have hΦ_le : Φ (γ t_star) ≤ Φ x := hδ_U hdist_U hF_le
  have hΦ_gt : Φ x < Φ (γ t_star) := by
    have := hδ_Φ t_star ht_Φ; rw [hγ0] at this; linarith
  linarith

/-- **Local Geometric Maximum Principle for `futureOuterExpansion3`**:
At any point `x` where `0 < Ψ ‖x‖`, `F` and `Φ` are `C²` with nonvanishing gradients, and
`F z ≤ F x → Φ z ≤ Φ x` on a neighborhood of `x`, the future outer null expansion of `{Φ = Φ(x)}`
at `x` is at most that of `{F = F(x)}` at `x`:
`futureOuterExpansion3 (conformalMetric3 Ψ) k Φ x ≤ futureOuterExpansion3 (conformalMetric3 Ψ) k F x`. -/
theorem futureOuterExpansion3_conformal_le_of_local_max
    {Ψ : ℝ → ℝ} (k : Sym2Field3) {F Φ : Vec3 → ℝ} {x : Vec3}
    (hΨ : 0 < Ψ ‖x‖)
    (hF : ContDiffAt ℝ 2 F x) (hΦ : ContDiffAt ℝ 2 Φ x)
    (hregF : ∑ i : Fin 3, (pderiv3 i F x) ^ 2 ≠ 0)
    (hregΦ : ∑ i : Fin 3, (pderiv3 i Φ x) ^ 2 ≠ 0)
    (htouch : ∀ᶠ z in 𝓝 x, F z ≤ F x → Φ z ≤ Φ x) :
    futureOuterExpansion3 (conformalMetric3 Ψ) k Φ x ≤
      futureOuterExpansion3 (conformalMetric3 Ψ) k F x := by
  let g := conformalMetric3 Ψ
  obtain ⟨lam, hlam_pos, hgrad_scale, hhess_le⟩ :=
    touching_gradient_and_hessian_le hF hΦ
      ((gradVec3_ne_zero_iff F x).mpr hregF)
      ((gradVec3_ne_zero_iff Φ x).mpr hregΦ) htouch
  have hegradF_pos : 0 < euclidGradNorm3 F x := by
    unfold euclidGradNorm3
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) hregF.symm)
  have hegrad_scale : euclidGradNorm3 Φ x = lam * euclidGradNorm3 F x := by
    unfold euclidGradNorm3
    have hsum : (∑ i : Fin 3, (pderiv3 i Φ x) ^ 2) =
        lam ^ 2 * (∑ i : Fin 3, (pderiv3 i F x) ^ 2) := by
      simp_rw [hgrad_scale]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam_pos.le]
  have hggradF_pos : 0 < gradNorm3 g F x := by
    rw [gradNorm3_conformalMetric3 hΨ]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hΨ)) hegradF_pos
  have hggrad_scale : gradNorm3 g Φ x = lam * gradNorm3 g F x := by
    rw [gradNorm3_conformalMetric3 hΨ, gradNorm3_conformalMetric3 hΨ, hegrad_scale]
    ring
  have hunit_eq : ∀ a : Fin 3, unitNormal3 g Φ x a = unitNormal3 g F x a := by
    intro a
    unfold unitNormal3
    rw [hggrad_scale]
    have hnum : (∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b Φ x) =
        lam * (∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) := by
      simp_rw [hgrad_scale]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hnum]
    field_simp [hlam_pos.ne', hggradF_pos.ne']
  have hproj_eq : ∀ a b : Fin 3, tangentialProj3 g Φ x a b = tangentialProj3 g F x a b := by
    intro a b
    unfold tangentialProj3
    rw [hunit_eq a, hunit_eq b]
  have htrace_eq : surfaceTrace3 g k Φ x = surfaceTrace3 g k F x := by
    unfold surfaceTrace3
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hproj_eq a b]
  -- Decompose `tangentialProj3 g F x a b = (Ψ ‖x‖)⁻¹ * ∑ m, w_m a * w_m b`
  let e : Vec3 := (euclidGradNorm3 F x)⁻¹ • gradVec3 F x
  have he_apply : ∀ a : Fin 3, e a = pderiv3 a F x / euclidGradNorm3 F x := by
    intro a; simp [e, div_eq_inv_mul]
  have he_norm_sq : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1 := by
    simp only [he_apply]
    have hsq : (euclidGradNorm3 F x) ^ 2 =
        (pderiv3 0 F x) ^ 2 + (pderiv3 1 F x) ^ 2 + (pderiv3 2 F x) ^ 2 := by
      unfold euclidGradNorm3
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
    field_simp [hegradF_pos.ne']
    linarith
  have he0 : (e 0) ^ 2 = 1 - (e 1) ^ 2 - (e 2) ^ 2 := by linarith [he_norm_sq]
  have he3 : (e 0) ^ 3 = e 0 * (1 - (e 1) ^ 2 - (e 2) ^ 2) := by
    rw [show (e 0) ^ 3 = e 0 * (e 0) ^ 2 by ring, he0]
  have he4 : (e 0) ^ 4 = (1 - (e 1) ^ 2 - (e 2) ^ 2) ^ 2 := by
    rw [show (e 0) ^ 4 = ((e 0) ^ 2) ^ 2 by ring, he0]
  let w : Fin 3 → Vec3 := fun m => basisVec3 m - (e m) • e
  have hw_orth : ∀ m : Fin 3, @inner ℝ Vec3 _ (gradVec3 F x) (w m) = 0 := by
    intro m
    have hgrad_e : gradVec3 F x = (euclidGradNorm3 F x) • e := by
      dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hegradF_pos.ne', one_smul]
    rw [hgrad_e, real_inner_smul_left]
    dsimp [w]
    rw [inner_sub_right, real_inner_smul_right, inner_vec3_eq, inner_vec3_eq]
    fin_cases m <;>
      (simp [basisVec3_apply]; right; ring_nf; (try rw [he3]); (try rw [he0]); ring)
  have hproj_decomp : ∀ a b : Fin 3,
      tangentialProj3 g F x a b = (Ψ ‖x‖)⁻¹ * ∑ m : Fin 3, w m a * w m b := by
    intro a b
    have huF : ∀ c : Fin 3, unitNormal3 g F x c = (Real.sqrt (Ψ ‖x‖))⁻¹ * e c := by
      intro c
      unfold unitNormal3
      rw [gradNorm3_conformalMetric3 hΨ]
      simp only [g, conformalMetric3_inv_apply hΨ.ne', Fin.sum_univ_three, Fin.isValue]
      have hc : (if c = 0 then (Ψ ‖x‖)⁻¹ else 0) * pderiv3 0 F x +
          (if c = 1 then (Ψ ‖x‖)⁻¹ else 0) * pderiv3 1 F x +
          (if c = 2 then (Ψ ‖x‖)⁻¹ else 0) * pderiv3 2 F x =
          (Ψ ‖x‖)⁻¹ * pderiv3 c F x := by
        fin_cases c <;> simp
      rw [hc, he_apply c]
      have hspos : 0 < Real.sqrt (Ψ ‖x‖) := Real.sqrt_pos.mpr hΨ
      have hsq : Real.sqrt (Ψ ‖x‖) ^ 2 = Ψ ‖x‖ := Real.sq_sqrt hΨ.le
      field_simp [hΨ.ne', hspos.ne', hegradF_pos.ne']
      rw [hsq]; ring
    unfold tangentialProj3
    rw [huF a, huF b]
    simp only [g, conformalMetric3_inv_apply hΨ.ne', w, Fin.sum_univ_three]
    have hsq : Real.sqrt (Ψ ‖x‖) ^ 2 = Ψ ‖x‖ := Real.sq_sqrt hΨ.le
    have hprod_inv : ((Real.sqrt (Ψ ‖x‖))⁻¹ * e a) * ((Real.sqrt (Ψ ‖x‖))⁻¹ * e b) =
        (Ψ ‖x‖)⁻¹ * (e a * e b) := by
      have hinv2 : (Real.sqrt (Ψ ‖x‖))⁻¹ * (Real.sqrt (Ψ ‖x‖))⁻¹ = (Ψ ‖x‖)⁻¹ := by
        rw [← mul_inv, ← sq, hsq]
      calc ((Real.sqrt (Ψ ‖x‖))⁻¹ * e a) * ((Real.sqrt (Ψ ‖x‖))⁻¹ * e b)
          = ((Real.sqrt (Ψ ‖x‖))⁻¹ * (Real.sqrt (Ψ ‖x‖))⁻¹) * (e a * e b) := by ring
        _ = (Ψ ‖x‖)⁻¹ * (e a * e b) := by rw [hinv2]
    rw [hprod_inv]
    have hdelta : ((basisVec3 0 - e 0 • e) a * (basisVec3 0 - e 0 • e) b +
        (basisVec3 1 - e 1 • e) a * (basisVec3 1 - e 1 • e) b +
        (basisVec3 2 - e 2 • e) a * (basisVec3 2 - e 2 • e) b) =
        (if a = b then (1 : ℝ) else 0) - e a * e b := by
      fin_cases a <;> fin_cases b <;>
        (simp [basisVec3_apply]; ring_nf; (try rw [he4]); (try rw [he3]); (try rw [he0]); ring)
    rw [hdelta]
    split_ifs <;> ring
  have hhess_proj :
      (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g Φ x a b * pderiv3 a (pderiv3 b Φ) x) ≤
      lam * (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) := by
    have hrew : ∀ H : Vec3 → ℝ,
        (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b * pderiv3 a (pderiv3 b H) x) =
        (Ψ ‖x‖)⁻¹ * ∑ m : Fin 3,
          (∑ i : Fin 3, ∑ j : Fin 3, pderiv3 j (pderiv3 i H) x * w m i * w m j) := by
      intro H
      simp_rw [hproj_decomp]
      simp only [Fin.sum_univ_three]
      ring
    simp_rw [hproj_eq]
    rw [hrew Φ, hrew F, ← mul_assoc, mul_comm lam (Ψ ‖x‖)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΨ.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hhess_le (w m) (hw_orth m)
  have hchris_proj :
      (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g Φ x a b *
        (∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c Φ x)) =
      lam * (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
        (∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)) := by
    simp_rw [hproj_eq, hgrad_scale]
    simp only [Fin.sum_univ_three]
    ring
  have hmean_le : meanCurvature3 g Φ x ≤ meanCurvature3 g F x := by
    unfold meanCurvature3
    rw [hggrad_scale]
    have hsub_le :
        (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g Φ x a b *
          (pderiv3 a (pderiv3 b Φ) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c Φ x)) ≤
        lam * (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
          (pderiv3 a (pderiv3 b F) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)) := by
      have hsplit : ∀ H : Vec3 → ℝ,
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g H x a b *
            (pderiv3 a (pderiv3 b H) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c H x)) =
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g H x a b * pderiv3 a (pderiv3 b H) x) -
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g H x a b *
            (∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c H x)) := by
        intro H; simp only [Fin.sum_univ_three]; ring
      rw [hsplit Φ, hsplit F, hchris_proj]
      linarith
    have hpos_inv : 0 < (lam * gradNorm3 g F x)⁻¹ :=
      inv_pos.mpr (mul_pos hlam_pos hggradF_pos)
    calc (lam * gradNorm3 g F x)⁻¹ *
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g Φ x a b *
            (pderiv3 a (pderiv3 b Φ) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c Φ x))
        ≤ (lam * gradNorm3 g F x)⁻¹ *
          (lam * ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
            (pderiv3 a (pderiv3 b F) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)) :=
          mul_le_mul_of_nonneg_left hsub_le hpos_inv.le
      _ = (gradNorm3 g F x)⁻¹ *
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
            (pderiv3 a (pderiv3 b F) x - ∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)) := by
          field_simp [hlam_pos.ne', hggradF_pos.ne']
  unfold futureOuterExpansion3
  change meanCurvature3 g Φ x + surfaceTrace3 g k Φ x ≤
    meanCurvature3 g F x + surfaceTrace3 g k F x
  rw [htrace_eq]
  linarith

/-! ### 4. Confinement by positive-expansion barriers -/

/-- The closed side away from the chosen outer end. This formulation needs only
    *local* inward supports at boundary points. In particular it includes any
    relatively closed bounded domain with regular C² boundary and nonpositive
    future outer expansion, even if it does not wrap around the puncture. -/
structure WeakOuterDomain (g k : Sym2Field3) (D : Set Vec3) : Prop where
  subset : D ⊆ puncturedSpace3
  closed_away : ∀ A : Set Vec3, IsClosed A → A ⊆ puncturedSpace3 → IsClosed (A ∩ D)
  bounded : ∃ r : ℝ, ∀ x ∈ D, ‖x‖ < r
  local_support : ∀ x ∈ D, D ∈ 𝓝 x ∨
    ∃ F : Vec3 → ℝ, ContDiffAt ℝ 2 F x ∧
      (∑ i : Fin 3, (pderiv3 i F x) ^ 2) ≠ 0 ∧
      futureOuterExpansion3 g k F x ≤ 0 ∧
      (∀ᶠ z in 𝓝 x, F z ≤ F x → z ∈ D)

def closedSide (S : BoundingSurfaceP3) : Set Vec3 :=
  puncturedSpace3 ∩ S.definingFn ⁻¹' Iic 0

lemma closedSide_weakOuterDomain {g k : Sym2Field3} {S : BoundingSurfaceP3}
    (hS : IsWeaklyFutureOuterTrappedP3 g k S) : WeakOuterDomain g k (closedSide S) := by
  refine ⟨inter_subset_left, ?_, ?_, ?_⟩
  · intro A ha hsub
    unfold closedSide
    rw [← inter_assoc, inter_eq_self_of_subset_left hsub]
    exact (S.contDiffOn_definingFn.continuousOn.mono hsub).preimage_isClosed_of_isClosed
      ha isClosed_Iic
  · obtain ⟨r, _, hr⟩ := S.outer_end_pos
    refine ⟨r, fun x hx => ?_⟩
    exact lt_of_not_ge fun hn => not_lt_of_ge (show S.definingFn x ≤ 0 from hx.2) (hr x hn)
  · intro x hx
    have hn := isOpen_puncturedSpace3.mem_nhds hx.1
    have hcd := S.contDiffOn_definingFn.contDiffAt hn
    rcases lt_or_eq_of_le (show S.definingFn x ≤ 0 from hx.2) with hl|he
    · left
      filter_upwards [hn, hcd.continuousAt.eventually (gt_mem_nhds hl)] with z hz hz'
      exact ⟨hz, hz'.le⟩
    · right
      refine ⟨S.definingFn,hcd,S.regular_carrier x he,hS x he,?_⟩
      filter_upwards [hn] with z hz hle
      exact ⟨hz, hle.trans he.le⟩

/-- A positive maximum can occur neither in the interior, by regularity,
    nor at a supported boundary point, by comparison of null expansions. -/
theorem WeakOuterDomain.le_of_barrier {Ψ : ℝ → ℝ} {k : Sym2Field3} {D : Set Vec3}
    (hD : WeakOuterDomain (conformalMetric3 Ψ) k D)
    {Φ : Vec3 → ℝ} {r_low : ℝ}
    (hΨ : ∀ u : ℝ, 0 < u → 0 < Ψ u)
    (hΦ_c2 : ContDiffOn ℝ 2 Φ puncturedSpace3)
    (hr_low : 0 < r_low)
    (hΦ_low : ∀ x ∈ puncturedSpace3, ‖x‖ ≤ r_low → Φ x ≤ 0)
    (hΦ_reg : ∀ x ∈ D, 0 < Φ x → ∑ i : Fin 3, (pderiv3 i Φ x) ^ 2 ≠ 0)
    (hΦ_exp : ∀ x ∈ D, 0 < Φ x →
      0 < futureOuterExpansion3 (conformalMetric3 Ψ) k Φ x) :
    ∀ x ∈ D, Φ x ≤ 0 := by
  intro x₀ hx₀
  by_contra! hpos
  obtain ⟨R, hR⟩ := hD.bounded
  have hlow : ∀ x ∈ D, 0 < Φ x → r_low < ‖x‖ :=
    fun x hx hp => lt_of_not_ge fun hn => not_le_of_gt hp (hΦ_low x (hD.subset hx) hn)
  let A : Set Vec3 := {x | r_low ≤ ‖x‖} ∩ Metric.closedBall (0 : Vec3) R
  have ha : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter Metric.isClosed_closedBall
  have hp : A ⊆ puncturedSpace3 := fun _ hz => norm_pos_iff.mp (hr_low.trans_le hz.1)
  have hk : IsCompact (A ∩ D) :=
    (isCompact_closedBall (0 : Vec3) R).of_isClosed_subset (hD.closed_away A ha hp)
      (fun _ hz => hz.1.2)
  have hmem : x₀ ∈ A ∩ D := by
    refine ⟨⟨(hlow _ hx₀ hpos).le, ?_⟩, hx₀⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hR _ hx₀).le
  obtain ⟨x, hx, hmax⟩ := hk.exists_isMaxOn ⟨x₀,hmem⟩
    (hΦ_c2.continuousOn.mono (inter_subset_left.trans hp))
  have hx' := hx.2
  have hx0 := hD.subset hx'
  have hpos' := hpos.trans_le (hmax hmem)
  have hr := hΦ_reg x hx' hpos'
  have hn : A ∈ 𝓝 x := by
    filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds (hlow x hx' hpos')),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (hR x hx'))] with y hy hy'
    refine ⟨hy.le,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hy'.le
  rcases hD.local_support x hx' with hint | ⟨F,hc,hreg,he,hsub⟩
  · have hloc : IsLocalMax Φ x := by
      filter_upwards [hn,hint] with z hz hz'
      exact hmax (show z ∈ A ∩ D from ⟨hz,hz'⟩)
    have hfd : fderiv ℝ Φ x = 0 := hloc.fderiv_eq_zero
    exact hr (by simp [pderiv3,hfd])
  · have ht : ∀ᶠ z in 𝓝 x, F z ≤ F x → Φ z ≤ Φ x := by
      filter_upwards [hn,hsub] with z hz hz' hle
      exact hmax (show z ∈ A ∩ D from ⟨hz,hz' hle⟩)
    have hcomp := futureOuterExpansion3_conformal_le_of_local_max k
      (hΨ ‖x‖ (norm_pos_iff.mpr hx0)) hc
      (hΦ_c2.contDiffAt (isOpen_puncturedSpace3.mem_nhds hx0)) hreg hr ht
    exact not_le_of_gt (hΦ_exp x hx' hpos') (hcomp.trans he)

/-! ### 5. Topology of `BoundingSurfaceP3` and `isOutermostFutureMOTSP3_of_confinement` -/

lemma isOpen_boundingSurface_interiorRegion (S : BoundingSurfaceP3) :
    IsOpen S.interiorRegion := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcont : ContinuousAt S.definingFn x :=
    S.contDiffOn_definingFn.continuousOn.continuousAt (isOpen_puncturedSpace3.mem_nhds hx.1)
  filter_upwards [isOpen_puncturedSpace3.mem_nhds hx.1,
    hcont.eventually (gt_mem_nhds hx.2)] with z hz1 hz2
  exact ⟨hz1, hz2⟩

lemma isOpen_boundingSurface_exteriorRegion (S : BoundingSurfaceP3) :
    IsOpen S.exteriorRegion := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcont : ContinuousAt S.definingFn x :=
    S.contDiffOn_definingFn.continuousOn.continuousAt (isOpen_puncturedSpace3.mem_nhds hx.1)
  filter_upwards [isOpen_puncturedSpace3.mem_nhds hx.1,
    hcont.eventually (lt_mem_nhds hx.2)] with z hz1 hz2
  exact ⟨hz1, hz2⟩

lemma boundingSurface_carrier_eq_punctured_inter_frontier (S : BoundingSurfaceP3) :
    S.carrier = puncturedSpace3 ∩ frontier S.interiorRegion := by
  have hopen_int : IsOpen S.interiorRegion := isOpen_boundingSurface_interiorRegion S
  have hopen_ext : IsOpen S.exteriorRegion := isOpen_boundingSurface_exteriorRegion S
  ext x
  constructor
  · intro hx
    have hx_punc : x ∈ puncturedSpace3 := S.subset_punctured hx
    refine ⟨hx_punc, ?_⟩
    rw [frontier, hopen_int.interior_eq]
    refine ⟨?_, fun hint => ne_of_lt hint.2 hx⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    let v : Vec3 := -gradVec3 S.definingFn x
    have hv_inner : @inner ℝ Vec3 _ (gradVec3 S.definingFn x) v < 0 := by
      dsimp [v]
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      have hne : gradVec3 S.definingFn x ≠ 0 :=
        (gradVec3_ne_zero_iff S.definingFn x).mpr (S.regular_carrier x hx)
      linarith [pow_pos (norm_pos_iff.mpr hne) 2]
    have hdiff : DifferentiableAt ℝ S.definingFn x :=
      (S.contDiffOn_definingFn.contDiffAt
        (isOpen_puncturedSpace3.mem_nhds hx_punc)).differentiableAt (by norm_num)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      eventually_lt_of_hasDerivAt_neg (hasDerivAt_ray3 S.definingFn v hdiff) hv_inner
    have hev_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ U ∩ puncturedSpace3 :=
      (tendsto_ray3_zero x v).eventually (Filter.inter_mem hU (isOpen_puncturedSpace3.mem_nhds hx_punc))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_U
    let t : ℝ := min δ₁ δ₂ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have ht1 : t ∈ Ioo (0 : ℝ) δ₁ :=
      ⟨ht_pos, lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)⟩
    have hdist2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    have hUp := hδ₂ hdist2
    have hlt0 : S.definingFn (x + t • v) < 0 := by
      have h1 := hδ₁ t ht1
      change S.definingFn x = 0 at hx
      simpa [hx] using h1
    exact ⟨x + t • v, hUp.1, hUp.2, hlt0⟩
  · rintro ⟨hx_punc, hx_front⟩
    rw [frontier, hopen_int.interior_eq] at hx_front
    have hge0 : 0 ≤ S.definingFn x := by
      by_contra hlt; push Not at hlt
      exact hx_front.2 ⟨hx_punc, hlt⟩
    have hle0 : S.definingFn x ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hmem_ext : S.exteriorRegion ∈ 𝓝 x := hopen_ext.mem_nhds ⟨hx_punc, hgt⟩
      obtain ⟨z, hz_ext, hz_int⟩ := mem_closure_iff_nhds.mp hx_front.1 S.exteriorRegion hmem_ext
      exact not_lt_of_gt hz_ext.2 hz_int.2
    exact le_antisymm hle0 hge0

/-- **Universal Outermost-MOTS Criterion from Barrier Confinement**:
If `S_H` is a future MOTS (`θ_+ = 0` on `S_H`) and confines every weakly future outer trapped
`BoundingSurfaceP3` (`S.definingFn x ≤ 0 → S_H.definingFn x ≤ 0` on `ℝ³ \ {0}`), then `S_H` is the
outermost future MOTS (`IsOutermostFutureMOTSP3 g k S_H`), with
`futureOuterTrappedRegionP3 g k = S_H.interiorRegion` and
`S_H.carrier = puncturedSpace3 ∩ frontier (futureOuterTrappedRegionP3 g k)`. -/
theorem isOutermostFutureMOTSP3_of_confinement
    {g k : Sym2Field3} {S_H : BoundingSurfaceP3}
    (h_mots : IsFutureMOTSP3 g k S_H)
    (h_conf : ∀ S : BoundingSurfaceP3, IsWeaklyFutureOuterTrappedP3 g k S →
      ∀ x ∈ puncturedSpace3, S.definingFn x ≤ 0 → S_H.definingFn x ≤ 0) :
    IsOutermostFutureMOTSP3 g k S_H := by
  have h_sub_interior : ∀ S : BoundingSurfaceP3, IsWeaklyFutureOuterTrappedP3 g k S →
      S.interiorRegion ⊆ S_H.interiorRegion := by
    intro S hS x hx
    have hle : S_H.definingFn x ≤ 0 := h_conf S hS x hx.1 hx.2.le
    refine ⟨hx.1, lt_of_le_of_ne hle fun heq => ?_⟩
    -- Perturb `x` along `+∇(S_H.definingFn)(x)` inside the open set `S.interiorRegion`
    let v : Vec3 := gradVec3 S_H.definingFn x
    have hv_pos : 0 < @inner ℝ Vec3 _ (gradVec3 S_H.definingFn x) v := by
      dsimp [v]
      rw [real_inner_self_eq_norm_sq]
      have hne : gradVec3 S_H.definingFn x ≠ 0 :=
        (gradVec3_ne_zero_iff S_H.definingFn x).mpr (S_H.regular_carrier x heq)
      exact pow_pos (norm_pos_iff.mpr hne) 2
    have hdiff : DifferentiableAt ℝ S_H.definingFn x :=
      (S_H.contDiffOn_definingFn.contDiffAt
        (isOpen_puncturedSpace3.mem_nhds hx.1)).differentiableAt (by norm_num)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      eventually_gt_of_hasDerivAt_pos (hasDerivAt_ray3 S_H.definingFn v hdiff) hv_pos
    have hev_S : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ S.interiorRegion :=
      (tendsto_ray3_zero x v).eventually ((isOpen_boundingSurface_interiorRegion S).mem_nhds hx)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_S
    let t : ℝ := min δ₁ δ₂ / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₁_pos hδ₂_pos)
    have ht1 : t ∈ Ioo (0 : ℝ) δ₁ :=
      ⟨ht_pos, lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left _ _)⟩
    have hdist2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right _ _)
    have hSint := hδ₂ hdist2
    have hgt0 : 0 < S_H.definingFn (x + t • v) := by
      have h1 := hδ₁ t ht1
      simpa [heq] using h1
    exact not_le_of_gt hgt0 (h_conf S hS (x + t • v) hSint.1 hSint.2.le)
  have h_trap_eq : futureOuterTrappedRegionP3 g k = S_H.interiorRegion := by
    apply Set.Subset.antisymm
    · unfold futureOuterTrappedRegionP3
      exact Set.iUnion₂_subset fun S hS => h_sub_interior S hS
    · have h_weak_SH : IsWeaklyFutureOuterTrappedP3 g k S_H :=
        fun x hx => (h_mots x hx).le
      unfold futureOuterTrappedRegionP3
      exact Set.subset_biUnion_of_mem h_weak_SH
  refine
    { is_mots := h_mots
      encloses_all_weakly_trapped := fun S hS => ⟨?_, ?_⟩
      trapped_region_eq_interior := h_trap_eq
      carrier_eq_frontier := by
        rw [h_trap_eq]
        exact boundingSurface_carrier_eq_punctured_inter_frontier S_H }
  · rw [Set.disjoint_left]
    intro x hxS hxExt
    have hle : S_H.definingFn x ≤ 0 := h_conf S hS x hxExt.1 (le_of_eq hxS)
    exact not_lt_of_ge hle hxExt.2
  · exact (h_sub_interior S hS).trans Set.subset_union_left

end TruthMines.VacuumApparentHorizonPenrose
