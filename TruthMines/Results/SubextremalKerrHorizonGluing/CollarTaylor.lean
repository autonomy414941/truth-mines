module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullFrame

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 2A.2. Pointwise `u`-Taylor Extraction & Polynomial Pullback Perturbations -/

/-- Order-1 `u`-Taylor extraction: if `f` is `C^1` on open `S` and `f w = (w 0) * Q w` on `S` with
`Q` continuous at `p` (`p ∈ S`, `p 0 = 0`), then `f p = 0` and `pderiv4 0 f p = Q p`. -/
lemma pderiv4_zero_of_eq_coord0_mul {S : Set Vec4} (hS : IsOpen S)
    {f Q : Vec4 → ℝ} (hf : ContDiffOn ℝ 1 f S)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hQ : ContinuousAt Q p)
    (heq : ∀ w ∈ S, f w = (w 0) * Q w) :
    f p = 0 ∧ pderiv4 0 f p = Q p := by
  have hfp : f p = 0 := by rw [heq p hp, hp0, zero_mul]
  refine ⟨hfp, ?_⟩
  have hdf : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  refine pderiv4_eq_of_hasDerivAt hdf ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  let pt : ℝ → Vec4 := fun t => p + t • basisVec4 0
  have hpt_cont : Continuous pt := continuous_const.add (continuous_id.smul continuous_const)
  have hpt0 : pt 0 = p := by simp [pt]
  have hcont_t : ContinuousAt (Q ∘ pt) 0 :=
    ContinuousAt.comp (by rw [hpt0]; exact hQ) hpt_cont.continuousAt
  have hevS : ∀ᶠ t : ℝ in 𝓝 0, pt t ∈ S :=
    hpt_cont.continuousAt.eventually (by rw [hpt0]; exact hS.mem_nhds hp)
  have hevQ : ∀ᶠ t : ℝ in 𝓝 0, ‖Q (pt t) - Q p‖ < c :=
    (Metric.tendsto_nhds.mp hcont_t.tendsto c hc_pos).mono fun t ht => by
      rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, hpt0] at ht
      exact ht
  filter_upwards [hevS, hevQ] with t htS htQ
  change ‖f (pt (0 + t)) - f (pt 0) - t • Q p‖ ≤ c * ‖t‖
  rw [zero_add, hpt0, hfp, sub_zero, smul_eq_mul]
  have ht0 : (pt t) 0 = t := by simp [pt, hp0, basisVec4_apply]
  rw [heq _ htS, ht0]
  have hsub : t * Q (pt t) - t * Q p = t * (Q (pt t) - Q p) := by ring
  rw [hsub, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt htQ) (norm_nonneg t)

/-- Order-2 `u`-Taylor extraction: if `f` is `C^2` on open `S` and
`f w = (1 / 2) * (w 0)^2 * Q w` on `S` with `Q` continuous at `p` (`p ∈ S`, `p 0 = 0`), then
`f p = 0`, `pderiv4 0 f p = 0`, and `pderiv4 0 (pderiv4 0 f) p = Q p`. -/
lemma pderiv4_zero_two_of_eq_half_sq_mul {S : Set Vec4} (hS : IsOpen S)
    {f Q : Vec4 → ℝ} (hf : ContDiffOn ℝ 2 f S)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hQ : ContinuousAt Q p)
    (heq : ∀ w ∈ S, f w = (1 / 2 : ℝ) * (w 0) ^ 2 * Q w) :
    f p = 0 ∧ pderiv4 0 f p = 0 ∧ pderiv4 0 (pderiv4 0 f) p = Q p := by
  have hf1 : ContDiffOn ℝ 1 f S := hf.of_le (by norm_num)
  have hQ1_cont : ContinuousAt (fun w : Vec4 => (1 / 2 : ℝ) * (w 0) * Q w) p :=
    ((continuousAt_const.mul (coordCLM4 0).continuous.continuousAt).mul hQ)
  obtain ⟨hfp, hp1⟩ := pderiv4_zero_of_eq_coord0_mul hS hf1 hp hp0 hQ1_cont
    (fun w hw => by rw [heq w hw]; ring)
  simp only [hp0, mul_zero, zero_mul] at hp1
  refine ⟨hfp, hp1, ?_⟩
  have hpf_cd : ContDiffOn ℝ 1 (pderiv4 0 f) S := by
    simpa using contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hf)
  set d₂ := pderiv4 0 (pderiv4 0 f) p
  let pt : ℝ → Vec4 := fun t => p + t • basisVec4 0
  have hpt_cont : Continuous pt := continuous_const.add (continuous_id.smul continuous_const)
  have hpt0 : pt 0 = p := by simp [pt]
  let γ : ℝ → ℝ := f ∘ pt
  let γ₁ : ℝ → ℝ := (pderiv4 0 f) ∘ pt
  have hγ0 : γ 0 = 0 := by simp [γ, hpt0, hfp]
  have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁, hpt0, hp1]
  have hevS : ∀ᶠ t : ℝ in 𝓝 0, pt t ∈ S :=
    hpt_cont.continuousAt.eventually (by rw [hpt0]; exact hS.mem_nhds hp)
  have hd_γ₁ : HasDerivAt γ₁ d₂ 0 := by
    have hd : DifferentiableAt ℝ (pderiv4 0 f) (pt 0) := by
      rw [hpt0]; exact (hpf_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hline : HasDerivAt pt (basisVec4 0) 0 := by
      simpa [pt] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0) |>.const_add p
    have hc : HasDerivAt ((pderiv4 0 f) ∘ pt) (fderiv ℝ (pderiv4 0 f) (pt 0) (basisVec4 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hd.hasFDerivAt hline
    exact hc.congr_deriv (by rw [hpt0]; rfl)
  have hcont_Qt : ContinuousAt (Q ∘ pt) 0 :=
    ContinuousAt.comp (by rw [hpt0]; exact hQ) hpt_cont.continuousAt
  by_contra hne
  have hpos : 0 < |(1 / 2 : ℝ) * (d₂ - Q p)| :=
    abs_pos.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  set ε := |(1 / 2 : ℝ) * (d₂ - Q p)|
  have hev1 : ∀ᶠ s : ℝ in 𝓝 0, ‖γ₁ s - s * d₂‖ ≤ (ε / 3) * ‖s‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_γ₁)
    have h := Asymptotics.isLittleO_iff.mp ho (by positivity : 0 < ε / 3)
    filter_upwards [h] with s hs
    simpa [hγ₁0, smul_eq_mul] using hs
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, |Q (pt t) - Q p| < 2 * (ε / 3) := by
    filter_upwards [Metric.tendsto_nhds.mp hcont_Qt.tendsto (2 * (ε / 3)) (by positivity)]
      with t ht
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hpt0] at ht
    exact ht
  rcases Metric.eventually_nhds_iff.mp (hevS.and (hev1.and hev2)) with ⟨δ, hδ_pos, hδ⟩
  set t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : t < δ := half_lt_self hδ_pos
  let g : ℝ → ℝ := fun s => γ s - (1 / 2 : ℝ) * s ^ 2 * d₂
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (γ₁ s - s * d₂) s := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt
    have hsS : pt s ∈ S := (hδ hs_dist).1
    have hdf_s : DifferentiableAt ℝ f (pt s) :=
      (hf1.contDiffAt (hS.mem_nhds hsS)).differentiableAt one_ne_zero
    have hline_s : HasDerivAt pt (basisVec4 0) s := by
      simpa [pt] using (hasDerivAt_id s).smul_const (basisVec4 0) |>.const_add p
    have hdγ_s : HasDerivAt γ (γ₁ s) s :=
      HasFDerivAt.comp_hasDerivAt s hdf_s.hasFDerivAt hline_s
    have hpoly_s : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * r ^ 2 * d₂) (s * d₂) s := by
      have h1 := ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const d₂
      convert h1 using 1; ring
    exact hdγ_s.sub hpoly_s
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖γ₁ s - s * d₂‖ ≤ (ε / 3) * t := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 ht_lt
    calc ‖γ₁ s - s * d₂‖ ≤ (ε / 3) * ‖s‖ := (hδ hs_dist).2.1
      _ = (ε / 3) * s := by rw [Real.norm_of_nonneg hs.1]
      _ ≤ (ε / 3) * t := mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg_deriv s hs).hasDerivWithinAt) hg_bound
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
  have htS : pt t ∈ S := (hδ ht_dist).1
  have hpt_t0 : (pt t) 0 = t := by simp [pt, hp0, basisVec4_apply]
  have hgt : g t = (1 / 2 : ℝ) * t ^ 2 * (Q (pt t) - d₂) := by
    dsimp [g, γ]
    rw [heq (pt t) htS, hpt_t0]; ring
  rw [hg0, sub_zero, sub_zero, hgt, Real.norm_of_nonneg ht_pos.le] at hmvt
  have hmvt' : |(1 / 2 : ℝ) * (Q (pt t) - d₂)| * t ^ 2 ≤ (ε / 3) * t ^ 2 := by
    have h1 : ‖(1 / 2 : ℝ) * t ^ 2 * (Q (pt t) - d₂)‖ =
        |(1 / 2 : ℝ) * (Q (pt t) - d₂)| * t ^ 2 := by
      have hr : (1 / 2 : ℝ) * t ^ 2 * (Q (pt t) - d₂) =
          ((1 / 2 : ℝ) * (Q (pt t) - d₂)) * t ^ 2 := by ring
      rw [hr, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos ht_pos)]
    linarith
  have hle1 : |(1 / 2 : ℝ) * (Q (pt t) - d₂)| ≤ ε / 3 :=
    le_of_mul_le_mul_right hmvt' (sq_pos_of_pos ht_pos)
  have hlt2 : |(1 / 2 : ℝ) * (Q (pt t) - Q p)| < ε / 3 := by
    have h2 := (hδ ht_dist).2.2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have htri : ε ≤ |(1 / 2 : ℝ) * (Q (pt t) - d₂)| + |(1 / 2 : ℝ) * (Q (pt t) - Q p)| := by
    dsimp [ε]
    have hsplit : (1 / 2 : ℝ) * (d₂ - Q p) =
        -((1 / 2 : ℝ) * (Q (pt t) - d₂)) + (1 / 2 : ℝ) * (Q (pt t) - Q p) := by ring
    rw [hsplit]
    simpa [abs_neg] using abs_add_le (-((1 / 2 : ℝ) * (Q (pt t) - d₂)))
      ((1 / 2 : ℝ) * (Q (pt t) - Q p))
  linarith

/-- Order-3 `u`-Taylor extraction: if `f` is `C^3` on open `S` and
`f w = (1 / 6) * (w 0)^3 * Q w` on `S` with `Q` continuous at `p` (`p ∈ S`, `p 0 = 0`), then
`f p = 0`, `pderiv4 0 f p = 0`, `pderiv4 0 (pderiv4 0 f) p = 0`, and
`pderiv4 0 (pderiv4 0 (pderiv4 0 f)) p = Q p`. -/
lemma pderiv4_zero_three_of_eq_sixth_cube_mul {S : Set Vec4} (hS : IsOpen S)
    {f Q : Vec4 → ℝ} (hf : ContDiffOn ℝ 3 f S)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hQ : ContinuousAt Q p)
    (heq : ∀ w ∈ S, f w = (1 / 6 : ℝ) * (w 0) ^ 3 * Q w) :
    f p = 0 ∧ pderiv4 0 f p = 0 ∧ pderiv4 0 (pderiv4 0 f) p = 0 ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 f)) p = Q p := by
  have hf2 : ContDiffOn ℝ 2 f S := hf.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 f S := hf.of_le (by norm_num)
  have hQ2_cont : ContinuousAt (fun w : Vec4 => (1 / 3 : ℝ) * (w 0) * Q w) p :=
    ((continuousAt_const.mul (coordCLM4 0).continuous.continuousAt).mul hQ)
  obtain ⟨hfp, hp1, hp2⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS hf2 hp hp0 hQ2_cont
    (fun w hw => by rw [heq w hw]; ring)
  simp only [hp0, mul_zero, zero_mul] at hp2
  refine ⟨hfp, hp1, hp2, ?_⟩
  have hpf2_cd : ContDiffOn ℝ 2 (pderiv4 0 f) S := by
    simpa using contDiffOn_pderiv4_of_open 2 0 hS (by simpa using hf)
  have hpf1_cd : ContDiffOn ℝ 1 (pderiv4 0 f) S := hpf2_cd.of_le (by norm_num)
  have hppf_cd : ContDiffOn ℝ 1 (pderiv4 0 (pderiv4 0 f)) S := by
    simpa using contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hpf2_cd)
  set d₃ := pderiv4 0 (pderiv4 0 (pderiv4 0 f)) p
  let pt : ℝ → Vec4 := fun t => p + t • basisVec4 0
  have hpt_cont : Continuous pt := continuous_const.add (continuous_id.smul continuous_const)
  have hpt0 : pt 0 = p := by simp [pt]
  let γ : ℝ → ℝ := f ∘ pt
  let γ₁ : ℝ → ℝ := (pderiv4 0 f) ∘ pt
  let γ₂ : ℝ → ℝ := (pderiv4 0 (pderiv4 0 f)) ∘ pt
  have hγ0 : γ 0 = 0 := by simp [γ, hpt0, hfp]
  have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁, hpt0, hp1]
  have hγ₂0 : γ₂ 0 = 0 := by simp [γ₂, hpt0, hp2]
  have hevS : ∀ᶠ t : ℝ in 𝓝 0, pt t ∈ S :=
    hpt_cont.continuousAt.eventually (by rw [hpt0]; exact hS.mem_nhds hp)
  have hd_γ₂ : HasDerivAt γ₂ d₃ 0 := by
    have hd : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 f)) (pt 0) := by
      rw [hpt0]; exact (hppf_cd.contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hline : HasDerivAt pt (basisVec4 0) 0 := by
      simpa [pt] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0) |>.const_add p
    have hc : HasDerivAt ((pderiv4 0 (pderiv4 0 f)) ∘ pt)
        (fderiv ℝ (pderiv4 0 (pderiv4 0 f)) (pt 0) (basisVec4 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hd.hasFDerivAt hline
    exact hc.congr_deriv (by rw [hpt0]; rfl)
  have hcont_Qt : ContinuousAt (Q ∘ pt) 0 :=
    ContinuousAt.comp (by rw [hpt0]; exact hQ) hpt_cont.continuousAt
  by_contra hne
  have hpos : 0 < |(1 / 6 : ℝ) * (d₃ - Q p)| :=
    abs_pos.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
  set ε := |(1 / 6 : ℝ) * (d₃ - Q p)|
  have hev1 : ∀ᶠ s : ℝ in 𝓝 0, ‖γ₂ s - s * d₃‖ ≤ (ε / 3) * ‖s‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_γ₂)
    have h := Asymptotics.isLittleO_iff.mp ho (by positivity : 0 < ε / 3)
    filter_upwards [h] with s hs
    simpa [hγ₂0, smul_eq_mul] using hs
  have hev2 : ∀ᶠ t : ℝ in 𝓝 0, |Q (pt t) - Q p| < 6 * (ε / 3) := by
    filter_upwards [Metric.tendsto_nhds.mp hcont_Qt.tendsto (6 * (ε / 3)) (by positivity)]
      with t ht
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hpt0] at ht
    exact ht
  rcases Metric.eventually_nhds_iff.mp (hevS.and (hev1.and hev2)) with ⟨δ, hδ_pos, hδ⟩
  set t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : t < δ := half_lt_self hδ_pos
  let g₁ : ℝ → ℝ := fun r => γ₁ r - (1 / 2 : ℝ) * r ^ 2 * d₃
  let g : ℝ → ℝ := fun s => γ s - (1 / 6 : ℝ) * s ^ 3 * d₃
  have hg₁_deriv : ∀ r ∈ Set.Icc (0 : ℝ) t, HasDerivAt g₁ (γ₂ r - r * d₃) r := by
    intro r hr
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact lt_of_le_of_lt hr.2 ht_lt
    have hrS : pt r ∈ S := (hδ hr_dist).1
    have hd1_r : DifferentiableAt ℝ (pderiv4 0 f) (pt r) :=
      (hpf1_cd.contDiffAt (hS.mem_nhds hrS)).differentiableAt one_ne_zero
    have hline_r : HasDerivAt pt (basisVec4 0) r := by
      simpa [pt] using (hasDerivAt_id r).smul_const (basisVec4 0) |>.const_add p
    have hdγ₁_r : HasDerivAt γ₁ (γ₂ r) r :=
      HasFDerivAt.comp_hasDerivAt r hd1_r.hasFDerivAt hline_r
    have hpoly_r : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * d₃) (r * d₃) r := by
      have h1 := ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const d₃
      convert h1 using 1; ring
    exact hdγ₁_r.sub hpoly_r
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g₁ s) s := by
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 ht_lt
    have hsS : pt s ∈ S := (hδ hs_dist).1
    have hdf_s : DifferentiableAt ℝ f (pt s) :=
      (hf1.contDiffAt (hS.mem_nhds hsS)).differentiableAt one_ne_zero
    have hline_s : HasDerivAt pt (basisVec4 0) s := by
      simpa [pt] using (hasDerivAt_id s).smul_const (basisVec4 0) |>.const_add p
    have hdγ_s : HasDerivAt γ (γ₁ s) s :=
      HasFDerivAt.comp_hasDerivAt s hdf_s.hasFDerivAt hline_s
    have hpoly_s : HasDerivAt (fun x : ℝ => (1 / 6 : ℝ) * x ^ 3 * d₃)
        ((1 / 2 : ℝ) * s ^ 2 * d₃) s := by
      have h1 := ((hasDerivAt_pow 3 s).const_mul (1 / 6 : ℝ)).mul_const d₃
      convert h1 using 1; ring
    exact hdγ_s.sub hpoly_s
  have hg₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖g₁ s‖ ≤ (ε / 3) * t ^ 2 := by
    intro s hs
    have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc_right hs.2
    have hbd_r : ∀ r ∈ Set.Icc (0 : ℝ) s, ‖γ₂ r - r * d₃‖ ≤ (ε / 3) * t := by
      intro r hr
      have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact lt_of_le_of_lt (le_trans hr.2 hs.2) ht_lt
      calc ‖γ₂ r - r * d₃‖ ≤ (ε / 3) * ‖r‖ := (hδ hr_dist).2.1
        _ = (ε / 3) * r := by rw [Real.norm_of_nonneg hr.1]
        _ ≤ (ε / 3) * t := mul_le_mul_of_nonneg_left (le_trans hr.2 hs.2)
            (by positivity)
    have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hg₁_deriv r (hsub hr)).hasDerivWithinAt) hbd_r
      (convex_Icc 0 s) (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    have hg₁0 : g₁ 0 = 0 := by simp [g₁, hγ₁0]
    rw [hg₁0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at hm1
    calc ‖g₁ s‖ ≤ (ε / 3) * t * s := hm1
      _ ≤ (ε / 3) * t * t := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = (ε / 3) * t ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg_deriv s hs).hasDerivWithinAt) hg₁_bound
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
  have hg0 : g 0 = 0 := by simp [g, hγ0]
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
  have htS : pt t ∈ S := (hδ ht_dist).1
  have hpt_t0 : (pt t) 0 = t := by simp [pt, hp0, basisVec4_apply]
  have hgt : g t = (1 / 6 : ℝ) * t ^ 3 * (Q (pt t) - d₃) := by
    dsimp [g, γ]
    rw [heq (pt t) htS, hpt_t0]; ring
  rw [hg0, sub_zero, sub_zero, hgt, Real.norm_of_nonneg ht_pos.le] at hmvt
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have hmvt' : |(1 / 6 : ℝ) * (Q (pt t) - d₃)| * t ^ 3 ≤ (ε / 3) * t ^ 3 := by
    have h1 : ‖(1 / 6 : ℝ) * t ^ 3 * (Q (pt t) - d₃)‖ =
        |(1 / 6 : ℝ) * (Q (pt t) - d₃)| * t ^ 3 := by
      have hr : (1 / 6 : ℝ) * t ^ 3 * (Q (pt t) - d₃) =
          ((1 / 6 : ℝ) * (Q (pt t) - d₃)) * t ^ 3 := by ring
      rw [hr, Real.norm_eq_abs, abs_mul, abs_of_pos ht3_pos]
    linarith
  have hle1 : |(1 / 6 : ℝ) * (Q (pt t) - d₃)| ≤ ε / 3 :=
    le_of_mul_le_mul_right hmvt' ht3_pos
  have hlt2 : |(1 / 6 : ℝ) * (Q (pt t) - Q p)| < ε / 3 := by
    have h2 := (hδ ht_dist).2.2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith
  have htri : ε ≤ |(1 / 6 : ℝ) * (Q (pt t) - d₃)| + |(1 / 6 : ℝ) * (Q (pt t) - Q p)| := by
    dsimp [ε]
    have hsplit : (1 / 6 : ℝ) * (d₃ - Q p) =
        -((1 / 6 : ℝ) * (Q (pt t) - d₃)) + (1 / 6 : ℝ) * (Q (pt t) - Q p) := by ring
    rw [hsplit]
    simpa [abs_neg] using abs_add_le (-((1 / 6 : ℝ) * (Q (pt t) - d₃)))
      ((1 / 6 : ℝ) * (Q (pt t) - Q p))
  linarith

/-- Convex-segment FTC factorization: for `F` `C^1` on convex open `U_K` and
`Ψ₂ w = Ψ₁ w + (a w) • W (projH4 w)` mapping `S` into `U_K` with `a p = 0`,
`F (Ψ₂ w) - F (Ψ₁ w) = (a w) * G_F w` on `S`, where `G_F` is continuous at `p` and
`G_F p = ∑ μ, pderiv4 μ F (Ψ₁ p) * W (projH4 p) μ`. -/
lemma segment_ftc_factor4 {U_K S : Set Vec4} (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {F : Vec4 → ℝ} (hF : ContDiffOn ℝ 1 F U_K)
    {Ψ₁ W : Vec4 → Vec4} {a : Vec4 → ℝ}
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + (a w) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hap : a p = 0)
    (hΨ₁_cont : ContinuousAt Ψ₁ p)
    (ha_cont : ContinuousAt a p)
    (hW_cont : ContinuousAt (fun w => W (projH4 w)) p) :
    ∃ G_F : Vec4 → ℝ,
      (∀ w ∈ S, F (Ψ₁ w + (a w) • W (projH4 w)) - F (Ψ₁ w) = (a w) * G_F w) ∧
      ContinuousAt G_F p ∧
      G_F p = ∑ μ : Fin 4, pderiv4 μ F (Ψ₁ p) * W (projH4 p) μ := by
  let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + (a w) • W (projH4 w)
  have hΨ₂_cont : ContinuousAt Ψ₂ p := hΨ₁_cont.add (ha_cont.smul hW_cont)
  have hΨ₂_p : Ψ₂ p = Ψ₁ p := by simp [Ψ₂, hap]
  have hpF_cont : ∀ μ : Fin 4, ContinuousOn (pderiv4 μ F) U_K := fun μ =>
    (contDiffOn_pderiv4_of_open 0 μ hUK (by simpa using hF)).continuousOn
  let I_μ : Fin 4 → Vec4 → ℝ := fun μ w =>
    ∫ t in (0 : ℝ)..1, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w)
  let G_F : Vec4 → ℝ := fun w => ∑ μ : Fin 4, W (projH4 w) μ * I_μ μ w
  have hseg_mem : ∀ w ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • Ψ₁ w + t • Ψ₂ w ∈ U_K := by
    intro w hw t ht
    exact hUK_conv (hmaps₁ hw) (hmaps₂ hw) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  refine ⟨G_F, fun w hw => ?_, ?_, ?_⟩
  · let γ : ℝ → ℝ := fun t => F ((1 - t) • Ψ₁ w + t • Ψ₂ w)
    have hpt_eq : ∀ t : ℝ, (1 - t) • Ψ₁ w + t • Ψ₂ w = Ψ₁ w + t • ((a w) • W (projH4 w)) := by
      intro t; dsimp [Ψ₂]; module
    have hγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt γ (∑ μ : Fin 4, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
          ((a w) * W (projH4 w) μ)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem := hseg_mem w hw t ht
      have hdF : DifferentiableAt ℝ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) :=
        (hF.contDiffAt (hUK.mem_nhds hmem)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun τ : ℝ => (1 - τ) • Ψ₁ w + τ • Ψ₂ w)
          ((a w) • W (projH4 w)) t := by
        simp_rw [hpt_eq]
        simpa using (hasDerivAt_id t).smul_const ((a w) • W (projH4 w)) |>.const_add (Ψ₁ w)
      have hc := hdF.hasFDerivAt.comp_hasDerivAt t hline
      refine hc.congr_deriv ?_
      have hv_sum : (a w) • W (projH4 w) = ∑ μ : Fin 4, ((a w) * W (projH4 w) μ) • basisVec4 μ := by
        ext ν
        simp [Fin.sum_univ_four, basisVec4_apply]
        fin_cases ν <;> simp
      rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [pderiv4, map_smul, smul_eq_mul, mul_comm]
    have hcont_ig : ContinuousOn
        (fun t : ℝ => ∑ μ : Fin 4, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
          ((a w) * W (projH4 w) μ)) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_finsetSum Finset.univ fun μ _ => ?_
      have hc_seg : Continuous (fun t : ℝ => (1 - t) • Ψ₁ w + t • Ψ₂ w) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact ((hpF_cont μ).comp hc_seg.continuousOn (hseg_mem w hw)).mul continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
      hcont_ig.intervalIntegrable
    have hγ0 : γ 0 = F (Ψ₁ w) := by simp [γ]
    have hγ1 : γ 1 = F (Ψ₂ w) := by simp [γ]
    rw [hγ1, hγ0] at hftc
    rw [← hftc]
    have hsum_int :
        (∫ t in (0 : ℝ)..1, ∑ μ : Fin 4, pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
          ((a w) * W (projH4 w) μ)) =
        ∑ μ : Fin 4, ((a w) * W (projH4 w) μ) * I_μ μ w := by
      have hint_each : ∀ μ ∈ (Finset.univ : Finset (Fin 4)),
          IntervalIntegrable
            (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) * ((a w) * W (projH4 w) μ))
            MeasureTheory.volume (0 : ℝ) 1 := by
        intro μ _
        have hc_seg : Continuous (fun t : ℝ => (1 - t) • Ψ₁ w + t • Ψ₂ w) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hc : ContinuousOn
            (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) * ((a w) * W (projH4 w) μ))
            (Set.uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact ((hpF_cont μ).comp hc_seg.continuousOn (hseg_mem w hw)).mul continuousOn_const
        exact hc.intervalIntegrable
      rw [intervalIntegral.integral_finsetSum hint_each]
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp [I_μ]
      have hfn : (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) *
            ((a w) * W (projH4 w) μ)) =
          fun t : ℝ => ((a w) * W (projH4 w) μ) *
            pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) := by
        ext t; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hsum_int]
    dsimp [G_F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  · refine tendsto_finsetSum Finset.univ fun μ _ => ?_
    have hWμ : ContinuousAt (fun w => W (projH4 w) μ) p :=
      (coordCLM4 μ).continuous.continuousAt.comp hW_cont
    refine ContinuousAt.mul hWμ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε_pos
    set z₀ := Ψ₁ p
    have hz₀_mem : z₀ ∈ U_K := hmaps₁ hp
    have hpF_at : ContinuousAt (pderiv4 μ F) z₀ :=
      (hpF_cont μ).continuousAt (hUK.mem_nhds hz₀_mem)
    rcases Metric.continuousAt_iff.mp hpF_at (ε / 2) (half_pos hε_pos) with ⟨η₁, hη₁_pos, hη₁⟩
    rcases Metric.isOpen_iff.mp hUK z₀ hz₀_mem with ⟨η₂, hη₂_pos, hball_sub⟩
    set η := min η₁ η₂
    have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
    rcases Metric.continuousAt_iff.mp hΨ₁_cont η hη_pos with ⟨δ₁, hδ₁_pos, hδ₁⟩
    rcases Metric.continuousAt_iff.mp hΨ₂_cont η hη_pos with ⟨δ₂, hδ₂_pos, hδ₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw_dist => ?_⟩
    have hd1 : dist (Ψ₁ w) z₀ < η :=
      hδ₁ (lt_of_lt_of_le hw_dist (min_le_left _ _))
    have hd2 : dist (Ψ₂ w) z₀ < η := by
      have h := hδ₂ (lt_of_lt_of_le hw_dist (min_le_right _ _))
      rwa [hΨ₂_p] at h
    have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist ((1 - t) • Ψ₁ w + t • Ψ₂ w) z₀ < η := by
      intro t ht
      rw [dist_eq_norm] at hd1 hd2 ⊢
      have hrw : (1 - t) • Ψ₁ w + t • Ψ₂ w - z₀ =
          (1 - t) • (Ψ₁ w - z₀) + t • (Ψ₂ w - z₀) := by module
      rw [hrw]
      calc ‖(1 - t) • (Ψ₁ w - z₀) + t • (Ψ₂ w - z₀)‖
          ≤ ‖(1 - t) • (Ψ₁ w - z₀)‖ + ‖t • (Ψ₂ w - z₀)‖ := norm_add_le _ _
        _ = (1 - t) * ‖Ψ₁ w - z₀‖ + t * ‖Ψ₂ w - z₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ < (1 - t) * η + t * η := by
            by_cases ht0 : t = 0
            · subst ht0; simpa [dist_eq_norm] using hd1
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have h1 : (1 - t) * ‖Ψ₁ w - z₀‖ ≤ (1 - t) * η :=
                mul_le_mul_of_nonneg_left (le_of_lt hd1) (sub_nonneg.mpr ht.2)
              have h2 : t * ‖Ψ₂ w - z₀‖ < t * η :=
                mul_lt_mul_of_pos_left hd2 ht_pos
              linarith
        _ = η := by ring
    have hI_p : I_μ μ p = pderiv4 μ F z₀ := by
      dsimp only [I_μ]
      have hfn_p : (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ p + t • Ψ₂ p)) =
          fun _ => pderiv4 μ F z₀ := by
        ext t; congr 1
        rw [hΨ₂_p]; change (1 - t) • z₀ + t • z₀ = z₀; module
      rw [hfn_p, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hI_p, Real.dist_eq]
    have hdiff_int : I_μ μ w - pderiv4 μ F z₀ =
        ∫ t in (0 : ℝ)..1, (pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) - pderiv4 μ F z₀) := by
      dsimp [I_μ]
      have hc_seg : Continuous (fun t : ℝ => (1 - t) • Ψ₁ w + t • Ψ₂ w) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hc : ContinuousOn (fun t : ℝ => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w))
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (hpF_cont μ).comp hc_seg.continuousOn fun t ht =>
          hball_sub (lt_of_lt_of_le (hseg_ball t ht) (min_le_right _ _))
      rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hdiff_int]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 2)
      (f := fun t => pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) - pderiv4 μ F z₀)
      (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hd_lt : dist ((1 - t) • Ψ₁ w + t • Ψ₂ w) z₀ < η₁ :=
          lt_of_lt_of_le (hseg_ball t ⟨le_of_lt ht.1, ht.2⟩) (min_le_left _ _)
        exact le_of_lt (by simpa [Real.dist_eq] using hη₁ hd_lt))
    have hbd' : |∫ t in (0 : ℝ)..1,
        (pderiv4 μ F ((1 - t) • Ψ₁ w + t • Ψ₂ w) - pderiv4 μ F z₀)| ≤ ε / 2 := by
      simpa [Real.norm_eq_abs] using hbd
    linarith
  · dsimp [G_F, I_μ]
    rw [hΨ₂_p]
    have hconst : ∀ t : ℝ, (1 - t) • Ψ₁ p + t • Ψ₁ p = Ψ₁ p := fun t => by module
    simp_rw [hconst]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring

lemma contDiffOn_pullbackSym2_4_nat (r : ℕ) {S U_K : Set Vec4} (hS : IsOpen S)
    {Φ : Vec4 → Vec4} {g_K : Sym2Field4}
    (hΦ : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Φ S)
    (hmaps : MapsTo Φ S U_K)
    (hgK : ∀ α β : Fin 4, ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => g_K z α β) U_K)
    (i j : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun w => pullbackSym2_4 Φ g_K w i j) S := by
  have hle : ((r : ℕ∞) : WithTop ℕ∞) ≤ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hfn : (fun w => pullbackSym2_4 Φ g_K w i j) =
      fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ w) α β * pderiv4 i (fun z => Φ z α) w * pderiv4 j (fun z => Φ z β) w := by
    ext w; exact pullbackSym2_4_apply Φ g_K w i j
  rw [hfn]
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
  have hg := (hgK α β).comp (hΦ.of_le hle) hmaps
  have hpi := contDiffOn_pderiv4_of_open r i hS ((coordCLM4 α).contDiff.comp_contDiffOn hΦ)
  have hpj := contDiffOn_pderiv4_of_open r j hS ((coordCLM4 β).contDiff.comp_contDiffOn hΦ)
  exact (hg.mul hpi).mul hpj

/-- Partial derivatives of `z ↦ (c * (z 0)^m) * W (projH4 z) α` on `cylH4 v_lo v_hi` (`m ≥ 1`). -/
lemma pderiv4_u_pow_mul_projH4 {v_lo v_hi c : ℝ} {m : ℕ} (_hm : 1 ≤ m)
    {W : Vec4 → Vec4} (hW : ContDiffOn ℝ 1 W (cylH4 v_lo v_hi))
    {w : Vec4} (hw : w ∈ cylH4 v_lo v_hi) (α : Fin 4) :
    pderiv4 0 (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w =
      ((m : ℝ) * c * (w 0) ^ (m - 1)) * W (projH4 w) α ∧
    ∀ j : Fin 4, j ≠ 0 →
      pderiv4 j (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w =
        (c * (w 0) ^ m) * pderiv4 j (fun u => W u α) (projH4 w) := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hd_u : DifferentiableAt ℝ (fun z : Vec4 => c * (z 0) ^ m) w :=
    differentiableAt_const c |>.mul ((differentiableAt_coord4 0 w).pow m)
  have hd_Wα : DifferentiableAt ℝ (fun u => W u α) (projH4 w) :=
    ((coordCLM4 α).contDiff.comp_contDiffOn hW |>.contDiffAt
      (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
  have hd_Wp : DifferentiableAt ℝ (fun z => W (projH4 z) α) w :=
    hd_Wα.comp w projH4CLM.differentiableAt
  refine ⟨?_, fun j hj => ?_⟩
  · rw [pderiv4_mul hd_u hd_Wp 0, pderiv4_comp_projH4_zero (fun u => W u α) w, mul_zero, add_zero]
    have hpu : pderiv4 0 (fun z : Vec4 => c * (z 0) ^ m) w = (m : ℝ) * c * (w 0) ^ (m - 1) := by
      refine pderiv4_eq_of_hasDerivAt hd_u ?_
      have hfn : (fun t : ℝ => c * ((w + t • basisVec4 0) 0) ^ m) =
          fun t : ℝ => c * (w 0 + t) ^ m := by
        ext t; simp [basisVec4_apply]
      rw [hfn]
      have h1 : HasDerivAt (fun t : ℝ => c * (w 0 + id t) ^ m)
          (c * ((m : ℝ) * (w 0 + id (0 : ℝ)) ^ (m - 1) * 1)) 0 :=
        HasDerivAt.const_mul c (HasDerivAt.pow (f := fun t : ℝ => w 0 + id t)
          ((hasDerivAt_id (0 : ℝ)).const_add (w 0)) m)
      exact h1.congr_deriv (by dsimp only [id]; ring)
    rw [hpu]
  · rw [pderiv4_mul hd_u hd_Wp j, pderiv4_comp_projH4_ne_zero hd_Wα hj]
    have hpu_j : pderiv4 j (fun z : Vec4 => c * (z 0) ^ m) w = 0 := by
      refine pderiv4_eq_of_hasDerivAt hd_u ?_
      have hfn : (fun t : ℝ => c * ((w + t • basisVec4 j) 0) ^ m) =
          fun _ : ℝ => c * (w 0) ^ m := by
        ext t
        have hj0 : (basisVec4 j : Vec4) 0 = 0 := by
          fin_cases j <;> (try contradiction) <;> simp [basisVec4_apply]
        simp [hj0]
      rw [hfn]
      exact hasDerivAt_const (0 : ℝ) (c * (w 0) ^ m)
    rw [hpu_j, zero_mul, zero_add]

/-- Degree-1 pullback evaluation and `∂₀ h_{11} = 0` identity along `{u = 0}` for
`Φ_deg1 w = Φ₀ (projH4 w) + (w 0) • nullSlicePhi1 g_K Φ₀ Ω₀ (projH4 w)`. -/
lemma pullback_deg1_on_H {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hUK : IsOpen U_K)
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hgK_det : ∀ z ∈ U_K, (g_K z).det ≠ 0)
    (hΦ₀_proj : ∀ u : Vec4, Φ₀ (projH4 u) = Φ₀ u)
    (hΦ₀_cd : ContDiffOn ℝ 3 Φ₀ (cylH4 v_lo v_hi))
    (hΦ₀_maps : MapsTo Φ₀ (cylH4 v_lo v_hi) U_K)
    (hV11 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 1 u) = 0)
    (hV12 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 2 u) = 0)
    (hV13 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 3 u) = 0)
    (hdet0 : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u) *
        slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u) -
      (slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u)) ^ 2 ≠ 0)
    (hcr : ∀ u ∈ cylH4 v_lo v_hi,
      slicePair4 g_K Φ₀ u (basisVec4 1) (sliceTangentVec4 Φ₀ 1 u) ≠ 0)
    (hacc : ∀ p ∈ cylH4 v_lo v_hi, p 0 = 0 →
      covAccel1Vec4 g_K Φ₀ p = κ • sliceTangentVec4 Φ₀ 1 p)
    {p : Vec4} (hp : p ∈ cylH4 v_lo v_hi) (hp0 : p 0 = 0) :
    let Ω₀ : Vec4 → ℝ := fun u => Real.exp ((1 / 2 : ℝ) * κ * (u 1 - v₀))
    let Φ₁ : Vec4 → Vec4 := nullSlicePhi1 g_K Φ₀ Ω₀
    let Φ_deg1 : Vec4 → Vec4 := fun w => Φ₀ (projH4 w) + (w 0) • Φ₁ (projH4 w)
    (∀ α : Fin 4, pderiv4 0 (fun w => Φ_deg1 w α) p = Φ₁ p α) ∧
    (∀ (j : Fin 4), j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ_deg1 w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    pullbackSym2_4 Φ_deg1 g_K p =
      doubleNullMetric4 Ω₀ (fun _ => 0) (fun _ => 0)
        (fun u => slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 2 u))
        (fun u => slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 2 u) (sliceTangentVec4 Φ₀ 3 u))
        (fun u => slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 3 u) (sliceTangentVec4 Φ₀ 3 u)) p ∧
    pderiv4 0 (fun w => pullbackSym2_4 Φ_deg1 g_K w 1 1) p = 0 := by
  intro Ω₀ Φ₁ Φ_deg1
  have hopen := isOpen_cylH4 v_lo v_hi
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hΩ_ne : ∀ u : Vec4, Ω₀ u ≠ 0 := fun u => (Real.exp_pos _).ne'
  have hΩ_proj : ∀ u : Vec4, Ω₀ (projH4 u) = Ω₀ u := fun u => by simp [Ω₀]
  have hΩ_cd2 : ContDiffOn ℝ 2 Ω₀ (cylH4 v_lo v_hi) :=
    Real.contDiff_exp.contDiffOn.comp
      ((contDiffOn_const.mul ((contDiffOn_coord4 1 _).sub contDiffOn_const))) (mapsTo_univ _ _)
  -- `Φ₁` is `C^2` on `cylH4 v_lo v_hi`:
  have hcd_p2 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ 2 g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 2 (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hcd_p1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec4 → F},
      ContDiffOn ℝ 1 g (cylH4 v_lo v_hi) →
      ContDiffOn ℝ 1 (fun z => g (projH4 z)) (cylH4 v_lo v_hi) := fun hg =>
    hg.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hV_cd2 : ∀ i : Fin 4, ContDiffOn ℝ 2 (sliceTangentVec4 Φ₀ i) (cylH4 v_lo v_hi) :=
    fun i => contDiffOn_sliceTangentVec4 (r := 2) (by simpa using hΦ₀_cd) i
  have hΦ₀_cd2 : ContDiffOn ℝ 2 Φ₀ (cylH4 v_lo v_hi) := hΦ₀_cd.of_le (by norm_num)
  have hΦ₀p_cd2 : ContDiffOn ℝ 2 (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) :=
    hcd_p2 hΦ₀_cd2
  have hΦ₀p_maps : MapsTo (fun w => Φ₀ (projH4 w)) (cylH4 v_lo v_hi) U_K := fun w hw => by
    dsimp only; rw [hΦ₀_proj]; exact hΦ₀_maps hw
  have hΦ₁_cd2 : ContDiffOn ℝ 2 Φ₁ (cylH4 v_lo v_hi) := by
    have hsp_cd : ∀ {A B : Vec4 → Vec4},
        ContDiffOn ℝ 2 A (cylH4 v_lo v_hi) → ContDiffOn ℝ 2 B (cylH4 v_lo v_hi) →
        ContDiffOn ℝ 2 (fun w => slicePair4 g_K Φ₀ (projH4 w) (A (projH4 w)) (B (projH4 w)))
          (cylH4 v_lo v_hi) := fun hA hB => by
      have hc := contDiffOn_slicePair4 hgK_cd hΦ₀p_cd2 hΦ₀p_maps (hcd_p2 hA) (hcd_p2 hB)
      exact hc.congr fun w _ => by simp [slicePair4_projH4]
    have hg22_cd := hsp_cd (hV_cd2 2) (hV_cd2 2)
    have hg23_cd := hsp_cd (hV_cd2 2) (hV_cd2 3)
    have hg33_cd := hsp_cd (hV_cd2 3) (hV_cd2 3)
    have hΔ_cd : ContDiffOn ℝ 2
        (fun w => slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
          slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
          (slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)
        (cylH4 v_lo v_hi) := (hg22_cd.mul hg33_cd).sub (hg23_cd.pow 2)
    have hΔ_ne : ∀ w ∈ cylH4 v_lo v_hi,
        slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
          slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 3 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
          (slicePair4 g_K Φ₀ (projH4 w)
            (sliceTangentVec4 Φ₀ 2 (projH4 w)) (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2 ≠ 0 :=
      fun w hw => hdet0 (projH4 w) (projH4_mem_cylH4.mpr hw)
    have her2_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd2 2)
    have her3_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd2 3)
    have hcr_cd := hsp_cd (contDiffOn_const (c := basisVec4 1)) (hV_cd2 1)
    have hc2_cd := ((hg33_cd.mul her2_cd).sub (hg23_cd.mul her3_cd)).div hΔ_cd hΔ_ne
    have hc3_cd := ((hg23_cd.neg.mul her2_cd).add (hg22_cd.mul her3_cd)).div hΔ_cd hΔ_ne
    have herp_cd := ((contDiffOn_const (c := basisVec4 1)).sub
      (hc2_cd.smul (hcd_p2 (hV_cd2 2)))).sub (hc3_cd.smul (hcd_p2 (hV_cd2 3)))
    have hΩp_cd := hcd_p2 hΩ_cd2
    have hEt_cd := (((contDiffOn_const (c := (-2 : ℝ))).mul (hΩp_cd.pow 2)).div hcr_cd
      (fun w hw => hcr (projH4 w) (projH4_mem_cylH4.mpr hw))).smul herp_cd
    have hEt_pair : ContDiffOn ℝ 2
        (fun w => slicePair4 g_K Φ₀ (projH4 w) (
          (((-2 * (Ω₀ (projH4 w)) ^ 2) /
            slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 1 (projH4 w))) •
            (basisVec4 1 -
              ((slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) -
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 2 (projH4 w) -
              ((-slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) +
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 3 (projH4 w))))
          (((-2 * (Ω₀ (projH4 w)) ^ 2) /
            slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 1 (projH4 w))) •
            (basisVec4 1 -
              ((slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) -
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 2 (projH4 w) -
              ((-slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 2 (projH4 w)) +
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (basisVec4 1) (sliceTangentVec4 Φ₀ 3 (projH4 w))) /
               (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 2 (projH4 w)) *
                slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 3 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w)) -
                (slicePair4 g_K Φ₀ (projH4 w) (sliceTangentVec4 Φ₀ 2 (projH4 w))
                  (sliceTangentVec4 Φ₀ 3 (projH4 w))) ^ 2)) •
                sliceTangentVec4 Φ₀ 3 (projH4 w))))
        (cylH4 v_lo v_hi) :=
      (contDiffOn_slicePair4 hgK_cd hΦ₀p_cd2 hΦ₀p_maps hEt_cd hEt_cd).congr
        fun w _ => by simp [slicePair4_projH4]
    exact hEt_cd.add ((hEt_pair.div (contDiffOn_const.mul (hΩp_cd.pow 2))
      (fun w _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hΩ_ne _)))).smul (hcd_p2 (hV_cd2 1)))
  have hΦ₁_cd1 : ContDiffOn ℝ 1 Φ₁ (cylH4 v_lo v_hi) := hΦ₁_cd2.of_le (by norm_num)
  have hd_Φ₀_α : ∀ w ∈ cylH4 v_lo v_hi, ∀ α : Fin 4,
      DifferentiableAt ℝ (fun u => Φ₀ u α) (projH4 w) := fun w hw α =>
    ((coordCLM4 α).contDiff.comp_contDiffOn (hΦ₀_cd.of_le (by norm_num)) |>.contDiffAt
      (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero
  -- Partial derivatives of `Φ_deg1` at any `w ∈ cylH4`:
  have hp_deg1_0 : ∀ w ∈ cylH4 v_lo v_hi, ∀ α : Fin 4,
      pderiv4 0 (fun z => Φ_deg1 z α) w = Φ₁ (projH4 w) α := by
    intro w hw α
    have hd1 : DifferentiableAt ℝ (fun z => Φ₀ (projH4 z) α) w :=
      (hd_Φ₀_α w hw α).comp w projH4CLM.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun z => (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α) w :=
      (differentiableAt_const (1 : ℝ) |>.mul ((differentiableAt_coord4 0 w).pow 1)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hΦ₁_cd1 |>.contDiffAt
          (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Φ_deg1 z α) =
        fun z => Φ₀ (projH4 z) α + (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α := by
      ext z; simp [Φ_deg1]
    rw [hfn, pderiv4_add hd1 hd2 0, pderiv4_comp_projH4_zero (fun u => Φ₀ u α) w,
      (pderiv4_u_pow_mul_projH4 le_rfl hΦ₁_cd1 hw α).1]
    simp
  have hp_deg1_j : ∀ w ∈ cylH4 v_lo v_hi, ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun z => Φ_deg1 z α) w =
        sliceTangentVec4 Φ₀ j w α + (w 0) * pderiv4 j (fun u => Φ₁ u α) (projH4 w) := by
    intro w hw j hj α
    have hd1 : DifferentiableAt ℝ (fun z => Φ₀ (projH4 z) α) w :=
      (hd_Φ₀_α w hw α).comp w projH4CLM.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun z => (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α) w :=
      (differentiableAt_const (1 : ℝ) |>.mul ((differentiableAt_coord4 0 w).pow 1)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hΦ₁_cd1 |>.contDiffAt
          (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Φ_deg1 z α) =
        fun z => Φ₀ (projH4 z) α + (1 * (z 0) ^ 1) * Φ₁ (projH4 z) α := by
      ext z; simp [Φ_deg1]
    rw [hfn, pderiv4_add hd1 hd2 j, pderiv4_comp_projH4_ne_zero (hd_Φ₀_α w hw α) hj,
      (pderiv4_u_pow_mul_projH4 le_rfl hΦ₁_cd1 hw α).2 j hj]
    simp [sliceTangentVec4]
  have hp0_at : ∀ α : Fin 4, pderiv4 0 (fun w => Φ_deg1 w α) p = Φ₁ p α := fun α => by
    rw [hp_deg1_0 p hp α, hpp]
  have hpj_at : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Φ_deg1 w α) p = sliceTangentVec4 Φ₀ j p α := fun j hj α => by
    rw [hp_deg1_j p hp j hj α, hp0, zero_mul, add_zero]
  have hΦ_deg1_p : Φ_deg1 p = Φ₀ p := by simp [Φ_deg1, hp0, hpp]
  refine ⟨hp0_at, hpj_at, ?_, ?_⟩
  · obtain ⟨h00, h01, h02, h03⟩ := nullSlicePhi1_pairings
      (by rw [hpp]; exact hgK_symm _ (hΦ₀_maps hp)) (hΩ_ne _)
      (hV11 p hp) (hV12 p hp) (hV13 p hp) (hdet0 p hp) (hcr p hp)
    have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by rw [hpp]; exact hgK_symm _ (hΦ₀_maps hp)
    ext i j
    rw [pullbackSym2_4_apply, hΦ_deg1_p]
    have hpair_eq : ∀ (A B : Vec4),
        (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * A α * B β) = slicePair4 g_K Φ₀ p A B := by
      intro A B; simp [slicePair4, bilinForm4, hpp]
    fin_cases i <;> fin_cases j <;>
      dsimp only [doubleNullMetric4] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        hp0_at, hpj_at 1 (by decide), hpj_at 2 (by decide), hpj_at 3 (by decide),
        hpair_eq, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_zero]
    · exact h00
    · simpa [hΩ_proj] using h01
    · exact h02
    · exact h03
    · simpa [hΩ_proj] using (slicePair4_symm hsym_p _ _).trans h01
    · exact hV11 p hp
    · exact hV12 p hp
    · exact hV13 p hp
    · exact (slicePair4_symm hsym_p _ _).trans h02
    · exact (slicePair4_symm hsym_p _ _).trans (hV12 p hp)
    · exact (slicePair4_symm hsym_p _ _).trans h03
    · exact (slicePair4_symm hsym_p _ _).trans (hV13 p hp)
    · exact slicePair4_symm hsym_p _ _
  · -- Compute `pderiv4 0 (fun w => pullbackSym2_4 Φ_deg1 g_K w 1 1) p`:
    have hΦ_deg1_cd1 : ContDiffOn ℝ 1 Φ_deg1 (cylH4 v_lo v_hi) :=
      (hΦ₀p_cd2.of_le (by norm_num)).add ((contDiffOn_coord4 0 _).smul (hcd_p1 hΦ₁_cd1))
    have hd_Φd1 : DifferentiableAt ℝ Φ_deg1 p :=
      (hΦ_deg1_cd1.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hev11 : (fun w => pullbackSym2_4 Φ_deg1 g_K w 1 1) =ᶠ[𝓝 p]
        fun w => ∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ_deg1 w) α β *
            (sliceTangentVec4 Φ₀ 1 (projH4 w) α +
              (w 0) * pderiv4 1 (fun u => Φ₁ u α) (projH4 w)) *
            (sliceTangentVec4 Φ₀ 1 (projH4 w) β +
              (w 0) * pderiv4 1 (fun u => Φ₁ u β) (projH4 w)) := by
      filter_upwards [hopen.mem_nhds hp] with w hw
      rw [pullbackSym2_4_apply]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hp_deg1_j w hw 1 (by decide) α, hp_deg1_j w hw 1 (by decide) β]
      simp [sliceTangentVec4_projH4]
    rw [pderiv4_eq_of_eventuallyEq hev11 0]
    have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun w => g_K (Φ_deg1 w) α β) p := fun α β =>
      (((hgK_cd α β).of_le (by norm_num)).contDiffAt
        (hUK.mem_nhds (by rw [hΦ_deg1_p]; exact hΦ₀_maps hp))).differentiableAt one_ne_zero |>.comp
        p hd_Φd1
    have hp_g : ∀ α β : Fin 4,
        pderiv4 0 (fun w => g_K (Φ_deg1 w) α β) p =
          ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ := fun α β => by
      have hd_gK : DifferentiableAt ℝ (fun z => g_K z α β) (Φ_deg1 p) :=
        (((hgK_cd α β).of_le (by norm_num)).contDiffAt
          (hUK.mem_nhds (by rw [hΦ_deg1_p]; exact hΦ₀_maps hp))).differentiableAt one_ne_zero
      rw [pderiv4_comp_vec4 hd_gK hd_Φd1 0, hΦ_deg1_p]
      refine Finset.sum_congr rfl fun μ _ => by dsimp only [jacobianMat4]; rw [hp0_at μ, mul_comm]
    let B_fn : Fin 4 → Vec4 → ℝ := fun α w =>
      sliceTangentVec4 Φ₀ 1 (projH4 w) α + (w 0) * pderiv4 1 (fun u => Φ₁ u α) (projH4 w)
    have hd_B : ∀ α : Fin 4, DifferentiableAt ℝ (B_fn α) p := fun α => by
      have h1 : DifferentiableAt ℝ (fun w => sliceTangentVec4 Φ₀ 1 (projH4 w) α) p :=
        (((coordCLM4 α).contDiff.comp_contDiffOn ((hV_cd2 1).of_le (by norm_num)) |>.contDiffAt
          (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt one_ne_zero).comp
          p projH4CLM.differentiableAt
      have hΦ₁α_cd2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun x => Φ₁ x α)
          (cylH4 v_lo v_hi) :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΦ₁_cd2)
      have hpΦ₁_cd1 : ContDiffOn ℝ 1 (fun u => pderiv4 1 (fun x => Φ₁ x α) u)
          (cylH4 v_lo v_hi) :=
        contDiffOn_pderiv4_of_open 1 1 hopen hΦ₁α_cd2
      have h2 : DifferentiableAt ℝ (fun w => pderiv4 1 (fun u => Φ₁ u α) (projH4 w)) p :=
        ((hpΦ₁_cd1.contDiffAt (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt
          one_ne_zero).comp p projH4CLM.differentiableAt
      exact h1.add ((differentiableAt_coord4 0 p).mul h2)
    have hp_B : ∀ α : Fin 4, pderiv4 0 (B_fn α) p = pderiv4 1 (fun u => Φ₁ u α) p := fun α => by
      dsimp [B_fn]
      have h1 : DifferentiableAt ℝ (fun w => sliceTangentVec4 Φ₀ 1 (projH4 w) α) p :=
        (((coordCLM4 α).contDiff.comp_contDiffOn ((hV_cd2 1).of_le (by norm_num)) |>.contDiffAt
          (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt one_ne_zero).comp
          p projH4CLM.differentiableAt
      have hΦ₁α_cd2 : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun x => Φ₁ x α)
          (cylH4 v_lo v_hi) :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΦ₁_cd2)
      have hpΦ₁_cd1 : ContDiffOn ℝ 1 (fun u => pderiv4 1 (fun x => Φ₁ x α) u)
          (cylH4 v_lo v_hi) :=
        contDiffOn_pderiv4_of_open 1 1 hopen hΦ₁α_cd2
      have h2 : DifferentiableAt ℝ (fun w => pderiv4 1 (fun u => Φ₁ u α) (projH4 w)) p :=
        ((hpΦ₁_cd1.contDiffAt (hopen.mem_nhds (by rw [hpp]; exact hp))).differentiableAt
          one_ne_zero).comp p projH4CLM.differentiableAt
      rw [pderiv4_add (f₁ := fun w => sliceTangentVec4 Φ₀ 1 (projH4 w) α)
          (f₂ := fun w => (w 0) * pderiv4 1 (fun u => Φ₁ u α) (projH4 w))
          h1 ((differentiableAt_coord4 0 p).mul h2) 0,
        pderiv4_comp_projH4_zero (fun u => sliceTangentVec4 Φ₀ 1 u α) p, zero_add,
        pderiv4_mul (f₁ := fun w : Vec4 => w 0)
          (f₂ := fun w => pderiv4 1 (fun u => Φ₁ u α) (projH4 w))
          (differentiableAt_coord4 0 p) h2 0,
        pderiv4_comp_projH4_zero (fun u => pderiv4 1 (fun x => Φ₁ x α) u) p]
      rw [pderiv4_coord 0 0 p]
      simp [hp0, hpp]
    have hB_p : ∀ α : Fin 4, B_fn α p = sliceTangentVec4 Φ₀ 1 p α := fun α => by
      simp [B_fn, hp0, hpp]
    change pderiv4 0 (fun w => ∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w) p = 0
    rw [pderiv4_sum Finset.univ
      (f := fun α w => ∑ β : Fin 4, g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w)
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_g α β).mul (hd_B α)).mul (hd_B β)) 0]
    trans (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
          sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β) +
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * pderiv4 1 (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ 1 p β)
    · have hsym_Φp : (g_K (Φ₀ p)).IsSymm := hgK_symm _ (hΦ₀_maps hp)
      have hswap_B : (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => Φ₁ u β) p) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * pderiv4 1 (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ 1 p β := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        have hs : g_K (Φ₀ p) β α = g_K (Φ₀ p) α β := hsym_Φp.apply α β
        rw [hs]; ring
      have heach : ∀ α : Fin 4,
          pderiv4 0 (fun w => ∑ β : Fin 4, g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w) p =
          ∑ β : Fin 4,
            ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ) *
              sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β +
             g_K (Φ₀ p) α β * pderiv4 1 (fun u => Φ₁ u α) p * sliceTangentVec4 Φ₀ 1 p β +
             g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => Φ₁ u β) p) := by
        intro α
        rw [pderiv4_sum Finset.univ
          (f := fun β w => g_K (Φ_deg1 w) α β * B_fn α w * B_fn β w)
          (fun β _ => ((hd_g α β).mul (hd_B α)).mul (hd_B β)) 0]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [pderiv4_mul (f₁ := fun w => g_K (Φ_deg1 w) α β * B_fn α w) (f₂ := B_fn β)
            ((hd_g α β).mul (hd_B α)) (hd_B β) 0,
          pderiv4_mul (f₁ := fun w => g_K (Φ_deg1 w) α β) (f₂ := B_fn α)
            (hd_g α β) (hd_B α) 0, hp_g α β, hp_B α, hp_B β,
          hB_p α, hB_p β, hΦ_deg1_p]
        ring
      simp_rw [heach]
      simp only [Finset.sum_add_distrib]
      have hre2 : (∑ α : Fin 4, ∑ β : Fin 4,
            (∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ) *
              sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β) =
          ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
              sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β := by
        simp only [Finset.sum_mul]
        trans ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * Φ₁ p μ *
            sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hre2, hswap_B]; ring
    · rw [covAccel1_pairing_identity4 hUK
        (fun α β => (hgK_cd α β).of_le (by norm_num)) hgK_symm hgK_det hΦ₀_proj
        (hΦ₀_cd.of_le (by norm_num)) hΦ₀_maps hΦ₁_cd1 hp hp0 (hacc p hp hp0)]
      let f_Φ₁ : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (Φ₁ u) (sliceTangentVec4 Φ₀ 1 u)
      have hev_f : f_Φ₁ =ᶠ[𝓝 p] fun u => -2 * Real.exp (κ * (u 1 - v₀)) := by
        filter_upwards [hopen.mem_nhds hp] with u hu
        have h01 := (nullSlicePhi1_pairings
          (hgK_symm _ (hΦ₀_maps (projH4_mem_cylH4.mpr hu))) (hΩ_ne _)
          (hV11 u hu) (hV12 u hu) (hV13 u hu) (hdet0 u hu) (hcr u hu)).2.1
        dsimp [f_Φ₁, Φ₁, Ω₀] at h01 ⊢
        rw [h01, projH4_one, ← Real.exp_nat_mul]
        congr 1; congr 1; push_cast; ring
      have hf_p : f_Φ₁ p = -2 * Real.exp (κ * (p 1 - v₀)) := hev_f.eq_of_nhds
      have hpf : pderiv4 1 f_Φ₁ p = κ * (-2 * Real.exp (κ * (p 1 - v₀))) := by
        rw [pderiv4_eq_of_eventuallyEq hev_f 1]
        have hd : DifferentiableAt ℝ (fun u : Vec4 => -2 * Real.exp (κ * (u 1 - v₀))) p :=
          differentiableAt_const (-2 : ℝ) |>.mul
            (Real.differentiable_exp.differentiableAt.comp p
              (differentiableAt_const κ |>.mul
                ((differentiableAt_coord4 1 p).sub (differentiableAt_const v₀))))
        refine pderiv4_eq_of_hasDerivAt hd ?_
        have hfn : (fun t : ℝ => -2 * Real.exp (κ * ((p + t • basisVec4 1) 1 - v₀))) =
            fun t : ℝ => -2 * Real.exp (κ * (p 1 - v₀ + t)) := by
          ext t; congr 1; congr 1
          have hb1 : (p + t • basisVec4 1) 1 = p 1 + t := by simp [basisVec4_apply]
          rw [hb1]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => -2 * Real.exp (κ * (p 1 - v₀ + id t)))
            (-2 * (Real.exp (κ * (p 1 - v₀ + id (0 : ℝ))) * (κ * 1))) 0 :=
          HasDerivAt.const_mul (-2 : ℝ)
            (HasDerivAt.exp (((hasDerivAt_id (0 : ℝ)).const_add (p 1 - v₀)).const_mul κ))
        exact h1.congr_deriv (by dsimp only [id]; rw [add_zero]; ring)
      change 2 * (pderiv4 1 f_Φ₁ p - κ * f_Φ₁ p) = 0
      rw [hpf, hf_p]; ring

/-- Unified `u^m` (`m ≥ 2`) cofactor factorization of
`pullbackSym2_4 (Ψ₁ + (c * u^m) • W ∘ projH4) g_K - pullbackSym2_4 Ψ₁ g_K` on any open subset
`S ⊆ cylH4 v_lo v_hi` mapped into convex open `U_K`. -/
lemma pullback_add_u_pow_cofactors {v_lo v_hi c : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {S U_K : Set Vec4} (hS : IsOpen S) (hS_sub : S ⊆ cylH4 v_lo v_hi)
    (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {g_K : Sym2Field4} {Φ₀ Φ₁_vec Ψ₁ W : Vec4 → Vec4}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hΨ₁_cd : ContDiffOn ℝ 2 Ψ₁ S)
    (hW_cd : ContDiffOn ℝ 2 W (cylH4 v_lo v_hi))
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + (c * (w 0) ^ m) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hΨ₁_p : Ψ₁ p = Φ₀ p)
    (hpΨ₁_0 : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₁ w α) p = Φ₁_vec p α)
    (hpΨ₁_j : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₁ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + (c * (w 0) ^ m) • W (projH4 w)
    Ψ₂ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      ∃ Q : Vec4 → ℝ, ContinuousAt Q p ∧
        (∀ w ∈ S,
          pullbackSym2_4 Ψ₂ g_K w i j - pullbackSym2_4 Ψ₁ g_K w i j = (c * (w 0) ^ m) * Q w) ∧
        Q p =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) +
          (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => W u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => W u β) p))) ∧
    (∀ j : Fin 4, j ≠ 0 →
      ∃ R : Vec4 → ℝ, ContinuousAt R p ∧
        (∀ w ∈ S,
          pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
            ((m : ℝ) * c * (w 0) ^ (m - 1)) * R w) ∧
        R p = slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p)) ∧
    (∃ R₀ : Vec4 → ℝ, ContinuousAt R₀ p ∧
      (∀ w ∈ S,
        pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
          ((m : ℝ) * c * (w 0) ^ (m - 1)) * R₀ w) ∧
      R₀ p = 2 * slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p)) := by
  intro Ψ₂
  have hpp : projH4 p = p := projH4_eq_self hp0
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  have hm_ne : m ≠ 0 := by omega
  have hm1_ne : m - 1 ≠ 0 := by omega
  have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hW_cd1 : ContDiffOn ℝ 1 W (cylH4 v_lo v_hi) := hW_cd.of_le (by norm_num)
  have hΨ₁_cd1 : ContDiffOn ℝ 1 Ψ₁ S := hΨ₁_cd.of_le (by norm_num)
  have hp_cyl : p ∈ cylH4 v_lo v_hi := hS_sub hp
  have hΨ₂_p : Ψ₂ p = Φ₀ p := by
    simp [Ψ₂, hp0, zero_pow hm_ne, hΨ₁_p]
  -- Derivatives of `Ψ₂` on `S`:
  have hpΨ₂_0_on : ∀ w ∈ S, ∀ α : Fin 4,
      pderiv4 0 (fun z => Ψ₂ z α) w =
        pderiv4 0 (fun z => Ψ₁ z α) w + ((m : ℝ) * c * (w 0) ^ (m - 1)) * W (projH4 w) α := by
    intro w hw α
    have hd1 : DifferentiableAt ℝ (fun z => Ψ₁ z α) w :=
      ((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd1 |>.contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w :=
      (differentiableAt_const c |>.mul ((differentiableAt_coord4 0 w).pow m)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hW_cd1 |>.contDiffAt
          ((isOpen_cylH4 v_lo v_hi).mem_nhds
            (projH4_mem_cylH4.mpr (hS_sub hw)))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Ψ₂ z α) =
        fun z => Ψ₁ z α + (c * (z 0) ^ m) * W (projH4 z) α := by
      ext z; simp [Ψ₂]
    rw [hfn, pderiv4_add hd1 hd2 0, (pderiv4_u_pow_mul_projH4 hm1 hW_cd1 (hS_sub hw) α).1]
  have hpΨ₂_j_on : ∀ w ∈ S, ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun z => Ψ₂ z α) w =
        pderiv4 j (fun z => Ψ₁ z α) w + (c * (w 0) ^ m) * pderiv4 j (fun u => W u α) (projH4 w) := by
    intro w hw j hj α
    have hd1 : DifferentiableAt ℝ (fun z => Ψ₁ z α) w :=
      ((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd1 |>.contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun z => (c * (z 0) ^ m) * W (projH4 z) α) w :=
      (differentiableAt_const c |>.mul ((differentiableAt_coord4 0 w).pow m)).mul
        (((coordCLM4 α).contDiff.comp_contDiffOn hW_cd1 |>.contDiffAt
          ((isOpen_cylH4 v_lo v_hi).mem_nhds
            (projH4_mem_cylH4.mpr (hS_sub hw)))).differentiableAt one_ne_zero |>.comp w
          projH4CLM.differentiableAt)
    have hfn : (fun z => Ψ₂ z α) =
        fun z => Ψ₁ z α + (c * (z 0) ^ m) * W (projH4 z) α := by
      ext z; simp [Ψ₂]
    rw [hfn, pderiv4_add hd1 hd2 j, (pderiv4_u_pow_mul_projH4 hm1 hW_cd1 (hS_sub hw) α).2 j hj]
  have hpΨ₂_0_p : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α := fun α => by
    rw [hpΨ₂_0_on p hp α, hp0, zero_pow hm1_ne, mul_zero, zero_mul, add_zero, hpΨ₁_0 α]
  have hpΨ₂_j_p : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α := fun j hj α => by
    rw [hpΨ₂_j_on p hp j hj α, hp0, zero_pow hm_ne, mul_zero, zero_mul, add_zero, hpΨ₁_j j hj α]
  -- Segment FTC factorization for each `(α, β)` metric entry:
  have hΨ₁_cont : ContinuousAt Ψ₁ p := hΨ₁_cd1.continuousOn.continuousAt (hS.mem_nhds hp)
  have ha_cont : ContinuousAt (fun w : Vec4 => c * (w 0) ^ m) p :=
    continuousAt_const.mul ((coordCLM4 0).continuous.continuousAt.pow m)
  have hW_cont : ContinuousAt (fun w => W (projH4 w)) p :=
    (hW_cd1.continuousOn.continuousAt
      ((isOpen_cylH4 v_lo v_hi).mem_nhds (by rw [hpp]; exact hp_cyl))).comp
      projH4CLM.continuous.continuousAt
  have hap : c * (p 0) ^ m = 0 := by rw [hp0, zero_pow hm_ne, mul_zero]
  have hG_ex : ∀ α β : Fin 4, ∃ G : Vec4 → ℝ,
      (∀ w ∈ S, g_K (Ψ₂ w) α β - g_K (Ψ₁ w) α β = (c * (w 0) ^ m) * G w) ∧
      ContinuousAt G p ∧
      G p = ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ := by
    intro α β
    obtain ⟨G, hG_eq, hG_cont, hG_p⟩ := segment_ftc_factor4 hUK hUK_conv (hgK_cd α β)
      hmaps₁ hmaps₂ hp hap hΨ₁_cont ha_cont hW_cont
    refine ⟨G, hG_eq, hG_cont, ?_⟩
    rw [hG_p, hΨ₁_p, hpp]
  choose G_mat hG_eq hG_cont hG_p using hG_ex
  have hA2 : ∀ w ∈ S, ∀ α β : Fin 4,
      g_K (Ψ₂ w) α β = g_K (Ψ₁ w) α β + (c * (w 0) ^ m) * G_mat α β w := fun w hw α β => by
    linarith [hG_eq α β w hw]
  -- Continuity of `g_K (Ψ₁ ·) α β`, `pderiv4 k (Ψ₁ · α)`, and `pderiv4 j (W · α) (projH4 ·)` at `p`:
  have hgΨ₁_cont : ∀ α β : Fin 4, ContinuousAt (fun w => g_K (Ψ₁ w) α β) p := fun α β =>
    ((hgK_cd α β).continuousOn.continuousAt (hUK.mem_nhds (hmaps₁ hp))).comp hΨ₁_cont
  have hpΨ₁_cont : ∀ (k α : Fin 4), ContinuousAt (fun w => pderiv4 k (fun z => Ψ₁ z α) w) p :=
    fun k α => by
      have hcd : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun z => Ψ₁ z α) S :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hΨ₁_cd)
      exact (contDiffOn_pderiv4_of_open 1 k hS hcd).continuousOn.continuousAt (hS.mem_nhds hp)
  have hpW_cont : ∀ (j α : Fin 4), ContinuousAt (fun w => pderiv4 j (fun u => W u α) (projH4 w)) p :=
    fun j α => by
      have hcd : ContDiffOn ℝ (((1 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun u => W u α)
          (cylH4 v_lo v_hi) :=
        (coordCLM4 α).contDiff.comp_contDiffOn (by simpa using hW_cd)
      exact ((contDiffOn_pderiv4_of_open 1 j (isOpen_cylH4 v_lo v_hi)
        hcd).continuousOn.continuousAt
        ((isOpen_cylH4 v_lo v_hi).mem_nhds (by rw [hpp]; exact hp_cyl))).comp
        projH4CLM.continuous.continuousAt
  refine ⟨hΨ₂_p, hpΨ₂_0_p, hpΨ₂_j_p, ?_, ?_, ?_⟩
  · intro i j hi hj
    let s_fn : Vec4 → ℝ := fun w => c * (w 0) ^ m
    let Q : Vec4 → ℝ := fun w =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        (G_mat α β w * pderiv4 i (fun z => Ψ₁ z α) w * pderiv4 j (fun z => Ψ₁ z β) w +
         g_K (Ψ₁ w) α β * pderiv4 i (fun u => W u α) (projH4 w) * pderiv4 j (fun z => Ψ₁ z β) w +
         g_K (Ψ₁ w) α β * pderiv4 i (fun z => Ψ₁ z α) w * pderiv4 j (fun u => W u β) (projH4 w) +
         s_fn w *
           (G_mat α β w * pderiv4 i (fun u => W u α) (projH4 w) * pderiv4 j (fun z => Ψ₁ z β) w +
            G_mat α β w * pderiv4 i (fun z => Ψ₁ z α) w * pderiv4 j (fun u => W u β) (projH4 w) +
            g_K (Ψ₁ w) α β * pderiv4 i (fun u => W u α) (projH4 w) *
              pderiv4 j (fun u => W u β) (projH4 w)) +
         (s_fn w) ^ 2 *
           (G_mat α β w * pderiv4 i (fun u => W u α) (projH4 w) *
             pderiv4 j (fun u => W u β) (projH4 w)))
    have hQ_cont : ContinuousAt Q p := by
      refine tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ => ?_
      have hG := hG_cont α β
      have hA := hgΨ₁_cont α β
      have hBi := hpΨ₁_cont i α
      have hBj := hpΨ₁_cont j β
      have hdBi := hpW_cont i α
      have hdBj := hpW_cont j β
      have hs : ContinuousAt s_fn p := ha_cont
      exact (((((hG.mul hBi).mul hBj).add ((hA.mul hdBi).mul hBj)).add
        ((hA.mul hBi).mul hdBj)).add
        (hs.mul ((((hG.mul hdBi).mul hBj).add ((hG.mul hBi).mul hdBj)).add
          ((hA.mul hdBi).mul hdBj)))).add
        ((hs.pow 2).mul ((hG.mul hdBi).mul hdBj))
    refine ⟨Q, hQ_cont, fun w hw => ?_, ?_⟩
    · rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib]
      dsimp only [Q, s_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hA2 w hw α β, hpΨ₂_j_on w hw i hi α, hpΨ₂_j_on w hw j hj β]
      ring
    · dsimp only [Q, s_fn]
      simp only [hap, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, hΨ₁_p, hpp,
        hpΨ₁_j i hi, hpΨ₁_j j hj, hG_p]
      simp only [Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      · simp only [Finset.sum_mul]
        trans ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
            sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · exact Finset.sum_comm
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
  · intro j hj
    let r_fn : Vec4 → ℝ := fun w => (m : ℝ) * c * (w 0) ^ (m - 1)
    let u_div : Vec4 → ℝ := fun w => (w 0) / (m : ℝ)
    have hs_eq : ∀ w : Vec4, c * (w 0) ^ m = u_div w * r_fn w := fun w => by
      dsimp [u_div, r_fn]
      have hpow : (w 0) ^ m = (w 0) * (w 0) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow]
      field_simp [hm_real_ne]
    let R : Vec4 → ℝ := fun w =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g_K (Ψ₁ w) α β * W (projH4 w) α * pderiv4 j (fun z => Ψ₁ z β) w +
         u_div w *
           (G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w * pderiv4 j (fun z => Ψ₁ z β) w +
            g_K (Ψ₁ w) α β * pderiv4 0 (fun z => Ψ₁ z α) w *
              pderiv4 j (fun u => W u β) (projH4 w) +
            r_fn w * (G_mat α β w * W (projH4 w) α * pderiv4 j (fun z => Ψ₁ z β) w +
              g_K (Ψ₁ w) α β * W (projH4 w) α * pderiv4 j (fun u => W u β) (projH4 w)) +
            u_div w * r_fn w *
              (G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w *
                pderiv4 j (fun u => W u β) (projH4 w)) +
            u_div w * (r_fn w) ^ 2 *
              (G_mat α β w * W (projH4 w) α * pderiv4 j (fun u => W u β) (projH4 w))))
    have hu_cont : ContinuousAt u_div p :=
      (coordCLM4 0).continuous.continuousAt.div_const (m : ℝ)
    have hr_cont : ContinuousAt r_fn p :=
      continuousAt_const.mul ((coordCLM4 0).continuous.continuousAt.pow (m - 1))
    have hR_cont : ContinuousAt R p := by
      refine tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ => ?_
      have hG := hG_cont α β
      have hA := hgΨ₁_cont α β
      have hB0 := hpΨ₁_cont 0 α
      have hBj := hpΨ₁_cont j β
      have hWα : ContinuousAt (fun w => W (projH4 w) α) p :=
        (coordCLM4 α).continuous.continuousAt.comp hW_cont
      have hdBj := hpW_cont j β
      exact ((hA.mul hWα).mul hBj).add
        (hu_cont.mul ((((((hG.mul hB0).mul hBj).add ((hA.mul hB0).mul hdBj)).add
          (hr_cont.mul (((hG.mul hWα).mul hBj).add ((hA.mul hWα).mul hdBj)))).add
          ((hu_cont.mul hr_cont).mul ((hG.mul hB0).mul hdBj))).add
          ((hu_cont.mul (hr_cont.pow 2)).mul ((hG.mul hWα).mul hdBj))))
    refine ⟨R, hR_cont, fun w hw => ?_, ?_⟩
    · rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib]
      dsimp only [R]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hA2 w hw α β, hpΨ₂_0_on w hw α, hpΨ₂_j_on w hw j hj β, hs_eq w]
      dsimp only [r_fn]
      ring
    · have hu_p : u_div p = 0 := by simp [u_div, hp0]
      dsimp only [R]
      simp only [hu_p, zero_mul, add_zero, hΨ₁_p, hpp, hpΨ₁_j j hj]
      simp [slicePair4, bilinForm4, hpp]
  · let r_fn : Vec4 → ℝ := fun w => (m : ℝ) * c * (w 0) ^ (m - 1)
    let u_div : Vec4 → ℝ := fun w => (w 0) / (m : ℝ)
    have hs_eq : ∀ w : Vec4, c * (w 0) ^ m = u_div w * r_fn w := fun w => by
      dsimp [u_div, r_fn]
      have hpow : (w 0) ^ m = (w 0) * (w 0) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow]
      field_simp [hm_real_ne]
    let R₀ : Vec4 → ℝ := fun w =>
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g_K (Ψ₁ w) α β * W (projH4 w) α * pderiv4 0 (fun z => Ψ₁ z β) w +
         g_K (Ψ₁ w) α β * pderiv4 0 (fun z => Ψ₁ z α) w * W (projH4 w) β +
         r_fn w * (g_K (Ψ₁ w) α β * W (projH4 w) α * W (projH4 w) β) +
         u_div w *
           (G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w * pderiv4 0 (fun z => Ψ₁ z β) w +
            r_fn w *
              (G_mat α β w * W (projH4 w) α * pderiv4 0 (fun z => Ψ₁ z β) w +
               G_mat α β w * pderiv4 0 (fun z => Ψ₁ z α) w * W (projH4 w) β) +
            (r_fn w) ^ 2 * (G_mat α β w * W (projH4 w) α * W (projH4 w) β)))
    have hu_cont : ContinuousAt u_div p :=
      (coordCLM4 0).continuous.continuousAt.div_const (m : ℝ)
    have hr_cont : ContinuousAt r_fn p :=
      continuousAt_const.mul ((coordCLM4 0).continuous.continuousAt.pow (m - 1))
    have hR₀_cont : ContinuousAt R₀ p := by
      refine tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ => ?_
      have hG := hG_cont α β
      have hA := hgΨ₁_cont α β
      have hB0α := hpΨ₁_cont 0 α
      have hB0β := hpΨ₁_cont 0 β
      have hWα : ContinuousAt (fun w => W (projH4 w) α) p :=
        (coordCLM4 α).continuous.continuousAt.comp hW_cont
      have hWβ : ContinuousAt (fun w => W (projH4 w) β) p :=
        (coordCLM4 β).continuous.continuousAt.comp hW_cont
      exact ((((hA.mul hWα).mul hB0β).add ((hA.mul hB0α).mul hWβ)).add
        (hr_cont.mul ((hA.mul hWα).mul hWβ))).add
        (hu_cont.mul ((((hG.mul hB0α).mul hB0β).add
          (hr_cont.mul (((hG.mul hWα).mul hB0β).add ((hG.mul hB0α).mul hWβ)))).add
          ((hr_cont.pow 2).mul ((hG.mul hWα).mul hWβ))))
    refine ⟨R₀, hR₀_cont, fun w hw => ?_, ?_⟩
    · rw [pullbackSym2_4_apply, pullbackSym2_4_apply, ← Finset.sum_sub_distrib]
      dsimp only [R₀]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hA2 w hw α β, hpΨ₂_0_on w hw α, hpΨ₂_0_on w hw β, hs_eq w]
      dsimp only [r_fn]
      ring
    · have hu_p : u_div p = 0 := by simp [u_div, hp0]
      have hr_p : r_fn p = 0 := by simp [r_fn, hp0, zero_pow hm1_ne]
      have hsym_p : (g_K (Φ₀ (projH4 p))).IsSymm := by
        rw [hpp, ← hΨ₁_p]; exact hgK_symm _ (hmaps₁ hp)
      dsimp only [R₀]
      simp only [hu_p, hr_p, zero_mul, add_zero, hΨ₁_p, hpp, hpΨ₁_0]
      simp only [Finset.sum_add_distrib]
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * W p α * Φ₁_vec p β) =
          slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p) := by
        simp [slicePair4, bilinForm4, hpp]
      have h2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * Φ₁_vec p α * W p β) =
          slicePair4 g_K Φ₀ p (Φ₁_vec p) (W p) := by
        simp [slicePair4, bilinForm4, hpp]
      rw [h1, h2, slicePair4_symm hsym_p (Φ₁_vec p) (W p)]
      ring

/-- Degree-2 (`+ (1/2) u² • W ∘ projH4`) pullback perturbation table at `p` (`p 0 = 0`). -/
lemma pullback_add_half_u_sq {v_lo v_hi : ℝ}
    {S U_K : Set Vec4} (hS : IsOpen S) (hS_sub : S ⊆ cylH4 v_lo v_hi)
    (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {g_K : Sym2Field4} {Φ₀ Φ₁_vec Ψ₁ W : Vec4 → Vec4}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hΨ₁_cd : ContDiffOn ℝ 3 Ψ₁ S)
    (hW_cd : ContDiffOn ℝ 3 W (cylH4 v_lo v_hi))
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hΨ₁_p : Ψ₁ p = Φ₀ p)
    (hpΨ₁_0 : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₁ w α) p = Φ₁_vec p α)
    (hpΨ₁_j : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₁ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + ((1 / 2 : ℝ) * (w 0) ^ 2) • W (projH4 w)
    let h₁ := pullbackSym2_4 Ψ₁ g_K
    let h₂ := pullbackSym2_4 Ψ₂ g_K
    Ψ₂ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    (∀ i j : Fin 4, h₂ p i j = h₁ p i j) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p) ∧
    pderiv4 0 (fun w => h₂ w 0 0) p =
      pderiv4 0 (fun w => h₁ w 0 0) p + 2 * slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p) ∧
    (∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (fun w => h₂ w 0 j) p =
        pderiv4 0 (fun w => h₁ w 0 j) p +
          slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p)) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h₂ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w i j)) p +
          ((∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
              sliceTangentVec4 Φ₀ i p α * sliceTangentVec4 Φ₀ j p β) +
           (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β *
              (pderiv4 i (fun u => W u α) p * sliceTangentVec4 Φ₀ j p β +
               sliceTangentVec4 Φ₀ i p α * pderiv4 j (fun u => W u β) p)))) := by
  intro Ψ₂ h₁ h₂
  obtain ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, hQ_ij, hR_0j, ⟨R₀, hR₀_cont, hR₀_eq, hR₀_p⟩⟩ :=
    pullback_add_u_pow_cofactors (c := (1 / 2 : ℝ)) (m := 2) le_rfl hS hS_sub hUK hUK_conv
      (fun α β => (hgK_cd α β).of_le (by norm_num)) hgK_symm
      (hΨ₁_cd.of_le (by norm_num)) (hW_cd.of_le (by norm_num))
      hmaps₁ hmaps₂ hp hp0 hΨ₁_p hpΨ₁_0 hpΨ₁_j
  have hΨ₂_cd : ContDiffOn ℝ 3 Ψ₂ S :=
    hΨ₁_cd.add (((contDiffOn_const.mul ((contDiffOn_coord4 0 S).pow 2))).smul
      (hW_cd.comp contDiff_projH4.contDiffOn fun w hw => projH4_mem_cylH4.mpr (hS_sub hw)))
  have hh₁_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w a b) S := by
    intro a b
    exact contDiffOn_pullbackSym2_4_nat 2 hS (by simpa using hΨ₁_cd) hmaps₁
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₂_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w a b) S := by
    intro a b
    have hcd3 : ContDiffOn ℝ (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ₂ S := by
      change ContDiffOn ℝ 3 Ψ₂ S; exact hΨ₂_cd
    exact contDiffOn_pullbackSym2_4_nat 2 hS hcd3 hmaps₂
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₁_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => h₁ w a b) p := fun a b =>
    (((hh₁_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hh₂_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => h₂ w a b) p := fun a b =>
    (((hh₂_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hph₁_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun w => h₁ w a b)) p := fun a b =>
    ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₁_cd2 a b)).contDiffAt
      (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hph₂_diff1 : ∀ a b : Fin 4, DifferentiableAt ℝ (pderiv4 0 (fun w => h₂ w a b)) p := fun a b =>
    ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₂_cd2 a b)).contDiffAt
      (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hp2_sub : ∀ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (fun w => h₂ w a b - h₁ w a b)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₂ w a b)) p -
          pderiv4 0 (pderiv4 0 (fun w => h₁ w a b)) p := fun a b => by
    have hev : pderiv4 0 (fun w => h₂ w a b - h₁ w a b) =ᶠ[𝓝 p]
        fun w => pderiv4 0 (fun z => h₂ z a b) w - pderiv4 0 (fun z => h₁ z a b) w := by
      filter_upwards [hS.mem_nhds hp] with w hw
      have hd2 : DifferentiableAt ℝ (fun z => h₂ z a b) w :=
        (((hh₂_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
      have hd1 : DifferentiableAt ℝ (fun z => h₁ z a b) w :=
        (((hh₁_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
      exact pderiv4_sub hd2 hd1 0
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub (hph₂_diff1 a b) (hph₁_diff1 a b) 0]
  have h0_all : ∀ i j : Fin 4, h₂ p i j = h₁ p i j := fun i j => by
    change pullbackSym2_4 Ψ₂ g_K p i j = pullbackSym2_4 Ψ₁ g_K p i j
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply]
    have h2p : Ψ₂ p = Φ₀ p := hΨ₂_p
    rw [h2p, hΨ₁_p]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hpi : pderiv4 i (fun z => Ψ₂ z α) p = pderiv4 i (fun z => Ψ₁ z α) p := by
      by_cases hi : i = 0
      · subst hi; exact (hpΨ₂_0 α).trans (hpΨ₁_0 α).symm
      · exact (hpΨ₂_j i hi α).trans (hpΨ₁_j i hi α).symm
    have hpj : pderiv4 j (fun z => Ψ₂ z β) p = pderiv4 j (fun z => Ψ₁ z β) p := by
      by_cases hj : j = 0
      · subst hj; exact (hpΨ₂_0 β).trans (hpΨ₁_0 β).symm
      · exact (hpΨ₂_j j hj β).trans (hpΨ₁_j j hj β).symm
    rw [hpi, hpj]
  obtain ⟨_, hp1_00⟩ := pderiv4_zero_of_eq_coord0_mul hS
    (((hh₂_cd2 0 0).sub (hh₁_cd2 0 0)).of_le (by norm_num)) hp hp0 hR₀_cont
    (fun w hw => by
      change pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 = (w 0) * R₀ w
      have h : pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
          ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) * (w 0) ^ (2 - 1) * R₀ w := hR₀_eq w hw
      rw [h]; push_cast; ring)
  rw [pderiv4_sub (hh₂_diff1 0 0) (hh₁_diff1 0 0) 0, hR₀_p] at hp1_00
  refine ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, h0_all, ?_, by linarith, ?_, ?_⟩
  · intro i j hi hj
    obtain ⟨Q, hQ_cont, hQ_eq, _⟩ := hQ_ij i j hi hj
    obtain ⟨_, hp1, _⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
      ((hh₂_cd2 i j).sub (hh₁_cd2 i j)) hp hp0 hQ_cont
      (fun w hw => hQ_eq w hw)
    rw [pderiv4_sub (hh₂_diff1 i j) (hh₁_diff1 i j) 0] at hp1
    linarith
  · intro j hj
    obtain ⟨R, hR_cont, hR_eq, hR_p⟩ := hR_0j j hj
    obtain ⟨_, hp1_0j⟩ := pderiv4_zero_of_eq_coord0_mul hS
      (((hh₂_cd2 0 j).sub (hh₁_cd2 0 j)).of_le (by norm_num)) hp hp0 hR_cont
      (fun w hw => by
        change pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j = (w 0) * R w
        have h : pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
            ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) * (w 0) ^ (2 - 1) * R w := hR_eq w hw
        rw [h]; push_cast; ring)
    rw [pderiv4_sub (hh₂_diff1 0 j) (hh₁_diff1 0 j) 0, hR_p] at hp1_0j
    linarith
  · intro i j hi hj
    obtain ⟨Q, hQ_cont, hQ_eq, hQ_p⟩ := hQ_ij i j hi hj
    obtain ⟨_, _, hp2⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
      ((hh₂_cd2 i j).sub (hh₁_cd2 i j)) hp hp0 hQ_cont
      (fun w hw => hQ_eq w hw)
    rw [hp2_sub i j, hQ_p] at hp2
    linarith

/-- Degree-3 (`+ (1/6) u³ • W ∘ projH4`) pullback perturbation table at `p` (`p 0 = 0`). -/
lemma pullback_add_sixth_u_cube {v_lo v_hi : ℝ}
    {S U_K : Set Vec4} (hS : IsOpen S) (hS_sub : S ⊆ cylH4 v_lo v_hi)
    (hUK : IsOpen U_K) (hUK_conv : Convex ℝ U_K)
    {g_K : Sym2Field4} {Φ₀ Φ₁_vec Ψ₁ W : Vec4 → Vec4}
    (hgK_cd : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun z => g_K z α β) U_K)
    (hgK_symm : ∀ z ∈ U_K, (g_K z).IsSymm)
    (hΨ₁_cd : ContDiffOn ℝ 4 Ψ₁ S)
    (hW_cd : ContDiffOn ℝ 4 W (cylH4 v_lo v_hi))
    (hmaps₁ : MapsTo Ψ₁ S U_K)
    (hmaps₂ : MapsTo (fun w => Ψ₁ w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W (projH4 w)) S U_K)
    {p : Vec4} (hp : p ∈ S) (hp0 : p 0 = 0)
    (hΨ₁_p : Ψ₁ p = Φ₀ p)
    (hpΨ₁_0 : ∀ α : Fin 4, pderiv4 0 (fun w => Ψ₁ w α) p = Φ₁_vec p α)
    (hpΨ₁_j : ∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₁ w α) p = sliceTangentVec4 Φ₀ j p α) :
    let Ψ₂ : Vec4 → Vec4 := fun w => Ψ₁ w + ((1 / 6 : ℝ) * (w 0) ^ 3) • W (projH4 w)
    let h₁ := pullbackSym2_4 Ψ₁ g_K
    let h₂ := pullbackSym2_4 Ψ₂ g_K
    Ψ₂ p = Φ₀ p ∧
    (∀ α : Fin 4, pderiv4 0 (fun w => Ψ₂ w α) p = Φ₁_vec p α) ∧
    (∀ j : Fin 4, j ≠ 0 → ∀ α : Fin 4,
      pderiv4 j (fun w => Ψ₂ w α) p = sliceTangentVec4 Φ₀ j p α) ∧
    (∀ i j : Fin 4, h₂ p i j = h₁ p i j) ∧
    (∀ i j : Fin 4, pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p) ∧
    (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h₂ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w i j)) p) ∧
    pderiv4 0 (pderiv4 0 (fun w => h₂ w 0 0)) p =
      pderiv4 0 (pderiv4 0 (fun w => h₁ w 0 0)) p + 2 * slicePair4 g_K Φ₀ p (W p) (Φ₁_vec p) ∧
    (∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 0 j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w 0 j)) p +
          slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p)) ∧
    pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₂ w 1 1))) p =
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun w => h₁ w 1 1))) p +
        ((∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * W p μ *
            sliceTangentVec4 Φ₀ 1 p α * sliceTangentVec4 Φ₀ 1 p β) +
         2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β)) := by
  intro Ψ₂ h₁ h₂
  obtain ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, hQ_ij, hR_0j, ⟨R₀, hR₀_cont, hR₀_eq, hR₀_p⟩⟩ :=
    pullback_add_u_pow_cofactors (c := (1 / 6 : ℝ)) (m := 3) (by decide) hS hS_sub hUK hUK_conv
      (fun α β => (hgK_cd α β).of_le (by norm_num)) hgK_symm
      (hΨ₁_cd.of_le (by norm_num)) (hW_cd.of_le (by norm_num))
      hmaps₁ hmaps₂ hp hp0 hΨ₁_p hpΨ₁_0 hpΨ₁_j
  have hΨ₂_cd : ContDiffOn ℝ 4 Ψ₂ S :=
    hΨ₁_cd.add (((contDiffOn_const.mul ((contDiffOn_coord4 0 S).pow 3))).smul
      (hW_cd.comp contDiff_projH4.contDiffOn fun w hw => projH4_mem_cylH4.mpr (hS_sub hw)))
  have hh₁_cd3 : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w a b) S := by
    intro a b
    exact contDiffOn_pullbackSym2_4_nat 3 hS (by simpa using hΨ₁_cd) hmaps₁
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₂_cd3 : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w a b) S := by
    intro a b
    have hcd4 : ContDiffOn ℝ (((3 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Ψ₂ S := by
      change ContDiffOn ℝ 4 Ψ₂ S; exact hΨ₂_cd
    exact contDiffOn_pullbackSym2_4_nat 3 hS hcd4 hmaps₂
      (fun α β => by simpa using hgK_cd α β) a b
  have hh₁_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₁ w a b) S := fun a b =>
    (hh₁_cd3 a b).of_le (by norm_num)
  have hh₂_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h₂ w a b) S := fun a b =>
    (hh₂_cd3 a b).of_le (by norm_num)
  have hp1_sub_at : ∀ a b : Fin 4, ∀ w ∈ S,
      pderiv4 0 (fun z => h₂ z a b - h₁ z a b) w =
        pderiv4 0 (fun z => h₂ z a b) w - pderiv4 0 (fun z => h₁ z a b) w := fun a b w hw => by
    have hd2 : DifferentiableAt ℝ (fun z => h₂ z a b) w :=
      (((hh₂_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ (fun z => h₁ z a b) w :=
      (((hh₁_cd2 a b).of_le (by norm_num)).contDiffAt (hS.mem_nhds hw)).differentiableAt one_ne_zero
    exact pderiv4_sub hd2 hd1 0
  have hp2_sub_at : ∀ a b : Fin 4, ∀ w ∈ S,
      pderiv4 0 (pderiv4 0 (fun z => h₂ z a b - h₁ z a b)) w =
        pderiv4 0 (pderiv4 0 (fun z => h₂ z a b)) w -
          pderiv4 0 (pderiv4 0 (fun z => h₁ z a b)) w := fun a b w hw => by
    have hev : pderiv4 0 (fun z => h₂ z a b - h₁ z a b) =ᶠ[𝓝 w]
        fun u => pderiv4 0 (fun z => h₂ z a b) u - pderiv4 0 (fun z => h₁ z a b) u := by
      filter_upwards [hS.mem_nhds hw] with u hu using hp1_sub_at a b u hu
    have hph₂_d : DifferentiableAt ℝ (pderiv4 0 (fun z => h₂ z a b)) w :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₂_cd2 a b)).contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    have hph₁_d : DifferentiableAt ℝ (pderiv4 0 (fun z => h₁ z a b)) w :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using hh₁_cd2 a b)).contDiffAt
        (hS.mem_nhds hw)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub hph₂_d hph₁_d 0]
  have hp3_sub_p : ∀ a b : Fin 4,
      pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => h₂ z a b - h₁ z a b))) p =
        pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => h₂ z a b))) p -
          pderiv4 0 (pderiv4 0 (pderiv4 0 (fun z => h₁ z a b))) p := fun a b => by
    have hev : pderiv4 0 (pderiv4 0 (fun z => h₂ z a b - h₁ z a b)) =ᶠ[𝓝 p]
        fun u => pderiv4 0 (pderiv4 0 (fun z => h₂ z a b)) u -
          pderiv4 0 (pderiv4 0 (fun z => h₁ z a b)) u := by
      filter_upwards [hS.mem_nhds hp] with u hu using hp2_sub_at a b u hu
    have h2_cd : ContDiffOn ℝ 2 (pderiv4 0 (fun z => h₂ z a b)) S := by
      exact contDiffOn_pderiv4_of_open 2 0 hS (by simpa using hh₂_cd3 a b)
    have h1_cd : ContDiffOn ℝ 2 (pderiv4 0 (fun z => h₁ z a b)) S := by
      exact contDiffOn_pderiv4_of_open 2 0 hS (by simpa using hh₁_cd3 a b)
    have hd2 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun z => h₂ z a b))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using h2_cd)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ (pderiv4 0 (pderiv4 0 (fun z => h₁ z a b))) p :=
      ((contDiffOn_pderiv4_of_open 1 0 hS (by simpa using h1_cd)).contDiffAt
        (hS.mem_nhds hp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_sub hd2 hd1 0]
  have h0_all : ∀ i j : Fin 4, h₂ p i j = h₁ p i j := fun i j => by
    change pullbackSym2_4 Ψ₂ g_K p i j = pullbackSym2_4 Ψ₁ g_K p i j
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply]
    have h2p : Ψ₂ p = Φ₀ p := hΨ₂_p
    rw [h2p, hΨ₁_p]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hpi : pderiv4 i (fun z => Ψ₂ z α) p = pderiv4 i (fun z => Ψ₁ z α) p := by
      by_cases hi : i = 0
      · subst hi; exact (hpΨ₂_0 α).trans (hpΨ₁_0 α).symm
      · exact (hpΨ₂_j i hi α).trans (hpΨ₁_j i hi α).symm
    have hpj : pderiv4 j (fun z => Ψ₂ z β) p = pderiv4 j (fun z => Ψ₁ z β) p := by
      by_cases hj : j = 0
      · subst hj; exact (hpΨ₂_0 β).trans (hpΨ₁_0 β).symm
      · exact (hpΨ₂_j j hj β).trans (hpΨ₁_j j hj β).symm
    rw [hpi, hpj]
  obtain ⟨_, hp1_00, hp2_00⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
    ((hh₂_cd2 0 0).sub (hh₁_cd2 0 0)) hp hp0 hR₀_cont
    (fun w hw => by
      change pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
        (1 / 2 : ℝ) * (w 0) ^ 2 * R₀ w
      have h : pullbackSym2_4 Ψ₂ g_K w 0 0 - pullbackSym2_4 Ψ₁ g_K w 0 0 =
          ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) * (w 0) ^ (3 - 1) * R₀ w := hR₀_eq w hw
      rw [h]; push_cast; ring)
  rw [hp1_sub_at 0 0 p hp] at hp1_00
  rw [hp2_sub_at 0 0 p hp, hR₀_p] at hp2_00
  have hp1_0j : ∀ j : Fin 4, j ≠ 0 →
      pderiv4 0 (fun w => h₂ w 0 j) p = pderiv4 0 (fun w => h₁ w 0 j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h₂ w 0 j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w 0 j)) p +
          slicePair4 g_K Φ₀ p (W p) (sliceTangentVec4 Φ₀ j p) := by
    intro j hj
    obtain ⟨R, hR_cont, hR_eq, hR_p⟩ := hR_0j j hj
    obtain ⟨_, h1, h2⟩ := pderiv4_zero_two_of_eq_half_sq_mul hS
      ((hh₂_cd2 0 j).sub (hh₁_cd2 0 j)) hp hp0 hR_cont
      (fun w hw => by
        change pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
          (1 / 2 : ℝ) * (w 0) ^ 2 * R w
        have h : pullbackSym2_4 Ψ₂ g_K w 0 j - pullbackSym2_4 Ψ₁ g_K w 0 j =
            ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) * (w 0) ^ (3 - 1) * R w := hR_eq w hw
        rw [h]; push_cast; ring)
    rw [hp1_sub_at 0 j p hp] at h1
    rw [hp2_sub_at 0 j p hp, hR_p] at h2
    exact ⟨by linarith, by linarith⟩
  have hp_ij : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p ∧
      pderiv4 0 (pderiv4 0 (fun w => h₂ w i j)) p =
        pderiv4 0 (pderiv4 0 (fun w => h₁ w i j)) p := by
    intro i j hi hj
    obtain ⟨Q, hQ_cont, hQ_eq, _⟩ := hQ_ij i j hi hj
    obtain ⟨_, h1, h2, _⟩ := pderiv4_zero_three_of_eq_sixth_cube_mul hS
      ((hh₂_cd3 i j).sub (hh₁_cd3 i j)) hp hp0 hQ_cont
      (fun w hw => hQ_eq w hw)
    rw [hp1_sub_at i j p hp] at h1
    rw [hp2_sub_at i j p hp] at h2
    exact ⟨by linarith, by linarith⟩
  have hsym_mat : ∀ z : Vec4, ∀ a b : Fin 4,
      Ψ₁ z ∈ U_K → Ψ₂ z ∈ U_K → h₂ z a b = h₂ z b a ∧ h₁ z a b = h₁ z b a := by
    intro z a b hz1 hz2
    constructor
    · change pullbackSym2_4 Ψ₂ g_K z a b = pullbackSym2_4 Ψ₂ g_K z b a
      rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [(hgK_symm _ hz2).apply β α]; ring
    · change pullbackSym2_4 Ψ₁ g_K z a b = pullbackSym2_4 Ψ₁ g_K z b a
      rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [(hgK_symm _ hz1).apply β α]; ring
  have hp1_all : ∀ i j : Fin 4,
      pderiv4 0 (fun w => h₂ w i j) p = pderiv4 0 (fun w => h₁ w i j) p := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; linarith
      · exact (hp1_0j j hj).1
    · by_cases hj : j = 0
      · subst hj
        have hev2 : (fun w => h₂ w i 0) =ᶠ[𝓝 p] fun w => h₂ w 0 i := by
          filter_upwards [hS.mem_nhds hp] with w hw
          exact (hsym_mat w i 0 (hmaps₁ hw) (hmaps₂ hw)).1
        have hev1 : (fun w => h₁ w i 0) =ᶠ[𝓝 p] fun w => h₁ w 0 i := by
          filter_upwards [hS.mem_nhds hp] with w hw
          exact (hsym_mat w i 0 (hmaps₁ hw) (hmaps₂ hw)).2
        rw [pderiv4_eq_of_eventuallyEq hev2 0, pderiv4_eq_of_eventuallyEq hev1 0]
        exact (hp1_0j i hi).1
      · exact (hp_ij i j hi hj).1
  refine ⟨hΨ₂_p, hpΨ₂_0, hpΨ₂_j, h0_all, hp1_all,
    fun i j hi hj => (hp_ij i j hi hj).2, by linarith,
    fun j hj => (hp1_0j j hj).2, ?_⟩
  obtain ⟨Q, hQ_cont, hQ_eq, hQ_p⟩ := hQ_ij 1 1 (by decide) (by decide)
  obtain ⟨_, _, _, h3⟩ := pderiv4_zero_three_of_eq_sixth_cube_mul hS
    ((hh₂_cd3 1 1).sub (hh₁_cd3 1 1)) hp hp0 hQ_cont
    (fun w hw => hQ_eq w hw)
  rw [hp3_sub_p 1 1, hQ_p] at h3
  have hsym_Φp : (g_K (Φ₀ p)).IsSymm := by
    rw [← hΨ₁_p]; exact hgK_symm _ (hmaps₁ hp)
  have hswap11 :
      (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β *
          (pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β +
           sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W u β) p)) =
      2 * (∑ α : Fin 4, ∑ β : Fin 4,
        g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β) := by
    have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * sliceTangentVec4 Φ₀ 1 p α * pderiv4 1 (fun u => W u β) p) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ p) α β * pderiv4 1 (fun u => W u α) p * sliceTangentVec4 Φ₀ 1 p β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hsym_Φp.apply β α]; ring
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    rw [hsw]; ring
  linarith

end TruthMines.SubextremalKerrHorizonGluing
