module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereCompletion

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 2D Rectangle Sobolev Embedding `H^{k+2}(S²) ↪ C^k((-2, 2)²)` and Pointwise Chart Evaluation -/

/-- Directional planar partial derivative (`true ↦ ∂_X`, `false ↦ ∂_Y`). -/
def pderivDir (d : Bool) : (Pt2 → ℝ) → (Pt2 → ℝ) :=
  if d then pderivX else pderivY

lemma contDiff_smooth_pderivDir (d : Bool) {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (pderivDir d g) := by
  cases d <;> dsimp [pderivDir]
  · exact contDiff_smooth_pderivY hg
  · exact contDiff_smooth_pderivX hg

lemma pderivDir_add (d : Bool) {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivDir d (fun q => f q + g q) p = pderivDir d f p + pderivDir d g p := by
  cases d <;> dsimp [pderivDir]
  · exact pderivY_add hf hg
  · exact pderivX_add hf hg

lemma pderivDir_mul (d : Bool) {f g : Pt2 → ℝ} {p : Pt2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderivDir d (fun q => f q * g q) p = pderivDir d f p * g p + f p * pderivDir d g p := by
  cases d <;> dsimp [pderivDir]
  · exact pderivY_mul hf hg
  · exact pderivX_mul hf hg

lemma pderivDir_finset_sum {ι : Type*} (d : Bool) (S : Finset ι) {F : ι → Pt2 → ℝ} {p : Pt2}
    (hF : ∀ i ∈ S, DifferentiableAt ℝ (F i) p) :
    pderivDir d (fun q => ∑ i ∈ S, F i q) p = ∑ i ∈ S, pderivDir d (F i) p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    cases d <;> simp [pderivDir, pderivX_const, pderivY_const]
  | @insert a S ha ih =>
    have hrew : (fun q => ∑ i ∈ insert a S, F i q) =
        fun q => F a q + ∑ i ∈ S, F i q := by
      ext q; exact Finset.sum_insert ha
    rw [hrew, pderivDir_add d (hF a (Finset.mem_insert_self a S))
        (DifferentiableAt.fun_sum fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Iterated planar partial derivative along a list of `X`/`Y` directions (`dirs : List Bool`). -/
def iterPDeriv : List Bool → (Pt2 → ℝ) → (Pt2 → ℝ)
  | [], g => g
  | d :: dirs, g => pderivDir d (iterPDeriv dirs g)

lemma contDiff_smooth_iterPDeriv (dirs : List Bool) {g : Pt2 → ℝ}
    (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (iterPDeriv dirs g) := by
  induction dirs with
  | nil => exact hg
  | cons d dirs ih => exact contDiff_smooth_pderivDir d ih

/-- Iterated `SO(3)` Killing word `L_{j₁} ⋯ L_{j_m} : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn`. -/
def killWordL : List (Fin 3) → SmoothSphereFn →ₗ[ℝ] SmoothSphereFn
  | [] => LinearMap.id
  | j :: α => (killL j).comp (killWordL α)

lemma sphereSobolevInner_killWordL_le (α : List (Fin 3)) (f : SmoothSphereFn) :
    sphereSobolevInner 0 (killWordL α f) (killWordL α f) ≤
      sphereSobolevInner α.length f f := by
  have hgen : ∀ (s : ℕ) (β : List (Fin 3)) (g : SmoothSphereFn),
      sphereSobolevInner s (killWordL β g) (killWordL β g) ≤
        sphereSobolevInner (s + β.length) g g := by
    intro s β
    induction β generalizing s with
    | nil => intro g; simp [killWordL]
    | cons j β ih =>
      intro g
      simp only [killWordL, LinearMap.comp_apply, List.length_cons]
      have h1 := sphereSobolevInner_killL_le_succ s j (killWordL β g)
      have h2 := ih (s + 1) g
      have hlen : s + 1 + β.length = s + (β.length + 1) := by omega
      rw [hlen] at h2
      exact h1.trans h2
  simpa using hgen 0 α f

/-- Smooth coefficient expressing `pderivDir d (u.chart b) p = ∑_{j=0}^2 killInvCoeff d b j p * (killL j u).chart b p`. -/
def killInvCoeff (d b : Bool) (j : Fin 3) (p : Pt2) : ℝ :=
  roundAreaWeight2 p * (if d then killVecX b j p else killVecY b j p)

lemma contDiff_killInvCoeff (d b : Bool) (j : Fin 3) :
    ContDiff ℝ smoothOrder (killInvCoeff d b j) := by
  unfold killInvCoeff
  cases d
  · exact contDiff_roundAreaWeight2.mul (contDiff_killVecY b j)
  · exact contDiff_roundAreaWeight2.mul (contDiff_killVecX b j)

lemma pderivDir_chart_eq_sum_killL (d b : Bool) (u : SmoothSphereFn) (p : Pt2) :
    pderivDir d (u.chart b) p =
      ∑ j : Fin 3, killInvCoeff d b j p * (killL j u).chart b p := by
  have ⟨hx, hy⟩ := sum_killVec_mul_killL u b p
  have hne1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  cases d <;> dsimp only [pderivDir, killInvCoeff, roundAreaWeight2]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (4 / (1 + normSq2 p) ^ 2) * ∑ j : Fin 3, killVecY b j p * (killL j u).chart b p =
        pderivY (u.chart b) p := by
      rw [hy]; field_simp [hne1]
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · simp only [↓reduceIte]
    have hmul : (4 / (1 + normSq2 p) ^ 2) * ∑ j : Fin 3, killVecX b j p * (killL j u).chart b p =
        pderivX (u.chart b) p := by
      rw [hx]; field_simp [hne1]
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Every iterated planar derivative `iterPDeriv dirs (u.chart b)` decomposes globally on `Pt2`
into a finite sum of `C^∞` coefficients times Killing words of length `≤ dirs.length`. -/
lemma exists_iterPDeriv_chart_killing_decomp (b : Bool) (dirs : List Bool) :
    ∃ (m : ℕ) (c : Fin m → Pt2 → ℝ) (α : Fin m → List (Fin 3)),
      (∀ i : Fin m, ContDiff ℝ smoothOrder (c i)) ∧
      (∀ i : Fin m, (α i).length ≤ dirs.length) ∧
      ∀ (u : SmoothSphereFn) (p : Pt2),
        iterPDeriv dirs (u.chart b) p =
          ∑ i : Fin m, c i p * (killWordL (α i) u).chart b p := by
  induction dirs with
  | nil =>
    refine ⟨1, fun _ _ => 1, fun _ => [], fun _ => contDiff_const, fun _ => le_rfl, fun u p => ?_⟩
    simp [iterPDeriv, killWordL]
  | cons d dirs ih =>
    obtain ⟨m, c, α, hc_sm, hα_len, h_eq⟩ := ih
    let m' : ℕ := m + m * 3
    let e : Fin m ⊕ (Fin m × Fin 3) ≃ Fin m' :=
      ((Equiv.refl (Fin m)).sumCongr finProdFinEquiv).trans finSumFinEquiv
    let c₀ : Fin m ⊕ (Fin m × Fin 3) → Pt2 → ℝ
      | Sum.inl i => pderivDir d (c i)
      | Sum.inr ⟨i, j⟩ => fun p => c i p * killInvCoeff d b j p
    let α₀ : Fin m ⊕ (Fin m × Fin 3) → List (Fin 3)
      | Sum.inl i => α i
      | Sum.inr ⟨i, j⟩ => j :: α i
    refine ⟨m', c₀ ∘ e.symm, α₀ ∘ e.symm, ?_, ?_, ?_⟩
    · intro k
      change ContDiff ℝ smoothOrder (c₀ (e.symm k))
      rcases h : e.symm k with i | ⟨i, j⟩ <;> dsimp [c₀]
      · exact contDiff_smooth_pderivDir d (hc_sm i)
      · exact (hc_sm i).mul (contDiff_killInvCoeff d b j)
    · intro k
      rcases h : e.symm k with i | ⟨i, j⟩ <;> simp only [Function.comp_apply, h, α₀, List.length_cons]
      · exact (hα_len i).trans (Nat.le_succ _)
      · exact Nat.succ_le_succ (hα_len i)
    · intro u p
      have hfun : iterPDeriv dirs (u.chart b) =
          fun q : Pt2 => ∑ i : Fin m, c i q * (killWordL (α i) u).chart b q :=
        funext (h_eq u)
      simp only [iterPDeriv]
      rw [hfun, pderivDir_finset_sum d Finset.univ (fun i _ =>
        ((hc_sm i).differentiable (by simp [smoothOrder]) p).fun_mul
          ((killWordL (α i) u).differentiable_chart b p))]
      have hsum_equiv :
          (∑ k : Fin m', (c₀ ∘ e.symm) k p * (killWordL ((α₀ ∘ e.symm) k) u).chart b p) =
          ∑ s : Fin m ⊕ (Fin m × Fin 3), c₀ s p * (killWordL (α₀ s) u).chart b p := by
        refine Equiv.sum_comp e.symm (fun s => c₀ s p * (killWordL (α₀ s) u).chart b p)
      rw [hsum_equiv, Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp only [c₀, α₀, killWordL, LinearMap.comp_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pderivDir_mul d ((hc_sm i).differentiable (by simp [smoothOrder]) p)
            ((killWordL (α i) u).differentiable_chart b p),
          pderivDir_chart_eq_sum_killL d b (killWordL (α i) u) p, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring

/-- Local `L²([-3, 3]²)` chart control by global `L²(S²)` norm:
`∫_{[-3, 3]²} (u.chart b p)² dp ≤ 100 * ⟨u, u⟩_0`. -/
lemma integral_box3_chart_sq_le (b : Bool) (u : SmoothSphereFn) :
    (∫ p in Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, (u.chart b p) ^ 2
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) ≤
      100 * sphereSobolevInner 0 u u := by
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  let A_big : Set Pt2 := {p : Pt2 | (1 / 3 : ℝ) < normSq2 p ∧ normSq2 p < 19}
  let A_img : Set Pt2 := {q : Pt2 | (1 / 19 : ℝ) < normSq2 q ∧ normSq2 q < 3}
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hA_big_open : IsOpen A_big :=
    (isOpen_lt continuous_const differentiable_normSq2.continuous).inter
      (isOpen_lt differentiable_normSq2.continuous continuous_const)
  have hA_img_open : IsOpen A_img :=
    (isOpen_lt continuous_const differentiable_normSq2.continuous).inter
      (isOpen_lt differentiable_normSq2.continuous continuous_const)
  have hw_lb : ∀ p ∈ B3, (1 : ℝ) ≤ 100 * roundAreaWeight2 p := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    unfold roundAreaWeight2 normSq2; dsimp
    have hxy : x ^ 2 + y ^ 2 ≤ 18 := by nlinarith
    have hden : 0 < (1 + (x ^ 2 + y ^ 2)) ^ 2 := by positivity
    have hden_le : (1 + (x ^ 2 + y ^ 2)) ^ 2 ≤ 400 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    rw [mul_div_assoc', le_div_iff₀ hden]
    linarith
  have hpart_le : ∀ p ∈ B3,
      (u.chart b p) ^ 2 ≤
        100 * (psiStereo2 p * (u * u).chart b p * roundAreaWeight2 p) +
        100 * Set.indicator A_big
          (fun q => psiStereo2 (stereoTransition2 q) * (u.chart b q) ^ 2 * roundAreaWeight2 q) p := by
    intro p hp
    have hw := hw_lb p hp
    have hnorm_lt19 : normSq2 p < 19 := by
      rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      unfold normSq2; nlinarith
    by_cases hlow : normSq2 p ≤ 1 / 2
    · have hpsi1 : psiStereo2 p = 1 := psiStereo2_eq_one_of_le hlow
      have hind_nn : 0 ≤ Set.indicator A_big
          (fun q => psiStereo2 (stereoTransition2 q) * (u.chart b q) ^ 2 * roundAreaWeight2 q) p :=
        Set.indicator_nonneg (fun q _ => mul_nonneg
          (mul_nonneg (psiStereo2_nonneg _) (sq_nonneg _))
          (le_of_lt (roundAreaWeight2_pos q))) p
      simp only [SmoothSphereFn.mul_chart, hpsi1, one_mul, sq] at hind_nn ⊢
      nlinarith [mul_self_nonneg (u.chart b p)]
    · have hgt : (1 / 2 : ℝ) < normSq2 p := not_le.mp hlow
      have hmem : p ∈ A_big := ⟨by linarith, hnorm_lt19⟩
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      have hsum := psiStereo2_partition hne
      rw [Set.indicator_of_mem hmem]
      simp only [SmoothSphereFn.mul_chart]
      have hcomb :
          100 * (psiStereo2 p * (u.chart b p * u.chart b p) * roundAreaWeight2 p) +
          100 * (psiStereo2 (stereoTransition2 p) * (u.chart b p) ^ 2 * roundAreaWeight2 p) =
          (100 * roundAreaWeight2 p) * (psiStereo2 p + psiStereo2 (stereoTransition2 p)) *
            (u.chart b p) ^ 2 := by ring
      rw [hcomb, hsum, mul_one]
      nlinarith [sq_nonneg (u.chart b p)]
  let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have : μ.IsAddHaarMeasure := inferInstance
  let g₁ : Pt2 → ℝ := fun p => psiStereo2 p * (u * u).chart b p * roundAreaWeight2 p
  let g₂_raw : Pt2 → ℝ := fun p =>
    psiStereo2 (stereoTransition2 p) * (u.chart b p) ^ 2 * roundAreaWeight2 p
  have hg₁_int : Integrable g₁ μ := integrable_psiStereo2_chart (u * u) b
  have hg₂_int_A : IntegrableOn g₂_raw A_big μ := by
    have hcont : ContinuousOn g₂_raw A_big := by
      refine ((contDiff_psiStereo2.continuous.comp_continuousOn ?_).mul
        ((u.continuous_chart b).pow 2).continuousOn).mul
        contDiff_roundAreaWeight2.continuous.continuousOn
      exact (contDiffOn_stereoTransition2 fun q hq => ne_of_gt (by linarith [hq.1])).continuousOn
    have hbdd_A : IsCompact (Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub : A_big ⊆ Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5 := by
      rintro ⟨x, y⟩ ⟨_, hlt⟩
      unfold normSq2 at hlt; dsimp at hlt
      exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
             ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩
    have hbound_cont : ContinuousOn (fun p : Pt2 => (u.chart b p) ^ 2 * roundAreaWeight2 p)
        (Icc (-5 : ℝ) 5 ×ˢ Icc (-5 : ℝ) 5) :=
      (((u.continuous_chart b).pow 2).mul contDiff_roundAreaWeight2.continuous).continuousOn
    obtain ⟨M, hM⟩ := hbdd_A.exists_bound_of_continuousOn hbound_cont
    have hmaj_int : IntegrableOn (fun _ : Pt2 => max M 0) A_big μ :=
      MeasureTheory.integrableOn_const
        (hs := ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hsub) hbdd_A.measure_lt_top))
    refine hmaj_int.mono' (hcont.aestronglyMeasurable hA_big_open.measurableSet) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hA_big_open.measurableSet] with p hp
    dsimp [g₂_raw]
    have hpsi_le1 : |psiStereo2 (stereoTransition2 p)| ≤ 1 := by
      rw [abs_of_nonneg (psiStereo2_nonneg _)]
      exact psiStereo2_le_one _
    have h1 := hM p (hsub hp)
    rw [Real.norm_eq_abs] at h1
    rw [mul_assoc, abs_mul]
    calc |psiStereo2 (stereoTransition2 p)| * |(u.chart b p) ^ 2 * roundAreaWeight2 p|
        ≤ 1 * max M 0 := mul_le_mul hpsi_le1 (h1.trans (le_max_left M 0)) (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hg₂_ind_int : Integrable (Set.indicator A_big g₂_raw) μ :=
    (MeasureTheory.integrable_indicator_iff hA_big_open.measurableSet).mpr hg₂_int_A
  have hB3_meas : MeasurableSet B3 := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have hu_int_B3 : IntegrableOn (fun p : Pt2 => (u.chart b p) ^ 2) B3 μ :=
    ((u.continuous_chart b).pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hstep1 :
      (∫ p in B3, (u.chart b p) ^ 2 ∂μ) ≤
      100 * (∫ p : Pt2, g₁ p ∂μ) + 100 * (∫ p in A_big, g₂_raw p ∂μ) := by
    have hle_B3 :
        (∫ p in B3, (u.chart b p) ^ 2 ∂μ) ≤
        ∫ p in B3, (100 * g₁ p + 100 * Set.indicator A_big g₂_raw p) ∂μ := by
      refine MeasureTheory.setIntegral_mono_on hu_int_B3
        ((hg₁_int.const_mul 100).add (hg₂_ind_int.const_mul 100)).integrableOn hB3_meas hpart_le
    have hle_univ :
        (∫ p in B3, (100 * g₁ p + 100 * Set.indicator A_big g₂_raw p) ∂μ) ≤
        ∫ p : Pt2, (100 * g₁ p + 100 * Set.indicator A_big g₂_raw p) ∂μ := by
      refine MeasureTheory.setIntegral_le_integral
        ((hg₁_int.const_mul 100).add (hg₂_ind_int.const_mul 100))
        (Filter.Eventually.of_forall fun p => ?_)
      have h1 : 0 ≤ g₁ p := mul_nonneg (mul_nonneg (psiStereo2_nonneg p)
        (by simp [SmoothSphereFn.mul_chart, mul_self_nonneg])) (le_of_lt (roundAreaWeight2_pos p))
      have h2 : 0 ≤ Set.indicator A_big g₂_raw p := Set.indicator_nonneg (fun q _ =>
        mul_nonneg (mul_nonneg (psiStereo2_nonneg _) (sq_nonneg _))
          (le_of_lt (roundAreaWeight2_pos q))) p
      dsimp only [Pi.zero_apply]
      linarith
    rw [MeasureTheory.integral_add (hg₁_int.const_mul 100) (hg₂_ind_int.const_mul 100),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_indicator hA_big_open.measurableSet] at hle_univ
    exact hle_B3.trans hle_univ
  have himg2 : stereoTransition2 '' A_big = A_img := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
      refine ⟨?_, ?_⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hp.1] : 0 < normSq2 p)]; linarith [hp.1]
    · intro hq
      have hne : normSq2 q ≠ 0 := ne_of_gt (by linarith [hq.1])
      refine ⟨stereoTransition2 q, ⟨?_, ?_⟩, stereoTransition2_involutive hne⟩
      · rw [normSq2_stereoTransition2 hne, lt_div_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.2]
      · rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith [hq.1] : 0 < normSq2 q)]; linarith [hq.1]
  have hinj2 : Set.InjOn stereoTransition2 A_big := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hne₁ : normSq2 p₁ ≠ 0 := ne_of_gt (by linarith [hp₁.1])
    have hne₂ : normSq2 p₂ ≠ 0 := ne_of_gt (by linarith [hp₂.1])
    rw [← stereoTransition2_involutive hne₁, heq, stereoTransition2_involutive hne₂]
  let g₁_opp : Pt2 → ℝ := fun q => psiStereo2 q * (u * u).chart (!b) q * roundAreaWeight2 q
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := μ) hA_big_open.measurableSet (f := stereoTransition2)
    (f' := stereoTransition2CLM)
    (fun p hp => (hasFDerivAt_stereoTransition2 (ne_of_gt (by linarith [hp.1]))).hasFDerivWithinAt)
    hinj2 g₁_opp
  rw [himg2] at hjac
  have hjac_eq : (∫ p in A_big, g₂_raw p ∂μ) = ∫ q in A_img, g₁_opp q ∂μ := by
    rw [hjac]
    refine MeasureTheory.setIntegral_congr_fun hA_big_open.measurableSet fun p hp => ?_
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith [hp.1])
    dsimp [g₂_raw, g₁_opp, smul_eq_mul]
    rw [abs_det_stereoTransition2CLM hne]
    have htr := u.transition_bool b hne
    simp only [SmoothSphereFn.mul_chart, htr, ← sq]
    have hw_tr :
        (1 / (normSq2 p) ^ 2) * roundAreaWeight2 (stereoTransition2 p) = roundAreaWeight2 p := by
      unfold roundAreaWeight2
      rw [normSq2_stereoTransition2 hne]
      have hd1 : (1 + normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_normSq2_ne_zero p)
      have hd2 : (1 + 1 / normSq2 p) ^ 2 ≠ 0 := by
        have : 0 < normSq2 p := by linarith [hp.1]
        positivity
      have hp2 : (normSq2 p) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp2 hd2) hd1]
      field_simp [hne]; ring
    linear_combination (psiStereo2 (stereoTransition2 p) * (u.chart b p) ^ 2) * hw_tr.symm
  have hstep2 : (∫ q in A_img, g₁_opp q ∂μ) ≤ ∫ q : Pt2, g₁_opp q ∂μ := by
    refine MeasureTheory.setIntegral_le_integral (integrable_psiStereo2_chart (u * u) (!b))
      (Filter.Eventually.of_forall fun q => ?_)
    exact mul_nonneg (mul_nonneg (psiStereo2_nonneg q)
      (by simp [SmoothSphereFn.mul_chart, mul_self_nonneg])) (le_of_lt (roundAreaWeight2_pos q))
  have hsum_int :
      (∫ p : Pt2, g₁ p ∂μ) + (∫ q : Pt2, g₁_opp q ∂μ) = sphereSobolevInner 0 u u := by
    unfold sphereSobolevInner sphereIntegral
    cases b <;> simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true]
    · exact add_comm _ _
    · rfl
  linarith

/-- Local `L²([-3, 3]²)` bound for arbitrary iterated planar derivatives of `u.chart b`. -/
lemma exists_integral_box3_iterPDeriv_sq_le (b : Bool) (dirs : List Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothSphereFn,
      (∫ p in Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, (iterPDeriv dirs (u.chart b) p) ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) ≤
      C * sphereSobolevInner dirs.length u u := by
  obtain ⟨m, c, α, hc_sm, hα_len, h_eq⟩ := exists_iterPDeriv_chart_killing_decomp b dirs
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hB3_meas : MeasurableSet B3 := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have h_cbdd : ∀ i : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ B3, (c i p) ^ 2 ≤ M := by
    intro i
    obtain ⟨M₀, hM₀⟩ := hB3_cpt.exists_bound_of_continuousOn ((hc_sm i).continuous.pow 2).continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun p hp => ?_⟩
    have h1 := hM₀ p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose M hM_nn hM using h_cbdd
  let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
  refine ⟨100 * (m : ℝ) * ∑ i : Fin m, M i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hM_nn i), fun u => ?_⟩
  have hpt : ∀ p ∈ B3,
      (iterPDeriv dirs (u.chart b) p) ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, M i * ((killWordL (α i) u).chart b p) ^ 2 := by
    intro p hp
    rw [h_eq u p]
    let a : Fin m → ℝ := fun i => c i p * (killWordL (α i) u).chart b p
    have hcs : (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
      have h0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : (∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2) =
          2 * (m : ℝ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
        have h1 : ∀ i : Fin m, (∑ j : Fin m, (a i - a j) ^ 2) =
            (m : ℝ) * (a i) ^ 2 - a i * (2 * ∑ j : Fin m, a j) + ∑ j : Fin m, (a j) ^ 2 := by
          intro i
          have hsub : ∀ j : Fin m, (a i - a j) ^ 2 =
              (a i) ^ 2 - a i * (2 * a j) + (a j) ^ 2 := fun j => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg m))
    dsimp [a]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hM i p hp) (sq_nonneg _)
  have hint_lhs : IntegrableOn (fun p => (iterPDeriv dirs (u.chart b) p) ^ 2) B3 μ :=
    ((contDiff_smooth_iterPDeriv dirs (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hint_term : ∀ i : Fin m,
      IntegrableOn (fun p => M i * ((killWordL (α i) u).chart b p) ^ 2) B3 μ := fun i =>
    ((contDiff_const.mul (((killWordL (α i) u).smooth b).pow 2)).continuous).continuousOn.integrableOn_compact hB3_cpt
  have hint_rhs : IntegrableOn
      (fun p => (m : ℝ) * ∑ i : Fin m, M i * ((killWordL (α i) u).chart b p) ^ 2) B3 μ := by
    have hsum : IntegrableOn (fun p => ∑ i : Fin m, M i * ((killWordL (α i) u).chart b p) ^ 2) B3 μ := by
      change Integrable _ (μ.restrict B3)
      exact integrable_finsetSum _ fun i _ => hint_term i
    exact hsum.const_mul (m : ℝ)
  have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs hB3_meas hpt
  refine hmono.trans ?_
  rw [MeasureTheory.integral_const_mul, integral_finsetSum _ fun i _ => hint_term i]
  have hsum_le :
      ∑ i : Fin m, (∫ p in B3, M i * ((killWordL (α i) u).chart b p) ^ 2 ∂μ) ≤
      ∑ i : Fin m, M i * (100 * sphereSobolevInner dirs.length u u) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hM_nn i)
    calc (∫ p in B3, ((killWordL (α i) u).chart b p) ^ 2 ∂μ)
        ≤ 100 * sphereSobolevInner 0 (killWordL (α i) u) (killWordL (α i) u) :=
          integral_box3_chart_sq_le b (killWordL (α i) u)
      _ ≤ 100 * sphereSobolevInner (α i).length u u :=
          mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_le (α i) u) (by norm_num)
      _ ≤ 100 * sphereSobolevInner dirs.length u u :=
          mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (hα_len i) u) (by norm_num)
  calc (m : ℝ) * ∑ i : Fin m, (∫ p in B3, M i * ((killWordL (α i) u).chart b p) ^ 2 ∂μ)
      ≤ (m : ℝ) * ∑ i : Fin m, M i * (100 * sphereSobolevInner dirs.length u u) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg m)
    _ = (100 * (m : ℝ) * ∑ i : Fin m, M i) * sphereSobolevInner dirs.length u u := by
        rw [← Finset.sum_mul]; ring

/-- 1D smooth box cutoff `χ₁(t)` equal to `1` on `[-2, 2]` and `0` on `(-∞, -5/2] ∪ [5/2, ∞)`. -/
noncomputable def boxCutoff1 (t : ℝ) : ℝ :=
  Real.smoothTransition (5 - 2 * t) * Real.smoothTransition (2 * t + 5)

/-- 2D smooth box cutoff `χ₂(x, y) = χ₁(x) χ₁(y)` equal to `1` on `[-2, 2]²` and `0` outside `(-5/2, 5/2)²`. -/
noncomputable def boxCutoff2 (p : Pt2) : ℝ :=
  boxCutoff1 p.1 * boxCutoff1 p.2

lemma contDiff_boxCutoff1 : ContDiff ℝ smoothOrder boxCutoff1 := by
  unfold boxCutoff1
  exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))

lemma contDiff_boxCutoff2 : ContDiff ℝ smoothOrder boxCutoff2 :=
  (contDiff_boxCutoff1.comp contDiff_fst).mul (contDiff_boxCutoff1.comp contDiff_snd)

lemma boxCutoff1_eq_one {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : boxCutoff1 t = 1 := by
  unfold boxCutoff1
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.2]),
      Real.smoothTransition.one_of_one_le (by linarith [ht.1]), one_mul]

lemma boxCutoff1_eq_zero_of_le {t : ℝ} (ht : t ≤ -5 / 2) : boxCutoff1 t = 0 := by
  unfold boxCutoff1
  rw [Real.smoothTransition.zero_of_nonpos (show 2 * t + 5 ≤ 0 by linarith), mul_zero]

lemma boxCutoff2_eq_one {p : Pt2} (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    boxCutoff2 p = 1 := by
  unfold boxCutoff2
  rw [boxCutoff1_eq_one hp.1, boxCutoff1_eq_one hp.2, one_mul]

/-- 2D rectangle FTC + Cauchy–Schwarz inequality: for any `C^∞` function `G : Pt2 → ℝ` supported
inside `{x > -5/2 ∧ y > -5/2}`, `|G(p)|² ≤ 36 * ∫_{[-3, 3]²} (∂_Y ∂_X G)²` for all `p ∈ [-2, 2]²`. -/
lemma sq_le_36_mul_integral_box3_pderivY_pderivX_sq {G : Pt2 → ℝ}
    (hG_sm : ContDiff ℝ smoothOrder G)
    (hG_left : ∀ p : Pt2, p.1 ≤ -5 / 2 → G p = 0)
    (hG_bot : ∀ p : Pt2, p.2 ≤ -5 / 2 → G p = 0)
    {p₀ : Pt2} (hp₀ : p₀ ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    (G p₀) ^ 2 ≤
      36 * ∫ p in Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, (pderivY (pderivX G) p) ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hdX_bot : ∀ x : ℝ, pderivX G (x, -3) = 0 := by
    intro x
    have hopen : IsOpen {q : Pt2 | q.2 < -5 / 2} := isOpen_lt continuous_snd continuous_const
    have hev : G =ᶠ[𝓝 (x, (-3 : ℝ))] fun _ : Pt2 => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by norm_num : ((x, (-3 : ℝ)) : Pt2).2 < -5 / 2)] with q hq
      exact hG_bot q (le_of_lt hq)
    unfold pderivX
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, fderiv_const_apply]; simp
  have hdiffG : Differentiable ℝ G := hG_sm.differentiable (by simp [smoothOrder])
  have hdiffGX : Differentiable ℝ (pderivX G) :=
    (contDiff_smooth_pderivX hG_sm).differentiable (by simp [smoothOrder])
  have hcontGXY : Continuous (pderivY (pderivX G)) :=
    (contDiff_smooth_pderivY (contDiff_smooth_pderivX hG_sm)).continuous
  have hftc1 : G p₀ = ∫ x in (-3 : ℝ)..p₀.1, pderivX G (x, p₀.2) := by
    have hcont : Continuous (fun x : ℝ => pderivX G (x, p₀.2)) :=
      (contDiff_smooth_pderivX hG_sm).continuous.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_pderivX (hdiffG (x, p₀.2)))
      (hcont.intervalIntegrable _ _)]
    rw [hG_left (-3, p₀.2) (by dsimp; norm_num), sub_zero]
  have hftc2 : ∀ x : ℝ, pderivX G (x, p₀.2) =
      ∫ y in (-3 : ℝ)..p₀.2, pderivY (pderivX G) (x, y) := by
    intro x
    have hcont : Continuous (fun y : ℝ => pderivY (pderivX G) (x, y)) :=
      hcontGXY.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_pderivY (hdiffGX (x, y)))
      (hcont.intervalIntegrable _ _)]
    rw [hdX_bot x, sub_zero]
  have h1d_cs : ∀ {b : ℝ} {φ : ℝ → ℝ}, -3 ≤ b → b ≤ 3 → Continuous φ →
      (∫ t in (-3 : ℝ)..b, φ t) ^ 2 ≤ 6 * ∫ t in Icc (-3 : ℝ) 3, (φ t) ^ 2 := by
    intro b φ hb1 hb2 hφ
    have hint_sq_all : IntegrableOn (fun t => (φ t) ^ 2) (Icc (-3 : ℝ) 3) :=
      (hφ.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    by_cases hbeq : b = -3
    · subst hbeq
      rw [intervalIntegral.integral_same, sq, mul_zero]
      exact mul_nonneg (by norm_num) (MeasureTheory.setIntegral_nonneg measurableSet_Icc
        fun t _ => sq_nonneg (φ t))
    · have hgt : -3 < b := lt_of_le_of_ne hb1 (Ne.symm hbeq)
      let L : ℝ := b - (-3)
      have hL_pos : 0 < L := by dsimp [L]; linarith
      have hL_le6 : L ≤ 6 := by dsimp [L]; linarith
      let I : ℝ := ∫ t in (-3 : ℝ)..b, φ t
      have hnn : 0 ≤ ∫ t in (-3 : ℝ)..b, (φ t - I / L) ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hgt) fun t _ => sq_nonneg _
      let f₁ : ℝ → ℝ := fun s => (φ s) ^ 2
      let f₂ : ℝ → ℝ := fun s => (-2 * (I / L)) * φ s
      let f₃ : ℝ → ℝ := fun _ => (I / L) ^ 2
      have hexp : ∀ t : ℝ, (φ t - I / L) ^ 2 = f₁ t + (f₂ t + f₃ t) := fun t => by
        dsimp [f₁, f₂, f₃]; ring
      have hi1 : IntervalIntegrable f₁ volume (-3) b :=
        (hφ.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable f₂ volume (-3) b :=
        (hφ.const_mul _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable f₃ volume (-3) b :=
        continuous_const.intervalIntegrable _ _
      simp_rw [hexp] at hnn
      rw [intervalIntegral.integral_add hi1 (hi2.add hi3),
          intervalIntegral.integral_add hi2 hi3] at hnn
      dsimp only [f₁, f₂, f₃] at hnn
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul] at hnn
      have hsimp : (-2 * (I / L)) * I + L * (I / L) ^ 2 = -(I ^ 2 / L) := by
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        field_simp [hL_ne]; ring
      change 0 ≤ (∫ t in (-3 : ℝ)..b, (φ t) ^ 2) + ((-2 * (I / L)) * I + L * (I / L) ^ 2) at hnn
      rw [hsimp] at hnn
      have hI_le : I ^ 2 ≤ L * ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := by
        have hdiv : I ^ 2 / L ≤ ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := by linarith
        rwa [div_le_iff₀ hL_pos, mul_comm] at hdiv
      have hsub_int : (∫ t in (-3 : ℝ)..b, (φ t) ^ 2) ≤ ∫ t in Icc (-3 : ℝ) 3, (φ t) ^ 2 := by
        rw [intervalIntegral.integral_of_le hb1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_mono_set hint_sq_all
          (Filter.Eventually.of_forall fun t => sq_nonneg (φ t))
          (Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hb2⟩)
      have hint_nn : 0 ≤ ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 :=
        intervalIntegral.integral_nonneg hb1 fun t _ => sq_nonneg _
      calc I ^ 2 ≤ L * ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := hI_le
        _ ≤ 6 * ∫ t in (-3 : ℝ)..b, (φ t) ^ 2 := mul_le_mul_of_nonneg_right hL_le6 hint_nn
        _ ≤ 6 * ∫ t in Icc (-3 : ℝ) 3, (φ t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsub_int (by norm_num)
  have hp1_lo : -3 ≤ p₀.1 := by linarith [hp₀.1.1]
  have hp1_hi : p₀.1 ≤ 3 := by linarith [hp₀.1.2]
  have hp2_lo : -3 ≤ p₀.2 := by linarith [hp₀.2.1]
  have hp2_hi : p₀.2 ≤ 3 := by linarith [hp₀.2.2]
  have houter := h1d_cs (φ := fun x : ℝ => pderivX G (x, p₀.2)) hp1_lo hp1_hi
    ((contDiff_smooth_pderivX hG_sm).continuous.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => p₀.2)))
  rw [← hftc1] at houter
  have hinner : ∀ x : ℝ,
      (pderivX G (x, p₀.2)) ^ 2 ≤ 6 * ∫ y in Icc (-3 : ℝ) 3, (pderivY (pderivX G) (x, y)) ^ 2 := by
    intro x
    rw [hftc2 x]
    exact h1d_cs hp2_lo hp2_hi (hcontGXY.comp (continuous_const.prodMk continuous_id))
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hGXY_int : IntegrableOn (fun p : Pt2 => (pderivY (pderivX G) p) ^ 2) B3
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hcontGXY.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hprod_int : Integrable (fun p : Pt2 => (pderivY (pderivX G) p) ^ 2)
      (((volume : Measure ℝ).restrict (Icc (-3 : ℝ) 3)).prod
        ((volume : Measure ℝ).restrict (Icc (-3 : ℝ) 3))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hGXY_int
  have hprod_eq :
      (∫ x in Icc (-3 : ℝ) 3, ∫ y in Icc (-3 : ℝ) 3, (pderivY (pderivX G) (x, y)) ^ 2) =
      ∫ p in B3, (pderivY (pderivX G) p) ^ 2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    dsimp [B3]
    rw [← MeasureTheory.Measure.prod_restrict]
    exact (MeasureTheory.integral_prod (fun p : Pt2 => (pderivY (pderivX G) p) ^ 2) hprod_int).symm
  have hRHS_int : IntegrableOn
      (fun x : ℝ => 6 * ∫ y in Icc (-3 : ℝ) 3, (pderivY (pderivX G) (x, y)) ^ 2)
      (Icc (-3 : ℝ) 3) :=
    (hprod_int.integral_prod_left).const_mul 6
  have hLHS_int : IntegrableOn (fun x : ℝ => (pderivX G (x, p₀.2)) ^ 2) (Icc (-3 : ℝ) 3) :=
    (((contDiff_smooth_pderivX hG_sm).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hmono := MeasureTheory.setIntegral_mono_on hLHS_int hRHS_int measurableSet_Icc
    (fun x _ => hinner x)
  rw [MeasureTheory.integral_const_mul, hprod_eq] at hmono
  linarith

/-- **2D Sobolev Embedding Bound on `[-2, 2]²`**:
For every chart `b : Bool` and every partial-derivative multi-index `dirs : List Bool`,
there exists `C ≥ 0` such that for all `u ∈ SmoothSphereFn` and all `p ∈ [-2, 2]²`,
`|iterPDeriv dirs (u.chart b) p| ≤ C * ‖smoothToSphereH (dirs.length + 2) u‖`. -/
theorem exists_iterPDeriv_box2_sobolev_bound (b : Bool) (dirs : List Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothSphereFn), ∀ p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      |iterPDeriv dirs (u.chart b) p| ≤
        C * ‖smoothToSphereH (dirs.length + 2) u‖ := by
  let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
  have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
  have hB3_meas : MeasurableSet B3 := (isClosed_Icc.prod isClosed_Icc).measurableSet
  obtain ⟨M00, hM00⟩ := hB3_cpt.exists_bound_of_continuousOn
    ((contDiff_smooth_pderivY (contDiff_smooth_pderivX contDiff_boxCutoff2)).continuous.pow 2).continuousOn
  obtain ⟨M10, hM10⟩ := hB3_cpt.exists_bound_of_continuousOn
    ((contDiff_smooth_pderivY contDiff_boxCutoff2).continuous.pow 2).continuousOn
  obtain ⟨M01, hM01⟩ := hB3_cpt.exists_bound_of_continuousOn
    ((contDiff_smooth_pderivX contDiff_boxCutoff2).continuous.pow 2).continuousOn
  obtain ⟨M11, hM11⟩ := hB3_cpt.exists_bound_of_continuousOn
    (contDiff_boxCutoff2.continuous.pow 2).continuousOn
  let K_cut : ℝ := max 0 (max (max M00 M10) (max M01 M11))
  have hK_nn : 0 ≤ K_cut := le_max_left 0 _
  obtain ⟨C00, hC00_nn, hC00⟩ := exists_integral_box3_iterPDeriv_sq_le b dirs
  obtain ⟨C10, hC10_nn, hC10⟩ := exists_integral_box3_iterPDeriv_sq_le b (true :: dirs)
  obtain ⟨C01, hC01_nn, hC01⟩ := exists_integral_box3_iterPDeriv_sq_le b (false :: dirs)
  obtain ⟨C11, hC11_nn, hC11⟩ := exists_integral_box3_iterPDeriv_sq_le b (false :: true :: dirs)
  let C_tot : ℝ := 36 * (4 * K_cut * (C00 + C10 + C01 + C11))
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  refine ⟨Real.sqrt C_tot, Real.sqrt_nonneg _, fun u p₀ hp₀ => ?_⟩
  let g : Pt2 → ℝ := iterPDeriv dirs (u.chart b)
  have hg_sm : ContDiff ℝ smoothOrder g := contDiff_smooth_iterPDeriv dirs (u.smooth b)
  let G : Pt2 → ℝ := fun p => boxCutoff2 p * g p
  have hG_sm : ContDiff ℝ smoothOrder G := contDiff_boxCutoff2.mul hg_sm
  have hG_p₀ : G p₀ = g p₀ := by dsimp [G]; rw [boxCutoff2_eq_one hp₀, one_mul]
  have hftc := sq_le_36_mul_integral_box3_pderivY_pderivX_sq hG_sm
    (fun p hp => by dsimp [G, boxCutoff2]; rw [boxCutoff1_eq_zero_of_le hp]; ring)
    (fun p hp => by dsimp [G, boxCutoff2]; rw [boxCutoff1_eq_zero_of_le hp]; ring)
    hp₀
  rw [hG_p₀] at hftc
  have hleib : ∀ p : Pt2,
      pderivY (pderivX G) p =
        pderivY (pderivX boxCutoff2) p * g p +
        pderivY boxCutoff2 p * iterPDeriv (true :: dirs) (u.chart b) p +
        pderivX boxCutoff2 p * iterPDeriv (false :: dirs) (u.chart b) p +
        boxCutoff2 p * iterPDeriv (false :: true :: dirs) (u.chart b) p := by
    intro p
    have hd_c : Differentiable ℝ boxCutoff2 :=
      contDiff_boxCutoff2.differentiable (by simp [smoothOrder])
    have hd_cX : Differentiable ℝ (pderivX boxCutoff2) :=
      (contDiff_smooth_pderivX contDiff_boxCutoff2).differentiable (by simp [smoothOrder])
    have hd_g : Differentiable ℝ g := hg_sm.differentiable (by simp [smoothOrder])
    have hd_gX : Differentiable ℝ (pderivX g) :=
      (contDiff_smooth_pderivX hg_sm).differentiable (by simp [smoothOrder])
    have hGX : pderivX G = fun q => pderivX boxCutoff2 q * g q + boxCutoff2 q * pderivX g q := by
      ext q; exact pderivX_mul (hd_c q) (hd_g q)
    rw [hGX, pderivY_add ((hd_cX p).fun_mul (hd_g p)) ((hd_c p).fun_mul (hd_gX p)),
        pderivY_mul (hd_cX p) (hd_g p), pderivY_mul (hd_c p) (hd_gX p)]
    dsimp [g, iterPDeriv, pderivDir]
    ring
  let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hpt_sq : ∀ p ∈ B3,
      (pderivY (pderivX G) p) ^ 2 ≤
        4 * K_cut * ((g p) ^ 2 +
          (iterPDeriv (true :: dirs) (u.chart b) p) ^ 2 +
          (iterPDeriv (false :: dirs) (u.chart b) p) ^ 2 +
          (iterPDeriv (false :: true :: dirs) (u.chart b) p) ^ 2) := by
    intro p hp
    rw [hleib p]
    have h00 : (pderivY (pderivX boxCutoff2) p) ^ 2 ≤ K_cut := by
      have h1 := hM00 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_left M00 M10).trans (le_max_left _ _)).trans (le_max_right 0 _))
    have h10 : (pderivY boxCutoff2 p) ^ 2 ≤ K_cut := by
      have h1 := hM10 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_right M00 M10).trans (le_max_left _ _)).trans (le_max_right 0 _))
    have h01 : (pderivX boxCutoff2 p) ^ 2 ≤ K_cut := by
      have h1 := hM01 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_left M01 M11).trans (le_max_right _ _)).trans (le_max_right 0 _))
    have h11 : (boxCutoff2 p) ^ 2 ≤ K_cut := by
      have h1 := hM11 p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1.trans (((le_max_right M01 M11).trans (le_max_right _ _)).trans (le_max_right 0 _))
    let a₁ := pderivY (pderivX boxCutoff2) p * g p
    let a₂ := pderivY boxCutoff2 p * iterPDeriv (true :: dirs) (u.chart b) p
    let a₃ := pderivX boxCutoff2 p * iterPDeriv (false :: dirs) (u.chart b) p
    let a₄ := boxCutoff2 p * iterPDeriv (false :: true :: dirs) (u.chart b) p
    have h4sq : (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
                 sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
    refine h4sq.trans ?_
    have hb1 : a₁ ^ 2 ≤ K_cut * (g p) ^ 2 := by
      dsimp [a₁]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h00 (sq_nonneg _)
    have hb2 : a₂ ^ 2 ≤ K_cut * (iterPDeriv (true :: dirs) (u.chart b) p) ^ 2 := by
      dsimp [a₂]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
    have hb3 : a₃ ^ 2 ≤ K_cut * (iterPDeriv (false :: dirs) (u.chart b) p) ^ 2 := by
      dsimp [a₃]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h01 (sq_nonneg _)
    have hb4 : a₄ ^ 2 ≤ K_cut * (iterPDeriv (false :: true :: dirs) (u.chart b) p) ^ 2 := by
      dsimp [a₄]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
    linarith
  let q₀₀ : Pt2 → ℝ := fun q => (g q) ^ 2
  let q₁₀ : Pt2 → ℝ := fun q => (iterPDeriv (true :: dirs) (u.chart b) q) ^ 2
  let q₀₁ : Pt2 → ℝ := fun q => (iterPDeriv (false :: dirs) (u.chart b) q) ^ 2
  let q₁₁ : Pt2 → ℝ := fun q => (iterPDeriv (false :: true :: dirs) (u.chart b) q) ^ 2
  have hi_lhs : IntegrableOn (fun p => (pderivY (pderivX G) p) ^ 2) B3 μ :=
    ((contDiff_smooth_pderivY (contDiff_smooth_pderivX hG_sm)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi00 : IntegrableOn q₀₀ B3 μ :=
    (hg_sm.continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi10 : IntegrableOn q₁₀ B3 μ :=
    ((contDiff_smooth_iterPDeriv (true :: dirs) (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi01 : IntegrableOn q₀₁ B3 μ :=
    ((contDiff_smooth_iterPDeriv (false :: dirs) (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi11 : IntegrableOn q₁₁ B3 μ :=
    ((contDiff_smooth_iterPDeriv (false :: true :: dirs) (u.smooth b)).continuous.pow 2).continuousOn.integrableOn_compact hB3_cpt
  have hi00_10 : IntegrableOn (fun p => q₀₀ p + q₁₀ p) B3 μ := hi00.add hi10
  have hi00_10_01 : IntegrableOn (fun p => (q₀₀ p + q₁₀ p) + q₀₁ p) B3 μ := hi00_10.add hi01
  have hi_sum : IntegrableOn (fun p => ((q₀₀ p + q₁₀ p) + q₀₁ p) + q₁₁ p) B3 μ :=
    hi00_10_01.add hi11
  have hi_rhs : IntegrableOn
      (fun p => 4 * K_cut * (((q₀₀ p + q₁₀ p) + q₀₁ p) + q₁₁ p)) B3 μ :=
    hi_sum.const_mul (4 * K_cut)
  have hint_mono := MeasureTheory.setIntegral_mono_on hi_lhs hi_rhs hB3_meas (fun p hp => by
    dsimp only [q₀₀, q₁₀, q₀₁, q₁₁]; exact hpt_sq p hp)
  rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hi00_10_01 hi11,
      MeasureTheory.integral_add hi00_10 hi01,
      MeasureTheory.integral_add hi00 hi10] at hint_mono
  dsimp only [q₀₀, q₁₀, q₀₁, q₁₁] at hint_mono
  have hm00 : (∫ p in B3, (g p) ^ 2 ∂μ) ≤ C00 * sphereSobolevInner (dirs.length + 2) u u :=
    (hC00 u).trans (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (by omega) u) hC00_nn)
  have hm10 : (∫ p in B3, (iterPDeriv (true :: dirs) (u.chart b) p) ^ 2 ∂μ) ≤
      C10 * sphereSobolevInner (dirs.length + 2) u u :=
    (hC10 u).trans (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (by simp) u) hC10_nn)
  have hm01 : (∫ p in B3, (iterPDeriv (false :: dirs) (u.chart b) p) ^ 2 ∂μ) ≤
      C01 * sphereSobolevInner (dirs.length + 2) u u :=
    (hC01 u).trans (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono (by simp) u) hC01_nn)
  have hm11 : (∫ p in B3, (iterPDeriv (false :: true :: dirs) (u.chart b) p) ^ 2 ∂μ) ≤
      C11 * sphereSobolevInner (dirs.length + 2) u u :=
    hC11 u
  have hsq_final : (g p₀) ^ 2 ≤ C_tot * sphereSobolevInner (dirs.length + 2) u u := by
    dsimp [C_tot]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hC_tot_nn, ← norm_smoothToSphereH] at hsqrt
  exact hsqrt

/-- Fixed uniform constant `sobolevBox2Const b dirs ≥ 0` bounding `|iterPDeriv dirs (u.chart b) p|`
on `[-2, 2]²` by `sobolevBox2Const b dirs * ‖smoothToSphereH (dirs.length + 2) u‖`. -/
noncomputable def sobolevBox2Const (b : Bool) (dirs : List Bool) : ℝ :=
  (exists_iterPDeriv_box2_sobolev_bound b dirs).choose

lemma sobolevBox2Const_nonneg (b : Bool) (dirs : List Bool) :
    0 ≤ sobolevBox2Const b dirs :=
  (exists_iterPDeriv_box2_sobolev_bound b dirs).choose_spec.1

lemma abs_iterPDeriv_le_sobolevBox2Const (b : Bool) (dirs : List Bool)
    (u : SmoothSphereFn) {p : Pt2} (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    |iterPDeriv dirs (u.chart b) p| ≤
      sobolevBox2Const b dirs * ‖smoothToSphereH (dirs.length + 2) u‖ :=
  (exists_iterPDeriv_box2_sobolev_bound b dirs).choose_spec.2 u p hp

/-- Linear functional `u ↦ iterPDeriv dirs (u.chart b) p` on `SmoothSphereFn`. -/
def iterPDerivEvalLM (dirs : List Bool) (b : Bool) (p : Pt2) : SmoothSphereFn →ₗ[ℝ] ℝ := by
  induction dirs generalizing p with
  | nil =>
    exact
      { toFun := fun u => u.chart b p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  | cons d dirs _ =>
    exact
      { toFun := fun u => iterPDeriv (d :: dirs) (u.chart b) p
        map_add' := fun u₁ u₂ => by
          have hadd_sm : ∀ (dirs' : List Bool) (q : Pt2),
              iterPDeriv dirs' ((u₁ + u₂).chart b) q =
                iterPDeriv dirs' (u₁.chart b) q + iterPDeriv dirs' (u₂.chart b) q := by
            intro dirs'
            induction dirs' with
            | nil => intro q; rfl
            | cons d' ds ih =>
              intro q
              simp only [iterPDeriv]
              have hfun : iterPDeriv ds ((u₁ + u₂).chart b) =
                  fun z => iterPDeriv ds (u₁.chart b) z + iterPDeriv ds (u₂.chart b) z :=
                funext ih
              rw [hfun]
              exact pderivDir_add d'
                ((contDiff_smooth_iterPDeriv ds (u₁.smooth b)).differentiable (by simp [smoothOrder]) q)
                ((contDiff_smooth_iterPDeriv ds (u₂.smooth b)).differentiable (by simp [smoothOrder]) q)
          exact hadd_sm (d :: dirs) p
        map_smul' := fun c u => by
          have hsmul_sm : ∀ (dirs' : List Bool) (q : Pt2),
              iterPDeriv dirs' ((c • u).chart b) q =
                c * iterPDeriv dirs' (u.chart b) q := by
            intro dirs'
            induction dirs' with
            | nil => intro q; rfl
            | cons d' ds ih =>
              intro q
              simp only [iterPDeriv, RingHom.id_apply, smul_eq_mul]
              have hfun : iterPDeriv ds ((c • u).chart b) =
                  fun z => c * iterPDeriv ds (u.chart b) z :=
                funext ih
              rw [hfun]
              have hm := pderivDir_mul d' (differentiableAt_const c)
                ((contDiff_smooth_iterPDeriv ds (u.smooth b)).differentiable (by simp [smoothOrder]) q)
              have hc0 : pderivDir d' (fun _ : Pt2 => c) q = 0 := by
                cases d' <;> simp [pderivDir, pderivX_const, pderivY_const]
              rw [hc0, zero_mul, zero_add] at hm
              exact hm
          simpa using hsmul_sm (d :: dirs) p }

@[simp] lemma iterPDerivEvalLM_apply (dirs : List Bool) (b : Bool) (p : Pt2) (u : SmoothSphereFn) :
    iterPDerivEvalLM dirs b p u = iterPDeriv dirs (u.chart b) p := by
  cases dirs <;> rfl

/-- Continuous linear evaluation functional `u ↦ (∂^{dirs} u_b)(p)` on `SphereH s`
for `dirs.length + 2 ≤ s` and `p ∈ [-2, 2]²`. -/
noncomputable def evalIterPDerivCLM (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (b : Bool) (p : Pt2) (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    SphereH s →L[ℝ] ℝ :=
  let valLM : SpherePreH (dirs.length + 2) →ₗ[ℝ] SmoothSphereFn :=
    { toFun := SpherePreH.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let preLM : SpherePreH (dirs.length + 2) →ₗ[ℝ] ℝ :=
    (iterPDerivEvalLM dirs b p).comp valLM
  let preCLM : SpherePreH (dirs.length + 2) →L[ℝ] ℝ :=
    preLM.mkContinuous (sobolevBox2Const b dirs) fun u => by
      rw [Real.norm_eq_abs]
      have hval : preLM u = iterPDeriv dirs (u.val.chart b) p := by
        dsimp [preLM, valLM]; simp
      rw [hval]
      have h1 := abs_iterPDeriv_le_sobolevBox2Const b dirs u.val hp
      have hnorm : ‖smoothToSphereH (dirs.length + 2) u.val‖ = ‖u‖ :=
        (preToSphereHLI (dirs.length + 2)).norm_map u
      rwa [hnorm] at h1
  let baseCLM : SphereH (dirs.length + 2) →L[ℝ] ℝ :=
    preCLM.extend
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2))
  baseCLM.comp (sphereIncl s (dirs.length + 2) hs)

@[simp] lemma evalIterPDerivCLM_smooth (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (b : Bool) (p : Pt2) (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) (f : SmoothSphereFn) :
    evalIterPDerivCLM s dirs hs b p hp (smoothToSphereH s f) =
      iterPDeriv dirs (f.chart b) p := by
  unfold evalIterPDerivCLM
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [sphereIncl_smooth]
  have hd : DenseRange
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2)) :=
    UniformSpace.Completion.denseRange_coe
  have hui : IsUniformInducing
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2)) :=
    UniformSpace.Completion.isUniformInducing_coe _
  have hcoe : smoothToSphereH (dirs.length + 2) f =
      (UniformSpace.Completion.toComplL :
        SpherePreH (dirs.length + 2) →L[ℝ] SphereH (dirs.length + 2)) ⟨f⟩ := rfl
  rw [hcoe, ContinuousLinearMap.extend_eq _ hd hui]
  simp

lemma abs_evalIterPDerivCLM_le (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (b : Bool) (p : Pt2) (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) (u : SphereH s) :
    |evalIterPDerivCLM s dirs hs b p hp u| ≤ sobolevBox2Const b dirs * ‖u‖ := by
  let L := evalIterPDerivCLM s dirs hs b p hp
  refine le_of_smoothToSphereH_le (continuous_abs.comp L.continuous)
    (continuous_const.mul continuous_norm) (fun f => ?_) u
  dsimp [L]
  rw [evalIterPDerivCLM_smooth]
  refine (abs_iterPDeriv_le_sobolevBox2Const b dirs f hp).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sobolevBox2Const_nonneg b dirs)
  rw [← sphereIncl_smooth s (dirs.length + 2) hs f]
  exact norm_sphereIncl_le s (dirs.length + 2) hs (smoothToSphereH s f)

/-- Global two-chart pointwise evaluation `evalChartH s hs u b p` of `u ∈ SphereH s` (`s ≥ 2`),
defined directly by `evalIterPDerivCLM s [] hs b p` on `[-2, 2]²` (which contains `stereoDisk2 4`)
and by stereographic transition into `[-2, 2]²` outside `[-2, 2]²`. -/
noncomputable def evalChartH (s : ℕ) (hs : 2 ≤ s) (u : SphereH s) (b : Bool) (p : Pt2) : ℝ :=
  by
    classical
    exact if hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 then
      evalIterPDerivCLM s [] hs b p hp u
    else
      have hp_gt4 : 4 < normSq2 p := by
        by_contra hle
        exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
      have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      have htr_mem : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
        apply mem_box2_of_normSq2_le_four
        rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
        linarith
      evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_mem u

lemma evalChartH_eq_box (s : ℕ) (hs : 2 ≤ s) (u : SphereH s) (b : Bool)
    {p : Pt2} (hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :
    evalChartH s hs u b p = evalIterPDerivCLM s [] hs b p hp u := by
  unfold evalChartH
  split_ifs with h
  · rfl
  · exact absurd hp h

@[simp] lemma evalChartH_smooth (s : ℕ) (hs : 2 ≤ s) (f : SmoothSphereFn)
    (b : Bool) (p : Pt2) :
    evalChartH s hs (smoothToSphereH s f) b p = f.chart b p := by
  unfold evalChartH
  split_ifs with hp
  · simp [iterPDeriv]
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle
      exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    rw [evalIterPDerivCLM_smooth]
    dsimp [iterPDeriv]
    exact f.transition_bool b hne

lemma evalChartH_transition (s : ℕ) (hs : 2 ≤ s) (u : SphereH s)
    {p : Pt2} (hp1 : (1 / 4 : ℝ) ≤ normSq2 p) (hp2 : normSq2 p ≤ 4) :
    evalChartH s hs u false (stereoTransition2 p) = evalChartH s hs u true p := by
  have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
  have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := mem_box2_of_normSq2_le_four hp2
  have htr_box : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
    apply mem_box2_of_normSq2_le_four
    rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
    linarith
  let L₁ := evalIterPDerivCLM s [] hs false (stereoTransition2 p) htr_box
  let L₂ := evalIterPDerivCLM s [] hs true p hp_box
  rw [evalChartH_eq_box s hs u false htr_box, evalChartH_eq_box s hs u true hp_box]
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by
      dsimp [L₁, L₂]
      rw [evalIterPDerivCLM_smooth, evalIterPDerivCLM_smooth]
      dsimp [iterPDeriv]
      exact f.transition p hne)) u

/-- Open interior square `(-2, 2)² ⊂ [-2, 2]²` containing `stereoDisk2 4 = {X² + Y² < 4}`. -/
def openBox2 : Set Pt2 := Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2

lemma isOpen_openBox2 : IsOpen openBox2 := isOpen_Ioo.prod isOpen_Ioo

lemma openBox2_subset_box2 : openBox2 ⊆ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma stereoDisk2_four_subset_openBox2 : stereoDisk2 4 ⊆ openBox2 := by
  rintro ⟨x, y⟩ hxy
  unfold stereoDisk2 normSq2 at hxy; dsimp at hxy
  have hx : x ^ 2 < 2 ^ 2 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 < 2 ^ 2 := by nlinarith [sq_nonneg x]
  rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hx hy
  exact ⟨abs_lt.mp hx, abs_lt.mp hy⟩

/-- Pointwise evaluation of `iterPDeriv dirs` on `openBox2` for `u ∈ SphereH s` (`dirs.length + 2 ≤ s`). -/
noncomputable def evalIterOpenBox (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
    (u : SphereH s) (b : Bool) (p : Pt2) : ℝ :=
  by
    classical
    exact if hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 then
      evalIterPDerivCLM s dirs hs b p hp u
    else 0

lemma exists_smooth_seq_tendsto_sphereH {s : ℕ} (u : SphereH s) :
    ∃ f : ℕ → SmoothSphereFn,
      Filter.Tendsto (fun n => smoothToSphereH s (f n)) Filter.atTop (𝓝 u) := by
  have happrox : ∀ n : ℕ, ∃ fn : SmoothSphereFn,
      dist (smoothToSphereH s fn) u < 1 / ((n : ℝ) + 1) := by
    intro n
    have huniv : closure (Set.range (smoothToSphereH s)) = Set.univ :=
      (denseRange_smoothToSphereH s).closure_eq
    have hu : u ∈ closure (Set.range (smoothToSphereH s)) := by rw [huniv]; trivial
    obtain ⟨_, ⟨fn, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hu (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨fn, by rwa [dist_comm]⟩
  choose f hf using happrox
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨N₀, fun n hn => (hf n).trans ?_⟩
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
  have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  nlinarith

/-- Classical `C^m` smoothness and exact Fréchet derivative identification of `evalIterOpenBox`
on `openBox2 = (-2, 2)²` whenever `m + dirs.length + 2 ≤ s`. -/
theorem hasFDerivAt_and_contDiffOn_evalIterOpenBox :
    (∀ (s : ℕ) (dirs : List Bool) (hs1 : dirs.length + 3 ≤ s)
        (u : SphereH s) (b : Bool), ∀ p ∈ openBox2,
      HasFDerivAt (evalIterOpenBox s dirs (by omega) u b)
        ((evalIterOpenBox s (true :: dirs) hs1 u b p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (evalIterOpenBox s (false :: dirs) hs1 u b p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
    (∀ (m : ℕ) (s : ℕ) (dirs : List Bool) (hsm : m + dirs.length + 2 ≤ s)
        (u : SphereH s) (b : Bool),
      ContDiffOn ℝ (m : WithTop ℕ∞) (evalIterOpenBox s dirs (by omega) u b) openBox2) := by
  have h_unif : ∀ (s : ℕ) (dirs : List Bool) (hs : dirs.length + 2 ≤ s)
      (u : SphereH s) (b : Bool) (f : ℕ → SmoothSphereFn),
      Filter.Tendsto (fun n => smoothToSphereH s (f n)) Filter.atTop (𝓝 u) →
      TendstoUniformlyOn (fun n p => iterPDeriv dirs ((f n).chart b) p)
        (evalIterOpenBox s dirs hs u b) Filter.atTop openBox2 := by
    intro s dirs hs u b f hf_tend
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C := sobolevBox2Const b dirs + 1
    have hC_pos : 0 < C := by
      dsimp [C]; linarith [sobolevBox2Const_nonneg b dirs]
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hf_tend (ε / C) (div_pos hε hC_pos)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn p hp => ?_⟩
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := openBox2_subset_box2 hp
    have heval_eq : evalIterOpenBox s dirs hs u b p = evalIterPDerivCLM s dirs hs b p hp_box u := by
      unfold evalIterOpenBox
      split_ifs with h
      · rfl
      · exact absurd hp_box h
    rw [heval_eq, Real.dist_eq, ← evalIterPDerivCLM_smooth s dirs hs b p hp_box (f n),
        ← map_sub]
    have hbd := abs_evalIterPDerivCLM_le s dirs hs b p hp_box (u - smoothToSphereH s (f n))
    have hnorm_lt : ‖u - smoothToSphereH s (f n)‖ < ε / C := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hN₀ n hn
    calc |evalIterPDerivCLM s dirs hs b p hp_box (u - smoothToSphereH s (f n))|
        ≤ sobolevBox2Const b dirs * ‖u - smoothToSphereH s (f n)‖ := hbd
      _ ≤ C * ‖u - smoothToSphereH s (f n)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp [C]; linarith
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  have h_fderiv : ∀ (s : ℕ) (dirs : List Bool) (hs1 : dirs.length + 3 ≤ s)
      (u : SphereH s) (b : Bool), ∀ p ∈ openBox2,
      HasFDerivAt (evalIterOpenBox s dirs (by omega) u b)
        ((evalIterOpenBox s (true :: dirs) hs1 u b p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (evalIterOpenBox s (false :: dirs) hs1 u b p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro s dirs hs1 u b p hp
    obtain ⟨f, hf_tend⟩ := exists_smooth_seq_tendsto_sphereH u
    have hu0 := h_unif s dirs (by omega) u b f hf_tend
    have huX := h_unif s (true :: dirs) hs1 u b f hf_tend
    have huY := h_unif s (false :: dirs) hs1 u b f hf_tend
    let f' : ℕ → Pt2 → (Pt2 →L[ℝ] ℝ) := fun n q =>
      (iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let g' : Pt2 → (Pt2 →L[ℝ] ℝ) := fun q =>
      (evalIterOpenBox s (true :: dirs) hs1 u b q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (evalIterOpenBox s (false :: dirs) hs1 u b q) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hu_f' : TendstoUniformlyOn f' g' Filter.atTop openBox2 := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let B_clm : ℝ := ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ + ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ + 1
      have hB_pos : 0 < B_clm := by
        dsimp [B_clm]; positivity
      have hX_ev := Metric.tendstoUniformlyOn_iff.mp huX (ε / (2 * B_clm)) (by positivity)
      have hY_ev := Metric.tendstoUniformlyOn_iff.mp huY (ε / (2 * B_clm)) (by positivity)
      filter_upwards [hX_ev, hY_ev] with n hnX hnY q hq
      rw [dist_eq_norm]
      dsimp [f', g']
      have hrew :
          ((evalIterOpenBox s (true :: dirs) hs1 u b q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (evalIterOpenBox s (false :: dirs) hs1 u b q) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          ((iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (evalIterOpenBox s (true :: dirs) hs1 u b q -
            iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (evalIterOpenBox s (false :: dirs) hs1 u b q -
            iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        module
      rw [hrew]
      have hdX : |evalIterOpenBox s (true :: dirs) hs1 u b q -
          iterPDeriv (true :: dirs) ((f n).chart b) q| < ε / (2 * B_clm) := by
        simpa [Real.dist_eq] using hnX q hq
      have hdY : |evalIterOpenBox s (false :: dirs) hs1 u b q -
          iterPDeriv (false :: dirs) ((f n).chart b) q| < ε / (2 * B_clm) := by
        simpa [Real.dist_eq] using hnY q hq
      calc ‖(evalIterOpenBox s (true :: dirs) hs1 u b q -
              iterPDeriv (true :: dirs) ((f n).chart b) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (evalIterOpenBox s (false :: dirs) hs1 u b q -
              iterPDeriv (false :: dirs) ((f n).chart b) q) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
          ≤ |evalIterOpenBox s (true :: dirs) hs1 u b q -
              iterPDeriv (true :: dirs) ((f n).chart b) q| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            |evalIterOpenBox s (false :: dirs) hs1 u b q -
              iterPDeriv (false :: dirs) ((f n).chart b) q| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
                rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |evalIterOpenBox s (true :: dirs) hs1 u b q -
              iterPDeriv (true :: dirs) ((f n).chart b) q| * B_clm +
            |evalIterOpenBox s (false :: dirs) hs1 u b q -
              iterPDeriv (false :: dirs) ((f n).chart b) q| * B_clm := by
              refine add_le_add
                (mul_le_mul_of_nonneg_left (by dsimp [B_clm]; linarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ ℝ)]) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (by dsimp [B_clm]; linarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ ℝ)]) (abs_nonneg _))
        _ < (ε / (2 * B_clm)) * B_clm + (ε / (2 * B_clm)) * B_clm :=
              add_lt_add (mul_lt_mul_of_pos_right hdX hB_pos) (mul_lt_mul_of_pos_right hdY hB_pos)
        _ = ε := by
              have hne : B_clm ≠ 0 := ne_of_gt hB_pos
              field_simp [hne]; ring
    have hfn_deriv : ∀ (n : ℕ), ∀ q ∈ openBox2,
        HasFDerivAt (fun z => iterPDeriv dirs ((f n).chart b) z) (f' n q) q := by
      intro n q _
      have hd := (contDiff_smooth_iterPDeriv dirs ((f n).smooth b)).differentiable
        (by simp [smoothOrder]) q
      refine hd.hasFDerivAt.congr_fderiv <| ContinuousLinearMap.ext_iff.mpr fun v => ?_
      rw [fderiv_pt2_apply]
      simp [f', iterPDeriv, pderivDir]
      ring
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_openBox2 hu_f' hfn_deriv
      (fun q hq => hu0.tendsto_at hq) hp
  refine ⟨h_fderiv, ?_⟩
  intro m
  induction m with
  | zero =>
    intro s dirs hsm u b
    rw [Nat.cast_zero, contDiffOn_zero]
    obtain ⟨f, hf_tend⟩ := exists_smooth_seq_tendsto_sphereH u
    have hu0 := h_unif s dirs (by omega) u b f hf_tend
    exact hu0.continuousOn ((Filter.Eventually.of_forall fun n =>
      (contDiff_smooth_iterPDeriv dirs ((f n).smooth b)).continuous.continuousOn).frequently)
  | succ m ih =>
    intro s dirs hsm u b
    have hs1 : dirs.length + 3 ≤ s := by omega
    have hdiff_on : DifferentiableOn ℝ (evalIterOpenBox s dirs (by omega) u b) openBox2 :=
      fun q hq => (h_fderiv s dirs hs1 u b q hq).differentiableAt.differentiableWithinAt
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderivWithin hdiff_on (fun h => absurd h (by simp)) ?_
    have hfderiv_eq : Set.EqOn
        (fun q => fderivWithin ℝ (evalIterOpenBox s dirs (by omega) u b) openBox2 q)
        (fun q =>
          (evalIterOpenBox s (true :: dirs) hs1 u b q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (evalIterOpenBox s (false :: dirs) hs1 u b q) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        openBox2 := by
      intro q hq
      dsimp only
      rw [fderivWithin_of_isOpen isOpen_openBox2 hq]
      exact (h_fderiv s dirs hs1 u b q hq).fderiv
    refine ContDiffOn.congr ?_ hfderiv_eq
    have hcX : ContDiffOn ℝ (m : WithTop ℕ∞)
        (evalIterOpenBox s (true :: dirs) hs1 u b) openBox2 :=
      ih s (true :: dirs) (by simp; omega) u b
    have hcY : ContDiffOn ℝ (m : WithTop ℕ∞)
        (evalIterOpenBox s (false :: dirs) hs1 u b) openBox2 :=
      ih s (false :: dirs) (by simp; omega) u b
    exact (hcX.smul contDiffOn_const).add (hcY.smul contDiffOn_const)

/-- **`C^k` Classical Regularity of `evalChartH` on `stereoDisk2 4`**:
For every `u ∈ SphereH s` with `k + 2 ≤ s`, `evalChartH s _ u b` is `C^k` on `openBox2 = (-2, 2)²`
(and hence on `stereoDisk2 4 = {X² + Y² < 4}`). -/
theorem contDiffOn_evalChartH_openBox2 {k s : ℕ} (hks : k + 2 ≤ s)
    (u : SphereH s) (b : Bool) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (evalChartH s (by omega) u b) openBox2 := by
  have h1 := hasFDerivAt_and_contDiffOn_evalIterOpenBox.2 k s [] (by simpa using hks) u b
  refine h1.congr fun p hp => ?_
  have hp_box := openBox2_subset_box2 hp
  rw [evalChartH_eq_box s (by omega) u b hp_box]
  unfold evalIterOpenBox
  split_ifs with h
  · rfl
  · exact absurd hp_box h

theorem contDiffOn_evalChartH_stereoDisk2_four {k s : ℕ} (hks : k + 2 ≤ s)
    (u : SphereH s) (b : Bool) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (evalChartH s (by omega) u b) (stereoDisk2 4) :=
  (contDiffOn_evalChartH_openBox2 hks u b).mono stereoDisk2_four_subset_openBox2

/-- **Classical Killing-Derivative Identification on `openBox2` (`s ≥ 3`)**:
For every `u ∈ SphereH (s + 1)` with `2 ≤ s`, `j ∈ Fin 3`, `b : Bool`, and `p ∈ openBox2`,
`evalChartH s _ (killLH j s u) b p = killChart b j (evalChartH (s + 1) _ u b) p`. -/
theorem evalChartH_killLH_eq_killChart {s : ℕ} (hs : 2 ≤ s)
    (j : Fin 3) (u : SphereH (s + 1)) (b : Bool) {p : Pt2} (hp : p ∈ openBox2) :
    evalChartH s hs (killLH j s u) b p =
      killChart b j (evalChartH (s + 1) (by omega) u b) p := by
  have hp_box := openBox2_subset_box2 hp
  have hev : evalChartH (s + 1) (by omega) u b =ᶠ[𝓝 p]
      evalIterOpenBox (s + 1) [] (by simp; omega) u b := by
    filter_upwards [isOpen_openBox2.mem_nhds hp] with q hq
    have hq_box := openBox2_subset_box2 hq
    rw [evalChartH_eq_box _ _ _ _ hq_box]
    unfold evalIterOpenBox
    split_ifs with h
    · rfl
    · exact absurd hq_box h
  have hfderiv := hasFDerivAt_and_contDiffOn_evalIterOpenBox.1 (s + 1) [] (by simp; omega) u b p hp
  have hpX : pderivX (evalChartH (s + 1) (by omega) u b) p =
      evalIterPDerivCLM (s + 1) [true] (by simp; omega) b p hp_box u := by
    unfold pderivX
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, hfderiv.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
    unfold evalIterOpenBox
    split_ifs with h
    · rfl
    · exact absurd hp_box h
  have hpY : pderivY (evalChartH (s + 1) (by omega) u b) p =
      evalIterPDerivCLM (s + 1) [false] (by simp; omega) b p hp_box u := by
    unfold pderivY
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev, hfderiv.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one, zero_add]
    unfold evalIterOpenBox
    split_ifs with h
    · rfl
    · exact absurd hp_box h
  rw [evalChartH_eq_box s hs (killLH j s u) b hp_box, killChart, hpX, hpY]
  let L₁ : SphereH (s + 1) →L[ℝ] ℝ :=
    (evalIterPDerivCLM s [] hs b p hp_box).comp (killLH j s)
  let L₂ : SphereH (s + 1) →L[ℝ] ℝ :=
    (killVecX b j p) • evalIterPDerivCLM (s + 1) [true] (by simp; omega) b p hp_box +
    (killVecY b j p) • evalIterPDerivCLM (s + 1) [false] (by simp; omega) b p hp_box
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by
      dsimp [L₁, L₂]
      simp [iterPDeriv, pderivDir, killChart])) u

/-- **Pointwise Vanishing Criterion on `SphereH s` (`s ≥ 2`)**:
If `evalChartH s hs u b p = 0` for all `b : Bool` and all `p` with `normSq2 p < 2`, then `u = 0`. -/
theorem eq_zero_of_evalChartH_eq_zero {s : ℕ} (hs : 2 ≤ s) {u : SphereH s}
    (hzero : ∀ (b : Bool) (p : Pt2), normSq2 p < 2 → evalChartH s hs u b p = 0) :
    u = 0 := by
  apply sphereIncl_injective s 0 (Nat.zero_le s)
  rw [map_zero]
  suffices hnorm0 : ‖sphereIncl s 0 (Nat.zero_le s) u‖ = 0 from norm_eq_zero.mp hnorm0
  obtain ⟨f, hf_tend⟩ := exists_smooth_seq_tendsto_sphereH u
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let C0 : ℝ := max (sobolevBox2Const true []) (sobolevBox2Const false []) + 1
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    linarith [sobolevBox2Const_nonneg true [],
              le_max_left (sobolevBox2Const true []) (sobolevBox2Const false [])]
  let V : ℝ := sphereIntegral 1 + 1
  have hV_pos : 0 < V := by
    dsimp [V]; linarith [sphereIntegral_one_pos]
  let δ : ℝ := ε / (2 * (1 + C0 * Real.sqrt V))
  have hδ_pos : 0 < δ := by
    dsimp [δ]; positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hf_tend δ hδ_pos
  have hdist : ‖u - smoothToSphereH s (f N₀)‖ < δ := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hN₀ N₀ le_rfl
  have hfn_pt : ∀ (b : Bool) (p : Pt2), normSq2 p < 2 →
      |(f N₀).chart b p| ≤ C0 * δ := by
    intro b p hp
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 :=
      mem_box2_of_normSq2_le_four (by linarith)
    have h0 := hzero b p hp
    rw [evalChartH_eq_box s hs u b hp_box] at h0
    have heq : (f N₀).chart b p =
        evalIterPDerivCLM s [] hs b p hp_box (smoothToSphereH s (f N₀) - u) := by
      rw [map_sub, h0, sub_zero, evalIterPDerivCLM_smooth]; rfl
    rw [heq]
    have hbd := abs_evalIterPDerivCLM_le s [] hs b p hp_box (smoothToSphereH s (f N₀) - u)
    rw [norm_sub_rev] at hbd
    have hC_le : sobolevBox2Const b [] ≤ C0 := by
      dsimp [C0]
      cases b
      · linarith [le_max_right (sobolevBox2Const true []) (sobolevBox2Const false [])]
      · linarith [le_max_left (sobolevBox2Const true []) (sobolevBox2Const false [])]
    calc |evalIterPDerivCLM s [] hs b p hp_box (smoothToSphereH s (f N₀) - u)|
        ≤ sobolevBox2Const b [] * ‖u - smoothToSphereH s (f N₀)‖ := hbd
      _ ≤ C0 * ‖u - smoothToSphereH s (f N₀)‖ :=
          mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
      _ ≤ C0 * δ := mul_le_mul_of_nonneg_left (le_of_lt hdist) (le_of_lt hC0_pos)
  have hfn_L2 : ‖smoothToSphereH 0 (f N₀)‖ ≤ C0 * δ * Real.sqrt V := by
    have hsq : ‖smoothToSphereH 0 (f N₀)‖ ^ 2 ≤ (C0 * δ * Real.sqrt V) ^ 2 := by
      rw [norm_sq_smoothToSphereH, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hV_pos)]
      simp only [sphereSobolevInner]
      have hint_le :
          sphereIntegral ((f N₀) * (f N₀)) ≤
          sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn)) := by
        suffices hnn : 0 ≤ sphereIntegral
            (((C0 * δ) ^ 2) • (1 : SmoothSphereFn) - (f N₀) * (f N₀)) by
          have hsub : sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn) - (f N₀) * (f N₀)) =
              sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn)) -
                sphereIntegral ((f N₀) * (f N₀)) :=
            map_sub sphereIntegralLM _ _
          linarith
        unfold sphereIntegral
        refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
        by_cases hp : normSq2 p < 2
        · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hfn_pt b p hp) 2
          rw [sq_abs, sq] at h1
          simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
            SmoothSphereFn.one_chart, SmoothSphereFn.mul_chart, mul_one]
          exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) (by linarith))
            (le_of_lt (roundAreaWeight2_pos p))
        · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp
      have hrhs : sphereIntegral (((C0 * δ) ^ 2) • (1 : SmoothSphereFn)) =
          (C0 * δ) ^ 2 * sphereIntegral 1 := by
        change sphereIntegralLM _ = _
        rw [map_smul, sphereIntegralLM_apply, smul_eq_mul]
      have hV_gt : sphereIntegral 1 ≤ V := by dsimp [V]; linarith
      nlinarith [sq_nonneg (C0 * δ)]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
  calc ‖sphereIncl s 0 (Nat.zero_le s) u‖
      ≤ ‖sphereIncl s 0 (Nat.zero_le s) (u - smoothToSphereH s (f N₀))‖ +
        ‖sphereIncl s 0 (Nat.zero_le s) (smoothToSphereH s (f N₀))‖ := by
        have hsplit : u = (u - smoothToSphereH s (f N₀)) + smoothToSphereH s (f N₀) := by abel
        conv_lhs => rw [hsplit]
        rw [map_add]
        exact norm_add_le _ _
    _ ≤ ‖u - smoothToSphereH s (f N₀)‖ + ‖smoothToSphereH 0 (f N₀)‖ := by
        rw [sphereIncl_smooth]
        exact add_le_add (norm_sphereIncl_le s 0 _ _) le_rfl
    _ ≤ δ + C0 * δ * Real.sqrt V := add_le_add (le_of_lt hdist) hfn_L2
    _ = ε / 2 := by
        dsimp [δ]
        have hne : (1 + C0 * Real.sqrt V) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ ε := by linarith

end TruthMines.SubextremalKerrHorizonGluing
