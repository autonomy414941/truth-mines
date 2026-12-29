module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarMetric
import TruthMines.Core.Analysis.ParametricIntervalIntegral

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

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### Section C2B: Smooth Parametric Interval Integrals, Hadamard Quotients in `r` and `q₀`, and Global `S¹`-Averaged Wave Coefficients -/

/-- One-dimensional differentiation under a fixed integral from joint continuity and
a continuous parameter derivative on the compact rectangle. -/
lemma hasDerivAt_intervalIntegral_1d
    {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {φ φ_t : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b))
    (hφt_cont : ContinuousOn (Function.uncurry φ_t) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b))
    (hφ_deriv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ s ∈ Icc a b,
      HasDerivAt (fun z => φ z s) (φ_t t s) t) :
    HasDerivAt (fun t => ∫ s in a..b, φ t s) (∫ s in a..b, φ_t t₀ s) t₀ := by
  let B : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  have hB : B ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have ht₀ : t₀ ∈ B := ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφt_cont
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (φ t) (volume.restrict (uIoc a b)) := by
    filter_upwards [hB] with t ht
    exact ((hφ_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨ht, hs⟩)).intervalIntegrable_of_Icc hab).aestronglyMeasurable_restrict_uIoc
  have hint : IntervalIntegrable (φ t₀) volume a b :=
    (hφ_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨ht₀, hs⟩)).intervalIntegrable_of_Icc hab
  have h'int : IntervalIntegrable (φ_t t₀) volume a b :=
    (hφt_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨ht₀, hs⟩)).intervalIntegrable_of_Icc hab
  have hbound : ∀ᵐ s ∂volume, s ∈ uIoc a b → ∀ t ∈ B, ‖φ_t t s‖ ≤ M := by
    filter_upwards with s hs t ht
    rw [uIoc_of_le hab] at hs
    exact hM (t, s) ⟨ht, ⟨hs.1.le, hs.2⟩⟩
  have hdiff : ∀ᵐ s ∂volume, s ∈ uIoc a b → ∀ t ∈ B,
      HasDerivAt (fun z => φ z s) (φ_t t s) t := by
    filter_upwards with s hs t ht
    rw [uIoc_of_le hab] at hs
    exact hφ_deriv t ht s ⟨hs.1.le, hs.2⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hB hmeas hint h'int.aestronglyMeasurable_restrict_uIoc hbound
    intervalIntegrable_const hdiff).2

/-- An explicit finite spanning family already gives the ordinary
finite-dimensional hypothesis of the shared parameter integral API. -/
private theorem finiteDimensional_of_dual_span
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (e : Fin m → H) (proj : Fin m → (H →L[ℝ] ℝ))
    (hSpan : ∀ v : H, v = ∑ k : Fin m, (proj k v) • (e k)) :
    FiniteDimensional ℝ H := by
  have htop : Submodule.span ℝ (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [hSpan v]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range e)

/-- First Fréchet derivative under `∫ s in a..b, F (x, s)` on any open subset `U` of a normed
space `H` admitting a finite dual spanning frame `(e, proj)` (`a ≤ b`). -/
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
  let : FiniteDimensional ℝ H := finiteDimensional_of_dual_span e proj hSpan
  have h := TruthMines.Core.Analysis.hasFDerivAt_intervalIntegral_local
    hOpen hab zero_lt_one hF hx₀
  refine ⟨?_, h.2⟩
  have hsum : fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ =
      ∑ k : Fin m, (∫ s in a..b, fderiv ℝ F (x₀, s) (e k, 0)) • (proj k) := by
    ext v
    conv_lhs => rw [hSpan v, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, _root_.smul_apply, h.2]
    simp [smul_eq_mul, mul_comm]
  rw [← hsum]
  exact h.1.differentiableAt.hasFDerivAt

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `x ↦ ∫ s in a..b, F (x, s)` on any open subset `U`
of a normed space `H` admitting an explicit finite dual spanning frame. -/
theorem contDiffOn_intervalIntegral_of_span
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} (e : Fin m → H) (proj : Fin m → (H →L[ℝ] ℝ))
    (hSpan : ∀ v : H, v = ∑ k : Fin m, (proj k v) • (e k))
    {U : Set H} (hOpen : IsOpen U) {a b : ℝ} (hab : a ≤ b) :
    ∀ {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - 1) (b + 1)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U := by
  let : FiniteDimensional ℝ H := finiteDimensional_of_dual_span e proj hSpan
  intro F hF
  exact TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim hOpen hab zero_lt_one hF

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

/-! ### Smooth Radial Hadamard Quotient across `r = 0` -/

/-- Smooth radial Hadamard quotient `∫ s in 0..1, ∂_r F (s * r, q) ds` on `Ioo (-r_reg) r_reg ×ˢ O_reg`
(using a clamped weight `clampIcc (-1/2) 1 s` outside `[0, 1]` so the integrand maps into
`Ioo (-r_reg) r_reg ×ˢ O_reg` across all `s ∈ Ioo (-1) 2`, or directly on `r ∈ Ioo (-(r_reg/2)) (r_reg/2)`!). -/
def hadamardQuotR (F : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ F (s * p.1, p.2) (1, 0)

/-- On `Ioo (-(r_reg / 3)) (r_reg / 3) ×ˢ O_reg`, `(s * r, q) ∈ Ioo (-r_reg) r_reg ×ˢ O_reg` for all
`s ∈ Ioo (-1) 2`, so `hadamardQuotR F` is `C^∞`, agrees with `F (r, q) / r` whenever `F (0, q) = 0`
and `r ≠ 0`, and preserves evenness in `q₀`. -/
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

/-! ### Global Continuous `(1 - y²)` Pole Quotient Constructor -/

/-- For any globally `C¹`-in-`y` continuous profile `g : ℝ → ℝ → ℝ` with continuous `y`-derivative
`g_y : ℝ → ℝ → ℝ` vanishing at both poles (`g t 1 = 0` and `g t (-1) = 0` for all `t : ℝ`),
`g t y / (1 - y²)` extends across `y = ±1` to a globally continuous function `q_diff : ℝ → ℝ → ℝ`
(`Continuous (Function.uncurry q_diff)`) satisfying `g t y = (1 - y²) * q_diff t y` everywhere on
`ℝ × ℝ`. -/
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

/-! ### Smooth `q₀`-Hadamard Pole Quotient (`q0Quot` and `evenQ0SqQuot`) on `meridianArc2` -/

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
odd-in-`q₀` profiles. -/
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
    -- The same Hadamard integral works at both poles.
    have pole (σ : ℝ) (hsub : Metric.ball (mkVec3 0 0 σ) ε ⊆ O_proj)
        (hq : q₀ ∈ O_proj ∩ Metric.ball (mkVec3 0 0 σ) (ε / 3)) :
        ∃ W, IsOpen W ∧ (r₀, q₀) ∈ W ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (q0Quot F) ((Ioo (-r_reg) r_reg ×ˢ O_merid) ∩ W) := by
      let W : Set (ℝ × Vec3) := Ioo (-r_reg) r_reg ×ˢ (O_proj ∩ Metric.ball (mkVec3 0 0 σ) (ε / 3))
      have hOpen_W : IsOpen W := isOpen_Ioo.prod (hOpen_P.inter Metric.isOpen_ball)
      refine ⟨W, hOpen_W, ⟨hr₀, hq⟩, ?_⟩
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
      have hΨ_maps : MapsTo Ψ (W ×ˢ Ioo ((0 : ℝ) - 1) (1 + 1)) (Ioo (-r_reg) r_reg ×ˢ O_reg) :=
        fun ps hps => ⟨hps.1.1, hpole_star hsub ps.1.2 hps.1.2.2 ps.2
          ⟨by linarith [hps.2.1], by linarith [hps.2.2]⟩⟩
      have hint_sm := contDiffOn_intervalIntegral_r_vec3 hOpen_W zero_le_one
        (hdF0_sm.comp hΨ_sm.contDiffOn hΨ_maps)
      refine hint_sm.congr fun p hp => ?_
      rcases p with ⟨r, q⟩
      by_cases hq0 : q 0 = 0
      · simp [q0Quot, hq0, Ψ, intervalIntegral.integral_const]
      · simp only [q0Quot, hq0, ↓reduceIte, Function.comp_apply, Ψ]
        have hmem_s : ∀ s ∈ Icc (0 : ℝ) 1, (r, mkVec3 (s * q 0) 0 (q 2)) ∈
            Ioo (-r_reg) r_reg ×ˢ O_reg := fun s hs =>
          ⟨hp.1, hpole_star hsub q hp.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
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
    · exact pole 1 (Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hb₁) hq_b1
    · exact pole (-1) (Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hb₂) hq_b2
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

/-- **Double `q₀`-Quotient Theorem (`evenQ0SqQuot F = F / (1 - y²)` on `meridianArc2`)**:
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

end TruthMines.Results.RotatingDegenerateHawkingRigidity
