module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.SphericalPoincareAndStiefelHaar

/-!
# Parametric Féjer–Bessel Approximation, 1D Dual Lichnerowicz Ladder, and Spherical Poincaré Hierarchy

Establishes on top of `SphericalPoincareAndStiefelHaar`:

1. **Additivity (`cInt_split`), Antiderivative Differentiation (`hasDerivAt_signedCInt`), and
   `SurfaceIntegralFunctional` Packaging of `cInt`**.
2. **Division-Free Féjer Kernel Identities, Parametric `[0, 2π] × Σ` Féjer Uniform Approximation,
   Finite Fourier Bessel Lower Bounds, and Sharp `C¹` Circle Poincaré Inequalities (`1`, `4`, `9`)**.
3. **1D Dual Lichnerowicz Three-Rung Ladder (`m + 1`, `2(m + 2)`, `3(m + 3)`), Darboux Factorizations
   `L₁, L₂, L₃`, and Inductive `C¹` Spherical Poincaré Hierarchy (`d`, `2(d + 1)`, `3(d + 2)`) on
   `UnitSphere d` (`∀ d ≥ 1`) with Zero Eigenfunction Attainment Hypothesis**.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Interval Additivity, Antiderivatives, and Parametric `cInt` Calculus -/

lemma cont_cos_mul (c : ℝ) : Continuous (fun t : ℝ => Real.cos (c * t)) :=
  Real.continuous_cos.comp (pcont_const_mul c continuous_id)

lemma cont_sin_mul (c : ℝ) : Continuous (fun t : ℝ => Real.sin (c * t)) :=
  Real.continuous_sin.comp (pcont_const_mul c continuous_id)

/-- Continuous retraction of `ℝ` onto `Set.Icc a b` when `a ≤ b`. -/
def clampIcc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : Set.Icc a b :=
  ⟨max a (min b t), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

lemma continuous_clampIcc {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampIcc_eq_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampIcc hab t = ⟨t, ht⟩ := by
  ext; dsimp [clampIcc]
  rw [min_eq_right ht.2, max_eq_right ht.1]

lemma cInt_self (a : ℝ) (f : ℝ → ℝ) : cInt a a f = 0 := by
  have h0 : dyadicMidSum a a f = fun _ => 0 := by
    funext N; unfold dyadicMidSum; simp
  exact cInt_eq_of_tendsto (L := 0) (by rw [h0]; exact tendsto_const_nhds)

lemma abs_cInt_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    |cInt a b f| ≤ (b - a) * M := by
  have hup : cInt a b f ≤ (b - a) * M := by
    have hc : (b - a) * M = cInt a b (fun _ => M) := by rw [cInt_const]; ring
    rw [hc]
    exact cInt_mono hab hf continuousOn_const (fun t ht => (abs_le.mp (hM t ht)).2)
  have hlo : -((b - a) * M) ≤ cInt a b f := by
    have hc : -((b - a) * M) = cInt a b (fun _ => -M) := by rw [cInt_const]; ring
    rw [hc]
    exact cInt_mono hab continuousOn_const hf (fun t ht => (abs_le.mp (hM t ht)).1)
  exact abs_le.mpr ⟨hlo, hup⟩

/-- `SurfaceIntegralFunctional` wrapper for `cInt a b` on the compact interval `Set.Icc a b` (`a ≤ b`). -/
noncomputable def cIntFunctional {a b : ℝ} (hab : a ≤ b) :
    SurfaceIntegralFunctional (Set.Icc a b) :=
  letI : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  { int := fun g => cInt a b (fun t => g.1 (clampIcc hab t))
    map_add_sub := fun f g =>
      cInt_add hab (f.2.comp (continuous_clampIcc hab)).continuousOn
        (g.2.comp (continuous_clampIcc hab)).continuousOn
    map_const_mul_sub := fun c f =>
      cInt_const_mul hab c (f.2.comp (continuous_clampIcc hab)).continuousOn
    nonneg_of_pointwise_sub := fun f hnn =>
      cInt_nonneg hab (f.2.comp (continuous_clampIcc hab)).continuousOn
        (fun t _ => hnn (clampIcc hab t)) }

lemma cIntFunctional_eval_eq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    @SurfaceIntegralFunctional.eval (Set.Icc a b) _ (isCompact_iff_compactSpace.mp isCompact_Icc)
      (cIntFunctional hab) (fun q : Set.Icc a b => f q.1)
      (hf.comp_continuous continuous_subtype_val (fun q => q.2)) =
    cInt a b f :=
  cInt_congr hab (fun t ht => by dsimp; rw [clampIcc_eq_of_mem hab ht])

/-- Leibniz differentiation under `cInt a b` with respect to an external real parameter `x`. -/
lemma hasDerivAt_cInt_param {a b : ℝ} (hab : a ≤ b)
    {F F' : ℝ × ℝ → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ (x : ℝ) (t : ℝ), t ∈ Set.Icc a b →
      HasDerivAt (fun s => F (s, t)) (F' (x, t)) x) (x₀ : ℝ) :
    HasDerivAt (fun x => cInt a b (fun t => F (x, t)))
      (cInt a b (fun t => F' (x₀, t))) x₀ := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let G : ℝ × Set.Icc a b → ℝ := fun q => F (q.1, q.2.1)
  let G' : ℝ × Set.Icc a b → ℝ := fun q => F' (q.1, q.2.1)
  have hGc : Continuous G :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hG'c : Continuous G' :=
    hF'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hdG : ∀ (x : ℝ) (q : Set.Icc a b),
      HasDerivAt (fun s => G (s, q)) (G' (x, q)) x :=
    fun x q => hd x q.1 q.2
  have hparam := (cIntFunctional hab).hasDerivAt_param hGc hG'c hdG x₀
  have hfn_eq :
      (fun x : ℝ => (cIntFunctional hab).eval (fun q => G (x, q))
        (hGc.comp (continuous_const.prodMk continuous_id))) =
      (fun x : ℝ => cInt a b (fun t => F (x, t))) := by
    funext x
    exact cIntFunctional_eval_eq hab (fun t => F (x, t))
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hval_eq :
      (cIntFunctional hab).eval (fun q => G' (x₀, q))
        (hG'c.comp (continuous_const.prodMk continuous_id)) =
      cInt a b (fun t => F' (x₀, t)) :=
    cIntFunctional_eval_eq hab (fun t => F' (x₀, t))
      (hF'.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [hfn_eq, hval_eq] at hparam
  exact hparam

/-- Every globally `C¹` function `g : ℝ → ℝ` possesses an explicit global antiderivative
`G(x) = ∫_0^1 x g(u x) du`. -/
lemma exists_antideriv_of_c1 {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    ∃ G : ℝ → ℝ, ∀ x : ℝ, HasDerivAt G (g x) x := by
  let F : ℝ × ℝ → ℝ := fun q => q.1 * g (q.2 * q.1)
  let F' : ℝ × ℝ → ℝ := fun q => g (q.2 * q.1) + q.1 * q.2 * g' (q.2 * q.1)
  have hFc : Continuous F :=
    pcont_mul continuous_fst (hg.comp (pcont_mul continuous_snd continuous_fst))
  have hF'c : Continuous F' :=
    pcont_add (hg.comp (pcont_mul continuous_snd continuous_fst))
      (pcont_mul (pcont_mul continuous_fst continuous_snd)
        (hg'.comp (pcont_mul continuous_snd continuous_fst)))
  have hdF : ∀ (x u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s => F (s, u)) (F' (x, u)) x := by
    intro x u _
    have hmul : HasDerivAt (fun s : ℝ => u * s) u x := by
      simpa using (hasDerivAt_id' x).const_mul u
    have hcomp : HasDerivAt (fun s : ℝ => g (u * s)) (g' (u * x) * u) x :=
      (hd (u * x)).comp x hmul
    exact ((hasDerivAt_id' x).mul hcomp).congr_deriv (by dsimp [F']; ring)
  refine ⟨fun x => cInt 0 1 (fun u => F (x, u)), fun x => ?_⟩
  have hdx := hasDerivAt_cInt_param (by norm_num : (0 : ℝ) ≤ 1) hFc hF'c hdF x
  refine hdx.congr_deriv ?_
  let H : ℝ → ℝ := fun u => u * g (u * x)
  have hdH : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (F' (x, u)) u := by
    intro u _
    have hmul : HasDerivAt (fun s : ℝ => s * x) x u := by
      simpa using (hasDerivAt_id' u).mul_const x
    have hcomp : HasDerivAt (fun s : ℝ => g (s * x)) (g' (u * x) * x) u :=
      (hd (u * x)).comp u hmul
    exact ((hasDerivAt_id' u).mul hcomp).congr_deriv (by dsimp [F']; ring)
  have hslice_c : ContinuousOn (fun t => F' (x, t)) (Set.Icc 0 1) :=
    (hF'c.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hftc : cInt 0 1 (fun t => F' (x, t)) = H 1 - H 0 :=
    cInt_deriv_eq_sub (by norm_num : (0 : ℝ) ≤ 1) hslice_c hdH
  rw [hftc]; dsimp [H]; simp

/-- Affine rescaling of `cInt a b f` to `cInt 0 1`. -/
lemma cInt_rescale_unit (a b : ℝ) (f : ℝ → ℝ) :
    cInt a b f = (b - a) * cInt 0 1 (fun u => f (a + u * (b - a))) := by
  have hsum : dyadicMidSum a b f =
      fun N => (b - a) * dyadicMidSum 0 1 (fun u => f (a + u * (b - a))) N := by
    funext N
    unfold dyadicMidSum dyadicMidNode
    simp only [sub_zero, zero_add, mul_one]
    ring
  by_cases h : ∃ L : ℝ, Filter.Tendsto (dyadicMidSum 0 1 (fun u => f (a + u * (b - a))))
      Filter.atTop (nhds L)
  · obtain ⟨L, hL⟩ := h
    rw [cInt_eq_of_tendsto hL,
      cInt_eq_of_tendsto (by rw [hsum]; exact hL.const_mul (b - a))]
  · rcases eq_or_ne a b with rfl | hne
    · rw [cInt_self, sub_self, zero_mul]
    · have hnot : ¬∃ M : ℝ, Filter.Tendsto (dyadicMidSum a b f) Filter.atTop (nhds M) := by
        rintro ⟨M, hM⟩
        refine h ⟨M / (b - a), ?_⟩
        have h1 := hM.const_mul ((b - a)⁻¹)
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
        have heq : (fun N => (b - a)⁻¹ * dyadicMidSum a b f N) =
            dyadicMidSum 0 1 (fun u => f (a + u * (b - a))) := by
          funext N; rw [hsum]; field_simp [hba]
        rw [heq] at h1
        simpa [div_eq_inv_mul] using h1
      classical
      unfold cInt seqLim
      simp [h, hnot]

/-- **Interval Additivity of `cInt`**:
For all `a ≤ b ≤ c` and `ContinuousOn f (Set.Icc a c)`,
`cInt a c f = cInt a b f + cInt b c f`. -/
theorem cInt_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a c)) :
    cInt a c f = cInt a b f + cInt b c f := by
  have hac : a ≤ c := le_trans hab hbc
  rcases eq_or_lt_of_le hac with rfl | hlt
  · have hb : b = a := le_antisymm hbc hab
    subst hb; simp [cInt_self]
  · set Llen : ℝ := c - a
    have hL_pos : 0 < Llen := sub_pos.mpr hlt
    let f1 : ℝ → ℝ := fun u => f (clampIcc hac (a + u * Llen)).1
    have hf1_c : Continuous f1 :=
      (hf.comp_continuous continuous_subtype_val (fun q => q.2)).comp
        ((continuous_clampIcc hac).comp
          (pcont_add continuous_const (pcont_mul continuous_id continuous_const)))
    have hf1_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, f1 u = f (a + u * Llen) := by
      intro u hu
      dsimp [f1]
      have hmem : a + u * Llen ∈ Set.Icc a c := by
        refine ⟨by nlinarith [hu.1, hL_pos], ?_⟩
        have : u * Llen ≤ 1 * Llen := mul_le_mul_of_nonneg_right hu.2 (le_of_lt hL_pos)
        dsimp [Llen] at this; linarith
      rw [clampIcc_eq_of_mem hac hmem]
    set s₀ : ℝ := (b - a) / Llen
    have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hab) (le_of_lt hL_pos), (div_le_one hL_pos).mpr ?_⟩
      dsimp [Llen]; linarith
    have h_ac : cInt a c f = Llen * cInt 0 1 f1 := by
      rw [cInt_rescale_unit a c f]
      congr 1
      exact cInt_congr (by norm_num) (fun u hu => (hf1_eq u hu).symm)
    have h_ab : cInt a b f = Llen * cInt 0 s₀ f1 := by
      rw [cInt_rescale_unit a b f, cInt_rescale_unit 0 s₀ f1]
      have hlen : b - a = Llen * (s₀ - 0) := by
        dsimp [s₀]; field_simp [ne_of_gt hL_pos]; ring
      rw [hlen, mul_assoc]
      congr 2
      refine cInt_congr (by norm_num) (fun u hu => ?_)
      have hmem : u * s₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hu.1 hs₀_mem.1, by nlinarith [hu.2, hs₀_mem.2, hu.1]⟩
      simp only [zero_add, sub_zero]
      rw [hf1_eq (u * s₀) hmem]
      congr 1; dsimp [s₀]; field_simp [ne_of_gt hL_pos]
    have h_bc : cInt b c f = Llen * cInt s₀ 1 f1 := by
      rw [cInt_rescale_unit b c f, cInt_rescale_unit s₀ 1 f1]
      have hlen : c - b = Llen * (1 - s₀) := by
        dsimp [s₀, Llen]; field_simp [ne_of_gt hL_pos]; ring
      rw [hlen, mul_assoc]
      congr 2
      refine cInt_congr (by norm_num) (fun u hu => ?_)
      have hmem : s₀ + u * (1 - s₀) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hu.1, hs₀_mem.1, hs₀_mem.2], by nlinarith [hu.2, hs₀_mem.1, hs₀_mem.2]⟩
      rw [hf1_eq (s₀ + u * (1 - s₀)) hmem]
      congr 1; dsimp [s₀, Llen]; field_simp [ne_of_gt hL_pos]; ring
    rw [h_ac, h_ab, h_bc, ← mul_add]
    congr 1
    by_contra hne
    set gap : ℝ := |cInt 0 1 f1 - (cInt 0 s₀ f1 + cInt s₀ 1 f1)|
    have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε : ℝ := gap / 4
    have hε : 0 < ε := by positivity
    set α : ℝ := Real.pi / 2
    have hα_pos : 0 < α := half_pos Real.pi_pos
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    let U : (Fin 2 → ℝ) → ℝ := fun y => f1 (Real.arcsin (y 0) / α)
    have hU : Continuous U :=
      hf1_c.comp ((Real.continuous_arcsin.comp (continuous_apply 0)).div_const α)
    obtain ⟨r, hr0, _, hmol⟩ := mollify_uniform_approx_on_unitSphere (m := 0) hU hε
    obtain ⟨hm_c, hm_p⟩ := mollify_hasContPartialsOn (ne_of_gt hr0) hU
    let γ : ℝ → Fin 2 → ℝ := fun u => Fin.cons (Real.sin (α * u)) (fun _ => Real.cos (α * u))
    have hγ_sphere : ∀ u : ℝ, vecNormSq (γ u) = 1 := by
      intro u; unfold vecNormSq
      rw [Fin.sum_univ_two]; simp [γ, Real.sin_sq_add_cos_sq]
    let gr : ℝ → ℝ := fun u => mollify r U hU (γ u)
    let gr' : ℝ → ℝ := fun u =>
      mollifyGrad r U hU (γ u) 0 * (Real.cos (α * u) * α) +
      mollifyGrad r U hU (γ u) 1 * (-Real.sin (α * u) * α)
    have hγ_c : Continuous γ :=
      continuous_pi (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact cont_sin_mul α
        · rw [Fin.eq_zero j]; exact cont_cos_mul α)
    have hgr_c : Continuous gr := hm_c.comp hγ_c
    have hgr'_c : Continuous gr' := by
      have hg0 : Continuous (fun y => mollifyGrad r U hU y 0) :=
        continuousOn_univ.mp (hm_p.grad_contOn 0)
      have hg1 : Continuous (fun y => mollifyGrad r U hU y 1) :=
        continuousOn_univ.mp (hm_p.grad_contOn 1)
      have hc1 : Continuous (fun u => Real.cos (α * u) * α) :=
        pcont_mul (cont_cos_mul α) continuous_const
      have hc2 : Continuous (fun u => -Real.sin (α * u) * α) :=
        pcont_mul (cont_sin_mul α).neg continuous_const
      exact pcont_add (pcont_mul (hg0.comp hγ_c) hc1) (pcont_mul (hg1.comp hγ_c) hc2)
    have hgr_d : ∀ u : ℝ, HasDerivAt gr (gr' u) u := by
      intro u
      have hlin : HasDerivAt (fun s : ℝ => α * s) α u := by
        simpa using (hasDerivAt_id' u).const_mul α
      have hγ_d : ∀ i : Fin 2, HasDerivAt (fun s => γ s i)
          ((Fin.cons (Real.cos (α * u) * α)
            (fun _ : Fin 1 => -Real.sin (α * u) * α) : Fin 2 → ℝ) i) u := by
        intro i; refine Fin.cases ?_ (fun j => ?_) i
        · exact (Real.hasDerivAt_sin (α * u)).comp u hlin
        · rw [Fin.eq_zero j]
          exact (Real.hasDerivAt_cos (α * u)).comp u hlin
      have hc := hm_p.hasDerivAt_curve isOpen_univ (Set.mem_univ (γ u)) hγ_d
      refine hc.congr_deriv ?_
      rw [Fin.sum_univ_two]; simp [gr']
    obtain ⟨G, hG⟩ := exists_antideriv_of_c1 hgr_c hgr'_c hgr_d
    have hgr_split : cInt 0 1 gr = cInt 0 s₀ gr + cInt s₀ 1 gr := by
      rw [cInt_deriv_eq_sub (by norm_num) hgr_c.continuousOn (fun t _ => hG t),
        cInt_deriv_eq_sub hs₀_mem.1 hgr_c.continuousOn (fun t _ => hG t),
        cInt_deriv_eq_sub hs₀_mem.2 hgr_c.continuousOn (fun t _ => hG t)]
      ring
    have hpt_err : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f1 u - gr u| ≤ ε := by
      intro u hu
      have hlo : -(Real.pi / 2) ≤ α * u := by
        have h1 : (0 : ℝ) ≤ α * u := mul_nonneg (le_of_lt hα_pos) hu.1
        linarith [Real.pi_pos]
      have hhi : α * u ≤ Real.pi / 2 := by
        have h1 : α * u ≤ α * 1 := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hα_pos)
        dsimp [α] at h1 ⊢; linarith
      have harc : Real.arcsin (Real.sin (α * u)) = α * u := Real.arcsin_sin hlo hhi
      have hU_eq : U (γ u) = f1 u := by
        dsimp [U, γ]
        simp only [Fin.cons_zero, harc, mul_div_cancel_left₀ u hα_ne]
      rw [← hU_eq, abs_sub_comm]
      exact hmol ⟨γ u, hγ_sphere u⟩
    have herr01 : |cInt 0 1 f1 - cInt 0 1 gr| ≤ ε := by
      rw [← cInt_sub (by norm_num) hf1_c.continuousOn hgr_c.continuousOn]
      have hb := abs_cInt_le (by norm_num : (0 : ℝ) ≤ 1)
        (contOn_pt_sub hf1_c.continuousOn hgr_c.continuousOn) hpt_err
      linarith
    have herr0s : |cInt 0 s₀ f1 - cInt 0 s₀ gr| ≤ s₀ * ε := by
      rw [← cInt_sub hs₀_mem.1 hf1_c.continuousOn hgr_c.continuousOn]
      have hb := abs_cInt_le hs₀_mem.1
        (contOn_pt_sub hf1_c.continuousOn hgr_c.continuousOn)
        (fun u hu => hpt_err u ⟨hu.1, le_trans hu.2 hs₀_mem.2⟩)
      linarith
    have herrs1 : |cInt s₀ 1 f1 - cInt s₀ 1 gr| ≤ (1 - s₀) * ε := by
      rw [← cInt_sub hs₀_mem.2 hf1_c.continuousOn hgr_c.continuousOn]
      exact abs_cInt_le hs₀_mem.2
        (contOn_pt_sub hf1_c.continuousOn hgr_c.continuousOn)
        (fun u hu => hpt_err u ⟨le_trans hs₀_mem.1 hu.1, hu.2⟩)
    have htot : gap ≤ ε + s₀ * ε + (1 - s₀) * ε := by
      have hid : cInt 0 1 f1 - (cInt 0 s₀ f1 + cInt s₀ 1 f1) =
          (cInt 0 1 f1 - cInt 0 1 gr) - (cInt 0 s₀ f1 - cInt 0 s₀ gr) -
          (cInt s₀ 1 f1 - cInt s₀ 1 gr) := by linarith [hgr_split]
      dsimp [gap]; rw [hid]
      have h1 := abs_sub (cInt 0 1 f1 - cInt 0 1 gr - (cInt 0 s₀ f1 - cInt 0 s₀ gr))
        (cInt s₀ 1 f1 - cInt s₀ 1 gr)
      have h2 := abs_sub (cInt 0 1 f1 - cInt 0 1 gr) (cInt 0 s₀ f1 - cInt 0 s₀ gr)
      linarith
    have hhalf : ε + s₀ * ε + (1 - s₀) * ε = gap / 2 := by dsimp [ε]; ring
    linarith

/-- Signed definite integral `∫_a^x f(t) dt` defined for all `a, x : ℝ`. -/
noncomputable def signedCInt (a x : ℝ) (f : ℝ → ℝ) : ℝ :=
  if a ≤ x then cInt a x f else -cInt x a f

lemma signedCInt_sub_eq_of_le {a x y : ℝ} (hxy : x ≤ y) {f : ℝ → ℝ} (hf : Continuous f) :
    signedCInt a y f - signedCInt a x f = cInt x y f := by
  unfold signedCInt
  by_cases hax : a ≤ x
  · have hay : a ≤ y := le_trans hax hxy
    simp only [hax, hay, ↓reduceIte]
    linarith [cInt_split hax hxy hf.continuousOn]
  · have hxa : x < a := lt_of_not_ge hax
    by_cases hay : a ≤ y
    · simp only [hay, hax, ↓reduceIte]
      linarith [cInt_split (le_of_lt hxa) hay hf.continuousOn]
    · have hya : y < a := lt_of_not_ge hay
      simp only [hax, hay, ↓reduceIte]
      linarith [cInt_split hxy (le_of_lt hya) hf.continuousOn]

/-- **Fundamental Theorem of Calculus Part 1 for `signedCInt`**:
For every globally continuous `f : ℝ → ℝ` and basepoint `a : ℝ`,
`HasDerivAt (fun x => signedCInt a x f) (f t) t` holds at every `t : ℝ`. -/
theorem hasDerivAt_signedCInt (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => signedCInt a x f) (f t) t := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hct := hf.continuousAt (x := t)
  rw [Metric.continuousAt_iff] at hct
  obtain ⟨δ, hδ_pos, hδ⟩ := hct (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun x hdist => ?_⟩
  simp only [Real.dist_eq, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
  by_cases hx : x = t
  · subst hx; simp [hε]
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hsub := signedCInt_sub_eq_of_le (a := a) (le_of_lt hlt) hf
      have hdiff : signedCInt a x f - signedCInt a t f - (x - t) * f t =
          -(cInt x t (fun s => f s - f t)) := by
        rw [cInt_sub (le_of_lt hlt) hf.continuousOn continuousOn_const, cInt_const]
        linarith
      rw [hdiff, abs_neg]
      have hbnd : |cInt x t (fun s => f s - f t)| ≤ (t - x) * (ε / 2) :=
        abs_cInt_le (le_of_lt hlt) (contOn_pt_sub hf.continuousOn continuousOn_const) (fun s hs => by
          have hds : dist s t < δ := by
            rw [Real.dist_eq] at hdist ⊢
            rw [abs_lt] at hdist ⊢
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact le_of_lt (by simpa [Real.dist_eq] using hδ hds))
      have habs : |x - t| = t - x := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      rw [habs, inv_mul_lt_iff₀ (sub_pos.mpr hlt)]
      nlinarith [sub_pos.mpr hlt]
    · have hsub := signedCInt_sub_eq_of_le (a := a) (le_of_lt hgt) hf
      have hdiff : signedCInt a x f - signedCInt a t f - (x - t) * f t =
          cInt t x (fun s => f s - f t) := by
        rw [cInt_sub (le_of_lt hgt) hf.continuousOn continuousOn_const, cInt_const]
        linarith
      rw [hdiff]
      have hbnd : |cInt t x (fun s => f s - f t)| ≤ (x - t) * (ε / 2) :=
        abs_cInt_le (le_of_lt hgt) (contOn_pt_sub hf.continuousOn continuousOn_const) (fun s hs => by
          have hds : dist s t < δ := by
            rw [Real.dist_eq] at hdist ⊢
            rw [abs_lt] at hdist ⊢
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact le_of_lt (by simpa [Real.dist_eq] using hδ hds))
      have habs : |x - t| = x - t := abs_of_pos (sub_pos.mpr hgt)
      rw [habs, inv_mul_lt_iff₀ (sub_pos.mpr hgt)]
      nlinarith [sub_pos.mpr hgt]

/-- Helper chain rule `HasDerivAt (fun u => G (a * u + b)) (G' * a) t` without Pi-module drift. -/
lemma hasDerivAt_comp_affine1D {G : ℝ → ℝ} {G' a b t : ℝ}
    (hG : HasDerivAt G G' (a * t + b)) :
    HasDerivAt (fun u => G (a * u + b)) (G' * a) t := by
  have hlin : HasDerivAt (fun u : ℝ => a * u + b) a t := by
    have h1 : HasDerivAt (fun u : ℝ => a * u) a t := by
      simpa using (hasDerivAt_id' t).const_mul a
    exact (h1.add (hasDerivAt_const t b)).congr_deriv (add_zero a)
  exact hG.comp t hlin

lemma cInt_periodic_shift {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ t : ℝ, f (t + T) = f t) (s : ℝ) :
    cInt 0 T (fun t => f (t + s)) = cInt 0 T f := by
  let F : ℝ → ℝ := fun x => signedCInt 0 x f
  have hF : ∀ x : ℝ, HasDerivAt F (f x) x := hasDerivAt_signedCInt 0 hf
  have hlhs : cInt 0 T (fun t => f (t + s)) = F (T + s) - F s := by
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun u => F (u + s)) (f (t + s)) t := by
      intro t _
      have hc := hasDerivAt_comp_affine1D (a := 1) (b := s) (t := t) (by simpa using hF (t + s))
      simpa using hc
    have hcont_s : ContinuousOn (fun t => f (t + s)) (Set.Icc 0 T) :=
      (hf.comp (pcont_add continuous_id continuous_const)).continuousOn
    have hftc := cInt_deriv_eq_sub hT hcont_s hd
    simpa using hftc
  have hrhs : cInt 0 T f = F T - F 0 :=
    cInt_deriv_eq_sub hT hf.continuousOn (fun t _ => hF t)
  have hdiff_d : ∀ x : ℝ, HasDerivAt (fun u => F (u + T) - F u) 0 x := by
    intro x
    have h1 : HasDerivAt (fun u => F (u + T)) (f (x + T)) x := by
      have hc := hasDerivAt_comp_affine1D (a := 1) (b := T) (t := x) (by simpa using hF (x + T))
      simpa using hc
    exact (h1.sub (hF x)).congr_deriv (by rw [hper x, sub_self])
  have hconst : F (s + T) - F s = F (0 + T) - F 0 := by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u => F (u + T) - F u)
        (fun _ => (0 : ℝ)) hlt
        (fun x _ => (hdiff_d x).continuousAt.continuousWithinAt)
        (fun x _ => hdiff_d x)
      have hne : (0 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u => F (u + T) - F u)
        (fun _ => (0 : ℝ)) hgt
        (fun x _ => (hdiff_d x).continuousAt.continuousWithinAt)
        (fun x _ => hdiff_d x)
      have hne : s - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  have hTs : F (T + s) = F (s + T) := by ring_nf
  rw [zero_add] at hconst
  linarith

lemma cInt_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {a b : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc a b)) :
    cInt a b (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, cInt a b (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [cInt_const]; ring
  | insert i s his ih =>
      have hfi : ContinuousOn (f i) (Set.Icc a b) := hf i (Finset.mem_insert_self i s)
      have hfs : ContinuousOn (fun t => ∑ j ∈ s, f j t) (Set.Icc a b) := by
        have : ∀ j ∈ s, ContinuousOn (f j) (Set.Icc a b) :=
          fun j hj => hf j (Finset.mem_insert_of_mem hj)
        clear hfi ih his hf
        induction s using Finset.induction_on with
        | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)
        | insert k t hkt iht =>
            have hk := this k (Finset.mem_insert_self k t)
            have ht := iht (fun j hj => this j (Finset.mem_insert_of_mem hj))
            exact (contOn_pt_add hk ht).congr (fun x _ => Finset.sum_insert hkt)
      have hcongr : cInt a b (fun t => ∑ j ∈ insert i s, f j t) =
          cInt a b (fun t => f i t + ∑ j ∈ s, f j t) :=
        cInt_congr hab (fun t _ => Finset.sum_insert his)
      rw [hcongr, cInt_add hab hfi hfs,
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert his]

/-! ## Section 2: Division-Free Féjer Kernel, Parametric Bessel Bound, and Circle Poincaré -/

lemma cInt_cos_nat {m : ℕ} (hm : 1 ≤ m) :
    cInt 0 (2 * Real.pi) (fun t => Real.cos ((m : ℝ) * t)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let F : ℝ → ℝ := fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.cos ((m : ℝ) * t)) t := by
    intro t _
    have hc := hasDerivAt_comp_affine1D (a := (m : ℝ)) (b := 0) (t := t)
      (by simpa using Real.hasDerivAt_sin ((m : ℝ) * t))
    have hc' : HasDerivAt (fun u => Real.sin ((m : ℝ) * u))
        (Real.cos ((m : ℝ) * t) * (m : ℝ)) t := by simpa using hc
    exact (hc'.div_const (m : ℝ)).congr_deriv (mul_div_cancel_right₀ _ hm_ne)
  rw [cInt_deriv_eq_sub h2pi (cont_cos_mul (m : ℝ)).continuousOn hd]
  dsimp [F]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have : (m : ℝ) * (2 * Real.pi) = (2 * m : ℕ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsin]

lemma cInt_sin_nat (m : ℕ) :
    cInt 0 (2 * Real.pi) (fun t => Real.sin ((m : ℝ) * t)) = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, Real.sin_zero]
    rw [cInt_const]; ring
  · have hm_ne : (m : ℝ) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun t => -Real.cos ((m : ℝ) * t) / (m : ℝ)
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Real.sin ((m : ℝ) * t)) t := by
      intro t _
      have hc := hasDerivAt_comp_affine1D (a := (m : ℝ)) (b := 0) (t := t)
        (by simpa using Real.hasDerivAt_cos ((m : ℝ) * t))
      have hc' : HasDerivAt (fun u => Real.cos ((m : ℝ) * u))
          (-Real.sin ((m : ℝ) * t) * (m : ℝ)) t := by simpa using hc
      exact (hc'.neg.div_const (m : ℝ)).congr_deriv (by field_simp [hm_ne])
    rw [cInt_deriv_eq_sub h2pi (cont_sin_mul (m : ℝ)).continuousOn hd]
    dsimp [F]
    have hcos : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
      simpa [mul_comm] using Real.cos_nat_mul_two_pi m
    simp [hcos]

lemma cInt_cos_mul_cos {j l : ℕ} (_hj : 1 ≤ j) (hl : 1 ≤ l) :
    cInt 0 (2 * Real.pi) (fun t => Real.cos ((j : ℝ) * t) * Real.cos ((l : ℝ) * t)) =
      if j = l then Real.pi else 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpt : ∀ t : ℝ, Real.cos ((j : ℝ) * t) * Real.cos ((l : ℝ) * t) =
      (1 / 2 : ℝ) * (Real.cos (((j + l : ℕ) : ℝ) * t) +
        Real.cos (((max j l - min j l : ℕ) : ℝ) * t)) := by
    intro t
    have h1 : (((j + l : ℕ) : ℝ) * t) = (j : ℝ) * t + (l : ℝ) * t := by push_cast; ring
    have h2 : Real.cos (((max j l - min j l : ℕ) : ℝ) * t) =
        Real.cos ((j : ℝ) * t - (l : ℝ) * t) := by
      rcases le_total j l with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle, ← Real.cos_neg]
        congr 1; ring
      · rw [max_eq_left hge, min_eq_right hge, Nat.cast_sub hge]
        congr 1; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hc1 := (cont_cos_mul ((j + l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
  have hc2 := (cont_cos_mul ((max j l - min j l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
  rw [cInt_congr h2pi (fun t _ => hpt t), cInt_const_mul h2pi (1 / 2) (contOn_pt_add hc1 hc2),
    cInt_add h2pi hc1 hc2, cInt_cos_nat (by omega : 1 ≤ j + l), zero_add]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte, max_self, min_self, Nat.sub_self, Nat.cast_zero, zero_mul, Real.cos_zero]
    rw [cInt_const]; ring
  · have hdiff : 1 ≤ max j l - min j l := by omega
    simp only [hjl, ↓reduceIte]
    rw [cInt_cos_nat hdiff]; ring

lemma cInt_sin_mul_sin {j l : ℕ} (_hj : 1 ≤ j) (hl : 1 ≤ l) :
    cInt 0 (2 * Real.pi) (fun t => Real.sin ((j : ℝ) * t) * Real.sin ((l : ℝ) * t)) =
      if j = l then Real.pi else 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpt : ∀ t : ℝ, Real.sin ((j : ℝ) * t) * Real.sin ((l : ℝ) * t) =
      (1 / 2 : ℝ) * (Real.cos (((max j l - min j l : ℕ) : ℝ) * t) -
        Real.cos (((j + l : ℕ) : ℝ) * t)) := by
    intro t
    have h1 : (((j + l : ℕ) : ℝ) * t) = (j : ℝ) * t + (l : ℝ) * t := by push_cast; ring
    have h2 : Real.cos (((max j l - min j l : ℕ) : ℝ) * t) =
        Real.cos ((j : ℝ) * t - (l : ℝ) * t) := by
      rcases le_total j l with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle, ← Real.cos_neg]
        congr 1; ring
      · rw [max_eq_left hge, min_eq_right hge, Nat.cast_sub hge]
        congr 1; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hc1 := (cont_cos_mul ((max j l - min j l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
  have hc2 := (cont_cos_mul ((j + l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
  rw [cInt_congr h2pi (fun t _ => hpt t), cInt_const_mul h2pi (1 / 2) (contOn_pt_sub hc1 hc2),
    cInt_sub h2pi hc1 hc2, cInt_cos_nat (by omega : 1 ≤ j + l), sub_zero]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte, max_self, min_self, Nat.sub_self, Nat.cast_zero, zero_mul, Real.cos_zero]
    rw [cInt_const]; ring
  · have hdiff : 1 ≤ max j l - min j l := by omega
    simp only [hjl, ↓reduceIte]
    rw [cInt_cos_nat hdiff]; ring

lemma cInt_sin_mul_cos (j l : ℕ) :
    cInt 0 (2 * Real.pi) (fun t => Real.sin ((j : ℝ) * t) * Real.cos ((l : ℝ) * t)) = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rcases le_total l j with hle | hge
  · have hpt : ∀ t : ℝ, Real.sin ((j : ℝ) * t) * Real.cos ((l : ℝ) * t) =
        (1 / 2 : ℝ) * (Real.sin (((j + l : ℕ) : ℝ) * t) +
          Real.sin (((j - l : ℕ) : ℝ) * t)) := by
      intro t
      have h1 : (((j + l : ℕ) : ℝ) * t) = (j : ℝ) * t + (l : ℝ) * t := by push_cast; ring
      have h2 : (((j - l : ℕ) : ℝ) * t) = (j : ℝ) * t - (l : ℝ) * t := by
        rw [Nat.cast_sub hle]; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hc1 := (cont_sin_mul ((j + l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hc2 := (cont_sin_mul ((j - l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    rw [cInt_congr h2pi (fun t _ => hpt t), cInt_const_mul h2pi (1 / 2) (contOn_pt_add hc1 hc2),
      cInt_add h2pi hc1 hc2, cInt_sin_nat, cInt_sin_nat]; ring
  · have hpt : ∀ t : ℝ, Real.sin ((j : ℝ) * t) * Real.cos ((l : ℝ) * t) =
        (1 / 2 : ℝ) * (Real.sin (((j + l : ℕ) : ℝ) * t) -
          Real.sin (((l - j : ℕ) : ℝ) * t)) := by
      intro t
      have h1 : (((j + l : ℕ) : ℝ) * t) = (j : ℝ) * t + (l : ℝ) * t := by push_cast; ring
      have h2 : Real.sin (((l - j : ℕ) : ℝ) * t) = -Real.sin ((j : ℝ) * t - (l : ℝ) * t) := by
        rw [Nat.cast_sub hge, ← Real.sin_neg]; congr 1; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hc1 := (cont_sin_mul ((j + l : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hc2 := (cont_sin_mul ((l - j : ℕ) : ℝ)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    rw [cInt_congr h2pi (fun t _ => hpt t), cInt_const_mul h2pi (1 / 2) (contOn_pt_sub hc1 hc2),
      cInt_sub h2pi hc1 hc2, cInt_sin_nat, cInt_sin_nat]; ring

/-- **Division-Free Polynomial Féjer Kernel**
`K_N(θ) = [(∑_{j=0}^N cos(j θ))² + (∑_{j=0}^N sin(j θ))²] / (N + 1) ≥ 0`. -/
noncomputable def fejerKernel (N : ℕ) (θ : ℝ) : ℝ :=
  ((∑ j ∈ Finset.range (N + 1), Real.cos ((j : ℝ) * θ)) ^ 2 +
   (∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * θ)) ^ 2) / ((N + 1 : ℕ) : ℝ)

lemma fejerKernel_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ fejerKernel N θ := by
  unfold fejerKernel
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)

lemma continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  have hc : Continuous (fun θ : ℝ => ∑ j ∈ Finset.range (N + 1), Real.cos ((j : ℝ) * θ)) :=
    continuous_finsetSum _ (fun j _ => cont_cos_mul (j : ℝ))
  have hs : Continuous (fun θ : ℝ => ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * θ)) :=
    continuous_finsetSum _ (fun j _ => cont_sin_mul (j : ℝ))
  exact (pcont_add (pcont_sq hc) (pcont_sq hs)).div_const _

lemma fejerKernel_step (N : ℕ) (θ : ℝ) :
    ((N + 2 : ℕ) : ℝ) * fejerKernel (N + 1) θ - ((N + 1 : ℕ) : ℝ) * fejerKernel N θ =
      1 + 2 * ∑ l ∈ Finset.range (N + 1), Real.cos (((l + 1 : ℕ) : ℝ) * θ) := by
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hN2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold fejerKernel
  rw [mul_div_cancel₀ _ hN2, mul_div_cancel₀ _ hN1]
  rw [Finset.sum_range_succ (fun j => Real.cos ((j : ℝ) * θ)) (N + 1),
    Finset.sum_range_succ (fun j => Real.sin ((j : ℝ) * θ)) (N + 1)]
  set C := ∑ j ∈ Finset.range (N + 1), Real.cos ((j : ℝ) * θ)
  set S := ∑ j ∈ Finset.range (N + 1), Real.sin ((j : ℝ) * θ)
  have hcs := Real.cos_sq_add_sin_sq (((N + 1 : ℕ) : ℝ) * θ)
  have hexp :
      (C + Real.cos (((N + 1 : ℕ) : ℝ) * θ)) ^ 2 + (S + Real.sin (((N + 1 : ℕ) : ℝ) * θ)) ^ 2 -
        (C ^ 2 + S ^ 2) =
      1 + 2 * (C * Real.cos (((N + 1 : ℕ) : ℝ) * θ) + S * Real.sin (((N + 1 : ℕ) : ℝ) * θ)) := by
    linear_combination hcs
  rw [hexp]
  congr 1; congr 1
  dsimp [C, S]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  have href :
      (∑ j ∈ Finset.range (N + 1),
        (Real.cos ((j : ℝ) * θ) * Real.cos (((N + 1 : ℕ) : ℝ) * θ) +
         Real.sin ((j : ℝ) * θ) * Real.sin (((N + 1 : ℕ) : ℝ) * θ))) =
      ∑ j ∈ Finset.range (N + 1), Real.cos (((N + 1 - j : ℕ) : ℝ) * θ) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_le : j ≤ N + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hsub : (((N + 1 - j : ℕ) : ℝ) * θ) = ((N + 1 : ℕ) : ℝ) * θ - (j : ℝ) * θ := by
      rw [Nat.cast_sub hj_le]; ring
    rw [hsub, Real.cos_sub]; ring
  rw [href]
  have hrev := Finset.sum_range_reflect (fun k => Real.cos (((k + 1 : ℕ) : ℝ) * θ)) (N + 1)
  refine Eq.trans ?_ hrev
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < N + 1 := Finset.mem_range.mp hj
  have hnat : N + 1 - j = N + 1 - 1 - j + 1 := by omega
  rw [hnat]

lemma fejerKernel_trig_sum (N : ℕ) (θ : ℝ) :
    ((N + 1 : ℕ) : ℝ) * fejerKernel N θ =
      ((N + 1 : ℕ) : ℝ) +
        2 * ∑ l ∈ Finset.range N, ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ) := by
  induction N with
  | zero =>
      unfold fejerKernel
      simp
  | succ N ih =>
      have hstep := fejerKernel_step N θ
      have hlhs : ((N + 2 : ℕ) : ℝ) * fejerKernel (N + 1) θ =
          ((N + 1 : ℕ) : ℝ) * fejerKernel N θ +
            (1 + 2 * ∑ l ∈ Finset.range (N + 1), Real.cos (((l + 1 : ℕ) : ℝ) * θ)) := by
        linarith
      rw [hlhs, ih]
      rw [Finset.sum_range_succ
        (fun l => ((N + 1 - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ)) N,
        Finset.sum_range_succ (fun l => Real.cos (((l + 1 : ℕ) : ℝ) * θ)) N]
      have htop : N + 1 - N = 1 := by omega
      rw [htop]
      have hcomb :
          (∑ l ∈ Finset.range N, ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ)) +
            (∑ l ∈ Finset.range N, Real.cos (((l + 1 : ℕ) : ℝ) * θ)) =
          ∑ l ∈ Finset.range N, ((N + 1 - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hl_lt : l < N := Finset.mem_range.mp hl
        have hnat : N + 1 - l = (N - l) + 1 := by omega
        rw [hnat]; push_cast; ring
      rw [← hcomb]; push_cast; ring

/-- **Division-Free Tail Identity for the Féjer Kernel**:
`2 (1 - cos θ) (N + 1) K_N(θ) = 2 (1 - cos ((N + 1) θ)) ≤ 4`. -/
lemma fejerKernel_tail_identity (N : ℕ) (θ : ℝ) :
    2 * (1 - Real.cos θ) * (((N + 1 : ℕ) : ℝ) * fejerKernel N θ) =
      2 * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * θ)) := by
  induction N with
  | zero =>
      unfold fejerKernel
      simp
  | succ N ih =>
      have hstep := fejerKernel_step N θ
      have hsplit :
          2 * (1 - Real.cos θ) * (((N + 2 : ℕ) : ℝ) * fejerKernel (N + 1) θ) =
            2 * (1 - Real.cos θ) * (((N + 1 : ℕ) : ℝ) * fejerKernel N θ) +
            2 * (1 - Real.cos θ) *
              (1 + 2 * ∑ l ∈ Finset.range (N + 1), Real.cos (((l + 1 : ℕ) : ℝ) * θ)) := by
        linear_combination 2 * (1 - Real.cos θ) * hstep
      rw [hsplit, ih]
      have htele : ∀ M : ℕ,
          2 * (1 - Real.cos θ) *
            (1 + 2 * ∑ l ∈ Finset.range M, Real.cos (((l + 1 : ℕ) : ℝ) * θ)) =
          2 * (Real.cos ((M : ℝ) * θ) - Real.cos (((M + 1 : ℕ) : ℝ) * θ)) := by
        intro M
        induction M with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hlin :
                2 * (1 - Real.cos θ) *
                  (1 + 2 * ((∑ l ∈ Finset.range m, Real.cos (((l + 1 : ℕ) : ℝ) * θ)) +
                    Real.cos (((m + 1 : ℕ) : ℝ) * θ))) =
                2 * (1 - Real.cos θ) *
                  (1 + 2 * ∑ l ∈ Finset.range m, Real.cos (((l + 1 : ℕ) : ℝ) * θ)) +
                4 * (1 - Real.cos θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by ring
            rw [hlin, ihm]
            have hprod : 2 * Real.cos θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
                Real.cos (((m + 2 : ℕ) : ℝ) * θ) + Real.cos ((m : ℝ) * θ) := by
              have h1 : (((m + 2 : ℕ) : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) + θ := by
                push_cast; ring
              have h2 : ((m : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) - θ := by
                push_cast; ring
              rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
            linarith
      rw [htele (N + 1)]; ring

lemma cInt_fejerKernel (N : ℕ) :
    cInt 0 (2 * Real.pi) (fejerKernel N) = 2 * Real.pi := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpt : ∀ θ : ℝ, fejerKernel N θ =
      1 + (2 / ((N + 1 : ℕ) : ℝ)) *
        ∑ l ∈ Finset.range N, ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ) := by
    intro θ
    have h := fejerKernel_trig_sum N θ
    calc fejerKernel N θ = (((N + 1 : ℕ) : ℝ) * fejerKernel N θ) / ((N + 1 : ℕ) : ℝ) := by
          field_simp [hN1]
      _ = 1 + (2 / ((N + 1 : ℕ) : ℝ)) *
            ∑ l ∈ Finset.range N, ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ) := by
          rw [h, add_div, div_self hN1]; ring
  have hterm_c : ∀ l : ℕ, ContinuousOn
      (fun θ => ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ))
      (Set.Icc 0 (2 * Real.pi)) :=
    fun l => (pcont_const_mul _ (cont_cos_mul ((l + 1 : ℕ) : ℝ))).continuousOn
  have hsum_c : ContinuousOn
      (fun θ => ∑ l ∈ Finset.range N, ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ))
      (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_finsetSum _ (fun l _ => pcont_const_mul _ (cont_cos_mul ((l + 1 : ℕ) : ℝ)))).continuousOn
  rw [cInt_congr h2pi (fun θ _ => hpt θ),
    cInt_add h2pi continuousOn_const (contOn_pt_const_mul _ hsum_c),
    cInt_const, cInt_const_mul h2pi _ hsum_c,
    cInt_finset_sum (Finset.range N) h2pi (fun l _ => hterm_c l)]
  have hzero : ∑ l ∈ Finset.range N,
      cInt 0 (2 * Real.pi) (fun θ => ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * θ)) = 0 :=
    Finset.sum_eq_zero (fun l _ => by
      rw [cInt_const_mul h2pi _ (cont_cos_mul ((l + 1 : ℕ) : ℝ)).continuousOn,
        cInt_cos_nat (by omega : 1 ≤ l + 1), mul_zero])
  rw [hzero]; ring

/-- Lower bound `1 - cos θ ≥ 1 - cos δ > 0` for `δ ∈ (0, π)` and `θ ∈ [δ, 2π - δ]`. -/
lemma cos_le_cos_on_middle_arc {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    Real.cos δ < 1 ∧
    ∀ θ ∈ Set.Icc δ (2 * Real.pi - δ), Real.cos θ ≤ Real.cos δ := by
  refine ⟨?_, fun θ hθ => ?_⟩
  · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (le_of_lt hδpi) hδ0
    rwa [Real.cos_zero] at hlt
  · by_cases hle : θ ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hδ0) hle hθ.1
    · have hgt : Real.pi < θ := lt_of_not_ge hle
      have hsub_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
      have hsub_ge : δ ≤ 2 * Real.pi - θ := by linarith [hθ.2]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hδ0) hsub_le hsub_ge
      rwa [Real.cos_two_pi_sub] at hc

/-- Fourier mode functionals along `φ ∈ [0, 2π]` for `U : ℝ × Sigma → ℝ` (`l : ℕ` indexes mode `l + 1`). -/
noncomputable def phiMeanMode {Sigma : Type*} (U : ℝ × Sigma → ℝ) (p : Sigma) : ℝ :=
  (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) (fun φ => U (φ, p))

noncomputable def phiCosMode {Sigma : Type*} (U : ℝ × Sigma → ℝ) (l : ℕ) (p : Sigma) : ℝ :=
  (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ => U (φ, p) * Real.cos (((l + 1 : ℕ) : ℝ) * φ))

noncomputable def phiSinMode {Sigma : Type*} (U : ℝ × Sigma → ℝ) (l : ℕ) (p : Sigma) : ℝ :=
  (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ => U (φ, p) * Real.sin (((l + 1 : ℕ) : ℝ) * φ))

noncomputable def fejerCesaro {Sigma : Type*} (N : ℕ) (U : ℝ × Sigma → ℝ) (q : ℝ × Sigma) : ℝ :=
  (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) (fun θ => U (q.1 - θ, q.2) * fejerKernel N θ)

lemma continuous_phiMeanMode {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    {U : ℝ × Sigma → ℝ} (hU : Continuous U) :
    Continuous (phiMeanMode U) :=
  pcont_const_mul (1 / (2 * Real.pi)) (cInt_continuous_param (by positivity) hU)

lemma continuous_phiCosMode {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    {U : ℝ × Sigma → ℝ} (hU : Continuous U) (l : ℕ) :
    Continuous (phiCosMode U l) :=
  pcont_const_mul (1 / Real.pi)
    (cInt_continuous_param (le_of_lt (mul_pos two_pos Real.pi_pos))
      (F := fun q : ℝ × Sigma => U q * Real.cos (((l + 1 : ℕ) : ℝ) * q.1))
      (pcont_mul hU (Real.continuous_cos.comp (pcont_const_mul ((l + 1 : ℕ) : ℝ) continuous_fst))))

lemma continuous_phiSinMode {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    {U : ℝ × Sigma → ℝ} (hU : Continuous U) (l : ℕ) :
    Continuous (phiSinMode U l) :=
  pcont_const_mul (1 / Real.pi)
    (cInt_continuous_param (le_of_lt (mul_pos two_pos Real.pi_pos))
      (F := fun q : ℝ × Sigma => U q * Real.sin (((l + 1 : ℕ) : ℝ) * q.1))
      (pcont_mul hU (Real.continuous_sin.comp (pcont_const_mul ((l + 1 : ℕ) : ℝ) continuous_fst))))

/-- Exact expansion of `fejerCesaro N U (φ, p)` into finite Fourier modes `0 .. N`. -/
lemma fejerCesaro_eq_modes {Sigma : Type*} {U : ℝ × Sigma → ℝ}
    (hU_slice : ∀ p : Sigma, Continuous (fun φ => U (φ, p)))
    (hper : ∀ (φ : ℝ) (p : Sigma), U (φ + 2 * Real.pi, p) = U (φ, p))
    (N : ℕ) (φ : ℝ) (p : Sigma) :
    fejerCesaro N U (φ, p) =
      phiMeanMode U p +
        ∑ l ∈ Finset.range N,
          (((N - l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
            (phiCosMode U l p * Real.cos (((l + 1 : ℕ) : ℝ) * φ) +
             phiSinMode U l p * Real.sin (((l + 1 : ℕ) : ℝ) * φ)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold fejerCesaro
  dsimp only
  have hrefl :
      cInt 0 (2 * Real.pi) (fun θ => U (φ - θ, p) * fejerKernel N θ) =
      cInt 0 (2 * Real.pi) (fun t => U (t, p) * fejerKernel N (φ - t)) := by
    rw [← cInt_reflect 0 (2 * Real.pi) (fun θ => U (φ - θ, p) * fejerKernel N θ)]
    let g : ℝ → ℝ := fun t => U (t, p) * fejerKernel N (φ - t)
    have hg_c : Continuous g :=
      pcont_mul (hU_slice p) ((continuous_fejerKernel N).comp (pcont_sub continuous_const continuous_id))
    have hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t := by
      intro t; dsimp [g]
      rw [hper t p]
      congr 1; unfold fejerKernel
      have hc : ∀ j : ℕ, Real.cos ((j : ℝ) * (φ - (t + 2 * Real.pi))) =
          Real.cos ((j : ℝ) * (φ - t)) := by
        intro j
        have : (j : ℝ) * (φ - (t + 2 * Real.pi)) = (j : ℝ) * (φ - t) - (j : ℕ) * (2 * Real.pi) := by
          ring
        rw [this, Real.cos_sub_nat_mul_two_pi]
      have hs : ∀ j : ℕ, Real.sin ((j : ℝ) * (φ - (t + 2 * Real.pi))) =
          Real.sin ((j : ℝ) * (φ - t)) := by
        intro j
        have : (j : ℝ) * (φ - (t + 2 * Real.pi)) = (j : ℝ) * (φ - t) - (j : ℕ) * (2 * Real.pi) := by
          ring
        rw [this, Real.sin_sub_nat_mul_two_pi]
      simp_rw [hc, hs]
    have hsh := cInt_periodic_shift h2pi hg_c hg_per (φ - 2 * Real.pi)
    rw [← hsh]
    refine cInt_congr h2pi (fun t _ => ?_)
    dsimp [g]
    have h1 : φ - (0 + 2 * Real.pi - t) = t + (φ - 2 * Real.pi) := by ring
    have h2 : 0 + 2 * Real.pi - t = φ - (t + (φ - 2 * Real.pi)) := by ring
    rw [h1, h2]
  rw [hrefl]
  let modeTerm : ℕ → ℝ → ℝ := fun l t =>
    (2 * ((N - l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
      (Real.cos (((l + 1 : ℕ) : ℝ) * φ) * (U (t, p) * Real.cos (((l + 1 : ℕ) : ℝ) * t)) +
       Real.sin (((l + 1 : ℕ) : ℝ) * φ) * (U (t, p) * Real.sin (((l + 1 : ℕ) : ℝ) * t)))
  have hmode_c : ∀ l : ℕ, Continuous (modeTerm l) := fun l =>
    pcont_const_mul _
      (pcont_add
        (pcont_const_mul _ (pcont_mul (hU_slice p) (cont_cos_mul ((l + 1 : ℕ) : ℝ))))
        (pcont_const_mul _ (pcont_mul (hU_slice p) (cont_sin_mul ((l + 1 : ℕ) : ℝ)))))
  have hpt : ∀ t : ℝ, U (t, p) * fejerKernel N (φ - t) =
      U (t, p) + ∑ l ∈ Finset.range N, modeTerm l t := by
    intro t
    have hK := fejerKernel_trig_sum N (φ - t)
    have hK' : fejerKernel N (φ - t) =
        1 + ∑ l ∈ Finset.range N,
          (2 * ((N - l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
            Real.cos (((l + 1 : ℕ) : ℝ) * (φ - t)) := by
      calc fejerKernel N (φ - t) =
            (((N + 1 : ℕ) : ℝ) * fejerKernel N (φ - t)) / ((N + 1 : ℕ) : ℝ) := by
            field_simp [hN1]
        _ = _ := by
            rw [hK, add_div, div_self hN1]
            congr 1
            have hfactor :
                (2 * ∑ l ∈ Finset.range N,
                  ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * (φ - t))) /
                  ((N + 1 : ℕ) : ℝ) =
                (2 / ((N + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range N,
                  ((N - l : ℕ) : ℝ) * Real.cos (((l + 1 : ℕ) : ℝ) * (φ - t)) := by ring
            rw [hfactor, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hK', mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun l _ => ?_)
    dsimp [modeTerm]
    have hdiff : (((l + 1 : ℕ) : ℝ) * (φ - t)) =
        (((l + 1 : ℕ) : ℝ) * φ) - (((l + 1 : ℕ) : ℝ) * t) := by ring
    rw [hdiff, Real.cos_sub]; ring
  have hsum_c : ContinuousOn (fun t => ∑ l ∈ Finset.range N, modeTerm l t)
      (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_finsetSum _ (fun l _ => hmode_c l)).continuousOn
  rw [cInt_congr h2pi (fun t _ => hpt t), cInt_add h2pi (hU_slice p).continuousOn hsum_c,
    mul_add]
  congr 1
  rw [cInt_finset_sum (Finset.range N) h2pi (fun l _ => (hmode_c l).continuousOn),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  dsimp only [modeTerm]
  have hcl : ContinuousOn (fun t => U (t, p) * Real.cos (((l + 1 : ℕ) : ℝ) * t))
      (Set.Icc 0 (2 * Real.pi)) :=
    (pcont_mul (hU_slice p) (cont_cos_mul ((l + 1 : ℕ) : ℝ))).continuousOn
  have hsl : ContinuousOn (fun t => U (t, p) * Real.sin (((l + 1 : ℕ) : ℝ) * t))
      (Set.Icc 0 (2 * Real.pi)) :=
    (pcont_mul (hU_slice p) (cont_sin_mul ((l + 1 : ℕ) : ℝ))).continuousOn
  rw [cInt_const_mul h2pi _ (contOn_pt_add (contOn_pt_const_mul _ hcl) (contOn_pt_const_mul _ hsl)),
    cInt_add h2pi (contOn_pt_const_mul _ hcl) (contOn_pt_const_mul _ hsl),
    cInt_const_mul h2pi _ hcl, cInt_const_mul h2pi _ hsl]
  unfold phiCosMode phiSinMode
  field_simp [hpi_ne, hN1]

/-- Uniform Féjer approximation `|fejerCesaro N U (φ, p) - U (φ, p)| ≤ ε` simultaneously across all
`(φ, p) ∈ [0, 2π] × Sigma` for compact `Sigma`. -/
lemma fejerCesaro_uniform_approx {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    {U : ℝ × Sigma → ℝ} (hU : Continuous U)
    (hper : ∀ (φ : ℝ) (p : Sigma), U (φ + 2 * Real.pi, p) = U (φ, p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ p : Sigma,
        |fejerCesaro N U (φ, p) - U (φ, p)| ≤ ε := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hbig : (-2 * Real.pi : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_pos]
  have hcomp_big : IsCompact (Set.Icc (-2 * Real.pi) (4 * Real.pi) ×ˢ (Set.univ : Set Sigma)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp_big.exists_bound_of_continuousOn hU.continuousOn
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU_bnd : ∀ φ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi), ∀ p : Sigma, |U (φ, p)| ≤ M :=
    fun φ hφ p => le_trans (by simpa [Real.norm_eq_abs] using hC (φ, p) ⟨hφ, trivial⟩) (le_max_left _ _)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := compact_Icc_slice_uniform_delta hbig hU (half_pos hε)
  let δ : ℝ := min (δ₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos Real.pi_pos)
  have hδ_lt_pi : δ < Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  have hδ_le_δ₀ : δ ≤ δ₀ := le_trans (min_le_left _ _) (by linarith)
  obtain ⟨hcosδ_lt, hcos_mid⟩ := cos_le_cos_on_middle_arc hδ_pos hδ_lt_pi
  have hgap_cos : 0 < 1 - Real.cos δ := sub_pos.mpr hcosδ_lt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((8 * M) / ((1 - Real.cos δ) * ε))
  refine ⟨N₀, fun N hN φ hφ p => ?_⟩
  have hdiff : fejerCesaro N U (φ, p) - U (φ, p) =
      (1 / (2 * Real.pi)) *
        cInt 0 (2 * Real.pi) (fun θ => (U (φ - θ, p) - U (φ, p)) * fejerKernel N θ) := by
    unfold fejerCesaro
    dsimp only
    have h1 : U (φ, p) = (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi)
        (fun θ => U (φ, p) * fejerKernel N θ) := by
      rw [cInt_const_mul h2pi _ (continuous_fejerKernel N).continuousOn, cInt_fejerKernel]
      field_simp [ne_of_gt Real.pi_pos]
    conv_lhs => rhs; rw [h1]
    have hcA : ContinuousOn (fun θ => U (φ - θ, p) * fejerKernel N θ) (Set.Icc 0 (2 * Real.pi)) :=
      (pcont_mul (hU.comp ((pcont_sub continuous_const continuous_id).prodMk continuous_const))
        (continuous_fejerKernel N)).continuousOn
    have hcB : ContinuousOn (fun θ => U (φ, p) * fejerKernel N θ) (Set.Icc 0 (2 * Real.pi)) :=
      (pcont_const_mul (U (φ, p)) (continuous_fejerKernel N)).continuousOn
    rw [← mul_sub, ← cInt_sub h2pi hcA hcB]
    congr 1; exact cInt_congr h2pi (fun θ _ => by ring)
  have hpt_bound : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |(U (φ - θ, p) - U (φ, p)) * fejerKernel N θ| ≤
        (ε / 2) * fejerKernel N θ + (4 * M) / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ)) := by
    intro θ hθ
    rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg N θ)]
    have h2M_nn : 0 ≤ (4 * M) / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ)) := by positivity
    have hK_nn : 0 ≤ (ε / 2) * fejerKernel N θ :=
      mul_nonneg (le_of_lt (half_pos hε)) (fejerKernel_nonneg N θ)
    by_cases hmid : θ ∈ Set.Icc δ (2 * Real.pi - δ)
    · have hφ_mem : φ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
      have hφθ_mem : φ - θ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
        ⟨by linarith [hφ.1, hθ.2, Real.pi_pos], by linarith [hφ.2, hθ.1, Real.pi_pos]⟩
      have hΔU : |U (φ - θ, p) - U (φ, p)| ≤ 2 * M := by
        have := abs_sub (U (φ - θ, p)) (U (φ, p))
        linarith [hU_bnd (φ - θ) hφθ_mem p, hU_bnd φ hφ_mem p]
      have hK_tail : fejerKernel N θ ≤ 2 / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ)) := by
        have htail := fejerKernel_tail_identity N θ
        have hcos_le := hcos_mid θ hmid
        have h1 : 2 * (1 - Real.cos δ) * (((N + 1 : ℕ) : ℝ) * fejerKernel N θ) ≤
            2 * (1 - Real.cos θ) * (((N + 1 : ℕ) : ℝ) * fejerKernel N θ) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (by positivity) (fejerKernel_nonneg N θ))
        have h2 : 2 * (1 - Real.cos (((N + 1 : ℕ) : ℝ) * θ)) ≤ 4 := by
          linarith [Real.neg_one_le_cos (((N + 1 : ℕ) : ℝ) * θ)]
        have h3 : (1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ) * fejerKernel N θ ≤ 2 := by
          linarith [htail, h1, h2]
        exact (le_div_iff₀' (by positivity)).mpr h3
      have hprod : |U (φ - θ, p) - U (φ, p)| * fejerKernel N θ ≤
          (4 * M) / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ)) := by
        calc |U (φ - θ, p) - U (φ, p)| * fejerKernel N θ
            ≤ (2 * M) * (2 / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ))) :=
              mul_le_mul hΔU hK_tail (fejerKernel_nonneg N θ) (by positivity)
          _ = (4 * M) / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ)) := by ring
      linarith
    · by_cases hleft : θ < δ
      · have hφ_mem : φ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
        have hφθ_mem : φ - θ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hφ.1, hθ.2, Real.pi_pos], by linarith [hφ.2, hθ.1, Real.pi_pos]⟩
        have hdist : |(φ - θ) - φ| ≤ δ₀ := by
          have : (φ - θ) - φ = -θ := by ring
          rw [this, abs_neg, abs_of_nonneg hθ.1]; linarith
        have hsmall := hδ₀ (φ - θ) hφθ_mem φ hφ_mem hdist p
        have hprod := mul_le_mul_of_nonneg_right hsmall (fejerKernel_nonneg N θ)
        linarith
      · have hright : 2 * Real.pi - δ < θ := by
          by_contra hle_r
          exact hmid ⟨le_of_not_gt hleft, le_of_not_gt hle_r⟩
        have hper_eq : U (φ - θ, p) = U (φ - θ + 2 * Real.pi, p) := (hper (φ - θ) p).symm
        rw [hper_eq]
        have hφ_mem : φ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
        have hφθ_mem : φ - θ + 2 * Real.pi ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hφ.1, hθ.2, Real.pi_pos], by linarith [hφ.2, hθ.1, Real.pi_pos]⟩
        have hdist : |(φ - θ + 2 * Real.pi) - φ| ≤ δ₀ := by
          have : (φ - θ + 2 * Real.pi) - φ = 2 * Real.pi - θ := by ring
          rw [this, abs_of_nonneg (by linarith [hθ.2])]; linarith
        have hsmall := hδ₀ (φ - θ + 2 * Real.pi) hφθ_mem φ hφ_mem hdist p
        have hprod := mul_le_mul_of_nonneg_right hsmall (fejerKernel_nonneg N θ)
        linarith
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  set CN : ℝ := (4 * M) / ((1 - Real.cos δ) * ((N + 1 : ℕ) : ℝ))
  have hint_c : ContinuousOn (fun θ => (U (φ - θ, p) - U (φ, p)) * fejerKernel N θ)
      (Set.Icc 0 (2 * Real.pi)) :=
    (pcont_mul
      (pcont_sub (hU.comp ((pcont_sub continuous_const continuous_id).prodMk continuous_const))
        continuous_const)
      (continuous_fejerKernel N)).continuousOn
  have hrhs_c : ContinuousOn (fun θ => (ε / 2) * fejerKernel N θ + CN)
      (Set.Icc 0 (2 * Real.pi)) :=
    (pcont_add (pcont_const_mul (ε / 2) (continuous_fejerKernel N)) continuous_const).continuousOn
  have hint_up :
      cInt 0 (2 * Real.pi) (fun θ => (U (φ - θ, p) - U (φ, p)) * fejerKernel N θ) ≤
      cInt 0 (2 * Real.pi) (fun θ => (ε / 2) * fejerKernel N θ + CN) :=
    cInt_mono h2pi hint_c hrhs_c (fun θ hθ => le_trans (le_abs_self _) (hpt_bound θ hθ))
  have hint_lo :
      -(cInt 0 (2 * Real.pi) (fun θ => (ε / 2) * fejerKernel N θ + CN)) ≤
      cInt 0 (2 * Real.pi) (fun θ => (U (φ - θ, p) - U (φ, p)) * fejerKernel N θ) := by
    have hneg_eq : -(cInt 0 (2 * Real.pi) (fun θ => (ε / 2) * fejerKernel N θ + CN)) =
        cInt 0 (2 * Real.pi) (fun θ => (-1 : ℝ) * ((ε / 2) * fejerKernel N θ + CN)) := by
      rw [cInt_const_mul h2pi (-1) hrhs_c]; ring
    rw [hneg_eq]
    exact cInt_mono h2pi (contOn_pt_const_mul (-1) hrhs_c) hint_c (fun θ hθ => by
      have hb := hpt_bound θ hθ
      linarith [neg_abs_le ((U (φ - θ, p) - U (φ, p)) * fejerKernel N θ)])
  have habs_le :
      |cInt 0 (2 * Real.pi) (fun θ => (U (φ - θ, p) - U (φ, p)) * fejerKernel N θ)| ≤
      cInt 0 (2 * Real.pi) (fun θ => (ε / 2) * fejerKernel N θ + CN) :=
    abs_le.mpr ⟨hint_lo, hint_up⟩
  have hrhs_val :
      cInt 0 (2 * Real.pi) (fun θ => (ε / 2) * fejerKernel N θ + CN) =
        2 * Real.pi * (ε / 2) + 2 * Real.pi * CN := by
    rw [cInt_add h2pi (contOn_pt_const_mul _ (continuous_fejerKernel N).continuousOn)
      continuousOn_const,
      cInt_const_mul h2pi _ (continuous_fejerKernel N).continuousOn, cInt_fejerKernel, cInt_const]
    ring
  have hCN_le : CN ≤ ε / 2 := by
    dsimp [CN]
    have hN_gt : (8 * M) / ((1 - Real.cos δ) * ε) < ((N + 1 : ℕ) : ℝ) := by
      have : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hN
      exact lt_trans hN₀ this
    rw [div_lt_iff₀ (by positivity)] at hN_gt
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [hrhs_val] at habs_le
  have hmul := mul_le_mul_of_nonneg_left habs_le (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  have hsimp : (1 / (2 * Real.pi)) * (2 * Real.pi * (ε / 2) + 2 * Real.pi * CN) = ε / 2 + CN := by
    field_simp [ne_of_gt Real.pi_pos]
  linarith

/-- Finite trigonometric polynomial `a₀ + ∑_{l=0}^{N-1} (a_l cos((l+1)φ) + b_l sin((l+1)φ))`. -/
noncomputable def trigPoly (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (φ : ℝ) : ℝ :=
  a₀ + ∑ l ∈ Finset.range N,
    (a l * Real.cos (((l + 1 : ℕ) : ℝ) * φ) + b l * Real.sin (((l + 1 : ℕ) : ℝ) * φ))

lemma continuous_trigPoly (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    Continuous (trigPoly N a₀ a b) :=
  pcont_add continuous_const (continuous_finsetSum _ (fun l _ =>
    pcont_add (pcont_const_mul (a l) (cont_cos_mul ((l + 1 : ℕ) : ℝ)))
      (pcont_const_mul (b l) (cont_sin_mul ((l + 1 : ℕ) : ℝ)))))

lemma cInt_trigPoly_mul_cos_top (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    cInt 0 (2 * Real.pi)
      (fun φ => trigPoly N a₀ a b φ * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcos_c := cont_cos_mul ((N + 1 : ℕ) : ℝ)
  let term : ℕ → ℝ → ℝ := fun l φ =>
    a l * (Real.cos (((l + 1 : ℕ) : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) +
    b l * (Real.sin (((l + 1 : ℕ) : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ))
  have hterm_c : ∀ l : ℕ, Continuous (term l) := fun l =>
    pcont_add (pcont_const_mul (a l) (pcont_mul (cont_cos_mul ((l + 1 : ℕ) : ℝ)) hcos_c))
      (pcont_const_mul (b l) (pcont_mul (cont_sin_mul ((l + 1 : ℕ) : ℝ)) hcos_c))
  have hpt : ∀ φ : ℝ, trigPoly N a₀ a b φ * Real.cos (((N + 1 : ℕ) : ℝ) * φ) =
      a₀ * Real.cos (((N + 1 : ℕ) : ℝ) * φ) + ∑ l ∈ Finset.range N, term l φ := by
    intro φ; unfold trigPoly; rw [add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl (fun l _ => by dsimp [term]; ring)
  have h1c := (pcont_const_mul a₀ hcos_c).continuousOn (s := Set.Icc 0 (2 * Real.pi))
  have h2c := (continuous_finsetSum (Finset.range N) (fun l _ => hterm_c l)).continuousOn
      (s := Set.Icc 0 (2 * Real.pi))
  rw [cInt_congr h2pi (fun φ _ => hpt φ), cInt_add h2pi h1c h2c,
    cInt_const_mul h2pi a₀ hcos_c.continuousOn, cInt_cos_nat (by omega : 1 ≤ N + 1), mul_zero,
    zero_add, cInt_finset_sum (Finset.range N) h2pi (fun l _ => (hterm_c l).continuousOn)]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  dsimp only [term]
  have hl_lt : l < N := Finset.mem_range.mp hl
  have hne : l + 1 ≠ N + 1 := by omega
  have hcc := (pcont_mul (cont_cos_mul ((l + 1 : ℕ) : ℝ)) hcos_c).continuousOn
      (s := Set.Icc 0 (2 * Real.pi))
  have hsc := (pcont_mul (cont_sin_mul ((l + 1 : ℕ) : ℝ)) hcos_c).continuousOn
      (s := Set.Icc 0 (2 * Real.pi))
  rw [cInt_add h2pi (contOn_pt_const_mul _ hcc) (contOn_pt_const_mul _ hsc),
    cInt_const_mul h2pi _ hcc, cInt_const_mul h2pi _ hsc,
    cInt_cos_mul_cos (by omega) (by omega), cInt_sin_mul_cos]
  simp only [hne, ↓reduceIte, mul_zero, add_zero]

lemma cInt_trigPoly_mul_sin_top (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    cInt 0 (2 * Real.pi)
      (fun φ => trigPoly N a₀ a b φ * Real.sin (((N + 1 : ℕ) : ℝ) * φ)) = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsin_c := cont_sin_mul ((N + 1 : ℕ) : ℝ)
  let term : ℕ → ℝ → ℝ := fun l φ =>
    a l * (Real.sin (((N + 1 : ℕ) : ℝ) * φ) * Real.cos (((l + 1 : ℕ) : ℝ) * φ)) +
    b l * (Real.sin (((l + 1 : ℕ) : ℝ) * φ) * Real.sin (((N + 1 : ℕ) : ℝ) * φ))
  have hterm_c : ∀ l : ℕ, Continuous (term l) := fun l =>
    pcont_add (pcont_const_mul (a l) (pcont_mul hsin_c (cont_cos_mul ((l + 1 : ℕ) : ℝ))))
      (pcont_const_mul (b l) (pcont_mul (cont_sin_mul ((l + 1 : ℕ) : ℝ)) hsin_c))
  have hpt : ∀ φ : ℝ, trigPoly N a₀ a b φ * Real.sin (((N + 1 : ℕ) : ℝ) * φ) =
      a₀ * Real.sin (((N + 1 : ℕ) : ℝ) * φ) + ∑ l ∈ Finset.range N, term l φ := by
    intro φ; unfold trigPoly; rw [add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl (fun l _ => by dsimp [term]; ring)
  have h1c := (pcont_const_mul a₀ hsin_c).continuousOn (s := Set.Icc 0 (2 * Real.pi))
  have h2c := (continuous_finsetSum (Finset.range N) (fun l _ => hterm_c l)).continuousOn
      (s := Set.Icc 0 (2 * Real.pi))
  rw [cInt_congr h2pi (fun φ _ => hpt φ), cInt_add h2pi h1c h2c,
    cInt_const_mul h2pi a₀ hsin_c.continuousOn, cInt_sin_nat, mul_zero,
    zero_add, cInt_finset_sum (Finset.range N) h2pi (fun l _ => (hterm_c l).continuousOn)]
  refine Finset.sum_eq_zero (fun l hl => ?_)
  dsimp only [term]
  have hl_lt : l < N := Finset.mem_range.mp hl
  have hne : l + 1 ≠ N + 1 := by omega
  have hcs := (pcont_mul hsin_c (cont_cos_mul ((l + 1 : ℕ) : ℝ))).continuousOn
      (s := Set.Icc 0 (2 * Real.pi))
  have hss := (pcont_mul (cont_sin_mul ((l + 1 : ℕ) : ℝ)) hsin_c).continuousOn
      (s := Set.Icc 0 (2 * Real.pi))
  rw [cInt_add h2pi (contOn_pt_const_mul _ hcs) (contOn_pt_const_mul _ hss),
    cInt_const_mul h2pi _ hcs, cInt_const_mul h2pi _ hss,
    cInt_sin_mul_cos, cInt_sin_mul_sin (by omega) (by omega)]
  simp only [hne, ↓reduceIte, mul_zero, add_zero]

/-- Exact `L²([0, 2π])` norm identity for any finite trigonometric polynomial `trigPoly N a₀ a b`. -/
lemma cInt_trigPoly_sq (N : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    cInt 0 (2 * Real.pi) (fun φ => (trigPoly N a₀ a b φ) ^ 2) =
      2 * Real.pi * a₀ ^ 2 + Real.pi * ∑ l ∈ Finset.range N, ((a l) ^ 2 + (b l) ^ 2) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  induction N with
  | zero =>
      unfold trigPoly
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [cInt_const]; ring
  | succ N ih =>
      have hstep : ∀ φ : ℝ, (trigPoly (N + 1) a₀ a b φ) ^ 2 =
          (trigPoly N a₀ a b φ) ^ 2 +
          (2 * a N * (trigPoly N a₀ a b φ * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) +
           2 * b N * (trigPoly N a₀ a b φ * Real.sin (((N + 1 : ℕ) : ℝ) * φ))) +
          ((a N) ^ 2 * (Real.cos (((N + 1 : ℕ) : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) +
           2 * a N * b N * (Real.sin (((N + 1 : ℕ) : ℝ) * φ) * Real.cos (((N + 1 : ℕ) : ℝ) * φ)) +
           (b N) ^ 2 * (Real.sin (((N + 1 : ℕ) : ℝ) * φ) * Real.sin (((N + 1 : ℕ) : ℝ) * φ))) := by
        intro φ; unfold trigPoly; rw [Finset.sum_range_succ]; ring
      have hP := continuous_trigPoly N a₀ a b
      have hcos := cont_cos_mul ((N + 1 : ℕ) : ℝ)
      have hsin := cont_sin_mul ((N + 1 : ℕ) : ℝ)
      have hc1 := (pcont_sq hP).continuousOn (s := Set.Icc 0 (2 * Real.pi))
      have hpc := (pcont_mul hP hcos).continuousOn (s := Set.Icc 0 (2 * Real.pi))
      have hps := (pcont_mul hP hsin).continuousOn (s := Set.Icc 0 (2 * Real.pi))
      have hc2 := contOn_pt_add (contOn_pt_const_mul (2 * a N) hpc)
          (contOn_pt_const_mul (2 * b N) hps)
      have hcc := (pcont_mul hcos hcos).continuousOn (s := Set.Icc 0 (2 * Real.pi))
      have hsc := (pcont_mul hsin hcos).continuousOn (s := Set.Icc 0 (2 * Real.pi))
      have hss := (pcont_mul hsin hsin).continuousOn (s := Set.Icc 0 (2 * Real.pi))
      have hc3 := contOn_pt_add
          (contOn_pt_add (contOn_pt_const_mul ((a N) ^ 2) hcc)
            (contOn_pt_const_mul (2 * a N * b N) hsc))
          (contOn_pt_const_mul ((b N) ^ 2) hss)
      rw [cInt_congr h2pi (fun φ _ => hstep φ),
        cInt_add h2pi (contOn_pt_add hc1 hc2) hc3, cInt_add h2pi hc1 hc2, ih,
        cInt_add h2pi (contOn_pt_const_mul _ hpc) (contOn_pt_const_mul _ hps),
        cInt_const_mul h2pi _ hpc, cInt_const_mul h2pi _ hps,
        cInt_trigPoly_mul_cos_top, cInt_trigPoly_mul_sin_top,
        cInt_add h2pi (contOn_pt_add (contOn_pt_const_mul _ hcc) (contOn_pt_const_mul _ hsc))
          (contOn_pt_const_mul _ hss),
        cInt_add h2pi (contOn_pt_const_mul _ hcc) (contOn_pt_const_mul _ hsc),
        cInt_const_mul h2pi _ hcc, cInt_const_mul h2pi _ hsc, cInt_const_mul h2pi _ hss,
        cInt_cos_mul_cos (by omega) (by omega), cInt_sin_mul_cos,
        cInt_sin_mul_sin (by omega) (by omega)]
      simp only [↓reduceIte, Finset.sum_range_succ]
      ring

/-- **1D Finite Fourier Bessel Inequality on `[0, 2π]`**:
For every continuous `w : ℝ → ℝ` and every cutoff `N : ℕ`, the sum of squared Fourier coefficients
up to order `N` is bounded above by `∫_0^{2π} w(φ)² dφ`. -/
theorem fourier_bessel_1d {w : ℝ → ℝ} (hw : Continuous w) (N : ℕ) :
    let wU : ℝ × Unit → ℝ := fun q => w q.1
    2 * Real.pi * (phiMeanMode wU ()) ^ 2 +
      Real.pi * ∑ l ∈ Finset.range N, ((phiCosMode wU l ()) ^ 2 + (phiSinMode wU l ()) ^ 2) ≤
    cInt 0 (2 * Real.pi) (fun φ => (w φ) ^ 2) := by
  intro wU
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  set a₀ : ℝ := phiMeanMode wU ()
  let a : ℕ → ℝ := fun l => phiCosMode wU l ()
  let b : ℕ → ℝ := fun l => phiSinMode wU l ()
  let S : ℝ → ℝ := trigPoly N a₀ a b
  have hS_c : Continuous S := continuous_trigPoly N a₀ a b
  have hS_sq : cInt 0 (2 * Real.pi) (fun φ => (S φ) ^ 2) =
      2 * Real.pi * a₀ ^ 2 + Real.pi * ∑ l ∈ Finset.range N, ((a l) ^ 2 + (b l) ^ 2) :=
    cInt_trigPoly_sq N a₀ a b
  have hwS : cInt 0 (2 * Real.pi) (fun φ => w φ * S φ) =
      2 * Real.pi * a₀ ^ 2 + Real.pi * ∑ l ∈ Finset.range N, ((a l) ^ 2 + (b l) ^ 2) := by
    let term : ℕ → ℝ → ℝ := fun l φ =>
      a l * (w φ * Real.cos (((l + 1 : ℕ) : ℝ) * φ)) +
      b l * (w φ * Real.sin (((l + 1 : ℕ) : ℝ) * φ))
    have hterm_c : ∀ l : ℕ, Continuous (term l) := fun l =>
      pcont_add (pcont_const_mul (a l) (pcont_mul hw (cont_cos_mul ((l + 1 : ℕ) : ℝ))))
        (pcont_const_mul (b l) (pcont_mul hw (cont_sin_mul ((l + 1 : ℕ) : ℝ))))
    have hpt : ∀ φ : ℝ, w φ * S φ = a₀ * w φ + ∑ l ∈ Finset.range N, term l φ := by
      intro φ; dsimp [S]; unfold trigPoly; rw [mul_add, mul_comm (w φ) a₀, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl (fun l _ => by dsimp [term]; ring)
    have hsum_c := (continuous_finsetSum (Finset.range N) (fun l _ => hterm_c l)).continuousOn
        (s := Set.Icc 0 (2 * Real.pi))
    rw [cInt_congr h2pi (fun φ _ => hpt φ),
      cInt_add h2pi (contOn_pt_const_mul a₀ hw.continuousOn) hsum_c,
      cInt_const_mul h2pi a₀ hw.continuousOn]
    have ha0_eq : a₀ * cInt 0 (2 * Real.pi) w = 2 * Real.pi * a₀ ^ 2 := by
      dsimp [a₀]; unfold phiMeanMode; dsimp [wU]; field_simp [hpi_ne]
    rw [ha0_eq, cInt_finset_sum (Finset.range N) h2pi (fun l _ => (hterm_c l).continuousOn),
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    dsimp only [term]
    have hwc := (pcont_mul hw (cont_cos_mul ((l + 1 : ℕ) : ℝ))).continuousOn
        (s := Set.Icc 0 (2 * Real.pi))
    have hws := (pcont_mul hw (cont_sin_mul ((l + 1 : ℕ) : ℝ))).continuousOn
        (s := Set.Icc 0 (2 * Real.pi))
    rw [cInt_add h2pi (contOn_pt_const_mul _ hwc) (contOn_pt_const_mul _ hws),
      cInt_const_mul h2pi _ hwc, cInt_const_mul h2pi _ hws]
    dsimp [a, b]; unfold phiCosMode phiSinMode; dsimp [wU]
    field_simp [hpi_ne]
  have hnn : 0 ≤ cInt 0 (2 * Real.pi) (fun φ => (w φ - S φ) ^ 2) :=
    cInt_nonneg h2pi (pcont_sq (pcont_sub hw hS_c)).continuousOn (fun _ _ => sq_nonneg _)
  have hexp : cInt 0 (2 * Real.pi) (fun φ => (w φ - S φ) ^ 2) =
      cInt 0 (2 * Real.pi) (fun φ => (w φ) ^ 2) -
        2 * cInt 0 (2 * Real.pi) (fun φ => w φ * S φ) +
        cInt 0 (2 * Real.pi) (fun φ => (S φ) ^ 2) := by
    have hpt : ∀ φ : ℝ, (w φ - S φ) ^ 2 = (w φ) ^ 2 - 2 * (w φ * S φ) + (S φ) ^ 2 :=
      fun _ => by ring
    have hc_w2 := (pcont_sq hw).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hc_wS := (pcont_mul hw hS_c).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hc_S2 := (pcont_sq hS_c).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    rw [cInt_congr h2pi (fun φ _ => hpt φ),
      cInt_add h2pi (contOn_pt_sub hc_w2 (contOn_pt_const_mul 2 hc_wS)) hc_S2,
      cInt_sub h2pi hc_w2 (contOn_pt_const_mul 2 hc_wS),
      cInt_const_mul h2pi 2 hc_wS]
  rw [hexp, hwS, hS_sq] at hnn
  linarith

/-- **Master Parametric Féjer–Parseval Mode Upper Bound on `[0, 2π] × Sigma`**:
If every finite Fourier partial sum `0 .. N` of `U(φ, p)` is bounded in `L²(Sigma)` by `E`, then
`∫_0^{2π} ∫_Sigma U(φ, p)² dI dφ ≤ E`. -/
theorem parametric_fejer_mode_lower_bound {Sigma : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma] (I : SurfaceIntegralFunctional Sigma)
    {U : ℝ × Sigma → ℝ} (hU : Continuous U)
    (hper : ∀ (φ : ℝ) (p : Sigma), U (φ + 2 * Real.pi, p) = U (φ, p))
    {E : ℝ}
    (hModes : ∀ N : ℕ,
      2 * Real.pi * I.eval (fun p => (phiMeanMode U p) ^ 2)
        (pcont_sq (continuous_phiMeanMode hU)) +
      Real.pi * ∑ l ∈ Finset.range N,
        I.eval (fun p => (phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)
          (pcont_add (pcont_sq (continuous_phiCosMode hU l))
            (pcont_sq (continuous_phiSinMode hU l))) ≤ E) :
    cInt 0 (2 * Real.pi) (fun φ =>
      I.eval (fun p => (U (φ, p)) ^ 2)
        (pcont_sq (hU.comp (continuous_const.prodMk continuous_id)))) ≤ E := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set Sigma)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hU.continuousOn
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ p : Sigma, |U (φ, p)| ≤ M :=
    fun φ hφ p => le_trans (by simpa [Real.norm_eq_abs] using hC (φ, p) ⟨hφ, trivial⟩) (le_max_left _ _)
  set volI : ℝ := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hvol_nn : 0 ≤ volI := I.nonneg_of_pointwise _ (pcont_const 1) (fun _ => zero_le_one)
  by_contra hgt
  set gap : ℝ := cInt 0 (2 * Real.pi) (fun φ =>
      I.eval (fun p => (U (φ, p)) ^ 2)
        (pcont_sq (hU.comp (continuous_const.prodMk continuous_id)))) - E
  have hgap : 0 < gap := sub_pos.mpr (lt_of_not_ge hgt)
  set η : ℝ := min 1 (gap / (4 * (2 * Real.pi * (volI + 1) * (2 * M + 1))))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hgap (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨N, hN_unif⟩ := fejerCesaro_uniform_approx hU hper hη_pos
  have hN_err := hN_unif N (le_refl N)
  have hU_slice : ∀ p : Sigma, Continuous (fun φ => U (φ, p)) :=
    fun p => hU.comp (continuous_id.prodMk continuous_const)
  let σU : ℝ × Sigma → ℝ := fejerCesaro N U
  have hσ_eq : ∀ q : ℝ × Sigma, σU q =
      phiMeanMode U q.2 +
        ∑ l ∈ Finset.range N,
          (((N - l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
            (phiCosMode U l q.2 * Real.cos (((l + 1 : ℕ) : ℝ) * q.1) +
             phiSinMode U l q.2 * Real.sin (((l + 1 : ℕ) : ℝ) * q.1)) :=
    fun q => fejerCesaro_eq_modes hU_slice hper N q.1 q.2
  have hσ_c : Continuous σU := by
    have hrhs : Continuous (fun q : ℝ × Sigma =>
        phiMeanMode U q.2 +
          ∑ l ∈ Finset.range N,
            (((N - l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
              (phiCosMode U l q.2 * Real.cos (((l + 1 : ℕ) : ℝ) * q.1) +
               phiSinMode U l q.2 * Real.sin (((l + 1 : ℕ) : ℝ) * q.1))) :=
      pcont_add ((continuous_phiMeanMode hU).comp continuous_snd)
        (continuous_finsetSum _ (fun l _ =>
          pcont_const_mul _
            (pcont_add
              (pcont_mul ((continuous_phiCosMode hU l).comp continuous_snd)
                ((cont_cos_mul ((l + 1 : ℕ) : ℝ)).comp continuous_fst))
              (pcont_mul ((continuous_phiSinMode hU l).comp continuous_snd)
                ((cont_sin_mul ((l + 1 : ℕ) : ℝ)).comp continuous_fst)))))
    exact hrhs.congr (fun q => (hσ_eq q).symm)
  have hσ_int_le :
      cInt 0 (2 * Real.pi) (fun φ =>
        I.eval (fun p => (σU (φ, p)) ^ 2)
          (pcont_sq (hσ_c.comp (continuous_const.prodMk continuous_id)))) ≤ E := by
    rw [← I.cInt_comm h2pi (pcont_sq hσ_c)]
    let rhsFn : Sigma → ℝ := fun p =>
      2 * Real.pi * (phiMeanMode U p) ^ 2 +
        Real.pi * ∑ l ∈ Finset.range N, ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)
    have hrhs_c : Continuous rhsFn :=
      pcont_add (pcont_const_mul (2 * Real.pi) (pcont_sq (continuous_phiMeanMode hU)))
        (pcont_const_mul Real.pi (continuous_finsetSum (Finset.range N) (fun l _ =>
          pcont_add (pcont_sq (continuous_phiCosMode hU l))
            (pcont_sq (continuous_phiSinMode hU l)))))
    have hpt_p : ∀ p : Sigma, cInt 0 (2 * Real.pi) (fun φ => (σU (φ, p)) ^ 2) ≤ rhsFn p := by
      intro p
      let w : ℕ → ℝ := fun l => ((N - l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
      have hcongr_p : cInt 0 (2 * Real.pi) (fun φ => (σU (φ, p)) ^ 2) =
          cInt 0 (2 * Real.pi) (fun φ =>
            (trigPoly N (phiMeanMode U p)
              (fun l => w l * phiCosMode U l p)
              (fun l => w l * phiSinMode U l p) φ) ^ 2) :=
        cInt_congr h2pi (fun φ _ => by
          congr 1
          rw [hσ_eq (φ, p)]
          unfold trigPoly; congr 1
          exact Finset.sum_congr rfl (fun l _ => by ring))
      rw [hcongr_p, cInt_trigPoly_sq]
      dsimp [rhsFn]
      have hsum_le :
          (∑ l ∈ Finset.range N, ((w l * phiCosMode U l p) ^ 2 + (w l * phiSinMode U l p) ^ 2)) ≤
          ∑ l ∈ Finset.range N, ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2) := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have hl_lt : l < N := Finset.mem_range.mp hl
        have hw0 : 0 ≤ w l := by dsimp [w]; positivity
        have hw1 : w l ≤ 1 := by
          dsimp [w]; rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : N - l ≤ N + 1)
        have hw_sq : (w l) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (phiCosMode U l p), sq_nonneg (phiSinMode U l p)]
      nlinarith [Real.pi_pos]
    have hmono := I.mono (cInt_continuous_param h2pi (pcont_sq hσ_c)) hrhs_c hpt_p
    have hrhs_eval :
        I.eval rhsFn hrhs_c =
          2 * Real.pi * I.eval (fun p => (phiMeanMode U p) ^ 2)
            (pcont_sq (continuous_phiMeanMode hU)) +
          Real.pi * ∑ l ∈ Finset.range N,
            I.eval (fun p => (phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)
              (pcont_add (pcont_sq (continuous_phiCosMode hU l))
                (pcont_sq (continuous_phiSinMode hU l))) := by
      have hcA : Continuous (fun p => 2 * Real.pi * (phiMeanMode U p) ^ 2) :=
        pcont_const_mul (2 * Real.pi) (pcont_sq (continuous_phiMeanMode hU))
      have hcSum : Continuous (fun p => ∑ l ∈ Finset.range N,
          ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)) :=
        continuous_finsetSum (Finset.range N) (fun l _ =>
          pcont_add (pcont_sq (continuous_phiCosMode hU l))
            (pcont_sq (continuous_phiSinMode hU l)))
      have hcB : Continuous (fun p => Real.pi * ∑ l ∈ Finset.range N,
          ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)) :=
        pcont_const_mul Real.pi hcSum
      dsimp only [rhsFn]
      rw [I.map_add _ _ hcA hcB (hab := hrhs_c),
        I.map_const_mul (2 * Real.pi) _ (pcont_sq (continuous_phiMeanMode hU)) (hcf := hcA),
        I.map_const_mul Real.pi _ hcSum (hcf := hcB)]
      congr 2
      have hsum_eval : ∀ M : ℕ, ∀ hcM : Continuous (fun p => ∑ l ∈ Finset.range M,
          ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)),
          I.eval (fun p => ∑ l ∈ Finset.range M,
            ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)) hcM =
          ∑ l ∈ Finset.range M,
            I.eval (fun p => (phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)
              (pcont_add (pcont_sq (continuous_phiCosMode hU l))
                (pcont_sq (continuous_phiSinMode hU l))) := by
        intro M
        induction M with
        | zero =>
            intro hcM
            simp only [Finset.range_zero, Finset.sum_empty]
            exact (I.eval_congr hcM (pcont_const 0) (fun _ => Finset.sum_empty)).trans I.map_zero
        | succ m ihm =>
            intro hcM
            have hcm : Continuous (fun p => ∑ l ∈ Finset.range m,
                ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)) :=
              continuous_finsetSum (Finset.range m) (fun l _ =>
                pcont_add (pcont_sq (continuous_phiCosMode hU l))
                  (pcont_sq (continuous_phiSinMode hU l)))
            have htop : Continuous (fun p => (phiCosMode U m p) ^ 2 + (phiSinMode U m p) ^ 2) :=
              pcont_add (pcont_sq (continuous_phiCosMode hU m))
                (pcont_sq (continuous_phiSinMode hU m))
            have hcongr :
                I.eval (fun p => ∑ l ∈ Finset.range (m + 1),
                  ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)) hcM =
                I.eval (fun p => (∑ l ∈ Finset.range m,
                  ((phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)) +
                  ((phiCosMode U m p) ^ 2 + (phiSinMode U m p) ^ 2)) (pcont_add hcm htop) :=
              I.eval_congr hcM (pcont_add hcm htop) (fun _ => Finset.sum_range_succ _ m)
            rw [hcongr, I.map_add _ _ hcm htop (hab := pcont_add hcm htop), ihm hcm,
              Finset.sum_range_succ]
      exact hsum_eval N hcSum
    exact le_trans hmono (hrhs_eval.le.trans (hModes N))
  have hsq_diff : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ p : Sigma,
      (U (φ, p)) ^ 2 - (σU (φ, p)) ^ 2 ≤ η * (2 * M + 1) := by
    intro φ hφ p
    have herr := hN_err φ hφ p
    have hUb := hU_bnd φ hφ p
    have hσb : |σU (φ, p)| ≤ M + 1 := by
      have : |σU (φ, p)| ≤ |σU (φ, p) - U (φ, p)| + |U (φ, p)| := by
        simpa using abs_add_le (σU (φ, p) - U (φ, p)) (U (φ, p))
      dsimp [σU] at this ⊢; linarith
    have hfac : (U (φ, p)) ^ 2 - (σU (φ, p)) ^ 2 =
        (U (φ, p) - σU (φ, p)) * (U (φ, p) + σU (φ, p)) := by ring
    have h1 : |(U (φ, p)) ^ 2 - (σU (φ, p)) ^ 2| ≤ η * (2 * M + 1) := by
      rw [hfac, abs_mul, abs_sub_comm]
      refine mul_le_mul herr ?_ (abs_nonneg _) (le_of_lt hη_pos)
      have := abs_add_le (U (φ, p)) (σU (φ, p))
      linarith
    exact le_trans (le_abs_self _) h1
  have hU_le_σ :
      cInt 0 (2 * Real.pi) (fun φ =>
        I.eval (fun p => (U (φ, p)) ^ 2)
          (pcont_sq (hU.comp (continuous_const.prodMk continuous_id)))) ≤
      cInt 0 (2 * Real.pi) (fun φ =>
        I.eval (fun p => (σU (φ, p)) ^ 2)
          (pcont_sq (hσ_c.comp (continuous_const.prodMk continuous_id)))) +
      2 * Real.pi * volI * (η * (2 * M + 1)) := by
    have hslice_le : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        I.eval (fun p => (U (φ, p)) ^ 2)
          (pcont_sq (hU.comp (continuous_const.prodMk continuous_id))) ≤
        I.eval (fun p => (σU (φ, p)) ^ 2)
          (pcont_sq (hσ_c.comp (continuous_const.prodMk continuous_id))) +
          volI * (η * (2 * M + 1)) := by
      intro φ hφ
      have hcU2 : Continuous (fun p : Sigma => (U (φ, p)) ^ 2) :=
        pcont_sq (hU.comp (continuous_const.prodMk continuous_id))
      have hcσ2 : Continuous (fun p : Sigma => (σU (φ, p)) ^ 2) :=
        pcont_sq (hσ_c.comp (continuous_const.prodMk continuous_id))
      have hcC := pcont_const_mul (η * (2 * M + 1)) (pcont_const (X := Sigma) 1)
      have h1 := I.mono hcU2 (pcont_add hcσ2 hcC) (fun p => by
        have hd := hsq_diff φ hφ p
        linarith [show (η * (2 * M + 1)) * (1 : ℝ) = η * (2 * M + 1) by ring])
      rw [I.map_add _ _ hcσ2 hcC (hab := pcont_add hcσ2 hcC),
        I.map_const_mul (η * (2 * M + 1)) _ (pcont_const 1) (hcf := hcC)] at h1
      dsimp [volI]; linarith
    have hcL : ContinuousOn (fun φ =>
        I.eval (fun p => (U (φ, p)) ^ 2)
          (pcont_sq (hU.comp (continuous_const.prodMk continuous_id)))) (Set.Icc 0 (2 * Real.pi)) :=
      (I.continuous_param (pcont_sq hU)).continuousOn
    have hcR1 : ContinuousOn (fun φ =>
        I.eval (fun p => (σU (φ, p)) ^ 2)
          (pcont_sq (hσ_c.comp (continuous_const.prodMk continuous_id)))) (Set.Icc 0 (2 * Real.pi)) :=
      (I.continuous_param (pcont_sq hσ_c)).continuousOn
    have hcm := cInt_mono h2pi hcL (contOn_pt_add hcR1 continuousOn_const) hslice_le
    rw [cInt_add h2pi hcR1 continuousOn_const, cInt_const] at hcm
    linarith
  have hη_bound : 2 * Real.pi * volI * (η * (2 * M + 1)) ≤ gap / 4 := by
    have hη2 : η ≤ gap / (4 * (2 * Real.pi * (volI + 1) * (2 * M + 1))) := min_le_right _ _
    have h2 : 2 * Real.pi * volI * (η * (2 * M + 1)) ≤
        (2 * Real.pi * (volI + 1) * (2 * M + 1)) * η := by nlinarith [Real.pi_pos, hM_pos, hη_pos]
    have h3 : (2 * Real.pi * (volI + 1) * (2 * M + 1)) *
        (gap / (4 * (2 * Real.pi * (volI + 1) * (2 * M + 1)))) = gap / 4 := by
      have hden : 2 * Real.pi * (volI + 1) * (2 * M + 1) ≠ 0 := by positivity
      field_simp [hden]
    nlinarith [mul_le_mul_of_nonneg_left hη2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (volI + 1) * (2 * M + 1))]
  linarith

/-- Point evaluation functional on `Unit`, specializing parametric Féjer theorems to 1D `[0, 2π]`. -/
def unitSurfaceFunctional : SurfaceIntegralFunctional Unit where
  int f := f.1 ()
  map_add_sub _ _ := rfl
  map_const_mul_sub _ _ := rfl
  nonneg_of_pointwise_sub _ h := h ()

/-- Integration by parts for Fourier modes of a `2π`-periodic `C¹` function `h : ℝ → ℝ`. -/
lemma fourier_deriv_modes_1d {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ) (l : ℕ) :
    let hU : ℝ × Unit → ℝ := fun q => h q.1
    let h'U : ℝ × Unit → ℝ := fun q => h' q.1
    phiMeanMode h'U () = 0 ∧
    phiCosMode h'U l () = ((l + 1 : ℕ) : ℝ) * phiSinMode hU l () ∧
    phiSinMode h'U l () = -(((l + 1 : ℕ) : ℝ) * phiCosMode hU l ()) := by
  intro hU h'U
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hper0 : h (2 * Real.pi) = h 0 := by simpa using hper 0
  refine ⟨?_, ?_, ?_⟩
  · unfold phiMeanMode
    dsimp [h'U]
    rw [cInt_deriv_eq_sub h2pi hh'.continuousOn (fun t _ => hd t), hper0, sub_self, mul_zero]
  · unfold phiCosMode phiSinMode
    dsimp [hU, h'U]
    set m : ℝ := ((l + 1 : ℕ) : ℝ)
    let F : ℝ → ℝ := fun φ => h φ * Real.cos (m * φ)
    have hdF : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (h' φ * Real.cos (m * φ) - m * (h φ * Real.sin (m * φ))) φ := by
      intro φ _
      have hc := hasDerivAt_comp_affine1D (a := m) (b := 0) (t := φ)
        (by simpa using Real.hasDerivAt_cos (m * φ))
      have hc' : HasDerivAt (fun u => Real.cos (m * u)) (-Real.sin (m * φ) * m) φ := by
        simpa using hc
      exact ((hd φ).mul hc').congr_deriv (by ring)
    have hc1 := (pcont_mul hh' (cont_cos_mul m)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hc2 := (pcont_mul hh (cont_sin_mul m)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hftc := cInt_deriv_eq_sub h2pi (contOn_pt_sub hc1 (contOn_pt_const_mul m hc2)) hdF
    rw [cInt_sub h2pi hc1 (contOn_pt_const_mul m hc2), cInt_const_mul h2pi m hc2] at hftc
    have hF_per : F (2 * Real.pi) - F 0 = 0 := by
      dsimp only [F, m]
      have hcos : Real.cos (((l + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
        simpa [mul_comm] using Real.cos_nat_mul_two_pi (l + 1)
      rw [hcos, hper0, mul_zero, Real.cos_zero]; ring
    rw [hF_per] at hftc
    linear_combination (1 / Real.pi) * hftc
  · unfold phiSinMode phiCosMode
    dsimp [hU, h'U]
    set m : ℝ := ((l + 1 : ℕ) : ℝ)
    let F : ℝ → ℝ := fun φ => h φ * Real.sin (m * φ)
    have hdF : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (h' φ * Real.sin (m * φ) + m * (h φ * Real.cos (m * φ))) φ := by
      intro φ _
      have hs := hasDerivAt_comp_affine1D (a := m) (b := 0) (t := φ)
        (by simpa using Real.hasDerivAt_sin (m * φ))
      have hs' : HasDerivAt (fun u => Real.sin (m * u)) (Real.cos (m * φ) * m) φ := by
        simpa using hs
      exact ((hd φ).mul hs').congr_deriv (by ring)
    have hc1 := (pcont_mul hh' (cont_sin_mul m)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hc2 := (pcont_mul hh (cont_cos_mul m)).continuousOn (s := Set.Icc 0 (2 * Real.pi))
    have hftc := cInt_deriv_eq_sub h2pi (contOn_pt_add hc1 (contOn_pt_const_mul m hc2)) hdF
    rw [cInt_add h2pi hc1 (contOn_pt_const_mul m hc2), cInt_const_mul h2pi m hc2] at hftc
    have hF_per : F (2 * Real.pi) - F 0 = 0 := by
      dsimp only [F, m]
      have hsin : Real.sin (((l + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        have : ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) = (2 * (l + 1) : ℕ) * Real.pi := by
          push_cast; ring
        rw [this, Real.sin_nat_mul_pi]
      simp only [hsin, mul_zero, Real.sin_zero]; ring
    rw [hF_per] at hftc
    linear_combination (1 / Real.pi) * hftc

/-- **Unified 1D Circle Spectral Threshold Theorem**:
For any `2π`-periodic `C¹` function `h : ℝ → ℝ` with mean `0` (`∫_0^{2π} h = 0`) and threshold
`Λ > 0`, if every active harmonic `l + 1` (`cosMode ≠ 0` or `sinMode ≠ 0`) satisfies
`Λ ≤ (l + 1)²`, then `Λ ∫_0^{2π} h(φ)² dφ ≤ ∫_0^{2π} h'(φ)² dφ`. -/
theorem circle_poincare_of_mode_threshold {h h' : ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ)
    (hmean : cInt 0 (2 * Real.pi) h = 0)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hmode : ∀ l : ℕ,
      let hU : ℝ × Unit → ℝ := fun q => h q.1
      (phiCosMode hU l () ≠ 0 ∨ phiSinMode hU l () ≠ 0) →
        Λ ≤ (((l + 1 : ℕ) : ℝ)) ^ 2) :
    Λ * cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) := by
  let hU : ℝ × Unit → ℝ := fun q => h q.1
  let h'U : ℝ × Unit → ℝ := fun q => h' q.1
  have hhU_c : Continuous hU := hh.comp continuous_fst
  have hle : cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) / Λ := by
    refine parametric_fejer_mode_lower_bound unitSurfaceFunctional hhU_c
      (fun φ _ => hper φ) (fun N => ?_)
    have hm0 : phiMeanMode hU () = 0 := by
      unfold phiMeanMode; dsimp [hU]; rw [hmean, mul_zero]
    have hbessel := fourier_bessel_1d hh' N
    dsimp only [unitSurfaceFunctional, SurfaceIntegralFunctional.eval]
    rw [hm0, sq, mul_zero, mul_zero, zero_add, le_div_iff₀ hΛ]
    have hlhs_eq :
        (Real.pi * ∑ l ∈ Finset.range N,
          ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)) * Λ =
        Real.pi * ∑ l ∈ Finset.range N,
          (Λ * ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)) := by
      calc (Real.pi * ∑ l ∈ Finset.range N,
              ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)) * Λ
          = Real.pi * (Λ * ∑ l ∈ Finset.range N,
              ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)) := by ring
        _ = Real.pi * ∑ l ∈ Finset.range N,
              (Λ * ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)) := by
              rw [Finset.mul_sum]
    rw [hlhs_eq]
    have hsum_le :
        (∑ l ∈ Finset.range N, Λ * ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)) ≤
        ∑ l ∈ Finset.range N, ((phiCosMode h'U l ()) ^ 2 + (phiSinMode h'U l ()) ^ 2) := by
      refine Finset.sum_le_sum (fun l _ => ?_)
      obtain ⟨_, hcos', hsin'⟩ := fourier_deriv_modes_1d hh hh' hd hper l
      change _ ≤ (phiCosMode h'U l ()) ^ 2 + (phiSinMode h'U l ()) ^ 2
      rw [hcos', hsin']
      by_cases hz : phiCosMode hU l () = 0 ∧ phiSinMode hU l () = 0
      · rw [hz.1, hz.2]; norm_num
      · have hor : phiCosMode hU l () ≠ 0 ∨ phiSinMode hU l () ≠ 0 := by
          rcases not_and_or.mp hz with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2
        have hΛ_le := hmode l hor
        have hnn : 0 ≤ (phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2 :=
          add_nonneg (sq_nonneg _) (sq_nonneg _)
        calc Λ * ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2)
            ≤ (((l + 1 : ℕ) : ℝ)) ^ 2 * ((phiCosMode hU l ()) ^ 2 + (phiSinMode hU l ()) ^ 2) :=
              mul_le_mul_of_nonneg_right hΛ_le hnn
          _ = (((l + 1 : ℕ) : ℝ) * phiSinMode hU l ()) ^ 2 +
              (-(((l + 1 : ℕ) : ℝ) * phiCosMode hU l ())) ^ 2 := by ring
    have hnn0 : 0 ≤ 2 * Real.pi * (phiMeanMode h'U ()) ^ 2 := by positivity
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (le_of_lt Real.pi_pos)
    linarith [hbessel]
  exact (le_div_iff₀' hΛ).mp hle

/-- **1. Standard `S¹` Wirtinger / Poincaré Inequality (`λ ≥ 1`)**. -/
theorem circle_poincare_mean_zero {h h' : ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ)
    (hmean : cInt 0 (2 * Real.pi) h = 0) :
    cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) := by
  have h1 := circle_poincare_of_mode_threshold hh hh' hd hper hmean (Λ := 1) zero_lt_one
    (fun l _ => by
      have : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l + 1)
      nlinarith)
  linarith

/-- **2. Second-Harmonic `S¹` Poincaré Inequality (`λ ≥ 4`)** orthogonal to `{1, cos φ, sin φ}`. -/
theorem circle_poincare_orth_first {h h' : ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ)
    (hmean : cInt 0 (2 * Real.pi) h = 0)
    (hcos : cInt 0 (2 * Real.pi) (fun φ => h φ * Real.cos φ) = 0)
    (hsin : cInt 0 (2 * Real.pi) (fun φ => h φ * Real.sin φ) = 0) :
    4 * cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) := by
  refine circle_poincare_of_mode_threshold hh hh' hd hper hmean (by norm_num) (fun l hor => ?_)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exfalso
    have hc0 : phiCosMode (fun q : ℝ × Unit => h q.1) 0 () = 0 := by
      unfold phiCosMode; simp [hcos]
    have hs0 : phiSinMode (fun q : ℝ × Unit => h q.1) 0 () = 0 := by
      unfold phiSinMode; simp [hsin]
    rcases hor with hc | hs
    · exact hc hc0
    · exact hs hs0
  · have h2 : (2 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ l + 1)
    nlinarith

/-- **3. `π`-Periodic Mean-Zero `S¹` Poincaré Inequality (`λ ≥ 4`)**. -/
theorem circle_poincare_pi_periodic_mean_zero {h h' : ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hpi : ∀ φ : ℝ, h (φ + Real.pi) = h φ)
    (hmean : cInt 0 (2 * Real.pi) h = 0) :
    4 * cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) := by
  have hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ := fun φ => by
    have : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [this, hpi, hpi]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcos : cInt 0 (2 * Real.pi) (fun φ => h φ * Real.cos φ) = 0 := by
    let g : ℝ → ℝ := fun φ => h φ * Real.cos φ
    have hg_c : Continuous g := pcont_mul hh Real.continuous_cos
    have hg_per : ∀ φ : ℝ, g (φ + 2 * Real.pi) = g φ := fun φ => by
      dsimp [g]; rw [hper φ, Real.cos_add_two_pi]
    have hsh := cInt_periodic_shift h2pi hg_c hg_per Real.pi
    have hanti : cInt 0 (2 * Real.pi) (fun φ => g (φ + Real.pi)) =
        (-1 : ℝ) * cInt 0 (2 * Real.pi) g := by
      rw [← cInt_const_mul h2pi (-1) hg_c.continuousOn]
      exact cInt_congr h2pi (fun φ _ => by dsimp [g]; rw [hpi φ, Real.cos_add_pi]; ring)
    linarith
  have hsin : cInt 0 (2 * Real.pi) (fun φ => h φ * Real.sin φ) = 0 := by
    let g : ℝ → ℝ := fun φ => h φ * Real.sin φ
    have hg_c : Continuous g := pcont_mul hh Real.continuous_sin
    have hg_per : ∀ φ : ℝ, g (φ + 2 * Real.pi) = g φ := fun φ => by
      dsimp [g]; rw [hper φ, Real.sin_add_two_pi]
    have hsh := cInt_periodic_shift h2pi hg_c hg_per Real.pi
    have hanti : cInt 0 (2 * Real.pi) (fun φ => g (φ + Real.pi)) =
        (-1 : ℝ) * cInt 0 (2 * Real.pi) g := by
      rw [← cInt_const_mul h2pi (-1) hg_c.continuousOn]
      exact cInt_congr h2pi (fun φ _ => by dsimp [g]; rw [hpi φ, Real.sin_add_pi]; ring)
    linarith
  exact circle_poincare_orth_first hh hh' hd hper hmean hcos hsin

/-- **4. `π`-Antiperiodic `S¹` Poincaré Inequality (`λ ≥ 1`)**. -/
theorem circle_poincare_antiperiodic {h h' : ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hanti : ∀ φ : ℝ, h (φ + Real.pi) = -h φ) :
    cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) := by
  have hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ := fun φ => by
    have : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [this, hanti, hanti, neg_neg]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmean : cInt 0 (2 * Real.pi) h = 0 := by
    have hsh := cInt_periodic_shift h2pi hh hper Real.pi
    have hneg : cInt 0 (2 * Real.pi) (fun φ => h (φ + Real.pi)) =
        (-1 : ℝ) * cInt 0 (2 * Real.pi) h := by
      rw [← cInt_const_mul h2pi (-1) hh.continuousOn]
      exact cInt_congr h2pi (fun φ _ => by rw [hanti φ]; ring)
    linarith
  exact circle_poincare_mean_zero hh hh' hd hper hmean

/-- **5. Third-Harmonic Odd `S¹` Poincaré Inequality (`λ ≥ 9 = 3(1 + 2)`)** for `π`-antiperiodic
`C¹` functions orthogonal to `{cos φ, sin φ}`. -/
theorem circle_poincare_antiperiodic_orth_first {h h' : ℝ → ℝ}
    (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ)
    (hanti : ∀ φ : ℝ, h (φ + Real.pi) = -h φ)
    (hcos : cInt 0 (2 * Real.pi) (fun φ => h φ * Real.cos φ) = 0)
    (hsin : cInt 0 (2 * Real.pi) (fun φ => h φ * Real.sin φ) = 0) :
    9 * cInt 0 (2 * Real.pi) (fun φ => (h φ) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (h' φ) ^ 2) := by
  have hper : ∀ φ : ℝ, h (φ + 2 * Real.pi) = h φ := fun φ => by
    have : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [this, hanti, hanti, neg_neg]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmean : cInt 0 (2 * Real.pi) h = 0 := by
    have hsh := cInt_periodic_shift h2pi hh hper Real.pi
    have hneg : cInt 0 (2 * Real.pi) (fun φ => h (φ + Real.pi)) =
        (-1 : ℝ) * cInt 0 (2 * Real.pi) h := by
      rw [← cInt_const_mul h2pi (-1) hh.continuousOn]
      exact cInt_congr h2pi (fun φ _ => by rw [hanti φ]; ring)
    linarith
  refine circle_poincare_of_mode_threshold hh hh' hd hper hmean (by norm_num) (fun l hor => ?_)
  rcases l with _ | _ | l
  · exfalso
    have hc0 : phiCosMode (fun q : ℝ × Unit => h q.1) 0 () = 0 := by
      unfold phiCosMode; simp [hcos]
    have hs0 : phiSinMode (fun q : ℝ × Unit => h q.1) 0 () = 0 := by
      unfold phiSinMode; simp [hsin]
    rcases hor with hc | hs
    · exact hc hc0
    · exact hs hs0
  · exfalso
    have hc1 : phiCosMode (fun q : ℝ × Unit => h q.1) 1 () = 0 := by
      unfold phiCosMode
      let g : ℝ → ℝ := fun φ => h φ * Real.cos (((1 + 1 : ℕ) : ℝ) * φ)
      have hg_c : Continuous g := pcont_mul hh (cont_cos_mul ((1 + 1 : ℕ) : ℝ))
      have hg_per : ∀ φ : ℝ, g (φ + 2 * Real.pi) = g φ := fun φ => by
        dsimp [g]; rw [hper φ]
        have : (2 : ℝ) * (φ + 2 * Real.pi) =
            2 * φ + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.cos_add_nat_mul_two_pi]
      have hsh := cInt_periodic_shift h2pi hg_c hg_per Real.pi
      have hneg : cInt 0 (2 * Real.pi) (fun φ => g (φ + Real.pi)) =
          (-1 : ℝ) * cInt 0 (2 * Real.pi) g := by
        rw [← cInt_const_mul h2pi (-1) hg_c.continuousOn]
        refine cInt_congr h2pi (fun φ _ => ?_)
        dsimp [g]; rw [hanti φ]
        have : (2 : ℝ) * (φ + Real.pi) =
            2 * φ + (1 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.cos_add_nat_mul_two_pi]; ring
      have hz : cInt 0 (2 * Real.pi) g = 0 := by linarith
      dsimp [g] at hz; simp [hz]
    have hs1 : phiSinMode (fun q : ℝ × Unit => h q.1) 1 () = 0 := by
      unfold phiSinMode
      let g : ℝ → ℝ := fun φ => h φ * Real.sin (((1 + 1 : ℕ) : ℝ) * φ)
      have hg_c : Continuous g := pcont_mul hh (cont_sin_mul ((1 + 1 : ℕ) : ℝ))
      have hg_per : ∀ φ : ℝ, g (φ + 2 * Real.pi) = g φ := fun φ => by
        dsimp [g]; rw [hper φ]
        have : (2 : ℝ) * (φ + 2 * Real.pi) =
            2 * φ + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.sin_add_nat_mul_two_pi]
      have hsh := cInt_periodic_shift h2pi hg_c hg_per Real.pi
      have hneg : cInt 0 (2 * Real.pi) (fun φ => g (φ + Real.pi)) =
          (-1 : ℝ) * cInt 0 (2 * Real.pi) g := by
        rw [← cInt_const_mul h2pi (-1) hg_c.continuousOn]
        refine cInt_congr h2pi (fun φ _ => ?_)
        dsimp [g]; rw [hanti φ]
        have : (2 : ℝ) * (φ + Real.pi) =
            2 * φ + (1 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.sin_add_nat_mul_two_pi]; ring
      have hz : cInt 0 (2 * Real.pi) g = 0 := by linarith
      dsimp [g] at hz; simp [hz]
    rcases hor with hc | hs
    · exact hc hc1
    · exact hs hs1
  · have h3 : (3 : ℝ) ≤ ((l + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ l + 2 + 1)
    nlinarith

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
