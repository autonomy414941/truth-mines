import TruthMines.UnconditionalPrimeGaps.ChebyshevTubeAlgebra
import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieve
import TruthMines.TwinPrimeActiveTubeBounds.SimplexPolynomials

/-!
# Background Simplex Convolution Collapse and Shared-Factor Correlation Tree

Collapses the high-dimensional background simplex integrals in both the two-array prime numerator
(`twoArrayMarginalEnergy α β 0 F U` over `dilatedSimplex 48 β`) and the three-array probed
denominator (`canonicalProbedThreeArrayEnergy 49 α β pkt F U` across `canonCfg0..4` with
`49..45` background `.none` sites) for coordinate-symmetric tagged Chebyshev profiles
`symChebProfile` into low-dimensional half-line convolution densities (`bgDensity`, `bgCorrW`)
and the exact 11-step shared-factor backward 1-site correlation tree (`oneSiteCorrStep`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Parametric Continuity, Triangle Fubini, Associativity & Simplex Collapse -/

private lemma intervalIntegral_eq_whole_ite {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x : ℝ, if a ≤ x ∧ x ≤ b then f x else 0 := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Set.indicator_apply, Set.mem_Icc]

/-- Continuity of `x ↦ ∫ u in 0..(L x), F x u` for jointly continuous `F` and continuous `L`. -/
lemma continuous_parametric_intervalIntegral_varUpper {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {L : X → ℝ} (hL : Continuous L) :
    Continuous (fun x => ∫ u in (0 : ℝ)..(L x), F x u) := by
  let G : X → ℝ := fun x => L x * ∫ t in (0 : ℝ)..1, F x (L x * t)
  have hG_cont : Continuous G := by
    refine hL.mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have hmap : Continuous (fun p : X × ℝ => (p.1, L p.1 * p.2)) :=
      continuous_fst.prodMk ((hL.comp continuous_fst).mul continuous_snd)
    exact hF.comp hmap
  have hEq : (fun x => ∫ u in (0 : ℝ)..(L x), F x u) = G := by
    ext x
    dsimp [G]
    by_cases h0 : L x = 0
    · simp [h0]
    · have hcomp :=
        intervalIntegral.integral_comp_mul_left (fun u => F x u) (a := (0 : ℝ)) (b := 1) h0
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rwa [hEq]

lemma continuous_conv0 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv0 f g) := by
  unfold conv0
  refine continuous_parametric_intervalIntegral_varUpper ?_ continuous_id
  exact (hf.comp continuous_snd).mul (hg.comp (continuous_fst.sub continuous_snd))

/-- 2D triangle Fubini identity:
`∫_0^T g(σ) (∫_0^{T - σ} f(u) ψ(u + σ) du) dσ = ∫_0^T (f ⋆₀ g)(τ) ψ(τ) dτ` for `0 ≤ T`. -/
theorem integral_triangle_conv0 {f g ψ : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hψ : Continuous ψ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ σ in (0 : ℝ)..T, g σ * (∫ u in (0 : ℝ)..(T - σ), f u * ψ (u + σ))) =
      ∫ τ in (0 : ℝ)..T, conv0 f g τ * ψ τ := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ici.preimage measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_Iic.preimage measurable_snd))
  let F0 : ℝ × ℝ → ℝ := fun p => g p.1 * f (p.2 - p.1) * ψ p.2
  have hF0_cont : Continuous F0 :=
    ((hg.comp continuous_fst).mul (hf.comp (continuous_snd.sub continuous_fst))).mul
      (hψ.comp continuous_snd)
  have hS_sub : S ⊆ Icc 0 T ×ˢ Icc 0 T := by
    rintro ⟨σ, τ⟩ ⟨hσ0, hστ, hτT⟩
    exact ⟨⟨hσ0, hστ.trans hτT⟩, ⟨hσ0.trans hστ, hτT⟩⟩
  have hInt : Integrable (S.indicator F0) (volume.prod volume) :=
    ((hF0_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hS_sub).integrable_indicator hS_meas
  have hfub : (∫ σ : ℝ, ∫ τ : ℝ, S.indicator F0 (σ, τ)) =
      ∫ τ : ℝ, ∫ σ : ℝ, S.indicator F0 (σ, τ) := by
    rw [← integral_prod _ hInt, integral_prod_symm _ hInt]
  have hL : (∫ σ in (0 : ℝ)..T, g σ * (∫ u in (0 : ℝ)..(T - σ), f u * ψ (u + σ))) =
      ∫ σ : ℝ, ∫ τ : ℝ, S.indicator F0 (σ, τ) := by
    rw [intervalIntegral_eq_whole_ite hT]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    dsimp only
    by_cases hσ : 0 ≤ σ ∧ σ ≤ T
    · rw [ite_eq_left hσ]
      have hsub : (∫ u in (0 : ℝ)..(T - σ), f u * ψ (u + σ)) =
          ∫ τ in σ..T, f (τ - σ) * ψ τ := by
        have h1 : (∫ τ in σ..T, f (τ - σ) * ψ ((τ - σ) + σ)) =
            ∫ u in (σ - σ)..(T - σ), f u * ψ (u + σ) :=
          intervalIntegral.integral_comp_sub_right (fun u => f u * ψ (u + σ)) σ
        rw [sub_self] at h1
        simpa [sub_add_cancel] using h1.symm
      rw [hsub, ← intervalIntegral.integral_const_mul, intervalIntegral_eq_whole_ite hσ.2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp [S, F0, Set.indicator_apply]
      by_cases hτ : σ ≤ τ ∧ τ ≤ T
      · have hmem : 0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ T := ⟨hσ.1, hτ.1, hτ.2⟩
        simp [hτ, hmem, mul_assoc]
      · simp [hτ]
    · rw [ite_eq_right hσ]
      symm
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp [S, F0, Set.indicator_apply]
      have hnmem : ¬ (0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ T) := fun h => hσ ⟨h.1, h.2.1.trans h.2.2⟩
      simp [hnmem]
  have hR : (∫ τ in (0 : ℝ)..T, conv0 f g τ * ψ τ) =
      ∫ τ : ℝ, ∫ σ : ℝ, S.indicator F0 (σ, τ) := by
    rw [intervalIntegral_eq_whole_ite hT]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    by_cases hτ : 0 ≤ τ ∧ τ ≤ T
    · rw [ite_eq_left hτ, conv0_comm f g τ]
      unfold conv0
      rw [← intervalIntegral.integral_mul_const, intervalIntegral_eq_whole_ite hτ.1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
      dsimp [S, F0, Set.indicator_apply]
      by_cases hσ : 0 ≤ σ ∧ σ ≤ τ
      · have hmem : 0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ T := ⟨hσ.1, hσ.2, hτ.2⟩
        simp [hσ, hmem]
      · have hnmem : ¬ (0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ T) := fun h => hσ ⟨h.1, h.2.1⟩
        simp [hσ, hnmem]
    · rw [ite_eq_right hτ]
      symm
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun σ => ?_)
      dsimp [S, F0, Set.indicator_apply]
      have hnmem : ¬ (0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ T) := fun h => hτ ⟨h.1.trans h.2.1, h.2.2⟩
      simp [hnmem]
  rw [hL, hfub, ← hR]

/-- Associativity of half-line convolution `conv0` on `[0, ∞)`. -/
theorem conv0_assoc {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    conv0 (conv0 f g) h τ = conv0 f (conv0 g h) τ := by
  have hh_sub : Continuous (fun x : ℝ => h (τ - x)) :=
    hh.comp ((continuous_const (y := τ)).sub continuous_id)
  have htri := integral_triangle_conv0 (f := g) (g := f) (ψ := fun x => h (τ - x)) hg hf hh_sub hτ
  have hL : (∫ σ in (0 : ℝ)..τ, f σ * (∫ u in (0 : ℝ)..(τ - σ), g u * h (τ - (u + σ)))) =
      conv0 f (conv0 g h) τ := by
    unfold conv0
    refine intervalIntegral.integral_congr (fun σ _ => ?_)
    congr 1
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    congr 2; ring
  have hfg : conv0 g f = conv0 f g := funext (fun x => conv0_comm g f x)
  have hR : (∫ t in (0 : ℝ)..τ, conv0 g f t * h (τ - t)) = conv0 (conv0 f g) h τ := by
    rw [hfg]; rfl
  rw [hL, hR] at htri
  exact htri.symm

lemma conv0_congr_nonneg {f₁ f₂ g₁ g₂ : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ x ∈ Icc 0 τ, f₁ x = f₂ x) (hg : ∀ x ∈ Icc 0 τ, g₁ x = g₂ x) :
    conv0 f₁ g₁ τ = conv0 f₂ g₂ τ := by
  unfold conv0
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [Set.uIcc_of_le hτ] at hx
  rw [hf x hx, hg (τ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]

/-- Empty simplex for negative scale `T < 0`. -/
lemma dilatedSimplex_eq_empty_of_neg {m : ℕ} {T : ℝ} (hT : T < 0) :
    dilatedSimplex m T = ∅ := by
  ext s
  change s ∈ dilatedSimplex m T ↔ False
  simp only [dilatedSimplex, Set.mem_ofPred_eq, iff_false, not_and]
  intro hs_nn hs_sum
  have h0 : (0 : ℝ) ≤ ∑ i : Fin m, s i := Finset.sum_nonneg (fun i _ => hs_nn i)
  linarith

/-- Iterated half-line convolution of a `(m + 1)`-tuple of 1D kernels. -/
noncomputable def conv0Vec : (m : ℕ) → (Fin (m + 1) → ℝ → ℝ) → ℝ → ℝ
  | 0, w => w 0
  | m + 1, w => conv0 (w 0) (conv0Vec m (Fin.tail w))

lemma continuous_conv0Vec :
    ∀ (m : ℕ) {w : Fin (m + 1) → ℝ → ℝ}, (∀ j, Continuous (w j)) → Continuous (conv0Vec m w)
  | 0, _, hw => hw 0
  | m + 1, _, hw =>
      continuous_conv0 (hw 0) (continuous_conv0Vec m (fun j => hw j.succ))

/-- `(k + 1)`-fold convolution power `w₀^{\star_0 (k + 1)}`. -/
noncomputable def conv0Pow (w₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => w₀
  | k + 1 => conv0 w₀ (conv0Pow w₀ k)

lemma continuous_conv0Pow {w₀ : ℝ → ℝ} (hw : Continuous w₀) :
    ∀ k : ℕ, Continuous (conv0Pow w₀ k)
  | 0 => hw
  | k + 1 => continuous_conv0 hw (continuous_conv0Pow hw k)

lemma conv0Vec_zero (w : Fin 1 → ℝ → ℝ) : conv0Vec 0 w = w 0 := rfl

lemma conv0Vec_succ (m : ℕ) (w : Fin (m + 2) → ℝ → ℝ) :
    conv0Vec (m + 1) w = conv0 (w 0) (conv0Vec m (Fin.tail w)) := rfl

lemma conv0Vec_const :
    ∀ (m : ℕ) (w₀ : ℝ → ℝ), conv0Vec m (fun _ => w₀) = conv0Pow w₀ m
  | 0, _ => rfl
  | m + 1, w₀ => by
      rw [conv0Vec_succ]
      have ht : (Fin.tail fun _ : Fin (m + 2) => w₀) = fun _ => w₀ := rfl
      rw [ht, conv0Vec_const m w₀]
      rfl

/-- **Master `m`-Dimensional Simplex Convolution Collapse**:
Integrating `(∏_j w_j(s_j)) * ψ(∑_j s_j)` over `dilatedSimplex (m + 1) T` (`0 ≤ T`) collapses
to the 1D integral `∫_0^T (conv0Vec m w)(τ) * ψ(τ) dτ`. -/
theorem setIntegral_dilatedSimplex_prod_sum :
    ∀ (m : ℕ) {w : Fin (m + 1) → ℝ → ℝ} (_hw : ∀ j, Continuous (w j))
      {ψ : ℝ → ℝ} (_hψ : Continuous ψ) {T : ℝ} (_hT : 0 ≤ T),
      (∫ s in dilatedSimplex (m + 1) T,
        (∏ j : Fin (m + 1), w j (s j)) * ψ (∑ j : Fin (m + 1), s j)) =
      ∫ τ in (0 : ℝ)..T, conv0Vec m w τ * ψ τ
  | 0, w, hw, ψ, hψ, T, hT => by
      let G : (Fin 1 → ℝ) → ℝ :=
        fun s => (∏ j : Fin 1, w j (s j)) * ψ (∑ j : Fin 1, s j)
      have hG_cont : Continuous G :=
        (continuous_finsetProd Finset.univ (fun j _ => (hw j).comp (continuous_apply j))).mul
          (hψ.comp (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j)))
      have hInt : IntegrableOn G (dilatedSimplex 1 T) volume :=
        hG_cont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex 1 hT)
      change (∫ s in dilatedSimplex 1 T, G s) = _
      rw [setIntegral_dilatedSimplex_eq_iterated T (0 : Fin 1) G hInt,
        setIntegral_dilatedSimplex_zero hT]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      dsimp [G, conv0Vec]
      simp
  | m + 1, w, hw, ψ, hψ, T, hT => by
      let G : (Fin (m + 2) → ℝ) → ℝ :=
        fun s => (∏ j : Fin (m + 2), w j (s j)) * ψ (∑ j : Fin (m + 2), s j)
      have hG_cont : Continuous G :=
        (continuous_finsetProd Finset.univ (fun j _ => (hw j).comp (continuous_apply j))).mul
          (hψ.comp (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j)))
      have hInt : IntegrableOn G (dilatedSimplex (m + 2) T) volume :=
        hG_cont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex (m + 2) hT)
      change (∫ s in dilatedSimplex (m + 2) T, G s) = _
      rw [setIntegral_dilatedSimplex_eq_iterated T (0 : Fin (m + 2)) G hInt]
      let ψ_new : ℝ → ℝ := fun σ => ∫ u in (0 : ℝ)..(T - σ), w 0 u * ψ (u + σ)
      have hψ_new_cont : Continuous ψ_new := by
        refine continuous_parametric_intervalIntegral_varUpper ?_
          (continuous_const.sub continuous_id)
        exact ((hw 0).comp continuous_snd).mul
          (hψ.comp (continuous_snd.add continuous_fst))
      have hslice : (∫ s' in dilatedSimplex (m + 1) T,
          ∫ u in (0 : ℝ)..(T - ∑ j : Fin (m + 1), s' j),
            G ((0 : Fin (m + 2)).insertNth u s')) =
          ∫ s' in dilatedSimplex (m + 1) T,
            (∏ j : Fin (m + 1), (Fin.tail w) j (s' j)) *
              ψ_new (∑ j : Fin (m + 1), s' j) := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex (m + 1) T)
          (fun s' _ => ?_)
        dsimp only [ψ_new]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        dsimp only [G, Fin.tail]
        have hprod : (∏ j : Fin (m + 2), w j (((0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) u s') j)) =
            w 0 u * ∏ j : Fin (m + 1), w j.succ (s' j) := by
          rw [Fin.prod_univ_succAbove _ (0 : Fin (m + 2)), Fin.insertNth_apply_same]
          exact congrArg (w 0 u * ·) (Finset.prod_congr rfl (fun j _ =>
            congrArg (w j.succ)
              (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (m + 2)) u s' j)))
        have hsum : (∑ j : Fin (m + 2), ((0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) u s') j) =
            u + ∑ j : Fin (m + 1), s' j := by
          rw [Fin.sum_univ_succAbove _ (0 : Fin (m + 2)), Fin.insertNth_apply_same]
          exact congrArg (u + ·) (Finset.sum_congr rfl
            (fun j _ => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (m + 2)) u s' j))
        rw [hprod, hsum]; ring
      have htail_w : Fin.tail w = fun j : Fin (m + 1) => w j.succ := rfl
      rw [hslice, htail_w,
        setIntegral_dilatedSimplex_prod_sum m (fun j => hw j.succ) hψ_new_cont hT]
      dsimp only [ψ_new, conv0Vec]
      exact integral_triangle_conv0 (hw 0) (continuous_conv0Vec m (fun j => hw j.succ)) hψ hT

/-- 1-tag `conv0Vec` reorder: placing `u` at any coordinate `j₁ : Fin (m + 2)` yields
`conv0 u (conv0Pow w₀ m)` on `[0, ∞)`. -/
lemma conv0Vec_single_update :
    ∀ (m : ℕ) {w₀ u : ℝ → ℝ} (_hw : Continuous w₀) (_hu : Continuous u)
      (j₁ : Fin (m + 2)) {τ : ℝ} (_hτ : 0 ≤ τ),
      conv0Vec (m + 1) (fun j : Fin (m + 2) => if j = j₁ then u else w₀) τ =
        conv0 u (conv0Pow w₀ m) τ
  | 0, w₀, u, _, _, j₁, τ, _ => by
      fin_cases j₁
      · change conv0Vec 1 (fun j : Fin 2 => if j = 0 then u else w₀) τ = _
        rw [conv0Vec_succ, conv0Vec_zero]; rfl
      · change conv0Vec 1 (fun j : Fin 2 => if j = 1 then u else w₀) τ = _
        rw [conv0Vec_succ, conv0Vec_zero]
        exact conv0_comm w₀ u τ
  | m + 1, w₀, u, hw, hu, j₁, τ, hτ => by
      refine Fin.cases ?_ (fun j' => ?_) j₁
      · rw [conv0Vec_succ, ite_eq_left rfl]
        have htail : Fin.tail (fun j : Fin (m + 3) => if j = (0 : Fin (m + 3)) then u else w₀) =
            fun _ => w₀ := by
          funext j; change (if j.succ = (0 : Fin (m + 3)) then u else w₀) = w₀
          exact ite_eq_right (Fin.succ_ne_zero j)
        rw [htail, conv0Vec_const (m + 1) w₀]
      · rw [conv0Vec_succ]
        have h0 : ¬ ((0 : Fin (m + 3)) = j'.succ) := (Fin.succ_ne_zero j').symm
        have htail : Fin.tail (fun j : Fin (m + 3) => if j = j'.succ then u else w₀) =
            fun j => if j = j' then u else w₀ := by
          funext j; dsimp [Fin.tail]; simp [Fin.succ_inj]
        rw [ite_eq_right h0, htail]
        have hcongr : conv0 w₀ (conv0Vec (m + 1) (fun j : Fin (m + 2) => if j = j' then u else w₀)) τ =
            conv0 w₀ (conv0 u (conv0Pow w₀ m)) τ :=
          conv0_congr_nonneg hτ (fun _ _ => rfl)
            (fun x hx => conv0Vec_single_update m hw hu j' hx.1)
        rw [hcongr, ← conv0_assoc hw hu (continuous_conv0Pow hw m) hτ]
        have hcomm : conv0 w₀ u = conv0 u w₀ := funext (fun x => conv0_comm w₀ u x)
        rw [hcomm, conv0_assoc hu hw (continuous_conv0Pow hw m) hτ]
        rfl

/-- 2-tag `conv0Vec` reorder: placing `u₁, u₂` at distinct coordinates `j₁ ≠ j₂ : Fin (m + 3)`
yields `conv0 u₁ (conv0 u₂ (conv0Pow w₀ m))` on `[0, ∞)`. -/
lemma conv0Vec_pair_update :
    ∀ (m : ℕ) {w₀ u₁ u₂ : ℝ → ℝ}
      (_hw : Continuous w₀) (_hu₁ : Continuous u₁) (_hu₂ : Continuous u₂)
      (j₁ j₂ : Fin (m + 3)) (_hne : j₁ ≠ j₂) {τ : ℝ} (_hτ : 0 ≤ τ),
      conv0Vec (m + 2)
        (fun j : Fin (m + 3) => if j = j₁ then u₁ else if j = j₂ then u₂ else w₀) τ =
        conv0 u₁ (conv0 u₂ (conv0Pow w₀ m)) τ
  | 0, w₀, u₁, u₂, hw, hu₁, hu₂, j₁, j₂, hne, τ, hτ => by
      have hc_wu₁ : conv0 w₀ u₁ = conv0 u₁ w₀ := funext (fun x => conv0_comm w₀ u₁ x)
      have hc_wu₂ : conv0 w₀ u₂ = conv0 u₂ w₀ := funext (fun x => conv0_comm w₀ u₂ x)
      have hc_u₂₁ : conv0 u₂ u₁ = conv0 u₁ u₂ := funext (fun x => conv0_comm u₂ u₁ x)
      fin_cases j₁ <;> fin_cases j₂
      · exact (hne rfl).elim
      · rw [conv0Vec_succ, conv0Vec_succ, conv0Vec_zero]; rfl
      · rw [conv0Vec_succ, conv0Vec_succ, conv0Vec_zero]
        change conv0 u₁ (conv0 w₀ u₂) τ = conv0 u₁ (conv0 u₂ w₀) τ
        rw [hc_wu₂]
      · rw [conv0Vec_succ, conv0Vec_succ, conv0Vec_zero]
        change conv0 u₂ (conv0 u₁ w₀) τ = conv0 u₁ (conv0 u₂ w₀) τ
        rw [← conv0_assoc hu₂ hu₁ hw hτ, hc_u₂₁, conv0_assoc hu₁ hu₂ hw hτ]
      · exact (hne rfl).elim
      · rw [conv0Vec_succ, conv0Vec_succ, conv0Vec_zero]
        change conv0 w₀ (conv0 u₁ u₂) τ = conv0 u₁ (conv0 u₂ w₀) τ
        rw [← conv0_assoc hw hu₁ hu₂ hτ, hc_wu₁, conv0_assoc hu₁ hw hu₂ hτ, hc_wu₂]
      · rw [conv0Vec_succ, conv0Vec_succ, conv0Vec_zero]
        change conv0 u₂ (conv0 w₀ u₁) τ = conv0 u₁ (conv0 u₂ w₀) τ
        rw [hc_wu₁, ← conv0_assoc hu₂ hu₁ hw hτ, hc_u₂₁, conv0_assoc hu₁ hu₂ hw hτ]
      · rw [conv0Vec_succ, conv0Vec_succ, conv0Vec_zero]
        change conv0 w₀ (conv0 u₂ u₁) τ = conv0 u₁ (conv0 u₂ w₀) τ
        rw [hc_u₂₁, ← conv0_assoc hw hu₁ hu₂ hτ, hc_wu₁, conv0_assoc hu₁ hw hu₂ hτ, hc_wu₂]
      · exact (hne rfl).elim
  | m + 1, w₀, u₁, u₂, hw, hu₁, hu₂, j₁, j₂, hne, τ, hτ => by
      revert hne
      refine Fin.cases ?_ (fun j₁' => ?_) j₁
      · refine Fin.cases (fun hne => (hne rfl).elim) (fun j₂' _ => ?_) j₂
        rw [conv0Vec_succ, ite_eq_left rfl]
        have htail : Fin.tail (fun j : Fin (m + 4) =>
            if j = (0 : Fin (m + 4)) then u₁ else if j = j₂'.succ then u₂ else w₀) =
            fun j => if j = j₂' then u₂ else w₀ := by
          funext j; simp [Fin.tail, Fin.succ_ne_zero, Fin.succ_inj]
        rw [htail]
        exact conv0_congr_nonneg hτ (fun _ _ => rfl)
          (fun x hx => conv0Vec_single_update (m + 1) hw hu₂ j₂' hx.1)
      · refine Fin.cases ?_ (fun j₂' hne => ?_) j₂
        · intro _
          rw [conv0Vec_succ]
          have h01 : ¬ ((0 : Fin (m + 4)) = j₁'.succ) := (Fin.succ_ne_zero j₁').symm
          have htail : Fin.tail (fun j : Fin (m + 4) =>
              if j = j₁'.succ then u₁ else if j = (0 : Fin (m + 4)) then u₂ else w₀) =
              fun j => if j = j₁' then u₁ else w₀ := by
            funext j
            by_cases hj : j = j₁'
            · subst hj; simp [Fin.tail]
            · simp [Fin.tail, Fin.succ_inj, hj, Fin.succ_ne_zero]
          rw [ite_eq_right h01, ite_eq_left rfl, htail]
          have hcongr : conv0 u₂ (conv0Vec (m + 2) (fun j : Fin (m + 3) => if j = j₁' then u₁ else w₀)) τ =
              conv0 u₂ (conv0 u₁ (conv0Pow w₀ (m + 1))) τ :=
            conv0_congr_nonneg hτ (fun _ _ => rfl)
              (fun x hx => conv0Vec_single_update (m + 1) hw hu₁ j₁' hx.1)
          have hc_u₂₁ : conv0 u₂ u₁ = conv0 u₁ u₂ := funext (fun x => conv0_comm u₂ u₁ x)
          rw [hcongr, ← conv0_assoc hu₂ hu₁ (continuous_conv0Pow hw (m + 1)) hτ,
            hc_u₂₁, conv0_assoc hu₁ hu₂ (continuous_conv0Pow hw (m + 1)) hτ]
        · have hne' : j₁' ≠ j₂' := fun h => hne (congrArg Fin.succ h)
          rw [conv0Vec_succ]
          have h01 : ¬ ((0 : Fin (m + 4)) = j₁'.succ) := (Fin.succ_ne_zero j₁').symm
          have h02 : ¬ ((0 : Fin (m + 4)) = j₂'.succ) := (Fin.succ_ne_zero j₂').symm
          have htail : Fin.tail (fun j : Fin (m + 4) =>
              if j = j₁'.succ then u₁ else if j = j₂'.succ then u₂ else w₀) =
              fun j => if j = j₁' then u₁ else if j = j₂' then u₂ else w₀ := by
            funext j; dsimp [Fin.tail]; simp [Fin.succ_inj]
          rw [ite_eq_right h01, ite_eq_right h02, htail]
          have hcongr : conv0 w₀ (conv0Vec (m + 2)
              (fun j : Fin (m + 3) => if j = j₁' then u₁ else if j = j₂' then u₂ else w₀)) τ =
              conv0 w₀ (conv0 u₁ (conv0 u₂ (conv0Pow w₀ m))) τ :=
            conv0_congr_nonneg hτ (fun _ _ => rfl)
              (fun x hx => conv0Vec_pair_update m hw hu₁ hu₂ j₁' j₂' hne' hx.1)
          have hc_wu₁ : conv0 w₀ u₁ = conv0 u₁ w₀ := funext (fun x => conv0_comm w₀ u₁ x)
          have hc_wu₂ : conv0 w₀ u₂ = conv0 u₂ w₀ := funext (fun x => conv0_comm w₀ u₂ x)
          rw [hcongr,
            ← conv0_assoc hw hu₁ (continuous_conv0 hu₂ (continuous_conv0Pow hw m)) hτ,
            hc_wu₁,
            conv0_assoc hu₁ hw (continuous_conv0 hu₂ (continuous_conv0Pow hw m)) hτ]
          refine conv0_congr_nonneg hτ (fun _ _ => rfl) (fun x hx => ?_)
          rw [← conv0_assoc hw hu₂ (continuous_conv0Pow hw m) hx.1,
            hc_wu₂, conv0_assoc hu₂ hw (continuous_conv0Pow hw m) hx.1]
          rfl

/-! ## Section 2: Tagged Simplex Bilinear Collapse (`bgDensity`) -/

/-- Extended 1-site tag basis: index `0` is the constant `1`, and `a.succ` is `φ a`. -/
def extTagFn {T_extra : ℕ} (φ : Fin T_extra → ℝ → ℝ) : Fin (T_extra + 1) → ℝ → ℝ :=
  Fin.cases (fun _ => 1) φ

lemma continuous_extTagFn {T_extra : ℕ} {φ : Fin T_extra → ℝ → ℝ}
    (hφ : ∀ a, Continuous (φ a)) (p : Fin (T_extra + 1)) :
    Continuous (extTagFn φ p) := by
  refine Fin.cases continuous_const (fun a => hφ a) p

/-- 1-site tagged weight `J_{1,[p,q]}(x) = g(x)^2 * φ_ext_p(x) * φ_ext_q(x)`. -/
def siteJ1 {T_extra : ℕ} (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (p q : Fin (T_extra + 1)) (x : ℝ) : ℝ :=
  (g x) ^ 2 * extTagFn φ p x * extTagFn φ q x

lemma continuous_siteJ1 {T_extra : ℕ} {g : ℝ → ℝ} {φ : Fin T_extra → ℝ → ℝ}
    (hg : Continuous g) (hφ : ∀ a, Continuous (φ a)) (p q : Fin (T_extra + 1)) :
    Continuous (siteJ1 g φ p q) :=
  ((hg.pow 2).mul (continuous_extTagFn hφ p)).mul (continuous_extTagFn hφ q)

/-- Exact `(m_sub3 + 3)`-site background simplex convolution density `R_{m,[p,q]}(τ)`
for `m = m_sub3 + 3 ≥ 3`. -/
noncomputable def bgDensity {T_extra : ℕ} (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (m_sub3 : ℕ) (p q : Fin (T_extra + 1)) (τ : ℝ) : ℝ :=
  let w₀ := siteJ1 g φ 0 0
  let m : ℕ := m_sub3 + 3
  Fin.cases
    (Fin.cases
      (conv0Pow w₀ (m_sub3 + 2) τ)
      (fun b => (m : ℝ) * conv0 (siteJ1 g φ 0 b.succ) (conv0Pow w₀ (m_sub3 + 1)) τ)
      q)
    (fun a =>
      Fin.cases
        ((m : ℝ) * conv0 (siteJ1 g φ a.succ 0) (conv0Pow w₀ (m_sub3 + 1)) τ)
        (fun b =>
          (m : ℝ) * conv0 (siteJ1 g φ a.succ b.succ) (conv0Pow w₀ (m_sub3 + 1)) τ +
            ((m * (m_sub3 + 2) : ℕ) : ℝ) *
              conv0 (siteJ1 g φ a.succ 0)
                (conv0 (siteJ1 g φ 0 b.succ) (conv0Pow w₀ m_sub3)) τ)
        q)
    p

lemma continuous_bgDensity {T_extra : ℕ} {g : ℝ → ℝ} {φ : Fin T_extra → ℝ → ℝ}
    (hg : Continuous g) (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ) (p q : Fin (T_extra + 1)) :
    Continuous (bgDensity g φ m_sub3 p q) := by
  have hw₀ : Continuous (siteJ1 g φ 0 0) := continuous_siteJ1 hg hφ 0 0
  unfold bgDensity
  refine Fin.cases ?_ (fun a => ?_) p
  · refine Fin.cases ?_ (fun b => ?_) q
    · simp only [Fin.cases_zero]
      exact continuous_conv0Pow hw₀ (m_sub3 + 2)
    · simp only [Fin.cases_zero, Fin.cases_succ]
      exact continuous_const.mul
        (continuous_conv0 (continuous_siteJ1 hg hφ 0 b.succ) (continuous_conv0Pow hw₀ (m_sub3 + 1)))
  · refine Fin.cases ?_ (fun b => ?_) q
    · simp only [Fin.cases_zero, Fin.cases_succ]
      exact continuous_const.mul
        (continuous_conv0 (continuous_siteJ1 hg hφ a.succ 0) (continuous_conv0Pow hw₀ (m_sub3 + 1)))
    · simp only [Fin.cases_succ]
      refine (continuous_const.mul
        (continuous_conv0 (continuous_siteJ1 hg hφ a.succ b.succ)
          (continuous_conv0Pow hw₀ (m_sub3 + 1)))).add ?_
      exact continuous_const.mul
        (continuous_conv0 (continuous_siteJ1 hg hφ a.succ 0)
          (continuous_conv0 (continuous_siteJ1 hg hφ 0 b.succ) (continuous_conv0Pow hw₀ m_sub3)))

private lemma prod_sq_mul_single {m : ℕ} (g u : ℝ → ℝ) (s : Fin m → ℝ) (j₁ : Fin m) :
    (∏ j : Fin m, (g (s j)) ^ 2) * u (s j₁) =
      ∏ j : Fin m, (if j = j₁ then (g (s j)) ^ 2 * u (s j) else (g (s j)) ^ 2) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (g (s j)) ^ 2) (Finset.mem_univ j₁),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => if j = j₁ then (g (s j)) ^ 2 * u (s j) else (g (s j)) ^ 2)
      (Finset.mem_univ j₁)]
  rw [ite_eq_left rfl]
  have her : (∏ j ∈ Finset.univ.erase j₁,
      (if j = j₁ then (g (s j)) ^ 2 * u (s j) else (g (s j)) ^ 2)) =
      ∏ j ∈ Finset.univ.erase j₁, (g (s j)) ^ 2 := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [her]; ring

private lemma prod_sq_mul_pair {m : ℕ} (g u₁ u₂ : ℝ → ℝ) (s : Fin m → ℝ)
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    (∏ j : Fin m, (g (s j)) ^ 2) * (u₁ (s j₁) * u₂ (s j₂)) =
      ∏ j : Fin m,
        (if j = j₁ then (g (s j)) ^ 2 * u₁ (s j)
         else if j = j₂ then (g (s j)) ^ 2 * u₂ (s j)
         else (g (s j)) ^ 2) := by
  have hj₂_er : j₂ ∈ Finset.univ.erase j₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (g (s j)) ^ 2) (Finset.mem_univ j₁),
    ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j => (g (s j)) ^ 2) hj₂_er]
  let F : Fin m → ℝ := fun j =>
    if j = j₁ then (g (s j)) ^ 2 * u₁ (s j)
    else if j = j₂ then (g (s j)) ^ 2 * u₂ (s j)
    else (g (s j)) ^ 2
  change _ = ∏ j : Fin m, F j
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ j₁),
    ← Finset.mul_prod_erase (Finset.univ.erase j₁) F hj₂_er]
  have hF1 : F j₁ = (g (s j₁)) ^ 2 * u₁ (s j₁) := by dsimp [F]; rw [ite_eq_left rfl]
  have hF2 : F j₂ = (g (s j₂)) ^ 2 * u₂ (s j₂) := by
    dsimp [F]; rw [ite_eq_right hne.symm, ite_eq_left rfl]
  have hFer : (∏ j ∈ (Finset.univ.erase j₁).erase j₂, F j) =
      ∏ j ∈ (Finset.univ.erase j₁).erase j₂, (g (s j)) ^ 2 := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    dsimp [F]; rw [ite_eq_right hj1, ite_eq_right hj2]
  rw [hF1, hF2, hFer]; ring

/-- **Tagged `(m_sub3 + 3)`-Simplex Bilinear Collapse Theorem**:
For any `T : ℝ` (including `T < 0`), integrating the product of two tagged profile factors against
`∏_j g(s_j)^2` over `dilatedSimplex (m_sub3 + 3) T` collapses to the 1D integral on `[0, max 0 T]`
against `bgDensity`. -/
theorem setIntegral_dilatedSimplex_taggedBilinear {T_extra : ℕ}
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ)
    {A B : Fin (T_extra + 1) → ℝ → ℝ}
    (hA : ∀ p, Continuous (A p)) (hB : ∀ q, Continuous (B q))
    (T : ℝ) :
    (∫ s in dilatedSimplex (m_sub3 + 3) T,
      (∏ j : Fin (m_sub3 + 3), (g (s j)) ^ 2) *
        (A 0 (∑ j : Fin (m_sub3 + 3), s j) +
          ∑ a : Fin T_extra, A a.succ (∑ j : Fin (m_sub3 + 3), s j) *
            (∑ j : Fin (m_sub3 + 3), φ a (s j))) *
        (B 0 (∑ j : Fin (m_sub3 + 3), s j) +
          ∑ b : Fin T_extra, B b.succ (∑ j : Fin (m_sub3 + 3), s j) *
            (∑ j : Fin (m_sub3 + 3), φ b (s j)))) =
    ∫ τ in (0 : ℝ)..(max 0 T),
      ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        bgDensity g φ m_sub3 p q τ * A p τ * B q τ := by
  by_cases hT : 0 ≤ T
  · rw [max_eq_right hT]
    let m : ℕ := m_sub3 + 3
    have hm_eq : m_sub3 + 2 + 1 = m := rfl
    have hK : IsCompact (dilatedSimplex m T) := isCompact_dilatedSimplex m hT
    have hw₀ : Continuous (siteJ1 g φ 0 0) := continuous_siteJ1 hg hφ 0 0
    have hint_of_cont : ∀ {F : (Fin m → ℝ) → ℝ}, Continuous F →
        IntegrableOn F (dilatedSimplex m T) volume :=
      fun hFc => hFc.continuousOn.integrableOn_compact hK
    have hsum_c : Continuous (fun s : Fin m → ℝ => ∑ j : Fin m, s j) :=
      continuous_finsetSum Finset.univ (fun j _ => continuous_apply j)
    have hprod_c : Continuous (fun s : Fin m → ℝ => ∏ j : Fin m, (g (s j)) ^ 2) :=
      continuous_finsetProd Finset.univ (fun j _ => (hg.comp (continuous_apply j)).pow 2)
    let F00 : (Fin m → ℝ) → ℝ := fun s =>
      (∏ j : Fin m, (g (s j)) ^ 2) * (A 0 (∑ j, s j) * B 0 (∑ j, s j))
    let F10 : Fin T_extra → (Fin m → ℝ) → ℝ := fun a s =>
      ∑ j₁ : Fin m, ((∏ j : Fin m, (g (s j)) ^ 2) * φ a (s j₁)) *
        (A a.succ (∑ j, s j) * B 0 (∑ j, s j))
    let F01 : Fin T_extra → (Fin m → ℝ) → ℝ := fun b s =>
      ∑ j₂ : Fin m, ((∏ j : Fin m, (g (s j)) ^ 2) * φ b (s j₂)) *
        (A 0 (∑ j, s j) * B b.succ (∑ j, s j))
    let F11 : Fin T_extra → Fin T_extra → (Fin m → ℝ) → ℝ := fun a b s =>
      ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        ((∏ j : Fin m, (g (s j)) ^ 2) * (φ a (s j₁) * φ b (s j₂))) *
          (A a.succ (∑ j, s j) * B b.succ (∑ j, s j))
    have hF00_c : Continuous F00 :=
      hprod_c.mul (((hA 0).comp hsum_c).mul ((hB 0).comp hsum_c))
    have hF10_c : ∀ a, Continuous (F10 a) := fun a =>
      continuous_finsetSum Finset.univ (fun j₁ _ =>
        (hprod_c.mul ((hφ a).comp (continuous_apply j₁))).mul
          (((hA a.succ).comp hsum_c).mul ((hB 0).comp hsum_c)))
    have hF01_c : ∀ b, Continuous (F01 b) := fun b =>
      continuous_finsetSum Finset.univ (fun j₂ _ =>
        (hprod_c.mul ((hφ b).comp (continuous_apply j₂))).mul
          (((hA 0).comp hsum_c).mul ((hB b.succ).comp hsum_c)))
    have hF11_c : ∀ a b, Continuous (F11 a b) := fun a b =>
      continuous_finsetSum Finset.univ (fun j₁ _ =>
        continuous_finsetSum Finset.univ (fun j₂ _ =>
          (hprod_c.mul (((hφ a).comp (continuous_apply j₁)).mul
            ((hφ b).comp (continuous_apply j₂)))).mul
            (((hA a.succ).comp hsum_c).mul ((hB b.succ).comp hsum_c))))
    have hexpand : ∀ s : Fin m → ℝ,
        (∏ j : Fin m, (g (s j)) ^ 2) *
          (A 0 (∑ j, s j) + ∑ a : Fin T_extra, A a.succ (∑ j, s j) * ∑ j, φ a (s j)) *
          (B 0 (∑ j, s j) + ∑ b : Fin T_extra, B b.succ (∑ j, s j) * ∑ j, φ b (s j)) =
        F00 s + (∑ a : Fin T_extra, F10 a s) + (∑ b : Fin T_extra, F01 b s) +
          (∑ a : Fin T_extra, ∑ b : Fin T_extra, F11 a b s) := by
      intro s
      dsimp only [F00, F10, F01, F11]
      have h1 : ∀ a : Fin T_extra,
          (∏ j, (g (s j)) ^ 2) * (A a.succ (∑ j, s j) * ∑ j₁, φ a (s j₁)) * B 0 (∑ j, s j) =
          ∑ j₁ : Fin m, ((∏ j, (g (s j)) ^ 2) * φ a (s j₁)) *
            (A a.succ (∑ j, s j) * B 0 (∑ j, s j)) := by
        intro a; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have h2 : ∀ b : Fin T_extra,
          (∏ j, (g (s j)) ^ 2) * A 0 (∑ j, s j) * (B b.succ (∑ j, s j) * ∑ j₂, φ b (s j₂)) =
          ∑ j₂ : Fin m, ((∏ j, (g (s j)) ^ 2) * φ b (s j₂)) *
            (A 0 (∑ j, s j) * B b.succ (∑ j, s j)) := by
        intro b; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have h3 : ∀ (a b : Fin T_extra),
          (∏ j, (g (s j)) ^ 2) * (A a.succ (∑ j, s j) * ∑ j₁, φ a (s j₁)) *
            (B b.succ (∑ j, s j) * ∑ j₂, φ b (s j₂)) =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            ((∏ j, (g (s j)) ^ 2) * (φ a (s j₁) * φ b (s j₂))) *
              (A a.succ (∑ j, s j) * B b.succ (∑ j, s j)) := by
        intro a b
        have hp : (∑ j₁ : Fin m, φ a (s j₁)) * (∑ j₂ : Fin m, φ b (s j₂)) =
            ∑ j₁ : Fin m, ∑ j₂ : Fin m, φ a (s j₁) * φ b (s j₂) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        calc (∏ j, (g (s j)) ^ 2) * (A a.succ (∑ j, s j) * ∑ j₁, φ a (s j₁)) *
                (B b.succ (∑ j, s j) * ∑ j₂, φ b (s j₂))
            = ((∏ j, (g (s j)) ^ 2) * (A a.succ (∑ j, s j) * B b.succ (∑ j, s j))) *
                ((∑ j₁, φ a (s j₁)) * (∑ j₂, φ b (s j₂))) := by ring
          _ = ((∏ j, (g (s j)) ^ 2) * (A a.succ (∑ j, s j) * B b.succ (∑ j, s j))) *
                (∑ j₁, ∑ j₂, φ a (s j₁) * φ b (s j₂)) := by rw [hp]
          _ = _ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j₁ _ => ?_)
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun j₂ _ => by ring)
      calc (∏ j, (g (s j)) ^ 2) *
            (A 0 (∑ j, s j) + ∑ a, A a.succ (∑ j, s j) * ∑ j, φ a (s j)) *
            (B 0 (∑ j, s j) + ∑ b, B b.succ (∑ j, s j) * ∑ j, φ b (s j))
          = (∏ j, (g (s j)) ^ 2) * (A 0 (∑ j, s j) * B 0 (∑ j, s j)) +
              ((∏ j, (g (s j)) ^ 2) * (∑ a, A a.succ (∑ j, s j) * ∑ j, φ a (s j)) * B 0 (∑ j, s j)) +
              ((∏ j, (g (s j)) ^ 2) * A 0 (∑ j, s j) * (∑ b, B b.succ (∑ j, s j) * ∑ j, φ b (s j))) +
              ((∏ j, (g (s j)) ^ 2) * (∑ a, A a.succ (∑ j, s j) * ∑ j, φ a (s j)) *
                (∑ b, B b.succ (∑ j, s j) * ∑ j, φ b (s j))) := by ring
        _ = _ := by
              congr 1; congr 1; congr 1
              · rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl (fun a _ => h1 a)
              · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => h2 b)
              · have h_outer : ((∏ j, (g (s j)) ^ 2) * (∑ a, A a.succ (∑ j, s j) * ∑ j, φ a (s j))) *
                    (∑ b, B b.succ (∑ j, s j) * ∑ j, φ b (s j)) =
                    ∑ a, ((∏ j, (g (s j)) ^ 2) * (A a.succ (∑ j, s j) * ∑ j, φ a (s j))) *
                      (∑ b, B b.succ (∑ j, s j) * ∑ j, φ b (s j)) := by
                  have h1a := Finset.mul_sum Finset.univ
                    (fun a : Fin T_extra => A a.succ (∑ j, s j) * ∑ j, φ a (s j))
                    (∏ j, (g (s j)) ^ 2)
                  rw [h1a, Finset.sum_mul]
                rw [h_outer]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun b _ => h3 a b)
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex m T) (fun s _ => hexpand s)]
    have hsum10_c : Continuous (fun s => ∑ a : Fin T_extra, F10 a s) :=
      continuous_finsetSum Finset.univ (fun a _ => hF10_c a)
    have hsum01_c : Continuous (fun s => ∑ b : Fin T_extra, F01 b s) :=
      continuous_finsetSum Finset.univ (fun b _ => hF01_c b)
    have hsum11_c : Continuous (fun s => ∑ a : Fin T_extra, ∑ b : Fin T_extra, F11 a b s) :=
      continuous_finsetSum Finset.univ (fun a _ =>
        continuous_finsetSum Finset.univ (fun b _ => hF11_c a b))
    have hc_012 : Continuous (fun x => F00 x + (∑ a, F10 a x) + (∑ b, F01 b x)) :=
      (hF00_c.add hsum10_c).add hsum01_c
    have hc_01 : Continuous (fun x => F00 x + (∑ a, F10 a x)) :=
      hF00_c.add hsum10_c
    change (∫ x in dilatedSimplex m T,
        ((fun y => F00 y + (∑ a, F10 a y) + (∑ b, F01 b y)) x +
          (fun y => ∑ a, ∑ b, F11 a b y) x)) = _
    rw [MeasureTheory.integral_add (hint_of_cont hc_012) (hint_of_cont hsum11_c)]
    have hsplit_012 : (∫ x in dilatedSimplex m T, (F00 x + (∑ a, F10 a x) + (∑ b, F01 b x))) =
        (∫ x in dilatedSimplex m T, F00 x) +
          (∫ x in dilatedSimplex m T, ∑ a, F10 a x) +
          (∫ x in dilatedSimplex m T, ∑ b, F01 b x) := by
      change (∫ x in dilatedSimplex m T,
          ((fun y => F00 y + (∑ a, F10 a y)) x + (fun y => ∑ b, F01 b y) x)) = _
      rw [MeasureTheory.integral_add (hint_of_cont hc_01) (hint_of_cont hsum01_c)]
      congr 1
      change (∫ x in dilatedSimplex m T,
          (F00 x + (fun y => ∑ a, F10 a y) x)) = _
      exact MeasureTheory.integral_add (hint_of_cont hF00_c) (hint_of_cont hsum10_c)
    rw [hsplit_012]
    -- Piece (0, 0):
    have hI00 : (∫ s in dilatedSimplex m T, F00 s) =
        ∫ τ in (0 : ℝ)..T, bgDensity g φ m_sub3 0 0 τ * A 0 τ * B 0 τ := by
      have heq_f : ∀ s : Fin (m_sub3 + 3) → ℝ,
          F00 s = (∏ j, siteJ1 g φ 0 0 (s j)) * (A 0 (∑ j, s j) * B 0 (∑ j, s j)) := by
        intro s; dsimp [F00, siteJ1, extTagFn]
        congr 1; exact Finset.prod_congr rfl (fun _ _ => by ring)
      have hψ00 : Continuous (fun x : ℝ => A 0 x * B 0 x) := (hA 0).mul (hB 0)
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex m T) (fun s _ => heq_f s),
        setIntegral_dilatedSimplex_prod_sum (m_sub3 + 2) (fun _ => hw₀) (ψ := fun x => A 0 x * B 0 x) hψ00 hT,
        conv0Vec_const]
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      dsimp [bgDensity]; ring
    -- Piece (a.succ, 0):
    have hI10 : (∫ s in dilatedSimplex m T, ∑ a : Fin T_extra, F10 a s) =
        ∑ a : Fin T_extra, ∫ τ in (0 : ℝ)..T, bgDensity g φ m_sub3 a.succ 0 τ * A a.succ τ * B 0 τ := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun a _ => hint_of_cont (hF10_c a))]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      let G10 : Fin m → (Fin m → ℝ) → ℝ := fun j₁ s =>
        ((∏ j : Fin m, (g (s j)) ^ 2) * φ a (s j₁)) * (A a.succ (∑ j, s j) * B 0 (∑ j, s j))
      have hG10_c : ∀ j₁, Continuous (G10 j₁) := fun j₁ =>
        (hprod_c.mul ((hφ a).comp (continuous_apply j₁))).mul
          (((hA a.succ).comp hsum_c).mul ((hB 0).comp hsum_c))
      change (∫ s in dilatedSimplex m T, ∑ j₁ : Fin m, G10 j₁ s) = _
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun j₁ _ => hint_of_cont (hG10_c j₁))]
      have hper : ∀ j₁ : Fin (m_sub3 + 3),
          (∫ s in dilatedSimplex (m_sub3 + 3) T, G10 j₁ s) =
          ∫ τ in (0 : ℝ)..T,
            conv0 (siteJ1 g φ a.succ 0) (conv0Pow (siteJ1 g φ 0 0) (m_sub3 + 1)) τ *
              (A a.succ τ * B 0 τ) := by
        intro j₁
        let w1 : Fin (m_sub3 + 3) → ℝ → ℝ :=
          fun j => if j = j₁ then siteJ1 g φ a.succ 0 else siteJ1 g φ 0 0
        have hw1 : ∀ j, Continuous (w1 j) := by
          intro j; dsimp [w1]
          by_cases hj : j = j₁
          · rw [ite_eq_left hj]; exact continuous_siteJ1 hg hφ a.succ 0
          · rw [ite_eq_right hj]; exact hw₀
        have hfn : ∀ s : Fin (m_sub3 + 3) → ℝ,
            G10 j₁ s = (∏ j, w1 j (s j)) * (A a.succ (∑ j, s j) * B 0 (∑ j, s j)) := by
          intro s; dsimp only [G10, w1]
          rw [prod_sq_mul_single g (φ a) s j₁]
          congr 1; refine Finset.prod_congr rfl (fun j _ => ?_)
          by_cases hj : j = j₁
          · rw [ite_eq_left hj, ite_eq_left hj]; dsimp [siteJ1, extTagFn]; ring
          · rw [ite_eq_right hj, ite_eq_right hj]; dsimp [siteJ1, extTagFn]; ring
        have hψ : Continuous (fun x : ℝ => A a.succ x * B 0 x) := (hA a.succ).mul (hB 0)
        rw [MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex (m_sub3 + 3) T)
            (fun s _ => hfn s),
          setIntegral_dilatedSimplex_prod_sum (m_sub3 + 2) hw1 (ψ := fun x => A a.succ x * B 0 x) hψ hT]
        refine intervalIntegral.integral_congr (fun τ hτ => ?_)
        rw [Set.uIcc_of_le hT] at hτ
        dsimp only [w1]
        rw [conv0Vec_single_update (m_sub3 + 1) hw₀ (continuous_siteJ1 hg hφ a.succ 0) j₁ hτ.1]
      rw [Finset.sum_congr rfl (fun j _ => hper j)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      simp only [bgDensity, Fin.cases_zero, Fin.cases_succ]; push_cast; ring
    -- Piece (0, b.succ):
    have hI01 : (∫ s in dilatedSimplex m T, ∑ b : Fin T_extra, F01 b s) =
        ∑ b : Fin T_extra, ∫ τ in (0 : ℝ)..T, bgDensity g φ m_sub3 0 b.succ τ * A 0 τ * B b.succ τ := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun b _ => hint_of_cont (hF01_c b))]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      let G01 : Fin m → (Fin m → ℝ) → ℝ := fun j₂ s =>
        ((∏ j : Fin m, (g (s j)) ^ 2) * φ b (s j₂)) * (A 0 (∑ j, s j) * B b.succ (∑ j, s j))
      have hG01_c : ∀ j₂, Continuous (G01 j₂) := fun j₂ =>
        (hprod_c.mul ((hφ b).comp (continuous_apply j₂))).mul
          (((hA 0).comp hsum_c).mul ((hB b.succ).comp hsum_c))
      change (∫ s in dilatedSimplex m T, ∑ j₂ : Fin m, G01 j₂ s) = _
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun j₂ _ => hint_of_cont (hG01_c j₂))]
      have hper : ∀ j₂ : Fin (m_sub3 + 3),
          (∫ s in dilatedSimplex (m_sub3 + 3) T, G01 j₂ s) =
          ∫ τ in (0 : ℝ)..T,
            conv0 (siteJ1 g φ 0 b.succ) (conv0Pow (siteJ1 g φ 0 0) (m_sub3 + 1)) τ *
              (A 0 τ * B b.succ τ) := by
        intro j₂
        let w1 : Fin (m_sub3 + 3) → ℝ → ℝ :=
          fun j => if j = j₂ then siteJ1 g φ 0 b.succ else siteJ1 g φ 0 0
        have hw1 : ∀ j, Continuous (w1 j) := by
          intro j; dsimp [w1]
          by_cases hj : j = j₂
          · rw [ite_eq_left hj]; exact continuous_siteJ1 hg hφ 0 b.succ
          · rw [ite_eq_right hj]; exact hw₀
        have hfn : ∀ s : Fin (m_sub3 + 3) → ℝ,
            G01 j₂ s = (∏ j, w1 j (s j)) * (A 0 (∑ j, s j) * B b.succ (∑ j, s j)) := by
          intro s; dsimp only [G01, w1]
          rw [prod_sq_mul_single g (φ b) s j₂]
          congr 1; refine Finset.prod_congr rfl (fun j _ => ?_)
          by_cases hj : j = j₂
          · rw [ite_eq_left hj, ite_eq_left hj]; dsimp [siteJ1, extTagFn]; ring
          · rw [ite_eq_right hj, ite_eq_right hj]; dsimp [siteJ1, extTagFn]; ring
        have hψ : Continuous (fun x : ℝ => A 0 x * B b.succ x) := (hA 0).mul (hB b.succ)
        rw [MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex (m_sub3 + 3) T)
            (fun s _ => hfn s),
          setIntegral_dilatedSimplex_prod_sum (m_sub3 + 2) hw1 (ψ := fun x => A 0 x * B b.succ x) hψ hT]
        refine intervalIntegral.integral_congr (fun τ hτ => ?_)
        rw [Set.uIcc_of_le hT] at hτ
        dsimp only [w1]
        rw [conv0Vec_single_update (m_sub3 + 1) hw₀ (continuous_siteJ1 hg hφ 0 b.succ) j₂ hτ.1]
      rw [Finset.sum_congr rfl (fun j _ => hper j)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      simp only [bgDensity, Fin.cases_zero, Fin.cases_succ]; push_cast; ring
    -- Piece (a.succ, b.succ):
    have hI11 : (∫ s in dilatedSimplex m T, ∑ a : Fin T_extra, ∑ b : Fin T_extra, F11 a b s) =
        ∑ a : Fin T_extra, ∑ b : Fin T_extra,
          ∫ τ in (0 : ℝ)..T, bgDensity g φ m_sub3 a.succ b.succ τ * A a.succ τ * B b.succ τ := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun a _ =>
        hint_of_cont (continuous_finsetSum Finset.univ (fun b _ => hF11_c a b)))]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun b _ => hint_of_cont (hF11_c a b))]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      dsimp only [F11]
      let G_ab : Fin m → Fin m → (Fin m → ℝ) → ℝ := fun j₁ j₂ s =>
        ((∏ j : Fin m, (g (s j)) ^ 2) * (φ a (s j₁) * φ b (s j₂))) *
          (A a.succ (∑ j, s j) * B b.succ (∑ j, s j))
      have hG_ab_c : ∀ j₁ j₂, Continuous (G_ab j₁ j₂) := fun j₁ j₂ =>
        (hprod_c.mul (((hφ a).comp (continuous_apply j₁)).mul
          ((hφ b).comp (continuous_apply j₂)))).mul
          (((hA a.succ).comp hsum_c).mul ((hB b.succ).comp hsum_c))
      have hψ_ab : Continuous (fun x : ℝ => A a.succ x * B b.succ x) := (hA a.succ).mul (hB b.succ)
      change (∫ s in dilatedSimplex m T, ∑ j₁ : Fin m, ∑ j₂ : Fin m, G_ab j₁ j₂ s) = _
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun j₁ _ =>
        hint_of_cont (continuous_finsetSum Finset.univ (fun j₂ _ => hG_ab_c j₁ j₂)))]
      have hper_j1 : ∀ j₁ : Fin (m_sub3 + 3),
          (∫ s in dilatedSimplex (m_sub3 + 3) T, ∑ j₂ : Fin (m_sub3 + 3), G_ab j₁ j₂ s) =
          (∫ τ in (0 : ℝ)..T,
            conv0 (siteJ1 g φ a.succ b.succ) (conv0Pow (siteJ1 g φ 0 0) (m_sub3 + 1)) τ *
              (A a.succ τ * B b.succ τ)) +
          ((m_sub3 + 2 : ℕ) : ℝ) *
            (∫ τ in (0 : ℝ)..T,
              conv0 (siteJ1 g φ a.succ 0)
                (conv0 (siteJ1 g φ 0 b.succ) (conv0Pow (siteJ1 g φ 0 0) m_sub3)) τ *
                (A a.succ τ * B b.succ τ)) := by
        intro j₁
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun j₂ _ => hint_of_cont (hG_ab_c j₁ j₂)),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
        have hdiag : (∫ s in dilatedSimplex (m_sub3 + 3) T, G_ab j₁ j₁ s) =
            ∫ τ in (0 : ℝ)..T,
              conv0 (siteJ1 g φ a.succ b.succ) (conv0Pow (siteJ1 g φ 0 0) (m_sub3 + 1)) τ *
                (A a.succ τ * B b.succ τ) := by
          let wd : Fin (m_sub3 + 3) → ℝ → ℝ :=
            fun j => if j = j₁ then siteJ1 g φ a.succ b.succ else siteJ1 g φ 0 0
          have hwd : ∀ j, Continuous (wd j) := by
            intro j; dsimp [wd]
            by_cases hj : j = j₁
            · rw [ite_eq_left hj]; exact continuous_siteJ1 hg hφ a.succ b.succ
            · rw [ite_eq_right hj]; exact hw₀
          have hfn : ∀ s : Fin (m_sub3 + 3) → ℝ,
              G_ab j₁ j₁ s = (∏ j, wd j (s j)) * (A a.succ (∑ j, s j) * B b.succ (∑ j, s j)) := by
            intro s; dsimp only [G_ab, wd]
            rw [prod_sq_mul_single g (fun x => φ a x * φ b x) s j₁]
            congr 1; refine Finset.prod_congr rfl (fun j _ => ?_)
            by_cases hj : j = j₁
            · rw [ite_eq_left hj, ite_eq_left hj]; dsimp [siteJ1, extTagFn]; ring
            · rw [ite_eq_right hj, ite_eq_right hj]; dsimp [siteJ1, extTagFn]; ring
          rw [MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex (m_sub3 + 3) T)
              (fun s _ => hfn s),
            setIntegral_dilatedSimplex_prod_sum (m_sub3 + 2) hwd
              (ψ := fun x => A a.succ x * B b.succ x) hψ_ab hT]
          refine intervalIntegral.integral_congr (fun τ hτ => ?_)
          rw [Set.uIcc_of_le hT] at hτ
          dsimp only [wd]
          rw [conv0Vec_single_update (m_sub3 + 1) hw₀ (continuous_siteJ1 hg hφ a.succ b.succ) j₁ hτ.1]
        have hoff : ∀ j₂ ∈ Finset.univ.erase j₁,
            (∫ s in dilatedSimplex (m_sub3 + 3) T, G_ab j₁ j₂ s) =
            ∫ τ in (0 : ℝ)..T,
              conv0 (siteJ1 g φ a.succ 0)
                (conv0 (siteJ1 g φ 0 b.succ) (conv0Pow (siteJ1 g φ 0 0) m_sub3)) τ *
                (A a.succ τ * B b.succ τ) := by
          intro j₂ hj₂
          have hne : j₁ ≠ j₂ := (Finset.ne_of_mem_erase hj₂).symm
          let wo : Fin (m_sub3 + 3) → ℝ → ℝ :=
            fun j => if j = j₁ then siteJ1 g φ a.succ 0
              else if j = j₂ then siteJ1 g φ 0 b.succ else siteJ1 g φ 0 0
          have hwo : ∀ j, Continuous (wo j) := by
            intro j; dsimp [wo]
            by_cases hj1 : j = j₁
            · rw [ite_eq_left hj1]; exact continuous_siteJ1 hg hφ a.succ 0
            · rw [ite_eq_right hj1]
              by_cases hj2 : j = j₂
              · rw [ite_eq_left hj2]; exact continuous_siteJ1 hg hφ 0 b.succ
              · rw [ite_eq_right hj2]; exact hw₀
          have hfn : ∀ s : Fin (m_sub3 + 3) → ℝ,
              G_ab j₁ j₂ s = (∏ j, wo j (s j)) * (A a.succ (∑ j, s j) * B b.succ (∑ j, s j)) := by
            intro s; dsimp only [G_ab, wo]
            rw [prod_sq_mul_pair g (φ a) (φ b) s hne]
            congr 1; refine Finset.prod_congr rfl (fun j _ => ?_)
            by_cases hj1 : j = j₁
            · rw [ite_eq_left hj1, ite_eq_left hj1]; dsimp [siteJ1, extTagFn]; ring
            · rw [ite_eq_right hj1, ite_eq_right hj1]
              by_cases hj2 : j = j₂
              · rw [ite_eq_left hj2, ite_eq_left hj2]; dsimp [siteJ1, extTagFn]; ring
              · rw [ite_eq_right hj2, ite_eq_right hj2]; dsimp [siteJ1, extTagFn]; ring
          rw [MeasureTheory.setIntegral_congr_fun (measurableSet_dilatedSimplex (m_sub3 + 3) T)
              (fun s _ => hfn s),
            setIntegral_dilatedSimplex_prod_sum (m_sub3 + 2) hwo
              (ψ := fun x => A a.succ x * B b.succ x) hψ_ab hT]
          refine intervalIntegral.integral_congr (fun τ hτ => ?_)
          rw [Set.uIcc_of_le hT] at hτ
          dsimp only [wo]
          rw [conv0Vec_pair_update m_sub3 hw₀ (continuous_siteJ1 hg hφ a.succ 0)
            (continuous_siteJ1 hg hφ 0 b.succ) j₁ j₂ hne hτ.1]
        rw [hdiag, Finset.sum_congr rfl hoff]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [Finset.sum_congr rfl (fun j₁ _ => hper_j1 j₁)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hi1 : IntervalIntegrable
          (fun τ => conv0 (siteJ1 g φ a.succ b.succ) (conv0Pow (siteJ1 g φ 0 0) (m_sub3 + 1)) τ *
            (A a.succ τ * B b.succ τ)) volume 0 T :=
        ((continuous_conv0 (continuous_siteJ1 hg hφ a.succ b.succ)
          (continuous_conv0Pow hw₀ (m_sub3 + 1))).mul hψ_ab).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable
          (fun τ => conv0 (siteJ1 g φ a.succ 0)
            (conv0 (siteJ1 g φ 0 b.succ) (conv0Pow (siteJ1 g φ 0 0) m_sub3)) τ *
            (A a.succ τ * B b.succ τ)) volume 0 T :=
        ((continuous_conv0 (continuous_siteJ1 hg hφ a.succ 0)
          (continuous_conv0 (continuous_siteJ1 hg hφ 0 b.succ)
            (continuous_conv0Pow hw₀ m_sub3))).mul hψ_ab).intervalIntegrable 0 T
      rw [← intervalIntegral.integral_const_mul ((m_sub3 + 2 : ℕ) : ℝ),
        ← intervalIntegral.integral_add hi1 (hi2.const_mul _),
        ← intervalIntegral.integral_const_mul ((m_sub3 + 3 : ℕ) : ℝ)]
      refine intervalIntegral.integral_congr (fun τ _ => ?_)
      simp only [bgDensity, Fin.cases_succ]; push_cast; ring
    rw [hI00, hI10, hI01, hI11]
    -- Reassemble the 1D interval integrals on the RHS:
    have hR_int : ∀ (p q : Fin (T_extra + 1)),
        IntervalIntegrable (fun τ => bgDensity g φ m_sub3 p q τ * A p τ * B q τ) volume 0 T :=
      fun p q => (((continuous_bgDensity hg hφ m_sub3 p q).mul (hA p)).mul (hB q)).intervalIntegrable 0 T
    symm
    have hR_sum_q : ∀ p : Fin (T_extra + 1),
        IntervalIntegrable (fun τ => ∑ q : Fin (T_extra + 1),
          bgDensity g φ m_sub3 p q τ * A p τ * B q τ) volume 0 T :=
      fun p => (continuous_finsetSum Finset.univ (fun q _ =>
        ((continuous_bgDensity hg hφ m_sub3 p q).mul (hA p)).mul (hB q))).intervalIntegrable 0 T
    have hR_sum_b : ∀ p : Fin (T_extra + 1),
        IntervalIntegrable (fun τ => ∑ b : Fin T_extra,
          bgDensity g φ m_sub3 p b.succ τ * A p τ * B b.succ τ) volume 0 T :=
      fun p => (continuous_finsetSum Finset.univ (fun b _ =>
        ((continuous_bgDensity hg hφ m_sub3 p b.succ).mul (hA p)).mul (hB b.succ))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_finsetSum (fun p _ => hR_sum_q p),
      Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    rw [intervalIntegral.integral_add (hR_int 0 0) (hR_sum_b 0),
      intervalIntegral.integral_finsetSum (fun b _ => hR_int 0 b.succ)]
    have hsplit : (∑ a : Fin T_extra,
        ∫ τ in (0 : ℝ)..T, (bgDensity g φ m_sub3 a.succ 0 τ * A a.succ τ * B 0 τ +
          ∑ b : Fin T_extra, bgDensity g φ m_sub3 a.succ b.succ τ * A a.succ τ * B b.succ τ)) =
        (∑ a : Fin T_extra, ∫ τ in (0 : ℝ)..T, bgDensity g φ m_sub3 a.succ 0 τ * A a.succ τ * B 0 τ) +
        (∑ a : Fin T_extra, ∑ b : Fin T_extra,
          ∫ τ in (0 : ℝ)..T, bgDensity g φ m_sub3 a.succ b.succ τ * A a.succ τ * B b.succ τ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [intervalIntegral.integral_add (hR_int a.succ 0) (hR_sum_b a.succ),
        intervalIntegral.integral_finsetSum (fun b _ => hR_int a.succ b.succ)]
    rw [hsplit]
    ring
  · push Not at hT
    rw [max_eq_left hT.le, intervalIntegral.integral_same,
      dilatedSimplex_eq_empty_of_neg hT, MeasureTheory.setIntegral_empty]

/-! ## Section 3: Exact 1D Collapse of `twoArrayMarginalEnergy` for `symChebProfile` -/

/-- 1-site fiber-erased tag coefficient functions `tildeG p τ` (`p : Fin (T_extra + 1)`) obtained
by integrating coordinate `0` of an `n`-coordinate symmetric tagged profile on `[0, γ - τ]`. -/
noncomputable def erasedTagCoeff {T_extra : ℕ} (n : ℕ) (γ : ℝ)
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (H0 : ℝ → ℝ) (H : Fin T_extra → ℝ → ℝ) :
    Fin (T_extra + 1) → ℝ → ℝ :=
  Fin.cases
    (fun τ =>
      ∫ u in (0 : ℝ)..(γ - τ),
        g u * (H0 (u + τ) + ((n : ℝ)⁻¹) * ∑ a : Fin T_extra, H a (u + τ) * φ a u))
    (fun a τ =>
      ((n : ℝ)⁻¹) * ∫ u in (0 : ℝ)..(γ - τ), g u * H a (u + τ))

lemma continuous_erasedTagCoeff {T_extra : ℕ} (n : ℕ) (γ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    {H0 : ℝ → ℝ} (hH0 : Continuous H0)
    {H : Fin T_extra → ℝ → ℝ} (hH : ∀ a, Continuous (H a))
    (p : Fin (T_extra + 1)) :
    Continuous (erasedTagCoeff n γ g φ H0 H p) := by
  refine Fin.cases ?_ (fun a => ?_) p
  · dsimp [erasedTagCoeff]
    refine continuous_parametric_intervalIntegral_varUpper ?_
      (continuous_const.sub continuous_id)
    refine (hg.comp continuous_snd).mul ?_
    refine (hH0.comp (continuous_snd.add continuous_fst)).add ?_
    refine continuous_const.mul (continuous_finsetSum Finset.univ (fun a _ => ?_))
    exact ((hH a).comp (continuous_snd.add continuous_fst)).mul ((hφ a).comp continuous_snd)
  · dsimp [erasedTagCoeff]
    refine continuous_const.mul ?_
    refine continuous_parametric_intervalIntegral_varUpper ?_
      (continuous_const.sub continuous_id)
    exact (hg.comp continuous_snd).mul ((hH a).comp (continuous_snd.add continuous_fst))

/-- Exact `conv0` reversal representation of `erasedTagCoeff` at `r = γ - τ`:
no change of variables is needed because `γ - ((γ - τ) - u) = u + τ`. -/
lemma erasedTagCoeff_zero_eq_conv0 {T_extra : ℕ} (n : ℕ) (γ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    {H0 : ℝ → ℝ} (hH0 : Continuous H0)
    {H : Fin T_extra → ℝ → ℝ} (hH : ∀ a, Continuous (H a)) (τ : ℝ) :
    erasedTagCoeff n γ g φ H0 H 0 τ =
      conv0 g (fun w => H0 (γ - w)) (γ - τ) +
        ((n : ℝ)⁻¹) * ∑ a : Fin T_extra,
          conv0 (fun u => g u * φ a u) (fun w => H a (γ - w)) (γ - τ) := by
  dsimp [erasedTagCoeff, conv0]
  have hi0 : IntervalIntegrable (fun u => g u * H0 (u + τ)) volume 0 (γ - τ) :=
    (hg.mul (hH0.comp (continuous_id.add continuous_const))).intervalIntegrable 0 (γ - τ)
  have hia : ∀ a : Fin T_extra,
      IntervalIntegrable (fun u => g u * (H a (u + τ) * φ a u)) volume 0 (γ - τ) :=
    fun a => (hg.mul (((hH a).comp (continuous_id.add continuous_const)).mul (hφ a))).intervalIntegrable
      0 (γ - τ)
  have hia_sum : IntervalIntegrable
      (fun u => ∑ a : Fin T_extra, g u * (H a (u + τ) * φ a u)) volume 0 (γ - τ) :=
    (continuous_finsetSum Finset.univ (fun a _ =>
      hg.mul (((hH a).comp (continuous_id.add continuous_const)).mul (hφ a)))).intervalIntegrable
      0 (γ - τ)
  have hexp : (fun u => g u * (H0 (u + τ) + ((n : ℝ)⁻¹) * ∑ a : Fin T_extra, H a (u + τ) * φ a u)) =
      (fun u => g u * H0 (u + τ) + ((n : ℝ)⁻¹) * ∑ a : Fin T_extra, g u * (H a (u + τ) * φ a u)) := by
    ext u; rw [mul_add, ← mul_assoc, mul_comm (g u) ((n : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
  rw [hexp, intervalIntegral.integral_add hi0 (hia_sum.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun a _ => hia a)]
  congr 1
  · refine intervalIntegral.integral_congr (fun u _ => ?_)
    congr 2; ring
  · congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have harg : γ - (γ - τ - u) = u + τ := by ring
    rw [harg]; ring

lemma erasedTagCoeff_succ_eq_conv0 {T_extra : ℕ} (n : ℕ) (γ : ℝ)
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (H0 : ℝ → ℝ) (H : Fin T_extra → ℝ → ℝ) (a : Fin T_extra) (τ : ℝ) :
    erasedTagCoeff n γ g φ H0 H a.succ τ =
      ((n : ℝ)⁻¹) * conv0 g (fun w => H a (γ - w)) (γ - τ) := by
  dsimp [erasedTagCoeff, conv0]
  congr 1
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  congr 2; ring

/-- Exact fiber integral of `symChebProfile (k + 1)` along coordinate `0`. -/
lemma marginalFiberIntegral_symChebProfile {k T_extra : ℕ} (S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) (s : Fin k → ℝ) :
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let H0 := evalChebScaled S γ cH0
    let H := fun a => evalChebScaled S γ (cH a)
    let tildeG := erasedTagCoeff (k + 1) γ g φ H0 H
    marginalFiberIntegral γ (0 : Fin (k + 1))
        (symChebProfile (k + 1) T_extra S α γ cg cphis cH0 cH) s =
      (∏ j : Fin k, g (s j)) *
        (tildeG 0 (∑ j : Fin k, s j) +
          ∑ a : Fin T_extra, tildeG a.succ (∑ j : Fin k, s j) * (∑ j : Fin k, φ a (s j))) := by
  intro g φ H0 H tildeG
  have hg : Continuous g := continuous_evalChebScaled S α cg
  have hφ : ∀ a, Continuous (φ a) := fun a => continuous_evalChebScaled S α (cphis a)
  have hH0 : Continuous H0 := continuous_evalChebScaled S γ cH0
  have hH : ∀ a, Continuous (H a) := fun a => continuous_evalChebScaled S γ (cH a)
  let σ : ℝ := ∑ j : Fin k, s j
  let P_s : ℝ := ∏ j : Fin k, g (s j)
  unfold marginalFiberIntegral
  have hrew : ∀ u : ℝ,
      symChebProfile (k + 1) T_extra S α γ cg cphis cH0 cH ((0 : Fin (k + 1)).insertNth u s) =
      P_s * (g u * (H0 (u + σ) + (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin T_extra, H a (u + σ) * φ a u) +
        ∑ a : Fin T_extra, ((((k + 1 : ℕ) : ℝ)⁻¹) * (g u * H a (u + σ))) *
          (∑ j : Fin k, φ a (s j))) := by
    intro u
    unfold symChebProfile
    have hp : (∏ l : Fin (k + 1), g (((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l)) =
        g u * P_s := by
      rw [Fin.prod_univ_succAbove _ (0 : Fin (k + 1)), Fin.insertNth_apply_same]
      exact congrArg (g u * ·) (Finset.prod_congr rfl (fun j _ =>
        congrArg g (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (k + 1)) u s j)))
    have hs : (∑ l : Fin (k + 1), ((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l) =
        u + σ := by
      rw [Fin.sum_univ_succAbove _ (0 : Fin (k + 1)), Fin.insertNth_apply_same]
      exact congrArg (u + ·) (Finset.sum_congr rfl (fun j _ =>
        Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (k + 1)) u s j))
    have hph : ∀ a : Fin T_extra,
        (∑ l : Fin (k + 1), φ a (((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l)) =
        φ a u + ∑ j : Fin k, φ a (s j) := by
      intro a
      rw [Fin.sum_univ_succAbove _ (0 : Fin (k + 1)), Fin.insertNth_apply_same]
      exact congrArg (φ a u + ·) (Finset.sum_congr rfl (fun j _ =>
        congrArg (φ a) (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (k + 1)) u s j)))
    change (∏ l : Fin (k + 1), g (((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l)) *
        (H0 (∑ l : Fin (k + 1), ((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l) +
          (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin T_extra,
            H a (∑ l : Fin (k + 1), ((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l) *
              (∑ l : Fin (k + 1), φ a (((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) u s) l))) = _
    rw [hp, hs]
    simp_rw [hph, mul_add, Finset.sum_add_distrib]
    have hpull : (((k + 1 : ℕ) : ℝ)⁻¹) *
        (∑ a : Fin T_extra, H a (u + σ) * ∑ j : Fin k, φ a (s j)) =
        ∑ a : Fin T_extra, (((k + 1 : ℕ) : ℝ)⁻¹ * H a (u + σ)) * ∑ j : Fin k, φ a (s j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hpull2 : g u * (∑ a : Fin T_extra, (((k + 1 : ℕ) : ℝ)⁻¹ * H a (u + σ)) * ∑ j : Fin k, φ a (s j)) =
        ∑ a : Fin T_extra, (((k + 1 : ℕ) : ℝ)⁻¹ * (g u * H a (u + σ))) * ∑ j : Fin k, φ a (s j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [← hpull2, ← hpull]; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  congr 1
  have hi_base : IntervalIntegrable
      (fun u => g u * (H0 (u + σ) + (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin T_extra, H a (u + σ) * φ a u))
      volume 0 (γ - σ) := by
    refine (hg.mul ((hH0.comp (continuous_id.add continuous_const)).add ?_)).intervalIntegrable 0 (γ - σ)
    exact continuous_const.mul (continuous_finsetSum Finset.univ (fun a _ =>
      ((hH a).comp (continuous_id.add continuous_const)).mul (hφ a)))
  have hi_tag : ∀ a : Fin T_extra, IntervalIntegrable
      (fun u => ((((k + 1 : ℕ) : ℝ)⁻¹) * (g u * H a (u + σ))) * (∑ j : Fin k, φ a (s j)))
      volume 0 (γ - σ) := by
    intro a
    exact ((continuous_const.mul (hg.mul ((hH a).comp (continuous_id.add continuous_const)))).mul
      continuous_const).intervalIntegrable 0 (γ - σ)
  have hi_tag_sum : IntervalIntegrable
      (fun u => ∑ a : Fin T_extra, ((((k + 1 : ℕ) : ℝ)⁻¹) * (g u * H a (u + σ))) * (∑ j : Fin k, φ a (s j)))
      volume 0 (γ - σ) :=
    (continuous_finsetSum Finset.univ (fun a _ =>
      (continuous_const.mul (hg.mul ((hH a).comp (continuous_id.add continuous_const)))).mul
        continuous_const)).intervalIntegrable 0 (γ - σ)
  change (∫ u in (0 : ℝ)..(γ - σ),
      (g u * (H0 (u + σ) + (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin T_extra, H a (u + σ) * φ a u) +
        ∑ a : Fin T_extra, ((((k + 1 : ℕ) : ℝ)⁻¹) * (g u * H a (u + σ))) * (∑ j : Fin k, φ a (s j)))) =
    tildeG 0 σ + ∑ a : Fin T_extra, tildeG a.succ σ * (∑ j : Fin k, φ a (s j))
  rw [intervalIntegral.integral_add hi_base hi_tag_sum,
    intervalIntegral.integral_finsetSum (fun a _ => hi_tag a)]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rfl

/-- **Exact 1D Collapse of `twoArrayMarginalEnergy α β 0 F U`**:
For `0 ≤ β` and `F, U` given by `symChebProfile (m_sub3 + 4)` on `(α, β)` sharing `(cg, cphis)`,
`twoArrayMarginalEnergy α β 0 F U` collapses to a single 1D interval integral on `[0, β]`! -/
theorem twoArrayMarginalEnergy_symChebProfile_eq {m_sub3 T_extra : ℕ} (S : ℕ)
    {α β : ℝ} (hβ : 0 ≤ β)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cHF0 : List ℤ) (cHF : Fin T_extra → List ℤ)
    (cHU0 : List ℤ) (cHU : Fin T_extra → List ℤ) :
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let tildeF := erasedTagCoeff (m_sub3 + 4) α g φ
      (evalChebScaled S α cHF0) (fun a => evalChebScaled S α (cHF a))
    let tildeU := erasedTagCoeff (m_sub3 + 4) β g φ
      (evalChebScaled S β cHU0) (fun a => evalChebScaled S β (cHU a))
    twoArrayMarginalEnergy α β (0 : Fin (m_sub3 + 4))
      (symChebProfile (m_sub3 + 4) T_extra S α α cg cphis cHF0 cHF)
      (symChebProfile (m_sub3 + 4) T_extra S α β cg cphis cHU0 cHU) =
    ∫ τ in (0 : ℝ)..β,
      ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        bgDensity g φ m_sub3 p q τ *
          (2 * tildeF p τ * tildeU q τ - tildeU p τ * tildeU q τ) := by
  intro g φ tildeF tildeU
  have hg : Continuous g := continuous_evalChebScaled S α cg
  have hφ : ∀ a, Continuous (φ a) := fun a => continuous_evalChebScaled S α (cphis a)
  have htF : ∀ p, Continuous (tildeF p) :=
    continuous_erasedTagCoeff (m_sub3 + 4) α hg hφ
      (continuous_evalChebScaled S α cHF0) (fun a => continuous_evalChebScaled S α (cHF a))
  have htU : ∀ q, Continuous (tildeU q) :=
    continuous_erasedTagCoeff (m_sub3 + 4) β hg hφ
      (continuous_evalChebScaled S β cHU0) (fun a => continuous_evalChebScaled S β (cHU a))
  let F := symChebProfile (m_sub3 + 4) T_extra S α α cg cphis cHF0 cHF
  let U := symChebProfile (m_sub3 + 4) T_extra S α β cg cphis cHU0 cHU
  have hF_poly := isCoordPolynomial_symChebProfile (m_sub3 + 4) T_extra S α α cg cphis cHF0 cHF
  have hU_poly := isCoordPolynomial_symChebProfile (m_sub3 + 4) T_extra S α β cg cphis cHU0 cHU
  have hMF_cont : Continuous (marginalFiberIntegral α (0 : Fin (m_sub3 + 4)) F) :=
    (hF_poly.marginalFiberIntegral α 0).continuous
  have hMU_cont : Continuous (marginalFiberIntegral β (0 : Fin (m_sub3 + 4)) U) :=
    (hU_poly.marginalFiberIntegral β 0).continuous
  have hK : IsCompact (dilatedSimplex (m_sub3 + 3) β) := isCompact_dilatedSimplex (m_sub3 + 3) hβ
  have hsub_int1 : IntegrableOn
      (fun x : Fin (m_sub3 + 3) → ℝ =>
        2 * marginalFiberIntegral α 0 F x * marginalFiberIntegral β 0 U x)
      (dilatedSimplex (m_sub3 + 3) β) volume :=
    (((continuous_const (y := (2 : ℝ))).mul hMF_cont).mul hMU_cont).continuousOn.integrableOn_compact hK
  have hsub_int2 : IntegrableOn
      (fun x : Fin (m_sub3 + 3) → ℝ => (marginalFiberIntegral β 0 U x) ^ 2)
      (dilatedSimplex (m_sub3 + 3) β) volume :=
    (hMU_cont.pow 2).continuousOn.integrableOn_compact hK
  unfold twoArrayMarginalEnergy
  change (∫ s in dilatedSimplex (m_sub3 + 3) β,
      ((fun x => 2 * marginalFiberIntegral α 0 F x * marginalFiberIntegral β 0 U x) s -
        (fun x => (marginalFiberIntegral β 0 U x) ^ 2) s)) = _
  rw [MeasureTheory.integral_sub hsub_int1 hsub_int2]
  have hp2 : ∀ s : Fin (m_sub3 + 3) → ℝ,
      (∏ j : Fin (m_sub3 + 3), g (s j)) * (∏ j : Fin (m_sub3 + 3), g (s j)) =
        ∏ j : Fin (m_sub3 + 3), (g (s j)) ^ 2 := by
    intro s
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => (sq _).symm)
  have hFU_eq :
      (∫ s in dilatedSimplex (m_sub3 + 3) β,
        2 * marginalFiberIntegral α (0 : Fin (m_sub3 + 4)) F s *
          marginalFiberIntegral β (0 : Fin (m_sub3 + 4)) U s) =
      2 * ∫ τ in (0 : ℝ)..β,
        ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
          bgDensity g φ m_sub3 p q τ * tildeF p τ * tildeU q τ := by
    have hcongr : (fun s : Fin (m_sub3 + 3) → ℝ =>
        2 * marginalFiberIntegral α (0 : Fin (m_sub3 + 4)) F s *
          marginalFiberIntegral β (0 : Fin (m_sub3 + 4)) U s) =
        fun s => 2 * ((∏ j, (g (s j)) ^ 2) *
          (tildeF 0 (∑ j, s j) + ∑ a, tildeF a.succ (∑ j, s j) * ∑ j, φ a (s j)) *
          (tildeU 0 (∑ j, s j) + ∑ b, tildeU b.succ (∑ j, s j) * ∑ j, φ b (s j))) := by
      ext s
      have hFs := marginalFiberIntegral_symChebProfile (k := m_sub3 + 3) S α α cg cphis cHF0 cHF s
      have hUs := marginalFiberIntegral_symChebProfile (k := m_sub3 + 3) S α β cg cphis cHU0 cHU s
      change 2 * marginalFiberIntegral α 0 F s * marginalFiberIntegral β 0 U s = _
      dsimp only [F, U, tildeF, tildeU, g, φ] at hFs hUs ⊢
      rw [hFs, hUs, ← hp2 s]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul,
      setIntegral_dilatedSimplex_taggedBilinear hg hφ m_sub3 htF htU β, max_eq_right hβ]
  have hUU_eq :
      (∫ s in dilatedSimplex (m_sub3 + 3) β,
        (marginalFiberIntegral β (0 : Fin (m_sub3 + 4)) U s) ^ 2) =
      ∫ τ in (0 : ℝ)..β,
        ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
          bgDensity g φ m_sub3 p q τ * tildeU p τ * tildeU q τ := by
    have hcongr : (fun s : Fin (m_sub3 + 3) → ℝ =>
        (marginalFiberIntegral β (0 : Fin (m_sub3 + 4)) U s) ^ 2) =
        fun s => (∏ j, (g (s j)) ^ 2) *
          (tildeU 0 (∑ j, s j) + ∑ a, tildeU a.succ (∑ j, s j) * ∑ j, φ a (s j)) *
          (tildeU 0 (∑ j, s j) + ∑ b, tildeU b.succ (∑ j, s j) * ∑ j, φ b (s j)) := by
      ext s
      have hUs := marginalFiberIntegral_symChebProfile (k := m_sub3 + 3) S α β cg cphis cHU0 cHU s
      change (marginalFiberIntegral β 0 U s) ^ 2 = _
      dsimp only [U, tildeU, g, φ] at hUs ⊢
      rw [hUs, ← hp2 s]
      ring
    rw [hcongr, setIntegral_dilatedSimplex_taggedBilinear hg hφ m_sub3 htU htU β, max_eq_right hβ]
  rw [hFU_eq, hUU_eq, ← intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun τ => 2 * ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        bgDensity g φ m_sub3 p q τ * tildeF p τ * tildeU q τ) volume 0 β := by
    refine (continuous_const.mul (continuous_finsetSum Finset.univ (fun p _ =>
      continuous_finsetSum Finset.univ (fun q _ =>
        ((continuous_bgDensity hg hφ m_sub3 p q).mul (htF p)).mul (htU q))))).intervalIntegrable 0 β
  have hint2 : IntervalIntegrable
      (fun τ => ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        bgDensity g φ m_sub3 p q τ * tildeU p τ * tildeU q τ) volume 0 β := by
    refine (continuous_finsetSum Finset.univ (fun p _ =>
      continuous_finsetSum Finset.univ (fun q _ =>
        ((continuous_bgDensity hg hφ m_sub3 p q).mul (htU p)).mul (htU q)))).intervalIntegrable 0 β
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr (fun τ _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)


end TruthMines.UnconditionalPrimeGaps
