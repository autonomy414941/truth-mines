import TruthMines.RealGrothendieckConstant.ComplexGaussianDensityBounds

/-!
# Primary Gaussian Smoothing, Iterated Stein Lowering, and Mixed-Energy Sobolev Bounds

This module proves the inner-arc smoothed mixed-energy Sobolev bound for
`complexMehlerPartial Φ p s a b` when the primary correlation is strictly contractive
(`‖a‖ ≤ r₀ < 1`) while the auxiliary correlation may lie anywhere on the closed unit disk
(`‖b‖ ≤ 1`), together with the exact 1D `w`-conditional Gaussian square-completion envelopes:

1. **Multinomial Falling-Factorial Identity Without Factorial Divisions**
   (`descFactorial_sum_eq_sum_prod_auxIndexCount`):
   For every multi-index `β : Fin mAux → ℕ` and order `s : ℕ`,
   `((∑ i, β i).descFactorial s : ℝ) = ∑_{ι : Fin s → Fin mAux} ∏_i ((β i).descFactorial (#ι⁻¹(i)) : ℝ)`.

2. **Primary-Smoothed Sign Profile and Hermite Attenuation**
   (`smoothedSign1D`, `smoothedShiftedSign`, `integral_smoothedShiftedSign_tensorHermite`):
   Smoothing the primary Gaussian coordinate `w` at radius `0 < r < 1` replaces `shiftedSign Φ`
   by the smooth function `G_r(w, x) = condHermiteProfile 0 ((√r * w + Φ x) / √(1 - r))` whose
   exact tensor Hermite coefficients are `(√r)^j * hermiteSignCoeff Φ (j, β)`.

3. **Iterated Coordinate Gaussian Stein Lowering and Mixed-Energy Sobolev Majorant**
   (`integral_deriv_mul_normHermite_gaussianReal`, `norm_complexMehlerPartial_le_smoothedSobolev`):
   Differentiating `G_{r₀}` `p` times along `w` and sequentially along each auxiliary tuple
   `ι : Fin s → Fin mAux` lowers the Hermite indices with factor
   `√((j)_p ∏_i (β_i)_{#ι⁻¹(i)})`; Bessel's inequality and the multinomial falling-factorial
   identity bound `‖complexMehlerPartial Φ p s a b‖` uniformly on `‖a‖ ≤ r₀ < 1`, `‖b‖ ≤ 1`.

4. **Exact Derivatives of `smoothedSign1D` and `w`-Conditional Gaussian Square Completion**
   (`smoothedSign1DDeriv`, `hasDerivAt_smoothedSign1DDeriv`,
   `integral_smoothedSign1DDeriv_sq_le`):
   Evaluates `(d/dt)^m smoothedSign1D r t` (`m : ℕ`) and bounds
   `∫ w, (smoothedSign1DDeriv m r (√r * w + L))^2 dγ(w)` (`0 ≤ m ≤ 4`) uniformly over all `L ∈ ℝ`
   by exact 1D Gaussian square completion and closed-form rational envelopes.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section

/-! ## Multinomial Falling-Factorial Identity via `auxIndexCount` -/

lemma auxIndexCount_cons_eq {mAux s : ℕ} (i₀ : Fin mAux) (ι : Fin s → Fin mAux)
    (i : Fin mAux) :
    auxIndexCount (Fin.cons i₀ ι) i = auxIndexCount ι i + if i₀ = i then 1 else 0 := by
  unfold auxIndexCount
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : i₀ = i <;> simp [h, Nat.add_comm]

lemma sum_auxIndexCount {mAux : ℕ} :
    ∀ {s : ℕ} (ι : Fin s → Fin mAux), ∑ i : Fin mAux, auxIndexCount ι i = s
  | 0, _ => by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold auxIndexCount
      simp
  | s + 1, ι => by
      have hcons : ι = Fin.cons (ι 0) (Fin.tail ι) := (Fin.cons_self_tail ι).symm
      conv_lhs => rw [hcons]
      simp_rw [auxIndexCount_cons_eq]
      rw [Finset.sum_add_distrib, sum_auxIndexCount (Fin.tail ι)]
      simp

/-- **Multinomial Falling-Factorial Identity**:
`(|β|)_s = ∑_{ι : Fin s → Fin mAux} ∏_{i : Fin mAux} (β_i)_{#ι⁻¹(i)}`. -/
theorem descFactorial_sum_eq_sum_prod_auxIndexCount {mAux : ℕ} (β : Fin mAux → ℕ) :
    ∀ s : ℕ,
      (((∑ i : Fin mAux, β i).descFactorial s : ℕ) : ℝ) =
        ∑ ι : Fin s → Fin mAux,
          ∏ i : Fin mAux, (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)
  | 0 => by
      have huniv : (Finset.univ : Finset (Fin 0 → Fin mAux)) = {Fin.elim0} := by
        ext ι
        rw [Finset.mem_singleton]
        exact iff_of_true (Finset.mem_univ ι) (Subsingleton.elim ι Fin.elim0)
      rw [huniv, Finset.sum_singleton]
      have hcnt0 : ∀ i : Fin mAux, auxIndexCount (Fin.elim0 : Fin 0 → Fin mAux) i = 0 := by
        intro i; unfold auxIndexCount; simp
      simp_rw [hcnt0, Nat.descFactorial_zero, Nat.cast_one]
      simp
  | s + 1 => by
      let eqv : (Fin mAux × (Fin s → Fin mAux)) ≃ (Fin (s + 1) → Fin mAux) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun κ => (κ 0, Fin.tail κ)
          left_inv := fun ⟨i₀, ι⟩ => by simp
          right_inv := fun κ => Fin.cons_self_tail κ }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_comm]
      have hstep : ∀ ι : Fin s → Fin mAux,
          (∑ i₀ : Fin mAux,
            ∏ i : Fin mAux,
              (((β i).descFactorial (auxIndexCount (eqv (i₀, ι)) i) : ℕ) : ℝ)) =
          (((∑ i : Fin mAux, β i) - s : ℕ) : ℝ) *
            ∏ i : Fin mAux, (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ) := by
        intro ι
        dsimp [eqv]
        simp_rw [auxIndexCount_cons_eq]
        by_cases hall : ∀ i : Fin mAux, auxIndexCount ι i ≤ β i
        · have hs_le : s ≤ ∑ i : Fin mAux, β i := by
            rw [← sum_auxIndexCount ι]
            exact Finset.sum_le_sum fun i _ => hall i
          have hterm_i₀ : ∀ i₀ : Fin mAux,
              (∏ i : Fin mAux,
                (((β i).descFactorial (auxIndexCount ι i + if i₀ = i then 1 else 0) : ℕ) : ℝ)) =
              ((β i₀ - auxIndexCount ι i₀ : ℕ) : ℝ) *
                ∏ i : Fin mAux, (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ) := by
            intro i₀
            rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin mAux))
              (fun i => (((β i).descFactorial (auxIndexCount ι i + if i₀ = i then 1 else 0) : ℕ) : ℝ))
              (Finset.mem_univ i₀)]
            simp only [↓reduceIte, Nat.descFactorial_succ, Nat.cast_mul]
            have herase :
                (∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
                  (((β i).descFactorial (auxIndexCount ι i + if i₀ = i then 1 else 0) : ℕ) : ℝ)) =
                ∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
                  (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i₀ ≠ i := fun h => (Finset.mem_erase.mp hi).1 h.symm
              simp [hne]
            rw [herase, mul_assoc,
              Finset.mul_prod_erase (Finset.univ : Finset (Fin mAux))
                (fun i => (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ))
                (Finset.mem_univ i₀)]
          simp_rw [hterm_i₀, ← Finset.sum_mul]
          congr 1
          have hsum_s : (s : ℝ) = ((∑ i : Fin mAux, auxIndexCount ι i : ℕ) : ℝ) := by
            rw [sum_auxIndexCount ι]
          rw [Nat.cast_sub hs_le, hsum_s, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i₀ _ => Nat.cast_sub (R := ℝ) (hall i₀)
        · push Not at hall
          rcases hall with ⟨i₁, hi₁⟩
          have hprod0 :
              (∏ i : Fin mAux, (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₁) (by
              rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₁, Nat.cast_zero])
          rw [hprod0, mul_zero]
          refine Finset.sum_eq_zero fun i₀ _ => ?_
          refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
          have hlt' : β i₁ < auxIndexCount ι i₁ + if i₀ = i₁ then 1 else 0 := by
            split_ifs <;> omega
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt', Nat.cast_zero]
      simp_rw [hstep, ← Finset.mul_sum, ← descFactorial_sum_eq_sum_prod_auxIndexCount β s,
        Nat.descFactorial_succ, Nat.cast_mul]

/-! ## Primary-Smoothed Sign Profile and Exact Hermite Attenuation -/

private lemma realSign_pos_mul {s : ℝ} (hs : 0 < s) (y : ℝ) :
    realSign (s * y) = realSign y := by
  unfold realSign
  have hpos : (0 < s * y) ↔ (0 < y) := mul_pos_iff_of_pos_left hs
  have hneg : (s * y < 0) ↔ (y < 0) :=
    ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hs h⟩
  by_cases h1 : 0 < y
  · rw [ite_eq_left (hpos.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (mt hpos.mp h1), ite_eq_right h1]
    by_cases h2 : y < 0
    · rw [ite_eq_left (hneg.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (mt hneg.mp h2), ite_eq_right h2]

/-- 1D Gaussian-smoothed sign function
`F_r(t) = condHermiteProfile 0 (t / √(1 - r)) = 2 ∫_0^{t / √(1 - r)} φ(y) dy` (`0 < r < 1`). -/
def smoothedSign1D (r t : ℝ) : ℝ :=
  condHermiteProfile 0 (t / √(1 - r))

lemma continuous_smoothedSign1D {r : ℝ} (_hr : r < 1) :
    Continuous (smoothedSign1D r) := by
  unfold smoothedSign1D condHermiteProfile
  have hpdf : Continuous (gaussianPDFReal 0 1) := by
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]; fun_prop
  have hprim : Continuous (fun u : ℝ => ∫ w in (0 : ℝ)..u, gaussianPDFReal 0 1 w) :=
    intervalIntegral.continuous_primitive (fun a b => hpdf.intervalIntegrable a b) 0
  exact continuous_const.mul (hprim.comp (continuous_id.div_const _))

lemma smoothedSign1D_eq_integral {r : ℝ} (hr1 : r < 1) (t : ℝ) :
    smoothedSign1D r t =
      ∫ z : ℝ, realSign (√(1 - r) * z + t) ∂(gaussianReal 0 1) := by
  have hv : 0 < 1 - r := by linarith
  have hs : 0 < √(1 - r) := Real.sqrt_pos.mpr hv
  have hs_ne : √(1 - r) ≠ 0 := ne_of_gt hs
  unfold smoothedSign1D
  rw [← integral_realSign_add_mul_normHermite 0 (t / √(1 - r))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hn0 : normHermite 0 z = 1 := by simp [normHermite]
  rw [hn0, mul_one]
  have hlin : √(1 - r) * z + t = √(1 - r) * (z + t / √(1 - r)) := by
    field_simp [hs_ne]
  rw [hlin, realSign_pos_mul hs]

lemma abs_smoothedSign1D_le_one {r : ℝ} (hr1 : r < 1) (t : ℝ) :
    |smoothedSign1D r t| ≤ 1 := by
  rw [smoothedSign1D_eq_integral hr1 t, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun z : ℝ => realSign (√(1 - r) * z + t)) (gaussianReal 0 1) :=
    Integrable.of_bound
      (measurable_realSign.comp ((measurable_id.const_mul _).add_const t)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_realSign_le_one _)
  calc
    (∫ z : ℝ, ‖realSign (√(1 - r) * z + t)‖ ∂(gaussianReal 0 1))
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
          integral_mono hint.norm (integrable_const 1) fun z => by
            rw [Real.norm_eq_abs]; exact abs_realSign_le_one _
    _ = 1 := by simp

private lemma map_swap_bivarStdGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivarStdGaussian ρ).map Prod.swap = bivarStdGaussian ρ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by
    have hsq : |ρ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
    rw [sq_abs] at hsq
    linarith
  let u : E2 := !₂[1, 0]
  let v : E2 := !₂[ρ, √(1 - ρ ^ 2)]
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_two]
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt hρ2]
    have hsum : ρ ^ 2 + (1 - ρ ^ 2) = 1 := by ring
    rw [hsum, Real.sqrt_one]
  have huv : ⟪u, v⟫ = ρ := by
    rw [PiLp.inner_apply]
    simp [u, v, Fin.sum_univ_two]
  have hvu : ⟪v, u⟫ = ρ := by rw [real_inner_comm, huv]
  have hm1 := map_inner_pair_stdGaussian_eq_bivarStdGaussian u v hu hv
  have hm2 := map_inner_pair_stdGaussian_eq_bivarStdGaussian v u hv hu
  rw [huv] at hm1
  rw [hvu] at hm2
  have hcomp : (Prod.swap ∘ fun ω : E2 => (⟪u, ω⟫, ⟪v, ω⟫)) =
      fun ω : E2 => (⟪v, ω⟫, ⟪u, ω⟫) := rfl
  calc
    (bivarStdGaussian ρ).map Prod.swap
        = ((stdGaussian E2).map (fun ω : E2 => (⟪u, ω⟫, ⟪v, ω⟫))).map Prod.swap := by rw [hm1]
    _ = (stdGaussian E2).map (Prod.swap ∘ fun ω : E2 => (⟪u, ω⟫, ⟪v, ω⟫)) :=
          Measure.map_map measurable_swap (by fun_prop)
    _ = bivarStdGaussian ρ := by rw [hcomp, hm2]

lemma integral_smoothedSign1D_mul_normHermite {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (j : ℕ) (u : ℝ) :
    (∫ w : ℝ, smoothedSign1D r (√r * w + u) * normHermite j w ∂(gaussianReal 0 1)) =
      (√r) ^ j * condHermiteProfile j u := by
  let ρ : ℝ := √r
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg r
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr0
  have hρ_le : |ρ| ≤ 1 := by
    rw [abs_of_nonneg hρ_nn]
    exact (Real.sqrt_le_one).mpr (le_of_lt hr1)
  have hs_eq : √(1 - ρ ^ 2) = √(1 - r) := by rw [hρ_sq]
  simp_rw [smoothedSign1D_eq_integral hr1]
  -- Pull `normHermite j w` inside the `z` integral and combine via `integral_prod`
  have hinner : ∀ w : ℝ,
      (∫ z : ℝ, realSign (√(1 - r) * z + (ρ * w + u)) ∂(gaussianReal 0 1)) * normHermite j w =
        ∫ z : ℝ, realSign ((bivarShear ρ (w, z)).2 + u) * normHermite j w ∂(gaussianReal 0 1) := by
    intro w
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp [bivarShear]
    rw [hs_eq]
    have hlin : √(1 - r) * z + (ρ * w + u) = ρ * w + √(1 - r) * z + u := by ring
    rw [hlin]
  change (∫ w : ℝ, (∫ z : ℝ, realSign (√(1 - r) * z + (ρ * w + u)) ∂(gaussianReal 0 1)) *
      normHermite j w ∂(gaussianReal 0 1)) = _
  simp_rw [hinner]
  let K : ℝ × ℝ → ℝ := fun q => realSign (q.2 + u) * normHermite j q.1
  have hK_meas : Measurable K :=
    (measurable_realSign.comp (measurable_snd.add_const u)).mul
      ((measurable_normHermite j).comp measurable_fst)
  have hK_shear_int :
      Integrable (fun p : ℝ × ℝ => K (bivarShear ρ p))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hdom : Integrable
        (fun p : ℝ × ℝ => |normHermite j p.1|)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      refine integrable_prod_iff
        ((measurable_normHermite j).norm.comp measurable_fst).aestronglyMeasurable
        |>.mpr ⟨?_, ?_⟩
      · exact Filter.Eventually.of_forall fun x => integrable_const |normHermite j x|
      · have h1 :
            (fun x : ℝ => ∫ y : ℝ, ‖((fun a => ‖normHermite j a‖) ∘ Prod.fst) (x, y)‖
              ∂(gaussianReal 0 1)) =
            fun x : ℝ => ‖normHermite j x‖ := by
          ext x; simp
        rw [h1]
        exact ((memLp_normHermite j).integrable one_le_two).norm
    refine hdom.mono' (hK_meas.comp (measurable_bivarShear ρ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    dsimp [K, bivarShear]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_realSign_le_one _)
  change (∫ w : ℝ, ∫ z : ℝ, K (bivarShear ρ (w, z)) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)) = _
  rw [← integral_prod _ hK_shear_int,
    ← integral_map (measurable_bivarShear ρ).aemeasurable hK_meas.aestronglyMeasurable]
  change (∫ q, K q ∂(bivarStdGaussian ρ)) = _
  -- Use `Prod.swap` symmetry of `bivarStdGaussian ρ`!
  let Kswap : ℝ × ℝ → ℝ := fun q => realSign (q.1 + u) * normHermite j q.2
  have hKswap_meas : Measurable Kswap :=
    (measurable_realSign.comp (measurable_fst.add_const u)).mul
      ((measurable_normHermite j).comp measurable_snd)
  have hswap_eq :
      (∫ q, K q ∂(bivarStdGaussian ρ)) = ∫ q, Kswap q ∂(bivarStdGaussian ρ) := by
    conv_rhs => rw [← map_swap_bivarStdGaussian hρ_le]
    rw [integral_map measurable_swap.aemeasurable hKswap_meas.aestronglyMeasurable]
    rfl
  rw [hswap_eq]
  unfold bivarStdGaussian
  rw [integral_map (measurable_bivarShear ρ).aemeasurable hKswap_meas.aestronglyMeasurable]
  have hKswap_shear_int :
      Integrable (fun p : ℝ × ℝ => Kswap (bivarShear ρ p))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    -- `|Kswap (bivarShear ρ p)| ≤ |(normHermite j) (ρ p.1 + s p.2)|`, polynomial in `(p.1, p.2)`!
    -- Even simpler: under `map Prod.swap`, `bivarStdGaussian ρ` is fixed and `K = Kswap ∘ Prod.swap`,
    -- so `Integrable K (bivarStdGaussian ρ)` gives `Integrable Kswap (bivarStdGaussian ρ)` immediately!
    have hK_biv : Integrable K ((gaussianReal 0 1).prod (gaussianReal 0 1) |>.map (bivarShear ρ)) :=
      (integrable_map_measure hK_meas.aestronglyMeasurable (measurable_bivarShear ρ).aemeasurable).mpr
        hK_shear_int
    have hKswap_biv : Integrable Kswap (bivarStdGaussian ρ) := by
      rw [← map_swap_bivarStdGaussian hρ_le]
      exact (integrable_map_measure hKswap_meas.aestronglyMeasurable
        measurable_swap.aemeasurable).mpr hK_biv
    exact (integrable_map_measure hKswap_meas.aestronglyMeasurable
      (measurable_bivarShear ρ).aemeasurable).mp hKswap_biv
  rw [integral_prod _ hKswap_shear_int]
  have hshear_j : ∀ w' : ℝ,
      (∫ z₂ : ℝ, Kswap (bivarShear ρ (w', z₂)) ∂(gaussianReal 0 1)) =
        (ρ ^ j) * (realSign (w' + u) * normHermite j w') := by
    intro w'
    dsimp [Kswap, bivarShear]
    rw [integral_const_mul]
    have hnh : (fun z₂ : ℝ => normHermite j (ρ * w' + √(1 - ρ ^ 2) * z₂)) =
        fun z₂ : ℝ => (1 / √(j.factorial : ℝ)) *
          (realHermite j).eval (ρ * w' + √(1 - ρ ^ 2) * z₂) := by
      ext z₂; unfold normHermite; ring
    rw [hnh, integral_const_mul, integral_realHermite_shear hρ_le j w']
    unfold normHermite
    ring
  simp_rw [hshear_j]
  rw [integral_const_mul, integral_realSign_add_mul_normHermite j u]

/-- Primary-smoothed `(1 + mAux)`-stream sign profile
`G_r(w, x) = smoothedSign1D r (√r * w + Φ x)` for `0 < r < 1`. -/
def smoothedShiftedSign {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ) (r : ℝ)
    (ω : ℝ × (Fin mAux → ℝ)) : ℝ :=
  smoothedSign1D r (√r * ω.1 + Φ ω.2)

lemma measurable_smoothedShiftedSign {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) {r : ℝ} (hr1 : r < 1) :
    Measurable (smoothedShiftedSign Φ r) :=
  (continuous_smoothedSign1D hr1).measurable.comp
    ((measurable_fst.const_mul (√r)).add (hΦ.comp measurable_snd))

lemma abs_smoothedShiftedSign_le_one {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    {r : ℝ} (hr1 : r < 1) (ω : ℝ × (Fin mAux → ℝ)) :
    |smoothedShiftedSign Φ r ω| ≤ 1 :=
  abs_smoothedSign1D_le_one hr1 _

/-- **Exact Tensor-Hermite Coefficient Attenuation under Primary Smoothing**:
`∫ ω, smoothedShiftedSign Φ r ω * tensorHermite (j, β) ω dμ = (√r)^j * hermiteSignCoeff Φ (j, β)`. -/
theorem integral_smoothedShiftedSign_tensorHermite {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (jb : ℕ × (Fin mAux → ℕ)) :
    (∫ ω, smoothedShiftedSign Φ r ω * tensorHermite jb ω ∂(multiStreamStdGaussian mAux)) =
      (√r) ^ jb.1 * hermiteSignCoeff Φ jb := by
  have hmem_G : MemLp (smoothedShiftedSign Φ r) 2 (multiStreamStdGaussian mAux) :=
    MemLp.of_bound (measurable_smoothedShiftedSign hΦ hr1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_smoothedShiftedSign_le_one Φ hr1 ω)
  have hint : Integrable
      (fun ω : ℝ × (Fin mAux → ℝ) => smoothedShiftedSign Φ r ω * tensorHermite jb ω)
      ((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux)) := by
    change Integrable _ (multiStreamStdGaussian mAux)
    exact hmem_G.integrable_mul (memLp_tensorHermite jb)
  change (∫ ω, smoothedShiftedSign Φ r ω * tensorHermite jb ω
      ∂((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux))) = _
  rw [integral_prod_symm _ hint]
  have hinner : ∀ x : Fin mAux → ℝ,
      (∫ w : ℝ, smoothedShiftedSign Φ r (w, x) * tensorHermite jb (w, x) ∂(gaussianReal 0 1)) =
        (√r) ^ jb.1 * (condHermiteProfile jb.1 (Φ x) * auxHermiteProd jb.2 x) := by
    intro x
    have hfac :
        (fun w : ℝ => smoothedShiftedSign Φ r (w, x) * tensorHermite jb (w, x)) =
        fun w : ℝ => (smoothedSign1D r (√r * w + Φ x) * normHermite jb.1 w) *
          auxHermiteProd jb.2 x := by
      ext w
      dsimp [smoothedShiftedSign, tensorHermite, auxHermiteProd]
      ring
    rw [hfac, integral_mul_const, integral_smoothedSign1D_mul_normHermite hr0 hr1 jb.1 (Φ x),
      mul_assoc]
  simp_rw [hinner]
  rw [integral_const_mul, ← hermiteSignCoeff_eq_aux_integral hΦ jb.1 jb.2]


/-! ## 1D & Multi-Coordinate Gaussian Stein Lowering and Mixed-Energy Sobolev Majorant -/

private lemma hasDerivAt_gaussianPDFReal_mul_realHermite_local (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => gaussianPDFReal 0 1 y * (realHermite k).eval y)
      (-(gaussianPDFReal 0 1 x * (realHermite (k + 1)).eval x)) x := by
  have hquad : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1
    ring
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (gaussianPDFReal 0 1 x * (-x)) x := by
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]
    convert (hquad.exp.const_mul (√(2 * π))⁻¹) using 1
    dsimp [gaussianPDFReal]; ring
  convert hpdf.mul ((realHermite k).hasDerivAt x) using 1
  rw [realHermite_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private lemma tendsto_gaussianPDFReal_mul_eval_atTop_local (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) atTop (nhds 0) := by
  have hterm : ∀ m : ℕ, Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * x ^ m) atTop (nhds 0) := by
    intro m
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
        simpa [sq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0) h1)
    refine squeeze_zero_norm (fun x => ?_)
      ((hexp.const_mul ((√(2 * π))⁻¹ * ((m.factorial : ℝ) * Real.exp 1))).trans (by simp))
    rw [Real.norm_eq_abs]
    dsimp [gaussianPDFReal]
    simp only [mul_one, sub_zero]
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) (m + 1)
    have hsingle : |x| ^ m / (m.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1), |x| ^ j / (j.factorial : ℝ) :=
      Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg (abs_nonneg x) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpow : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| :=
      ((div_le_iff₀ hfac).mp (hsingle.trans hsum)).trans_eq (mul_comm _ _)
    have hquad : |x| - x ^ 2 / 2 ≤ 1 - (1 / 4 : ℝ) * x ^ 2 := by
      have hsq : 0 ≤ (|x| / 2 - 1) ^ 2 := sq_nonneg (|x| / 2 - 1)
      have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
      linarith
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc
      (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| ^ m
          ≤ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * ((m.factorial : ℝ) * Real.exp |x|) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (√(2 * π))⁻¹ * (m.factorial : ℝ) * Real.exp (|x| - x ^ 2 / 2) := by
            have he : Real.exp (-x ^ 2 / 2) * Real.exp |x| = Real.exp (|x| - x ^ 2 / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * ((m.factorial : ℝ) * Real.exp |x|)
                  = (√(2 * π))⁻¹ * (m.factorial : ℝ) * (Real.exp (-x ^ 2 / 2) * Real.exp |x|) := by
                    ring
              _ = (√(2 * π))⁻¹ * (m.factorial : ℝ) * Real.exp (|x| - x ^ 2 / 2) := by rw [he]
      _ ≤ (√(2 * π))⁻¹ * (m.factorial : ℝ) * Real.exp (1 - (1 / 4 : ℝ) * x ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
      _ = ((√(2 * π))⁻¹ * ((m.factorial : ℝ) * Real.exp 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            have h1 : 1 - (1 / 4 : ℝ) * x ^ 2 = 1 + (-(1 / 4 : ℝ) * x ^ 2) := by ring
            rw [h1, Real.exp_add]; ring
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) =
      fun x : ℝ => ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * (gaussianPDFReal 0 1 x * x ^ m) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [heq]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun m _ =>
    (hterm m).const_mul (P.coeff m)

private lemma tendsto_gaussianPDFReal_mul_eval_atBot_local (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) atBot (nhds 0) := by
  let Q : Polynomial ℝ := P.comp (-Polynomial.X)
  have hcomp : (fun x : ℝ => gaussianPDFReal 0 1 x * P.eval x) =
      (fun y : ℝ => gaussianPDFReal 0 1 y * Q.eval y) ∘ Neg.neg := by
    ext x; dsimp [Q, gaussianPDFReal]; simp [Polynomial.eval_comp]
  rw [hcomp]
  exact (tendsto_gaussianPDFReal_mul_eval_atTop_local Q).comp Filter.tendsto_neg_atBot_atTop

/-- **1D Gaussian Stein Hermite Lowering Identity**:
For any bounded differentiable `f : ℝ → ℝ` with bounded measurable derivative `f'`,
`∫ t, f'(t) ψ_k(t) dγ(t) = √(k + 1) ∫ t, f(t) ψ_{k + 1}(t) dγ(t)`. -/
theorem integral_deriv_mul_normHermite_gaussianReal {f f' : ℝ → ℝ}
    (hf_deriv : ∀ t, HasDerivAt f (f' t) t) (hf'_meas : Measurable f')
    {M : ℝ} (hf_bd : ∀ t, |f t| ≤ M) (hf'_bd : ∀ t, |f' t| ≤ M) (k : ℕ) :
    (∫ t : ℝ, f' t * normHermite k t ∂(gaussianReal 0 1)) =
      √((k + 1 : ℕ) : ℝ) * ∫ t : ℝ, f t * normHermite (k + 1) t ∂(gaussianReal 0 1) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hf_bd 0)
  have hf_cont : Continuous f :=
    Differentiable.continuous fun t => (hf_deriv t).differentiableAt
  let g : ℝ → ℝ := fun t => f t * (gaussianPDFReal 0 1 t * (realHermite k).eval t)
  let g₁ : ℝ → ℝ := fun t => f' t * (gaussianPDFReal 0 1 t * (realHermite k).eval t)
  let g₂ : ℝ → ℝ := fun t => f t * (gaussianPDFReal 0 1 t * (realHermite (k + 1)).eval t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g₁ t - g₂ t) t := by
    intro t
    convert (hf_deriv t).mul (hasDerivAt_gaussianPDFReal_mul_realHermite_local k t) using 1
    dsimp [g₁, g₂]
    ring
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
      ext y; simp [gaussianPDFReal]
    rw [heq]; fun_prop
  have hg₁_int : Integrable g₁ := by
    refine ((integrable_eval_mul_gaussianPDFReal (realHermite k)).norm.const_mul M).mono'
      (hf'_meas.mul (hpdf_cont.measurable.mul (realHermite k).continuous.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    dsimp [g₁]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf'_bd t) (abs_nonneg _)
  have hg₂_int : Integrable g₂ := by
    refine ((integrable_eval_mul_gaussianPDFReal (realHermite (k + 1))).norm.const_mul M).mono'
      (hf_cont.measurable.mul
        (hpdf_cont.measurable.mul (realHermite (k + 1)).continuous.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    dsimp [g₂]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bd t) (abs_nonneg _)
  have hg_top : Tendsto g atTop (nhds 0) := by
    refine squeeze_zero_norm (fun t => ?_)
      (((tendsto_gaussianPDFReal_mul_eval_atTop_local (realHermite k)).norm.const_mul M).trans
        (by simp))
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bd t) (abs_nonneg _)
  have hg_bot : Tendsto g atBot (nhds 0) := by
    refine squeeze_zero_norm (fun t => ?_)
      (((tendsto_gaussianPDFReal_mul_eval_atBot_local (realHermite k)).norm.const_mul M).trans
        (by simp))
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bd t) (abs_nonneg _)
  have hftc := integral_of_hasDerivAt_of_tendsto hg_deriv (hg₁_int.sub hg₂_int) hg_bot hg_top
  simp only [sub_zero] at hftc
  rw [integral_sub hg₁_int hg₂_int] at hftc
  have heq_raw : ∫ t : ℝ, g₁ t = ∫ t : ℝ, g₂ t := sub_eq_zero.mp hftc
  -- Convert `g₁` and `g₂` to `gaussianReal 0 1` integrals against `normHermite`
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have hl :
      (fun t : ℝ => gaussianPDFReal 0 1 t * (f' t * normHermite k t)) =
        fun t : ℝ => (1 / √(k.factorial : ℝ)) * g₁ t := by
    ext t; dsimp [g₁, normHermite]; ring
  have hr :
      (fun t : ℝ => gaussianPDFReal 0 1 t * (f t * normHermite (k + 1) t)) =
        fun t : ℝ => (1 / √((k + 1).factorial : ℝ)) * g₂ t := by
    ext t; dsimp [g₂, normHermite]; ring
  rw [hl, hr, integral_const_mul, integral_const_mul, heq_raw]
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [hfac, Real.sqrt_mul (le_of_lt hk1_pos)]
  have _ := hM
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hk_pos), ne_of_gt (Real.sqrt_pos.mpr hk1_pos)]

lemma integral_primaryDeriv_tensorHermite {mAux : ℕ}
    {G G' : ℝ × (Fin mAux → ℝ) → ℝ}
    (hG_meas : Measurable G) (hG'_meas : Measurable G')
    {M : ℝ} (hG_bd : ∀ ω, |G ω| ≤ M) (hG'_bd : ∀ ω, |G' ω| ≤ M)
    (hderiv : ∀ w x, HasDerivAt (fun t : ℝ => G (t, x)) (G' (w, x)) w)
    (k : ℕ) (β : Fin mAux → ℕ) :
    (∫ ω, G' ω * tensorHermite (k, β) ω ∂(multiStreamStdGaussian mAux)) =
      √((k + 1 : ℕ) : ℝ) *
        ∫ ω, G ω * tensorHermite (k + 1, β) ω ∂(multiStreamStdGaussian mAux) := by
  have hG_mem : MemLp G 2 (multiStreamStdGaussian mAux) :=
    MemLp.of_bound hG_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hG_bd ω)
  have hG'_mem : MemLp G' 2 (multiStreamStdGaussian mAux) :=
    MemLp.of_bound hG'_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hG'_bd ω)
  have hint' : Integrable
      (fun ω : ℝ × (Fin mAux → ℝ) => G' ω * tensorHermite (k, β) ω)
      ((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux)) := by
    change Integrable _ (multiStreamStdGaussian mAux)
    exact hG'_mem.integrable_mul (memLp_tensorHermite (k, β))
  have hint : Integrable
      (fun ω : ℝ × (Fin mAux → ℝ) => G ω * tensorHermite (k + 1, β) ω)
      ((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux)) := by
    change Integrable _ (multiStreamStdGaussian mAux)
    exact hG_mem.integrable_mul (memLp_tensorHermite (k + 1, β))
  change (∫ ω, G' ω * tensorHermite (k, β) ω
      ∂((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux))) =
    √((k + 1 : ℕ) : ℝ) * ∫ ω, G ω * tensorHermite (k + 1, β) ω
      ∂((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian mAux))
  rw [integral_prod_symm _ hint', integral_prod_symm _ hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hfl : (fun w : ℝ => G' (w, x) * tensorHermite (k, β) (w, x)) =
      fun w : ℝ => (G' (w, x) * normHermite k w) * auxHermiteProd β x := by
    ext w; dsimp [tensorHermite, auxHermiteProd]; ring
  have hfr : (fun w : ℝ => G (w, x) * tensorHermite (k + 1, β) (w, x)) =
      fun w : ℝ => (G (w, x) * normHermite (k + 1) w) * auxHermiteProd β x := by
    ext w; dsimp [tensorHermite, auxHermiteProd]; ring
  rw [hfl, hfr, integral_mul_const, integral_mul_const,
    integral_deriv_mul_normHermite_gaussianReal
      (fun w => hderiv w x)
      (hG'_meas.comp (measurable_id.prodMk measurable_const))
      (fun w => hG_bd (w, x))
      (fun w => hG'_bd (w, x)) k,
    mul_assoc]

lemma integral_auxCoordDeriv_tensorHermite {mAux : ℕ}
    {G G' : ℝ × (Fin mAux → ℝ) → ℝ}
    (hG_meas : Measurable G) (hG'_meas : Measurable G')
    {M : ℝ} (hG_bd : ∀ ω, |G ω| ≤ M) (hG'_bd : ∀ ω, |G' ω| ≤ M)
    (i₀ : Fin mAux)
    (hderiv : ∀ w x, HasDerivAt (fun t : ℝ => G (w, Function.update x i₀ t)) (G' (w, x)) (x i₀))
    (j : ℕ) (γ : Fin mAux → ℕ) :
    (∫ ω, G' ω * tensorHermite (j, γ) ω ∂(multiStreamStdGaussian mAux)) =
      √((γ i₀ + 1 : ℕ) : ℝ) *
        ∫ ω, G ω * tensorHermite (j, Function.update γ i₀ (γ i₀ + 1)) ω
          ∂(multiStreamStdGaussian mAux) := by
  rcases mAux with _ | n
  · exact Fin.elim0 i₀
  · have hG_mem : MemLp G 2 (multiStreamStdGaussian (n + 1)) :=
      MemLp.of_bound hG_meas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hG_bd ω)
    have hG'_mem : MemLp G' 2 (multiStreamStdGaussian (n + 1)) :=
      MemLp.of_bound hG'_meas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hG'_bd ω)
    let γ₁ : Fin (n + 1) → ℕ := Function.update γ i₀ (γ i₀ + 1)
    have hint' : Integrable
        (fun ω : ℝ × (Fin (n + 1) → ℝ) => G' ω * tensorHermite (j, γ) ω)
        ((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian (n + 1))) := by
      change Integrable _ (multiStreamStdGaussian (n + 1))
      exact hG'_mem.integrable_mul (memLp_tensorHermite (j, γ))
    have hint : Integrable
        (fun ω : ℝ × (Fin (n + 1) → ℝ) => G ω * tensorHermite (j, γ₁) ω)
        ((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian (n + 1))) := by
      change Integrable _ (multiStreamStdGaussian (n + 1))
      exact hG_mem.integrable_mul (memLp_tensorHermite (j, γ₁))
    change (∫ ω, G' ω * tensorHermite (j, γ) ω
        ∂((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian (n + 1)))) =
      √((γ i₀ + 1 : ℕ) : ℝ) * ∫ ω, G ω * tensorHermite (j, γ₁) ω
        ∂((gaussianReal 0 (1 : ℝ≥0)).prod (auxStdGaussian (n + 1)))
    rw [integral_prod _ hint', integral_prod _ hint, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 (1 : ℝ≥0)) i₀
    let μTail : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ≥0)
    -- Rewrite both inner `auxStdGaussian (n + 1)` integrals via `e`
    let HL : ℝ × (Fin n → ℝ) → ℝ := fun p =>
      G' (w, e.symm p) * tensorHermite (j, γ) (w, e.symm p)
    let HR : ℝ × (Fin n → ℝ) → ℝ := fun p =>
      G (w, e.symm p) * tensorHermite (j, γ₁) (w, e.symm p)
    have hl_e :
        (∫ x, G' (w, x) * tensorHermite (j, γ) (w, x) ∂(auxStdGaussian (n + 1))) =
          ∫ p, HL p ∂((gaussianReal 0 (1 : ℝ≥0)).prod μTail) := by
      unfold auxStdGaussian
      rw [← hmp.integral_comp e.measurableEmbedding HL]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [HL]; rw [e.symm_apply_apply]
    have hr_e :
        (∫ x, G (w, x) * tensorHermite (j, γ₁) (w, x) ∂(auxStdGaussian (n + 1))) =
          ∫ p, HR p ∂((gaussianReal 0 (1 : ℝ≥0)).prod μTail) := by
      unfold auxStdGaussian
      rw [← hmp.integral_comp e.measurableEmbedding HR]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [HR]; rw [e.symm_apply_apply]
    have hHL_int : Integrable HL ((gaussianReal 0 (1 : ℝ≥0)).prod μTail) := by
      have hx : Integrable
          (fun x : Fin (n + 1) → ℝ => G' (w, x) * tensorHermite (j, γ) (w, x))
          (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 (1 : ℝ≥0)) := by
        have h1 : MemLp (fun x => G' (w, x)) 2 (auxStdGaussian (n + 1)) :=
          MemLp.of_bound (hG'_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hG'_bd (w, x))
        have h2 : MemLp (fun x => tensorHermite (j, γ) (w, x)) 2 (auxStdGaussian (n + 1)) := by
          have heq : (fun x => tensorHermite (j, γ) (w, x)) =
              fun x => normHermite j w * auxHermiteProd γ x := by
            ext x; dsimp [tensorHermite, auxHermiteProd]
          rw [heq]
          exact (memLp_auxHermiteProd γ).const_mul (normHermite j w)
        exact h1.integrable_mul h2
      have hx_congr : Integrable (fun x => HL (e x))
          (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 (1 : ℝ≥0)) := by
        refine hx.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp [HL]; rw [e.symm_apply_apply]
      exact (hmp.integrable_comp_emb e.measurableEmbedding (g := HL)).mp hx_congr
    have hHR_int : Integrable HR ((gaussianReal 0 (1 : ℝ≥0)).prod μTail) := by
      have hx : Integrable
          (fun x : Fin (n + 1) → ℝ => G (w, x) * tensorHermite (j, γ₁) (w, x))
          (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 (1 : ℝ≥0)) := by
        have h1 : MemLp (fun x => G (w, x)) 2 (auxStdGaussian (n + 1)) :=
          MemLp.of_bound (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hG_bd (w, x))
        have h2 : MemLp (fun x => tensorHermite (j, γ₁) (w, x)) 2 (auxStdGaussian (n + 1)) := by
          have heq : (fun x => tensorHermite (j, γ₁) (w, x)) =
              fun x => normHermite j w * auxHermiteProd γ₁ x := by
            ext x; dsimp [tensorHermite, auxHermiteProd]
          rw [heq]
          exact (memLp_auxHermiteProd γ₁).const_mul (normHermite j w)
        exact h1.integrable_mul h2
      have hx_congr : Integrable (fun x => HR (e x))
          (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 (1 : ℝ≥0)) := by
        refine hx.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp [HR]; rw [e.symm_apply_apply]
      exact (hmp.integrable_comp_emb e.measurableEmbedding (g := HR)).mp hx_congr
    rw [hl_e, hr_e, integral_prod_symm _ hHL_int, integral_prod_symm _ hHR_int,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    -- Check `e.symm (t, y) = i₀.insertNth t y = Function.update (e.symm (0, y)) i₀ t`!
    let x₀ : Fin (n + 1) → ℝ := fun i => e.symm (0, y) i
    have he_symm : ∀ s : ℝ, (e.symm (s, y) : Fin (n + 1) → ℝ) = i₀.insertNth s y := fun _ => rfl
    have hupdate : ∀ t : ℝ, (e.symm (t, y) : Fin (n + 1) → ℝ) = Function.update x₀ i₀ t := by
      intro t
      ext i
      rw [he_symm t]
      by_cases hi : i = i₀
      · subst hi
        simp [Function.update_self]
      · rcases Fin.exists_succAbove_eq hi with ⟨l, rfl⟩
        rw [Function.update_of_ne (i₀.succAbove_ne l)]
        dsimp [x₀]
        rw [he_symm 0]
        simp
    have hx₀_at : ∀ t : ℝ, (Function.update x₀ i₀ t) i₀ = t :=
      fun t => Function.update_self i₀ t x₀
    let restProd : ℝ := normHermite j w * ∏ l : Fin n, normHermite (γ (i₀.succAbove l)) (y l)
    have hHL_fac : ∀ t : ℝ,
        HL (t, y) = (G' (w, Function.update x₀ i₀ t) * normHermite (γ i₀) t) * restProd := by
      intro t
      dsimp [HL, tensorHermite, restProd]
      rw [hupdate t, Fin.prod_univ_succAbove _ i₀, hx₀_at t]
      have htail_eq :
          (∏ l : Fin n, normHermite (γ (i₀.succAbove l)) (Function.update x₀ i₀ t (i₀.succAbove l))) =
            ∏ l : Fin n, normHermite (γ (i₀.succAbove l)) (y l) := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [Function.update_of_ne (i₀.succAbove_ne l)]
        dsimp [x₀]
        rw [he_symm 0]
        simp
      rw [htail_eq]
      ring
    have hHR_fac : ∀ t : ℝ,
        HR (t, y) = (G (w, Function.update x₀ i₀ t) * normHermite (γ i₀ + 1) t) * restProd := by
      intro t
      dsimp [HR, tensorHermite, restProd, γ₁]
      rw [hupdate t, Fin.prod_univ_succAbove _ i₀, hx₀_at t, Function.update_self]
      have htail_eq :
          (∏ l : Fin n,
            normHermite (Function.update γ i₀ (γ i₀ + 1) (i₀.succAbove l))
              (Function.update x₀ i₀ t (i₀.succAbove l))) =
            ∏ l : Fin n, normHermite (γ (i₀.succAbove l)) (y l) := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [Function.update_of_ne (i₀.succAbove_ne l), Function.update_of_ne (i₀.succAbove_ne l)]
        dsimp [x₀]
        rw [he_symm 0]
        simp
      rw [htail_eq]
      ring
    simp_rw [hHL_fac, hHR_fac]
    rw [integral_mul_const, integral_mul_const]
    have h1d := integral_deriv_mul_normHermite_gaussianReal
      (f := fun t : ℝ => G (w, Function.update x₀ i₀ t))
      (f' := fun t : ℝ => G' (w, Function.update x₀ i₀ t))
      (fun t => by
        have hd := hderiv w (Function.update x₀ i₀ t)
        rw [hx₀_at t] at hd
        simpa [Function.update_idem] using hd)
      (by
        have hupd_meas : Measurable (fun t : ℝ => (w, Function.update x₀ i₀ t)) :=
          measurable_const.prodMk (Measurable.of_eval fun i => by
            by_cases h : i = i₀
            · subst h; simp only [Function.update_self]; fun_prop
            · simp [Function.update_of_ne h])
        exact hG'_meas.comp hupd_meas)
      (fun t => hG_bd (w, Function.update x₀ i₀ t))
      (fun t => hG'_bd (w, Function.update x₀ i₀ t))
      (γ i₀)
    rw [h1d, mul_assoc]

/-- Witness that `F` is obtained from `G` by `p` bounded measurable primary-coordinate (`w`)
differentiations. -/
inductive HasPrimaryDerivChain {mAux : ℕ} (M : ℝ) :
    ℕ → (ℝ × (Fin mAux → ℝ) → ℝ) → (ℝ × (Fin mAux → ℝ) → ℝ) → Prop
  | zero {G : ℝ × (Fin mAux → ℝ) → ℝ}
      (hmeas : Measurable G) (hbd : ∀ ω, |G ω| ≤ M) :
      HasPrimaryDerivChain M 0 G G
  | succ {p : ℕ} {G G₁ F : ℝ × (Fin mAux → ℝ) → ℝ}
      (hmeas : Measurable G) (hbd : ∀ ω, |G ω| ≤ M)
      (hmeas₁ : Measurable G₁) (hbd₁ : ∀ ω, |G₁ ω| ≤ M)
      (hderiv : ∀ w x, HasDerivAt (fun t : ℝ => G (t, x)) (G₁ (w, x)) w)
      (hrest : HasPrimaryDerivChain M p G₁ F) :
      HasPrimaryDerivChain M (p + 1) G F

/-- Witness that `F` is obtained from `G` by differentiating sequentially along the auxiliary
coordinate tuple `ι : Fin s → Fin mAux` with uniform bound `M`. -/
inductive HasAuxDerivChain {mAux : ℕ} (M : ℝ) :
    ∀ {s : ℕ}, (ℝ × (Fin mAux → ℝ) → ℝ) → (Fin s → Fin mAux) →
      (ℝ × (Fin mAux → ℝ) → ℝ) → Prop
  | nil {G : ℝ × (Fin mAux → ℝ) → ℝ}
      (hmeas : Measurable G) (hbd : ∀ ω, |G ω| ≤ M) :
      HasAuxDerivChain M G Fin.elim0 G
  | cons {s : ℕ} {G G₁ F : ℝ × (Fin mAux → ℝ) → ℝ}
      (i₀ : Fin mAux) (ι : Fin s → Fin mAux)
      (hmeas : Measurable G) (hbd : ∀ ω, |G ω| ≤ M)
      (hmeas₁ : Measurable G₁) (hbd₁ : ∀ ω, |G₁ ω| ≤ M)
      (hderiv : ∀ w x, HasDerivAt (fun t : ℝ => G (w, Function.update x i₀ t)) (G₁ (w, x)) (x i₀))
      (hrest : HasAuxDerivChain M G₁ ι F) :
      HasAuxDerivChain M G (Fin.cons i₀ ι) F

lemma HasAuxDerivChain.end_measurable_and_bound {mAux s : ℕ} {M : ℝ}
    {G F : ℝ × (Fin mAux → ℝ) → ℝ} {ι : Fin s → Fin mAux}
    (h : HasAuxDerivChain M G ι F) :
    Measurable F ∧ ∀ ω, |F ω| ≤ M := by
  induction h with
  | nil hmeas hbd => exact ⟨hmeas, hbd⟩
  | cons _ _ _ _ _ _ _ _ ih => exact ih

lemma HasPrimaryDerivChain.integral_sq_eq {mAux p : ℕ} {M : ℝ}
    {G F : ℝ × (Fin mAux → ℝ) → ℝ} (h : HasPrimaryDerivChain M p G F)
    {j : ℕ} (hpj : p ≤ j) (β : Fin mAux → ℕ) :
    (∫ ω, F ω * tensorHermite (j - p, β) ω ∂(multiStreamStdGaussian mAux)) ^ 2 =
      ((j.descFactorial p : ℕ) : ℝ) *
        (∫ ω, G ω * tensorHermite (j, β) ω ∂(multiStreamStdGaussian mAux)) ^ 2 := by
  induction h generalizing j with
  | zero _ _ =>
      simp
  | @succ p G G₁ F hmeas hbd hmeas₁ hbd₁ hderiv _ ih =>
      have hp1 : p ≤ j - 1 := by omega
      have hsub : j - (p + 1) = (j - 1) - p := by omega
      rw [hsub, ih hp1]
      have hj_eq : (j - 1) + 1 = j := by omega
      have hstep := integral_primaryDeriv_tensorHermite hmeas hmeas₁ hbd hbd₁ hderiv (j - 1) β
      rw [hj_eq] at hstep
      rw [hstep, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc]
      congr 1
      have hdesc : j.descFactorial (p + 1) = (j - 1).descFactorial p * j := by
        -- `j * (j - 1) * ... * (j - p) = j.descFactorial (p + 1)`!
        -- Wait: `Nat.descFactorial_succ` expands at the bottom `(j - p) * j.descFactorial p`,
        -- while `(k + 1).descFactorial (p + 1) = (k + 1) * k.descFactorial p` (`Nat.succ_descFactorial_succ`)!
        rcases j with _ | k
        · omega
        · simp only [Nat.add_sub_cancel]
          rw [Nat.succ_descFactorial_succ, mul_comm]
      rw [hdesc, Nat.cast_mul]

lemma HasAuxDerivChain.integral_sq_eq {mAux s : ℕ} {M : ℝ}
    {G F : ℝ × (Fin mAux → ℝ) → ℝ} {ι : Fin s → Fin mAux}
    (h : HasAuxDerivChain M G ι F)
    (k : ℕ) {β : Fin mAux → ℕ} (hβ : ∀ i : Fin mAux, auxIndexCount ι i ≤ β i) :
    (∫ ω, F ω * tensorHermite (k, fun i => β i - auxIndexCount ι i) ω
        ∂(multiStreamStdGaussian mAux)) ^ 2 =
      (∏ i : Fin mAux, (((β i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
        (∫ ω, G ω * tensorHermite (k, β) ω ∂(multiStreamStdGaussian mAux)) ^ 2 := by
  induction h generalizing β with
  | nil _ _ =>
      have hcnt0 : ∀ i : Fin mAux, auxIndexCount (Fin.elim0 : Fin 0 → Fin mAux) i = 0 := by
        intro i; unfold auxIndexCount; simp
      simp_rw [hcnt0, Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, Finset.prod_const_one,
        one_mul]
  | @cons s G G₁ F i₀ ι hmeas hbd hmeas₁ hbd₁ hderiv _ ih =>
      let β₁ : Fin mAux → ℕ := Function.update β i₀ (β i₀ - 1)
      have hβ_i₀ : 1 ≤ β i₀ := by
        have hle := hβ i₀
        rw [auxIndexCount_cons_eq, ite_eq_left rfl] at hle
        omega
      have hβ₁ : ∀ i : Fin mAux, auxIndexCount ι i ≤ β₁ i := by
        intro i
        have hle := hβ i
        rw [auxIndexCount_cons_eq] at hle
        dsimp [β₁]
        by_cases h : i = i₀
        · subst h
          rw [Function.update_self]
          rw [ite_eq_left rfl] at hle
          omega
        · rw [Function.update_of_ne h]
          have hne : i₀ ≠ i := fun h0 => h h0.symm
          rw [ite_eq_right hne] at hle
          omega
      have hsub_eq :
          (fun i : Fin mAux => β i - auxIndexCount (Fin.cons i₀ ι) i) =
            fun i : Fin mAux => β₁ i - auxIndexCount ι i := by
        ext i
        rw [auxIndexCount_cons_eq]
        dsimp [β₁]
        by_cases h : i = i₀
        · subst h
          rw [Function.update_self, ite_eq_left rfl]
          omega
        · rw [Function.update_of_ne h]
          have hne : i₀ ≠ i := fun h0 => h h0.symm
          rw [ite_eq_right hne, Nat.add_zero]
      rw [hsub_eq, ih hβ₁]
      have hupd_back : Function.update β₁ i₀ (β₁ i₀ + 1) = β := by
        ext i
        dsimp [β₁]
        by_cases h : i = i₀
        · subst h; rw [Function.update_self, Function.update_self]; omega
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have hstep := integral_auxCoordDeriv_tensorHermite hmeas hmeas₁ hbd hbd₁ i₀ hderiv k β₁
      rw [hupd_back] at hstep
      have hβ₁_at : β₁ i₀ + 1 = β i₀ := by
        dsimp [β₁]; rw [Function.update_self]; omega
      rw [hβ₁_at] at hstep
      rw [hstep, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc]
      congr 1
      -- Match `(∏ i, (β₁ i).descFactorial (auxIndexCount ι i)) * (β i₀)` with `∏ i, (β i).descFactorial (auxIndexCount (Fin.cons i₀ ι) i)`!
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin mAux))
        (fun i => (((β₁ i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ))
        (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ : Finset (Fin mAux))
          (fun i => (((β i).descFactorial (auxIndexCount (Fin.cons i₀ ι) i) : ℕ) : ℝ))
          (Finset.mem_univ i₀)]
      have herase :
          (∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
            (((β₁ i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) =
          ∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
            (((β i).descFactorial (auxIndexCount (Fin.cons i₀ ι) i) : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hne' : i₀ ≠ i := fun h0 => hne h0.symm
        dsimp [β₁]
        rw [Function.update_of_ne hne, auxIndexCount_cons_eq, ite_eq_right hne', Nat.add_zero]
      rw [herase]
      have hat :
          (((β₁ i₀).descFactorial (auxIndexCount ι i₀) : ℕ) : ℝ) * ((β i₀ : ℕ) : ℝ) =
            (((β i₀).descFactorial (auxIndexCount (Fin.cons i₀ ι) i₀) : ℕ) : ℝ) := by
        rw [auxIndexCount_cons_eq, ite_eq_left rfl]
        dsimp only [β₁]
        rw [Function.update_self]
        rcases h : β i₀ with _ | m
        · omega
        · simp only [Nat.add_sub_cancel]
          rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
          ring
      calc
        (((β₁ i₀).descFactorial (auxIndexCount ι i₀) : ℕ) : ℝ) *
            (∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
              (((β i).descFactorial (auxIndexCount (Fin.cons i₀ ι) i) : ℕ) : ℝ)) *
            ((β i₀ : ℕ) : ℝ)
            = ((((β₁ i₀).descFactorial (auxIndexCount ι i₀) : ℕ) : ℝ) * ((β i₀ : ℕ) : ℝ)) *
                ∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
                  (((β i).descFactorial (auxIndexCount (Fin.cons i₀ ι) i) : ℕ) : ℝ) := by ring
        _ = (((β i₀).descFactorial (auxIndexCount (Fin.cons i₀ ι) i₀) : ℕ) : ℝ) *
              ∏ i ∈ (Finset.univ : Finset (Fin mAux)).erase i₀,
                (((β i).descFactorial (auxIndexCount (Fin.cons i₀ ι) i) : ℕ) : ℝ) := by rw [hat]

lemma sum_descFactorial_hermiteSq_le_integral_sq {mAux p s : ℕ} {M : ℝ}
    {G Gw F : ℝ × (Fin mAux → ℝ) → ℝ} {ι : Fin s → Fin mAux}
    (hp : HasPrimaryDerivChain M p G Gw)
    (hs : HasAuxDerivChain M Gw ι F)
    (S : Finset (ℕ × (Fin mAux → ℕ))) :
    (∑ jb ∈ S,
      ((jb.1.descFactorial p : ℕ) : ℝ) *
        (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
        (∫ ω, G ω * tensorHermite jb ω ∂(multiStreamStdGaussian mAux)) ^ 2) ≤
      ∫ ω, (F ω) ^ 2 ∂(multiStreamStdGaussian mAux) := by
  classical
  let S_good : Finset (ℕ × (Fin mAux → ℕ)) :=
    S.filter fun jb => p ≤ jb.1 ∧ ∀ i : Fin mAux, auxIndexCount ι i ≤ jb.2 i
  have hfilter_eq :
      (∑ jb ∈ S,
        ((jb.1.descFactorial p : ℕ) : ℝ) *
          (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
          (∫ ω, G ω * tensorHermite jb ω ∂(multiStreamStdGaussian mAux)) ^ 2) =
      ∑ jb ∈ S_good,
        ((jb.1.descFactorial p : ℕ) : ℝ) *
          (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
          (∫ ω, G ω * tensorHermite jb ω ∂(multiStreamStdGaussian mAux)) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun jb => p ≤ jb.1 ∧ ∀ i : Fin mAux, auxIndexCount ι i ≤ jb.2 i)]
    have hzero :
        (∑ jb ∈ S.filter (fun jb => ¬(p ≤ jb.1 ∧ ∀ i : Fin mAux, auxIndexCount ι i ≤ jb.2 i)),
          ((jb.1.descFactorial p : ℕ) : ℝ) *
            (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
            (∫ ω, G ω * tensorHermite jb ω ∂(multiStreamStdGaussian mAux)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun jb hjb => ?_
      have hnot := (Finset.mem_filter.mp hjb).2
      by_cases hpj : p ≤ jb.1
      · have hnotβ : ¬(∀ i : Fin mAux, auxIndexCount ι i ≤ jb.2 i) := fun h => hnot ⟨hpj, h⟩
        push Not at hnotβ
        rcases hnotβ with ⟨i₁, hi₁⟩
        have hp0 : (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₁)
            (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₁, Nat.cast_zero])
        rw [hp0]; ring
      · have hj0 : jb.1.descFactorial p = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_le hpj)
        rw [hj0, Nat.cast_zero]; ring
    rw [hzero, add_zero]
  rw [hfilter_eq]
  -- Map `S_good` injectively via `shift (j, β) = (j - p, fun i => β i - auxIndexCount ι i)`
  let shift : ℕ × (Fin mAux → ℕ) → ℕ × (Fin mAux → ℕ) :=
    fun jb => (jb.1 - p, fun i => jb.2 i - auxIndexCount ι i)
  have hinj : Set.InjOn shift (S_good : Set (ℕ × (Fin mAux → ℕ))) := by
    intro jb₁ h₁ jb₂ h₂ heq
    have hg₁ := (Finset.mem_filter.mp h₁).2
    have hg₂ := (Finset.mem_filter.mp h₂).2
    have heq1 : jb₁.1 - p = jb₂.1 - p := congrArg Prod.fst heq
    have heq2 : (fun i => jb₁.2 i - auxIndexCount ι i) =
        fun i => jb₂.2 i - auxIndexCount ι i := congrArg Prod.snd heq
    ext
    · have := hg₁.1; have := hg₂.1; omega
    · rename_i i
      have hi : jb₁.2 i - auxIndexCount ι i = jb₂.2 i - auxIndexCount ι i := congrFun heq2 i
      have := hg₁.2 i; have := hg₂.2 i; omega
  have hterm_eq : ∀ jb ∈ S_good,
      ((jb.1.descFactorial p : ℕ) : ℝ) *
        (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
        (∫ ω, G ω * tensorHermite jb ω ∂(multiStreamStdGaussian mAux)) ^ 2 =
      (∫ ω, F ω * tensorHermite (shift jb) ω ∂(multiStreamStdGaussian mAux)) ^ 2 := by
    intro jb hjb
    rcases (Finset.mem_filter.mp hjb).2 with ⟨hpj, hβ⟩
    dsimp [shift]
    rw [hs.integral_sq_eq (jb.1 - p) hβ, hp.integral_sq_eq hpj jb.2]
    ring
  let f_sq : ℕ × (Fin mAux → ℕ) → ℝ := fun idx =>
    (∫ ω, F ω * tensorHermite idx ω ∂(multiStreamStdGaussian mAux)) ^ 2
  have hsum_img :
      (∑ jb ∈ S_good, f_sq (shift jb)) = ∑ idx ∈ S_good.image shift, f_sq idx :=
    (Finset.sum_image (f := f_sq) hinj).symm
  rw [Finset.sum_congr rfl hterm_eq]
  change (∑ jb ∈ S_good, f_sq (shift jb)) ≤ _
  rw [hsum_img]
  rcases hs.end_measurable_and_bound with ⟨hF_meas, hF_bd⟩
  have hF_mem : MemLp F 2 (multiStreamStdGaussian mAux) :=
    MemLp.of_bound hF_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hF_bd ω)
  have hbessel := bessel_sum_sq_le_integral_sq
    (φ := tensorHermite (mAux := mAux))
    memLp_tensorHermite integral_tensorHermite_mul_tensorHermite hF_mem (S_good.image shift)
  simpa [f_sq, mul_comm] using hbessel

/-- **Inner-Arc Smoothed Mixed-Energy Sobolev Majorant on `complexMehlerPartial`**:
If `0 < r₀ < 1`, `smoothedShiftedSign Φ r₀` admits `p` bounded measurable primary derivatives
followed by bounded measurable directional derivatives `F ι` along every tuple
`ι : Fin s → Fin mAux`, then for all `(a, b) ∈ ℂ × ℂ` with `‖a‖ ≤ r₀` and `‖b‖ ≤ 1`
(including `‖b‖ = 1`!),
`‖complexMehlerPartial Φ p s a b‖ ≤ (π / 2) * r₀⁻¹ ^ p * ∑ ι, ∫ ω, (F ι ω)^2 dμ`. -/
theorem norm_complexMehlerPartial_le_smoothedSobolev {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    (p s : ℕ) {r₀ M : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    {Gw : ℝ × (Fin mAux → ℝ) → ℝ}
    {F : (Fin s → Fin mAux) → ℝ × (Fin mAux → ℝ) → ℝ}
    (hp : HasPrimaryDerivChain M p (smoothedShiftedSign Φ r₀) Gw)
    (hs : ∀ ι : Fin s → Fin mAux, HasAuxDerivChain M Gw ι (F ι))
    {a b : ℂ} (ha : ‖a‖ ≤ r₀) (hb : ‖b‖ ≤ 1) :
    ‖complexMehlerPartial Φ p s a b‖ ≤
      (π / 2) * (r₀⁻¹ ^ p) *
        ∑ ι : Fin s → Fin mAux,
          ∫ ω, (F ι ω) ^ 2 ∂(multiStreamStdGaussian mAux) := by
  let w_real : ℕ × (Fin mAux → ℕ) → ℝ := fun jb =>
    ((jb.1.descFactorial p : ℕ) : ℝ) *
      (((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
      r₀ ^ (jb.1 - p) * (hermiteSignCoeff Φ jb) ^ 2
  have hw_nn : ∀ jb, 0 ≤ w_real jb := fun jb => by
    dsimp [w_real]
    have : 0 ≤ r₀ ^ (jb.1 - p) := pow_nonneg (le_of_lt hr₀_pos) _
    positivity
  let B_tot : ℝ := (r₀⁻¹ ^ p) *
    ∑ ι : Fin s → Fin mAux, ∫ ω, (F ι ω) ^ 2 ∂(multiStreamStdGaussian mAux)
  have hpartial_le : ∀ S : Finset (ℕ × (Fin mAux → ℕ)),
      (∑ jb ∈ S, w_real jb) ≤ B_tot := by
    intro S
    have hmul_r₀ :
        (r₀ ^ p) * (∑ jb ∈ S, w_real jb) ≤
          ∑ ι : Fin s → Fin mAux, ∫ ω, (F ι ω) ^ 2 ∂(multiStreamStdGaussian mAux) := by
      have hlhs :
          (r₀ ^ p) * (∑ jb ∈ S, w_real jb) =
            ∑ ι : Fin s → Fin mAux,
              ∑ jb ∈ S,
                ((jb.1.descFactorial p : ℕ) : ℝ) *
                  (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
                  (∫ ω, smoothedShiftedSign Φ r₀ ω * tensorHermite jb ω
                    ∂(multiStreamStdGaussian mAux)) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun jb _ => ?_
        dsimp [w_real]
        rw [integral_smoothedShiftedSign_tensorHermite hΦ (le_of_lt hr₀_pos) hr₀_lt jb,
          mul_pow, ← pow_mul, mul_comm jb.1 2, pow_mul, Real.sq_sqrt (le_of_lt hr₀_pos),
          descFactorial_sum_eq_sum_prod_auxIndexCount jb.2 s]
        by_cases hpj : p ≤ jb.1
        · have hpow : r₀ ^ p * r₀ ^ (jb.1 - p) = r₀ ^ jb.1 := by
            rw [← pow_add, Nat.add_sub_of_le hpj]
          calc
            r₀ ^ p *
                (((jb.1.descFactorial p : ℕ) : ℝ) *
                  (∑ ι : Fin s → Fin mAux,
                    ∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
                  r₀ ^ (jb.1 - p) * (hermiteSignCoeff Φ jb) ^ 2)
                = (r₀ ^ p * r₀ ^ (jb.1 - p)) * ((jb.1.descFactorial p : ℕ) : ℝ) *
                    (hermiteSignCoeff Φ jb) ^ 2 *
                    (∑ ι : Fin s → Fin mAux,
                      ∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) := by
                  ring
            _ = r₀ ^ jb.1 * ((jb.1.descFactorial p : ℕ) : ℝ) * (hermiteSignCoeff Φ jb) ^ 2 *
                  (∑ ι : Fin s → Fin mAux,
                    ∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) := by
                  rw [hpow]
            _ = ∑ ι : Fin s → Fin mAux,
                  ((jb.1.descFactorial p : ℕ) : ℝ) *
                    (∏ i : Fin mAux, (((jb.2 i).descFactorial (auxIndexCount ι i) : ℕ) : ℝ)) *
                    (r₀ ^ jb.1 * (hermiteSignCoeff Φ jb) ^ 2) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ι _ => by ring
        · have hj0 : jb.1.descFactorial p = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_le hpj)
          simp [hj0]
      rw [hlhs]
      exact Finset.sum_le_sum fun ι _ =>
        sum_descFactorial_hermiteSq_le_integral_sq hp (hs ι) S
    have hdiv := (le_div_iff₀' (pow_pos hr₀_pos p)).mpr hmul_r₀
    convert hdiv using 1
    dsimp [B_tot]
    rw [inv_pow]
    ring
  have hw_sum : Summable w_real :=
    summable_of_sum_le hw_nn hpartial_le
  have htsum_w_le : (∑' jb, w_real jb) ≤ B_tot :=
    hw_sum.tsum_le_of_sum_le hpartial_le
  let term_c : ℕ × (Fin mAux → ℕ) → ℂ := fun jb =>
    (((jb.1.descFactorial p * (∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℂ) *
      (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
      a ^ (jb.1 - p) * b ^ ((∑ i : Fin mAux, jb.2 i) - s)
  have hterm_le : ∀ jb, ‖term_c jb‖ ≤ w_real jb := by
    intro jb
    dsimp [term_c, w_real]
    have hc : ‖(((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)‖ = (hermiteSignCoeff Φ jb) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc, norm_pow, norm_pow, Nat.cast_mul]
    have ha_pow : ‖a‖ ^ (jb.1 - p) ≤ r₀ ^ (jb.1 - p) :=
      pow_le_pow_left₀ (norm_nonneg a) ha _
    have hb_pow : ‖b‖ ^ ((∑ i : Fin mAux, jb.2 i) - s) ≤ 1 :=
      pow_le_one₀ (norm_nonneg b) hb
    calc
      ((jb.1.descFactorial p : ℕ) : ℝ) *
          (((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
          (hermiteSignCoeff Φ jb) ^ 2 * ‖a‖ ^ (jb.1 - p) *
          ‖b‖ ^ ((∑ i : Fin mAux, jb.2 i) - s)
          ≤ ((jb.1.descFactorial p : ℕ) : ℝ) *
              (((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
              (hermiteSignCoeff Φ jb) ^ 2 * r₀ ^ (jb.1 - p) * 1 := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left ha_pow (by positivity))
              hb_pow (pow_nonneg (norm_nonneg b) _) (by positivity)
      _ = ((jb.1.descFactorial p : ℕ) : ℝ) *
            (((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
            r₀ ^ (jb.1 - p) * (hermiteSignCoeff Φ jb) ^ 2 := by ring
  have hterm_sum : Summable term_c :=
    Summable.of_norm_bounded hw_sum hterm_le
  unfold complexMehlerPartial
  have hpi_norm : ‖((π / 2 : ℝ) : ℂ)‖ = π / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hpi_norm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_tsum_le_tsum_norm hterm_sum.norm).trans
    ((hterm_sum.norm.tsum_le_tsum hterm_le hw_sum).trans htsum_w_le)


/-! ## Exact Derivatives of `smoothedSign1D` and `w`-Conditional Gaussian Square Completion -/

lemma exp_neg_one_le_37_div_100 : Real.exp (-1) ≤ 37 / 100 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
  have hrat : (100 / 37 : ℝ) ≤ ∑ j ∈ Finset.range 6, (1 : ℝ) ^ j / (j.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hexp1 : (100 / 37 : ℝ) ≤ Real.exp 1 := hrat.trans hsum
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 37) hexp1
  norm_num at hinv
  exact hinv

/-- Elementary rational Gamma-mode upper bound `x^k * exp(-x) ≤ (37 * k / 100)^k` for all
`x ≥ 0` and `k : ℕ`, obtained purely from `1 + (x / k - 1) ≤ exp(x / k - 1)` and `e⁻¹ ≤ 37 / 100`. -/
theorem pow_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-x) ≤ (37 * (k : ℝ) / 100) ^ k := by
  rcases k with _ | m
  · simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · let kr : ℝ := ((m + 1 : ℕ) : ℝ)
    have hkr_pos : 0 < kr := by dsimp [kr]; positivity
    have hkr_ne : kr ≠ 0 := ne_of_gt hkr_pos
    have hlin : x / kr ≤ Real.exp (x / kr - 1) := by
      have h := Real.add_one_le_exp (x / kr - 1)
      linarith
    have hpow : (x / kr) ^ (m + 1) ≤ (Real.exp (x / kr - 1)) ^ (m + 1) :=
      pow_le_pow_left₀ (div_nonneg hx (le_of_lt hkr_pos)) hlin (m + 1)
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have harg : ((m + 1 : ℕ) : ℝ) * (x / kr - 1) = x + (-(m + 1 : ℕ) : ℝ) := by
      change kr * (x / kr - 1) = x + (-kr)
      field_simp [hkr_ne]
      ring
    rw [harg, Real.exp_add] at hpow
    have hmul1 : x ^ (m + 1) ≤ kr ^ (m + 1) * (Real.exp x * Real.exp (-(m + 1 : ℕ) : ℝ)) :=
      ((div_le_iff₀ (pow_pos hkr_pos (m + 1))).mp hpow).trans_eq (mul_comm _ _)
    have hmul2 : x ^ (m + 1) * Real.exp (-x) ≤ kr ^ (m + 1) * Real.exp (-(m + 1 : ℕ) : ℝ) := by
      calc
        x ^ (m + 1) * Real.exp (-x)
            ≤ (kr ^ (m + 1) * (Real.exp x * Real.exp (-(m + 1 : ℕ) : ℝ))) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right hmul1 (le_of_lt (Real.exp_pos _))
        _ = kr ^ (m + 1) * Real.exp (-(m + 1 : ℕ) : ℝ) * (Real.exp x * Real.exp (-x)) := by ring
        _ = kr ^ (m + 1) * Real.exp (-(m + 1 : ℕ) : ℝ) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_k : Real.exp (-(m + 1 : ℕ) : ℝ) ≤ ((37 / 100 : ℝ)) ^ (m + 1) := by
      have heq : (-(m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (-1) := by ring
      rw [heq, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_neg_one_le_37_div_100 (m + 1)
    calc
      x ^ (m + 1) * Real.exp (-x)
          ≤ kr ^ (m + 1) * Real.exp (-(m + 1 : ℕ) : ℝ) := hmul2
      _ ≤ kr ^ (m + 1) * ((37 / 100 : ℝ)) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hexp_k (by positivity)
      _ = (37 * ((m + 1 : ℕ) : ℝ) / 100) ^ (m + 1) := by
            dsimp [kr]; rw [← mul_pow]; congr 1; ring

lemma affine_linear_mul_exp_neg_le {c₀ c₁ x : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₁ ≤ c₀) (hx : 0 ≤ x) :
    (c₀ + c₁ * x) * Real.exp (-x) ≤ c₀ := by
  have h1 : c₀ + c₁ * x ≤ c₀ * (x + 1) := by nlinarith
  have h2 : c₀ * (x + 1) ≤ c₀ * Real.exp x :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hc₀
  calc
    (c₀ + c₁ * x) * Real.exp (-x)
        ≤ (c₀ * Real.exp x) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (le_of_lt (Real.exp_pos _))
    _ = c₀ * (Real.exp x * Real.exp (-x)) := by ring
    _ = c₀ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Exact `m`-th derivative `(d/dt)^m smoothedSign1D r t` for all `m : ℕ` (`r < 1`). -/
def smoothedSign1DDeriv : ℕ → ℝ → ℝ → ℝ
  | 0, r, t => smoothedSign1D r t
  | k + 1, r, t =>
      2 * (-1 : ℝ) ^ k * (√(1 - r))⁻¹ ^ (k + 1) *
        (gaussianPDFReal 0 1 (t / √(1 - r)) * (realHermite k).eval (t / √(1 - r)))

lemma continuous_smoothedSign1DDeriv {r : ℝ} (hr1 : r < 1) :
    ∀ m : ℕ, Continuous (smoothedSign1DDeriv m r)
  | 0 => continuous_smoothedSign1D hr1
  | k + 1 => by
      unfold smoothedSign1DDeriv
      have hpdf : Continuous (gaussianPDFReal 0 1) := by
        have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
          ext y; simp [gaussianPDFReal]
        rw [heq]; fun_prop
      exact continuous_const.mul
        ((hpdf.comp (continuous_id.div_const _)).mul
          ((realHermite k).continuous.comp (continuous_id.div_const _)))

lemma measurable_smoothedSign1DDeriv {r : ℝ} (hr1 : r < 1) (m : ℕ) :
    Measurable (smoothedSign1DDeriv m r) :=
  (continuous_smoothedSign1DDeriv hr1 m).measurable

/-- Exact differentiation rule `(d/dt) smoothedSign1DDeriv m r t = smoothedSign1DDeriv (m + 1) r t`
for every order `m : ℕ` and `r < 1`. -/
theorem hasDerivAt_smoothedSign1DDeriv {r : ℝ} (hr1 : r < 1) :
    ∀ (m : ℕ) (t : ℝ),
      HasDerivAt (smoothedSign1DDeriv m r) (smoothedSign1DDeriv (m + 1) r t) t
  | 0, t => by
      have hv : 0 < 1 - r := by linarith
      have hs : 0 < √(1 - r) := Real.sqrt_pos.mpr hv
      have hs_ne : √(1 - r) ≠ 0 := ne_of_gt hs
      have hpdf : Continuous (gaussianPDFReal 0 1) := by
        have heq : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
          ext y; simp [gaussianPDFReal]
        rw [heq]; fun_prop
      let u : ℝ := t / √(1 - r)
      have hprim : HasDerivAt (fun y : ℝ => ∫ w in (0 : ℝ)..y, gaussianPDFReal 0 1 w)
          (gaussianPDFReal 0 1 u) u :=
        intervalIntegral.integral_hasDerivAt_right
          (hpdf.intervalIntegrable 0 u)
          hpdf.stronglyMeasurable.stronglyMeasurableAtFilter
          hpdf.continuousAt
      have hdiv : HasDerivAt (fun s : ℝ => s / √(1 - r)) ((√(1 - r))⁻¹) t := by
        simpa [one_div] using (hasDerivAt_id t).div_const (√(1 - r))
      have hcomp := (hprim.comp t hdiv).const_mul 2
      convert hcomp using 1
      · ext s; rfl
      · dsimp [smoothedSign1DDeriv, u]
        have hH0 : (realHermite 0).eval (t / √(1 - r)) = 1 := by simp [realHermite]
        rw [hH0]
        ring
  | k + 1, t => by
      let σ : ℝ := √(1 - r)
      let u : ℝ := t / σ
      have hdiv : HasDerivAt (fun s : ℝ => s / σ) (σ⁻¹) t := by
        simpa [one_div] using (hasDerivAt_id t).div_const σ
      have hinner := (hasDerivAt_gaussianPDFReal_mul_realHermite_local k u).comp t hdiv
      have hscaled := hinner.const_mul (2 * (-1 : ℝ) ^ k * σ⁻¹ ^ (k + 1))
      convert hscaled using 1
      · ext s; rfl
      · dsimp [smoothedSign1DDeriv, σ, u]
        rw [pow_succ (-1 : ℝ) k, pow_succ σ⁻¹ (k + 1)]
        ring

lemma exists_bound_smoothedSign1DDeriv {r : ℝ} (hr1 : r < 1) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |smoothedSign1DDeriv m r t| ≤ B
  | 0 => ⟨1, by norm_num, abs_smoothedSign1D_le_one hr1⟩
  | k + 1 => by
      let P : Polynomial ℝ := realHermite k
      let C_poly : ℝ :=
        ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * ((j.factorial : ℝ) * Real.exp 1)
      let B : ℝ := |2 * (-1 : ℝ) ^ k * (√(1 - r))⁻¹ ^ (k + 1)| * ((√(2 * π))⁻¹ * C_poly)
      refine ⟨B, by positivity, fun t => ?_⟩
      let u : ℝ := t / √(1 - r)
      have hpow_bd : ∀ j : ℕ, |u| ^ j ≤ ((j.factorial : ℝ) * Real.exp 1) * Real.exp (u ^ 2 / 2) := by
        intro j
        have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) (j + 1)
        have hsingle : |u| ^ j / (j.factorial : ℝ) ≤
            ∑ i ∈ Finset.range (j + 1), |u| ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (abs_nonneg u) i) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self j))
        have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
        have h1 : |u| ^ j ≤ (j.factorial : ℝ) * Real.exp |u| :=
          ((div_le_iff₀ hfac).mp (hsingle.trans hsum)).trans_eq (mul_comm _ _)
        have hquad : |u| ≤ 1 + u ^ 2 / 2 := by
          have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg (|u| - 1)
          have habs2 : |u| ^ 2 = u ^ 2 := sq_abs u
          linarith
        calc
          |u| ^ j ≤ (j.factorial : ℝ) * Real.exp (1 + u ^ 2 / 2) :=
            h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity))
          _ = ((j.factorial : ℝ) * Real.exp 1) * Real.exp (u ^ 2 / 2) := by
            rw [Real.exp_add]; ring
      have heval_bd : |P.eval u| ≤ C_poly * Real.exp (u ^ 2 / 2) := by
        rw [Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * u ^ j|)
              ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
                  (|P.coeff j| * ((j.factorial : ℝ) * Real.exp 1)) * Real.exp (u ^ 2 / 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_pow, mul_assoc]
                exact mul_le_mul_of_nonneg_left (hpow_bd j) (abs_nonneg _)
          _ = C_poly * Real.exp (u ^ 2 / 2) := by
                dsimp [C_poly]; rw [Finset.sum_mul]
      have hpdf_eval : |gaussianPDFReal 0 1 u * P.eval u| ≤ (√(2 * π))⁻¹ * C_poly := by
        rw [abs_mul]
        have hpdf_eq : |gaussianPDFReal 0 1 u| = (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) := by
          dsimp [gaussianPDFReal]
          simp only [mul_one, sub_zero]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            abs_of_pos (Real.exp_pos _)]
        rw [hpdf_eq]
        calc
          ((√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2)) * |P.eval u|
              ≤ ((√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2)) * (C_poly * Real.exp (u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left heval_bd (by positivity)
          _ = ((√(2 * π))⁻¹ * C_poly) * (Real.exp (-u ^ 2 / 2) * Real.exp (u ^ 2 / 2)) := by ring
          _ = (√(2 * π))⁻¹ * C_poly := by
                have h0 : -u ^ 2 / 2 + u ^ 2 / 2 = 0 := by ring
                rw [← Real.exp_add, h0, Real.exp_zero, mul_one]
      unfold smoothedSign1DDeriv
      change |2 * (-1 : ℝ) ^ k * (√(1 - r))⁻¹ ^ (k + 1) * (gaussianPDFReal 0 1 u * P.eval u)| ≤ B
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hpdf_eval (abs_nonneg _)

lemma integral_pow_odd_mul_gaussianPDFReal (m : ℕ) :
    (∫ z : ℝ, gaussianPDFReal 0 1 z * z ^ (2 * m + 1)) = 0 := by
  let g : ℝ → ℝ := fun z => gaussianPDFReal 0 1 z * z ^ (2 * m + 1)
  have hcomp := Measure.integral_comp_mul_left g (-1 : ℝ)
  have habs : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [habs, one_smul] at hcomp
  have hneg : (fun z : ℝ => g ((-1 : ℝ) * z)) = fun z : ℝ => -g z := by
    ext z
    dsimp [g, gaussianPDFReal]
    have hodd : ((-1 : ℝ) * z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
      rw [mul_pow, pow_add, pow_mul]
      norm_num
    have heven : (-1 * z - 0) ^ 2 = (z - 0) ^ 2 := by ring
    rw [hodd, heven]
    ring
  rw [hneg, integral_neg] at hcomp
  change ∫ z : ℝ, g z = 0
  linarith

private lemma integrable_gaussianPDFReal_mul_pow_local (n : ℕ) :
    Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * z ^ n) := by
  simpa using integrable_eval_mul_gaussianPDFReal (Polynomial.X ^ n)

private lemma integral_deg6_gaussianReal (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ z : ℝ,
      (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)
      ∂(gaussianReal 0 1)) =
    c₀ + c₂ + 3 * c₄ + 15 * c₆ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  let f : ℕ → ℝ → ℝ := fun n z => gaussianPDFReal 0 1 z * z ^ n
  let c : ℕ → ℝ := fun n =>
    match n with
    | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | 5 => c₅ | _ => c₆
  have hexpand :
      (fun z : ℝ =>
        gaussianPDFReal 0 1 z *
          (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)) =
      fun z : ℝ => ∑ n ∈ Finset.range 7, c n * f n z := by
    ext z
    simp [Finset.sum_range_succ, c, f]
    ring
  rw [hexpand, integral_finsetSum (Finset.range 7) fun n _ =>
    (integrable_gaussianPDFReal_mul_pow_local n).const_mul (c n)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    integral_const_mul, c]
  have h0 : ∫ z : ℝ, f 0 z = 1 := by
    simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 0
  have h1 : ∫ z : ℝ, f 1 z = 0 := by
    simpa [f] using integral_pow_odd_mul_gaussianPDFReal 0
  have h2 : ∫ z : ℝ, f 2 z = 1 := by
    simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 1
  have h3 : ∫ z : ℝ, f 3 z = 0 := by
    simpa [f] using integral_pow_odd_mul_gaussianPDFReal 1
  have h4 : ∫ z : ℝ, f 4 z = 3 := by
    simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 2
  have h5 : ∫ z : ℝ, f 5 z = 0 := by
    simpa [f] using integral_pow_odd_mul_gaussianPDFReal 2
  have h6 : ∫ z : ℝ, f 6 z = 15 := by
    simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 3
  rw [h0, h1, h2, h3, h4, h5, h6]
  ring

/-- **Exact `w`-Conditional Gaussian Square-Completion Identity**:
For every derivative order `k + 1` (`k : ℕ`), radius `0 < r < 1`, and shift `L ∈ ℝ`,
completing the square in `w ~ N(0, 1)` reduces
`∫ w, (smoothedSign1DDeriv (k + 1) r (√r * w + L))^2 dγ(w)` to a single standard Gaussian moment
multiplied by `exp(-L^2 / (1 + r))`. -/
theorem integral_smoothedSign1DDeriv_succ_sq_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) (L : ℝ) :
    (∫ w : ℝ, (smoothedSign1DDeriv (k + 1) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      (2 / (π * (1 - r) ^ k * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
        ∫ z : ℝ,
          ((realHermite k).eval ((√r / √(1 + r)) * z + (√(1 - r) / (1 + r)) * L)) ^ 2
          ∂(gaussianReal 0 1) := by
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  let ρ : ℝ := √r
  let σ : ℝ := √(1 - r)
  let s₁ : ℝ := √(1 + r)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr0
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1mr
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr h1pr
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁_pos
  have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt (le_of_lt hr0)
  have hσ_sq : σ ^ 2 = 1 - r := Real.sq_sqrt (le_of_lt h1mr)
  have hs₁_sq : s₁ ^ 2 = 1 + r := Real.sq_sqrt (le_of_lt h1pr)
  have hσs₁ : σ * s₁ = √(1 - r ^ 2) := by
    dsimp [σ, s₁]
    rw [← Real.sqrt_mul (le_of_lt h1mr)]
    congr 1
    ring
  let τ : ℝ := σ / s₁
  have hτ_pos : 0 < τ := div_pos hσ_pos hs₁_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  let m₀ : ℝ := -(2 * ρ * L) / (1 + r)
  let F : ℝ → ℝ := fun w => gaussianPDFReal 0 1 w * (smoothedSign1DDeriv (k + 1) r (ρ * w + L)) ^ 2
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  change ∫ w : ℝ, F w = _
  have hshift : (∫ w : ℝ, F w) = ∫ y : ℝ, F (y + m₀) :=
    (MeasureTheory.integral_add_right_eq_self F m₀).symm
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ => F (y + m₀)) τ
  rw [abs_of_pos (inv_pos.mpr hτ_pos), smul_eq_mul] at hscale
  have hjac : (∫ w : ℝ, F w) = τ * ∫ z : ℝ, F (τ * z + m₀) := by
    rw [hshift]
    have hmul := congrArg (fun v : ℝ => τ * v) hscale
    have hrhs : τ * (τ⁻¹ * ∫ y : ℝ, F (y + m₀)) = ∫ y : ℝ, F (y + m₀) := by
      rw [← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]
    change τ * ∫ x : ℝ, F (τ * x + m₀) = τ * (τ⁻¹ * ∫ y : ℝ, F (y + m₀)) at hmul
    rw [hrhs] at hmul
    exact hmul.symm
  rw [hjac]
  have hpt :
      (fun z : ℝ => τ * F (τ * z + m₀)) =
      fun z : ℝ =>
        ((2 / (π * (1 - r) ^ k * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r))) *
          (gaussianPDFReal 0 1 z *
            ((realHermite k).eval ((ρ / s₁) * z + (σ / (1 + r)) * L)) ^ 2) := by
    ext z
    have hu_eq : (ρ * (τ * z + m₀) + L) / σ = (ρ / s₁) * z + (σ / (1 + r)) * L := by
      dsimp [τ, m₀]
      have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
      field_simp [hσ_ne, hs₁_ne, h1pr_ne]
      have h1 : (1 + r) - 2 * ρ ^ 2 = σ ^ 2 := by linarith [hρ_sq, hσ_sq]
      calc
        ρ * (σ * z * (1 + r) + -(ρ * s₁ * 2 * L)) + s₁ * L * (1 + r)
            = ρ * σ * z * (1 + r) + ((1 + r) - 2 * ρ ^ 2) * s₁ * L := by ring
        _ = ρ * σ * z * (1 + r) + σ ^ 2 * s₁ * L := by rw [h1]
        _ = σ * (ρ * z * (1 + r) + σ * s₁ * L) := by ring
    let u : ℝ := (ρ / s₁) * z + (σ / (1 + r)) * L
    have hexp_eq :
        -(τ * z + m₀) ^ 2 / 2 - u ^ 2 = (-L ^ 2 / (1 + r)) + (-z ^ 2 / 2) := by
      dsimp [u, τ, m₀]
      have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
      field_simp [hs₁_ne, h1pr_ne]
      have hrel1 : 2 * ρ ^ 2 + σ ^ 2 = 1 + r := by linarith [hρ_sq, hσ_sq]
      calc
        -(σ * z * (1 + r) + -(s₁ * 2 * ρ * L)) ^ 2 -
            2 * (z * ρ * (1 + r) + σ * s₁ * L) ^ 2
            = -((2 * ρ ^ 2 + σ ^ 2) * (1 + r) ^ 2 * z ^ 2) -
                2 * (2 * ρ ^ 2 + σ ^ 2) * s₁ ^ 2 * L ^ 2 := by ring
        _ = -((1 + r) * (1 + r) ^ 2 * z ^ 2) - 2 * (1 + r) * (1 + r) * L ^ 2 := by
              rw [hrel1, hs₁_sq]
        _ = (1 + r) * (1 + r) * (-(2 * L ^ 2) + -(z ^ 2 * (1 + r))) := by ring
        _ = s₁ ^ 2 * (1 + r) * (-(2 * L ^ 2) + -(z ^ 2 * (1 + r))) := by rw [hs₁_sq]
    dsimp [F, smoothedSign1DDeriv]
    change τ * (gaussianPDFReal 0 1 (τ * z + m₀) *
      (2 * (-1 : ℝ) ^ k * σ⁻¹ ^ (k + 1) *
        (gaussianPDFReal 0 1 ((ρ * (τ * z + m₀) + L) / σ) *
          (realHermite k).eval ((ρ * (τ * z + m₀) + L) / σ))) ^ 2) = _
    rw [hu_eq]
    change τ * (gaussianPDFReal 0 1 (τ * z + m₀) *
      (2 * (-1 : ℝ) ^ k * σ⁻¹ ^ (k + 1) *
        (gaussianPDFReal 0 1 u * (realHermite k).eval u)) ^ 2) = _
    dsimp [gaussianPDFReal]
    simp only [mul_one, sub_zero]
    have h2pi_sq : (√(2 * π)) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have h2pi_inv_sq : ((√(2 * π))⁻¹) ^ 2 = (2 * π)⁻¹ := by
      rw [inv_pow, h2pi_sq]
    have hm1_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have hσ_inv_sq : (σ⁻¹ ^ (k + 1)) ^ 2 = (1 - r)⁻¹ ^ k * (1 - r)⁻¹ := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, inv_pow, hσ_sq, pow_succ]
    have hexp_prod :
        Real.exp (-(τ * z + m₀) ^ 2 / 2) * (Real.exp (-u ^ 2 / 2)) ^ 2 =
          Real.exp (-L ^ 2 / (1 + r)) * Real.exp (-z ^ 2 / 2) := by
      rw [sq (Real.exp (-u ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith [hexp_eq]
    have hpref :
        τ * (4 * ((1 - r)⁻¹ ^ k * (1 - r)⁻¹) * (2 * π)⁻¹) =
          2 / (π * (1 - r) ^ k * √(1 - r ^ 2)) := by
      rw [← hσs₁]
      dsimp [τ]
      have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
      have h1mr_ne : (1 - r : ℝ) ≠ 0 := ne_of_gt h1mr
      have h1mr_eq : (1 - r : ℝ) = σ ^ 2 := hσ_sq.symm
      rw [inv_pow]
      field_simp [hpi_ne, h1mr_ne, hσ_ne, hs₁_ne]
      rw [h1mr_eq]
      ring
    calc
      τ * (((√(2 * π))⁻¹ * Real.exp (-(τ * z + m₀) ^ 2 / 2)) *
          (2 * (-1 : ℝ) ^ k * σ⁻¹ ^ (k + 1) *
            (((√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2)) * (realHermite k).eval u)) ^ 2)
          = (τ * (4 * ((-1 : ℝ) ^ k) ^ 2 * (σ⁻¹ ^ (k + 1)) ^ 2 * ((√(2 * π))⁻¹) ^ 2)) *
              (Real.exp (-(τ * z + m₀) ^ 2 / 2) * (Real.exp (-u ^ 2 / 2)) ^ 2) *
              ((√(2 * π))⁻¹ * ((realHermite k).eval u) ^ 2) := by ring
      _ = (2 / (π * (1 - r) ^ k * √(1 - r ^ 2))) *
            (Real.exp (-L ^ 2 / (1 + r)) * Real.exp (-z ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * ((realHermite k).eval u) ^ 2) := by
            rw [hm1_sq, mul_one, hσ_inv_sq, h2pi_inv_sq, hpref, hexp_prod]
      _ = ((2 / (π * (1 - r) ^ k * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r))) *
            (((√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2)) * ((realHermite k).eval u) ^ 2) := by ring
  rw [← integral_const_mul, hpt, integral_const_mul]

/-- Closed-form uniform rational-in-`(r, π, √(1 - r^2))` upper envelope for
`sup_{L ∈ ℝ} ∫ w, (smoothedSign1DDeriv m r (√r * w + L))^2 dγ(w)` (`0 ≤ m ≤ 4`, `2/3 ≤ r < 1`). -/
def smoothedSign1DEnergyBound : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => 2 / (π * √(1 - r ^ 2))
  | 2, r =>
      (2 / (π * (1 - r) * √(1 - r ^ 2))) * (r / (1 + r))
  | 3, r =>
      (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) *
        (((2 * r ^ 2 + 1) + (1 - r) ^ 2 * (74 / 100) ^ 2) / (1 + r) ^ 2)
  | 4, r =>
      (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) *
        ((3 * r * (2 * r ^ 2 + 3) +
          3 * (1 - r) ^ 2 * (3 * r - 2) * (74 / 100) ^ 2 +
          (1 - r) ^ 3 * (111 / 100) ^ 3) / (1 + r) ^ 3)
  | _ + 5, _ => 0

private lemma eval_realHermite_zero_local (u : ℝ) : (realHermite 0).eval u = 1 := by
  simp [realHermite]

private lemma eval_realHermite_one_local (u : ℝ) : (realHermite 1).eval u = u := by
  rw [realHermite_succ]
  simp [realHermite]

private lemma eval_realHermite_two_local (u : ℝ) : (realHermite 2).eval u = u ^ 2 - 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, realHermite_succ, show (1 : ℕ) = 0 + 1 from rfl,
    realHermite_succ]
  simp [realHermite]
  ring

private lemma eval_realHermite_three_local (u : ℝ) :
    (realHermite 3).eval u = u ^ 3 - 3 * u := by
  have h2 : realHermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, realHermite_succ, show (1 : ℕ) = 0 + 1 from rfl,
      realHermite_succ]
    simp [realHermite]
    ring
  rw [show (3 : ℕ) = 2 + 1 from rfl, realHermite_succ, h2]
  simp [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]
  ring

/-- **Uniform `w`-Conditional Gaussian Square-Completion Bound (`0 ≤ m ≤ 4`)**:
For every radius `2 / 3 ≤ r < 1`, derivative order `m ≤ 4`, and shift `L ∈ ℝ`,
`∫ w, (smoothedSign1DDeriv m r (√r * w + L))^2 dγ(w) ≤ smoothedSign1DEnergyBound m r`. -/
theorem integral_smoothedSign1DDeriv_sq_le {r : ℝ} (hr_lo : 2 / 3 ≤ r) (hr1 : r < 1)
    {m : ℕ} (hm : m ≤ 4) (L : ℝ) :
    (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      smoothedSign1DEnergyBound m r := by
  have hr0 : 0 < r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  let x : ℝ := L ^ 2 / (1 + r)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let a : ℝ := √r / √(1 + r)
  let μ : ℝ := (√(1 - r) / (1 + r)) * L
  have ha2 : a ^ 2 = r / (1 + r) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt (le_of_lt hr0), Real.sq_sqrt (le_of_lt h1pr)]
  have hμ2 : μ ^ 2 = ((1 - r) / (1 + r)) * x := by
    dsimp [μ, x]
    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1mr)]
    have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
    field_simp [h1pr_ne]
  interval_cases m
  · -- `m = 0`: `|smoothedSign1D r _| ≤ 1`
    unfold smoothedSign1DDeriv smoothedSign1DEnergyBound
    have hcont : Continuous (fun w : ℝ => (smoothedSign1D r (√r * w + L)) ^ 2) :=
      ((continuous_smoothedSign1D hr1).comp
        ((continuous_const.mul continuous_id).add continuous_const)).pow 2
    have hpt : ∀ w : ℝ, (smoothedSign1D r (√r * w + L)) ^ 2 ≤ 1 := by
      intro w
      have habs := abs_smoothedSign1D_le_one hr1 (√r * w + L)
      nlinarith [abs_le.mp habs]
    have hint : Integrable (fun w : ℝ => (smoothedSign1D r (√r * w + L)) ^ 2)
        (gaussianReal 0 1) :=
      Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpt w)
    calc
      (∫ w : ℝ, (smoothedSign1D r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1))
          ≤ ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
            integral_mono hint (integrable_const 1) hpt
      _ = 1 := by simp
  · -- `m = 1` (`k = 0`)
    rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 0 L]
    unfold smoothedSign1DEnergyBound
    simp_rw [eval_realHermite_zero_local]
    simp only [pow_zero, mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul]
    have hexp_le : Real.exp (-L ^ 2 / (1 + r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : -L ^ 2 / (1 + r) = -x := by dsimp [x]; ring
        linarith)
    exact mul_le_of_le_one_right (by positivity) hexp_le
  · -- `m = 2` (`k = 1`)
    rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 1 L]
    unfold smoothedSign1DEnergyBound
    simp_rw [eval_realHermite_one_local]
    have hpoly :
        (fun z : ℝ => (a * z + μ) ^ 2) =
        fun z : ℝ => μ ^ 2 + (2 * a * μ) * z + a ^ 2 * z ^ 2 + 0 * z ^ 3 +
          0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by
      ext z; ring
    change (2 / (π * (1 - r) ^ 1 * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
        (∫ z : ℝ, (a * z + μ) ^ 2 ∂(gaussianReal 0 1)) ≤ _
    rw [hpoly, integral_deg6_gaussianReal]
    have hmom : (μ ^ 2 + a ^ 2 + 3 * 0 + 15 * 0) * Real.exp (-L ^ 2 / (1 + r)) ≤ r / (1 + r) := by
      have hex : -L ^ 2 / (1 + r) = -x := by dsimp [x]; ring
      rw [hex, ha2, hμ2]
      have hlin :
          (((1 - r) / (1 + r)) * x + r / (1 + r) + 3 * 0 + 15 * 0) * Real.exp (-x) =
            (r + (1 - r) * x) * Real.exp (-x) / (1 + r) := by ring
      rw [hlin]
      exact div_le_div_of_nonneg_right
        (affine_linear_mul_exp_neg_le (le_of_lt hr0) (by linarith) hx) (le_of_lt h1pr)
    have hpref_nn : 0 ≤ 2 / (π * (1 - r) * √(1 - r ^ 2)) := by positivity
    rw [pow_one]
    calc
      (2 / (π * (1 - r) * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
          (μ ^ 2 + a ^ 2 + 3 * 0 + 15 * 0)
          = (2 / (π * (1 - r) * √(1 - r ^ 2))) *
              ((μ ^ 2 + a ^ 2 + 3 * 0 + 15 * 0) * Real.exp (-L ^ 2 / (1 + r))) := by ring
      _ ≤ (2 / (π * (1 - r) * √(1 - r ^ 2))) * (r / (1 + r)) :=
            mul_le_mul_of_nonneg_left hmom hpref_nn
  · -- `m = 3` (`k = 2`)
    rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 2 L]
    unfold smoothedSign1DEnergyBound
    simp_rw [eval_realHermite_two_local]
    have hpoly :
        (fun z : ℝ => ((a * z + μ) ^ 2 - 1) ^ 2) =
        fun z : ℝ =>
          (μ ^ 4 - 2 * μ ^ 2 + 1) + (4 * a * μ ^ 3 - 4 * a * μ) * z +
            (6 * a ^ 2 * μ ^ 2 - 2 * a ^ 2) * z ^ 2 + (4 * a ^ 3 * μ) * z ^ 3 +
            a ^ 4 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by
      ext z; ring
    change (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
        (∫ z : ℝ, ((a * z + μ) ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) ≤ _
    rw [hpoly, integral_deg6_gaussianReal]
    have hmom :
        ((μ ^ 4 - 2 * μ ^ 2 + 1) + (6 * a ^ 2 * μ ^ 2 - 2 * a ^ 2) + 3 * a ^ 4 + 15 * 0) *
          Real.exp (-L ^ 2 / (1 + r)) ≤
        ((2 * r ^ 2 + 1) + (1 - r) ^ 2 * (74 / 100) ^ 2) / (1 + r) ^ 2 := by
      have hex : -L ^ 2 / (1 + r) = -x := by dsimp [x]; ring
      have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
      rw [hex, ha4, hμ4, ha2, hμ2]
      have halg :
          ((((1 - r) / (1 + r) * x) ^ 2 - 2 * ((1 - r) / (1 + r) * x) + 1 +
              (6 * (r / (1 + r)) * ((1 - r) / (1 + r) * x) - 2 * (r / (1 + r))) +
              3 * (r / (1 + r)) ^ 2 + 15 * 0) * Real.exp (-x)) =
          (((2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * x) * Real.exp (-x) +
            (1 - r) ^ 2 * (x ^ 2 * Real.exp (-x))) / (1 + r) ^ 2 := by
        have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
        field_simp [h1pr_ne]
        ring
      rw [halg]
      have h01 : ((2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * x) * Real.exp (-x) ≤
          2 * r ^ 2 + 1 :=
        affine_linear_mul_exp_neg_le (by positivity)
          (by nlinarith [sq_nonneg (r - 1 / 2)]) hx
      have h2 : x ^ 2 * Real.exp (-x) ≤ (74 / 100 : ℝ) ^ 2 := by
        have hp := pow_mul_exp_neg_le hx 2
        norm_num at hp ⊢
        exact hp
      exact div_le_div_of_nonneg_right
        (add_le_add h01 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (by positivity)
    calc
      (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
          ((μ ^ 4 - 2 * μ ^ 2 + 1) + (6 * a ^ 2 * μ ^ 2 - 2 * a ^ 2) + 3 * a ^ 4 + 15 * 0)
          = (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) *
              (((μ ^ 4 - 2 * μ ^ 2 + 1) + (6 * a ^ 2 * μ ^ 2 - 2 * a ^ 2) + 3 * a ^ 4 + 15 * 0) *
                Real.exp (-L ^ 2 / (1 + r))) := by ring
      _ ≤ (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) *
            (((2 * r ^ 2 + 1) + (1 - r) ^ 2 * (74 / 100) ^ 2) / (1 + r) ^ 2) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
  · -- `m = 4` (`k = 3`)
    rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 3 L]
    unfold smoothedSign1DEnergyBound
    simp_rw [eval_realHermite_three_local]
    have hpoly :
        (fun z : ℝ => ((a * z + μ) ^ 3 - 3 * (a * z + μ)) ^ 2) =
        fun z : ℝ =>
          (μ ^ 6 - 6 * μ ^ 4 + 9 * μ ^ 2) +
            (6 * a * μ ^ 5 - 24 * a * μ ^ 3 + 18 * a * μ) * z +
            (15 * a ^ 2 * μ ^ 4 - 36 * a ^ 2 * μ ^ 2 + 9 * a ^ 2) * z ^ 2 +
            (20 * a ^ 3 * μ ^ 3 - 24 * a ^ 3 * μ) * z ^ 3 +
            (15 * a ^ 4 * μ ^ 2 - 6 * a ^ 4) * z ^ 4 +
            (6 * a ^ 5 * μ) * z ^ 5 +
            a ^ 6 * z ^ 6 := by
      ext z; ring
    change (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
        (∫ z : ℝ, ((a * z + μ) ^ 3 - 3 * (a * z + μ)) ^ 2 ∂(gaussianReal 0 1)) ≤ _
    rw [hpoly, integral_deg6_gaussianReal]
    have hmom :
        ((μ ^ 6 - 6 * μ ^ 4 + 9 * μ ^ 2) +
            (15 * a ^ 2 * μ ^ 4 - 36 * a ^ 2 * μ ^ 2 + 9 * a ^ 2) +
            3 * (15 * a ^ 4 * μ ^ 2 - 6 * a ^ 4) + 15 * a ^ 6) *
          Real.exp (-L ^ 2 / (1 + r)) ≤
        (3 * r * (2 * r ^ 2 + 3) +
          3 * (1 - r) ^ 2 * (3 * r - 2) * (74 / 100) ^ 2 +
          (1 - r) ^ 3 * (111 / 100) ^ 3) / (1 + r) ^ 3 := by
      have hex : -L ^ 2 / (1 + r) = -x := by dsimp [x]; ring
      have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      have ha6 : a ^ 6 = (a ^ 2) ^ 3 := by ring
      have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
      have hμ6 : μ ^ 6 = (μ ^ 2) ^ 3 := by ring
      rw [hex, ha4, ha6, hμ4, hμ6, ha2, hμ2]
      have halg :
          ((((1 - r) / (1 + r) * x) ^ 3 - 6 * ((1 - r) / (1 + r) * x) ^ 2 +
              9 * ((1 - r) / (1 + r) * x) +
              (15 * (r / (1 + r)) * ((1 - r) / (1 + r) * x) ^ 2 -
                36 * (r / (1 + r)) * ((1 - r) / (1 + r) * x) + 9 * (r / (1 + r))) +
              3 * (15 * (r / (1 + r)) ^ 2 * ((1 - r) / (1 + r) * x) - 6 * (r / (1 + r)) ^ 2) +
              15 * (r / (1 + r)) ^ 3) * Real.exp (-x)) =
          ((3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * x) * Real.exp (-x) +
            3 * (1 - r) ^ 2 * (3 * r - 2) * (x ^ 2 * Real.exp (-x)) +
            (1 - r) ^ 3 * (x ^ 3 * Real.exp (-x))) / (1 + r) ^ 3 := by
        have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
        field_simp [h1pr_ne]
        ring
      rw [halg]
      have hc1_le : 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) ≤ 3 * r * (2 * r ^ 2 + 3) := by
        -- Difference is `24 r^3 - 36 r^2 + 36 r - 9 = 3 + (r - 1/2) * (24 (r - 1/2)^2 + 18) ≥ 3`
        have hdiff :
            3 * r * (2 * r ^ 2 + 3) - 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) =
              3 + (r - 1 / 2) * (24 * (r - 1 / 2) ^ 2 + 18) := by ring
        have hnn : 0 ≤ (r - 1 / 2) * (24 * (r - 1 / 2) ^ 2 + 18) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      have h01 :
          (3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * x) * Real.exp (-x) ≤
            3 * r * (2 * r ^ 2 + 3) :=
        affine_linear_mul_exp_neg_le (by positivity) hc1_le hx
      have h2 : x ^ 2 * Real.exp (-x) ≤ (74 / 100 : ℝ) ^ 2 := by
        have hp := pow_mul_exp_neg_le hx 2
        norm_num at hp ⊢
        exact hp
      have h3 : x ^ 3 * Real.exp (-x) ≤ (111 / 100 : ℝ) ^ 3 := by
        have hp := pow_mul_exp_neg_le hx 3
        norm_num at hp ⊢
        exact hp
      have hcoef2_nn : 0 ≤ 3 * (1 - r) ^ 2 * (3 * r - 2) :=
        mul_nonneg (by positivity) (by linarith)
      have hcoef3_nn : 0 ≤ (1 - r) ^ 3 := by positivity
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add h01 (mul_le_mul_of_nonneg_left h2 hcoef2_nn))
          (mul_le_mul_of_nonneg_left h3 hcoef3_nn))
        (by positivity)
    calc
      (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) * Real.exp (-L ^ 2 / (1 + r)) *
          ((μ ^ 6 - 6 * μ ^ 4 + 9 * μ ^ 2) +
            (15 * a ^ 2 * μ ^ 4 - 36 * a ^ 2 * μ ^ 2 + 9 * a ^ 2) +
            3 * (15 * a ^ 4 * μ ^ 2 - 6 * a ^ 4) + 15 * a ^ 6)
          = (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) *
              (((μ ^ 6 - 6 * μ ^ 4 + 9 * μ ^ 2) +
                (15 * a ^ 2 * μ ^ 4 - 36 * a ^ 2 * μ ^ 2 + 9 * a ^ 2) +
                3 * (15 * a ^ 4 * μ ^ 2 - 6 * a ^ 4) + 15 * a ^ 6) *
                Real.exp (-L ^ 2 / (1 + r))) := by ring
      _ ≤ (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) *
            ((3 * r * (2 * r ^ 2 + 3) +
              3 * (1 - r) ^ 2 * (3 * r - 2) * (74 / 100) ^ 2 +
              (1 - r) ^ 3 * (111 / 100) ^ 3) / (1 + r) ^ 3) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)

end

end TruthMines.RealGrothendieckConstant
