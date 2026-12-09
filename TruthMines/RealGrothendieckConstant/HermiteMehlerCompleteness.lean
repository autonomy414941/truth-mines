import TruthMines.RealGrothendieckConstant.HermiteMehlerExpansion

/-!
# Multivariate Tensor Hermite `L²`-Completeness on Multi-Stream Gaussian Space

Building on `HermiteMehlerExpansion.lean`, this module establishes the complete orthonormal
`HilbertBasis` structure of the `(1 + mAux)`-variable tensor Hermite polynomials in
`Lp ℝ 2 (multiStreamStdGaussian mAux)`:

1. **`L²` Orthonormality and Monomial Span** (`tensorHermiteLp`, `inner_tensorHermiteLp`,
   `orthonormal_tensorHermiteLp`):
   Every multivariate monomial `w^a ∏_r x_r^{b_r}` lies in the finite linear span of
   `Ψ_{j, β}`, so orthogonality to all `tensorHermiteLp` implies orthogonality to all polynomials
   and hence to all powers `⟪z, t⟫^n` on `EuclideanSpace ℝ (Fin (mAux + 1))`.

2. **Characteristic-Function Uniqueness and Hilbert Basis Completeness** (`tensorHermiteBasis`):
   Dominating the exponential Taylor series in `L¹(stdGaussian)` via Cauchy-Schwarz against
   `exp |⟪z, t⟫| ∈ L²(stdGaussian)` and applying `MeasureTheory.Measure.ext_of_charFun` to the
   positive and negative parts `g⁺ dγ` and `g⁻ dγ`, any `L²` function orthogonal to all
   `tensorHermiteLp` vanishes almost everywhere.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section

/-! ## Tensor Hermite Orthonormality and Monomial Span -/

/-- Element of `Lp ℝ 2 (multiStreamStdGaussian mAux)` attached to `tensorHermite jb`. -/
def tensorHermiteLp {mAux : ℕ} (jb : ℕ × (Fin mAux → ℕ)) :
    Lp ℝ 2 (multiStreamStdGaussian mAux) :=
  (memLp_tensorHermite jb).toLp (tensorHermite jb)

lemma inner_tensorHermiteLp {mAux : ℕ} (jb₁ jb₂ : ℕ × (Fin mAux → ℕ)) :
    ⟪(@tensorHermiteLp mAux) jb₁, (@tensorHermiteLp mAux) jb₂⟫ =
      if jb₁ = jb₂ then 1 else 0 := by
  rw [L2.inner_def]
  have h1 : ∀ᵐ wx ∂(multiStreamStdGaussian mAux),
      (@tensorHermiteLp mAux jb₁) wx = tensorHermite jb₁ wx :=
    (memLp_tensorHermite jb₁).coeFn_toLp
  have h2 : ∀ᵐ wx ∂(multiStreamStdGaussian mAux),
      (@tensorHermiteLp mAux jb₂) wx = tensorHermite jb₂ wx :=
    (memLp_tensorHermite jb₂).coeFn_toLp
  have hae :
      (fun wx => ⟪(@tensorHermiteLp mAux jb₁) wx, (@tensorHermiteLp mAux jb₂) wx⟫)
        =ᵐ[multiStreamStdGaussian mAux]
      fun wx => tensorHermite jb₁ wx * tensorHermite jb₂ wx := by
    filter_upwards [h1, h2] with wx hw1 hw2
    rw [hw1, hw2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  rw [integral_congr_ae hae]
  exact integral_tensorHermite_mul_tensorHermite jb₁ jb₂

lemma orthonormal_tensorHermiteLp (mAux : ℕ) :
    Orthonormal ℝ (@tensorHermiteLp mAux) := by
  rw [orthonormal_iff_ite]
  intro jb₁ jb₂
  exact inner_tensorHermiteLp jb₁ jb₂

private lemma exists_pow_eq_sum_normHermite :
    ∀ k : ℕ, ∃ c : ℕ → ℝ, ∀ x : ℝ,
      x ^ k = ∑ j ∈ Finset.range (k + 1), c j * normHermite j x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | k
      · refine ⟨fun _ => 1, fun x => ?_⟩
        simp [normHermite]
      · let R : Polynomial ℝ := Polynomial.X ^ (k + 1) - realHermite (k + 1)
        have hR_coeff_top : R.coeff (k + 1) = 0 := by
          dsimp [R]
          have hlead : (realHermite (k + 1)).coeff (k + 1) = 1 := by
            have hm := monic_realHermite (k + 1)
            rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, natDegree_realHermite] at hm
            exact hm
          simp [hlead]
        have hR_eval : ∀ x : ℝ, R.eval x = ∑ m ∈ Finset.range (k + 1), R.coeff m * x ^ m := by
          intro x
          have hle : R.natDegree ≤ k + 1 := by
            dsimp [R]
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> simp
          rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hle (Nat.lt_succ_self _)),
            Finset.sum_range_succ, hR_coeff_top, zero_mul, add_zero]
        choose cm hcm using fun (m : Fin (k + 1)) => ih m.1 m.2
        refine ⟨fun j =>
          (if j = k + 1 then √((k + 1).factorial : ℝ) else 0) +
            ∑ m : Fin (k + 1), (if j ≤ m.1 then R.coeff m.1 * cm m j else 0), fun x => ?_⟩
        have hH : (realHermite (k + 1)).eval x =
            √((k + 1).factorial : ℝ) * normHermite (k + 1) x := by
          unfold normHermite
          have hpos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
        have hsplit : x ^ (k + 1) = (realHermite (k + 1)).eval x + R.eval x := by
          dsimp [R]; simp [Polynomial.eval_sub]
        rw [hsplit, hH, hR_eval]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_range_succ]
          have h0 : ∑ j ∈ Finset.range (k + 1),
              (if j = k + 1 then √((k + 1).factorial : ℝ) else 0) * normHermite j x = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hj)), zero_mul]
          rw [h0, zero_add, ite_eq_left rfl]
        · rw [← Fin.sum_univ_eq_sum_range (fun m => R.coeff m * x ^ m) (k + 1)]
          have hrhs :
              (∑ j ∈ Finset.range (k + 1 + 1),
                (∑ m : Fin (k + 1), if j ≤ m.1 then R.coeff m.1 * cm m j else 0) * normHermite j x) =
                ∑ m : Fin (k + 1), ∑ j ∈ Finset.range (k + 1 + 1),
                  (if j ≤ m.1 then R.coeff m.1 * cm m j else 0) * normHermite j x := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
          rw [hrhs]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hcm m x, Finset.mul_sum]
          have hsub : Finset.range (m.1 + 1) ⊆ Finset.range (k + 1 + 1) :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [ite_eq_left hjm]; ring
          · intro j _ hnot
            have hjm : ¬(j ≤ m.1) := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
            rw [ite_eq_right hjm, zero_mul]

private lemma integrable_tensorHermite_mul_lp {mAux : ℕ}
    (jb : ℕ × (Fin mAux → ℕ)) (g : Lp ℝ 2 (multiStreamStdGaussian mAux)) :
    Integrable (fun wx => tensorHermite jb wx * g wx) (multiStreamStdGaussian mAux) :=
  (memLp_tensorHermite jb).integrable_mul (Lp.memLp g)

private lemma integral_monomial_mul_eq_zero_of_hermite_ortho {mAux : ℕ}
    (g : Lp ℝ 2 (multiStreamStdGaussian mAux))
    (hortho : ∀ jb : ℕ × (Fin mAux → ℕ),
      (∫ wx, tensorHermite jb wx * g wx ∂(multiStreamStdGaussian mAux)) = 0)
    (a : ℕ) (b : Fin mAux → ℕ) :
    (∫ wx, (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx
      ∂(multiStreamStdGaussian mAux)) = 0 := by
  rcases exists_pow_eq_sum_normHermite a with ⟨c₀, hc₀⟩
  choose cr hcr using fun r : Fin mAux => exists_pow_eq_sum_normHermite (b r)
  let S : Finset (Fin mAux → ℕ) := Fintype.piFinset fun r => Finset.range (b r + 1)
  have hexpand : ∀ wx : ℝ × (Fin mAux → ℝ),
      (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx =
        ∑ j ∈ Finset.range (a + 1), ∑ β ∈ S,
          (c₀ j * ∏ r : Fin mAux, cr r (β r)) * (tensorHermite (j, β) wx * g wx) := by
    intro wx
    rw [hc₀ wx.1]
    have hprod : (∏ r : Fin mAux, (wx.2 r) ^ (b r)) =
        ∑ β ∈ S, ∏ r : Fin mAux, (cr r (β r) * normHermite (β r) (wx.2 r)) := by
      conv_lhs =>
        arg 2; ext r; rw [hcr r (wx.2 r)]
      exact Finset.prod_univ_sum (fun r => Finset.range (b r + 1))
        (fun r k => cr r k * normHermite k (wx.2 r))
    rw [hprod, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    dsimp [tensorHermite]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun β _ =>
      (integrable_tensorHermite_mul_lp (j, β) g).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun β _ =>
    (integrable_tensorHermite_mul_lp (j, β) g).const_mul _]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [integral_const_mul, hortho (j, β), mul_zero]

/-! ## Characteristic-Function Completeness Proof (`tensorHermiteBasis`) -/

private lemma integrable_and_integral_monomial_zero {mAux : ℕ}
    (g : Lp ℝ 2 (multiStreamStdGaussian mAux))
    (hortho : ∀ jb : ℕ × (Fin mAux → ℕ),
      (∫ wx, tensorHermite jb wx * g wx ∂(multiStreamStdGaussian mAux)) = 0)
    (a : ℕ) (b : Fin mAux → ℕ) :
    Integrable (fun wx => (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx)
        (multiStreamStdGaussian mAux) ∧
      (∫ wx, (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx
        ∂(multiStreamStdGaussian mAux)) = 0 := by
  refine ⟨?_, integral_monomial_mul_eq_zero_of_hermite_ortho g hortho a b⟩
  rcases exists_pow_eq_sum_normHermite a with ⟨c₀, hc₀⟩
  choose cr hcr using fun r : Fin mAux => exists_pow_eq_sum_normHermite (b r)
  let S : Finset (Fin mAux → ℕ) := Fintype.piFinset fun r => Finset.range (b r + 1)
  have hexpand :
      (fun wx : ℝ × (Fin mAux → ℝ) => (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx) =
        fun wx => ∑ j ∈ Finset.range (a + 1), ∑ β ∈ S,
          (c₀ j * ∏ r : Fin mAux, cr r (β r)) * (tensorHermite (j, β) wx * g wx) := by
    ext wx
    rw [hc₀ wx.1]
    have hprod : (∏ r : Fin mAux, (wx.2 r) ^ (b r)) =
        ∑ β ∈ S, ∏ r : Fin mAux, (cr r (β r) * normHermite (β r) (wx.2 r)) := by
      conv_lhs =>
        arg 2; ext r; rw [hcr r (wx.2 r)]
      exact Finset.prod_univ_sum (fun r => Finset.range (b r + 1))
        (fun r k => cr r k * normHermite k (wx.2 r))
    rw [hprod, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    dsimp [tensorHermite]
    rw [Finset.prod_mul_distrib]
    ring
  rw [hexpand]
  exact integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun β _ =>
      (integrable_tensorHermite_mul_lp (j, β) g).const_mul _

private lemma prod_pow_update_succ {mAux : ℕ} (x : Fin mAux → ℝ)
    (b : Fin mAux → ℕ) (s : Fin mAux) :
    x s * (∏ r : Fin mAux, (x r) ^ (b r)) =
      ∏ r : Fin mAux, (x r) ^ (Function.update b s (b s + 1) r) := by
  have hmem : s ∈ (Finset.univ : Finset (Fin mAux)) := Finset.mem_univ s
  rw [← Finset.mul_prod_erase Finset.univ (fun r => (x r) ^ (b r)) hmem,
    ← Finset.mul_prod_erase Finset.univ
      (fun r => (x r) ^ (Function.update b s (b s + 1) r)) hmem]
  rw [Function.update_self, pow_succ']
  have hrest :
      (∏ r ∈ Finset.univ.erase s, (x r) ^ (b r)) =
        ∏ r ∈ Finset.univ.erase s, (x r) ^ (Function.update b s (b s + 1) r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [hrest, ← mul_assoc]

private lemma integrable_and_integral_linear_pow_monomial_zero {mAux : ℕ}
    (g : Lp ℝ 2 (multiStreamStdGaussian mAux))
    (hortho : ∀ jb : ℕ × (Fin mAux → ℕ),
      (∫ wx, tensorHermite jb wx * g wx ∂(multiStreamStdGaussian mAux)) = 0)
    (t₀ : ℝ) (tr : Fin mAux → ℝ) :
    ∀ (n a : ℕ) (b : Fin mAux → ℕ),
      Integrable
          (fun wx =>
            (t₀ * wx.1 + ∑ s : Fin mAux, tr s * wx.2 s) ^ n *
              (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx)
          (multiStreamStdGaussian mAux) ∧
        (∫ wx,
            (t₀ * wx.1 + ∑ s : Fin mAux, tr s * wx.2 s) ^ n *
              (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx
            ∂(multiStreamStdGaussian mAux)) = 0
  | 0, a, b => by
      simpa using integrable_and_integral_monomial_zero g hortho a b
  | n + 1, a, b => by
      let L : ℝ × (Fin mAux → ℝ) → ℝ := fun wx => t₀ * wx.1 + ∑ s : Fin mAux, tr s * wx.2 s
      have ih0 := integrable_and_integral_linear_pow_monomial_zero g hortho t₀ tr n (a + 1) b
      have ihs : ∀ s : Fin mAux, _ := fun s =>
        integrable_and_integral_linear_pow_monomial_zero g hortho t₀ tr n a
          (Function.update b s (b s + 1))
      have hdecomp :
          (fun wx : ℝ × (Fin mAux → ℝ) =>
            L wx ^ (n + 1) * (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx) =
          fun wx =>
            t₀ * (L wx ^ n * (wx.1 ^ (a + 1) * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx) +
              ∑ s : Fin mAux,
                tr s * (L wx ^ n *
                  (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (Function.update b s (b s + 1) r)) *
                  g wx) := by
        ext wx
        have h1 : L wx ^ (n + 1) * (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx =
            (t₀ * wx.1) * (L wx ^ n * (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx) +
              (∑ s : Fin mAux, tr s * wx.2 s) *
                (L wx ^ n * (wx.1 ^ a * ∏ r : Fin mAux, (wx.2 r) ^ (b r)) * g wx) := by
          dsimp [L]; rw [pow_succ']; ring
        rw [h1, Finset.sum_mul]
        congr 1
        · rw [pow_succ']; ring
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [← prod_pow_update_succ wx.2 b s]
          ring
      change Integrable (fun wx => L wx ^ (n + 1) * (wx.1 ^ a * ∏ r, (wx.2 r) ^ (b r)) * g wx) _ ∧
        (∫ wx, L wx ^ (n + 1) * (wx.1 ^ a * ∏ r, (wx.2 r) ^ (b r)) * g wx ∂_) = 0
      rw [hdecomp]
      have hint_left := ih0.1.const_mul t₀
      have hint_right := integrable_finsetSum Finset.univ fun s _ => (ihs s).1.const_mul (tr s)
      refine ⟨hint_left.add hint_right, ?_⟩
      rw [integral_add hint_left hint_right, integral_const_mul, ih0.2, mul_zero, zero_add,
        integral_finsetSum Finset.univ fun s _ => (ihs s).1.const_mul (tr s)]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [integral_const_mul, (ihs s).2, mul_zero]

private def euclidMultiStreamEquiv (mAux : ℕ) :
    EuclideanSpace ℝ (Fin (mAux + 1)) ≃ᵐ ℝ × (Fin mAux → ℝ) :=
  (EuclideanSpace.equiv (Fin (mAux + 1)) ℝ).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (mAux + 1) => ℝ) 0)

private lemma euclidMultiStreamEquiv_apply {mAux : ℕ}
    (z : EuclideanSpace ℝ (Fin (mAux + 1))) :
    euclidMultiStreamEquiv mAux z = (z.ofLp 0, fun r : Fin mAux => z.ofLp r.succ) := by
  rfl

private lemma map_euclidMultiStreamEquiv_stdGaussian (mAux : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (mAux + 1)))).map (euclidMultiStreamEquiv mAux) =
      multiStreamStdGaussian mAux := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin (mAux + 1)),
    Measure.map_map (euclidMultiStreamEquiv mAux).measurable (by fun_prop)]
  have hcomp :
      (euclidMultiStreamEquiv mAux ∘ (WithLp.toLp 2 : (Fin (mAux + 1) → ℝ) → _)) =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (mAux + 1) => ℝ) 0 := by
    ext f <;> rfl
  rw [hcomp]
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (mAux + 1) => gaussianReal 0 1) 0).map_eq

private lemma integrable_exp_mul_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * x)) (gaussianReal 0 1) := by
  have hne : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero 0 hne,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hdom : Integrable (fun x : ℝ =>
      ((√(2 * π))⁻¹ * Real.exp (c ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [toReal_gaussianPDF, Real.norm_eq_abs]
  dsimp [gaussianPDFReal]
  simp only [mul_one, sub_zero]
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)))]
  have hquad : c * x + (-x ^ 2 / 2) ≤ c ^ 2 + (-(1 / 4 : ℝ) * x ^ 2) := by
    nlinarith [sq_nonneg (x / 2 - c), sq_nonneg x]
  calc
    Real.exp (c * x) * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (√(2 * π))⁻¹ * Real.exp (c * x + (-x ^ 2 / 2)) := by
          rw [Real.exp_add]; ring
    _ ≤ (√(2 * π))⁻¹ * Real.exp (c ^ 2 + (-(1 / 4 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = ((√(2 * π))⁻¹ * Real.exp (c ^ 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [Real.exp_add]; ring

private lemma memLp_exp_abs_inner_stdGaussian {d : ℕ}
    (t : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) => Real.exp |⟪z, t⟫|)
      2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmeas : Measurable (fun z : E => Real.exp |⟪z, t⟫|) :=
    Real.continuous_exp.measurable.comp
      (continuous_abs.measurable.comp (continuous_id.inner continuous_const).measurable)
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr ?_
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    let u : E := ‖t‖⁻¹ • t
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
    have hmap := map_inner_stdGaussian_eq_gaussianReal u hu
    have hint_pos : Integrable (fun z : E => Real.exp ((2 * ‖t‖) * ⟪u, z⟫)) (stdGaussian E) := by
      have h1 : Integrable (fun x : ℝ => Real.exp ((2 * ‖t‖) * x))
          ((stdGaussian E).map (fun z : E => ⟪u, z⟫)) := by
        rw [hmap]; exact integrable_exp_mul_gaussianReal (2 * ‖t‖)
      exact h1.comp_measurable (innerSL ℝ u).continuous.measurable
    have hint_neg : Integrable (fun z : E => Real.exp ((-2 * ‖t‖) * ⟪u, z⟫)) (stdGaussian E) := by
      have h1 : Integrable (fun x : ℝ => Real.exp ((-2 * ‖t‖) * x))
          ((stdGaussian E).map (fun z : E => ⟪u, z⟫)) := by
        rw [hmap]; exact integrable_exp_mul_gaussianReal (-2 * ‖t‖)
      exact h1.comp_measurable (innerSL ℝ u).continuous.measurable
    refine (hint_pos.add hint_neg).mono' (hmeas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← Real.exp_add]
    have hinner : ⟪z, t⟫ = ‖t‖ * ⟪u, z⟫ := by
      dsimp [u]
      rw [real_inner_smul_left, real_inner_comm t z]
      field_simp [ne_of_gt hnorm_pos]
    rw [Pi.add_apply, hinner]
    rcases le_total 0 ⟪u, z⟫ with huz | huz
    · have h1 : 0 ≤ ‖t‖ * ⟪u, z⟫ := mul_nonneg (le_of_lt hnorm_pos) huz
      rw [abs_of_nonneg h1]
      have harg : ‖t‖ * ⟪u, z⟫ + ‖t‖ * ⟪u, z⟫ = (2 * ‖t‖) * ⟪u, z⟫ := by ring
      rw [harg]
      linarith [Real.exp_pos ((-2 * ‖t‖) * ⟪u, z⟫)]
    · have h1 : ‖t‖ * ⟪u, z⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hnorm_pos) huz
      rw [abs_of_nonpos h1]
      have harg : -(‖t‖ * ⟪u, z⟫) + -(‖t‖ * ⟪u, z⟫) = (-2 * ‖t‖) * ⟪u, z⟫ := by ring
      rw [harg]
      linarith [Real.exp_pos ((2 * ‖t‖) * ⟪u, z⟫)]

private lemma tsum_pow_div_factorial_eq_rexp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma hasSum_cexp_div_factorial (w : ℂ) :
    HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) w).hasSum

private lemma integral_mul_cexp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {φ : Ω → ℝ} (hg_meas : Measurable g) (hφ_meas : Measurable φ)
    (hg_memLp : MemLp g 2 μ) (hexp_memLp : MemLp (fun z => Real.exp |φ z|) 2 μ)
    (hpow : ∀ n : ℕ, (∫ z, φ z ^ n * g z ∂μ) = 0) :
    (∫ z, (g z : ℂ) * Complex.exp (↑(φ z) * Complex.I) ∂μ) = 0 := by
  let term : ℕ → Ω → ℂ := fun n z =>
    (g z : ℂ) * ((↑(φ z) * Complex.I) ^ n / (n.factorial : ℂ))
  let partSum : ℕ → Ω → ℂ := fun N z => ∑ n ∈ Finset.range N, term n z
  have hpow_zero : ∀ n : ℕ, (∫ z, term n z ∂μ) = 0 := by
    intro n
    have hfactor : term n =
        fun z => ((Complex.I ^ n / (n.factorial : ℂ)) : ℂ) * (((φ z ^ n * g z : ℝ) : ℂ)) := by
      ext z; dsimp [term]; push_cast; rw [mul_pow]; ring
    rw [hfactor, integral_const_mul, integral_complex_ofReal, hpow n, Complex.ofReal_zero, mul_zero]
  have hinner_meas : Measurable (fun z : Ω => (φ z : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp hφ_meas).mul_const Complex.I
  have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n =>
    (Complex.continuous_ofReal.measurable.comp hg_meas).mul
      ((hinner_meas.pow_const n).div_const (n.factorial : ℂ))
  have hdom_int : Integrable (fun z : Ω => |g z| * Real.exp |φ z|) μ :=
    (hg_memLp.norm.integrable_mul hexp_memLp).congr
      (Filter.Eventually.of_forall fun z => by simp [Pi.mul_apply, Real.norm_eq_abs])
  have hpart_int : ∀ N : ℕ, (∫ z, partSum N z ∂μ) = 0 := by
    intro N
    have hterm_int : ∀ n ∈ Finset.range N, Integrable (term n) μ := by
      intro n _
      refine hdom_int.mono' (hterm_meas n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      dsimp [term]
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast]
      have hle : |φ z| ^ n / (n.factorial : ℝ) ≤ Real.exp |φ z| := by
        rw [← tsum_pow_div_factorial_eq_rexp]
        exact (Real.summable_pow_div_factorial |φ z|).le_tsum n
          (fun k _ => div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    dsimp [partSum]
    rw [integral_finsetSum _ hterm_int]
    exact Finset.sum_eq_zero fun n _ => hpow_zero n
  have htend := tendsto_integral_of_dominated_convergence
    (F := partSum) (f := fun z => (g z : ℂ) * Complex.exp (↑(φ z) * Complex.I))
    (bound := fun z => |g z| * Real.exp |φ z|)
    (fun N => (Finset.measurable_sum (Finset.range N) fun n _ => hterm_meas n).aestronglyMeasurable)
    hdom_int
    (fun N => Filter.Eventually.of_forall fun z => by
      dsimp [partSum]
      refine (norm_sum_le _ _).trans ?_
      have hnorm : (∑ n ∈ Finset.range N, ‖term n z‖) =
          |g z| * ∑ n ∈ Finset.range N, |φ z| ^ n / (n.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp [term]
        rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast]
      rw [hnorm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← tsum_pow_div_factorial_eq_rexp]
      exact (Real.summable_pow_div_factorial |φ z|).sum_le_tsum (Finset.range N)
        (fun k _ => div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)))
    (Filter.Eventually.of_forall fun z => by
      have hsum := (hasSum_cexp_div_factorial (↑(φ z) * Complex.I)).tendsto_sum_nat
      have hmul := tendsto_const_nhds (x := (g z : ℂ)).mul hsum
      simpa only [partSum, term, Finset.mul_sum] using hmul)
  simp_rw [hpart_int] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma ae_eq_zero_of_integral_inner_pow_eq_zero {d : ℕ}
    {gE : EuclideanSpace ℝ (Fin d) → ℝ} (hgE_meas : Measurable gE)
    (hgE_memLp : MemLp gE 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hpow : ∀ (t : EuclideanSpace ℝ (Fin d)) (n : ℕ),
      (∫ z, ⟪z, t⟫ ^ n * gE z ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = 0) :
    gE =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] 0 := by
  have hgE_int : Integrable gE (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    hgE_memLp.integrable one_le_two
  have hPos_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) => max (gE z) 0) :=
    hgE_meas.max measurable_const
  have hNeg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) => max (-gE z) 0) :=
    hgE_meas.neg.max measurable_const
  have hfPos_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (max (gE z) 0)) :=
    ENNReal.measurable_ofReal.comp hPos_meas
  have hfNeg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (max (-gE z) 0)) :=
    ENNReal.measurable_ofReal.comp hNeg_meas
  have hPos_int : Integrable (fun z => max (gE z) 0) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine hgE_int.norm.mono' hPos_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hNeg_int : Integrable (fun z => max (-gE z) 0) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine hgE_int.norm.mono' hNeg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hPos_fin :
      (∫⁻ z, ENNReal.ofReal (max (gE z) 0) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ≠ ∞ :=
    ne_of_lt ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hPos_int.2)
  have hNeg_fin :
      (∫⁻ z, ENNReal.ofReal (max (-gE z) 0) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ≠ ∞ :=
    ne_of_lt ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hNeg_int.2)
  have : IsFiniteMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun z => ENNReal.ofReal (max (gE z) 0)) :=
    isFiniteMeasure_withDensity hPos_fin
  have : IsFiniteMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun z => ENNReal.ofReal (max (-gE z) 0)) :=
    isFiniteMeasure_withDensity hNeg_fin
  have hchar_eq :
      MeasureTheory.charFun
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun z => ENNReal.ofReal (max (gE z) 0)) =
      MeasureTheory.charFun
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun z => ENNReal.ofReal (max (-gE z) 0)) := by
    ext t
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
      integral_withDensity_eq_integral_toReal_smul hfPos_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hfNeg_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hexp_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) => Complex.exp (↑⟪z, t⟫ * Complex.I)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).measurable
    have hint_cp : Integrable
        (fun z => (ENNReal.ofReal (max (gE z) 0)).toReal • Complex.exp (↑⟪z, t⟫ * Complex.I))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      refine hPos_int.norm.mono'
        ((ENNReal.measurable_toReal.comp hfPos_meas).smul hexp_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [ENNReal.toReal_ofReal (le_max_right _ _), norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hint_cn : Integrable
        (fun z => (ENNReal.ofReal (max (-gE z) 0)).toReal • Complex.exp (↑⟪z, t⟫ * Complex.I))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      refine hNeg_int.norm.mono'
        ((ENNReal.measurable_toReal.comp hfNeg_meas).smul hexp_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [ENNReal.toReal_ofReal (le_max_right _ _), norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← sub_eq_zero, ← integral_sub hint_cp hint_cn]
    have hdiff :
        (fun z : EuclideanSpace ℝ (Fin d) =>
          (ENNReal.ofReal (max (gE z) 0)).toReal • Complex.exp (↑⟪z, t⟫ * Complex.I) -
            (ENNReal.ofReal (max (-gE z) 0)).toReal • Complex.exp (↑⟪z, t⟫ * Complex.I)) =
        fun z => (gE z : ℂ) * Complex.exp (↑⟪z, t⟫ * Complex.I) := by
      ext z
      rw [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)]
      have hreal : max (gE z) 0 - max (-gE z) 0 = gE z := by
        rcases le_total 0 (gE z) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      rw [Complex.real_smul, Complex.real_smul, ← sub_mul, ← Complex.ofReal_sub, hreal]
    rw [hdiff]
    exact integral_mul_cexp_eq_zero hgE_meas (continuous_id.inner continuous_const).measurable
      hgE_memLp (memLp_exp_abs_inner_stdGaussian t) (hpow t)
  have hμ_eq := MeasureTheory.Measure.ext_of_charFun hchar_eq
  have hf_ae :=
    (withDensity_eq_iff_of_sigmaFinite hfPos_meas.aemeasurable hfNeg_meas.aemeasurable).mp hμ_eq
  filter_upwards [hf_ae] with z hz
  have hreal : max (gE z) 0 = max (-gE z) 0 := by
    have h1 := congrArg ENNReal.toReal hz
    rwa [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at h1
  rcases le_total 0 (gE z) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith)] at hreal; exact hreal
  · rw [max_eq_right h0, max_eq_left (by linarith)] at hreal; change gE z = 0; linarith

private lemma orthogonal_span_tensorHermiteLp_eq_bot (mAux : ℕ) :
    (Submodule.span ℝ (Set.range (@tensorHermiteLp mAux)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hortho : ∀ jb : ℕ × (Fin mAux → ℕ),
      (∫ wx, tensorHermite jb wx * g wx ∂(multiStreamStdGaussian mAux)) = 0 := by
    intro jb
    have hmem : (@tensorHermiteLp mAux) jb ∈
        Submodule.span ℝ (Set.range (@tensorHermiteLp mAux)) :=
      Submodule.subset_span ⟨jb, rfl⟩
    have hinner : ⟪(@tensorHermiteLp mAux) jb, g⟫ = 0 :=
      (Submodule.mem_orthogonal
        (Submodule.span ℝ (Set.range (@tensorHermiteLp mAux))) g).mp hg _ hmem
    rw [L2.inner_def] at hinner
    have hae :
        (fun wx => ⟪(@tensorHermiteLp mAux jb) wx, g wx⟫) =ᵐ[multiStreamStdGaussian mAux]
          fun wx => tensorHermite jb wx * g wx := by
      unfold tensorHermiteLp
      filter_upwards [(memLp_tensorHermite jb).coeFn_toLp] with wx hwx
      rw [hwx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      ring
    rwa [integral_congr_ae hae] at hinner
  let g₀ : ℝ × (Fin mAux → ℝ) → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg₀_ae : (g : ℝ × (Fin mAux → ℝ) → ℝ) =ᵐ[multiStreamStdGaussian mAux] g₀ :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg₀_memLp : MemLp g₀ 2 (multiStreamStdGaussian mAux) := (Lp.memLp g).ae_eq hg₀_ae
  have hgE_meas : Measurable (g₀ ∘ euclidMultiStreamEquiv mAux) :=
    hg₀_meas.comp (euclidMultiStreamEquiv mAux).measurable
  have hgE_memLp : MemLp (g₀ ∘ euclidMultiStreamEquiv mAux) 2
      (stdGaussian (EuclideanSpace ℝ (Fin (mAux + 1)))) := by
    have hm : MemLp g₀ 2
        ((stdGaussian (EuclideanSpace ℝ (Fin (mAux + 1)))).map (euclidMultiStreamEquiv mAux)) := by
      rwa [map_euclidMultiStreamEquiv_stdGaussian mAux]
    exact hm.comp_of_map (euclidMultiStreamEquiv mAux).measurable.aemeasurable
  have hgE_zero : (g₀ ∘ euclidMultiStreamEquiv mAux) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin (mAux + 1)))] 0 := by
    refine ae_eq_zero_of_integral_inner_pow_eq_zero hgE_meas hgE_memLp (fun t n => ?_)
    have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin (mAux + 1)),
        ⟪z, t⟫ =
          t.ofLp 0 * (euclidMultiStreamEquiv mAux z).1 +
            ∑ s : Fin mAux, t.ofLp s.succ * (euclidMultiStreamEquiv mAux z).2 s := by
      intro z
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp [euclidMultiStreamEquiv_apply]
    have hcomp :
        (fun z : EuclideanSpace ℝ (Fin (mAux + 1)) => ⟪z, t⟫ ^ n * (g₀ ∘ euclidMultiStreamEquiv mAux) z) =
        fun z =>
          (fun wx : ℝ × (Fin mAux → ℝ) =>
            (t.ofLp 0 * wx.1 + ∑ s : Fin mAux, t.ofLp s.succ * wx.2 s) ^ n * g₀ wx)
            (euclidMultiStreamEquiv mAux z) := by
      ext z; dsimp; rw [hinner_eq z]
    have hmeas_poly : Measurable
        (fun wx : ℝ × (Fin mAux → ℝ) =>
          (t.ofLp 0 * wx.1 + ∑ s : Fin mAux, t.ofLp s.succ * wx.2 s) ^ n * g₀ wx) := by
      refine ((Measurable.add (measurable_const.mul measurable_fst) ?_).pow_const n).mul hg₀_meas
      exact Finset.measurable_sum Finset.univ fun s _ =>
        measurable_const.mul ((measurable_pi_apply s).comp measurable_snd)
    rw [hcomp,
      ← integral_map (euclidMultiStreamEquiv mAux).measurable.aemeasurable hmeas_poly.aestronglyMeasurable,
      map_euclidMultiStreamEquiv_stdGaussian mAux]
    have hae_g :
        (fun wx : ℝ × (Fin mAux → ℝ) =>
          (t.ofLp 0 * wx.1 + ∑ s : Fin mAux, t.ofLp s.succ * wx.2 s) ^ n * g₀ wx)
          =ᵐ[multiStreamStdGaussian mAux]
        fun wx =>
          (t.ofLp 0 * wx.1 + ∑ s : Fin mAux, t.ofLp s.succ * wx.2 s) ^ n *
            (wx.1 ^ 0 * ∏ r : Fin mAux, (wx.2 r) ^ (0 : ℕ)) * g wx := by
      filter_upwards [hg₀_ae] with wx hwx
      simp [hwx]
    rw [integral_congr_ae hae_g]
    exact (integrable_and_integral_linear_pow_monomial_zero g hortho
      (t.ofLp 0) (fun s => t.ofLp s.succ) n 0 (fun _ => 0)).2
  have hg₀_zero : g₀ =ᵐ[multiStreamStdGaussian mAux] 0 := by
    change ∀ᵐ wx ∂(multiStreamStdGaussian mAux), g₀ wx = 0
    rw [← map_euclidMultiStreamEquiv_stdGaussian mAux]
    exact (ae_map_iff (p := fun wx => g₀ wx = 0)
      (euclidMultiStreamEquiv mAux).measurable.aemeasurable
      (hg₀_meas (measurableSet_singleton 0))).mpr hgE_zero
  exact Lp.ext_iff.mpr (hg₀_ae.trans (hg₀_zero.trans (Lp.coeFn_zero ℝ 2 _).symm))

/-- **Complete Orthonormal Tensor Hermite Hilbert Basis** of
`Lp ℝ 2 (multiStreamStdGaussian mAux)`. -/
def tensorHermiteBasis (mAux : ℕ) :
    HilbertBasis (ℕ × (Fin mAux → ℕ)) ℝ (Lp ℝ 2 (multiStreamStdGaussian mAux)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_tensorHermiteLp mAux)
    (orthogonal_span_tensorHermiteLp_eq_bot mAux)

end

end TruthMines.RealGrothendieckConstant
