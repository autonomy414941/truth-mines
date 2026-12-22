module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactKernelQuadrature
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Positive kernels and their integral quadratic forms

For a compact Hausdorff space with a Borel probability
measure, finite Gram matrix positivity of a continuous kernel implies
positivity of its integral quadratic form. The approximation uses a
continuous partition of unity in the uniform norm, not an atomicity
hypothesis. This also yields product measurability of continuous scalar
kernels without identifying the product sigma field with the Borel sigma
field of the product. The reverse implication uses normalized localizers and
requires the measure to be positive on every nonempty open set.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace Topology

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- A continuous scalar kernel is measurable for the product sigma field,
even when we do not assume the product Borel sigma field is the same. -/
theorem measurable_continuousKernel_prod (K : C(X × X, ℂ)) :
    Measurable (K : X × X → ℂ) := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose s φ _ _ hApprox using fun n => exists_finiteKernelQuadrature K (hε n)
  let A (n : ℕ) (p : X × X) :=
    ∑ i : s n, ∑ j : s n, ((φ n i p.1 * φ n j p.2 : ℝ) : ℂ) * K (i.val,j.val)
  have hA (n : ℕ) : Measurable (A n) := by
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    have h₁ : Measurable (fun p : X × X => φ n i p.1) :=
      (φ n i).continuous.measurable.comp measurable_fst
    have h₂ : Measurable (fun p : X × X => φ n j p.2) :=
      (φ n j).continuous.measurable.comp measurable_snd
    exact (Complex.continuous_ofReal.measurable.comp (h₁.mul h₂)).mul measurable_const
  refine measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 fun p => ?_)
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm, dist_eq_norm]
  exact hApprox n p.1 p.2

/-- Bounded continuous scalar kernels are Bochner integrable for the product
of finite Borel measures, including on non-second-countable spaces. -/
theorem integrable_continuousKernel_prod (K : C(X × X, ℂ)) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (K : X × X → ℂ) (μ.prod ν) :=
  Integrable.of_bound (measurable_continuousKernel_prod K).aestronglyMeasurable ‖K‖
    (Filter.Eventually.of_forall K.norm_coe_le_norm)

private theorem integrable_realKernel_prod (f : C(X × X, ℝ)) :
    Integrable (f : X × X → ℝ) (μ.prod μ) := by
  let K : C(X × X, ℂ) := ⟨fun p => (f p : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h : Measurable (f : X × X → ℝ) :=
    Complex.continuous_re.measurable.comp (measurable_continuousKernel_prod K)
  exact Integrable.of_bound h.aestronglyMeasurable ‖f‖ (Filter.Eventually.of_forall f.norm_coe_le_norm)

theorem isClosed_complexNonneg : IsClosed {z : ℂ | 0 ≤ z} := by
  have he : {z : ℂ | 0 ≤ z} = Complex.re ⁻¹' Ici 0 ∩ Complex.im ⁻¹' {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, mem_singleton_iff,
      Complex.nonneg_iff]
    exact and_congr_right (fun _ => eq_comm)
  rw [he]
  exact (isClosed_Ici.preimage Complex.continuous_re).inter
    (isClosed_singleton.preimage Complex.continuous_im)

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_weightedKernel (F : C(X, ℂ)) (K : C(X × X, ℂ)) :
    Continuous (fun p : X × X => star (F p.1) * K p * F p.2) := by
  fun_prop

private theorem integrable_weightedKernel (F : C(X, ℂ)) (K : C(X × X, ℂ)) :
    Integrable (fun p : X × X => star (F p.1) * K p * F p.2) (μ.prod μ) :=
  integrable_continuousKernel_prod ⟨_, continuous_weightedKernel F K⟩ μ μ

/-- The quadratic test, continuously linear in the kernel for fixed test function. -/
def kernelQuadratic (F : C(X, ℂ)) : C(X × X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun K => ∫ p, star (F p.1) * K p * F p.2 ∂(μ.prod μ)
      map_add' := fun K L => by
        simp only [ContinuousMap.add_apply, mul_add, add_mul]
        exact integral_add (integrable_weightedKernel μ F K) (integrable_weightedKernel μ F L)
      map_smul' := fun c K => by
        change (∫ p : X × X, star (F p.1) * (c * K p) * F p.2 ∂(μ.prod μ)) =
          c * ∫ p : X × X, star (F p.1) * K p * F p.2 ∂(μ.prod μ)
        simp only [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring) }
    (‖F‖ * ‖F‖) (fun K => by
      refine (norm_integral_le_of_norm_le_const (C := (‖F‖ * ‖F‖) * ‖K‖) ?_).trans_eq ?_
      · apply Filter.Eventually.of_forall
        intro p
        simp only [norm_mul, norm_star]
        calc
          ‖F p.1‖ * ‖K p‖ * ‖F p.2‖ = ‖F p.1‖ * ‖F p.2‖ * ‖K p‖ := by ring
          _ ≤ ‖F‖ * ‖F‖ * ‖K p‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul (F.norm_coe_le_norm p.1) (F.norm_coe_le_norm p.2)
              (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (K.norm_coe_le_norm p)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · simp)

theorem kernelQuadratic_apply (F : C(X, ℂ)) (K : C(X × X, ℂ)) :
    kernelQuadratic μ F K = ∫ p, star (F p.1) * K p * F p.2 ∂(μ.prod μ) :=
  rfl

private def quadPiece (L M : C(X, ℝ)) (z : ℂ) : C(X × X, ℂ) :=
  ⟨fun p => (L p.1 : ℂ) * (M p.2 : ℂ) * z, by fun_prop⟩

private theorem kernelQuadratic_quadPiece (F : C(X, ℂ)) (L M : C(X, ℝ)) (k : ℂ) :
    kernelQuadratic μ F (quadPiece L M k) =
      star (∫ x, (L x : ℂ) * F x ∂μ) * k * (∫ x, (M x : ℂ) * F x ∂μ) := by
  rw [kernelQuadratic_apply]
  calc
    _ = k * ∫ p : X × X, star ((L p.1 : ℂ) * F p.1) * ((M p.2 : ℂ) * F p.2) ∂(μ.prod μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      change star (F p.1) * ((L p.1 : ℂ) * (M p.2 : ℂ) * k) * F p.2 = _
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun x => star ((L x : ℂ) * F x))
        (fun x => (M x : ℂ) * F x)]
      simp only [Complex.star_def, integral_conj]
      ring

theorem kernelQuadratic_nonneg_of_gram (K : C(X × X, ℂ))
    (h : ∀ (n : ℕ) (xs : Fin n → X), Matrix.PosSemidef (fun i j => K (xs i, xs j)))
    (F : C(X, ℂ)) : 0 ≤ kernelQuadratic μ F K := by
  classical
  let S : Set (C(X × X, ℂ)) := (kernelQuadratic μ F) ⁻¹' {z : ℂ | 0 ≤ z}
  have hS : IsClosed S := isClosed_complexNonneg.preimage (kernelQuadratic μ F).continuous
  suffices K ∈ closure S by
    rw [hS.closure_eq] at this
    change 0 ≤ kernelQuadratic μ F K at this
    exact this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, φ, _, _, hApprox⟩ := exists_finiteKernelQuadrature K (half_pos hε)
  let L : C(X × X, ℂ) := ∑ i : s, ∑ j : s, quadPiece (φ i) (φ j) (K (i.val,j.val))
  have hL : L ∈ S := by
    change 0 ≤ kernelQuadratic μ F L
    let A : Matrix s s ℂ := fun i j => K (i.val,j.val)
    let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
    have hA : A.PosSemidef := by
      have h' := (h (Fintype.card s) (fun j => (e.symm j).val)).submatrix e
      have hEq : A = Matrix.of (fun i j : s => K (i.val,j.val)) := by
        ext i j
        rfl
      rw [hEq]
      simpa [Matrix.submatrix] using h'
    let z : s → ℂ := fun i => ∫ x, (φ i x : ℂ) * F x ∂μ
    have he : kernelQuadratic μ F L = dotProduct (star z) (A.mulVec z) := by
      simp only [L, map_sum, kernelQuadratic_quadPiece, dotProduct, Matrix.mulVec, Pi.star_apply,
        z, A, Finset.mul_sum, mul_assoc]
    rw [he]
    exact hA.dotProduct_mulVec_nonneg z
  refine ⟨L, hL, ?_⟩
  have hd : dist K L ≤ ε / 2 := by
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
    intro p
    simpa only [L, ContinuousMap.sub_apply, ContinuousMap.sum_apply, quadPiece,
      ContinuousMap.coe_mk, Complex.ofReal_mul] using hApprox p.1 p.2
  linarith

private theorem exists_normalizedBump [μ.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ b : C(X, ℝ), (∀ y, 0 ≤ b y) ∧ (∀ y ∉ U, b y = 0) ∧ (∫ y, b y ∂μ) = 1 := by
  have hd : Disjoint Uᶜ ({x} : Set X) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    rw [Set.mem_singleton_iff.mp hy'] at hy
    exact hy hx
  obtain ⟨b, hzero, hone, hnn⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton hd
  have hbx : b x = 1 := hone (Set.mem_singleton x)
  have hbo : Function.support (b : X → ℝ) ∈ 𝓝 x := by
    apply (isOpen_ne_fun b.continuous continuous_const).mem_nhds
    simp [hbx]
  let m := ∫ y, b y ∂μ
  have hm : 0 < m :=
    (integral_pos_iff_support_of_nonneg (fun y => (hnn y).1)
      (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
      (Measure.measure_pos_of_mem_nhds μ hbo)
  refine ⟨m⁻¹ • b, fun y => mul_nonneg (inv_nonneg.mpr hm.le) (hnn y).1, ?_, ?_⟩
  · intro y hy
    have he : b y = 0 := hzero hy
    simp [he]
  · change (∫ y, m⁻¹ * b y ∂μ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

private def weightedPair (K : C(X × X, ℂ)) (b d : C(X, ℝ)) (p : X × X) : ℂ :=
  ((b p.1 * d p.2 : ℝ) : ℂ) * K p

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_weightedPair (K : C(X × X, ℂ)) (b d : C(X, ℝ)) :
    Continuous (weightedPair K b d) := by
  unfold weightedPair
  fun_prop

private theorem norm_integral_weightedPair_sub_le (K : C(X × X, ℂ)) (b d : C(X, ℝ))
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (hb1 : ∫ x, b x ∂μ = 1) (hd1 : ∫ x, d x ∂μ = 1)
    (k : ℂ) (ε : ℝ) (he : ∀ p : X × X, b p.1 ≠ 0 → d p.2 ≠ 0 → ‖K p - k‖ ≤ ε) :
    ‖(∫ p, weightedPair K b d p ∂(μ.prod μ)) - k‖ ≤ ε := by
  let w : X × X → ℝ := fun p => b p.1 * d p.2
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hIntW : (∫ p, w p ∂(μ.prod μ)) = 1 := by
    change (∫ p : X × X, b p.1 * d p.2 ∂(μ.prod μ)) = 1
    rw [integral_prod_mul, hb1, hd1, one_mul]
  have hct : (∫ p : X × X, (w p : ℂ) * k ∂(μ.prod μ)) = k := by
    rw [integral_mul_const, integral_complex_ofReal, hIntW]
    simp
  rw [← hct, ← integral_sub]
  · have hnorm := norm_integral_le_of_norm_le
      (f := fun p : X × X => weightedPair K b d p - (w p : ℂ) * k)
      (integrable_realKernel_prod μ ⟨_, hw.mul (continuous_const (y := ε))⟩)
      (Filter.Eventually.of_forall (fun p => ?_))
    · exact hnorm.trans_eq (by
        change (∫ p : X × X, w p * ε ∂(μ.prod μ)) = ε
        rw [integral_mul_const, hIntW, one_mul])
    · change ‖(w p : ℂ) * K p - (w p : ℂ) * k‖ ≤ w p * ε
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hb p.1) (hd p.2))]
      by_cases hbx : b p.1 = 0
      · simp [w, hbx]
      by_cases hdy : d p.2 = 0
      · simp [w, hdy]
      exact mul_le_mul_of_nonneg_left (he p hbx hdy) (mul_nonneg (hb p.1) (hd p.2))
  · exact integrable_continuousKernel_prod ⟨_, continuous_weightedPair K b d⟩ μ μ
  · exact integrable_continuousKernel_prod
      ⟨_, (Complex.continuous_ofReal.comp hw).mul continuous_const⟩ μ μ

private theorem gramQuadratic_nonneg_of_kernel [μ.IsOpenPosMeasure]
    (K : C(X × X, ℂ)) (h : ∀ F, 0 ≤ kernelQuadratic μ F K)
    {n : ℕ} (xs : Fin n → X) (z : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, (star (z i) * z j) * K (xs i, xs j) := by
  classical
  let v := ∑ i, ∑ j, (star (z i) * z j) * K (xs i, xs j)
  suffices v ∈ closure {w : ℂ | 0 ≤ w} by
    rw [isClosed_complexNonneg.closure_eq] at this
    change 0 ≤ v at this
    exact this
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  let C : ℝ := ∑ i, ∑ j, ‖star (z i) * z j‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let ε := δ / (C + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨U, hU, hxs, hcontrol⟩ := exists_openKernelNeighborhoods K hε
  choose b hbn hb0 hb1 using fun i => exists_normalizedBump μ (hU (xs i)) (hxs (xs i))
  let F : C(X, ℂ) := ∑ i, z i • (⟨fun x => (b i x : ℂ), by fun_prop⟩ : C(X, ℂ))
  have hF (x : X) : F x = ∑ i, z i * (b i x : ℂ) := by
    simp [F, ContinuousMap.sum_apply, smul_eq_mul]
  let W (i j : Fin n) (p : X × X) :=
    (star (z i) * z j) * weightedPair K (b i) (b j) p
  have hW (i j) : Continuous (W i j) :=
    continuous_const.mul (continuous_weightedPair K (b i) (b j))
  have hpair (p : X × X) : star (F p.1) * K p * F p.2 = ∑ i, ∑ j, W i j p := by
    rw [hF, hF, star_sum]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [W, weightedPair, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
    ring
  let q (i j : Fin n) := ∫ p, weightedPair K (b i) (b j) p ∂(μ.prod μ)
  have hQ : kernelQuadratic μ F K = ∑ i, ∑ j, (star (z i) * z j) * q i j := by
    simp only [kernelQuadratic_apply, hpair]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · simp only [W, q, integral_const_mul]
      · intro j _
        exact integrable_continuousKernel_prod ⟨_, hW i j⟩ μ μ
    · intro i _
      exact integrable_continuousKernel_prod
        ⟨fun p : X × X => ∑ j, W i j p,
          continuous_finsetSum (Finset.univ : Finset (Fin n)) (fun j _ => hW i j)⟩ μ μ
  have hq (i j) : ‖q i j - K (xs i, xs j)‖ ≤ ε := by
    refine norm_integral_weightedPair_sub_le μ K _ _ (hbn i) (hbn j) (hb1 i) (hb1 j) _ _
      (fun p hpi hpj => ?_)
    have hi : p.1 ∈ U (xs i) := by_contra fun hn => hpi (hb0 i _ hn)
    have hj : p.2 ∈ U (xs j) := by_contra fun hn => hpj (hb0 j _ hn)
    exact hcontrol hi hj
  refine ⟨kernelQuadratic μ F K, h F, ?_⟩
  rw [dist_comm, dist_eq_norm, hQ]
  change ‖(∑ i, ∑ j, (star (z i) * z j) * q i j) -
      ∑ i, ∑ j, (star (z i) * z j) * K (xs i, xs j)‖ < δ
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, ‖star (z i) * z j‖ * ε := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hq i j) (norm_nonneg _)
    _ = C * ε := by simp only [← Finset.sum_mul, C]
    _ < δ := by
      dsimp [ε]
      rw [← mul_div_assoc, div_lt_iff₀ (show 0 < C + 1 by positivity)]
      linarith

/-- With full support, integral nonnegativity recovers every finite Gram
matrix, including repeated sample points. -/
theorem gram_posSemidef_of_kernelQuadratic [μ.IsOpenPosMeasure] (K : C(X × X, ℂ))
    (h : ∀ F, 0 ≤ kernelQuadratic μ F K) (n : ℕ) (xs : Fin n → X) :
    Matrix.PosSemidef (fun i j => K (xs i, xs j)) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => K (xs i, xs j)
  change A.PosSemidef
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro v
  let z : Fin n → ℂ := WithLp.ofLp v
  have he : ⟪v, A.toEuclideanLin v⟫_ℂ = ∑ i, ∑ j, (star (z i) * z j) * K (xs i, xs j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, z, A, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℂ := by
    rw [he]
    exact gramQuadratic_nonneg_of_kernel μ K h xs z
  have hp' := Complex.le_def.mp hp
  have hi : (⟪v, A.toEuclideanLin v⟫_ℂ).im = 0 := hp'.2.symm
  have hr : 0 ≤ (⟪v, A.toEuclideanLin v⟫_ℂ).re := hp'.1
  have hswap : ⟪A.toEuclideanLin v, v⟫_ℂ = ⟪v, A.toEuclideanLin v⟫_ℂ := by
    rw [← inner_conj_symm (A.toEuclideanLin v) v]
    apply Complex.ext
    · rfl
    · change -(⟪v, A.toEuclideanLin v⟫_ℂ).im = (⟪v, A.toEuclideanLin v⟫_ℂ).im
      rw [hi, neg_zero]
  rw [hswap]
  exact ⟨Complex.ext (by rfl) (by simpa using hi.symm), hr⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
