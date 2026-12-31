module

public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

/-!
# Minkowski Fractional-Ideal Scaling, Voronoi-Cylinder Covering, and Coprime Trace Split

This module consolidates shared geometry-of-numbers and Dedekind-ideal approximation infrastructure
over algebraic number fields `K`:

1. **Class-Number-Free Minkowski Fractional-Ideal Generator
   (`exists_minkowski_fractionalIdeal_generator`)**:
   Given a finite set `S : Finset (FinitePlace K)`, integer exponents `m_exp : FinitePlace K → ℤ`,
   and positive archimedean targets `M_arch : InfinitePlace K → ℝ`, extracts a nonzero element
   `u : K` in the fractional ideal `∏ v ∈ S, (primeUnitIdeal v) ^ (-m_exp v)` satisfying
   `-m_exp v ≤ ordPlace v u` for `v ∈ S`, `0 ≤ ordPlace v u` for `v ∉ S`, and
   `w u < Real.exp (B_scale - Real.log (M_arch w))` at every infinite place `w`, without invoking
   the class number `h_K` or unit regulator `R_K`.
2. **Basis-Free Voronoi-Cylinder Lattice Approximation (`exists_ringOfIntegers_arch_approx`)
   and Coprime Dedekind Ideal Trace Split (`exists_sIntegral_trace_approx`)**:
   Bounds the Euclidean covering radius of `𝓞 K` inside `mixedEmbedding.euclidean.mixedSpace K`
   by `(4 [K : ℚ])^{[K : ℚ]} √|discr K|` and splits `1 = d₁ + m₁` across coprime prime-power
   ideals to approximate `γ / n` by an `S₀`-integral element `τ` with `n (γ / n - τ) ∈ 𝓞 K`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors ENNReal NNReal
open NumberField MeasureTheory

namespace TruthMines.Core.NumberTheory

/-! ## Section 1: Class-Number-Free Minkowski Fractional-Ideal Scaling -/

/-- **Class-Number-Free Minkowski Fractional-Ideal Generator**:
For any finite set `S : Finset (FinitePlace K)`, integer exponents `m_exp : FinitePlace K → ℤ`,
and positive archimedean scale factors `M_arch : InfinitePlace K → ℝ`, there exists a nonzero
element `u : K` in the fractional ideal `∏ v ∈ S, (primeUnitIdeal v) ^ (-m_exp v)` such that:
1. `-m_exp v ≤ ordPlace v u` for every `v ∈ S`,
2. `0 ≤ ordPlace v u` (i.e. `v u ≤ 1`) for every `v ∉ S`, and
3. At every infinite place `w : InfinitePlace K`,
   `w u < Real.exp (Real.log 3 + Real.log |discr K| / (2 [K : ℚ]) + (∑ v ∈ S, (-m_exp v : ℝ) * log N(v) + ∑ w', w'.mult * log (M_arch w')) / [K : ℚ] - log (M_arch w))`. -/
theorem exists_minkowski_fractionalIdeal_generator
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (m_exp : FinitePlace K → ℤ)
    (M_arch : InfinitePlace K → ℝ) (_hM_pos : ∀ w : InfinitePlace K, 0 < M_arch w) :
    let n : ℕ := Module.finrank ℚ K
    let L_norm : ℝ :=
      ∑ v ∈ S, ((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
    let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_arch w)
    let B_scale : ℝ :=
      Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
        (L_norm + S_M) / (n : ℝ)
    ∃ u : K,
      u ≠ 0 ∧
      (∀ v ∈ S, -m_exp v ≤ ordPlace v u) ∧
      (∀ v ∉ S, 0 ≤ ordPlace v u) ∧
      (∀ w : InfinitePlace K, w u < Real.exp (B_scale - Real.log (M_arch w))) := by
  intro n L_norm S_M B_scale
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  let 𝔘 : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    ∏ v ∈ S, (primeUnitIdeal v) ^ (-m_exp v)
  let rad_real : InfinitePlace K → ℝ := fun w => Real.exp (B_scale - Real.log (M_arch w))
  let rad_nn : InfinitePlace K → ℝ≥0 := fun w => ⟨rad_real w, (Real.exp_pos _).le⟩
  have hrad_prod :
      (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
        (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm (𝔘.1) : ℚ) : ℝ) := by
    have hprod_exp :
        (∏ w : InfinitePlace K, (rad_real w) ^ w.mult) =
          Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [rad_real]
      rw [← Real.exp_nat_mul]
    rw [hprod_exp]
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (n : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    have hsum_lin :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) =
          (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
      have hexp : ∀ w : InfinitePlace K,
          (w.mult : ℝ) * (B_scale - Real.log (M_arch w)) =
            (w.mult : ℝ) * B_scale - (w.mult : ℝ) * Real.log (M_arch w) := fun _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mult]
      change (n : ℝ) * B_scale - S_M = _
      dsimp only [B_scale]
      field_simp [hn_rpos.ne']
      ring
    rw [hsum_lin, Real.exp_add, Real.exp_add]
    have h3 : Real.exp ((n : ℝ) * Real.log 3) = (3 : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hD : Real.exp ((1 / 2) * Real.log |(NumberField.discr K : ℝ)|) =
        Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]; ring_nf
    rw [h3, hD, absNorm_prod_primeUnitIdeal_zpow]
  have hmink_lt :
      mixedEmbedding.minkowskiBound K 𝔘 < volume (mixedEmbedding.convexBodyLT K rad_nn) := by
    have hId_pos : 0 < ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      rw [absNorm_prod_primeUnitIdeal_zpow]; exact Real.exp_pos _
    have hlhs_le :
        mixedEmbedding.minkowskiBound K 𝔘 ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
      dsimp only [mixedEmbedding.minkowskiBound]
      rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis]
      have hfin_dim : Module.finrank ℝ (mixedEmbedding.mixedSpace K) = n :=
        mixedEmbedding.finrank K
      have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
        pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      have hsq :
          (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hpow2 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)) =
          ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [hfin_dim, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
            ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)
          ≤ ENNReal.ofReal ↑(FractionalIdeal.absNorm 𝔘.1) *
              (1 * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|)) *
              ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [hsq, hpow2]; gcongr
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
            rw [one_mul, ← ENNReal.ofReal_mul hId_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hId_pos.le (Real.sqrt_nonneg _))]
            congr 1; ring
    have hrhs_ge :
        ENNReal.ofReal
          ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) ≤
          volume (mixedEmbedding.convexBodyLT K rad_nn) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hprod_nn :
          ((∏ w : InfinitePlace K, (rad_nn w) ^ w.mult : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; exact hrad_prod
      rw [hprod_nn]
      calc
        ENNReal.ofReal
            ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ))
          = 1 * ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := (one_mul _).symm
        _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
              ENNReal.ofReal
                ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                  ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ)) := by gcongr
    have h2lt3 : (2 : ℝ) ^ n < (3 : ℝ) ^ n :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hn_pos.ne'
    have hstrict :
        (2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) <
          (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) := by
      have hpos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm 𝔘.1 : ℚ) : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr hdiscr_pos) hId_pos
      nlinarith
    exact (hlhs_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)).trans_le hrhs_ge
  obtain ⟨u, hu_mem, hu_ne, hu_arch⟩ :=
    mixedEmbedding.exists_ne_zero_mem_ideal_lt K 𝔘 hmink_lt
  have hord_u : ∀ v : FinitePlace K, (if v ∈ S then -m_exp v else 0) ≤ ordPlace v u := by
    intro v
    have hle_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ u ≤ 𝔘.1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr hu_mem
    have hcnt := FractionalIdeal.count_mono K v.maximalIdeal
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hu_ne) hle_sp
    rw [count_prod_primeUnitIdeal_zpow] at hcnt
    exact hcnt
  refine ⟨u, hu_ne, ?_, ?_, ?_⟩
  · intro v hv
    simpa [hv] using hord_u v
  · intro v hv
    simpa [hv] using hord_u v
  · intro w
    exact hu_arch w

/-! ## Section 2: Basis-Free Voronoi-Cylinder Lattice Approximation & Coprime Trace Split -/

/-- Every nonzero algebraic integer `m : 𝓞 K` (`m ≠ 0`) has `1 ≤ w₀ (m : K)` at at least one
infinite place `w₀ : InfinitePlace K`. -/
lemma exists_infinitePlace_one_le_of_ringOfIntegers_ne_zero
    {K : Type*} [Field K] [NumberField K] {m : 𝓞 K} (hm : m ≠ 0) :
    ∃ w₀ : InfinitePlace K, 1 ≤ w₀ (m : K) := by
  by_contra hall
  push Not at hall
  have hnorm_ge1 : (1 : ℝ) ≤ |Algebra.norm ℚ (m : K)| := by
    have heq : Algebra.norm ℚ (m : K) = (Algebra.norm ℤ m : ℚ) := (Algebra.coe_norm_int m).symm
    have hnz : Algebra.norm ℤ m ≠ 0 := Algebra.norm_ne_zero_iff.mpr hm
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ m| := Int.one_le_abs hnz
    have hq : (1 : ℚ) ≤ |Algebra.norm ℚ (m : K)| := by
      rw [heq, ← Int.cast_abs]; exact_mod_cast h1
    exact_mod_cast hq
  have hprod_eq : (∏ w : InfinitePlace K, w (m : K) ^ w.mult) = |Algebra.norm ℚ (m : K)| := by
    have h := InfinitePlace.prod_eq_abs_norm (m : K)
    exact_mod_cast h
  have huniv_ne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    have hsum : ∑ w : InfinitePlace K, w.mult = Module.finrank ℚ K := InfinitePlace.sum_mult_eq
    change (∑ w ∈ (Finset.univ : Finset (InfinitePlace K)), w.mult) = Module.finrank ℚ K at hsum
    rw [h_emp, Finset.sum_empty] at hsum
    exact (Module.finrank_pos (R := ℚ) (M := K)).ne hsum
  obtain ⟨w₁, hw₁_mem⟩ := huniv_ne
  have hsplit :
      (∏ w : InfinitePlace K, w (m : K) ^ w.mult) =
        w₁ (m : K) ^ w₁.mult * ∏ w ∈ Finset.univ.erase w₁, w (m : K) ^ w.mult :=
    (Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace K => w (m : K) ^ w.mult)
      hw₁_mem).symm
  have hw₁_lt1 : w₁ (m : K) ^ w₁.mult < 1 := by
    have hm1 : 1 ≤ w₁.mult := Nat.pos_of_ne_zero w₁.mult_ne_zero
    calc
      w₁ (m : K) ^ w₁.mult ≤ w₁ (m : K) ^ 1 :=
        pow_le_pow_of_le_one (apply_nonneg w₁ _) (hall w₁).le hm1
      _ = w₁ (m : K) := pow_one _
      _ < 1 := hall w₁
  have herase_le1 : (∏ w ∈ Finset.univ.erase w₁, w (m : K) ^ w.mult) ≤ 1 :=
    Finset.prod_le_one₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ =>
      pow_le_one₀ (apply_nonneg w _) (hall w).le
  have hprod_lt1 : (∏ w : InfinitePlace K, w (m : K) ^ w.mult) < 1 := by
    rw [hsplit]
    have hnn : 0 ≤ ∏ w ∈ Finset.univ.erase w₁, w (m : K) ^ w.mult :=
      Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _
    nlinarith [pow_nonneg (apply_nonneg w₁ (m : K)) w₁.mult]
  linarith

/-- At every infinite place `w : InfinitePlace K`, `w y` is bounded by the Euclidean `L²` norm of
`(mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K y)` in
`mixedEmbedding.euclidean.mixedSpace K`. -/
lemma infinitePlace_le_eucl_mixed_norm {K : Type*} [Field K] [NumberField K]
    (y : K) (w : InfinitePlace K) :
    w y ≤ ‖(mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K y)‖ := by
  let z : mixedEmbedding.euclidean.mixedSpace K :=
    (mixedEmbedding.euclidean.toMixed K).symm (mixedEmbedding K y)
  have hz_eq : mixedEmbedding.euclidean.toMixed K z = mixedEmbedding K y :=
    (mixedEmbedding.euclidean.toMixed K).apply_symm_apply (mixedEmbedding K y)
  have hwy : w y = mixedEmbedding.normAtPlace w (mixedEmbedding.euclidean.toMixed K z) := by
    rw [hz_eq, mixedEmbedding.normAtPlace_apply]
  rw [hwy]
  have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    have h1 : ‖(mixedEmbedding.euclidean.toMixed K z).1 ⟨w, hw⟩‖ ≤ ‖z.fst‖ :=
      PiLp.norm_apply_le z.fst ⟨w, hw⟩
    have h2 : ‖z.fst‖ ≤ ‖z‖ := by
      nlinarith [hsq, norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd, sq_nonneg ‖z.snd‖]
    exact h1.trans h2
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex hwc]
    have h1 : ‖(mixedEmbedding.euclidean.toMixed K z).2 ⟨w, hwc⟩‖ ≤ ‖z.snd‖ :=
      PiLp.norm_apply_le z.snd ⟨w, hwc⟩
    have h2 : ‖z.snd‖ ≤ ‖z‖ := by
      nlinarith [hsq, norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd, sq_nonneg ‖z.fst‖]
    exact h1.trans h2

private lemma volume_eucl_fundamentalDomain_le_sqrt_discr {K : Type*} [Field K] [NumberField K] :
    volume
        (ZSpan.fundamentalDomain
          ((mixedEmbedding.latticeBasis K).map
            (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv)) ≤
      ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
  let e_to := mixedEmbedding.euclidean.toMixed K
  let b_E := (mixedEmbedding.latticeBasis K).map e_to.symm.toLinearEquiv
  have hpre :
      ZSpan.fundamentalDomain b_E =
        e_to ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
    ext z
    simp only [ZSpan.mem_fundamentalDomain, Set.mem_preimage]
    refine forall_congr' fun i => ?_
    dsimp only [b_E]
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    rfl
  have hmeas_F : MeasurableSet (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)) :=
    ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis K)
  rw [hpre,
    (mixedEmbedding.euclidean.volumePreserving_toMixed K).measure_preimage
      hmeas_F.nullMeasurableSet,
    mixedEmbedding.volume_fundamentalDomain_latticeBasis]
  have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
    pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
  calc
    (2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)
      ≤ 1 * ↑(NNReal.sqrt ‖NumberField.discr K‖₊) := by gcongr
    _ = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]

private lemma exists_voronoi_nearest_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : K) :
    let e_to := mixedEmbedding.euclidean.toMixed K
    let φ : K → mixedEmbedding.euclidean.mixedSpace K := fun y => e_to.symm (mixedEmbedding K y)
    let b_E := (mixedEmbedding.latticeBasis K).map e_to.symm.toLinearEquiv
    let L_sub : Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
      Submodule.span ℤ (Set.range b_E)
    (∀ v, v ∈ L_sub ↔ ∃ q : 𝓞 K, φ (q : K) = v) ∧
      ∃ q : 𝓞 K, ∀ m : 𝓞 K, ‖(φ x - φ (q : K))‖ ^ 2 ≥ 2 * |inner ℝ (φ x - φ (q : K)) (φ (m : K))| - ‖φ (m : K)‖ ^ 2 + ‖φ x - φ (q : K)‖ ^ 2 := by
  intro e_to φ b_E L_sub
  have hφ_add : ∀ y₁ y₂ : K, φ (y₁ + y₂) = φ y₁ + φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_add, map_add]
  have hφ_sub : ∀ y₁ y₂ : K, φ (y₁ - y₂) = φ y₁ - φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_sub, map_sub]
  have hmem_L_iff : ∀ v, v ∈ L_sub ↔ ∃ q : 𝓞 K, φ (q : K) = v := by
    intro v
    have h1 : v ∈ L_sub ↔ e_to v ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis K)) := by
      have hrange :
          Set.range b_E =
            e_to.symm.toLinearMap.restrictScalars ℤ '' Set.range (mixedEmbedding.latticeBasis K) := by
        rw [← Set.range_comp]; rfl
      dsimp only [L_sub]
      rw [hrange, ← Submodule.map_span]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hv; exact ⟨e_to v, hv, e_to.symm_apply_apply v⟩
    rw [h1, mixedEmbedding.mem_span_latticeBasis]
    change (∃ q : 𝓞 K, (mixedEmbedding K) (algebraMap (𝓞 K) K q) = e_to v) ↔
      ∃ q : 𝓞 K, φ (q : K) = v
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp only [φ]; rw [RingOfIntegers.coe_eq_algebraMap, hq, e_to.symm_apply_apply]
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      dsimp only [φ]; rw [RingOfIntegers.coe_eq_algebraMap, e_to.apply_symm_apply]
  refine ⟨hmem_L_iff, ?_⟩
  let S_ball := Metric.closedBall (φ x) ‖φ x‖ ∩ (L_sub : Set _)
  have hS_fin : S_ball.Finite := ZSpan.setFinite_inter b_E Metric.isBounded_closedBall
  have h0_mem : (0 : mixedEmbedding.euclidean.mixedSpace K) ∈ S_ball := by
    refine ⟨?_, Submodule.zero_mem L_sub⟩
    rw [Metric.mem_closedBall, dist_zero_left]
  let S_fin := hS_fin.toFinset
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    Finset.exists_min_image S_fin (fun v => ‖φ x - v‖) ⟨0, hS_fin.mem_toFinset.mpr h0_mem⟩
  obtain ⟨q, hq_eq⟩ := (hmem_L_iff v₀).mp (hS_fin.mem_toFinset.mp hv₀_mem).2
  have hmin_all : ∀ m : 𝓞 K, ‖φ x - v₀‖ ≤ ‖φ x - φ (m : K)‖ := by
    intro m
    have hmL : φ (m : K) ∈ L_sub := (hmem_L_iff _).mpr ⟨m, rfl⟩
    by_cases hball : φ (m : K) ∈ Metric.closedBall (φ x) ‖φ x‖
    · exact hv₀_min (φ (m : K)) (hS_fin.mem_toFinset.mpr ⟨hball, hmL⟩)
    · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hball
      push Not at hball
      have h0_le : ‖φ x - v₀‖ ≤ ‖φ x - 0‖ := hv₀_min 0 (hS_fin.mem_toFinset.mpr h0_mem)
      rw [sub_zero] at h0_le
      linarith
  refine ⟨q, fun m => ?_⟩
  let u := φ x - φ (q : K)
  have h1 : ‖u‖ ≤ ‖u - φ (m : K)‖ := by
    have hm1 := hmin_all (q + m)
    have hrw : φ x - φ ((q + m : 𝓞 K) : K) = u - φ (m : K) := by
      push_cast; rw [hφ_add]; dsimp only [u]; abel
    rwa [← hq_eq, hrw] at hm1
  have h2 : ‖u‖ ≤ ‖u + φ (m : K)‖ := by
    have hm2 := hmin_all (q - m)
    have hrw : φ x - φ ((q - m : 𝓞 K) : K) = u + φ (m : K) := by
      push_cast; rw [hφ_sub]; dsimp only [u]; abel
    rwa [← hq_eq, hrw] at hm2
  have hsq1 : ‖u‖ ^ 2 ≤ ‖u - φ (m : K)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg (u - φ (m : K))]) h1
  have hsq2 : ‖u‖ ^ 2 ≤ ‖u + φ (m : K)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg (u + φ (m : K))]) h2
  rw [norm_sub_sq_real u (φ (m : K))] at hsq1
  rw [norm_add_sq_real u (φ (m : K))] at hsq2
  have habs : |inner ℝ u (φ (m : K))| ≤ ‖φ (m : K)‖ ^ 2 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp only [u] at habs
  linarith

set_option linter.style.haveILetI false in
/-- **Basis-Free Voronoi-Cylinder Nearest-`𝓞 K` Covering Radius Bound**:
For every algebraic number field `K` and every `x : K`, there exists an algebraic integer
`q : 𝓞 K` such that at every infinite place `w : InfinitePlace K`,
`w (x - (q : K)) ≤ (4 * Module.finrank ℚ K) ^ (Module.finrank ℚ K) * √|discr K|`. -/
theorem exists_ringOfIntegers_arch_approx {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ q : 𝓞 K,
      ∀ w : InfinitePlace K,
        w (x - (q : K)) ≤
          ((4 * Module.finrank ℚ K : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)| := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hDK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
  let E := mixedEmbedding.euclidean.mixedSpace K
  let e_to : E ≃L[ℝ] mixedEmbedding.mixedSpace K := mixedEmbedding.euclidean.toMixed K
  have hfin_E : Module.finrank ℝ E = d := mixedEmbedding.euclidean.finrank K
  let b_E : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ E :=
    (mixedEmbedding.latticeBasis K).map e_to.symm.toLinearEquiv
  let L_sub : Submodule ℤ E := Submodule.span ℤ (Set.range b_E)
  let φ : K → E := fun y => e_to.symm (mixedEmbedding K y)
  have hφ_zero : φ 0 = 0 := by dsimp only [φ]; rw [map_zero, map_zero]
  have hφ_sub : ∀ y₁ y₂ : K, φ (y₁ - y₂) = φ y₁ - φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_sub, map_sub]
  obtain ⟨hmem_L_iff, q, hvor_raw⟩ := exists_voronoi_nearest_ringOfIntegers x
  let u : E := φ x - φ (q : K)
  let R : ℝ := ‖u‖
  have hR_nn : 0 ≤ R := norm_nonneg u
  by_cases hR_lt1 : R < 1
  · refine ⟨q, fun w => ?_⟩
    have hw_le : w (x - (q : K)) ≤ R := by
      have h1 := infinitePlace_le_eucl_mixed_norm (x - (q : K)) w
      change w (x - (q : K)) ≤ ‖φ (x - (q : K))‖ at h1
      rw [hφ_sub] at h1
      exact h1
    have hB_cov_ge1 : 1 ≤ B_cov := by
      have h4d : (1 : ℝ) ≤ ((4 * d : ℕ) : ℝ) ^ d :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * d by omega))
      have hsq1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDK_ge1
      exact one_le_mul_of_one_le_of_one_le h4d hsq1
    linarith
  push Not at hR_lt1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_lt1
  have hvoronoi : ∀ m : 𝓞 K, 2 * |inner ℝ u (φ (m : K))| ≤ ‖φ (m : K)‖ ^ 2 := fun m => by
    have h := hvor_raw m; dsimp only [u] at h ⊢; linarith
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let v_dir : Fin d → E := fun _ => R⁻¹ • u
  have horth_singleton : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict v_dir) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases Set.mem_singleton_iff.mp hi with rfl
    rcases Set.mem_singleton_iff.mp hj with rfl
    simp only [↓reduceIte, Set.domRestrict_apply, v_dir]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change R⁻¹ * (R⁻¹ * R ^ 2) = 1
    field_simp [hR_pos.ne']
  have hcard_fin : Module.finrank ℝ E = Fintype.card (Fin d) := by
    rw [hfin_E, Fintype.card_fin]
  obtain ⟨e_orth, he_orth_i₀⟩ :=
    horth_singleton.exists_orthonormalBasis_extension_of_card_eq hcard_fin
  have he₀ : e_orth i₀ = R⁻¹ • u := he_orth_i₀ i₀ (Set.mem_singleton i₀)
  let r_box : Fin d → ℝ := fun i => if i = i₀ then R else 1 / (2 * (d : ℝ))
  let Box_pi : Set (Fin d → ℝ) := Set.pi Set.univ fun i : Fin d => Metric.ball (0 : ℝ) (r_box i)
  let coord_lin : E →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp e_orth.repr.toLinearEquiv.toLinearMap
  have hcoord_apply : ∀ z : E, coord_lin z = (e_orth.repr z).ofLp := fun _ => rfl
  let B_cyl : Set E := coord_lin ⁻¹' Box_pi
  have hB_symm : ∀ z ∈ B_cyl, -z ∈ B_cyl := by
    intro z hz
    change coord_lin (-z) ∈ Box_pi
    rw [map_neg]
    intro i _
    have hzi := hz i (Set.mem_univ i)
    simpa [Metric.mem_ball, dist_zero_right] using hzi
  have hB_conv : Convex ℝ B_cyl :=
    (convex_pi fun i _ => convex_ball (0 : ℝ) (r_box i)).linear_preimage coord_lin
  have hB_disjoint : ∀ v_L : L_sub.toAddSubgroup, v_L ≠ 0 → ((v_L : L_sub.toAddSubgroup) : E) ∉ B_cyl := by
    intro v_L hv_ne hv_in
    have hvE_ne : (v_L : E) ≠ 0 := by
      intro h0; apply hv_ne; exact Subtype.ext h0
    obtain ⟨m, hm_eq⟩ := (hmem_L_iff (v_L : E)).mp v_L.2
    change φ (m : K) = (v_L : E) at hm_eq
    have hm_ne : m ≠ 0 := by
      intro h0; apply hvE_ne; rw [← hm_eq, h0, RingOfIntegers.coe_eq_algebraMap, map_zero, hφ_zero]
    obtain ⟨w₀, hw₀_ge1⟩ := exists_infinitePlace_one_le_of_ringOfIntegers_ne_zero hm_ne
    have hnorm_ge1 : (1 : ℝ) ≤ ‖(v_L : E)‖ := by
      rw [← hm_eq]
      exact hw₀_ge1.trans (infinitePlace_le_eucl_mixed_norm (m : K) w₀)
    have hnorm_sq_ge1 : (1 : ℝ) ≤ ‖(v_L : E)‖ ^ 2 := by nlinarith
    let y : Fin d → ℝ := coord_lin (v_L : E)
    have hy_in : ∀ i : Fin d, |y i| < r_box i := by
      intro i
      have hi := hv_in i (Set.mem_univ i)
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hi
    have hparseval : ‖(v_L : E)‖ ^ 2 = (y i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (y i) ^ 2 := by
      have h1 : ‖(v_L : E)‖ = ‖e_orth.repr (v_L : E)‖ := (e_orth.repr.norm_map (v_L : E)).symm
      rw [h1, PiLp.norm_sq_eq_of_L2]
      have h2 : (∑ i : Fin d, ‖e_orth.repr (v_L : E) i‖ ^ 2) = ∑ i : Fin d, (y i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [y]; rw [hcoord_apply, Real.norm_eq_abs, sq_abs]
      rw [h2]
      exact (Finset.add_sum_erase Finset.univ (fun i : Fin d => (y i) ^ 2)
        (Finset.mem_univ i₀)).symm
    have hy_trans_le : (∑ i ∈ Finset.univ.erase i₀, (y i) ^ 2) ≤ 1 / 4 := by
      have hper : ∀ i ∈ Finset.univ.erase i₀, (y i) ^ 2 ≤ (1 / (2 * (d : ℝ))) ^ 2 := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hlt := hy_in i
        dsimp only [r_box] at hlt
        simp only [hne, ↓reduceIte] at hlt
        have hnn : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
        nlinarith [sq_abs (y i), abs_nonneg (y i)]
      have hsum := (Finset.sum_le_sum hper).trans_eq (Finset.sum_const _)
      rw [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin] at hsum
      have hcard_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      have hstep :
          ((d - 1 : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 ≤ (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      have hsimpl : (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 = 1 / (4 * (d : ℝ)) := by
        field_simp [hd_rpos.ne']; ring
      have h4d : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact ((hsum.trans hstep).trans_eq hsimpl).trans h4d
    have hy0_sq_ge : (3 : ℝ) / 4 ≤ (y i₀) ^ 2 := by linarith
    have hy0_gt_half : (1 : ℝ) / 2 < |y i₀| := by
      by_contra hle
      push Not at hle
      have : (y i₀) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (y i₀)]
      linarith
    have hy0_lt_R : |y i₀| < R := by
      have h := hy_in i₀
      simpa [r_box] using h
    have hy0_inner : inner ℝ u (v_L : E) = R * y i₀ := by
      have hrep : y i₀ = inner ℝ (e_orth i₀) (v_L : E) := by
        dsimp only [y]
        rw [hcoord_apply]
        exact e_orth.repr_apply_apply (v_L : E) i₀
      rw [hrep, he₀, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
    have hvor_m : 2 * (R * |y i₀|) ≤ (y i₀) ^ 2 + 1 / 4 := by
      have hv1 := hvoronoi m
      rw [hm_eq, hy0_inner, abs_mul, abs_of_nonneg hR_nn] at hv1
      linarith [hparseval, hy_trans_le]
    have hid_alg :
        2 * (R * |y i₀|) - ((y i₀) ^ 2 + 1 / 4) =
          2 * |y i₀| * (R - |y i₀|) + (|y i₀| - 1 / 2) ^ 2 + (|y i₀| - 1 / 2) := by
      rw [← sq_abs (y i₀)]; ring
    have hpos_prod : 0 < 2 * |y i₀| * (R - |y i₀|) :=
      mul_pos (by linarith) (sub_pos.mpr hy0_lt_R)
    linarith [sq_nonneg (|y i₀| - 1 / 2), hy0_gt_half, hvor_m, hid_alg, hpos_prod]
  haveI : Countable (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).equivFun.injective.countable
  haveI : Countable L_sub.toAddSubgroup :=
    Function.Surjective.countable
      (f := fun q : 𝓞 K =>
        (⟨φ (q : K), (hmem_L_iff _).mpr ⟨q, rfl⟩⟩ : L_sub.toAddSubgroup))
      fun v => by
        obtain ⟨q, hq⟩ := (hmem_L_iff (v : E)).mp v.2
        exact ⟨q, Subtype.ext hq⟩
  have hvol_le :
      volume B_cyl ≤ volume (ZSpan.fundamentalDomain b_E) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) := by
    by_contra hnot_le
    push Not at hnot_le
    obtain ⟨v_L, hv_ne, hv_in⟩ :=
      MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        (ZSpan.isAddFundamentalDomain' b_E volume) hB_symm hB_conv hnot_le
    exact hB_disjoint v_L hv_ne hv_in
  have hvol_B :
      volume B_cyl = ENNReal.ofReal (2 * R * ((d : ℝ)⁻¹) ^ (d - 1)) := by
    have hmp : MeasurePreserving coord_lin volume volume := by
      change MeasurePreserving ((@WithLp.ofLp 2 (Fin d → ℝ)) ∘ e_orth.repr) volume volume
      exact (PiLp.volume_preserving_ofLp (Fin d)).comp e_orth.measurePreserving_repr
    have hBox_meas : MeasurableSet Box_pi :=
      (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball).measurableSet
    dsimp only [B_cyl]
    rw [hmp.measure_preimage hBox_meas.nullMeasurableSet]
    dsimp only [Box_pi]
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    have hballs :
        (∏ i : Fin d, volume (Metric.ball (0 : ℝ) (r_box i))) =
          ∏ i : Fin d, ENNReal.ofReal (2 * r_box i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.volume_ball]
    rw [hballs, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d => 2 * r_box i) (Finset.mem_univ i₀)]
    have h0_eq : 2 * r_box i₀ = 2 * R := by simp [r_box]
    have her_eq :
        (∏ i ∈ Finset.univ.erase i₀, (2 * r_box i)) = ((d : ℝ)⁻¹) ^ (d - 1) := by
      have hconst :
          ∀ i ∈ Finset.univ.erase i₀, 2 * r_box i = (d : ℝ)⁻¹ := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        dsimp only [r_box]
        simp only [hne, ↓reduceIte]
        field_simp [hd_rpos.ne']
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [h0_eq, her_eq]
  have hvol_fund :
      volume (ZSpan.fundamentalDomain b_E) ≤
        ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) :=
    volume_eucl_fundamentalDomain_le_sqrt_discr
  have hR_bound : R ≤ B_cov := by
    have hpow2 : ((2 : ℝ≥0∞) ^ (Module.finrank ℝ E)) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [hfin_E, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hrhs_le :
        volume (ZSpan.fundamentalDomain b_E) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) ≤
          ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)| * (2 : ℝ) ^ d) := by
      calc
        volume (ZSpan.fundamentalDomain b_E) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ E)
          ≤ ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) *
              ENNReal.ofReal ((2 : ℝ) ^ d) := by
            rw [hpow2]; gcongr
        _ = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)| * (2 : ℝ) ^ d) := by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    have hcomb := hvol_B.symm.trans_le (hvol_le.trans hrhs_le)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hd_pow_pos : 0 < ((d : ℝ)) ^ (d - 1) := pow_pos hd_rpos _
    have hmul_d := mul_le_mul_of_nonneg_right hreal hd_pow_pos.le
    have hcancel :
        (2 * R * ((d : ℝ)⁻¹) ^ (d - 1)) * ((d : ℝ)) ^ (d - 1) = 2 * R := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_rpos.ne', one_pow, mul_one]
    rw [hcancel] at hmul_d
    have hR_le1 : R ≤ (2 : ℝ) ^ d * ((d : ℝ)) ^ (d - 1) * Real.sqrt |(NumberField.discr K : ℝ)| := by
      linarith
    have hfactor_le : (2 : ℝ) ^ d * ((d : ℝ)) ^ (d - 1) ≤ ((4 * d : ℕ) : ℝ) ^ d := by
      have hd_pow_le : ((d : ℝ)) ^ (d - 1) ≤ ((d : ℝ)) ^ d :=
        pow_le_pow_right₀ hd_ge1 (Nat.sub_le d 1)
      calc
        (2 : ℝ) ^ d * ((d : ℝ)) ^ (d - 1)
          ≤ (2 : ℝ) ^ d * ((d : ℝ)) ^ d := by gcongr
        _ = (2 * (d : ℝ)) ^ d := (mul_pow 2 (d : ℝ) d).symm
        _ ≤ ((4 * d : ℕ) : ℝ) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            push_cast; linarith
    exact hR_le1.trans (mul_le_mul_of_nonneg_right hfactor_le (Real.sqrt_nonneg _))
  refine ⟨q, fun w => ?_⟩
  have hw_le : w (x - (q : K)) ≤ R := by
    have h1 := infinitePlace_le_eucl_mixed_norm (x - (q : K)) w
    change w (x - (q : K)) ≤ ‖φ (x - (q : K))‖ at h1
    rw [hφ_sub] at h1
    exact h1
  exact hw_le.trans hR_bound

lemma natCast_le_ordPlace_of_mem_pow_maximalIdeal {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {a : 𝓞 K} (ha : a ≠ 0) {k : ℕ}
    (hmem : a ∈ v.maximalIdeal.asIdeal ^ k) :
    (k : ℤ) ≤ ordPlace v (a : K) := by
  have ha_coe : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have hle_sp :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) ≤
        ((∏ u ∈ ({v} : Finset (FinitePlace K)), (primeUnitIdeal u) ^ (k : ℤ)).1) := by
    rw [Finset.prod_singleton, Units.val_zpow_eq_zpow_val, zpow_natCast, primeUnitIdeal_coe,
      ← FractionalIdeal.coeIdeal_pow, FractionalIdeal.spanSingleton_le_iff_mem]
    exact ⟨a, hmem, rfl⟩
  have hcnt :=
    FractionalIdeal.count_mono K v.maximalIdeal
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha_coe) hle_sp
  rw [count_prod_primeUnitIdeal_zpow] at hcnt
  simpa [ordPlace] using hcnt

private lemma exists_add_eq_one_of_disjoint_maximalIdeal_pow {K : Type*} [Field K] [NumberField K]
    (A B : Finset (FinitePlace K)) (hdisj : ∀ v, v ∈ A → v ∈ B → False)
    (eA eB : FinitePlace K → ℕ) :
    ∃ d₁ m₁ : 𝓞 K,
      d₁ + m₁ = 1 ∧
      (∀ v ∈ A, d₁ ∈ v.maximalIdeal.asIdeal ^ eA v) ∧
      (∀ v ∈ B, m₁ ∈ v.maximalIdeal.asIdeal ^ eB v) := by
  have hcop :
      IsCoprime
        (∏ v ∈ A, v.maximalIdeal.asIdeal ^ eA v)
        (∏ v ∈ B, v.maximalIdeal.asIdeal ^ eB v) := by
    refine IsCoprime.prod_left fun v₁ hv₁ => IsCoprime.prod_right fun v₂ hv₂ => ?_
    have hne : v₁ ≠ v₂ := fun heq => hdisj v₁ hv₁ (heq ▸ hv₂)
    have hcop_max : IsCoprime v₁.maximalIdeal.asIdeal v₂.maximalIdeal.asIdeal := by
      rw [Ideal.isCoprime_iff_sup_eq]
      refine Ideal.IsMaximal.coprime_of_ne v₁.maximalIdeal.isMaximal v₂.maximalIdeal.isMaximal ?_
      intro heq
      exact hne (NumberField.FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr heq))
    exact hcop_max.pow
  obtain ⟨d₁, hd₁_mem, m₁, hm₁_mem, hdm_eq⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨d₁, m₁, hdm_eq, fun v hv => ?_, fun v hv => ?_⟩
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hd₁_mem
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hm₁_mem

/-- **Coprime Dedekind Ideal Trace Split**:
For any number field `K`, any finite set of places `S₀ : Finset (FinitePlace K)`, any degree
`n ≥ 1`, and any `γ : K` satisfying `IsSIntegral S₀ γ`, there exists `τ : K` such that:
1. `IsSIntegral S₀ τ`,
2. `∀ v : FinitePlace K, v ((n : K) * (γ / (n : K) - τ)) ≤ 1`, and
3. `∀ w : InfinitePlace K, w (γ / (n : K) - τ) ≤ (4 * [K : ℚ]) ^ [K : ℚ] * √|discr K|`. -/
theorem exists_sIntegral_trace_approx {K : Type*} [Field K] [NumberField K]
    {S₀ : Finset (FinitePlace K)} {n : ℕ} (hn1 : 1 ≤ n) {γ : K} (hγ : IsSIntegral S₀ γ) :
    ∃ τ : K,
      IsSIntegral S₀ τ ∧
      (∀ v : FinitePlace K, v ((n : K) * (γ / (n : K) - τ)) ≤ 1) ∧
      (∀ w : InfinitePlace K,
        w (γ / (n : K) - τ) ≤
          ((4 * Module.finrank ℚ K : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)|) := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hγ0 : γ = 0
  · subst hγ0
    refine ⟨0, IsSIntegral.zero S₀, fun v => ?_, fun w => ?_⟩
    · simp
    · simp only [zero_div, sub_zero, map_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  let A_pole : Finset (FinitePlace K) := S₀.filter fun v => ordPlace v γ < 0
  let B_div : Finset (FinitePlace K) := (sUnitSupport (n : K) hn_ne) \ S₀
  obtain ⟨d₁, m₁, hdm_eq, hd₁_pow, hm₁_pow⟩ :=
    exists_add_eq_one_of_disjoint_maximalIdeal_pow A_pole B_div
      (fun v hvA hvB => (Finset.mem_sdiff.mp hvB).2 (Finset.mem_filter.mp hvA).1)
      (fun v => (-ordPlace v γ).toNat)
      (fun v => (ordPlace v (n : K)).toNat)
  have hd₁γ_fin : ∀ v : FinitePlace K, v ((d₁ : K) * γ) ≤ 1 := by
    intro v
    by_cases hd0 : d₁ = 0
    · rw [hd0, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_mul, map_zero]
      exact zero_le_one
    have hd_coe : (d₁ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
    have hprod_ne : (d₁ : K) * γ ≠ 0 := mul_ne_zero hd_coe hγ0
    by_cases hvS₀ : v ∈ S₀
    · by_cases hneg : ordPlace v γ < 0
      · have hvA : v ∈ A_pole := Finset.mem_filter.mpr ⟨hvS₀, hneg⟩
        have hd_ord :
            ((-ordPlace v γ).toNat : ℤ) ≤ ordPlace v (d₁ : K) :=
          natCast_le_ordPlace_of_mem_pow_maximalIdeal v hd0 (hd₁_pow v hvA)
        have htoNat : ((-ordPlace v γ).toNat : ℤ) = -ordPlace v γ :=
          Int.toNat_of_nonneg (by omega)
        rw [finitePlace_le_one_iff_ordPlace_nonneg v hprod_ne, ordPlace_mul v hd_coe hγ0]
        omega
      · push Not at hneg
        have hvγ_le1 : v γ ≤ 1 := (finitePlace_le_one_iff_ordPlace_nonneg v hγ0).mpr hneg
        have hvd_le1 : v (d₁ : K) ≤ 1 := IsSIntegral.ringOfIntegers_coe ∅ d₁ v (Finset.notMem_empty v)
        rw [map_mul]
        exact (mul_le_mul hvd_le1 hvγ_le1 (apply_nonneg v _) zero_le_one).trans (by norm_num)
    · have hvγ_le1 : v γ ≤ 1 := hγ v hvS₀
      have hvd_le1 : v (d₁ : K) ≤ 1 := IsSIntegral.ringOfIntegers_coe ∅ d₁ v (Finset.notMem_empty v)
      rw [map_mul]
      exact (mul_le_mul hvd_le1 hvγ_le1 (apply_nonneg v _) zero_le_one).trans (by norm_num)
  have hm₁γ_S₀ : IsSIntegral S₀ (((m₁ : K) * γ) / (n : K)) := by
    intro v hv_notS₀
    by_cases hm0 : m₁ = 0
    · rw [hm0, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_mul, zero_div, map_zero]
      exact zero_le_one
    have hm_coe : (m₁ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
    have hvγ_le1 : v γ ≤ 1 := hγ v hv_notS₀
    by_cases hvn : v (n : K) = 1
    · rw [map_div₀, hvn, div_one, map_mul]
      have hvm_le1 : v (m₁ : K) ≤ 1 := IsSIntegral.ringOfIntegers_coe ∅ m₁ v (Finset.notMem_empty v)
      exact (mul_le_mul hvm_le1 hvγ_le1 (apply_nonneg v _) zero_le_one).trans (by norm_num)
    · have hvB : v ∈ B_div :=
        Finset.mem_sdiff.mpr ⟨(mem_sUnitSupport_iff hn_ne v).mpr hvn, hv_notS₀⟩
      have hm_ord :
          ((ordPlace v (n : K)).toNat : ℤ) ≤ ordPlace v (m₁ : K) :=
        natCast_le_ordPlace_of_mem_pow_maximalIdeal v hm0 (hm₁_pow v hvB)
      have hord_n_nn : 0 ≤ ordPlace v (n : K) :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hn_ne).mp
          (IsSIntegral.natCast ∅ n v (Finset.notMem_empty v))
      have htoNat : ((ordPlace v (n : K)).toNat : ℤ) = ordPlace v (n : K) :=
        Int.toNat_of_nonneg hord_n_nn
      have hquot_ne : ((m₁ : K) / (n : K)) ≠ 0 := div_ne_zero hm_coe hn_ne
      have hord_quot : 0 ≤ ordPlace v ((m₁ : K) / (n : K)) := by
        have h1 := ordPlace_mul v hquot_ne hn_ne
        rw [div_mul_cancel₀ _ hn_ne] at h1
        omega
      have hv_quot_le1 : v ((m₁ : K) / (n : K)) ≤ 1 :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hquot_ne).mpr hord_quot
      have hrw : ((m₁ : K) * γ) / (n : K) = ((m₁ : K) / (n : K)) * γ := by ring
      rw [hrw, map_mul]
      exact (mul_le_mul hv_quot_le1 hvγ_le1 (apply_nonneg v _) zero_le_one).trans (by norm_num)
  obtain ⟨q, hq_arch⟩ := exists_ringOfIntegers_arch_approx (((d₁ : K) * γ) / (n : K))
  let τ : K := ((m₁ : K) * γ) / (n : K) + (q : K)
  have hτ_S₀ : IsSIntegral S₀ τ := hm₁γ_S₀.add (IsSIntegral.ringOfIntegers_coe S₀ q)
  have hdm_K : (d₁ : K) + (m₁ : K) = 1 := by
    have h := congrArg (algebraMap (𝓞 K) K) hdm_eq
    simpa [RingOfIntegers.coe_eq_algebraMap] using h
  have hδ_eq : γ / (n : K) - τ = ((d₁ : K) * γ) / (n : K) - (q : K) := by
    dsimp only [τ]
    have h1 : (m₁ : K) = 1 - (d₁ : K) := eq_sub_of_add_eq' hdm_K
    rw [h1]
    ring
  refine ⟨τ, hτ_S₀, fun v => ?_, fun w => ?_⟩
  · rw [hδ_eq]
    have hmul :
        (n : K) * (((d₁ : K) * γ) / (n : K) - (q : K)) =
          (d₁ : K) * γ - (n : K) * (q : K) := by
      field_simp [hn_ne]
    rw [hmul]
    have hsub_eq : (d₁ : K) * γ - (n : K) * (q : K) = (d₁ : K) * γ + (-((n : K) * (q : K))) :=
      sub_eq_add_neg _ _
    rw [hsub_eq]
    have hv_nq : v (-((n : K) * (q : K))) ≤ 1 := by
      rw [map_neg_eq_map, map_mul]
      have h1 : v (n : K) ≤ 1 := IsSIntegral.natCast ∅ n v (Finset.notMem_empty v)
      have h2 : v (q : K) ≤ 1 := IsSIntegral.ringOfIntegers_coe ∅ q v (Finset.notMem_empty v)
      exact (mul_le_mul h1 h2 (apply_nonneg v _) zero_le_one).trans (by norm_num)
    exact (FinitePlace.add_le v _ _).trans (max_le (hd₁γ_fin v) hv_nq)
  · rw [hδ_eq]
    exact hq_arch w


end TruthMines.Core.NumberTheory
