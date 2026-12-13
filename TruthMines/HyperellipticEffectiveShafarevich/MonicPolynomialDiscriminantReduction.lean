import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TruthMines.HyperellipticEffectiveShafarevich.EffectiveHyperellipticShafarevich

/-!
# Basis-Free Voronoi-Cylinder Lattice Approximation and Polynomial Discriminant Reduction

This module establishes the Effective Monic Polynomial Discriminant Reduction theorem over arbitrary
algebraic number fields `K`, improving Rafael von Känel's Proposition 5.1(i) (*J. Théor. Nombres
Bordeaux* **26**(2), 2014, 507–530, p. 520; cf. K. Győry, *J. Reine Angew. Math.* **346**, 1984,
Theorem 7):

1. **Basis-Free Voronoi-Cylinder Nearest-`𝓞 K` Covering Radius Bound
   (`exists_ringOfIntegers_arch_approx`)**:
   Without choosing an LLL-reduced basis or invoking class numbers or unit regulators, bounds the
   Euclidean covering radius of the integer lattice `𝓞 K` inside
   `NumberField.mixedEmbedding.euclidean.mixedSpace K` by combining nearest-vector Voronoi
   orthogonality (`2 |⟪u, φ(m)⟫| ≤ ‖φ(m)‖²`) with Minkowski's convex-body theorem on an
   asymmetric orthonormal cylinder (`|y₀| < R`, `|yᵢ| < 1 / (2 [K : ℚ])` for `i ≠ 0`), proving that
   for every `x ∈ K` there exists `q ∈ 𝓞 K` satisfying
   `∀ w : InfinitePlace K, w (x - (q : K)) ≤ (4 [K : ℚ])^{[K : ℚ]} √|discr K|`.
2. **Coprime Dedekind Ideal Trace Split (`exists_sIntegral_trace_approx`)**:
   For any `S₀ : Finset (FinitePlace K)`, any degree `n ≥ 1`, and any `S₀`-integral trace element
   `γ ∈ 𝓞_{K, S₀}`, splits `1 = d₁ + m₁` across the coprime integral ideals
   `𝔇 = ∏_{v ∈ S₀, ord_v(γ) < 0} 𝔭_v^{-ord_v(γ)}` and `𝔑 = ∏_{v ∉ S₀, v ∣ n} 𝔭_v^{ord_v(n)}`
   so that `d₁ γ ∈ 𝓞 K` and `(m₁ γ) / n ∈ 𝓞_{K, S₀}`, yielding an `S₀`-integral translation `τ`
   whose trace residual `δ = γ / n - τ` satisfies `(n : K) * δ ∈ 𝓞 K` and
   `∀ w : InfinitePlace K, w δ ≤ (4 [K : ℚ])^{[K : ℚ]} √|discr K|`.
3. **Class-Number-Free Polynomial Monic Discriminant Translation Theorem
   (`monic_separable_sunit_discriminant_translation_bound`)**:
   For every degree `n ≥ 3`, degree bound `d_max : ℕ`, and `ε > 0`, with
   `m_n = n(n - 1)(n - 2)`, there exists `C > 0` (independent of `K`, `h_K`, `R_K`, `S₀`, `S`,
   `|S|`, and `f`) such that for every number field `K` (`[K : ℚ] ≤ d_max`), every `S₀ ⊆ S`, and
   every monic separable `f : K[X]` of degree `n` with `S₀`-integral coefficients and `S`-unit
   discriminant (`IsSUnit S f.discr`), there exists `τ ∈ K` with `IsSIntegral S₀ τ` satisfying
   `∀ i : ℕ, absoluteLogHeight ((f.comp (X + C τ)).coeff i) ≤ absoluteLogHeight f.discr + C * |discr K|^{m_n + ε} * (∏ v ∈ S, N(v))^{m_n - 1 + ε}`
   with sharp leading coefficient `1` on `absoluteLogHeight f.discr`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
open NumberField Polynomial MeasureTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

namespace TruthMines.HyperellipticEffectiveShafarevich

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.prod_cons]
    calc
      f a * ∏ b ∈ t, f b
        ≤ 1 * 1 :=
          mul_le_mul (h1 a (Finset.mem_cons_self a t))
            (ih (fun b hb => h0 b (Finset.mem_cons_of_mem hb))
              (fun b hb => h1 b (Finset.mem_cons_of_mem hb)))
            (Finset.prod_nonneg fun b hb => h0 b (Finset.mem_cons_of_mem hb))
            zero_le_one
      _ = 1 := mul_one 1

private lemma finset_one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) :
    (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h1 a (Finset.mem_cons_self a t))
      (ih fun b hb => h1 b (Finset.mem_cons_of_mem hb))

private lemma finset_single_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) {k : ι} (hk : k ∈ s) :
    f k ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f hk]
  exact le_mul_of_one_le_right
    (zero_le_one.trans (h1 k hk))
    (finset_one_le_prod_real (s.erase k) f fun i hi => h1 i (Finset.mem_of_mem_erase hi))

private lemma finset_prod_ideal_le_of_mem {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Ideal R) {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s, f j) ≤ f i := by
  induction s using Finset.cons_induction with
  | empty => simp at hi
  | cons a t _ ih =>
    rw [Finset.prod_cons]
    rcases Finset.mem_cons.mp hi with rfl | hit
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right.trans (ih hit)

/-! ## Section 1: Basis-Free Voronoi-Cylinder Nearest-`𝓞 K` Approximation -/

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
    finset_prod_le_one_real _ _ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ =>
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

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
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
  have hDK_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hDK_ge1
  let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
  have hB_cov_ge1 : 1 ≤ B_cov := by
    have h4d : (1 : ℝ) ≤ ((4 * d : ℕ) : ℝ) ^ d :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * d by omega))
    have hsq1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDK_ge1
    exact one_le_mul_of_one_le_of_one_le h4d hsq1
  let E := mixedEmbedding.euclidean.mixedSpace K
  let e_to : E ≃L[ℝ] mixedEmbedding.mixedSpace K := mixedEmbedding.euclidean.toMixed K
  have hfin_E : Module.finrank ℝ E = d := mixedEmbedding.euclidean.finrank K
  let b_E : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ E :=
    (mixedEmbedding.latticeBasis K).map e_to.symm.toLinearEquiv
  let L_sub : Submodule ℤ E := Submodule.span ℤ (Set.range b_E)
  let φ : K → E := fun y => e_to.symm (mixedEmbedding K y)
  have hφ_zero : φ 0 = 0 := by dsimp only [φ]; rw [map_zero, map_zero]
  have hφ_add : ∀ y₁ y₂ : K, φ (y₁ + y₂) = φ y₁ + φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_add, map_add]
  have hφ_sub : ∀ y₁ y₂ : K, φ (y₁ - y₂) = φ y₁ - φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_sub, map_sub]
  have hmem_L_iff : ∀ v : E, v ∈ L_sub ↔ ∃ q : 𝓞 K, φ (q : K) = v := by
    intro v
    have h1 : v ∈ L_sub ↔ e_to v ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis K)) := by
      have hrange :
          Set.range b_E =
            e_to.symm.toLinearMap.restrictScalars ℤ '' Set.range (mixedEmbedding.latticeBasis K) := by
        rw [← Set.range_comp]; rfl
      dsimp only [L_sub]
      rw [hrange, ← Submodule.map_span]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hv
        exact ⟨e_to v, hv, e_to.symm_apply_apply v⟩
    rw [h1, mixedEmbedding.mem_span_latticeBasis]
    change (∃ q : 𝓞 K, (mixedEmbedding K) (algebraMap (𝓞 K) K q) = e_to v) ↔
      ∃ q : 𝓞 K, φ (q : K) = v
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp only [φ]
      rw [RingOfIntegers.coe_eq_algebraMap, hq, e_to.symm_apply_apply]
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      dsimp only [φ]
      rw [RingOfIntegers.coe_eq_algebraMap, e_to.apply_symm_apply]
  -- 1. Extract a nearest integer-lattice point `q ∈ 𝓞 K` to `φ x` in `E`
  let S_ball : Set E := Metric.closedBall (φ x) ‖φ x‖ ∩ (L_sub : Set E)
  have hS_fin : S_ball.Finite := ZSpan.setFinite_inter b_E Metric.isBounded_closedBall
  have h0_mem : (0 : E) ∈ S_ball := by
    refine ⟨?_, Submodule.zero_mem L_sub⟩
    rw [Metric.mem_closedBall, dist_zero_left]
  let S_fin : Finset E := hS_fin.toFinset
  have hS_ne : S_fin.Nonempty := ⟨0, hS_fin.mem_toFinset.mpr h0_mem⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    Finset.exists_min_image S_fin (fun v : E => ‖φ x - v‖) hS_ne
  have hv₀_S : v₀ ∈ S_ball := hS_fin.mem_toFinset.mp hv₀_mem
  obtain ⟨q, hq_eq⟩ := (hmem_L_iff v₀).mp hv₀_S.2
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
  let u : E := φ x - φ (q : K)
  let R : ℝ := ‖u‖
  have hR_nn : 0 ≤ R := norm_nonneg u
  -- Case 1: `R < 1`
  by_cases hR_lt1 : R < 1
  · refine ⟨q, fun w => ?_⟩
    have hw_le : w (x - (q : K)) ≤ R := by
      have h1 := infinitePlace_le_eucl_mixed_norm (x - (q : K)) w
      change w (x - (q : K)) ≤ ‖φ (x - (q : K))‖ at h1
      rw [hφ_sub] at h1
      exact h1
    linarith
  -- Case 2: `1 ≤ R`, bound `R` via Minkowski's theorem on the aligned Voronoi cylinder
  push Not at hR_lt1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_lt1
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hR_pos.ne'
  have hvoronoi : ∀ m : 𝓞 K, 2 * |inner ℝ u (φ (m : K))| ≤ ‖φ (m : K)‖ ^ 2 := by
    intro m
    have h1 : R ≤ ‖u - φ (m : K)‖ := by
      have hm1 := hmin_all (q + m)
      have hrw : φ x - φ ((q + m : 𝓞 K) : K) = u - φ (m : K) := by
        push_cast; rw [hφ_add]; dsimp only [u]; abel
      rwa [← hq_eq, hrw] at hm1
    have h2 : R ≤ ‖u + φ (m : K)‖ := by
      have hm2 := hmin_all (q - m)
      have hrw : φ x - φ ((q - m : 𝓞 K) : K) = u + φ (m : K) := by
        push_cast; rw [hφ_sub]; dsimp only [u]; abel
      rwa [← hq_eq, hrw] at hm2
    have hsq1 : ‖u‖ ^ 2 ≤ ‖u - φ (m : K)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u - φ (m : K))]) h1
    have hsq2 : ‖u‖ ^ 2 ≤ ‖u + φ (m : K)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u + φ (m : K))]) h2
    rw [norm_sub_sq_real u (φ (m : K))] at hsq1
    rw [norm_add_sq_real u (φ (m : K))] at hsq2
    have habs : |inner ℝ u (φ (m : K))| ≤ ‖φ (m : K)‖ ^ 2 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  -- Orthonormal basis `e_orth : OrthonormalBasis (Fin d) ℝ E` with `e_orth i₀ = R⁻¹ • u`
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
  -- Aligned open Voronoi cylinder `B_cyl ⊆ E`
  let r_box : Fin d → ℝ := fun i => if i = i₀ then R else 1 / (2 * (d : ℝ))
  have hr_pos : ∀ i : Fin d, 0 < r_box i := by
    intro i
    dsimp only [r_box]
    split_ifs
    · exact hR_pos
    · positivity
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
  -- Prove `B_cyl` contains no nonzero point of `L_sub`
  have hB_disjoint : ∀ v_L : L_sub.toAddSubgroup, v_L ≠ 0 → ((v_L : L_sub.toAddSubgroup) : E) ∉ B_cyl := by
    intro v_L hv_ne hv_in
    have hvE_ne : (v_L : E) ≠ 0 := by
      intro h0; apply hv_ne; exact Subtype.ext h0
    obtain ⟨m, hm_eq⟩ := (hmem_L_iff (v_L : E)).mp v_L.2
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
  -- Compare `volume B_cyl` against `volume (ZSpan.fundamentalDomain b_E) * 2 ^ d`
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
        ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
    have hpre :
        ZSpan.fundamentalDomain b_E =
          e_to ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
      ext z
      simp only [ZSpan.mem_fundamentalDomain, Set.mem_preimage]
      refine forall_congr' fun i => ?_
      have hrep : b_E.repr z i = (mixedEmbedding.latticeBasis K).repr (e_to z) i := by
        dsimp only [b_E]
        rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
        rfl
      rw [hrep]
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

/-! ## Section 2: Coprime Dedekind Ideal Trace Split -/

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
  · exact (finset_prod_ideal_le_of_mem A _ hv) hd₁_mem
  · exact (finset_prod_ideal_le_of_mem B _ hv) hm₁_mem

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
  have hDK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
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
  -- 1. `(d₁ : K) * γ` is `v`-integral at every finite place `v`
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
  -- 2. `((m₁ : K) * γ) / (n : K)` is `S₀`-integral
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
  -- 3. Approximate `((d₁ : K) * γ) / (n : K)` by `q ∈ 𝓞 K`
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

/-! ## Section 3: Sharp Polynomial Monic Discriminant Translation Theorem -/

private def posLogFinSupport {K : Type*} [Field K] [NumberField K] (z : K) :
    Finset (FinitePlace K) :=
  if hz : z = 0 then ∅ else sUnitSupport z hz

private lemma logHeight₁_eq_sum_of_posLogFinSupport_subset {K : Type*} [Field K] [NumberField K]
    (z : K) {S_all : Finset (FinitePlace K)} (hsub : posLogFinSupport z ⊆ S_all) :
    Height.logHeight₁ z =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z)) +
        ∑ v ∈ S_all, Real.posLog (v z) := by
  rw [NumberField.logHeight₁_eq z]
  congr 1
  refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
  rw [Function.mem_support] at hv
  by_cases hz : z = 0
  · subst hz
    rw [map_zero, Real.posLog_zero] at hv
    exact False.elim (hv rfl)
  · have hv1 : v z ≠ 1 := fun h1 => hv (by rw [h1, Real.posLog_one])
    have hmem : v ∈ posLogFinSupport z := by
      simp only [posLogFinSupport, hz, ↓reduceDIte]
      exact (mem_sUnitSupport_iff hz v).mpr hv1
    exact Finset.mem_coe.mpr (hsub hmem)

/-- Local place-wise upper bound on depressed monic separable polynomial coefficients in terms of
`f₁.discr` and `projectiveRootInvariant f₁ m` (`m ∈ Finset.Icc 2 n`), valid uniformly for any
multiplicative seminorm `ν : K → ℝ` (`ν 0 = 0`, `ν 1 = 1`, `0 ≤ ν x`, `ν (x * y) = ν x * ν y`). -/
private lemma depressed_coeff_le_discr_mul_prod_invariants {K : Type*} [Field K]
    {f₁ : K[X]} (hmon : f₁.Monic) {n : ℕ} (hdeg : f₁.natDegree = n) (hn3 : 3 ≤ n)
    (hsub : f₁.coeff (n - 1) = 0) (hΔ : f₁.discr ≠ 0)
    (ν : K → ℝ) (hν0 : ν 0 = 0) (hν1 : ν 1 = 1) (hν_nn : ∀ x, 0 ≤ ν x)
    (hν_mul : ∀ x y, ν (x * y) = ν x * ν y) (j : ℕ) (hj : j ≤ n) :
    ν (f₁.coeff j) ≤
      max 1 (ν f₁.discr) *
        ∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m)) := by
  have hν_pow : ∀ (x : K) (k : ℕ), ν (x ^ k) = (ν x) ^ k := by
    intro x k
    induction k with
    | zero => rw [pow_zero, pow_zero, hν1]
    | succ r ih => rw [pow_succ, hν_mul, ih, pow_succ]
  let M_ν : ℝ :=
    max 1 (ν f₁.discr) *
      ∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m))
  have hprod_ge1 :
      (1 : ℝ) ≤ ∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m)) :=
    finset_one_le_prod_real _ _ fun _ _ => le_max_left 1 _
  have hM_ge1 : 1 ≤ M_ν :=
    one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hprod_ge1
  by_cases hjn : j = n
  · have hlc : f₁.coeff n = 1 := by
      have := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at this
    rw [hjn, hlc, hν1]
    exact hM_ge1
  · by_cases hj1 : j = n - 1
    · rw [hj1, hsub, hν0]
      linarith
    · by_cases hle1 : ν (f₁.coeff j) ≤ 1
      · exact hle1.trans hM_ge1
      · push Not at hle1
        let k : ℕ := n - j
        have hk_mem : k ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hj_eq : j = n - k := by omega
        let N_pairs : ℕ := n * (n - 1)
        have hN_pos : 0 < N_pairs := by dsimp only [N_pairs]; exact Nat.mul_pos (by omega) (by omega)
        have hk_le_N : k ≤ N_pairs := by
          dsimp only [N_pairs]
          calc
            k ≤ n := (Finset.mem_Icc.mp hk_mem).2
            _ = n * 1 := (Nat.mul_one n).symm
            _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
        have hid :
            (f₁.coeff (n - k)) ^ N_pairs =
              (f₁.discr) ^ k * projectiveRootInvariant f₁ k := by
          unfold projectiveRootInvariant
          rw [hdeg, mul_div_cancel₀ _ (pow_ne_zero k hΔ)]
        have hν_id :
            (ν (f₁.coeff j)) ^ N_pairs =
              (ν f₁.discr) ^ k * ν (projectiveRootInvariant f₁ k) := by
          rw [hj_eq, ← hν_pow, hid, hν_mul, hν_pow]
        have h1 : (ν f₁.discr) ^ k ≤ (max 1 (ν f₁.discr)) ^ N_pairs :=
          (pow_le_pow_left₀ (hν_nn _) (le_max_right 1 _) k).trans
            (pow_le_pow_right₀ (le_max_left 1 _) hk_le_N)
        have h2 :
            ν (projectiveRootInvariant f₁ k) ≤
              ∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m)) := by
          have hsingle :
              max (1 : ℝ) (ν (projectiveRootInvariant f₁ k)) ≤
                ∏ m ∈ Finset.Icc 2 n, max (1 : ℝ) (ν (projectiveRootInvariant f₁ m)) :=
            finset_single_le_prod_real (Finset.Icc 2 n)
              (fun m => max (1 : ℝ) (ν (projectiveRootInvariant f₁ m)))
              (fun _ _ => le_max_left 1 _) hk_mem
          exact (le_max_right 1 _).trans hsingle
        have h3 :
            (∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m))) ≤
              (∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m))) ^ N_pairs := by
          conv_lhs =>
            rw [← pow_one (∏ m ∈ Finset.Icc 2 n, max 1 (ν (projectiveRootInvariant f₁ m)))]
          exact pow_le_pow_right₀ hprod_ge1 hN_pos
        have hpow_le : (ν (f₁.coeff j)) ^ N_pairs ≤ M_ν ^ N_pairs := by
          dsimp only [M_ν]
          rw [mul_pow, hν_id]
          exact mul_le_mul h1 (h2.trans h3) (hν_nn _) (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
        by_contra hgt
        push Not at hgt
        have hstrict : M_ν ^ N_pairs < (ν (f₁.coeff j)) ^ N_pairs :=
          pow_lt_pow_left₀ hgt (zero_le_one.trans hM_ge1) hN_pos.ne'
        linarith

universe u

set_option maxHeartbeats 800000 in
/-- **Class-Number-Free Polynomial Monic Discriminant Translation Theorem**
(improving Rafael von Känel, *J. Théor. Nombres Bordeaux* **26**(2), 2014, Proposition 5.1(i),
p. 520; cf. K. Győry, *J. Reine Angew. Math.* **346**, 1984, Theorem 7):
For every degree `n ≥ 3`, degree bound `d_max : ℕ`, and `ε > 0`, with
`m_n := n * (n - 1) * (n - 2)`, there exists an explicit constant `C > 0`
(depending **only on `n`, `d_max`, and `ε`**, with **zero** dependence on `K`, `h_K`, `R_K`,
`S₀`, `S`, `|S|`, or `f`) such that for every algebraic number field `K`
(`Module.finrank ℚ K ≤ d_max`), every pair of finite place sets `S₀ ⊆ S`, and every monic
separable polynomial `f : K[X]` of degree `n` with `S₀`-integral coefficients
(`∀ i : ℕ, IsSIntegral S₀ (f.coeff i)`) and `S`-unit discriminant (`IsSUnit S f.discr`), there
exists an `S₀`-integral translation `τ : K` (`IsSIntegral S₀ τ`) such that
`∀ i : ℕ, absoluteLogHeight ((f.comp (X + C τ)).coeff i) ≤ absoluteLogHeight f.discr + C * |discr K|^{m_n + ε} * (∏ v ∈ S, N(v))^{m_n - 1 + ε}`. -/
theorem monic_separable_sunit_discriminant_translation_bound
    (n : ℕ) (hn3 : 3 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let m_n : ℕ := n * (n - 1) * (n - 2)
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S₀ S : Finset (FinitePlace K)),
          S₀ ⊆ S →
          ∀ (f : K[X]),
            f.Monic →
            f.Separable →
            f.natDegree = n →
            (∀ i : ℕ, IsSIntegral S₀ (f.coeff i)) →
            IsSUnit S f.discr →
            ∃ τ : K,
              IsSIntegral S₀ τ ∧
              ∀ i : ℕ,
                absoluteLogHeight ((f.comp (X + Polynomial.C τ)).coeff i) ≤
                  absoluteLogHeight f.discr +
                    C * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
                      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                        (((m_n - 1 : ℕ) : ℝ) + ε) := by
  intro m_n
  obtain ⟨C_inv, hC_inv_pos, hinv_bound⟩ :=
    depressed_projective_invariants_height_bound.{u} n hn3 d_max (le_refl (0 : ℝ)) hε
  let K_const : ℝ :=
    C_inv +
      (n : ℝ) * (2 * Real.log (n : ℝ) + (d_max : ℝ) * Real.log ((4 * (d_max + 1) : ℕ) : ℝ) + 1) +
      Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) + 1
  have hK_const_pos : 0 < K_const := by
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog4d : 0 ≤ Real.log ((4 * (d_max + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * (d_max + 1) by omega))
    have hlog2n : 0 ≤ Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ (n + 1) * 2 ^ n by
        exact Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num))))
    dsimp only [K_const]
    positivity
  refine ⟨K_const, hK_const_pos, ?_⟩
  intro K _ _ hdeg_K S₀ S hS₀ f hmon hsep hdeg hf_int hf_discr
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := finrank_rat_cast_pos K
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΔ_ne : f.discr ≠ 0 := hf_discr.1
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  have hmn_ge6 : 6 ≤ m_n := by
    show 6 ≤ n * (n - 1) * (n - 2)
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn3 (by omega)) (by omega)
  let M_main : ℝ := D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε)
  have hM_ge1 : 1 ≤ M_main :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  -- 1. Construct `S₀`-integral translation `τ` via `exists_sIntegral_trace_approx`
  let γ : K := -f.coeff (n - 1)
  have hγ_S₀ : IsSIntegral S₀ γ := (hf_int (n - 1)).neg
  obtain ⟨τ, hτ_S₀, hδ_fin, hδ_arch⟩ := exists_sIntegral_trace_approx (n := n) (by omega) hγ_S₀
  let δ : K := γ / (n : K) - τ
  -- Bound `absoluteLogHeight δ`
  have hδ_height :
      absoluteLogHeight δ ≤
        2 * Real.log (n : ℝ) +
          (d_max : ℝ) * Real.log ((4 * (d_max + 1) : ℕ) : ℝ) +
          (1 / 2) * Real.log D_K := by
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog4d_nn : 0 ≤ Real.log ((4 * (d_max + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * (d_max + 1) by omega))
    have hlogD_nn : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    let z_δ : K := (n : K) * δ
    have hz_eq : δ = z_δ / (n : K) := (mul_div_cancel_left₀ δ hn_ne).symm
    have hB_z_nn :
        0 ≤ Real.log (n : ℝ) + (d : ℝ) * Real.log ((4 * d : ℕ) : ℝ) + (1 / 2) * Real.log D_K := by
      have hl4 : 0 ≤ Real.log ((4 * d : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * d by omega))
      positivity
    have hz_h :
        absoluteLogHeight z_δ ≤
          Real.log (n : ℝ) + (d : ℝ) * Real.log ((4 * d : ℕ) : ℝ) +
            (1 / 2) * Real.log D_K := by
      refine absoluteLogHeight_le_of_forall_finitePlace_le_one hδ_fin hB_z_nn fun w => ?_
      rw [map_mul]
      have hw1 : w (n : K) ≤ (n : ℝ) := infinitePlace_natCast_le w n
      have hw2 := hδ_arch w
      have hprod :
          w (n : K) * w δ ≤
            (n : ℝ) * (((4 * d : ℕ) : ℝ) ^ d * Real.sqrt D_K) :=
        mul_le_mul hw1 hw2 (apply_nonneg w _) (Nat.cast_nonneg _)
      have hexp_eq :
          Real.exp
              (Real.log (n : ℝ) + (d : ℝ) * Real.log ((4 * d : ℕ) : ℝ) +
                (1 / 2) * Real.log D_K) =
            (n : ℝ) * (((4 * d : ℕ) : ℝ) ^ d * Real.sqrt D_K) := by
        rw [Real.exp_add, Real.exp_add,
          Real.exp_log (by exact_mod_cast (show 0 < n by omega)),
          Real.exp_nat_mul,
          Real.exp_log (by exact_mod_cast (show 0 < 4 * d by omega))]
        have hsq : Real.exp ((1 / 2) * Real.log D_K) = Real.sqrt D_K := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans_le hDK_ge1)]
          ring_nf
        rw [hsq, mul_assoc]
      rwa [hexp_eq]
    have hn_h : absoluteLogHeight (n : K) ≤ Real.log (n : ℝ) := by
      refine absoluteLogHeight_le_of_forall_finitePlace_le_one
        (fun v => IsSIntegral.natCast ∅ n v (Finset.notMem_empty v)) hlogn_nn fun w => ?_
      rw [Real.exp_log (by exact_mod_cast (show 0 < n by omega))]
      exact infinitePlace_natCast_le w n
    have hdiv := (hz_eq ▸ absoluteLogHeight_div_le z_δ (n : K))
    have hd_term_le :
        (d : ℝ) * Real.log ((4 * d : ℕ) : ℝ) ≤
          (d_max : ℝ) * Real.log ((4 * (d_max + 1) : ℕ) : ℝ) := by
      have hd_cast : (d : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
      have h4_le : ((4 * d : ℕ) : ℝ) ≤ ((4 * (d_max + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * d ≤ 4 * (d_max + 1) by omega)
      have hl_le : Real.log ((4 * d : ℕ) : ℝ) ≤ Real.log ((4 * (d_max + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < 4 * d by omega)) h4_le
      have hl4 : 0 ≤ Real.log ((4 * d : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * d by omega))
      exact mul_le_mul hd_cast hl_le hl4 (Nat.cast_nonneg _)
    linarith
  -- 2. Depressed polynomial `f₁ = f.comp (X + C (γ / n))` and projective invariant bound
  let f₁ : K[X] := affineScalePoly f 1 (γ / (n : K))
  have hf₁_comp : f₁ = f.comp (X + C (γ / (n : K))) := by
    dsimp only [f₁, affineScalePoly]; simp
  have hf₁_mon : f₁.Monic := affineScalePoly_monic hmon one_ne_zero (γ / (n : K))
  have hf₁_sep : f₁.Separable := affineScalePoly_separable hmon hsep one_ne_zero (γ / (n : K))
  have hf₁_deg : f₁.natDegree = n :=
    (affineScalePoly_natDegree f one_ne_zero (γ / (n : K))).trans hdeg
  have hf₁_discr : f₁.discr = f.discr := by
    dsimp only [f₁]
    rw [affineScalePoly_discr hmon hsep (by rw [hdeg]; omega) one_ne_zero (γ / (n : K))]
    simp
  have hf₁_sub : f₁.coeff (n - 1) = 0 := by
    rw [hf₁_comp, coeff_comp_X_add_C_subleading hmon hdeg (by omega) (γ / (n : K))]
    dsimp only [γ]
    rw [mul_div_cancel₀ _ hn_ne, add_neg_cancel]
  have hlocal_S :
      ∀ v : FinitePlace K, v ∉ S →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f₁ a_v b_v).discr = 1 := by
    intro v hv_notS
    have hv_notS₀ : v ∉ S₀ := fun h => hv_notS (hS₀ h)
    refine ⟨1, -(γ / (n : K)), one_ne_zero, ?_, ?_⟩
    · have heq : affineScalePoly f₁ 1 (-(γ / (n : K))) = f := by
        dsimp only [f₁]
        rw [affineScalePoly_comp_mul f one_ne_zero one_ne_zero (-(γ / (n : K))) (γ / (n : K)),
          one_mul, one_mul, neg_add_cancel]
        unfold affineScalePoly; simp
      rw [heq]
      exact fun i => hf_int i v hv_notS₀
    · have heq : affineScalePoly f₁ 1 (-(γ / (n : K))) = f := by
        dsimp only [f₁]
        rw [affineScalePoly_comp_mul f one_ne_zero one_ne_zero (-(γ / (n : K))) (γ / (n : K)),
          one_mul, one_mul, neg_add_cancel]
        unfold affineScalePoly; simp
      rw [heq]
      exact hf_discr.2 v hv_notS
  have hJ_sum :=
    hinv_bound hdeg_K f₁ hf₁_mon hf₁_sep hf₁_deg hf₁_sub S S (by linarith)
      (fun v hv _ => hlocal_S v hv) hlocal_S
  -- 3. Evaluate `f_τ := f.comp (X + C τ) = f₁.comp (X + C (-δ))` at every place
  let f_τ : K[X] := f.comp (X + C τ)
  have hfτ_eq : f_τ = f₁.comp (X + C (-δ)) := by
    dsimp only [f_τ]
    rw [hf₁_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    have hlin : X + C (-δ) + C (γ / (n : K)) = (X + C τ : K[X]) := by
      rw [add_assoc, ← Polynomial.C_add]
      congr 2
      dsimp only [δ]; ring
    rw [hlin]
  have hfτ_mon : f_τ.Monic := by
    rw [hfτ_eq]
    have h1 : f₁.comp (X + C (-δ)) = affineScalePoly f₁ 1 (-δ) := by
      unfold affineScalePoly; simp
    rw [h1]; exact affineScalePoly_monic hf₁_mon one_ne_zero (-δ)
  have hfτ_deg : f_τ.natDegree = n := by
    rw [hfτ_eq]
    have h1 : f₁.comp (X + C (-δ)) = affineScalePoly f₁ 1 (-δ) := by
      unfold affineScalePoly; simp
    rw [h1]; exact (affineScalePoly_natDegree f₁ one_ne_zero (-δ)).trans hf₁_deg
  have hfτ_coeff_sum :
      ∀ i : ℕ,
        f_τ.coeff i =
          ∑ j ∈ Finset.range (n + 1),
            f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K)) := by
    intro i
    rw [hfτ_eq]
    have hcomp_sum :
        f₁.comp (X + C (-δ)) =
          ∑ j ∈ Finset.range (n + 1), C (f₁.coeff j) * (X + C (-δ)) ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f₁, hf₁_deg]
      have hrec :
          ∀ m : ℕ,
            (∑ j ∈ Finset.range m, C (f₁.coeff j) * (X : K[X]) ^ j).comp (X + C (-δ)) =
              ∑ j ∈ Finset.range m, C (f₁.coeff j) * (X + C (-δ)) ^ j := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, Polynomial.add_comp, ih, Polynomial.mul_comp,
            Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Finset.sum_range_succ]
      exact hrec (n + 1)
    rw [hcomp_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  refine ⟨τ, hτ_S₀, fun i => ?_⟩
  have hRHS_extra_nn :
      0 ≤ K_const * D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
    have hrw : K_const * D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) =
        K_const * M_main := by dsimp only [M_main]; ring
    rw [hrw]
    exact mul_nonneg hK_const_pos.le (zero_le_one.trans hM_ge1)
  by_cases hgt : n < i
  · rw [show (f.comp (X + C τ)).coeff i = 0 from
        Polynomial.coeff_eq_zero_of_natDegree_lt (hfτ_deg.trans_lt hgt),
      absoluteLogHeight_zero]
    exact add_nonneg (absoluteLogHeight_nonneg _) hRHS_extra_nn
  by_cases hieq : i = n
  · have hlc : (f.comp (X + Polynomial.C τ)).coeff n = 1 := by
      have := hfτ_mon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hfτ_deg] at this
    rw [hieq, hlc, absoluteLogHeight_one]
    exact add_nonneg (absoluteLogHeight_nonneg _) hRHS_extra_nn
  -- Main case: `i < n`
  let S_all : Finset (FinitePlace K) :=
    posLogFinSupport (f_τ.coeff i) ∪
      posLogFinSupport f.discr ∪
      posLogFinSupport δ ∪
      (Finset.Icc 2 n).biUnion fun m => posLogFinSupport (projectiveRootInvariant f₁ m)
  -- Finite-place ultrametric `posLog` bound at every `v ∈ S_all`
  have hv_posLog_le :
      ∀ v : FinitePlace K,
        Real.posLog (v (f_τ.coeff i)) ≤
          Real.posLog (v f.discr) +
            (∑ m ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ m))) +
            (n : ℝ) * Real.posLog (v δ) := by
    intro v
    let M_v : ℝ :=
      max 1 (v f.discr) *
        ∏ m ∈ Finset.Icc 2 n, max 1 (v (projectiveRootInvariant f₁ m))
    have hMv_ge1 : 1 ≤ M_v :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _)
        (finset_one_le_prod_real _ _ fun _ _ => le_max_left 1 _)
    have hterm_le :
        ∀ j ∈ Finset.range (n + 1),
          v (f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) ≤
            M_v * (max 1 (v δ)) ^ n := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, map_mul, map_pow, map_neg_eq_map]
      have h1 : v (f₁.coeff j) ≤ M_v := by
        have hc := depressed_coeff_le_discr_mul_prod_invariants hf₁_mon hf₁_deg hn3 hf₁_sub
          (hf₁_discr.symm ▸ hΔ_ne) v (map_zero v) (map_one v) (apply_nonneg v) (map_mul v) j hj_le
        rwa [hf₁_discr] at hc
      have h2 : (v δ) ^ (j - i) ≤ (max 1 (v δ)) ^ n :=
        (pow_le_pow_left₀ (apply_nonneg v _) (le_max_right 1 _) (j - i)).trans
          (pow_le_pow_right₀ (le_max_left 1 _) (by omega))
      have h3 : v ((j.choose i : ℕ) : K) ≤ 1 :=
        IsSIntegral.natCast ∅ (j.choose i) v (Finset.notMem_empty v)
      have h23 : (v δ) ^ (j - i) * v ((j.choose i : ℕ) : K) ≤ (max 1 (v δ)) ^ n := by
        calc
          (v δ) ^ (j - i) * v ((j.choose i : ℕ) : K)
            ≤ (max 1 (v δ)) ^ n * 1 :=
              mul_le_mul h2 h3 (apply_nonneg v _) (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)
          _ = (max 1 (v δ)) ^ n := mul_one _
      exact mul_le_mul h1 h23 (mul_nonneg (pow_nonneg (apply_nonneg v _) _) (apply_nonneg v _))
        (zero_le_one.trans hMv_ge1)
    have hsum_v : v (f_τ.coeff i) ≤ M_v * (max 1 (v δ)) ^ n := by
      rw [hfτ_coeff_sum i]
      have hB_ge1 : 1 ≤ M_v * (max 1 (v δ)) ^ n :=
        one_le_mul_of_one_le_of_one_le hMv_ge1 (one_le_pow₀ (le_max_left 1 _))
      have hultra :
          ∀ (A : Finset ℕ),
            (∀ j ∈ A,
              v (f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) ≤
                M_v * (max 1 (v δ)) ^ n) →
            v (∑ j ∈ A, f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) ≤
              M_v * (max 1 (v δ)) ^ n := by
        intro A
        induction A using Finset.cons_induction with
        | empty =>
          intro _
          rw [Finset.sum_empty, map_zero]
          linarith
        | cons a B _ ih =>
          intro hAB
          rw [Finset.sum_cons]
          exact (FinitePlace.add_le v _ _).trans
            (max_le (hAB a (Finset.mem_cons_self a B))
              (ih fun b hb => hAB b (Finset.mem_cons_of_mem hb)))
      exact hultra (Finset.range (n + 1)) hterm_le
    have hpos_mono := Real.posLog_le_posLog (by linarith [apply_nonneg v (f_τ.coeff i)]) hsum_v
    have hB_ge1 : 1 ≤ M_v * (max 1 (v δ)) ^ n :=
      one_le_mul_of_one_le_of_one_le hMv_ge1 (one_le_pow₀ (le_max_left 1 _))
    rw [Real.posLog_eq_log_max_one (zero_le_one.trans hB_ge1), max_eq_right hB_ge1,
      Real.log_mul (zero_lt_one.trans_le hMv_ge1).ne'
        (pow_pos (zero_lt_one.trans_le (le_max_left 1 _)) _).ne',
      Real.log_pow] at hpos_mono
    have hlog_Mv :
        Real.log M_v =
          Real.posLog (v f.discr) +
            ∑ m ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ m)) := by
      dsimp only [M_v]
      have hp_pos : 0 < ∏ m ∈ Finset.Icc 2 n, max 1 (v (projectiveRootInvariant f₁ m)) :=
        Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left 1 _)
      rw [Real.log_mul (zero_lt_one.trans_le (le_max_left 1 _)).ne' hp_pos.ne',
        Real.log_prod fun _ _ => (zero_lt_one.trans_le (le_max_left 1 _)).ne',
        ← Real.posLog_eq_log_max_one (apply_nonneg v _)]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Real.posLog_eq_log_max_one (apply_nonneg v _)]
    have hlog_δ : Real.log (max 1 (v δ)) = Real.posLog (v δ) :=
      (Real.posLog_eq_log_max_one (apply_nonneg v _)).symm
    rwa [hlog_Mv, hlog_δ] at hpos_mono
  -- Infinite-place archimedean `posLog` bound at every `w : InfinitePlace K`
  have hw_posLog_le :
      ∀ w : InfinitePlace K,
        Real.posLog (w (f_τ.coeff i)) ≤
          Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) +
            Real.posLog (w f.discr) +
            (∑ m ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ m))) +
            (n : ℝ) * Real.posLog (w δ) := by
    intro w
    let M_w : ℝ :=
      max 1 (w f.discr) *
        ∏ m ∈ Finset.Icc 2 n, max 1 (w (projectiveRootInvariant f₁ m))
    have hMw_ge1 : 1 ≤ M_w :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _)
        (finset_one_le_prod_real _ _ fun _ _ => le_max_left 1 _)
    have hterm_le :
        ∀ j ∈ Finset.range (n + 1),
          w (f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) ≤
            ((2 ^ n : ℕ) : ℝ) * (M_w * (max 1 (w δ)) ^ n) := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hw_neg : w (-δ) = w δ := w.val.map_neg δ
      rw [map_mul, map_mul, map_pow, hw_neg]
      have h1 : w (f₁.coeff j) ≤ M_w := by
        have hc := depressed_coeff_le_discr_mul_prod_invariants hf₁_mon hf₁_deg hn3 hf₁_sub
          (hf₁_discr.symm ▸ hΔ_ne) w (map_zero w) (map_one w) (apply_nonneg w) (map_mul w) j hj_le
        rwa [hf₁_discr] at hc
      have h2 : (w δ) ^ (j - i) ≤ (max 1 (w δ)) ^ n :=
        (pow_le_pow_left₀ (apply_nonneg w _) (le_max_right 1 _) (j - i)).trans
          (pow_le_pow_right₀ (le_max_left 1 _) (by omega))
      have h3 : w ((j.choose i : ℕ) : K) ≤ ((2 ^ n : ℕ) : ℝ) := by
        have ha : w ((j.choose i : ℕ) : K) ≤ ((j.choose i : ℕ) : ℝ) :=
          infinitePlace_natCast_le w (j.choose i)
        have hb : j.choose i ≤ 2 ^ n :=
          (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by norm_num) hj_le)
        exact ha.trans (by exact_mod_cast hb)
      have h12 : w (f₁.coeff j) * (w δ) ^ (j - i) ≤ M_w * (max 1 (w δ)) ^ n :=
        mul_le_mul h1 h2 (pow_nonneg (apply_nonneg w _) _) (zero_le_one.trans hMw_ge1)
      have hmul := mul_le_mul h12 h3 (apply_nonneg w _)
        (mul_nonneg (zero_le_one.trans hMw_ge1) (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
      linarith
    have hsum_w :
        w (f_τ.coeff i) ≤ (((n + 1) * 2 ^ n : ℕ) : ℝ) * (M_w * (max 1 (w δ)) ^ n) := by
      rw [hfτ_coeff_sum i]
      have htri :
          ∀ (A : Finset ℕ),
            w (∑ j ∈ A, f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) ≤
              ∑ j ∈ A, w (f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) := by
        intro A
        induction A using Finset.cons_induction with
        | empty => simp
        | cons a B _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          have hadd :
              w (f₁.coeff a * ((-δ) ^ (a - i) * ((a.choose i : ℕ) : K)) +
                  ∑ j ∈ B, f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) ≤
                w (f₁.coeff a * ((-δ) ^ (a - i) * ((a.choose i : ℕ) : K))) +
                  w (∑ j ∈ B, f₁.coeff j * ((-δ) ^ (j - i) * ((j.choose i : ℕ) : K))) :=
            w.val.add_le _ _
          linarith
      have hle := (htri (Finset.range (n + 1))).trans
        ((Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_const _))
      rw [nsmul_eq_mul, Finset.card_range] at hle
      have hcast : ((n + 1 : ℕ) : ℝ) * (((2 ^ n : ℕ) : ℝ) * (M_w * (max 1 (w δ)) ^ n)) =
          (((n + 1) * 2 ^ n : ℕ) : ℝ) * (M_w * (max 1 (w δ)) ^ n) := by
        push_cast; ring
      rwa [hcast] at hle
    have hpos_mono := Real.posLog_le_posLog (by linarith [apply_nonneg w (f_τ.coeff i)]) hsum_w
    have hc_ge1 : (1 : ℝ) ≤ (((n + 1) * 2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (n + 1) * 2 ^ n by
        exact Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)))
    have hB_ge1 : 1 ≤ (((n + 1) * 2 ^ n : ℕ) : ℝ) * (M_w * (max 1 (w δ)) ^ n) :=
      one_le_mul_of_one_le_of_one_le hc_ge1
        (one_le_mul_of_one_le_of_one_le hMw_ge1 (one_le_pow₀ (le_max_left 1 _)))
    rw [Real.posLog_eq_log_max_one (zero_le_one.trans hB_ge1), max_eq_right hB_ge1,
      Real.log_mul (zero_lt_one.trans_le hc_ge1).ne'
        (mul_pos (zero_lt_one.trans_le hMw_ge1)
          (pow_pos (zero_lt_one.trans_le (le_max_left 1 _)) _)).ne',
      Real.log_mul (zero_lt_one.trans_le hMw_ge1).ne'
        (pow_pos (zero_lt_one.trans_le (le_max_left 1 _)) _).ne',
      Real.log_pow] at hpos_mono
    have hlog_Mw :
        Real.log M_w =
          Real.posLog (w f.discr) +
            ∑ m ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ m)) := by
      dsimp only [M_w]
      have hp_pos : 0 < ∏ m ∈ Finset.Icc 2 n, max 1 (w (projectiveRootInvariant f₁ m)) :=
        Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left 1 _)
      rw [Real.log_mul (zero_lt_one.trans_le (le_max_left 1 _)).ne' hp_pos.ne',
        Real.log_prod fun _ _ => (zero_lt_one.trans_le (le_max_left 1 _)).ne',
        ← Real.posLog_eq_log_max_one (apply_nonneg w _)]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Real.posLog_eq_log_max_one (apply_nonneg w _)]
    have hlog_δ : Real.log (max 1 (w δ)) = Real.posLog (w δ) :=
      (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm
    rw [hlog_Mw, hlog_δ] at hpos_mono
    linarith
  -- 4. Sum across all finite places in `S_all` and all infinite places to get sharp `1 * h_K(f.discr)`
  have hLH_fτ :
      Height.logHeight₁ (f_τ.coeff i) =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (f_τ.coeff i))) +
          ∑ v ∈ S_all, Real.posLog (v (f_τ.coeff i)) :=
    logHeight₁_eq_sum_of_posLogFinSupport_subset _
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have hLH_Δ :
      Height.logHeight₁ f.discr =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w f.discr)) +
          ∑ v ∈ S_all, Real.posLog (v f.discr) :=
    logHeight₁_eq_sum_of_posLogFinSupport_subset _
      ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have hLH_δ :
      Height.logHeight₁ δ =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w δ)) +
          ∑ v ∈ S_all, Real.posLog (v δ) :=
    logHeight₁_eq_sum_of_posLogFinSupport_subset _
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hLH_J :
      ∀ m ∈ Finset.Icc 2 n,
        Height.logHeight₁ (projectiveRootInvariant f₁ m) =
          (∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ m))) +
            ∑ v ∈ S_all, Real.posLog (v (projectiveRootInvariant f₁ m)) := by
    intro m hm
    refine logHeight₁_eq_sum_of_posLogFinSupport_subset _ fun v hv => ?_
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hm, hv⟩)
  have hsum_fin :
      (∑ v ∈ S_all, Real.posLog (v (f_τ.coeff i))) ≤
        (∑ v ∈ S_all, Real.posLog (v f.discr)) +
          (∑ m ∈ Finset.Icc 2 n,
            ∑ v ∈ S_all, Real.posLog (v (projectiveRootInvariant f₁ m))) +
          (n : ℝ) * ∑ v ∈ S_all, Real.posLog (v δ) := by
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ S_all) => hv_posLog_le v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum] at h1
    exact h1
  have hsum_inf :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (f_τ.coeff i))) ≤
        (d : ℝ) * Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) +
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w f.discr)) +
          (∑ m ∈ Finset.Icc 2 n,
            ∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ m))) +
          (n : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w δ) := by
    have hper :
        ∀ w : InfinitePlace K,
          (w.mult : ℝ) * Real.posLog (w (f_τ.coeff i)) ≤
            (w.mult : ℝ) * Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) +
              (w.mult : ℝ) * Real.posLog (w f.discr) +
              (∑ m ∈ Finset.Icc 2 n,
                (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ m))) +
              (n : ℝ) * ((w.mult : ℝ) * Real.posLog (w δ)) := by
      intro w
      have hm := mul_le_mul_of_nonneg_left (hw_posLog_le w) (Nat.cast_nonneg w.mult)
      have hrw :
          (w.mult : ℝ) *
              (Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) + Real.posLog (w f.discr) +
                (∑ m ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ m))) +
                (n : ℝ) * Real.posLog (w δ)) =
            (w.mult : ℝ) * Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) +
              (w.mult : ℝ) * Real.posLog (w f.discr) +
              (∑ m ∈ Finset.Icc 2 n,
                (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ m))) +
              (n : ℝ) * ((w.mult : ℝ) * Real.posLog (w δ)) := by
        rw [mul_add, mul_add, mul_add, Finset.mul_sum]
        ring
      rwa [hrw] at hm
    have h1 := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (InfinitePlace K))) => hper w
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm, ← Finset.mul_sum, ← Finset.sum_mul] at h1
    have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    rwa [hmult] at h1
  have hJ_comb :
      (∑ m ∈ Finset.Icc 2 n,
          ∑ w : InfinitePlace K,
            (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ m))) +
        (∑ m ∈ Finset.Icc 2 n,
          ∑ v ∈ S_all, Real.posLog (v (projectiveRootInvariant f₁ m))) =
        (d : ℝ) * ∑ m ∈ Finset.Icc 2 n,
          absoluteLogHeight (projectiveRootInvariant f₁ m) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← hLH_J m hm, logHeight₁_eq_finrank_mul_absoluteLogHeight]
  have hLH_tot :
      Height.logHeight₁ (f_τ.coeff i) ≤
        Height.logHeight₁ f.discr +
          (d : ℝ) * (∑ m ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ m)) +
          (n : ℝ) * Height.logHeight₁ δ +
          (d : ℝ) * Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) := by
    have hLH_nδ :
        (n : ℝ) * Height.logHeight₁ δ =
          (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w δ)) +
            (n : ℝ) * ∑ v ∈ S_all, Real.posLog (v δ) := by
      rw [hLH_δ, mul_add]
    linarith [hLH_fτ, hLH_Δ, hLH_nδ, hsum_fin, hsum_inf, hJ_comb]
  have hheight_step :
      absoluteLogHeight (f_τ.coeff i) ≤
        absoluteLogHeight f.discr +
          (∑ m ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ m)) +
          (n : ℝ) * absoluteLogHeight δ +
          Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hLH_tot hd_rpos.le
    have hrw :
        (Height.logHeight₁ f.discr +
            (d : ℝ) * (∑ m ∈ Finset.Icc 2 n,
              absoluteLogHeight (projectiveRootInvariant f₁ m)) +
            (n : ℝ) * Height.logHeight₁ δ +
            (d : ℝ) * Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ)) / (d : ℝ) =
          Height.logHeight₁ f.discr / (d : ℝ) +
            (∑ m ∈ Finset.Icc 2 n,
              absoluteLogHeight (projectiveRootInvariant f₁ m)) +
            (n : ℝ) * (Height.logHeight₁ δ / (d : ℝ)) +
            Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) := by
      field_simp [hd_rpos.ne']
    rw [hrw] at hdiv
    simpa only [absoluteLogHeight] using hdiv
  -- 5. Absorb `∑ h_K(J_m) + n * h_K(δ) + log ((n + 1) * 2^n)` into `K_const * M_main`
  have hhalf_logD_le : (1 / 2) * Real.log D_K ≤ M_main := by
    have h1 : (1 / 2) * Real.log D_K ≤ Real.log D_K := by
      linarith [Real.log_nonneg hDK_ge1]
    have h2 : Real.log D_K ≤ D_K := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hDK_ge1)]
    have h3 : D_K ≤ D_K ^ ((m_n : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one D_K]
      exact Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by
        have : (6 : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast hmn_ge6
        linarith)
    have h4 : D_K ^ ((m_n : ℝ) + ε) ≤ M_main :=
      le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
        (Real.one_le_rpow hNS_ge1 (by positivity))
    exact ((h1.trans h2).trans h3).trans h4
  have hδ_M :
      absoluteLogHeight δ ≤
        (2 * Real.log (n : ℝ) +
            (d_max : ℝ) * Real.log ((4 * (d_max + 1) : ℕ) : ℝ) + 1) * M_main := by
    have hc_nn :
        0 ≤ 2 * Real.log (n : ℝ) + (d_max : ℝ) * Real.log ((4 * (d_max + 1) : ℕ) : ℝ) := by
      have hl1 : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hl2 : 0 ≤ Real.log ((4 * (d_max + 1) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * (d_max + 1) by omega))
      positivity
    have hc_M := le_mul_of_one_le_right hc_nn hM_ge1
    linarith
  have hnδ_M := mul_le_mul_of_nonneg_left hδ_M (Nat.cast_nonneg n)
  have hJ_M :
      (∑ m ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ m)) ≤
        C_inv * M_main := by
    have hrw : C_inv * D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) =
        C_inv * M_main := by dsimp only [M_main]; ring
    rwa [← hrw]
  have hlog2n_M :
      Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) ≤
        Real.log (((n + 1) * 2 ^ n : ℕ) : ℝ) * M_main :=
    le_mul_of_one_le_right
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ (n + 1) * 2 ^ n by
        exact Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)))))
      hM_ge1
  have hC_eq :
      K_const * M_main =
        K_const * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  change absoluteLogHeight (f_τ.coeff i) ≤ _
  rw [← hC_eq]
  dsimp only [K_const]
  nlinarith [hheight_step, hnδ_M, hJ_M, hlog2n_M, hM_ge1]

end TruthMines.HyperellipticEffectiveShafarevich
