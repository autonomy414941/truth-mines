module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
public import TruthMines.Results.HyperellipticEffectiveShafarevich.EffectiveHyperellipticShafarevich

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

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
open NumberField Polynomial MeasureTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.Core (absoluteLogHeight_le_of_forall_finitePlace_le_one infinitePlace_natCast_le)

namespace TruthMines.HyperellipticEffectiveShafarevich

export TruthMines.Core (exists_infinitePlace_one_le_of_ringOfIntegers_ne_zero
  infinitePlace_le_eucl_mixed_norm exists_ringOfIntegers_arch_approx
  natCast_le_ordPlace_of_mem_pow_maximalIdeal exists_sIntegral_trace_approx)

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
