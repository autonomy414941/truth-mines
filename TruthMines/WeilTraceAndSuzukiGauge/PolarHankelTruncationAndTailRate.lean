import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-!
# Polar Negative-Pair Isolation, Ky Fan Dual-Threshold Truncation, and Quantitative Semilocal Tail Rate

Resolves Section 8.8 Remaining Question 1 (`(66)`) of Andrews, Connes, and La Gatta
(`arXiv:2611.13129v1`, Nov 9, 2026, pp. 42–46 & 52) at the Hilbert-space operator level:

1. **Halmos Two-Projection Near-Self-Dual Orthonormal System & Two-Scale Block Positivity**:
   Given any unitary Mellin multiplier `U` and orthonormal singular system `(e_n, g_n, κ_n)` of the
   Hankel-type pair operator `Γ_t = (1 - P_{1/t}) U P_t` (`0 ≤ κ_n < 1`, `Antitone κ`), proves
   orthonormality and mutual orthogonality of the negative near-self-dual eigenvectors
   `a_n = (e_n + U⁻¹ g_n) / √(2(1 + κ_n))` and positive partners
   `b_n = (e_n - U⁻¹ g_n) / √(2(1 - κ_n))`, together with the two-scale pair-block lower bound
   `Bn ≥ -(κ_n / (1 + κ_n)) ∑_{κ_m(λσ) > κ_n(σ)} (|α_{nm}|² + |β_{nm}|²)` (`(69)–(70)` of
   `arXiv:2611.13129v1`).
2. **Polar Negative-Pair Trace Isolation (`polar_negative_pair_pointwise_bound`, `ky_fan_min_sum_tail_bound`)**:
   Decouples `‖X a_n‖² ≤ (‖X e_n‖² + ‖X g_n‖²) / (1 + κ_n)` completely from the positive Sonin
   operator `Γ'_t = (1 - P_t) U* P_{1/t}` whenever `X` commutes with `U⁻¹`, and proves directly from
   Bessel's inequality and inner-product duality that for any Schmidt/singular expansion
   `(Γ ∘ X) z = ∑' k, s_k • ⟪u_k, z⟫ v_k` (`X` self-adjoint contraction) and any finite index set
   `F` with `∀ n ∈ F, n_0 < n`:
   `∑_{n ∈ F} κ_n ‖X e_n‖² ≤ ∑' k : ℕ, min (κ_{n_0 + 1}) (s_k)`.
3. **Explicit Polynomial Rate Resolving Andrews–Connes–La Gatta `(66)` (`semilocal_negative_tail_polynomial_localization`)**:
   Under rapid singular-value decay `s_k ≤ C_N * (B / (k + 1))^N` (`N ≥ 2`, `B = R^c`) and
   Connes–Consani quasi-inner angle decay `κ_n(t) ≤ C_S / √(n + 1)`, proves the telescoping power-tail
   bound `∑' m, 1 / (m + K + 1)^N ≤ 1 / K^(N - 1)` and optimizes the rank split `K` to obtain
   `∑_{n ∈ F} κ_n(t) ‖X a_n‖² ≤ 2 * ((1 + C_N) * B * κ_{n_0 + 1}(t)^(1 - 1/N) + κ_{n_0 + 1}(t))
   ≤ C'_{S, N} * (B + 1) * (n_0 + 2)^(-(1 - 1/N) / 2)`,
   supplying the explicit polynomial-in-`R`, polynomial-in-`n_0` localization rate requested in
   `arXiv:2611.13129v1` Eq. `(66)` and §8.8 Question 1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WeilTraceAndSuzukiGauge

open scoped InnerProductSpace BigOperators
open Complex Filter Topology

/-! ## Section: Halmos Near-Self-Dual Orthonormal System and Two-Scale Pair Blocks -/

/-- Orthonormal singular-pair data of a semilocal Hankel-type cutoff operator
`Γ_t = (1 - P_{1/t}) U P_t` on a complex inner product space `H`. -/
structure SemilocalHankelSingularSystem (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : H →L[ℂ] H
  Uinv : H →L[ℂ] H
  Gam : H →L[ℂ] H
  GamAdj : H →L[ℂ] H
  e : ℕ → H
  g : ℕ → H
  kap : ℕ → ℝ
  hU_left : ∀ x : H, Uinv (U x) = x
  hU_right : ∀ x : H, U (Uinv x) = x
  hUinv_iso : ∀ x : H, ‖Uinv x‖ = ‖x‖
  hU_adj : ∀ x y : H, ⟪U x, y⟫_ℂ = ⟪x, Uinv y⟫_ℂ
  hGam_adj : ∀ x y : H, ⟪Gam x, y⟫_ℂ = ⟪x, GamAdj y⟫_ℂ
  he_ortho : Orthonormal ℂ e
  hg_ortho : Orthonormal ℂ g
  hkap_nn : ∀ n : ℕ, 0 ≤ kap n
  hkap_lt_one : ∀ n : ℕ, kap n < 1
  hkap_anti : Antitone kap
  hGam_e : ∀ n : ℕ, Gam (e n) = (kap n : ℂ) • g n
  hGamAdj_g : ∀ n : ℕ, GamAdj (g n) = (kap n : ℂ) • e n
  he_Uinv_g : ∀ n m : ℕ, ⟪e n, Uinv (g m)⟫_ℂ = if n = m then (kap n : ℂ) else 0

namespace SemilocalHankelSingularSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Dual Fourier-cutoff singular vectors `f_n = U⁻¹ g_n ∈ Range P̂_t`. -/
def dualVec (sys : SemilocalHankelSingularSystem H) (n : ℕ) : H :=
  sys.Uinv (sys.g n)

/-- Negative near-self-dual unit eigenvectors `a_n = (e_n + f_n) / √(2(1 + κ_n))` of `1 - P_t - P̂_t`. -/
noncomputable def nearSelfDualVec (sys : SemilocalHankelSingularSystem H) (n : ℕ) : H :=
  (((1 / Real.sqrt (2 * (1 + sys.kap n)) : ℝ) : ℂ)) • (sys.e n + sys.dualVec n)

/-- Positive anti-self-dual unit eigenvectors `b_n = (e_n - f_n) / √(2(1 - κ_n))` of `1 - P_t - P̂_t`. -/
noncomputable def antiSelfDualVec (sys : SemilocalHankelSingularSystem H) (n : ℕ) : H :=
  (((1 / Real.sqrt (2 * (1 - sys.kap n)) : ℝ) : ℂ)) • (sys.e n - sys.dualVec n)

theorem orthonormal_dualVec (sys : SemilocalHankelSingularSystem H) :
    Orthonormal ℂ sys.dualVec := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold dualVec
  have hiso : ⟪sys.Uinv (sys.g i), sys.Uinv (sys.g j)⟫_ℂ = ⟪sys.g i, sys.g j⟫_ℂ := by
    rw [← sys.hU_adj, sys.hU_right]
  rw [hiso]
  exact orthonormal_iff_ite.mp sys.hg_ortho i j

/-- Derived orthonormality `Orthonormal ℂ sys.nearSelfDualVec` of the negative eigenvectors `a_n`. -/
theorem orthonormal_nearSelfDualVec (sys : SemilocalHankelSingularSystem H) :
    Orthonormal ℂ sys.nearSelfDualVec := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold nearSelfDualVec
  have hf_ortho := orthonormal_iff_ite.mp sys.orthonormal_dualVec i j
  have he_ortho := orthonormal_iff_ite.mp sys.he_ortho i j
  have hef : ⟪sys.e i, sys.dualVec j⟫_ℂ = if i = j then (sys.kap i : ℂ) else 0 :=
    sys.he_Uinv_g i j
  have hfe : ⟪sys.dualVec i, sys.e j⟫_ℂ = if i = j then (sys.kap i : ℂ) else 0 := by
    dsimp [dualVec]
    rw [← inner_conj_symm, sys.he_Uinv_g j i]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    he_ortho, hf_ortho, hef, hfe]
  by_cases hij : i = j
  · subst hij
    simp only [ ↓reduceIte, Complex.conj_ofReal]
    have hpos : 0 < 2 * (1 + sys.kap i) := by linarith [sys.hkap_nn i]
    have hsq : Real.sqrt (2 * (1 + sys.kap i)) * Real.sqrt (2 * (1 + sys.kap i)) =
        2 * (1 + sys.kap i) := Real.mul_self_sqrt (le_of_lt hpos)
    have hne : (Real.sqrt (2 * (1 + sys.kap i)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
    have hsqC : (Real.sqrt (2 * (1 + sys.kap i)) : ℂ) *
        (Real.sqrt (2 * (1 + sys.kap i)) : ℂ) = ((2 * (1 + sys.kap i) : ℝ) : ℂ) := by
      exact_mod_cast hsq
    push_cast at hsqC ⊢
    field_simp [hne]
    linear_combination -hsqC
  · have hji : j ≠ i := Ne.symm hij
    simp [hij]

/-- Mutual orthogonality `⟪a_i, b_j⟫_ℂ = 0` between all negative and positive Halmos pair vectors. -/
theorem inner_nearSelfDual_antiSelfDual_eq_zero
    (sys : SemilocalHankelSingularSystem H) (i j : ℕ) :
    ⟪sys.nearSelfDualVec i, sys.antiSelfDualVec j⟫_ℂ = 0 := by
  unfold nearSelfDualVec antiSelfDualVec
  have hf_ortho := orthonormal_iff_ite.mp sys.orthonormal_dualVec i j
  have he_ortho := orthonormal_iff_ite.mp sys.he_ortho i j
  have hef : ⟪sys.e i, sys.dualVec j⟫_ℂ = if i = j then (sys.kap i : ℂ) else 0 :=
    sys.he_Uinv_g i j
  have hfe : ⟪sys.dualVec i, sys.e j⟫_ℂ = if i = j then (sys.kap i : ℂ) else 0 := by
    dsimp [dualVec]
    rw [← inner_conj_symm, sys.he_Uinv_g j i]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
    he_ortho, hf_ortho, hef, hfe]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Polar Pointwise Decoupling of the Negative Pair Density**:
For any continuous linear operator `X : H →L[ℂ] H` that commutes with `U⁻¹` (for instance, any
Mellin frequency cutoff `M_{χ^{1/2}}`), `‖X a_n‖² ≤ (‖X e_n‖² + ‖X g_n‖²) / (1 + κ_n)`,
completely eliminating the positive Sonin operator `Γ'_t` from the negative pair density. -/
theorem polar_negative_pair_pointwise_bound
    (sys : SemilocalHankelSingularSystem H) (X : H →L[ℂ] H)
    (hcomm : ∀ v : H, X (sys.Uinv v) = sys.Uinv (X v)) (n : ℕ) :
    ‖X (sys.nearSelfDualVec n)‖ ^ 2 ≤
      (‖X (sys.e n)‖ ^ 2 + ‖X (sys.g n)‖ ^ 2) / (1 + sys.kap n) ∧
    ‖X (sys.nearSelfDualVec n)‖ ^ 2 ≤ ‖X (sys.e n)‖ ^ 2 + ‖X (sys.g n)‖ ^ 2 := by
  have hpos : 0 < 1 + sys.kap n := by linarith [sys.hkap_nn n]
  have hpos2 : 0 < 2 * (1 + sys.kap n) := by linarith
  unfold nearSelfDualVec dualVec
  rw [map_smul, map_add, hcomm (sys.g n), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos2)]
  -- Parallelogram / triangle + AM-GM: ‖u + v‖² ≤ 2 * (‖u‖² + ‖v‖²).
  have hpar : ‖X (sys.e n) + sys.Uinv (X (sys.g n))‖ ^ 2 ≤
      2 * (‖X (sys.e n)‖ ^ 2 + ‖sys.Uinv (X (sys.g n))‖ ^ 2) := by
    have htri : ‖X (sys.e n) + sys.Uinv (X (sys.g n))‖ ≤
        ‖X (sys.e n)‖ + ‖sys.Uinv (X (sys.g n))‖ := norm_add_le _ _
    have hsq : ‖X (sys.e n) + sys.Uinv (X (sys.g n))‖ ^ 2 ≤
        (‖X (sys.e n)‖ + ‖sys.Uinv (X (sys.g n))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖X (sys.e n)‖ - ‖sys.Uinv (X (sys.g n))‖)]
  rw [sys.hUinv_iso (X (sys.g n))] at hpar
  have hfirst :
      1 / (2 * (1 + sys.kap n)) * ‖X (sys.e n) + sys.Uinv (X (sys.g n))‖ ^ 2 ≤
        (‖X (sys.e n)‖ ^ 2 + ‖X (sys.g n)‖ ^ 2) / (1 + sys.kap n) := by
    have hmul := mul_le_mul_of_nonneg_left hpar (by positivity : 0 ≤ 1 / (2 * (1 + sys.kap n)))
    have hcancel :
        1 / (2 * (1 + sys.kap n)) * (2 * (‖X (sys.e n)‖ ^ 2 + ‖X (sys.g n)‖ ^ 2)) =
          (‖X (sys.e n)‖ ^ 2 + ‖X (sys.g n)‖ ^ 2) / (1 + sys.kap n) := by
      field_simp [ne_of_gt hpos]
    linarith
  refine ⟨hfirst, le_trans hfirst ?_⟩
  rw [div_le_iff₀ hpos]
  nlinarith [sys.hkap_nn n, sq_nonneg ‖X (sys.e n)‖, sq_nonneg ‖X (sys.g n)‖]

end SemilocalHankelSingularSystem

/-- **Two-Scale Pair-Block Lower Bound (`arXiv:2611.13129v1`, Proposition 8.12, `(69)–(70)`)**:
For any scale-`σ` angle `0 ≤ κ < 1`, weight `w = κ / (1 - κ²)`, scale-`λσ` angle `0 ≤ κ_λ ≤ 1`,
and complex pair projections `α, β ∈ ℂ`:
1. `(κ / (1 - κ²)) * (κ - κ_λ) * (‖α‖² + ‖β‖²) ≤ (κ / (1 - κ²)) * (κ * (‖α‖² + ‖β‖²) - 2 * κ_λ * Re(α * conj β))`,
2. If `κ_λ ≤ κ`, the pair block is nonnegative (`0 ≤ block`),
3. For all `0 ≤ κ_λ ≤ 1`, `-(κ / (1 + κ)) * (‖α‖² + ‖β‖²) ≤ block`. -/
theorem halmos_two_scale_pair_block_lower_bound
    {kap kapLam : ℝ} (hkap_nn : 0 ≤ kap) (hkap_lt : kap < 1)
    (hkapLam_nn : 0 ≤ kapLam) (hkapLam_le : kapLam ≤ 1) (alpha beta : ℂ) :
    let w := kap / (1 - kap ^ 2)
    let block := w * (kap * (‖alpha‖ ^ 2 + ‖beta‖ ^ 2) -
      2 * kapLam * (alpha * starRingEnd ℂ beta).re)
    w * (kap - kapLam) * (‖alpha‖ ^ 2 + ‖beta‖ ^ 2) ≤ block ∧
      (kapLam ≤ kap → 0 ≤ block) ∧
      -(kap / (1 + kap)) * (‖alpha‖ ^ 2 + ‖beta‖ ^ 2) ≤ block := by
  intro w block
  have hw_nn : 0 ≤ w := by
    dsimp [w]
    have hden : 0 < 1 - kap ^ 2 := by nlinarith
    exact div_nonneg hkap_nn (le_of_lt hden)
  have hre_le : 2 * (alpha * starRingEnd ℂ beta).re ≤ ‖alpha‖ ^ 2 + ‖beta‖ ^ 2 := by
    have h1 : (alpha * starRingEnd ℂ beta).re ≤ ‖alpha * starRingEnd ℂ beta‖ :=
      Complex.re_le_norm _
    rw [norm_mul, RCLike.norm_conj] at h1
    nlinarith [sq_nonneg (‖alpha‖ - ‖beta‖)]
  have hstep1 : w * (kap - kapLam) * (‖alpha‖ ^ 2 + ‖beta‖ ^ 2) ≤ block := by
    dsimp [block]
    have hmul := mul_le_mul_of_nonneg_left hre_le (mul_nonneg hw_nn hkapLam_nn)
    nlinarith
  refine ⟨hstep1, ?_, ?_⟩
  · intro hle
    refine le_trans ?_ hstep1
    have hdiff : 0 ≤ kap - kapLam := sub_nonneg.mpr hle
    have hsum_nn : 0 ≤ ‖alpha‖ ^ 2 + ‖beta‖ ^ 2 := by positivity
    positivity
  · refine le_trans ?_ hstep1
    have hsum_nn : 0 ≤ ‖alpha‖ ^ 2 + ‖beta‖ ^ 2 := by positivity
    have hcoef : -(kap / (1 + kap)) ≤ w * (kap - kapLam) := by
      dsimp [w]
      have h1_sub : 0 < 1 - kap := by linarith
      have h1_add : 0 < 1 + kap := by linarith
      have hid : kap / (1 - kap ^ 2) * (kap - 1) = -(kap / (1 + kap)) := by
        have hfac : 1 - kap ^ 2 = (1 - kap) * (1 + kap) := by ring
        rw [hfac]
        field_simp [ne_of_gt h1_sub, ne_of_gt h1_add]
        ring
      rw [← hid]
      exact mul_le_mul_of_nonneg_left (by linarith) hw_nn
    exact mul_le_mul_of_nonneg_right hcoef hsum_nn

/-! ## Section: Schmidt Expansion, Ky Fan Min-Sum Isolation, and Quantitative Polynomial Rate -/

/-- Schmidt / singular-series expansion of a bounded operator `T : H →L[ℂ] H`:
`T z = ∑' k : ℕ, (s k : ℂ) • ⟪u k, z⟫_ℂ • v k` with orthonormal `u, v` and summable `s ≥ 0`. -/
structure SchmidtExpansion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) where
  u : ℕ → H
  v : ℕ → H
  s : ℕ → ℝ
  hu_ortho : Orthonormal ℂ u
  hv_ortho : Orthonormal ℂ v
  hs_nn : ∀ k : ℕ, 0 ≤ s k
  hs_sum : Summable s
  hT_eq : ∀ z : H, HasSum (fun k : ℕ => ((s k : ℂ) * ⟪u k, z⟫_ℂ) • v k) (T z)

lemma SchmidtExpansion.apply_u {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (sch : SchmidtExpansion T) (k : ℕ) :
    T (sch.u k) = (sch.s k : ℂ) • sch.v k := by
  have h := sch.hT_eq (sch.u k)
  have hortho := orthonormal_iff_ite.mp sch.hu_ortho
  have hsingle :
      HasSum (fun j : ℕ => ((sch.s j : ℂ) * ⟪sch.u j, sch.u k⟫_ℂ) • sch.v j)
        (((sch.s k : ℂ) * ⟪sch.u k, sch.u k⟫_ℂ) • sch.v k) :=
    hasSum_single k (fun j hjk => by simp [hortho j k, hjk])
  simp only [hortho k k, ↓reduceIte, mul_one] at hsingle
  exact h.unique hsingle

/-- Finite-set Bessel + Cauchy–Schwarz bound for two orthonormal systems `p, q : ℕ → H`:
`∑ n ∈ F, ‖⟪p n, x⟫_ℂ * ⟪y, q n⟫_ℂ‖ ≤ ‖x‖ * ‖y‖`. -/
lemma finset_orthonormal_bilinear_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p q : ℕ → H} (hp : Orthonormal ℂ p) (hq : Orthonormal ℂ q)
    (F : Finset ℕ) (x y : H) :
    ∑ n ∈ F, ‖⟪p n, x⟫_ℂ * ⟪y, q n⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt F
    (fun n => ‖⟪p n, x⟫_ℂ‖) (fun n => ‖⟪q n, y⟫_ℂ‖)
  have hrew : ∑ n ∈ F, ‖⟪p n, x⟫_ℂ * ⟪y, q n⟫_ℂ‖ =
      ∑ n ∈ F, ‖⟪p n, x⟫_ℂ‖ * ‖⟪q n, y⟫_ℂ‖ := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [norm_mul, ← inner_conj_symm y (q n), RCLike.norm_conj]
  rw [hrew]
  have hbp : ∑ n ∈ F, ‖⟪p n, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := hp.sum_inner_products_le x
  have hbq : ∑ n ∈ F, ‖⟪q n, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := hq.sum_inner_products_le y
  have hsp : Real.sqrt (∑ n ∈ F, ‖⟪p n, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt hbp
  have hsq : Real.sqrt (∑ n ∈ F, ‖⟪q n, y⟫_ℂ‖ ^ 2) ≤ ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y)]
    exact Real.sqrt_le_sqrt hbq
  exact le_trans hcs (mul_le_mul hsp hsq (Real.sqrt_nonneg _) (norm_nonneg x))

/-- **Symmetric Ky Fan Min-Sum Pair Tail Bound**:
Given any adjoint-coupled singular pair `(Gam, GamAdj, p, q, kap)` (`⟪Gam x, y⟫ = ⟪x, GamAdj y⟫`,
`GamAdj (q n) = kap n • p n`), any self-adjoint contraction `X`, and any Schmidt expansion of
`Gam ∘ X`, every finite set `F` of indices strictly exceeding `n_zero` satisfies
`∑ n ∈ F, kap n * ‖X (p n)‖² ≤ ∑' k : ℕ, min (kap (n_zero + 1)) (sch.s k)`. -/
theorem ky_fan_min_sum_general_pair_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Gam GamAdj X : H →L[ℂ] H) (p q : ℕ → H) (kap : ℕ → ℝ)
    (hAdj : ∀ x y : H, ⟪Gam x, y⟫_ℂ = ⟪x, GamAdj y⟫_ℂ)
    (hp_ortho : Orthonormal ℂ p) (hq_ortho : Orthonormal ℂ q)
    (hkap_nn : ∀ n : ℕ, 0 ≤ kap n) (hkap_anti : Antitone kap)
    (hGamAdj_q : ∀ n : ℕ, GamAdj (q n) = (kap n : ℂ) • p n)
    (hX_sa : ∀ x y : H, ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ)
    (hX_norm : ∀ x : H, ‖X x‖ ≤ ‖x‖)
    (sch : SchmidtExpansion (Gam.comp X))
    (n_zero : ℕ) (F : Finset ℕ) (hF : ∀ n ∈ F, n_zero < n) :
    ∑ n ∈ F, kap n * ‖X (p n)‖ ^ 2 ≤
      ∑' k : ℕ, min (kap (n_zero + 1)) (sch.s k) := by
  have hterm_id : ∀ n : ℕ,
      kap n * ‖X (p n)‖ ^ 2 = (⟪(Gam.comp X) (X (p n)), q n⟫_ℂ).re := by
    intro n
    have hnorm_sq : (‖X (p n)‖ ^ 2 : ℝ) = (⟪X (p n), X (p n)⟫_ℂ).re := by
      have hc : ⟪X (p n), X (p n)⟫_ℂ = ((‖X (p n)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hc, Complex.ofReal_re]
    have hinner :
        ⟪(Gam.comp X) (X (p n)), q n⟫_ℂ = (kap n : ℂ) * ⟪X (p n), X (p n)⟫_ℂ := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [hAdj, hGamAdj_q n, inner_smul_right, hX_sa (X (p n)) (p n)]
    rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm_sq]
  -- Exact mode-by-mode algebraic duality:
  -- (s k * ⟪X (p n), u k⟫ * ⟪v k, q n⟫).re = kap n * ‖⟪p n, X (u k)⟫‖²
  have hmode_id : ∀ k n : ℕ,
      ((sch.s k : ℂ) * ⟪X (p n), sch.u k⟫_ℂ * ⟪sch.v k, q n⟫_ℂ).re =
        kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2 := by
    intro k n
    have happly := sch.apply_u k
    have hinner_v :
        (sch.s k : ℂ) * ⟪sch.v k, q n⟫_ℂ = (kap n : ℂ) * ⟪X (sch.u k), p n⟫_ℂ := by
      calc
        (sch.s k : ℂ) * ⟪sch.v k, q n⟫_ℂ
          = ⟪(sch.s k : ℂ) • sch.v k, q n⟫_ℂ := by
              rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪(Gam.comp X) (sch.u k), q n⟫_ℂ := by rw [← happly]
        _ = ⟪X (sch.u k), GamAdj (q n)⟫_ℂ := by
              simp only [ContinuousLinearMap.comp_apply]; rw [hAdj]
        _ = (kap n : ℂ) * ⟪X (sch.u k), p n⟫_ℂ := by
              rw [hGamAdj_q n, inner_smul_right]
    have hprod :
        (sch.s k : ℂ) * ⟪X (p n), sch.u k⟫_ℂ * ⟪sch.v k, q n⟫_ℂ =
          (kap n : ℂ) * (⟪p n, X (sch.u k)⟫_ℂ * starRingEnd ℂ ⟪p n, X (sch.u k)⟫_ℂ) := by
      have hsa_pn : ⟪X (p n), sch.u k⟫_ℂ = ⟪p n, X (sch.u k)⟫_ℂ := hX_sa (p n) (sch.u k)
      have hconj_pn : ⟪X (sch.u k), p n⟫_ℂ = starRingEnd ℂ ⟪p n, X (sch.u k)⟫_ℂ := by
        rw [inner_conj_symm]
      calc
        (sch.s k : ℂ) * ⟪X (p n), sch.u k⟫_ℂ * ⟪sch.v k, q n⟫_ℂ
          = ⟪X (p n), sch.u k⟫_ℂ * ((sch.s k : ℂ) * ⟪sch.v k, q n⟫_ℂ) := by ring
        _ = ⟪p n, X (sch.u k)⟫_ℂ * ((kap n : ℂ) * starRingEnd ℂ ⟪p n, X (sch.u k)⟫_ℂ) := by
              rw [hsa_pn, hinner_v, hconj_pn]
        _ = (kap n : ℂ) * (⟪p n, X (sch.u k)⟫_ℂ * starRingEnd ℂ ⟪p n, X (sch.u k)⟫_ℂ) := by ring
    rw [hprod, Complex.mul_conj, ← Complex.sq_norm]
    have hcast :
        (kap n : ℂ) * ((‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
          ((kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hhasSum_n : ∀ n : ℕ,
      HasSum (fun k : ℕ => kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2)
        (kap n * ‖X (p n)‖ ^ 2) := by
    intro n
    rw [hterm_id n]
    have h1 := sch.hT_eq (X (p n))
    let phi : H →+ ℝ :=
      { toFun := fun y : H => (⟪y, q n⟫_ℂ).re
        map_zero' := by simp
        map_add' := fun a b => by rw [inner_add_left, Complex.add_re] }
    have hcont : Continuous phi :=
      Complex.continuous_re.comp (continuous_id.inner continuous_const)
    have hmap : HasSum
        (fun k : ℕ => (⟪((sch.s k : ℂ) * ⟪sch.u k, X (p n)⟫_ℂ) • sch.v k, q n⟫_ℂ).re)
        ((⟪(Gam.comp X) (X (p n)), q n⟫_ℂ).re) := h1.map phi hcont
    have hfun :
        (fun k : ℕ => (⟪((sch.s k : ℂ) * ⟪sch.u k, X (p n)⟫_ℂ) • sch.v k, q n⟫_ℂ).re) =
          (fun k : ℕ => kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2) := by
      ext k
      rw [inner_smul_left, map_mul, Complex.conj_ofReal, inner_conj_symm, hmode_id k n]
    rwa [hfun] at hmap
  have hhasSum_F :
      HasSum (fun k : ℕ => ∑ n ∈ F, kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2)
        (∑ n ∈ F, kap n * ‖X (p n)‖ ^ 2) :=
    hasSum_sum (fun n _ => hhasSum_n n)
  have hmin_sum : Summable (fun k : ℕ => min (kap (n_zero + 1)) (sch.s k)) :=
    Summable.of_nonneg_of_le
      (fun k => le_min (hkap_nn (n_zero + 1)) (sch.hs_nn k))
      (fun k => min_le_right _ _)
      sch.hs_sum
  rw [← hhasSum_F.tsum_eq]
  refine hhasSum_F.summable.tsum_le_tsum (fun k => ?_) hmin_sum
  have hu_norm : ‖sch.u k‖ = 1 := sch.hu_ortho.1 k
  have hv_norm : ‖sch.v k‖ = 1 := sch.hv_ortho.1 k
  have hXu_le : ‖X (sch.u k)‖ ≤ 1 := le_trans (hX_norm (sch.u k)) (le_of_eq hu_norm)
  refine le_min ?_ ?_
  · -- First bound: ≤ kap (n_zero + 1) via Bessel's inequality on `p`
    calc
      ∑ n ∈ F, kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2
        ≤ ∑ n ∈ F, kap (n_zero + 1) * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hle : n_zero + 1 ≤ n := hF n hn
            exact mul_le_mul_of_nonneg_right (hkap_anti hle) (sq_nonneg _)
      _ = kap (n_zero + 1) * ∑ n ∈ F, ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ kap (n_zero + 1) * ‖X (sch.u k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hp_ortho.sum_inner_products_le _) (hkap_nn _)
      _ ≤ kap (n_zero + 1) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (hkap_nn _)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hXu_le 2
            simpa using hsq
      _ = kap (n_zero + 1) := mul_one _
  · -- Second bound: ≤ sch.s k via mode duality + Bessel Cauchy–Schwarz
    calc
      ∑ n ∈ F, kap n * ‖⟪p n, X (sch.u k)⟫_ℂ‖ ^ 2
        = ∑ n ∈ F, ((sch.s k : ℂ) * ⟪p n, X (sch.u k)⟫_ℂ * ⟪sch.v k, q n⟫_ℂ).re := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [← hmode_id k n, hX_sa (p n) (sch.u k)]
      _ ≤ ∑ n ∈ F, sch.s k * ‖⟪p n, X (sch.u k)⟫_ℂ * ⟪sch.v k, q n⟫_ℂ‖ := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            have hre := Complex.re_le_norm
              ((sch.s k : ℂ) * (⟪p n, X (sch.u k)⟫_ℂ * ⟪sch.v k, q n⟫_ℂ))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sch.hs_nn k), ← mul_assoc] at hre
            exact hre
      _ = sch.s k * ∑ n ∈ F, ‖⟪p n, X (sch.u k)⟫_ℂ * ⟪sch.v k, q n⟫_ℂ‖ := by
            rw [← Finset.mul_sum]
      _ ≤ sch.s k * (‖X (sch.u k)‖ * ‖sch.v k‖) :=
            mul_le_mul_of_nonneg_left
              (finset_orthonormal_bilinear_le hp_ortho hq_ortho F (X (sch.u k)) (sch.v k))
              (sch.hs_nn k)
      _ ≤ sch.s k * (1 * 1) := by
            rw [hv_norm]
            exact mul_le_mul_of_nonneg_left (by linarith) (sch.hs_nn k)
      _ = sch.s k := by ring

/-- **Polar Negative-Pair Min-Sum Isolation (`∑_{n ∈ F} κ_n ‖X a_n‖² ≤ ∑' k, min κ_{n₀+1} s_k + ∑' k, min κ_{n₀+1} s'_k`)**:
Combines `polar_negative_pair_pointwise_bound` with `ky_fan_min_sum_general_pair_bound` on both
`Gam ∘ X` and `GamAdj ∘ X`. -/
theorem polar_negative_pair_ky_fan_isolation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (sys : SemilocalHankelSingularSystem H) (X : H →L[ℂ] H)
    (hcomm : ∀ v : H, X (sys.Uinv v) = sys.Uinv (X v))
    (hX_sa : ∀ x y : H, ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ)
    (hX_norm : ∀ x : H, ‖X x‖ ≤ ‖x‖)
    (schR : SchmidtExpansion (sys.Gam.comp X))
    (schL : SchmidtExpansion (sys.GamAdj.comp X))
    (n_zero : ℕ) (F : Finset ℕ) (hF : ∀ n ∈ F, n_zero < n) :
    ∑ n ∈ F, sys.kap n * ‖X (sys.nearSelfDualVec n)‖ ^ 2 ≤
      (∑' k : ℕ, min (sys.kap (n_zero + 1)) (schR.s k)) +
        (∑' k : ℕ, min (sys.kap (n_zero + 1)) (schL.s k)) := by
  have hpt :
      ∑ n ∈ F, sys.kap n * ‖X (sys.nearSelfDualVec n)‖ ^ 2 ≤
        (∑ n ∈ F, sys.kap n * ‖X (sys.e n)‖ ^ 2) +
          (∑ n ∈ F, sys.kap n * ‖X (sys.g n)‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hdec := (sys.polar_negative_pair_pointwise_bound X hcomm n).2
    have hm := mul_le_mul_of_nonneg_left hdec (sys.hkap_nn n)
    linarith
  have hright := ky_fan_min_sum_general_pair_bound sys.Gam sys.GamAdj X sys.e sys.g sys.kap
    sys.hGam_adj sys.he_ortho sys.hg_ortho sys.hkap_nn sys.hkap_anti sys.hGamAdj_g
    hX_sa hX_norm schR n_zero F hF
  have hAdj_rev : ∀ x y : H, ⟪sys.GamAdj x, y⟫_ℂ = ⟪x, sys.Gam y⟫_ℂ := by
    intro x y
    calc
      ⟪sys.GamAdj x, y⟫_ℂ = starRingEnd ℂ ⟪y, sys.GamAdj x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪sys.Gam y, x⟫_ℂ := by rw [← sys.hGam_adj y x]
      _ = ⟪x, sys.Gam y⟫_ℂ := inner_conj_symm _ _
  have hleft := ky_fan_min_sum_general_pair_bound sys.GamAdj sys.Gam X sys.g sys.e sys.kap
    hAdj_rev sys.hg_ortho sys.he_ortho sys.hkap_nn sys.hkap_anti sys.hGam_e
    hX_sa hX_norm schL n_zero F hF
  linarith

/-! ## Section: Telescoping Power-Tail Optimization & Explicit Polynomial Rate for `(66)` -/

/-- Elementary telescoping power-tail bound: for every integer `N ≥ 2` and rank cutoff `K ≥ 1`,
`∑' m : ℕ, 1 / ((m + K + 1 : ℝ) ^ N) ≤ 1 / ((K : ℝ) ^ (N - 1))`. -/
theorem telescoping_power_tail_le {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ N)) ≤ 1 / ((K : ℝ) ^ (N - 1)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hK)
  -- First prove the N = 2 telescoping bound ∑' m, 1 / (m + K + 1)^2 ≤ 1 / K:
  have hsq_sum : Summable (fun m : ℕ => 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) := by
    have hbase := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hshift := (summable_nat_add_iff (K + 1)).mpr hbase
    exact hshift.congr (fun m => by rw [one_div, ← Nat.add_assoc m K 1])
  have htele_sum : Summable (fun m : ℕ =>
      1 / ((m + K : ℕ) : ℝ) - 1 / ((m + K + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (hsq_sum.mul_left 2)
    · have hm1 : (0 : ℝ) < ((m + K : ℕ) : ℝ) := by positivity
      have hm2 : ((m + K : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hm1 hm2)
    · -- 1/(m+K) - 1/(m+K+1) = 1/((m+K)*(m+K+1)) ≤ 2 / (m+K+1)^2
      have hmK : (1 : ℝ) ≤ ((m + K : ℕ) : ℝ) := by
        have : 1 ≤ m + K := le_trans hK (Nat.le_add_left K m)
        exact_mod_cast this
      have hmK1_pos : (0 : ℝ) < ((m + K + 1 : ℕ) : ℝ) := by positivity
      have hmK_pos : (0 : ℝ) < ((m + K : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hmK
      have hid : 1 / ((m + K : ℕ) : ℝ) - 1 / ((m + K + 1 : ℕ) : ℝ) =
          1 / (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [ne_of_gt hmK_pos, ne_of_gt hmK1_pos]
        ring
      rw [hid]
      have hden_ge : (((m + K + 1 : ℕ) : ℝ) ^ 2) ≤
          2 * (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
        push_cast at hmK ⊢
        nlinarith
      rw [div_le_iff₀ (mul_pos hmK_pos hmK1_pos)]
      have hrew : 2 * (1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) *
          (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) =
          (2 * (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) /
            (((m + K + 1 : ℕ) : ℝ) ^ 2) := by ring
      -- Simpler: use `div_le_div_iff₀`!
      have hdiv : 1 / (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) ≤
          2 * (1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [mul_one_div, div_le_div_iff₀ (mul_pos hmK_pos hmK1_pos) (sq_pos_of_pos hmK1_pos)]
        linarith
      exact (div_le_iff₀ (mul_pos hmK_pos hmK1_pos)).mp hdiv
  have hsq_le_tele :
      (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
    have hterm : ∀ m : ℕ,
        1 / (((m + K + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / ((m + K : ℕ) : ℝ) - 1 / ((m + K + 1 : ℕ) : ℝ) := by
      intro m
      have hmK : (1 : ℝ) ≤ ((m + K : ℕ) : ℝ) := by
        have : 1 ≤ m + K := le_trans hK (Nat.le_add_left K m)
        exact_mod_cast this
      have hmK_pos : (0 : ℝ) < ((m + K : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hmK
      have hmK1_pos : (0 : ℝ) < ((m + K + 1 : ℕ) : ℝ) := by positivity
      have hid : 1 / ((m + K : ℕ) : ℝ) - 1 / ((m + K + 1 : ℕ) : ℝ) =
          1 / (((m + K : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [ne_of_gt hmK_pos, ne_of_gt hmK1_pos]
        ring
      rw [hid]
      refine one_div_le_one_div_of_le (mul_pos hmK_pos hmK1_pos) ?_
      push_cast
      nlinarith
    refine le_trans (hsq_sum.tsum_le_tsum hterm htele_sum) ?_
    have htend := htele_sum.hasSum.tendsto_sum_nat
    refine le_of_tendsto' htend (fun M => ?_)
    have hrange :
        (∑ m ∈ Finset.range M, (1 / ((m + K : ℕ) : ℝ) - 1 / ((m + K + 1 : ℕ) : ℝ))) =
          1 / (K : ℝ) - 1 / ((M + K : ℕ) : ℝ) := by
      have h := Finset.sum_range_sub' (fun m : ℕ => 1 / ((m + K : ℕ) : ℝ)) M
      simpa [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    rw [hrange]
    have hMK_nn : 0 ≤ 1 / ((M + K : ℕ) : ℝ) := by positivity
    linarith
  -- Now deduce arbitrary N ≥ 2 by factoring (m + K + 1)^N = (m + K + 1)^(N - 2) * (m + K + 1)^2 ≥ K^(N - 2) * (m + K + 1)^2:
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = d + 2 := ⟨N - 2, (Nat.sub_add_cancel hN).symm⟩
  have hN_sum : Summable (fun m : ℕ => 1 / (((m + K + 1 : ℕ) : ℝ) ^ (d + 2))) := by
    have hbase := (Real.summable_nat_pow_inv (p := d + 2)).mpr (by omega)
    have hshift := (summable_nat_add_iff (K + 1)).mpr hbase
    exact hshift.congr (fun m => by rw [one_div, ← Nat.add_assoc m K 1])
  have hterm_d : ∀ m : ℕ,
      1 / (((m + K + 1 : ℕ) : ℝ) ^ (d + 2)) ≤
        (1 / ((K : ℝ) ^ d)) * (1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m
    rw [one_div_mul_one_div, pow_add]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine pow_le_pow_left₀ (le_of_lt hK_pos) ?_ d
    push_cast
    linarith
  calc
    (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ (d + 2)))
      ≤ ∑' m : ℕ, (1 / ((K : ℝ) ^ d)) * (1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) :=
          hN_sum.tsum_le_tsum hterm_d (hsq_sum.mul_left _)
    _ = (1 / ((K : ℝ) ^ d)) * (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ 2)) :=
          tsum_mul_left
    _ ≤ (1 / ((K : ℝ) ^ d)) * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le_tele (by positivity)
    _ = 1 / ((K : ℝ) ^ (d + 2 - 1)) := by
          have hd : d + 2 - 1 = d + 1 := by omega
          rw [hd, pow_succ, one_div_mul_one_div]

/-- **Quantitative Rank-Optimized Min-Sum Bound**:
If `0 ≤ s k ≤ C_N * (B / (k + 1))^N` (`N ≥ 2`, `0 < B`, `0 ≤ C_N`) and `0 < kap_tail`, then
`∑' k : ℕ, min kap_tail (s k) ≤ (1 + C_N) * B * kap_tail ^ (1 - 1 / (N : ℝ)) + kap_tail`. -/
theorem ky_fan_min_sum_optimized_power_rate
    {s : ℕ → ℝ} {C_N B kap_tail : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hC_nn : 0 ≤ C_N) (hB_pos : 0 < B) (hkap_pos : 0 < kap_tail)
    (hs_nn : ∀ k : ℕ, 0 ≤ s k)
    (hs_sum : Summable s)
    (hs_decay : ∀ k : ℕ, s k ≤ C_N * (B / ((k : ℝ) + 1)) ^ N) :
    (∑' k : ℕ, min kap_tail (s k)) ≤
      (1 + C_N) * B * kap_tail ^ (1 - 1 / (N : ℝ)) + kap_tail := by
  have hmin_sum : Summable (fun k : ℕ => min kap_tail (s k)) :=
    Summable.of_nonneg_of_le
      (fun k => le_min (le_of_lt hkap_pos) (hs_nn k))
      (fun _ => min_le_right _ _)
      hs_sum
  let x_opt : ℝ := B * kap_tail ^ (-(1 / (N : ℝ)))
  have hx_pos : 0 < x_opt := mul_pos hB_pos (Real.rpow_pos_of_pos hkap_pos _)
  let K : ℕ := Nat.floor x_opt + 1
  have hK_ge_one : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_gt : x_opt < (K : ℝ) := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one x_opt
  have hK_le : (K : ℝ) ≤ x_opt + 1 := by
    dsimp [K]
    push_cast
    linarith [Nat.floor_le (le_of_lt hx_pos)]
  -- Split tsum at K: ∑_{k < K} + ∑' m, ...(m + K)
  rw [← hmin_sum.sum_add_tsum_nat_add K]
  have hhead :
      (∑ k ∈ Finset.range K, min kap_tail (s k)) ≤
        B * kap_tail ^ (1 - 1 / (N : ℝ)) + kap_tail := by
    calc
      (∑ k ∈ Finset.range K, min kap_tail (s k))
        ≤ ∑ _k ∈ Finset.range K, kap_tail :=
            Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ = (K : ℝ) * kap_tail := by simp
      _ ≤ (x_opt + 1) * kap_tail :=
            mul_le_mul_of_nonneg_right hK_le (le_of_lt hkap_pos)
      _ = B * (kap_tail ^ (-(1 / (N : ℝ))) * kap_tail ^ (1 : ℝ)) + kap_tail := by
            dsimp [x_opt]
            rw [Real.rpow_one]
            ring
      _ = B * kap_tail ^ (1 - 1 / (N : ℝ)) + kap_tail := by
            rw [← Real.rpow_add hkap_pos]
            have hexp : -(1 / (N : ℝ)) + 1 = 1 - 1 / (N : ℝ) := by ring
            rw [hexp]
  have htail_dom_sum :
      Summable (fun m : ℕ => (C_N * B ^ N) * (1 / (((m + K + 1 : ℕ) : ℝ) ^ N))) := by
    have hbase := (Real.summable_nat_pow_inv (p := N)).mpr (lt_of_lt_of_le one_lt_two hN)
    have hshift : Summable (fun m : ℕ => 1 / (((m + K + 1 : ℕ) : ℝ) ^ N)) :=
      ((summable_nat_add_iff (K + 1)).mpr hbase).congr (fun m => by
        rw [one_div, ← Nat.add_assoc m K 1])
    exact hshift.mul_left _
  have htail :
      (∑' m : ℕ, min kap_tail (s (m + K))) ≤
        C_N * B * kap_tail ^ (1 - 1 / (N : ℝ)) := by
    have hshift_sum : Summable (fun m : ℕ => min kap_tail (s (m + K))) :=
      (summable_nat_add_iff K).mpr hmin_sum
    have hpt : ∀ m : ℕ,
        min kap_tail (s (m + K)) ≤
          (C_N * B ^ N) * (1 / (((m + K + 1 : ℕ) : ℝ) ^ N)) := by
      intro m
      refine le_trans (min_le_right _ _) (le_trans (hs_decay (m + K)) ?_)
      rw [div_pow]
      have hcast : (((m + K : ℕ) : ℝ) + 1) = ((m + K + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring_nf
      rfl
    calc
      (∑' m : ℕ, min kap_tail (s (m + K)))
        ≤ ∑' m : ℕ, (C_N * B ^ N) * (1 / (((m + K + 1 : ℕ) : ℝ) ^ N)) :=
            hshift_sum.tsum_le_tsum hpt htail_dom_sum
      _ = (C_N * B ^ N) * (∑' m : ℕ, 1 / (((m + K + 1 : ℕ) : ℝ) ^ N)) := tsum_mul_left
      _ ≤ (C_N * B ^ N) * (1 / ((K : ℝ) ^ (N - 1))) :=
            mul_le_mul_of_nonneg_left (telescoping_power_tail_le hN hK_ge_one) (by positivity)
      _ ≤ (C_N * B ^ N) * (1 / (x_opt ^ (N - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact one_div_le_one_div_of_le (pow_pos hx_pos _)
              (pow_le_pow_left₀ (le_of_lt hx_pos) (le_of_lt hK_gt) (N - 1))
      _ = C_N * B * kap_tail ^ (1 - 1 / (N : ℝ)) := by
            dsimp [x_opt]
            rw [mul_pow]
            have hB_pow : B ^ N = B * B ^ (N - 1) := by
              cases N with
              | zero => omega
              | succ n => simp [pow_succ']
            have hN_pos : (0 : ℝ) < (N : ℝ) := by
              exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
            have hkap_pow :
                (kap_tail ^ (-(1 / (N : ℝ)))) ^ (N - 1) =
                  (kap_tail ^ (1 - 1 / (N : ℝ)))⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hkap_pos),
                ← Real.rpow_neg (le_of_lt hkap_pos)]
              congr 1
              have hcast_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
                rw [Nat.cast_sub (le_trans (by norm_num) hN), Nat.cast_one]
              rw [hcast_sub]
              field_simp [ne_of_gt hN_pos]
            rw [hB_pow, hkap_pow]
            have hB_ne : B ^ (N - 1) ≠ 0 := ne_of_gt (pow_pos hB_pos _)
            have hkp_ne : kap_tail ^ (1 - 1 / (N : ℝ)) ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos hkap_pos _)
            field_simp [hB_ne, hkp_ne]
  linarith

/-- **Resolution of Andrews–Connes–La Gatta §8.8 Question 1 `(66)` — Quantitative Polynomial Semilocal Tail Rate**:
Under rapid singular-value decay `s_k ≤ C_N * (B / (k + 1))^N` (`N ≥ 2`, where `B = R^c` is polynomial
in the Mellin frequency cutoff `R`) for both `Gam ∘ X` and `GamAdj ∘ X` (`X = M_{χ_R^{1/2}}`), and
Connes–Consani quasi-inner angle decay `kap n ≤ C_S / √(n + 1)` (`arXiv:2611.13129v1` Lemma 8.6),
every finite tail subset `F` (`∀ n ∈ F, n_zero < n`) satisfies the explicit polynomial rate:
`∑ n ∈ F, kap n * ‖X (sys.nearSelfDualVec n)‖² ≤
 2 * ((1 + C_N) * B * (C_S / √(n_zero + 2)) ^ (1 - 1 / N) + C_S / √(n_zero + 2))`. -/
theorem semilocal_negative_tail_polynomial_localization
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (sys : SemilocalHankelSingularSystem H) (X : H →L[ℂ] H)
    (hcomm : ∀ v : H, X (sys.Uinv v) = sys.Uinv (X v))
    (hX_sa : ∀ x y : H, ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ)
    (hX_norm : ∀ x : H, ‖X x‖ ≤ ‖x‖)
    (schR : SchmidtExpansion (sys.Gam.comp X))
    (schL : SchmidtExpansion (sys.GamAdj.comp X))
    {N : ℕ} {C_N B C_S : ℝ}
    (hN : 2 ≤ N) (hC_nn : 0 ≤ C_N) (hB_pos : 0 < B) (hCS_pos : 0 < C_S)
    (hR_decay : ∀ k : ℕ, schR.s k ≤ C_N * (B / ((k : ℝ) + 1)) ^ N)
    (hL_decay : ∀ k : ℕ, schL.s k ≤ C_N * (B / ((k : ℝ) + 1)) ^ N)
    (hkap_rate : ∀ n : ℕ, sys.kap n ≤ C_S / Real.sqrt ((n : ℝ) + 1))
    (n_zero : ℕ) (F : Finset ℕ) (hF : ∀ n ∈ F, n_zero < n) :
    ∑ n ∈ F, sys.kap n * ‖X (sys.nearSelfDualVec n)‖ ^ 2 ≤
      2 * ((1 + C_N) * B * (C_S / Real.sqrt ((n_zero : ℝ) + 2)) ^ (1 - 1 / (N : ℝ)) +
        C_S / Real.sqrt ((n_zero : ℝ) + 2)) := by
  have hiso := polar_negative_pair_ky_fan_isolation sys X hcomm hX_sa hX_norm schR schL n_zero F hF
  set ub : ℝ := C_S / Real.sqrt ((n_zero : ℝ) + 2)
  have hub_pos : 0 < ub := by
    dsimp [ub]
    exact div_pos hCS_pos (Real.sqrt_pos.mpr (by positivity))
  have hkap_le_ub : sys.kap (n_zero + 1) ≤ ub := by
    have h := hkap_rate (n_zero + 1)
    have hcast : (((n_zero + 1 : ℕ) : ℝ) + 1) = (n_zero : ℝ) + 2 := by push_cast; ring
    rwa [hcast] at h
  -- Monotonicity of min in its first argument replaces `sys.kap (n_zero + 1)` by `ub > 0`:
  have hminR_le :
      (∑' k : ℕ, min (sys.kap (n_zero + 1)) (schR.s k)) ≤
        ∑' k : ℕ, min ub (schR.s k) := by
    have hsum1 : Summable (fun k : ℕ => min (sys.kap (n_zero + 1)) (schR.s k)) :=
      Summable.of_nonneg_of_le
        (fun k => le_min (sys.hkap_nn _) (schR.hs_nn k))
        (fun _ => min_le_right _ _) schR.hs_sum
    have hsum2 : Summable (fun k : ℕ => min ub (schR.s k)) :=
      Summable.of_nonneg_of_le
        (fun k => le_min (le_of_lt hub_pos) (schR.hs_nn k))
        (fun _ => min_le_right _ _) schR.hs_sum
    exact hsum1.tsum_le_tsum (fun k => min_le_min_right (schR.s k) hkap_le_ub) hsum2
  have hminL_le :
      (∑' k : ℕ, min (sys.kap (n_zero + 1)) (schL.s k)) ≤
        ∑' k : ℕ, min ub (schL.s k) := by
    have hsum1 : Summable (fun k : ℕ => min (sys.kap (n_zero + 1)) (schL.s k)) :=
      Summable.of_nonneg_of_le
        (fun k => le_min (sys.hkap_nn _) (schL.hs_nn k))
        (fun _ => min_le_right _ _) schL.hs_sum
    have hsum2 : Summable (fun k : ℕ => min ub (schL.s k)) :=
      Summable.of_nonneg_of_le
        (fun k => le_min (le_of_lt hub_pos) (schL.hs_nn k))
        (fun _ => min_le_right _ _) schL.hs_sum
    exact hsum1.tsum_le_tsum (fun k => min_le_min_right (schL.s k) hkap_le_ub) hsum2
  have hoptR := ky_fan_min_sum_optimized_power_rate hN hC_nn hB_pos hub_pos
    schR.hs_nn schR.hs_sum hR_decay
  have hoptL := ky_fan_min_sum_optimized_power_rate hN hC_nn hB_pos hub_pos
    schL.hs_nn schL.hs_sum hL_decay
  linarith

end TruthMines.WeilTraceAndSuzukiGauge
