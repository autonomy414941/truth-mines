import TruthMines.ShannonCapacityComputability.SpatialTensorBound
import TruthMines.ShannonCapacityComputability.LiteralMixedCondition

/-!
# Quantum Tensor-Product Collapse Under Meiburg's Literal Section 6.2 Mixed-Positivity Formulation

Resolves the behavior of quantum tensor-product models under the literal Section 6.2
mixed-positivity transition constraint `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`IsMeiburgLiteralForwardNPO`,
`IsMeiburgLiteralBackwardNPO`) of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, Section 6.2 line 346):

1. **Complex polarization on arbitrary bipartite spatial tensor products**:
   Whenever `U_L g = A_g ⊗ I` and `U_R g = I ⊗ B_g` satisfy `0 ≤ U_L g * star (U_R g) ≤ 1` and
   `S * U_L g = U_R g * S` (`S² = 1`), complex polarization on product states `u ⊗ v` forces a
   common unit phase `ω_g ∈ ℂ` (`‖ω_g‖ = 1`) and self-adjoint operators `P_g = star P_g`,
   `Q_g = star Q_g` such that `A_g = ω_g • P_g`, `B_g = ω_g • Q_g`, and
   `0 ≤ P_g ⊗ Q_g ≤ 1` (`‖P_g ⊗ Q_g‖ ≤ 1`). Consequently `star (U_{g,h}) = (conj(ω_g ω_h))² • U_{g,h}`,
   making Algorithm-1 backwards closure (`IsBackwardFinalClosed`) **equivalent** to Section 6.2
   forward closure (`IsForwardFinalClosed`) across all spatial tensor-product models.
2. **Exact infinite-dimensional spatial tensor-product collapse `= 1` on complete graphs
   (`meiburgLiteralForwardSpatialTensorValue_top_eq_one`,
   `meiburgLiteralBackwardSpatialTensorValue_top_eq_one`)**:
   Whereas the unmixed Section 6.4.1 / Appendix B partial-isometry formulation exhibits the
   infinite-dimensional spatial tensor-product gap `1 < √|V|` on complete graphs `K_V`, under the
   literal Section 6.2 mixed inequality `0 ≤ U_{g,0} U_{0,g}† ≤ 1` **every** unrestricted (even
   infinite-dimensional or non-separable) spatial tensor-product model on `ℓ²(α × β)` (`α, β : Type*`)
   over `(⊤ : SimpleGraph V)` (under **either** forward or backwards closure) satisfies `lam ≤ 1`,
   proving exact finite- vs. infinite-dimensional spatial tensor-product equality `= 1` on all
   complete graphs.
3. **Universal finite-dimensional quantum tensor-product collapse to classical `α(G)` on every
   nonempty finite simple graph (`meiburgLiteralForwardFiniteTensorValue_eq_indepNum`,
   `meiburgLiteralBackwardFiniteTensorValue_eq_indepNum`)**:
   Via a matrix-rank subspace filtration `F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_{d_A}` on `ℂ^{d_A} ⊗ ℂ^{d_B}`, for
   **every** nonempty finite simple graph `G : SimpleGraph V`, **every** `d_A, d_B : ℕ`, and
   **every** quantum operator assignment (`A_g, B_h, S, D, F`, without assuming `0`–`1` matrices,
   `B_g = A_g`, or canonical `D`), both forward- and backwards-closed literal Section 6.2
   finite-dimensional quantum tensor-product suprema equal `(G.indepNum : ℝ)` (`= α(G)`).

**Open scope**: Unrestricted infinite-dimensional spatial tensor-product values on non-complete
graphs (e.g. Kochen–Specker orthogonality graphs) and general non-tensor commuting-operator
values under the literal Section 6.2 mixed condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` remain open,
alongside Turing-computability of Shannon graph capacity `Θ(G)`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace RCLike TruthMines.ShannonCapacitySevenCycle
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Complex polarization and `0 ≤ T ≤ 1 → ‖T‖ ≤ 1` on complex Hilbert spaces -/

section HilbertPolarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eq_zero_of_forall_inner_self_eq_zero {T : E →L[ℂ] E}
    (h : ∀ u : E, ⟪u, T u⟫_ℂ = 0) : T = 0 := by
  have hbilin : ∀ u v : E, ⟪u, T v⟫_ℂ = 0 := by
    intro u v
    have h1 : ⟪u, T v⟫_ℂ + ⟪v, T u⟫_ℂ = 0 := by
      have hsum := h (u + v)
      simp only [map_add, inner_add_left, inner_add_right, h u, h v, zero_add, add_zero] at hsum
      linear_combination hsum
    have h2 : ⟪u, T v⟫_ℂ - ⟪v, T u⟫_ℂ = 0 := by
      have hisum := h (u + Complex.I • v)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_I, h u, h v, mul_zero, zero_add, add_zero] at hisum
      have h2' : Complex.I * (⟪u, T v⟫_ℂ - ⟪v, T u⟫_ℂ) = 0 := by linear_combination hisum
      exact (mul_eq_zero.mp h2').resolve_left Complex.I_ne_zero
    have htwice : (2 : ℂ) * ⟪u, T v⟫_ℂ = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp htwice).resolve_left two_ne_zero
  ext v
  rw [zero_apply]
  exact inner_self_eq_zero.mp (hbilin (T v) v)

theorem isSelfAdjoint_of_forall_inner_im_eq_zero {P : E →L[ℂ] E}
    (h : ∀ u : E, (⟪u, P u⟫_ℂ).im = 0) : star P = P := by
  have hzero : P - star P = 0 := by
    refine eq_zero_of_forall_inner_self_eq_zero fun u => ?_
    have hconj : ⟪P u, u⟫_ℂ = ⟪u, P u⟫_ℂ := by
      calc
        ⟪P u, u⟫_ℂ = starRingEnd ℂ ⟪u, P u⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) (P u) u).symm
        _ = ⟪u, P u⟫_ℂ := Complex.conj_eq_iff_im.mpr (h u)
    rw [sub_apply, inner_sub_right, star_eq_adjoint, adjoint_inner_right, hconj, sub_self]
  exact (sub_eq_zero.mp hzero).symm

theorem inner_self_im_eq_zero_of_selfAdjoint {T : E →L[ℂ] E} (hsa : star T = T) (u : E) :
    (⟪u, T u⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪u, T u⟫_ℂ = ⟪u, T u⟫_ℂ := by
    rw [inner_conj_symm]
    nth_rw 1 [← hsa]
    rw [star_eq_adjoint, adjoint_inner_left]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

theorem norm_le_one_of_nonneg_le_one {T : E →L[ℂ] E} (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    ‖T‖ ≤ 1 := by
  have hpos0 : T.IsPositive := by simpa [ContinuousLinearMap.le_def] using h0
  have hpos1 : ((1 : E →L[ℂ] E) - T).IsPositive := by rwa [← ContinuousLinearMap.le_def]
  have hsa : star T = T := hpos0.isSelfAdjoint
  have hre_bounds : ∀ z : E, 0 ≤ (⟪z, T z⟫_ℂ).re ∧ (⟪z, T z⟫_ℂ).re ≤ ‖z‖ ^ 2 := by
    intro z
    have hsym : ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ := by
      nth_rw 2 [← hsa]
      rw [star_eq_adjoint, adjoint_inner_right]
    have hlo : 0 ≤ (⟪z, T z⟫_ℂ).re := by
      have := hpos0.re_inner_nonneg_left z
      simpa [hsym] using this
    have hhi : (⟪z, T z⟫_ℂ).re ≤ ‖z‖ ^ 2 := by
      have hsub := hpos1.re_inner_nonneg_left z
      have h1z : ⟪((1 : E →L[ℂ] E) - T) z, z⟫_ℂ = ⟪z, z⟫_ℂ - ⟪z, T z⟫_ℂ := by
        rw [sub_apply, one_apply_eq_self, inner_sub_left, hsym]
      rw [h1z, map_sub, inner_self_eq_norm_sq] at hsub
      change 0 ≤ ‖z‖ ^ 2 - (⟪z, T z⟫_ℂ).re at hsub
      linarith
    exact ⟨hlo, hhi⟩
  have hunit : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪x, T y⟫_ℂ‖ ≤ 1 := by
    intro x y hx hy
    by_cases hxy0 : ⟪x, T y⟫_ℂ = 0
    · simp [hxy0]
    · let z₀ : ℂ := ⟪x, T y⟫_ℂ
      have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hxy0
      let ω : ℂ := starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)
      have hω_norm : ‖ω‖ = 1 := by
        dsimp only [ω]
        rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le,
            div_self hz₀_pos.ne']
      let y' : E := ω • y
      have hy'_norm : ‖y'‖ = 1 := by simp [y', norm_smul, hω_norm, hy]
      have hinner_y' : ⟪x, T y'⟫_ℂ = (‖z₀‖ : ℂ) := by
        dsimp only [y', ω]
        rw [map_smul, inner_smul_right]
        have hmul : starRingEnd ℂ z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, hmul]
        have hne : ((‖z₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
        push_cast
        field_simp [hne]
      have hinner_sym : ⟪y', T x⟫_ℂ = (‖z₀‖ : ℂ) := by
        have h1 : ⟪y', T x⟫_ℂ = starRingEnd ℂ ⟪x, T y'⟫_ℂ := by
          nth_rw 1 [← hsa]
          rw [star_eq_adjoint, adjoint_inner_right, inner_conj_symm]
        rw [h1, hinner_y', Complex.conj_ofReal]
      have hpol : 4 * ‖z₀‖ =
          (⟪x + y', T (x + y')⟫_ℂ).re - (⟪x - y', T (x - y')⟫_ℂ).re := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, hinner_y', hinner_sym, Complex.add_re, Complex.sub_re,
          Complex.ofReal_re]
        ring
      have hplus_le : (⟪x + y', T (x + y')⟫_ℂ).re ≤ 4 := by
        have h1 := (hre_bounds (x + y')).2
        have h2 : ‖x + y'‖ ≤ 2 := by
          calc
            ‖x + y'‖ ≤ ‖x‖ + ‖y'‖ := norm_add_le x y'
            _ = 2 := by rw [hx, hy'_norm]; norm_num
        have h3 : ‖x + y'‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      have hminus_nn : 0 ≤ (⟪x - y', T (x - y')⟫_ℂ).re := (hre_bounds (x - y')).1
      linarith
  refine opNorm_le_bound T zero_le_one fun y => ?_
  rw [one_mul]
  by_cases hy0 : y = 0
  · simp [hy0]
  · by_cases hTy0 : T y = 0
    · rw [hTy0, norm_zero]; exact norm_nonneg y
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hTy_pos : 0 < ‖T y‖ := norm_pos_iff.mpr hTy0
      let uy : E := (‖y‖⁻¹ : ℂ) • y
      let ux : E := (‖T y‖⁻¹ : ℂ) • (T y)
      have huy : ‖uy‖ = 1 := by
        simp [uy, norm_smul, hy_pos.ne']
      have hux : ‖ux‖ = 1 := by
        simp [ux, norm_smul, hTy_pos.ne']
      have hb := hunit ux uy hux huy
      have hval : ⟪ux, T uy⟫_ℂ = ((‖T y‖ / ‖y‖ : ℝ) : ℂ) := by
        dsimp only [ux, uy]
        rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp only [map_inv₀, Complex.conj_ofReal]
        have hy_c : ((‖y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
        have hTy_c : ((‖T y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTy_pos.ne'
        push_cast
        field_simp [hy_c, hTy_c]
        norm_cast
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hTy_pos.le hy_pos.le)] at hb
      exact (div_le_one hy_pos).mp hb

theorem polarize_positive_bilin
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {A : E₁ →L[ℂ] E₁} {B : E₂ →L[ℂ] E₂}
    (hzero_iff : A = 0 ↔ B = 0)
    (hpos : ∀ (u : E₁) (v : E₂),
      (⟪u, A u⟫_ℂ * starRingEnd ℂ ⟪v, B v⟫_ℂ).im = 0 ∧
        0 ≤ (⟪u, A u⟫_ℂ * starRingEnd ℂ ⟪v, B v⟫_ℂ).re) :
    ∃ (ω : ℂ) (P : E₁ →L[ℂ] E₁) (Q : E₂ →L[ℂ] E₂),
      ‖ω‖ = 1 ∧ star P = P ∧ star Q = Q ∧ A = ω • P ∧ B = ω • Q := by
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := hzero_iff.mp hA0
    exact ⟨1, 0, 0, norm_one, star_zero _, star_zero _, by simp [hA0], by simp [hB0]⟩
  · have hB0 : B ≠ 0 := fun h => hA0 (hzero_iff.mpr h)
    have hexA : ∃ u₀ : E₁, ⟪u₀, A u₀⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA0 (eq_zero_of_forall_inner_self_eq_zero hall)
    have hexB : ∃ v₀ : E₂, ⟪v₀, B v₀⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hB0 (eq_zero_of_forall_inner_self_eq_zero hall)
    rcases hexA with ⟨u₀, hu₀⟩
    rcases hexB with ⟨v₀, hv₀⟩
    let zA : ℂ := ⟪u₀, A u₀⟫_ℂ
    let zB : ℂ := ⟪v₀, B v₀⟫_ℂ
    have hzA_pos : 0 < ‖zA‖ := norm_pos_iff.mpr hu₀
    let ω : ℂ := zA / (‖zA‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      dsimp only [ω]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzA_pos.le, div_self hzA_pos.ne']
    have hω_mul : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
    let P : E₁ →L[ℂ] E₁ := (starRingEnd ℂ ω) • A
    let Q : E₂ →L[ℂ] E₂ := (starRingEnd ℂ ω) • B
    have hAP : A = ω • P := by
      dsimp only [P]; rw [smul_smul, hω_mul, one_smul]
    have hBQ : B = ω • Q := by
      dsimp only [Q]; rw [smul_smul, hω_mul, one_smul]
    have hzA_eq : zA = (‖zA‖ : ℂ) * ω := by
      dsimp only [ω]
      have hne : ((‖zA‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzA_pos.ne'
      field_simp [hne]
    have hQ_sa : star Q = Q := by
      refine isSelfAdjoint_of_forall_inner_im_eq_zero fun v => ?_
      have him := (hpos u₀ v).1
      have hid : ⟪u₀, A u₀⟫_ℂ * starRingEnd ℂ ⟪v, B v⟫_ℂ =
          (‖zA‖ : ℂ) * starRingEnd ℂ ⟪v, Q v⟫_ℂ := by
        change zA * starRingEnd ℂ ⟪v, B v⟫_ℂ = _
        dsimp only [Q]
        nth_rw 1 [hzA_eq]
        rw [smul_apply, inner_smul_right, map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
        ring
      rw [hid, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im,
          zero_mul, add_zero] at him
      have h1 : ‖zA‖ * (⟪v, Q v⟫_ℂ).im = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left hzA_pos.ne'
    have hQv₀_ne : ⟪v₀, Q v₀⟫_ℂ ≠ 0 := by
      dsimp only [Q]
      rw [smul_apply, inner_smul_right]
      refine mul_ne_zero ?_ hv₀
      intro hc
      have := congrArg norm hc
      rw [RCLike.norm_conj, hω_norm, norm_zero] at this
      exact one_ne_zero this
    have hQv₀_im : (⟪v₀, Q v₀⟫_ℂ).im = 0 := inner_self_im_eq_zero_of_selfAdjoint hQ_sa v₀
    let r₀ : ℝ := (⟪v₀, Q v₀⟫_ℂ).re
    have hQv₀_eq : ⟪v₀, Q v₀⟫_ℂ = (r₀ : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using hQv₀_im
    have hr₀_ne : r₀ ≠ 0 := by
      intro h0; apply hQv₀_ne; rw [hQv₀_eq, h0, Complex.ofReal_zero]
    have hP_sa : star P = P := by
      refine isSelfAdjoint_of_forall_inner_im_eq_zero fun u => ?_
      have him := (hpos u v₀).1
      have hzB_eq : zB = ω * (r₀ : ℂ) := by
        change ⟪v₀, B v₀⟫_ℂ = _
        rw [hBQ, smul_apply, inner_smul_right, hQv₀_eq]
      have hid : ⟪u, A u⟫_ℂ * starRingEnd ℂ ⟪v₀, B v₀⟫_ℂ = (r₀ : ℂ) * ⟪u, P u⟫_ℂ := by
        change ⟪u, A u⟫_ℂ * starRingEnd ℂ zB = _
        dsimp only [P]
        rw [hzB_eq, map_mul, Complex.conj_ofReal, smul_apply, inner_smul_right]
        ring
      rw [hid, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      exact (mul_eq_zero.mp him).resolve_left hr₀_ne
    exact ⟨ω, P, Q, hω_norm, hP_sa, hQ_sa, hAP, hBQ⟩

end HilbertPolarization

/-! ## Product states on `ℓ²(α × β)` and infinite-dimensional spatial tensor-product collapse -/

private lemma lmc_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma lmc_two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

/-- Product vector `(u ⊗ v)(a, b) = u a * v b` in `L2Seq (α × β)`. -/
def prodVecL2 {α β : Type*} (u : L2Seq α) (v : L2Seq β) : L2Seq (α × β) :=
  ⟨fun p => u p.1 * v p.2, by
    classical
    refine memℓp_gen' (C := (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal) fun s => ?_
    let s₁ : Finset α := s.image Prod.fst
    let s₂ : Finset β := s.image Prod.snd
    have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      ∑ p ∈ s, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ p ∈ s₁ ×ˢ s₂, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Real.rpow_nonneg (norm_nonneg _) _
      _ = ∑ a ∈ s₁, ∑ b ∈ s₂,
            (‖u a‖ ^ (2 : ℝ≥0∞).toReal) * (‖v b‖ ^ (2 : ℝ≥0∞).toReal) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      _ = (∑ a ∈ s₁, ‖u a‖ ^ (2 : ℝ≥0∞).toReal) *
            (∑ b ∈ s₂, ‖v b‖ ^ (2 : ℝ≥0∞).toReal) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (‖u‖ ^ (2 : ℝ≥0∞).toReal) * (‖v‖ ^ (2 : ℝ≥0∞).toReal) :=
            mul_le_mul (lp.sum_rpow_le_norm_rpow lmc_two_toReal_pos u s₁)
              (lp.sum_rpow_le_norm_rpow lmc_two_toReal_pos v s₂)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal :=
            (Real.mul_rpow (norm_nonneg u) (norm_nonneg v)).symm⟩

@[simp]
theorem prodVecL2_apply {α β : Type*} (u : L2Seq α) (v : L2Seq β) (a : α) (b : β) :
    prodVecL2 u v (a, b) = u a * v b := rfl

theorem kronLeftL2_prodVecL2 {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α)
    (u : L2Seq α) (v : L2Seq β) :
    kronLeftL2 A (prodVecL2 u v) = prodVecL2 (A u) v := by
  apply lp.ext; funext ⟨a, b⟩
  rw [kronLeftL2_apply, prodVecL2_apply]
  have hsl : sliceLeftL2 b (prodVecL2 u v) = (v b) • u := by
    apply lp.ext; funext a'
    rw [sliceLeftL2_apply, prodVecL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsl, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem kronRightL2_prodVecL2 {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β)
    (u : L2Seq α) (v : L2Seq β) :
    kronRightL2 B (prodVecL2 u v) = prodVecL2 u (B v) := by
  apply lp.ext; funext ⟨a, b⟩
  rw [kronRightL2_apply, prodVecL2_apply]
  have hsr : sliceRightL2 a (prodVecL2 u v) = (u a) • v := by
    apply lp.ext; funext b'
    rw [sliceRightL2_apply, prodVecL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

theorem inner_prodVecL2 {α β : Type*} (u₁ u₂ : L2Seq α) (v₁ v₂ : L2Seq β) :
    ⟪prodVecL2 u₁ v₁, prodVecL2 u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  let f : α × β → ℂ := fun p => ⟪(prodVecL2 u₁ v₁) p, (prodVecL2 u₂ v₂) p⟫_ℂ
  change (∑' p : α × β, f p) = (∑' a : α, ⟪u₁ a, u₂ a⟫_ℂ) * (∑' b : β, ⟪v₁ b, v₂ b⟫_ℂ)
  have hsum : Summable f := lp.summable_inner (prodVecL2 u₁ v₁) (prodVecL2 u₂ v₂)
  have hrow : ∀ a : α, Summable (fun b : β => f (a, b)) :=
    fun a => hsum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  rw [hsum.tsum_prod' hrow]
  have hfact : ∀ a : α, (∑' b : β, f (a, b)) =
      ⟪u₁ a, u₂ a⟫_ℂ * (∑' b : β, ⟪v₁ b, v₂ b⟫_ℂ) := by
    intro a
    have hterm : ∀ b : β, f (a, b) = ⟪u₁ a, u₂ a⟫_ℂ * ⟪v₁ b, v₂ b⟫_ℂ := by
      intro b
      dsimp only [f]
      simp only [prodVecL2_apply, RCLike.inner_apply, map_mul]
      ring
    simp_rw [hterm]
    exact tsum_mul_left
  simp_rw [hfact]
  exact tsum_mul_right

theorem kronLeftL2_star {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α) :
    star (kronLeftL2 (β := β) A) = kronLeftL2 (star A) := by
  symm
  change kronLeftL2 (star A) = adjoint (kronLeftL2 A)
  rw [eq_adjoint_iff]
  intro x y
  let fL : α × β → ℂ := fun p => ⟪(kronLeftL2 (star A) x) p, y p⟫_ℂ
  let fR : α × β → ℂ := fun p => ⟪x p, (kronLeftL2 A y) p⟫_ℂ
  change (∑' p : α × β, fL p) = ∑' p : α × β, fR p
  have hsumL : Summable fL := lp.summable_inner (kronLeftL2 (star A) x) y
  have hsumR : Summable fR := lp.summable_inner x (kronLeftL2 A y)
  have hswapL : Summable (fL ∘ Prod.swap) :=
    (Equiv.prodComm β α).summable_iff.mpr hsumL
  have hswapR : Summable (fR ∘ Prod.swap) :=
    (Equiv.prodComm β α).summable_iff.mpr hsumR
  have hcolL : ∀ b : β, Summable (fun a : α => fL (a, b)) :=
    fun b => hsumL.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hcolR : ∀ b : β, Summable (fun a : α => fR (a, b)) :=
    fun b => hsumR.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  calc
    (∑' p : α × β, fL p)
        = ∑' q : β × α, (fL ∘ Prod.swap) q := (Equiv.tsum_eq (Equiv.prodComm β α) fL).symm
    _ = ∑' b : β, ∑' a : α, fL (a, b) := hswapL.tsum_prod' hcolL
    _ = ∑' b : β, ∑' a : α, fR (a, b) := by
          refine tsum_congr fun b => ?_
          change ⟪(star A) (sliceLeftL2 b x), sliceLeftL2 b y⟫_ℂ =
            ⟪sliceLeftL2 b x, A (sliceLeftL2 b y)⟫_ℂ
          rw [star_eq_adjoint, adjoint_inner_left]
    _ = ∑' q : β × α, (fR ∘ Prod.swap) q := (hswapR.tsum_prod' hcolR).symm
    _ = ∑' p : α × β, fR p := Equiv.tsum_eq (Equiv.prodComm β α) fR

theorem kronLeftL2_smul {α β : Type*} (c : ℂ) (A : L2Seq α →L[ℂ] L2Seq α) :
    kronLeftL2 (β := β) (c • A) = c • kronLeftL2 A := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  rw [kronLeftL2_apply, smul_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, kronLeftL2_apply]

theorem kronRightL2_smul {α β : Type*} (c : ℂ) (B : L2Seq β →L[ℂ] L2Seq β) :
    kronRightL2 (α := α) (c • B) = c • kronRightL2 B := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  rw [kronRightL2_apply, smul_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, kronRightL2_apply]

theorem kronLeftL2_zero (α β : Type*) :
    kronLeftL2 (β := β) (0 : L2Seq α →L[ℂ] L2Seq α) = 0 := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  simp [kronLeftL2_apply]

theorem kronRightL2_zero (α β : Type*) :
    kronRightL2 (α := α) (0 : L2Seq β →L[ℂ] L2Seq β) = 0 := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  simp [kronRightL2_apply]

theorem kronLeftL2_eq_zero_iff {α β : Type*} [Nonempty β] (A : L2Seq α →L[ℂ] L2Seq α) :
    kronLeftL2 (β := β) A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, kronLeftL2_zero]⟩
  classical
  let b₀ : β := Classical.arbitrary β
  let eb : L2Seq β := lp.single 2 b₀ (1 : ℂ)
  ext u : 1; apply lp.ext; funext a
  have h1 := congrArg (fun T => T (prodVecL2 u eb) (a, b₀)) h
  simp only [kronLeftL2_prodVecL2, prodVecL2_apply, zero_apply, lp.coeFn_zero,
    Pi.zero_apply] at h1
  have heb : eb b₀ = 1 := lp.single_apply_self (E := fun _ => ℂ) 2 b₀ (1 : ℂ)
  rw [heb, mul_one] at h1
  exact h1

theorem kronRightL2_eq_zero_iff {α β : Type*} [Nonempty α] (B : L2Seq β →L[ℂ] L2Seq β) :
    kronRightL2 (α := α) B = 0 ↔ B = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, kronRightL2_zero]⟩
  classical
  let a₀ : α := Classical.arbitrary α
  let ea : L2Seq α := lp.single 2 a₀ (1 : ℂ)
  ext v : 1; apply lp.ext; funext b
  have h1 := congrArg (fun T => T (prodVecL2 ea v) (a₀, b)) h
  simp only [kronRightL2_prodVecL2, prodVecL2_apply, zero_apply, lp.coeFn_zero,
    Pi.zero_apply] at h1
  have hea : ea a₀ = 1 := lp.single_apply_self (E := fun _ => ℂ) 2 a₀ (1 : ℂ)
  rw [hea, one_mul] at h1
  exact h1

/-- **Universal `≤ 1` Spatial Tensor-Product Bound on Complete Graphs Under Literal §6.2**:
For arbitrary (even infinite or uncountable) basis types `α, β : Type*` and every spatial
tensor-product model `U_L g = kronLeftL2 (A g)`, `U_R h = kronRightL2 (B h)` on `L2Seq (α × β)`
satisfying **either** `IsMeiburgLiteralForwardNPO (⊤ : SimpleGraph V) op` **or**
`IsMeiburgLiteralBackwardNPO (⊤ : SimpleGraph V) op`, every achievable objective score `lam`
satisfies `lam ≤ 1`. -/
theorem literalMixed_spatialTensor_top_eigenvalue_le_one {V α β : Type*} [Fintype V]
    {A : V → (L2Seq α →L[ℂ] L2Seq α)}
    {B : V → (L2Seq β →L[ℂ] L2Seq β)}
    {op : MeiburgNPOOperatorData V (L2Seq (α × β))}
    (hUL : ∀ g : V, op.U_L g = kronLeftL2 (A g))
    (hUR : ∀ h : V, op.U_R h = kronRightL2 (B h))
    (hvalid : IsMeiburgLiteralForwardNPO (⊤ : SimpleGraph V) op ∨
      IsMeiburgLiteralBackwardNPO (⊤ : SimpleGraph V) op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ 1 := by
  classical
  have hright : HasRightEigenvalue (objectiveOp op) lam :=
    (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam
  rcases hright with rfl | ⟨hpos, ψ₀, hψ₀, hMψ₀⟩
  · exact zero_le_one
  · by_cases hα : IsEmpty α
    · exfalso
      apply hψ₀
      apply lp.ext; funext ⟨a, _⟩
      exact (hα.false a).elim
    · by_cases hβ : IsEmpty β
      · exfalso
        apply hψ₀
        apply lp.ext; funext ⟨_, b⟩
        exact (hβ.false b).elim
      · have : Nonempty α := not_isEmpty_iff.mp hα
        have : Nonempty β := not_isEmpty_iff.mp hβ
        have hcore : IsLiteralMixedCoreValid (⊤ : SimpleGraph V) op :=
          hvalid.elim And.left And.left
        have hpolar : ∀ g : V, ∃ (ω : ℂ) (P : L2Seq α →L[ℂ] L2Seq α)
            (Q : L2Seq β →L[ℂ] L2Seq β),
            ‖ω‖ = 1 ∧ star P = P ∧ star Q = Q ∧ A g = ω • P ∧ B g = ω • Q := by
          intro g
          have hL0 : op.U_L g = 0 ↔ A g = 0 := by
            rw [hUL g]; exact kronLeftL2_eq_zero_iff (β := β) (A g)
          have hR0 : op.U_R g = 0 ↔ B g = 0 := by
            rw [hUR g]; exact kronRightL2_eq_zero_iff (α := α) (B g)
          have hzero_iff : A g = 0 ↔ B g = 0 := by
            rw [← hL0, ← hR0]
            constructor
            · intro hL
              calc
                op.U_R g = op.U_R g * (op.S * op.S) := by rw [hcore.swap_sq, mul_one]
                _ = (op.U_R g * op.S) * op.S := (mul_assoc _ _ _).symm
                _ = (op.S * op.U_L g) * op.S := by rw [← hcore.swap_intertwine g]
                _ = 0 := by rw [hL, mul_zero, zero_mul]
            · intro hR
              calc
                op.U_L g = (op.S * op.S) * op.U_L g := by rw [hcore.swap_sq, one_mul]
                _ = op.S * (op.S * op.U_L g) := mul_assoc _ _ _
                _ = op.S * (op.U_R g * op.S) := by rw [hcore.swap_intertwine g]
                _ = 0 := by rw [hR, zero_mul, mul_zero]
          refine polarize_positive_bilin hzero_iff fun u v => ?_
          let T := op.U_L g * star (op.U_R g)
          have hT_pos : T.IsPositive := by
            simpa [T, ContinuousLinearMap.le_def] using (hcore.mixed_le g).1
          have hT_sa : star T = T := hT_pos.isSelfAdjoint
          let z := prodVecL2 u v
          have hTz : T z = prodVecL2 (A g u) ((star (B g)) v) := by
            dsimp only [T, z]
            rw [hUL g, hUR g, kronRightL2_star, mul_apply_eq_comp,
                kronRightL2_prodVecL2, kronLeftL2_prodVecL2]
          have hinner : ⟪z, T z⟫_ℂ = ⟪u, A g u⟫_ℂ * starRingEnd ℂ ⟪v, B g v⟫_ℂ := by
            rw [hTz, inner_prodVecL2]
            congr 1
            rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (B g v) v]
          have him : (⟪z, T z⟫_ℂ).im = 0 := inner_self_im_eq_zero_of_selfAdjoint hT_sa z
          have hsym : ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ := by
            nth_rw 2 [← hT_sa]
            rw [star_eq_adjoint, adjoint_inner_right]
          have hre : 0 ≤ (⟪z, T z⟫_ℂ).re := by
            have := hT_pos.re_inner_nonneg_left z
            simpa [hsym] using this
          rw [hinner] at him hre
          exact ⟨him, hre⟩
        choose ω P Q hω_norm hP_sa hQ_sa hA_eq hB_eq using hpolar
        have hPQ_eq_T : ∀ g : V,
            kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g) =
              op.U_L g * star (op.U_R g) := by
          intro g
          rw [hUL g, hUR g, kronRightL2_star, hA_eq g, hB_eq g, star_smul, hQ_sa g,
              kronLeftL2_smul, kronRightL2_smul, smul_mul_smul_comm]
          have hmul1 : ω g * star (ω g) = 1 := by
            change ω g * starRingEnd ℂ (ω g) = 1
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm g]; norm_num
          rw [hmul1, one_smul]
        have hPQ_norm : ∀ g : V, ‖kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)‖ ≤ 1 :=
          fun g => by
            rw [hPQ_eq_T g]
            exact norm_le_one_of_nonneg_le_one (hcore.mixed_le g).1 (hcore.mixed_le g).2
        have hU_eq : ∀ g h : V,
            op.U g h = (ω g * ω h) • (kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q h)) := by
          intro g h
          rw [hcore.prod_eq g h, hUL g, hUR h, hA_eq g, hB_eq h,
              kronLeftL2_smul, kronRightL2_smul, smul_mul_smul_comm]
        have hstarU_eq : ∀ g h : V,
            star (op.U g h) =
              ((starRingEnd ℂ (ω g * ω h)) ^ 2) • op.U g h := by
          intro g h
          have hunit : (starRingEnd ℂ (ω g * ω h)) * (ω g * ω h) = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul,
                hω_norm g, hω_norm h]; norm_num
          rw [hU_eq g h, star_smul]
          simp only [star_mul, kronRightL2_star, kronLeftL2_star,
            hP_sa g, hQ_sa h, kronRightL2_mul_kronLeftL2, smul_smul]
          have hsc : star (ω h) * star (ω g) = (starRingEnd ℂ (ω g * ω h)) ^ 2 * (ω g * ω h) := by
            have h1 : star (ω h) * star (ω g) = starRingEnd ℂ (ω g * ω h) := by
              change starRingEnd ℂ (ω h) * starRingEnd ℂ (ω g) = _
              rw [map_mul, mul_comm]
            rw [h1, sq, mul_assoc, hunit, mul_one]
          rw [hsc]
        have hfwd_closed : IsForwardFinalClosed (⊤ : SimpleGraph V) op := by
          rcases hvalid with ⟨_, hfwd⟩ | ⟨_, hbwd⟩
          · exact hfwd
          · have hF_sa := hcore.final_selfAdjoint
            have hF_id := hcore.final_idem
            have hconv : ∀ (g h : V),
                op.F * star (op.U g h) * op.F * op.U g h * op.F =
                  star (op.U g h) * op.F * op.U g h →
                op.F * op.U g h * op.F * star (op.U g h) * op.F =
                  op.U g h * op.F * star (op.U g h) := by
              intro g h hb
              have h1 : op.F * star (op.U g h) * op.F = star (op.U g h) * op.F := by
                have := (proj_conj_eq_iff hF_sa hF_id (star (op.U g h))).mp
                  (by simpa [star_star] using hb)
                exact this
              let c : ℂ := (starRingEnd ℂ (ω g * ω h)) ^ 2
              have hc_ne : c ≠ 0 := by
                dsimp only [c]
                refine pow_ne_zero 2 ?_
                intro h0
                have := congrArg norm h0
                rw [RCLike.norm_conj, norm_mul, hω_norm g, hω_norm h, mul_one, norm_zero] at this
                exact one_ne_zero this
              rw [hstarU_eq g h] at h1
              simp only [mul_smul_comm, smul_mul_assoc] at h1
              have h2 : op.F * op.U g h * op.F = op.U g h * op.F :=
                smul_right_injective _ hc_ne h1
              exact (proj_conj_eq_iff hF_sa hF_id (op.U g h)).mpr h2
            exact ⟨fun g => hconv g g (hbwd.1 g), fun g h hadj => hconv g h (hbwd.2 g h hadj)⟩
        have hnorm_ne : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ₀
        let ψ : L2Seq (α × β) := ((‖ψ₀‖ : ℂ)⁻¹) • ψ₀
        have hψ_norm : ‖ψ‖ = 1 := by simp [ψ, norm_smul, hnorm_ne]
        have hMψ : objectiveOp op ψ = (lam : ℂ) • ψ := by
          dsimp only [ψ]; rw [map_smul, hMψ₀, smul_comm]
        have hDψ : op.D ψ = ψ := by
          have h1 : op.D ((lam : ℂ) • ψ) = (lam : ℂ) • ψ := by
            rw [← hMψ, ← mul_apply_eq_comp]
            have hDD : op.D * objectiveOp op = objectiveOp op := by
              unfold objectiveOp
              rw [← mul_assoc, ← mul_assoc, hcore.diag_idem]
            rw [hDD]
          rw [map_smul] at h1
          exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') h1
        have hFD : op.F * op.D = op.D :=
          (proj_le_iff_mul_eq hcore.diag_selfAdjoint hcore.diag_idem
            hcore.final_selfAdjoint hcore.final_idem).mp hcore.diag_le_final
        have hFψ : op.F ψ = ψ := by
          calc
            op.F ψ = op.F (op.D ψ) := by rw [hDψ]
            _ = (op.F * op.D) ψ := rfl
            _ = op.D ψ := by rw [hFD]
            _ = ψ := hDψ
        let E : V → (L2Seq α →L[ℂ] L2Seq α) := fun g => supportProj (P g)
        let R : V → (L2Seq β →L[ℂ] L2Seq β) := fun g => supportProj (Q g)
        have horth_proj : ∀ g h : V, g ≠ h →
            (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R h)) ψ = 0 := by
          intro g h hne
          have hFU0 : op.F * op.U g h * op.D = 0 :=
            (confusable_orth_iff hcore.diag_selfAdjoint hcore.diag_idem
              hcore.final_selfAdjoint (op.U g h)).mp (hcore.confusable_orth g h hne)
          have hFU_cl : op.F * op.U g h * op.F = op.U g h * op.F :=
            (proj_conj_eq_iff hcore.final_selfAdjoint hcore.final_idem (op.U g h)).mp
              (hfwd_closed.2 g h hne)
          have hUψ : op.U g h ψ = 0 := by
            calc
              op.U g h ψ = (op.U g h * op.F) ψ := by rw [mul_apply_eq_comp, hFψ]
              _ = (op.F * op.U g h * op.F) ψ := by rw [← hFU_cl]
              _ = (op.F * op.U g h * op.D) ψ := by
                    simp only [mul_apply_eq_comp, hFψ, hDψ]
              _ = 0 := by rw [hFU0, zero_apply]
          rw [hU_eq g h, smul_apply] at hUψ
          have hω_ne : ω g * ω h ≠ 0 := by
            intro h0
            have := congrArg norm h0
            rw [norm_mul, hω_norm g, hω_norm h, mul_one, norm_zero] at this
            exact one_ne_zero this
          have hPQψ : (kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q h)) ψ = 0 :=
            (smul_eq_zero.mp hUψ).resolve_left hω_ne
          exact kron_supportProj_eq_zero_of_eq_zero (P g) (Q h) hPQψ
        have hpyth :
            ∑ g : V, ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) ψ‖ ^ 2 ≤ 1 := by
          have h1 := sum_norm_sq_kron_proj_le (V := V) (α := α) (β := β) E R
            (fun g => supportProj_star (P g))
            (fun g => supportProj_idem (P g))
            (fun g => supportProj_star (Q g))
            (fun g => supportProj_idem (Q g))
            Finset.univ ψ (fun g _ h _ hne => horth_proj g h hne)
          rwa [hψ_norm, one_pow] at h1
        have hterm_le : ∀ g : V,
            ‖⟪ψ, op.U g g ψ⟫_ℂ‖ ≤
              ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) ψ‖ ^ 2 := by
          intro g
          have hEP : E g * P g = P g := by
            have hs := congrArg star (mul_supportProj (P g))
            simpa [E, star_mul, supportProj_star, hP_sa g] using hs
          have hRQ : R g * Q g = Q g := by
            have hs := congrArg star (mul_supportProj (Q g))
            simpa [R, star_mul, supportProj_star, hQ_sa g] using hs
          have hfact : kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g) =
              star (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) *
                ((kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)) *
                  (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g))) := by
            have hER_sa : star (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) =
                kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g) := by
              rw [star_mul, kronRightL2_star, kronLeftL2_star,
                  supportProj_star (P g), supportProj_star (Q g),
                  kronRightL2_mul_kronLeftL2]
            rw [hER_sa]
            symm
            calc
              (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) *
                  ((kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)) *
                    (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)))
                  = kronLeftL2 (β := β) (E g) *
                      ((kronRightL2 (α := α) (R g) * kronLeftL2 (β := β) (P g)) *
                        ((kronRightL2 (α := α) (Q g) * kronLeftL2 (β := β) (E g)) *
                          kronRightL2 (α := α) (R g))) := by
                      simp only [mul_assoc]
              _ = kronLeftL2 (β := β) (E g) *
                    ((kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (R g)) *
                      ((kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) *
                        kronRightL2 (α := α) (R g))) := by
                      rw [kronRightL2_mul_kronLeftL2 (P g) (R g),
                          kronRightL2_mul_kronLeftL2 (E g) (Q g)]
              _ = kronLeftL2 (β := β) (E g) *
                    (kronLeftL2 (β := β) (P g) *
                      ((kronRightL2 (α := α) (R g) * kronLeftL2 (β := β) (E g)) *
                        (kronRightL2 (α := α) (Q g) * kronRightL2 (α := α) (R g)))) := by
                      simp only [mul_assoc]
              _ = (kronLeftL2 (β := β) (E g) * kronLeftL2 (β := β) (P g) *
                    kronLeftL2 (β := β) (E g)) *
                    (kronRightL2 (α := α) (R g) * kronRightL2 (α := α) (Q g) *
                    kronRightL2 (α := α) (R g)) := by
                      rw [kronRightL2_mul_kronLeftL2 (E g) (R g)]
                      simp only [mul_assoc]
              _ = kronLeftL2 (β := β) (E g * P g * E g) *
                    kronRightL2 (α := α) (R g * Q g * R g) := by
                      simp only [← kronLeftL2_mul, ← kronRightL2_mul]
              _ = kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g) := by
                      rw [hEP, mul_supportProj (P g), hRQ, mul_supportProj (Q g)]
          let v : L2Seq (α × β) := (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) ψ
          have hnorm_ω2 : ‖ω g * ω g‖ = 1 := by rw [norm_mul, hω_norm g, one_mul]
          rw [hU_eq g g, smul_apply, inner_smul_right, norm_mul, hnorm_ω2, one_mul,
              hfact, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, mul_apply_eq_comp]
          change ‖⟪v, (kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)) v⟫_ℂ‖ ≤ ‖v‖ ^ 2
          calc
            ‖⟪v, (kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)) v⟫_ℂ‖
                ≤ ‖v‖ * ‖(kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)) v‖ :=
                  norm_inner_le_norm v _
            _ ≤ ‖v‖ * (‖kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q g)‖ * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (le_opNorm _ v) (norm_nonneg v)
            _ ≤ ‖v‖ * (1 * ‖v‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hPQ_norm g) (norm_nonneg v))
                    (norm_nonneg v)
            _ = ‖v‖ ^ 2 := by ring
        have hlam_eq : (lam : ℂ) = ∑ g : V, ⟪ψ, op.U g g ψ⟫_ℂ := by
          have h1 : ⟪ψ, objectiveOp op ψ⟫_ℂ = ⟪ψ, (lam : ℂ) • ψ⟫_ℂ := by rw [hMψ]
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm] at h1
          norm_num at h1
          rw [← h1]
          unfold objectiveOp
          rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, hDψ]
          have hD_adj : ⟪ψ, op.D ((∑ g : V, op.U g g) ψ)⟫_ℂ =
              ⟪op.D ψ, (∑ g : V, op.U g g) ψ⟫_ℂ := by
            nth_rw 1 [← hcore.diag_selfAdjoint]
            rw [star_eq_adjoint, adjoint_inner_right]
          rw [hD_adj, hDψ, sum_apply, inner_sum]
        calc
          lam = ‖(lam : ℂ)‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
          _ = ‖∑ g : V, ⟪ψ, op.U g g ψ⟫_ℂ‖ := by rw [hlam_eq]
          _ ≤ ∑ g : V, ‖⟪ψ, op.U g g ψ⟫_ℂ‖ := norm_sum_le _ _
          _ ≤ ∑ g : V, ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (R g)) ψ‖ ^ 2 :=
                Finset.sum_le_sum fun g _ => hterm_le g
          _ ≤ 1 := hpyth

/-! ### Unrestricted spatial tensor-product score sets and exact complete-graph collapse `= 1` -/

/-- General polarization and `|V|` eigenvalue bound for unrestricted spatial tensor-product
models on `L2Seq (α × β)` over **any** finite simple graph `G` under `IsLiteralMixedCoreValid`:
polarization bounds `‖U_{g,g}‖ ≤ 1` for every `g : V`, whence every achievable objective
eigenvalue satisfies `lam ≤ |V|`. -/
theorem literalMixed_spatialTensor_eigenvalue_le_card {V α β : Type*} [Fintype V]
    {G : SimpleGraph V}
    {A : V → (L2Seq α →L[ℂ] L2Seq α)}
    {B : V → (L2Seq β →L[ℂ] L2Seq β)}
    {op : MeiburgNPOOperatorData V (L2Seq (α × β))}
    (hUL : ∀ g : V, op.U_L g = kronLeftL2 (A g))
    (hUR : ∀ h : V, op.U_R h = kronRightL2 (B h))
    (hcore : IsLiteralMixedCoreValid G op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ (Fintype.card V : ℝ) := by
  classical
  have hright : HasRightEigenvalue (objectiveOp op) lam :=
    (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam
  rcases hright with rfl | ⟨hpos, ψ₀, hψ₀, hMψ₀⟩
  · exact Nat.cast_nonneg _
  · by_cases hα : IsEmpty α
    · exfalso; apply hψ₀; apply lp.ext; funext ⟨a, _⟩; exact (hα.false a).elim
    · by_cases hβ : IsEmpty β
      · exfalso; apply hψ₀; apply lp.ext; funext ⟨_, b⟩; exact (hβ.false b).elim
      · have : Nonempty α := not_isEmpty_iff.mp hα
        have : Nonempty β := not_isEmpty_iff.mp hβ
        have hnormU : ∀ g : V, ‖op.U g g‖ ≤ 1 := by
          intro g
          have hL0 : op.U_L g = 0 ↔ A g = 0 := by
            rw [hUL g]; exact kronLeftL2_eq_zero_iff (β := β) (A g)
          have hR0 : op.U_R g = 0 ↔ B g = 0 := by
            rw [hUR g]; exact kronRightL2_eq_zero_iff (α := α) (B g)
          have hzero_iff : A g = 0 ↔ B g = 0 := by
            rw [← hL0, ← hR0]
            refine ⟨fun hL => ?_, fun hR => ?_⟩
            · calc
                op.U_R g = op.U_R g * (op.S * op.S) := by rw [hcore.swap_sq, mul_one]
                _ = (op.U_R g * op.S) * op.S := (mul_assoc _ _ _).symm
                _ = (op.S * op.U_L g) * op.S := by rw [← hcore.swap_intertwine g]
                _ = 0 := by rw [hL, mul_zero, zero_mul]
            · calc
                op.U_L g = (op.S * op.S) * op.U_L g := by rw [hcore.swap_sq, one_mul]
                _ = op.S * (op.S * op.U_L g) := mul_assoc _ _ _
                _ = op.S * (op.U_R g * op.S) := by rw [hcore.swap_intertwine g]
                _ = 0 := by rw [hR, zero_mul, mul_zero]
          have hpol : ∃ (ω : ℂ) (P : L2Seq α →L[ℂ] L2Seq α) (Q : L2Seq β →L[ℂ] L2Seq β),
              ‖ω‖ = 1 ∧ star P = P ∧ star Q = Q ∧ A g = ω • P ∧ B g = ω • Q := by
            refine polarize_positive_bilin hzero_iff fun u v => ?_
            let T := op.U_L g * star (op.U_R g)
            have hT_pos : T.IsPositive := by
              simpa [T, ContinuousLinearMap.le_def] using (hcore.mixed_le g).1
            have hT_sa : star T = T := hT_pos.isSelfAdjoint
            let z := prodVecL2 u v
            have hTz : T z = prodVecL2 (A g u) ((star (B g)) v) := by
              dsimp only [T, z]
              rw [hUL g, hUR g, kronRightL2_star, mul_apply_eq_comp,
                  kronRightL2_prodVecL2, kronLeftL2_prodVecL2]
            have hinner : ⟪z, T z⟫_ℂ = ⟪u, A g u⟫_ℂ * starRingEnd ℂ ⟪v, B g v⟫_ℂ := by
              rw [hTz, inner_prodVecL2]
              congr 1
              rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (B g v) v]
            have him : (⟪z, T z⟫_ℂ).im = 0 := inner_self_im_eq_zero_of_selfAdjoint hT_sa z
            have hsym : ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ := by
              nth_rw 2 [← hT_sa]; rw [star_eq_adjoint, adjoint_inner_right]
            have hre : 0 ≤ (⟪z, T z⟫_ℂ).re := by
              have := hT_pos.re_inner_nonneg_left z; simpa [hsym] using this
            rw [hinner] at him hre
            exact ⟨him, hre⟩
          rcases hpol with ⟨ω, P, Q, hω, _, hQ_sa, hA, hB⟩
          have hPQ_eq : kronLeftL2 (β := β) (P) * kronRightL2 (α := α) (Q) =
              op.U_L g * star (op.U_R g) := by
            rw [hUL g, hUR g, kronRightL2_star, hA, hB, star_smul, hQ_sa,
                kronLeftL2_smul, kronRightL2_smul, smul_mul_smul_comm]
            have hmul1 : ω * star ω = 1 := by
              change ω * starRingEnd ℂ ω = 1
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; norm_num
            rw [hmul1, one_smul]
          have hUgg : op.U g g = (ω * ω) • (op.U_L g * star (op.U_R g)) := by
            rw [← hPQ_eq, hcore.prod_eq g g, hUL g, hUR g, hA, hB,
                kronLeftL2_smul, kronRightL2_smul, smul_mul_smul_comm]
          rw [hUgg, norm_smul, norm_mul, hω, one_mul, one_mul]
          exact norm_le_one_of_nonneg_le_one (hcore.mixed_le g).1 (hcore.mixed_le g).2
        have hD_le : ‖op.D‖ ≤ 1 := norm_proj_le_one hcore.diag_selfAdjoint hcore.diag_idem
        have hM_le : ‖objectiveOp op‖ ≤ (Fintype.card V : ℝ) := by
          unfold objectiveOp
          have hsum : ‖∑ g : V, op.U g g‖ ≤ (Fintype.card V : ℝ) := by
            calc
              ‖∑ g : V, op.U g g‖ ≤ ∑ g : V, ‖op.U g g‖ := norm_sum_le _ _
              _ ≤ ∑ _g : V, (1 : ℝ) := Finset.sum_le_sum fun g _ => hnormU g
              _ = (Fintype.card V : ℝ) := by simp
          calc
            ‖op.D * (∑ g : V, op.U g g) * op.D‖
                ≤ ‖op.D * (∑ g : V, op.U g g)‖ * ‖op.D‖ := opNorm_comp_le _ _
            _ ≤ (‖op.D‖ * ‖∑ g : V, op.U g g‖) * ‖op.D‖ :=
                  mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
            _ ≤ (1 * (Fintype.card V : ℝ)) * 1 := by
                  have h1 : ‖op.D‖ * ‖∑ g : V, op.U g g‖ ≤ 1 * (Fintype.card V : ℝ) :=
                    mul_le_mul hD_le hsum (norm_nonneg _) zero_le_one
                  exact mul_le_mul h1 hD_le (norm_nonneg _) (by positivity)
            _ = (Fintype.card V : ℝ) := by ring
        have hψ_pos : 0 < ‖ψ₀‖ := norm_pos_iff.mpr hψ₀
        have h1 : lam * ‖ψ₀‖ ≤ (Fintype.card V : ℝ) * ‖ψ₀‖ := by
          calc
            lam * ‖ψ₀‖ = ‖(lam : ℂ) • ψ₀‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
            _ = ‖objectiveOp op ψ₀‖ := by rw [← hMψ₀]
            _ ≤ ‖objectiveOp op‖ * ‖ψ₀‖ := le_opNorm _ _
            _ ≤ (Fintype.card V : ℝ) * ‖ψ₀‖ :=
                  mul_le_mul_of_nonneg_right hM_le hψ_pos.le
        exact le_of_mul_le_mul_right h1 hψ_pos

/-- Equivalence of Algorithm-1 backwards closure (`IsBackwardFinalClosed`) and Section 6.2
forward closure (`IsForwardFinalClosed`) for **every** unrestricted spatial tensor-product
model on `L2Seq (α × β)` satisfying `IsLiteralMixedCoreValid G op`. -/
theorem literalMixed_spatialTensor_backward_iff_forward {V α β : Type*}
    {G : SimpleGraph V}
    {A : V → (L2Seq α →L[ℂ] L2Seq α)}
    {B : V → (L2Seq β →L[ℂ] L2Seq β)}
    {op : MeiburgNPOOperatorData V (L2Seq (α × β))}
    (hUL : ∀ g : V, op.U_L g = kronLeftL2 (A g))
    (hUR : ∀ h : V, op.U_R h = kronRightL2 (B h))
    (hcore : IsLiteralMixedCoreValid G op) :
    IsBackwardFinalClosed G op ↔ IsForwardFinalClosed G op := by
  classical
  have hzero_space : IsEmpty α ∨ IsEmpty β →
      ∀ T : L2Seq (α × β) →L[ℂ] L2Seq (α × β), T = 0 := by
    intro hemp T
    ext f : 1; apply lp.ext; funext ⟨a, b⟩
    rcases hemp with hα | hβ
    · exact (hα.false a).elim
    · exact (hβ.false b).elim
  by_cases hemp : IsEmpty α ∨ IsEmpty β
  · have hU0 : ∀ g h : V, op.U g h = 0 := fun g h => hzero_space hemp (op.U g h)
    constructor <;> intro _ <;>
      exact ⟨fun g => by simp [hU0 g g], fun g h _ => by simp [hU0 g h]⟩
  · push Not at hemp
    have : Nonempty α := hemp.1
    have : Nonempty β := hemp.2
    have hpolar : ∀ g : V, ∃ (ω : ℂ) (P : L2Seq α →L[ℂ] L2Seq α)
        (Q : L2Seq β →L[ℂ] L2Seq β),
        ‖ω‖ = 1 ∧ star P = P ∧ star Q = Q ∧ A g = ω • P ∧ B g = ω • Q := by
      intro g
      have hL0 : op.U_L g = 0 ↔ A g = 0 := by
        rw [hUL g]; exact kronLeftL2_eq_zero_iff (β := β) (A g)
      have hR0 : op.U_R g = 0 ↔ B g = 0 := by
        rw [hUR g]; exact kronRightL2_eq_zero_iff (α := α) (B g)
      have hzero_iff : A g = 0 ↔ B g = 0 := by
        rw [← hL0, ← hR0]
        refine ⟨fun hL => ?_, fun hR => ?_⟩
        · calc
            op.U_R g = op.U_R g * (op.S * op.S) := by rw [hcore.swap_sq, mul_one]
            _ = (op.U_R g * op.S) * op.S := (mul_assoc _ _ _).symm
            _ = (op.S * op.U_L g) * op.S := by rw [← hcore.swap_intertwine g]
            _ = 0 := by rw [hL, mul_zero, zero_mul]
        · calc
            op.U_L g = (op.S * op.S) * op.U_L g := by rw [hcore.swap_sq, one_mul]
            _ = op.S * (op.S * op.U_L g) := mul_assoc _ _ _
            _ = op.S * (op.U_R g * op.S) := by rw [hcore.swap_intertwine g]
            _ = 0 := by rw [hR, zero_mul, mul_zero]
      refine polarize_positive_bilin hzero_iff fun u v => ?_
      let T := op.U_L g * star (op.U_R g)
      have hT_pos : T.IsPositive := by
        simpa [T, ContinuousLinearMap.le_def] using (hcore.mixed_le g).1
      have hT_sa : star T = T := hT_pos.isSelfAdjoint
      let z := prodVecL2 u v
      have hTz : T z = prodVecL2 (A g u) ((star (B g)) v) := by
        dsimp only [T, z]
        rw [hUL g, hUR g, kronRightL2_star, mul_apply_eq_comp,
            kronRightL2_prodVecL2, kronLeftL2_prodVecL2]
      have hinner : ⟪z, T z⟫_ℂ = ⟪u, A g u⟫_ℂ * starRingEnd ℂ ⟪v, B g v⟫_ℂ := by
        rw [hTz, inner_prodVecL2]
        congr 1
        rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (B g v) v]
      have him : (⟪z, T z⟫_ℂ).im = 0 := inner_self_im_eq_zero_of_selfAdjoint hT_sa z
      have hsym : ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ := by
        nth_rw 2 [← hT_sa]; rw [star_eq_adjoint, adjoint_inner_right]
      have hre : 0 ≤ (⟪z, T z⟫_ℂ).re := by
        have := hT_pos.re_inner_nonneg_left z; simpa [hsym] using this
      rw [hinner] at him hre
      exact ⟨him, hre⟩
    choose ω P Q hω_norm hP_sa hQ_sa hA_eq hB_eq using hpolar
    have hstarU_eq : ∀ g h : V,
        star (op.U g h) = ((starRingEnd ℂ (ω g * ω h)) ^ 2) • op.U g h := by
      intro g h
      have hU_eq : op.U g h =
          (ω g * ω h) • (kronLeftL2 (β := β) (P g) * kronRightL2 (α := α) (Q h)) := by
        rw [hcore.prod_eq g h, hUL g, hUR h, hA_eq g, hB_eq h,
            kronLeftL2_smul, kronRightL2_smul, smul_mul_smul_comm]
      have hunit : (starRingEnd ℂ (ω g * ω h)) * (ω g * ω h) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul,
            hω_norm g, hω_norm h]; norm_num
      rw [hU_eq, star_smul]
      simp only [star_mul, kronRightL2_star, kronLeftL2_star,
        hP_sa g, hQ_sa h, kronRightL2_mul_kronLeftL2, smul_smul]
      have hsc : star (ω h) * star (ω g) = (starRingEnd ℂ (ω g * ω h)) ^ 2 * (ω g * ω h) := by
        have h1 : star (ω h) * star (ω g) = starRingEnd ℂ (ω g * ω h) := by
          change starRingEnd ℂ (ω h) * starRingEnd ℂ (ω g) = _
          rw [map_mul, mul_comm]
        rw [h1, sq, mul_assoc, hunit, mul_one]
      rw [hsc]
    have hF_sa := hcore.final_selfAdjoint
    have hF_id := hcore.final_idem
    have hterm_iff : ∀ g h : V,
        (op.F * star (op.U g h) * op.F * op.U g h * op.F =
          star (op.U g h) * op.F * op.U g h) ↔
        (op.F * op.U g h * op.F * star (op.U g h) * op.F =
          op.U g h * op.F * star (op.U g h)) := by
      intro g h
      let c : ℂ := (starRingEnd ℂ (ω g * ω h)) ^ 2
      have hc_ne : c ≠ 0 := by
        dsimp only [c]
        refine pow_ne_zero 2 ?_
        intro h0
        have := congrArg norm h0
        rw [RCLike.norm_conj, norm_mul, hω_norm g, hω_norm h, mul_one, norm_zero] at this
        exact one_ne_zero this
      have hb_iff : (op.F * star (op.U g h) * op.F * op.U g h * op.F =
          star (op.U g h) * op.F * op.U g h) ↔
          (op.F * star (op.U g h) * op.F = star (op.U g h) * op.F) := by
        simpa [star_star] using proj_conj_eq_iff hF_sa hF_id (star (op.U g h))
      rw [hb_iff, proj_conj_eq_iff hF_sa hF_id (op.U g h), hstarU_eq g h]
      simp only [mul_smul_comm, smul_mul_assoc]
      exact ⟨fun h1 => smul_right_injective _ hc_ne h1, fun h2 => by rw [h2]⟩
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun g => (hterm_iff g g).mp (h1 g),
        fun g h hadj => (hterm_iff g h).mp (h2 g h hadj)⟩,
      fun ⟨h1, h2⟩ => ⟨fun g => (hterm_iff g g).mpr (h1 g),
        fun g h hadj => (hterm_iff g h).mpr (h2 g h hadj)⟩⟩

/-- Unrestricted spatial tensor-product score set on `ℓ²(α × β)` (`α, β : Type` in universe `0`)
under Meiburg's literal Section 6.2 forward-closed mixed-positivity NPO constraints
(`IsMeiburgLiteralForwardNPO`). -/
def literalForwardSpatialTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (α β : Type)
      (A : V → (L2Seq α →L[ℂ] L2Seq α))
      (B : V → (L2Seq β →L[ℂ] L2Seq β))
      (op : MeiburgNPOOperatorData V (L2Seq (α × β))),
      IsMeiburgLiteralForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeftL2 (A g)) ∧
      (∀ h : V, op.U_R h = kronRightL2 (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Unrestricted spatial tensor-product score set on `ℓ²(α × β)` (`α, β : Type` in universe `0`)
under Meiburg's literal Section 6.2 backwards-closed mixed-positivity NPO constraints
(`IsMeiburgLiteralBackwardNPO`). -/
def literalBackwardSpatialTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (α β : Type)
      (A : V → (L2Seq α →L[ℂ] L2Seq α))
      (B : V → (L2Seq β →L[ℂ] L2Seq β))
      (op : MeiburgNPOOperatorData V (L2Seq (α × β))),
      IsMeiburgLiteralBackwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeftL2 (A g)) ∧
      (∀ h : V, op.U_R h = kronRightL2 (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Unrestricted spatial tensor-product supremum under the literal Section 6.2 forward-closed
mixed-positivity formulation (`IsMeiburgLiteralForwardNPO`). -/
def meiburgLiteralForwardSpatialTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (literalForwardSpatialTensorScoreSet G)

/-- Unrestricted spatial tensor-product supremum under the literal Section 6.2 backwards-closed
mixed-positivity formulation (`IsMeiburgLiteralBackwardNPO`). -/
def meiburgLiteralBackwardSpatialTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (literalBackwardSpatialTensorScoreSet G)

theorem literalBackwardSpatialTensorScoreSet_eq_forward {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    literalBackwardSpatialTensorScoreSet G = literalForwardSpatialTensorScoreSet G := by
  ext lam
  change (lam = 0 ∨ _) ↔ (lam = 0 ∨ _)
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨α, β, A, B, op, ⟨hcore, hbwd⟩, hUL, hUR, hlam⟩
    exact ⟨α, β, A, B, op,
      ⟨hcore, (literalMixed_spatialTensor_backward_iff_forward hUL hUR hcore).mp hbwd⟩,
      hUL, hUR, hlam⟩
  · rintro ⟨α, β, A, B, op, ⟨hcore, hfwd⟩, hUL, hUR, hlam⟩
    exact ⟨α, β, A, B, op,
      ⟨hcore, (literalMixed_spatialTensor_backward_iff_forward hUL hUR hcore).mpr hfwd⟩,
      hUL, hUR, hlam⟩

/-- Under the literal Section 6.2 mixed-positivity condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1`,
Algorithm-1 backwards closure and Section 6.2 forward closure yield **identical** unrestricted
spatial tensor-product suprema on every finite simple graph `G`. -/
theorem meiburgLiteralForwardSpatialTensorValue_eq_backward {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    meiburgLiteralForwardSpatialTensorValue G = meiburgLiteralBackwardSpatialTensorValue G := by
  rw [meiburgLiteralForwardSpatialTensorValue, meiburgLiteralBackwardSpatialTensorValue,
      literalBackwardSpatialTensorScoreSet_eq_forward]

theorem zero_mem_literalForwardSpatialTensorScoreSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (0 : ℝ) ∈ literalForwardSpatialTensorScoreSet G := Or.inl rfl

theorem bddAbove_literalForwardSpatialTensorScoreSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    BddAbove (literalForwardSpatialTensorScoreSet G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro lam (rfl | ⟨α, β, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · exact Nat.cast_nonneg _
  · exact literalMixed_spatialTensor_eigenvalue_le_card hUL hUR hvalid.1
      hlam.toHasHermitianSqEigenvalue

theorem bddAbove_literalBackwardSpatialTensorScoreSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    BddAbove (literalBackwardSpatialTensorScoreSet G) := by
  rw [literalBackwardSpatialTensorScoreSet_eq_forward]
  exact bddAbove_literalForwardSpatialTensorScoreSet G

@[simp]
private lemma kronLeftL2_one (α β : Type*) :
    kronLeftL2 (β := β) (1 : L2Seq α →L[ℂ] L2Seq α) = 1 := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩; rfl

private lemma nsmul_eq_ofReal_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (n : ℕ) (x : E) : n • x = ((n : ℝ) : ℂ) • x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, Nat.cast_succ, Complex.ofReal_add, Complex.ofReal_one,
        add_smul, one_smul]

/-- For every nonempty finite simple graph `G : SimpleGraph V`, the `1`-dimensional maximum
independent-set witness on `L2Seq (Unit × Unit)` attains `(G.indepNum : ℝ)` under both
forward- and backwards-closed literal Section 6.2 mixed-positivity constraints. -/
theorem indepNum_mem_literalSpatialTensorScoreSets {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ∈ literalForwardSpatialTensorScoreSet G ∧
      (G.indepNum : ℝ) ∈ literalBackwardSpatialTensorScoreSet G := by
  classical
  have hsuff : (G.indepNum : ℝ) ∈ literalForwardSpatialTensorScoreSet G := by
    rcases G.exists_isNIndepSet_indepNum with ⟨s, hs_indep, hs_card⟩
    have hindep_pos : 0 < G.indepNum := by
      let g₀ : V := Classical.arbitrary V
      have h1 : G.IsIndepSet (({g₀} : Finset V) : Set V) := by
        intro x hx y hy hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact False.elim (hne (hx.trans hy.symm))
      have hle : 1 ≤ G.indepNum := by simpa using h1.card_le_indepNum
      omega
    let H₁ := L2Seq (Unit × Unit)
    let A : V → (L2Seq Unit →L[ℂ] L2Seq Unit) := fun g => if g ∈ s then 1 else 0
    let op : MeiburgNPOOperatorData V H₁ :=
      { U_L := fun g => kronLeftL2 (A g)
        U_R := fun h => kronRightL2 (A h)
        U := fun g h => kronLeftL2 (A g) * kronRightL2 (A h)
        S := 1
        D := 1
        F := 1 }
    have hUL_eq : ∀ g : V, op.U_L g = if g ∈ s then (1 : H₁ →L[ℂ] H₁) else 0 := by
      intro g; dsimp only [op, A]
      split_ifs with hg
      · exact kronLeftL2_one Unit Unit
      · exact kronLeftL2_zero Unit Unit
    have hUR_eq : ∀ g : V, op.U_R g = if g ∈ s then (1 : H₁ →L[ℂ] H₁) else 0 := by
      intro g; dsimp only [op, A]
      split_ifs with hg
      · exact kronRightL2_one Unit Unit
      · exact kronRightL2_zero Unit Unit
    have hUgh_zero : ∀ g h : V, G.Adj g h → op.U g h = 0 := by
      intro g h hadj
      dsimp only [op]
      change op.U_L g * op.U_R h = 0
      rw [hUL_eq g, hUR_eq h]
      by_cases hg : g ∈ s
      · have hh : h ∉ s := fun hh => hs_indep hg hh (G.ne_of_adj hadj) hadj
        simp [hg, hh]
      · simp [hg]
    have h01 : (0 : H₁ →L[ℂ] H₁) ≤ 1 := by
      rw [ContinuousLinearMap.le_def, sub_zero]; exact isPositive_one
    have hstar1 : star (1 : H₁ →L[ℂ] H₁) = 1 := isPositive_one.isSelfAdjoint
    have hcore : IsLiteralMixedCoreValid G op :=
      { comm := fun g h => kronRightL2_mul_kronLeftL2 (A g) (A h)
        prod_eq := fun _ _ => rfl
        mixed_le := fun g => by
          rw [hUL_eq g, hUR_eq g]
          split_ifs <;> simp [hstar1, h01]
        swap_selfAdjoint := hstar1
        swap_sq := one_mul 1
        swap_intertwine := fun g => by
          dsimp only [op]
          change 1 * op.U_L g = op.U_R g * 1
          rw [one_mul, mul_one, hUL_eq g, hUR_eq g]
        diag_selfAdjoint := hstar1
        diag_idem := one_mul 1
        final_selfAdjoint := hstar1
        final_idem := one_mul 1
        swap_comm_diag := rfl
        swap_comm_final := rfl
        diag_comm_final := rfl
        diag_le_final := le_refl _
        diag_closed := fun _ => by simp [op]
        confusable_orth := fun g h hadj => by
          rw [hUgh_zero g h hadj]; simp }
    have hfwd : IsForwardFinalClosed G op := ⟨fun _ => by simp [op], fun _ _ _ => by simp [op]⟩
    have hobj : objectiveOp op = ((G.indepNum : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
      unfold objectiveOp
      have hUgg : ∀ g : V, op.U g g = if g ∈ s then (1 : H₁ →L[ℂ] H₁) else 0 := by
        intro g
        change op.U_L g * op.U_R g = _
        rw [hUL_eq g, hUR_eq g]
        split_ifs <;> simp
      change 1 * (∑ g : V, op.U g g) * 1 = _
      rw [one_mul, mul_one]
      simp_rw [hUgg]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun g : V => g ∈ s) = s := by
        ext g; simp
      rw [hfilt, Finset.sum_const, hs_card, nsmul_eq_ofReal_smul]
    let ψ₁ : H₁ := lp.single 2 (((), ()) : Unit × Unit) (1 : ℂ)
    have hψ₁ : ψ₁ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : H₁ => f ((), ())) h0
      have hs1 : ψ₁ ((), ()) = 1 :=
        lp.single_apply_self (E := fun _ : Unit × Unit => ℂ) 2 ((), ()) (1 : ℂ)
      rw [hs1, lp.coeFn_zero, Pi.zero_apply] at h1
      exact one_ne_zero h1
    have hindep_pos_real : (0 : ℝ) < (G.indepNum : ℝ) := Nat.cast_pos.mpr hindep_pos
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp op) (G.indepNum : ℝ) := by
      rw [← hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue]
      refine ⟨Or.inr ⟨hindep_pos_real, ψ₁, hψ₁, by rw [hobj, smul_apply, one_apply_eq_self]⟩, ?_⟩
      rintro mu (rfl | ⟨hmupos, v, hv, hMv⟩)
      · exact hindep_pos_real.le
      · rw [hobj, smul_apply, one_apply_eq_self] at hMv
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have h1 : mu * ‖v‖ = (G.indepNum : ℝ) * ‖v‖ := by
          calc
            mu * ‖v‖ = ‖(mu : ℂ) • v‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmupos.le]
            _ = ‖((G.indepNum : ℝ) : ℂ) • v‖ := by rw [← hMv]
            _ = (G.indepNum : ℝ) * ‖v‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hindep_pos_real.le]
        exact le_of_eq (mul_right_cancel₀ hv_pos.ne' h1)
    exact Or.inr ⟨Unit, Unit, A, A, op, ⟨hcore, hfwd⟩, fun _ => rfl, fun _ => rfl, hscore⟩
  refine ⟨hsuff, ?_⟩
  rwa [literalBackwardSpatialTensorScoreSet_eq_forward]

theorem indepNum_le_meiburgLiteralForwardSpatialTensorValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ meiburgLiteralForwardSpatialTensorValue G :=
  le_csSup (bddAbove_literalForwardSpatialTensorScoreSet G)
    (indepNum_mem_literalSpatialTensorScoreSets G).1

theorem indepNum_le_meiburgLiteralBackwardSpatialTensorValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ meiburgLiteralBackwardSpatialTensorValue G :=
  le_csSup (bddAbove_literalBackwardSpatialTensorScoreSet G)
    (indepNum_mem_literalSpatialTensorScoreSets G).2

theorem meiburgLiteralForwardSpatialTensorValue_top_le_one {V : Type*} [Fintype V] :
    meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph V) ≤ 1 := by
  apply csSup_le ⟨0, zero_mem_literalForwardSpatialTensorScoreSet _⟩
  rintro lam (rfl | ⟨α, β, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · exact zero_le_one
  · exact literalMixed_spatialTensor_top_eigenvalue_le_one hUL hUR (Or.inl hvalid)
      hlam.toHasHermitianSqEigenvalue

/-- **Exact Unrestricted Infinite-Dimensional Spatial Tensor-Product Collapse on Complete Graphs
(Forward-Closed Literal Section 6.2 Formulation)**:
For every nonempty finite vertex type `V`, the unrestricted spatial tensor-product supremum
under Meiburg's literal Section 6.2 mixed-positivity condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` on
`(⊤ : SimpleGraph V)` equals `1` (eliminating the `1 < √|V|` finite- vs. infinite-dimensional
spatial tensor-product gap present under the unmixed Section 6.4.1 / Appendix B formulation). -/
theorem meiburgLiteralForwardSpatialTensorValue_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm meiburgLiteralForwardSpatialTensorValue_top_le_one ?_
  have htop_indep : ((⊤ : SimpleGraph V).indepNum : ℝ) = 1 := by
    have h1 : (⊤ : SimpleGraph V).indepNum = 1 := by
      refine le_antisymm ?_ ?_
      · rcases (⊤ : SimpleGraph V).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
        rw [← hcard]
        by_contra hgt
        push Not at hgt
        have h1lt : 1 < s.card := by omega
        rcases Finset.one_lt_card.mp h1lt with ⟨a, ha, b, hb, hab⟩
        exact hs ha hb hab hab
      · let g₀ : V := Classical.arbitrary V
        have hind : (⊤ : SimpleGraph V).IsIndepSet (({g₀} : Finset V) : Set V) := by
          intro x hx y hy hne
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact False.elim (hne (hx.trans hy.symm))
        simpa using hind.card_le_indepNum
    exact_mod_cast h1
  simpa [htop_indep] using
    indepNum_le_meiburgLiteralForwardSpatialTensorValue (⊤ : SimpleGraph V)

/-- **Exact Unrestricted Infinite-Dimensional Spatial Tensor-Product Collapse on Complete Graphs
(Backwards-Closed Literal Section 6.2 Formulation)**:
For every nonempty finite vertex type `V`,
`meiburgLiteralBackwardSpatialTensorValue (⊤ : SimpleGraph V) = 1`. -/
theorem meiburgLiteralBackwardSpatialTensorValue_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    meiburgLiteralBackwardSpatialTensorValue (⊤ : SimpleGraph V) = 1 := by
  rw [← meiburgLiteralForwardSpatialTensorValue_eq_backward]
  exact meiburgLiteralForwardSpatialTensorValue_top_eq_one

/-! ## Universal finite-dimensional quantum tensor-product collapse to `α(G)` on all graphs -/

section FiniteQuantumTensorCollapse

theorem inner_prodVec {dA dB : ℕ}
    (u₁ u₂ : EuclideanSpace ℂ (Fin dA)) (v₁ v₂ : EuclideanSpace ℂ (Fin dB)) :
    ⟪prodVec u₁ v₁, prodVec u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  change (∑ a : Fin dA, ∑ b : Fin dB,
    ⟪u₁.ofLp a * v₁.ofLp b, u₂.ofLp a * v₂.ofLp b⟫_ℂ) =
    (∑ a : Fin dA, ⟪u₁.ofLp a, u₂.ofLp a⟫_ℂ) *
      (∑ b : Fin dB, ⟪v₁.ofLp b, v₂.ofLp b⟫_ℂ)
  simp only [RCLike.inner_apply, map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem kronLeft_smul {dA dB : ℕ} (c : ℂ)
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    kronLeft (dB := dB) (c • T) = c • kronLeft T := by
  ext ψ ⟨a, b⟩; rfl

theorem kronRight_smul {dA dB : ℕ} (c : ℂ)
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    kronRight (dA := dA) (c • R) = c • kronRight R := by
  ext ψ ⟨a, b⟩; rfl

theorem kronLeft_eq_zero_iff {dA dB : ℕ} (hb : 0 < dB)
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    kronLeft (dB := dB) T = 0 ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, kronLeft_zero]⟩
  let b₀ : Fin dB := ⟨0, hb⟩
  let eb : EuclideanSpace ℂ (Fin dB) := EuclideanSpace.single b₀ (1 : ℂ)
  ext u a
  have h1 := congrArg (fun L => (L (prodVec u eb)).ofLp (a, b₀)) h
  rw [kronLeft_prodVec] at h1
  change (T u).ofLp a * eb.ofLp b₀ = 0 at h1
  have heb : eb.ofLp b₀ = 1 := by simp [eb]
  rw [heb, mul_one] at h1
  exact h1

theorem kronRight_eq_zero_iff {dA dB : ℕ} (ha : 0 < dA)
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    kronRight (dA := dA) R = 0 ↔ R = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, kronRight_zero]⟩
  let a₀ : Fin dA := ⟨0, ha⟩
  let ea : EuclideanSpace ℂ (Fin dA) := EuclideanSpace.single a₀ (1 : ℂ)
  ext v b
  have h1 := congrArg (fun L => (L (prodVec ea v)).ofLp (a₀, b)) h
  rw [kronRight_prodVec] at h1
  change ea.ofLp a₀ * (R v).ofLp b = 0 at h1
  have hea : ea.ofLp a₀ = 1 := by simp [ea]
  rw [hea, one_mul] at h1
  exact h1

/-- Bipartite state `η ∈ ℂ^{dA} ⊗ ℂ^{dB}` viewed as a linear map `ℂ^{dB} →ₗ[ℂ] ℂ^{dA}`. -/
def vecToLin {dA dB : ℕ} (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA) where
  toFun v := WithLp.toLp 2 (fun a => ∑ b : Fin dB, η.ofLp (a, b) * v.ofLp b)
  map_add' v₁ v₂ := by
    ext a
    change ∑ b : Fin dB, η.ofLp (a, b) * (v₁.ofLp b + v₂.ofLp b) =
      (∑ b : Fin dB, η.ofLp (a, b) * v₁.ofLp b) + ∑ b : Fin dB, η.ofLp (a, b) * v₂.ofLp b
    simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext a
    change ∑ b : Fin dB, η.ofLp (a, b) * (c * v.ofLp b) =
      c * ∑ b : Fin dB, η.ofLp (a, b) * v.ofLp b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

theorem vecToLin_smul {dA dB : ℕ} (c : ℂ) (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    vecToLin (c • η) = c • vecToLin η := by
  ext v a
  change ∑ b : Fin dB, (c * η.ofLp (a, b)) * v.ofLp b =
    c * ∑ b : Fin dB, η.ofLp (a, b) * v.ofLp b
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem vecToLin_eq_zero_iff {dA dB : ℕ} (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    vecToLin η = 0 ↔ η = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; ext v a; simp [vecToLin]⟩
  ext ⟨a, b⟩
  have h1 := congrArg (fun L : EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA) =>
    (L (EuclideanSpace.single b (1 : ℂ))).ofLp a) h
  change (∑ b' : Fin dB, η.ofLp (a, b') * (EuclideanSpace.single b (1 : ℂ)).ofLp b') = 0 at h1
  simp at h1
  exact h1

/-- Standard-basis transpose `Qᵀ` of an operator `Q` on `EuclideanSpace ℂ (Fin d)`. -/
def linTranspose {d : ℕ}
    (Q : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun v := WithLp.toLp 2 (fun b' =>
    ∑ b : Fin d, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * v.ofLp b)
  map_add' v₁ v₂ := by
    ext b'
    change ∑ b : Fin d, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * (v₁.ofLp b + v₂.ofLp b) =
      (∑ b : Fin d, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * v₁.ofLp b) +
        ∑ b : Fin d, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * v₂.ofLp b
    simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext b'
    change ∑ b : Fin d, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * (c * v.ofLp b) =
      c * ∑ b : Fin d, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * v.ofLp b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

theorem vecToLin_kron {dA dB : ℕ}
    (P : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    vecToLin ((kronLeft (dB := dB) P * kronRight (dA := dA) Q) η) =
      P.toLinearMap ∘ₗ (vecToLin η ∘ₗ linTranspose Q) := by
  ext v a
  have hLHS : ((vecToLin ((kronLeft (dB := dB) P * kronRight (dA := dA) Q) η)) v).ofLp a =
      ∑ b : Fin dB, ((kronLeft (dB := dB) P (kronRight (dA := dA) Q η)).ofLp (a, b)) *
        v.ofLp b := rfl
  rw [hLHS]
  have hentry : ∀ b : Fin dB, (kronLeft (dB := dB) P (kronRight (dA := dA) Q η)).ofLp (a, b) =
      ∑ a' : Fin dA, (∑ b' : Fin dB, η.ofLp (a', b') *
        (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b) *
        (P (EuclideanSpace.single a' (1 : ℂ))).ofLp a := by
    intro b
    rw [kronLeft_apply_ofLp, clm_apply_ofLp_eq_sum P (sliceLeft b (kronRight (dA := dA) Q η)) a]
    refine Finset.sum_congr rfl fun a' _ => ?_
    congr 1
    change (kronRight (dA := dA) Q η).ofLp (a', b) = _
    rw [kronRight_apply_ofLp, clm_apply_ofLp_eq_sum Q (sliceRight a' η) b]
    rfl
  simp_rw [hentry]
  change _ = (P (vecToLin η (linTranspose Q v))).ofLp a
  rw [clm_apply_ofLp_eq_sum P (vecToLin η (linTranspose Q v)) a]
  have hvec : ∀ a' : Fin dA, (vecToLin η (linTranspose Q v)).ofLp a' =
      ∑ b' : Fin dB, η.ofLp (a', b') *
        (∑ b : Fin dB, (Q (EuclideanSpace.single b' (1 : ℂ))).ofLp b * v.ofLp b) :=
    fun _ => rfl
  simp_rw [hvec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Schmidt / matrix rank `rank(vecToLin η)` of a bipartite vector `η ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
def matRank {dA dB : ℕ} (η : EuclideanSpace ℂ (Fin dA × Fin dB)) : ℕ :=
  Module.finrank ℂ (LinearMap.range (vecToLin η))

theorem matRank_eq_zero_iff {dA dB : ℕ} (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    matRank η = 0 ↔ η = 0 := by
  unfold matRank
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot, vecToLin_eq_zero_iff]

private lemma range_smul_eq {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] {c : ℂ} (hc : c ≠ 0) (L : E₁ →ₗ[ℂ] E₂) :
    LinearMap.range (c • L) = LinearMap.range L := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.smul_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨c • x, map_smul L c x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨c⁻¹ • x, ?_⟩
    rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private def midRange {dA dB : ℕ}
    (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin dA)) :=
  LinearMap.range (vecToLin η ∘ₗ linTranspose Q)

private lemma midRange_le {dA dB : ℕ}
    (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    midRange Q η ≤ LinearMap.range (vecToLin η) := by
  rintro y ⟨x, rfl⟩
  exact ⟨linTranspose Q x, rfl⟩

private lemma finrank_midRange_le {dA dB : ℕ}
    (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    Module.finrank ℂ (midRange Q η) ≤ matRank η :=
  Submodule.finrank_mono (midRange_le Q η)

private lemma matRank_smul_kron_le_mid {dA dB : ℕ} (c : ℂ)
    (P : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    matRank (c • ((kronLeft (dB := dB) P * kronRight (dA := dA) Q) η)) ≤
      Module.finrank ℂ (midRange Q η) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, (matRank_eq_zero_iff 0).mpr rfl]
    exact Nat.zero_le _
  · unfold matRank
    rw [vecToLin_smul, vecToLin_kron, range_smul_eq hc, LinearMap.range_comp]
    exact Submodule.finrank_map_le P.toLinearMap (midRange Q η)

theorem matRank_smul_kron_le {dA dB : ℕ} (c : ℂ)
    (P : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    matRank (c • ((kronLeft (dB := dB) P * kronRight (dA := dA) Q) η)) ≤ matRank η :=
  (matRank_smul_kron_le_mid c P Q η).trans (finrank_midRange_le Q η)

/-- Key rank-rigidity lemma: if `c_h • (P_h ⊗ Q_h) η` preserves `matRank η` while the cross
action `c_{g,h} • (P_g ⊗ Q_h) η = 0` (`c_{g,h} ≠ 0`), then `range(vecToLin η ∘ Q_hᵀ) =
range(vecToLin η)` forces `P_g ∘ vecToLin η = 0`, whence `c_g • (P_g ⊗ Q_g) η = 0`. -/
private lemma smul_kron_eq_zero_of_cross_zero_of_matRank_eq {dA dB : ℕ}
    {cg ch cgh : ℂ} (hcgh : cgh ≠ 0)
    {Pg Ph : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {Qg Qh : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    {η : EuclideanSpace ℂ (Fin dA × Fin dB)}
    (hcross : cgh • ((kronLeft (dB := dB) Pg * kronRight (dA := dA) Qh) η) = 0)
    (hrank_h : matRank (ch • ((kronLeft (dB := dB) Ph * kronRight (dA := dA) Qh) η)) =
      matRank η) :
    cg • ((kronLeft (dB := dB) Pg * kronRight (dA := dA) Qg) η) = 0 := by
  have hmid_eq : midRange Qh η = LinearMap.range (vecToLin η) := by
    refine Submodule.eq_of_le_of_finrank_eq (midRange_le Qh η) ?_
    have hle := matRank_smul_kron_le_mid ch Ph Qh η
    rw [hrank_h] at hle
    exact le_antisymm (finrank_midRange_le Qh η) hle
  have hcross' : (kronLeft (dB := dB) Pg * kronRight (dA := dA) Qh) η = 0 :=
    (smul_eq_zero.mp hcross).resolve_left hcgh
  have hlin0 : Pg.toLinearMap ∘ₗ (vecToLin η ∘ₗ linTranspose Qh) = 0 := by
    rw [← vecToLin_kron]
    exact (vecToLin_eq_zero_iff _).mpr hcross'
  have hPg_on_range : Pg.toLinearMap ∘ₗ vecToLin η = 0 := by
    ext v a
    have hmem : vecToLin η v ∈ midRange Qh η := by
      rw [hmid_eq]
      exact ⟨v, rfl⟩
    rcases hmem with ⟨w, hw⟩
    change (Pg.toLinearMap (vecToLin η v)).ofLp a = 0
    rw [← hw]
    have hz := congrArg (fun L : EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA) =>
      (L w).ofLp a) hlin0
    exact hz
  have hgg0 : (kronLeft (dB := dB) Pg * kronRight (dA := dA) Qg) η = 0 := by
    apply (vecToLin_eq_zero_iff _).mp
    rw [vecToLin_kron, ← LinearMap.comp_assoc, hPg_on_range, LinearMap.zero_comp]
  rw [hgg0, smul_zero]

/-- Equivalence of Algorithm-1 backwards closure and Section 6.2 forward closure for **every**
finite-dimensional quantum tensor-product model on `EuclideanSpace ℂ (Fin dA × Fin dB)`
satisfying `IsLiteralMixedCoreValid G op`. -/
theorem literalMixed_finiteTensor_backward_iff_forward {V : Type*} {dA dB : ℕ}
    {G : SimpleGraph V}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    (hcore : IsLiteralMixedCoreValid G op) :
    IsBackwardFinalClosed G op ↔ IsForwardFinalClosed G op := by
  classical
  by_cases hd : dA = 0 ∨ dB = 0
  · have hU0 : ∀ g h : V, op.U g h = 0 := by
      intro g h
      ext ψ ⟨a, b⟩
      rcases hd with rfl | rfl
      · exact Fin.elim0 a
      · exact Fin.elim0 b
    constructor <;> intro _ <;>
      exact ⟨fun g => by simp [hU0 g g], fun g h _ => by simp [hU0 g h]⟩
  · push Not at hd
    have hdA : 0 < dA := Nat.pos_of_ne_zero hd.1
    have hdB : 0 < dB := Nat.pos_of_ne_zero hd.2
    have hpolar : ∀ g : V,
        ∃ (ω : ℂ) (P : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
          (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)),
          ‖ω‖ = 1 ∧ star P = P ∧ star Q = Q ∧ A g = ω • P ∧ B g = ω • Q := by
      intro g
      have hL0 : op.U_L g = 0 ↔ A g = 0 := by
        rw [hUL g]; exact kronLeft_eq_zero_iff hdB (A g)
      have hR0 : op.U_R g = 0 ↔ B g = 0 := by
        rw [hUR g]; exact kronRight_eq_zero_iff hdA (B g)
      have hzero_iff : A g = 0 ↔ B g = 0 := by
        rw [← hL0, ← hR0]
        refine ⟨fun hL => ?_, fun hR => ?_⟩
        · calc
            op.U_R g = op.U_R g * (op.S * op.S) := by rw [hcore.swap_sq, mul_one]
            _ = (op.U_R g * op.S) * op.S := (mul_assoc _ _ _).symm
            _ = (op.S * op.U_L g) * op.S := by rw [← hcore.swap_intertwine g]
            _ = 0 := by rw [hL, mul_zero, zero_mul]
        · calc
            op.U_L g = (op.S * op.S) * op.U_L g := by rw [hcore.swap_sq, one_mul]
            _ = op.S * (op.S * op.U_L g) := mul_assoc _ _ _
            _ = op.S * (op.U_R g * op.S) := by rw [hcore.swap_intertwine g]
            _ = 0 := by rw [hR, zero_mul, mul_zero]
      refine polarize_positive_bilin hzero_iff fun u v => ?_
      let T := op.U_L g * star (op.U_R g)
      have hT_pos : T.IsPositive := by
        simpa [T, ContinuousLinearMap.le_def] using (hcore.mixed_le g).1
      have hT_sa : star T = T := hT_pos.isSelfAdjoint
      let z := prodVec u v
      have hTz : T z = prodVec (A g u) ((star (B g)) v) := by
        dsimp only [T, z]
        rw [hUL g, hUR g, kronRight_star, mul_apply_eq_comp,
            kronRight_prodVec, kronLeft_prodVec]
      have hinner : ⟪z, T z⟫_ℂ = ⟪u, A g u⟫_ℂ * starRingEnd ℂ ⟪v, B g v⟫_ℂ := by
        rw [hTz, inner_prodVec]
        congr 1
        rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (B g v) v]
      have him : (⟪z, T z⟫_ℂ).im = 0 := inner_self_im_eq_zero_of_selfAdjoint hT_sa z
      have hsym : ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ := by
        nth_rw 2 [← hT_sa]; rw [star_eq_adjoint, adjoint_inner_right]
      have hre : 0 ≤ (⟪z, T z⟫_ℂ).re := by
        have := hT_pos.re_inner_nonneg_left z; simpa [hsym] using this
      rw [hinner] at him hre
      exact ⟨him, hre⟩
    choose ω P Q hω_norm hP_sa hQ_sa hA_eq hB_eq using hpolar
    have hstarU_eq : ∀ g h : V,
        star (op.U g h) = ((starRingEnd ℂ (ω g * ω h)) ^ 2) • op.U g h := by
      intro g h
      have hU_eq : op.U g h =
          (ω g * ω h) • (kronLeft (dB := dB) (P g) * kronRight (dA := dA) (Q h)) := by
        rw [hcore.prod_eq g h, hUL g, hUR h, hA_eq g, hB_eq h,
            kronLeft_smul, kronRight_smul, smul_mul_smul_comm]
      have hunit : (starRingEnd ℂ (ω g * ω h)) * (ω g * ω h) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul,
            hω_norm g, hω_norm h]; norm_num
      rw [hU_eq, star_smul]
      simp only [star_mul, kronRight_star, kronLeft_star,
        hP_sa g, hQ_sa h, kronRight_mul_kronLeft, smul_smul]
      have hsc : star (ω h) * star (ω g) = (starRingEnd ℂ (ω g * ω h)) ^ 2 * (ω g * ω h) := by
        have h1 : star (ω h) * star (ω g) = starRingEnd ℂ (ω g * ω h) := by
          change starRingEnd ℂ (ω h) * starRingEnd ℂ (ω g) = _
          rw [map_mul, mul_comm]
        rw [h1, sq, mul_assoc, hunit, mul_one]
      rw [hsc]
    have hF_sa := hcore.final_selfAdjoint
    have hF_id := hcore.final_idem
    have hterm_iff : ∀ g h : V,
        (op.F * star (op.U g h) * op.F * op.U g h * op.F =
          star (op.U g h) * op.F * op.U g h) ↔
        (op.F * op.U g h * op.F * star (op.U g h) * op.F =
          op.U g h * op.F * star (op.U g h)) := by
      intro g h
      let c : ℂ := (starRingEnd ℂ (ω g * ω h)) ^ 2
      have hc_ne : c ≠ 0 := by
        dsimp only [c]
        refine pow_ne_zero 2 ?_
        intro h0
        have := congrArg norm h0
        rw [RCLike.norm_conj, norm_mul, hω_norm g, hω_norm h, mul_one, norm_zero] at this
        exact one_ne_zero this
      have hb_iff : (op.F * star (op.U g h) * op.F * op.U g h * op.F =
          star (op.U g h) * op.F * op.U g h) ↔
          (op.F * star (op.U g h) * op.F = star (op.U g h) * op.F) := by
        simpa [star_star] using proj_conj_eq_iff hF_sa hF_id (star (op.U g h))
      rw [hb_iff, proj_conj_eq_iff hF_sa hF_id (op.U g h), hstarU_eq g h]
      simp only [mul_smul_comm, smul_mul_assoc]
      exact ⟨fun h1 => smul_right_injective _ hc_ne h1, fun h2 => by rw [h2]⟩
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun g => (hterm_iff g g).mp (h1 g),
        fun g h hadj => (hterm_iff g h).mp (h2 g h hadj)⟩,
      fun ⟨h1, h2⟩ => ⟨fun g => (hterm_iff g g).mpr (h1 g),
        fun g h hadj => (hterm_iff g h).mpr (h2 g h hadj)⟩⟩

/-- **Universal Finite-Dimensional Quantum Tensor-Product Upper Bound Under Literal Section 6.2**:
For **every** finite simple graph `G : SimpleGraph V`, **every** `dA, dB : ℕ`, and **every**
quantum tensor-product operator model `U_L g = kronLeft (A g)`, `U_R h = kronRight (B h)` on
`EuclideanSpace ℂ (Fin dA × Fin dB)` satisfying **either** `IsMeiburgLiteralForwardNPO G op`
**or** `IsMeiburgLiteralBackwardNPO G op` (with arbitrary operators `A_g, B_h, S, D, F`),
every achievable objective eigenvalue satisfies `lam ≤ G.indepNum` (`= α(G)`). -/
theorem literalMixed_finiteTensor_eigenvalue_le_indepNum {V : Type*} [Fintype V]
    {dA dB : ℕ}
    (G : SimpleGraph V)
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    (hvalid : IsMeiburgLiteralForwardNPO G op ∨ IsMeiburgLiteralBackwardNPO G op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ (G.indepNum : ℝ) := by
  classical
  have hright : HasRightEigenvalue (objectiveOp op) lam :=
    (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam
  rcases hright with rfl | ⟨hpos, ψ₀, hψ₀, hMψ₀⟩
  · exact Nat.cast_nonneg _
  · by_cases hV : IsEmpty V
    · exfalso
      have : IsEmpty V := hV
      have hM0 : objectiveOp op = 0 := by
        unfold objectiveOp
        simp
      rw [hM0, zero_apply] at hMψ₀
      exact hψ₀ ((smul_eq_zero.mp hMψ₀.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr hpos.ne'))
    · have : Nonempty V := not_isEmpty_iff.mp hV
      have hindep_pos : 0 < G.indepNum := by
        let g₀ : V := Classical.arbitrary V
        have h1 : G.IsIndepSet (({g₀} : Finset V) : Set V) := by
          intro x hx y hy hne
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact False.elim (hne (hx.trans hy.symm))
        have hle : 1 ≤ G.indepNum := by simpa using h1.card_le_indepNum
        omega
      have hindep_pos_real : (0 : ℝ) < (G.indepNum : ℝ) := Nat.cast_pos.mpr hindep_pos
      by_cases hd : dA = 0 ∨ dB = 0
      · exfalso
        apply hψ₀
        ext ⟨a, b⟩
        rcases hd with rfl | rfl
        · exact Fin.elim0 a
        · exact Fin.elim0 b
      · push Not at hd
        have hdA : 0 < dA := Nat.pos_of_ne_zero hd.1
        have hdB : 0 < dB := Nat.pos_of_ne_zero hd.2
        have hcore : IsLiteralMixedCoreValid G op := hvalid.elim And.left And.left
        have hfwd : IsForwardFinalClosed G op := by
          rcases hvalid with ⟨_, hf⟩ | ⟨_, hb⟩
          · exact hf
          · exact (literalMixed_finiteTensor_backward_iff_forward hUL hUR hcore).mp hb
        have hpolar : ∀ g : V,
            ∃ (ω : ℂ) (P : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
              (Q : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)),
              ‖ω‖ = 1 ∧ star P = P ∧ star Q = Q ∧ A g = ω • P ∧ B g = ω • Q := by
          intro g
          have hL0 : op.U_L g = 0 ↔ A g = 0 := by
            rw [hUL g]; exact kronLeft_eq_zero_iff hdB (A g)
          have hR0 : op.U_R g = 0 ↔ B g = 0 := by
            rw [hUR g]; exact kronRight_eq_zero_iff hdA (B g)
          have hzero_iff : A g = 0 ↔ B g = 0 := by
            rw [← hL0, ← hR0]
            refine ⟨fun hL => ?_, fun hR => ?_⟩
            · calc
                op.U_R g = op.U_R g * (op.S * op.S) := by rw [hcore.swap_sq, mul_one]
                _ = (op.U_R g * op.S) * op.S := (mul_assoc _ _ _).symm
                _ = (op.S * op.U_L g) * op.S := by rw [← hcore.swap_intertwine g]
                _ = 0 := by rw [hL, mul_zero, zero_mul]
            · calc
                op.U_L g = (op.S * op.S) * op.U_L g := by rw [hcore.swap_sq, one_mul]
                _ = op.S * (op.S * op.U_L g) := mul_assoc _ _ _
                _ = op.S * (op.U_R g * op.S) := by rw [hcore.swap_intertwine g]
                _ = 0 := by rw [hR, zero_mul, mul_zero]
          refine polarize_positive_bilin hzero_iff fun u v => ?_
          let T := op.U_L g * star (op.U_R g)
          have hT_pos : T.IsPositive := by
            simpa [T, ContinuousLinearMap.le_def] using (hcore.mixed_le g).1
          have hT_sa : star T = T := hT_pos.isSelfAdjoint
          let z := prodVec u v
          have hTz : T z = prodVec (A g u) ((star (B g)) v) := by
            dsimp only [T, z]
            rw [hUL g, hUR g, kronRight_star, mul_apply_eq_comp,
                kronRight_prodVec, kronLeft_prodVec]
          have hinner : ⟪z, T z⟫_ℂ = ⟪u, A g u⟫_ℂ * starRingEnd ℂ ⟪v, B g v⟫_ℂ := by
            rw [hTz, inner_prodVec]
            congr 1
            rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (B g v) v]
          have him : (⟪z, T z⟫_ℂ).im = 0 := inner_self_im_eq_zero_of_selfAdjoint hT_sa z
          have hsym : ⟪T z, z⟫_ℂ = ⟪z, T z⟫_ℂ := by
            nth_rw 2 [← hT_sa]; rw [star_eq_adjoint, adjoint_inner_right]
          have hre : 0 ≤ (⟪z, T z⟫_ℂ).re := by
            have := hT_pos.re_inner_nonneg_left z; simpa [hsym] using this
          rw [hinner] at him hre
          exact ⟨him, hre⟩
        choose ω P Q hω_norm hP_sa hQ_sa hA_eq hB_eq using hpolar
        have hU_eq : ∀ g h : V,
            op.U g h = (ω g * ω h) •
              (kronLeft (dB := dB) (P g) * kronRight (dA := dA) (Q h)) := by
          intro g h
          rw [hcore.prod_eq g h, hUL g, hUR h, hA_eq g, hB_eq h,
              kronLeft_smul, kronRight_smul, smul_mul_smul_comm]
        have hPQ_eq_T : ∀ g : V,
            kronLeft (dB := dB) (P g) * kronRight (dA := dA) (Q g) =
              op.U_L g * star (op.U_R g) := by
          intro g
          rw [hUL g, hUR g, kronRight_star, hA_eq g, hB_eq g, star_smul, hQ_sa g,
              kronLeft_smul, kronRight_smul, smul_mul_smul_comm]
          have hmul1 : ω g * star (ω g) = 1 := by
            change ω g * starRingEnd ℂ (ω g) = 1
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm g]; norm_num
          rw [hmul1, one_smul]
        have hnormU : ∀ g : V, ‖op.U g g‖ ≤ 1 := by
          intro g
          rw [hU_eq g g, hPQ_eq_T g, norm_smul, norm_mul, hω_norm g, one_mul, one_mul]
          exact norm_le_one_of_nonneg_le_one (hcore.mixed_le g).1 (hcore.mixed_le g).2
        have hmatRank_U_le : ∀ (g h : V) (η : EuclideanSpace ℂ (Fin dA × Fin dB)),
            matRank (op.U g h η) ≤ matRank η := by
          intro g h η
          rw [hU_eq g h, smul_apply]
          exact matRank_smul_kron_le (ω g * ω h) (P g) (Q h) η
        have hFD : op.F * op.D = op.D :=
          (proj_le_iff_mul_eq hcore.diag_selfAdjoint hcore.diag_idem
            hcore.final_selfAdjoint hcore.final_idem).mp hcore.diag_le_final
        have hF_of_D : ∀ {η : EuclideanSpace ℂ (Fin dA × Fin dB)}, op.D η = η → op.F η = η := by
          intro η hDη
          calc
            op.F η = op.F (op.D η) := by rw [hDη]
            _ = (op.F * op.D) η := rfl
            _ = op.D η := by rw [hFD]
            _ = η := hDη
        have hDU_of_D : ∀ {η : EuclideanSpace ℂ (Fin dA × Fin dB)},
            op.D η = η → ∀ g : V, op.D (op.U g g η) = op.U g g η := by
          intro η hDη g
          have hcl : op.D * op.U g g * op.D = op.U g g * op.D :=
            (proj_conj_eq_iff hcore.diag_selfAdjoint hcore.diag_idem (op.U g g)).mp
              (hcore.diag_closed g)
          calc
            op.D (op.U g g η) = (op.D * op.U g g * op.D) η := by
                  simp only [mul_apply_eq_comp, hDη]
            _ = (op.U g g * op.D) η := by rw [hcl]
            _ = op.U g g η := by simp only [mul_apply_eq_comp, hDη]
        have hM_of_D : ∀ {η : EuclideanSpace ℂ (Fin dA × Fin dB)},
            op.D η = η → objectiveOp op η = ∑ g : V, op.U g g η := by
          intro η hDη
          unfold objectiveOp
          simp only [mul_apply_eq_comp, hDη, sum_apply, map_sum, hDU_of_D hDη]
        have hUadj_zero : ∀ {η : EuclideanSpace ℂ (Fin dA × Fin dB)},
            op.D η = η → ∀ g h : V, G.Adj g h → op.U g h η = 0 := by
          intro η hDη g h hadj
          have hFη : op.F η = η := hF_of_D hDη
          have hFU0 : op.F * op.U g h * op.D = 0 :=
            (confusable_orth_iff hcore.diag_selfAdjoint hcore.diag_idem
              hcore.final_selfAdjoint (op.U g h)).mp (hcore.confusable_orth g h hadj)
          have hFU_cl : op.F * op.U g h * op.F = op.U g h * op.F :=
            (proj_conj_eq_iff hcore.final_selfAdjoint hcore.final_idem (op.U g h)).mp
              (hfwd.2 g h hadj)
          calc
            op.U g h η = (op.U g h * op.F) η := by rw [mul_apply_eq_comp, hFη]
            _ = (op.F * op.U g h * op.F) η := by rw [← hFU_cl]
            _ = (op.F * op.U g h * op.D) η := by simp only [mul_apply_eq_comp, hFη, hDη]
            _ = 0 := by rw [hFU0, zero_apply]
        have hcard_indep : ∀ {η : EuclideanSpace ℂ (Fin dA × Fin dB)},
            op.D η = η → η ≠ 0 →
            (Finset.univ.filter (fun g : V => matRank (op.U g g η) = matRank η)).card ≤
              G.indepNum := by
          intro η hDη hη_ne
          have hr_ne : matRank η ≠ 0 := fun h0 => hη_ne ((matRank_eq_zero_iff η).mp h0)
          let Sη := Finset.univ.filter (fun g : V => matRank (op.U g g η) = matRank η)
          have hind : G.IsIndepSet (Sη : Set V) := by
            intro g hg h hh _ hadj
            simp only [Sη, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg hh
            have hcross : (ω g * ω h) •
                ((kronLeft (dB := dB) (P g) * kronRight (dA := dA) (Q h)) η) = 0 := by
              rw [← smul_apply, ← hU_eq g h]
              exact hUadj_zero hDη g h hadj
            have hω_ne : ω g * ω h ≠ 0 := by
              intro h0
              have := congrArg norm h0
              rw [norm_mul, hω_norm g, hω_norm h, mul_one, norm_zero] at this
              exact one_ne_zero this
            have hrank_h : matRank ((ω h * ω h) •
                ((kronLeft (dB := dB) (P h) * kronRight (dA := dA) (Q h)) η)) = matRank η := by
              rw [← smul_apply, ← hU_eq h h]
              exact hh
            have hgg0 : op.U g g η = 0 := by
              rw [hU_eq g g, smul_apply]
              exact smul_kron_eq_zero_of_cross_zero_of_matRank_eq hω_ne hcross hrank_h
            rw [hgg0, (matRank_eq_zero_iff 0).mpr rfl] at hg
            exact hr_ne hg.symm
          exact hind.card_le_indepNum
        let genSet : ℕ → Set (EuclideanSpace ℂ (Fin dA × Fin dB)) :=
          fun k => {η | op.D η = η ∧ matRank η ≤ k}
        let rankSub : ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin dA × Fin dB)) :=
          fun k => Submodule.span ℂ (genSet k)
        have hrankSub_zero : rankSub 0 = ⊥ := by
          dsimp only [rankSub]
          rw [Submodule.span_eq_bot]
          rintro η ⟨_, hr0⟩
          exact (matRank_eq_zero_iff η).mp (Nat.eq_zero_of_le_zero hr0)
        have hDψ₀ : op.D ψ₀ = ψ₀ := by
          have h1 : op.D ((lam : ℂ) • ψ₀) = (lam : ℂ) • ψ₀ := by
            rw [← hMψ₀, ← mul_apply_eq_comp]
            have hDD : op.D * objectiveOp op = objectiveOp op := by
              unfold objectiveOp
              rw [← mul_assoc, ← mul_assoc, hcore.diag_idem]
            rw [hDD]
          rw [map_smul] at h1
          exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') h1
        have hex : ∃ k : ℕ, ψ₀ ∈ rankSub k :=
          ⟨matRank ψ₀, Submodule.subset_span ⟨hDψ₀, le_refl _⟩⟩
        let r : ℕ := Nat.find hex
        have hr_mem : ψ₀ ∈ rankSub r := Nat.find_spec hex
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hr_eq0 : r = 0 := by omega
          rw [hr_eq0, hrankSub_zero, Submodule.mem_bot] at hr_mem
          exact hψ₀ hr_mem
        have hr_not : ψ₀ ∉ rankSub (r - 1) :=
          Nat.find_min hex (Nat.sub_lt hr_pos zero_lt_one)
        let W : Submodule ℂ (EuclideanSpace ℂ (Fin dA × Fin dB)) := rankSub (r - 1)
        let projW : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ]
            EuclideanSpace ℂ (Fin dA × Fin dB) :=
          ContinuousLinearMap.id ℂ _ - W.starProjection
        have hprojW_zero : ∀ {w : EuclideanSpace ℂ (Fin dA × Fin dB)}, w ∈ W → projW w = 0 := by
          intro w hw
          simp [projW, Submodule.starProjection_eq_self_iff.mpr hw]
        have hprojWψ_ne : projW ψ₀ ≠ 0 := by
          intro h0
          apply hr_not
          have heq : ψ₀ = W.starProjection ψ₀ := sub_eq_zero.mp h0
          rw [heq]
          exact Submodule.starProjection_apply_mem W ψ₀
        have hW_step : ∀ {w : EuclideanSpace ℂ (Fin dA × Fin dB)},
            w ∈ W → objectiveOp op w ∈ W := by
          intro w hw
          refine Submodule.span_induction
            (p := fun x _ => objectiveOp op x ∈ W) ?_ ?_ ?_ ?_ hw
          · intro η hη
            rw [hM_of_D hη.1]
            refine Submodule.sum_mem W fun g _ => Submodule.subset_span ?_
            exact ⟨hDU_of_D hη.1 g, (hmatRank_U_le g g η).trans hη.2⟩
          · simp
          · intro x y _ _ hx hy
            rw [map_add]; exact W.add_mem hx hy
          · intro c x _ hx
            rw [map_smul]; exact W.smul_mem c hx
        have hW_pow : ∀ (n : ℕ) {w : EuclideanSpace ℂ (Fin dA × Fin dB)},
            w ∈ W → ((objectiveOp op) ^ n) w ∈ W := by
          intro n
          induction n with
          | zero => intro w hw; simpa using hw
          | succ n ihn =>
            intro w hw
            rw [pow_succ, mul_apply_eq_comp]
            exact ihn (hW_step hw)
        have hgen_pow : ∀ (n : ℕ) (η : EuclideanSpace ℂ (Fin dA × Fin dB)),
            η ∈ genSet r →
            ‖projW (((objectiveOp op) ^ n) η)‖ ≤
              ((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖η‖) := by
          intro n
          induction n with
          | zero =>
            intro η _
            simp only [pow_zero, one_apply_eq_self, one_mul]
            exact le_opNorm projW η
          | succ n ihn =>
            intro η ⟨hDη, hrη⟩
            by_cases hr_lt : matRank η < r
            · have hmemW : η ∈ W := Submodule.subset_span ⟨hDη, by omega⟩
              rw [hprojW_zero (hW_pow (n + 1) hmemW), norm_zero]
              positivity
            · have hr_eq : matRank η = r := by omega
              have hη_ne : η ≠ 0 := by
                intro h0
                rw [h0, (matRank_eq_zero_iff 0).mpr rfl] at hr_eq
                omega
              let Sη := Finset.univ.filter (fun g : V => matRank (op.U g g η) = matRank η)
              have hexpand : projW (((objectiveOp op) ^ (n + 1)) η) =
                  ∑ g ∈ Sη, projW (((objectiveOp op) ^ n) (op.U g g η)) := by
                rw [pow_succ, mul_apply_eq_comp, hM_of_D hDη, map_sum, map_sum]
                symm
                refine Finset.sum_subset (Finset.subset_univ Sη) fun g _ hg_not => ?_
                simp only [Sη, Finset.mem_filter, Finset.mem_univ, true_and] at hg_not
                have hle : matRank (op.U g g η) ≤ matRank η := hmatRank_U_le g g η
                have hmemW : op.U g g η ∈ W :=
                  Submodule.subset_span ⟨hDU_of_D hDη g, by omega⟩
                exact hprojW_zero (hW_pow n hmemW)
              rw [hexpand]
              have hterm : ∀ g ∈ Sη,
                  ‖projW (((objectiveOp op) ^ n) (op.U g g η))‖ ≤
                    ((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖η‖) := by
                intro g _
                have hU_mem : op.U g g η ∈ genSet r :=
                  ⟨hDU_of_D hDη g, (hmatRank_U_le g g η).trans hrη⟩
                have hU_norm : ‖op.U g g η‖ ≤ ‖η‖ := by
                  calc
                    ‖op.U g g η‖ ≤ ‖op.U g g‖ * ‖η‖ := le_opNorm _ _
                    _ ≤ 1 * ‖η‖ := mul_le_mul_of_nonneg_right (hnormU g) (norm_nonneg _)
                    _ = ‖η‖ := one_mul _
                calc
                  ‖projW (((objectiveOp op) ^ n) (op.U g g η))‖
                      ≤ ((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖op.U g g η‖) := ihn _ hU_mem
                  _ ≤ ((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖η‖) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hU_norm (norm_nonneg projW))
                          (by positivity)
              have hcard_le : (Sη.card : ℝ) ≤ (G.indepNum : ℝ) := by
                exact_mod_cast hcard_indep hDη hη_ne
              calc
                ‖∑ g ∈ Sη, projW (((objectiveOp op) ^ n) (op.U g g η))‖
                    ≤ ∑ g ∈ Sη, ‖projW (((objectiveOp op) ^ n) (op.U g g η))‖ :=
                      norm_sum_le _ _
                _ ≤ ∑ _g ∈ Sη, ((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖η‖) :=
                      Finset.sum_le_sum hterm
                _ = (Sη.card : ℝ) * (((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖η‖)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (G.indepNum : ℝ) * (((G.indepNum : ℝ) ^ n) * (‖projW‖ * ‖η‖)) :=
                      mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = ((G.indepNum : ℝ) ^ (n + 1)) * (‖projW‖ * ‖η‖) := by
                      rw [pow_succ']; ring
        have hψ_bound : ∃ C : ℝ, 0 ≤ C ∧
            ∀ n : ℕ, ‖projW (((objectiveOp op) ^ n) ψ₀)‖ ≤ ((G.indepNum : ℝ) ^ n) * C := by
          refine Submodule.span_induction
            (p := fun x _ => ∃ C : ℝ, 0 ≤ C ∧
              ∀ n : ℕ, ‖projW (((objectiveOp op) ^ n) x)‖ ≤ ((G.indepNum : ℝ) ^ n) * C)
            ?_ ?_ ?_ ?_ hr_mem
          · intro η hη
            exact ⟨‖projW‖ * ‖η‖, by positivity, fun n => hgen_pow n η hη⟩
          · exact ⟨0, le_refl 0, fun n => by simp⟩
          · rintro x y _ _ ⟨Cx, hCx0, hCx⟩ ⟨Cy, hCy0, hCy⟩
            refine ⟨Cx + Cy, add_nonneg hCx0 hCy0, fun n => ?_⟩
            rw [map_add, map_add]
            calc
              ‖projW (((objectiveOp op) ^ n) x) + projW (((objectiveOp op) ^ n) y)‖
                  ≤ ‖projW (((objectiveOp op) ^ n) x)‖ + ‖projW (((objectiveOp op) ^ n) y)‖ :=
                    norm_add_le _ _
              _ ≤ ((G.indepNum : ℝ) ^ n) * Cx + ((G.indepNum : ℝ) ^ n) * Cy :=
                    add_le_add (hCx n) (hCy n)
              _ = ((G.indepNum : ℝ) ^ n) * (Cx + Cy) := by ring
          · rintro c x _ ⟨Cx, hCx0, hCx⟩
            refine ⟨‖c‖ * Cx, mul_nonneg (norm_nonneg c) hCx0, fun n => ?_⟩
            rw [map_smul, map_smul, norm_smul]
            calc
              ‖c‖ * ‖projW (((objectiveOp op) ^ n) x)‖
                  ≤ ‖c‖ * (((G.indepNum : ℝ) ^ n) * Cx) :=
                    mul_le_mul_of_nonneg_left (hCx n) (norm_nonneg c)
              _ = ((G.indepNum : ℝ) ^ n) * (‖c‖ * Cx) := by ring
        rcases hψ_bound with ⟨C, _, hC⟩
        have hM_pow : ∀ n : ℕ, ((objectiveOp op) ^ n) ψ₀ = ((lam : ℂ) ^ n) • ψ₀ := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ', mul_apply_eq_comp, ihn, map_smul, hMψ₀, smul_smul, pow_succ]
        have hprojWψ_pos : 0 < ‖projW ψ₀‖ := norm_pos_iff.mpr hprojWψ_ne
        have hratio_le : lam / (G.indepNum : ℝ) ≤ 1 := by
          refine le_one_of_pow_le (C := C / ‖projW ψ₀‖) fun n => ?_
          have h1 := hC n
          rw [hM_pow n, map_smul, norm_smul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hpos.le] at h1
          rw [div_pow, div_le_div_iff₀ (pow_pos hindep_pos_real n) hprojWψ_pos]
          linarith
        exact (div_le_one hindep_pos_real).mp hratio_le

/-! ### Finite-dimensional literal Section 6.2 score sets and exact `α(G)` values -/

/-- Finite-dimensional quantum tensor-product score set across all `ℂ^{dA} ⊗ ℂ^{dB}` (`dA, dB : ℕ`)
under Meiburg's literal Section 6.2 forward-closed mixed-positivity NPO constraints
(`IsMeiburgLiteralForwardNPO`). -/
def literalForwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgLiteralForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Finite-dimensional quantum tensor-product score set across all `ℂ^{dA} ⊗ ℂ^{dB}` (`dA, dB : ℕ`)
under Meiburg's literal Section 6.2 backwards-closed mixed-positivity NPO constraints
(`IsMeiburgLiteralBackwardNPO`). -/
def literalBackwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgLiteralBackwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Finite-dimensional quantum tensor-product supremum under the literal Section 6.2
forward-closed mixed-positivity formulation (`IsMeiburgLiteralForwardNPO`). -/
def meiburgLiteralForwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (literalForwardFiniteTensorScoreSet G)

/-- Finite-dimensional quantum tensor-product supremum under the literal Section 6.2
backwards-closed mixed-positivity formulation (`IsMeiburgLiteralBackwardNPO`). -/
def meiburgLiteralBackwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (literalBackwardFiniteTensorScoreSet G)

theorem literalBackwardFiniteTensorScoreSet_eq_forward {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    literalBackwardFiniteTensorScoreSet G = literalForwardFiniteTensorScoreSet G := by
  ext lam
  change (lam = 0 ∨ _) ↔ (lam = 0 ∨ _)
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨dA, dB, A, B, op, ⟨hcore, hbwd⟩, hUL, hUR, hlam⟩
    exact ⟨dA, dB, A, B, op,
      ⟨hcore, (literalMixed_finiteTensor_backward_iff_forward hUL hUR hcore).mp hbwd⟩,
      hUL, hUR, hlam⟩
  · rintro ⟨dA, dB, A, B, op, ⟨hcore, hfwd⟩, hUL, hUR, hlam⟩
    exact ⟨dA, dB, A, B, op,
      ⟨hcore, (literalMixed_finiteTensor_backward_iff_forward hUL hUR hcore).mpr hfwd⟩,
      hUL, hUR, hlam⟩

theorem meiburgLiteralForwardFiniteTensorValue_eq_backward {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    meiburgLiteralForwardFiniteTensorValue G = meiburgLiteralBackwardFiniteTensorValue G := by
  rw [meiburgLiteralForwardFiniteTensorValue, meiburgLiteralBackwardFiniteTensorValue,
      literalBackwardFiniteTensorScoreSet_eq_forward]

theorem zero_mem_literalForwardFiniteTensorScoreSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (0 : ℝ) ∈ literalForwardFiniteTensorScoreSet G := Or.inl rfl

theorem bddAbove_literalForwardFiniteTensorScoreSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    BddAbove (literalForwardFiniteTensorScoreSet G) := by
  refine ⟨(G.indepNum : ℝ), ?_⟩
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · exact Nat.cast_nonneg _
  · exact literalMixed_finiteTensor_eigenvalue_le_indepNum G hUL hUR (Or.inl hvalid)
      hlam.toHasHermitianSqEigenvalue

theorem bddAbove_literalBackwardFiniteTensorScoreSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    BddAbove (literalBackwardFiniteTensorScoreSet G) := by
  rw [literalBackwardFiniteTensorScoreSet_eq_forward]
  exact bddAbove_literalForwardFiniteTensorScoreSet G

theorem meiburgLiteralForwardFiniteTensorValue_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    meiburgLiteralForwardFiniteTensorValue G ≤ (G.indepNum : ℝ) := by
  apply csSup_le ⟨0, zero_mem_literalForwardFiniteTensorScoreSet G⟩
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · exact Nat.cast_nonneg _
  · exact literalMixed_finiteTensor_eigenvalue_le_indepNum G hUL hUR (Or.inl hvalid)
      hlam.toHasHermitianSqEigenvalue

/-- For every nonempty finite simple graph `G : SimpleGraph V`, the `1`-dimensional maximum
independent-set witness on `EuclideanSpace ℂ (Fin 1 × Fin 1)` attains `(G.indepNum : ℝ)` under
both forward- and backwards-closed literal Section 6.2 mixed-positivity constraints. -/
theorem indepNum_mem_literalFiniteTensorScoreSets {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ∈ literalForwardFiniteTensorScoreSet G ∧
      (G.indepNum : ℝ) ∈ literalBackwardFiniteTensorScoreSet G := by
  classical
  have hsuff : (G.indepNum : ℝ) ∈ literalForwardFiniteTensorScoreSet G := by
    rcases G.exists_isNIndepSet_indepNum with ⟨s, hs_indep, hs_card⟩
    have hindep_pos : 0 < G.indepNum := by
      let g₀ : V := Classical.arbitrary V
      have h1 : G.IsIndepSet (({g₀} : Finset V) : Set V) := by
        intro x hx y hy hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact False.elim (hne (hx.trans hy.symm))
      have hle : 1 ≤ G.indepNum := by simpa using h1.card_le_indepNum
      omega
    let E₁ := EuclideanSpace ℂ (Fin 1)
    let H₁ := EuclideanSpace ℂ (Fin 1 × Fin 1)
    let A : V → (E₁ →L[ℂ] E₁) := fun g => if g ∈ s then 1 else 0
    let op : MeiburgNPOOperatorData V H₁ :=
      { U_L := fun g => kronLeft (A g)
        U_R := fun h => kronRight (A h)
        U := fun g h => kronLeft (A g) * kronRight (A h)
        S := swapBipartite 1
        D := 1
        F := 1 }
    have hUgh_zero : ∀ g h : V, G.Adj g h → op.U g h = 0 := by
      intro g h hadj
      dsimp only [op, A]
      by_cases hg : g ∈ s
      · have hh : h ∉ s := fun hh => hs_indep hg hh (G.ne_of_adj hadj) hadj
        simp [hg, hh]
      · simp [hg]
    have h01 : (0 : H₁ →L[ℂ] H₁) ≤ 1 := by
      rw [ContinuousLinearMap.le_def, sub_zero]; exact isPositive_one
    have hstar1 : star (1 : H₁ →L[ℂ] H₁) = 1 := isPositive_one.isSelfAdjoint
    have hcore : IsLiteralMixedCoreValid G op :=
      { comm := fun g h => kronRight_mul_kronLeft (A g) (A h)
        prod_eq := fun _ _ => rfl
        mixed_le := fun g => by
          dsimp only [op, A]; split_ifs <;> simp [hstar1, h01]
        swap_selfAdjoint := swapBipartite_star 1
        swap_sq := swapBipartite_sq 1
        swap_intertwine := fun g => swapBipartite_intertwine (A g)
        diag_selfAdjoint := hstar1
        diag_idem := one_mul 1
        final_selfAdjoint := hstar1
        final_idem := one_mul 1
        swap_comm_diag := by simp [op]
        swap_comm_final := by simp [op]
        diag_comm_final := rfl
        diag_le_final := le_refl _
        diag_closed := fun _ => by simp [op]
        confusable_orth := fun g h hadj => by
          rw [hUgh_zero g h hadj]; simp }
    have hfwd : IsForwardFinalClosed G op := ⟨fun _ => by simp [op], fun _ _ _ => by simp [op]⟩
    have hobj : objectiveOp op = ((G.indepNum : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
      unfold objectiveOp
      have hUgg : ∀ g : V, op.U g g = if g ∈ s then (1 : H₁ →L[ℂ] H₁) else 0 := by
        intro g
        dsimp only [op, A]
        split_ifs <;> simp
      change 1 * (∑ g : V, op.U g g) * 1 = _
      rw [one_mul, mul_one]
      simp_rw [hUgg]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun g : V => g ∈ s) = s := by
        ext g; simp
      rw [hfilt, Finset.sum_const, hs_card, nsmul_eq_ofReal_smul]
    let ψ₁ : H₁ := WithLp.toLp 2 (fun _ => (1 : ℂ))
    have hψ₁ : ψ₁ ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg WithLp.ofLp h0) (0, 0)
      change (1 : ℂ) = 0 at h1
      exact one_ne_zero h1
    have hindep_pos_real : (0 : ℝ) < (G.indepNum : ℝ) := Nat.cast_pos.mpr hindep_pos
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp op) (G.indepNum : ℝ) := by
      rw [← hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue]
      refine ⟨Or.inr ⟨hindep_pos_real, ψ₁, hψ₁, by rw [hobj, smul_apply, one_apply_eq_self]⟩, ?_⟩
      rintro mu (rfl | ⟨hmupos, v, hv, hMv⟩)
      · exact hindep_pos_real.le
      · rw [hobj, smul_apply, one_apply_eq_self] at hMv
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have h1 : mu * ‖v‖ = (G.indepNum : ℝ) * ‖v‖ := by
          calc
            mu * ‖v‖ = ‖(mu : ℂ) • v‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmupos.le]
            _ = ‖((G.indepNum : ℝ) : ℂ) • v‖ := by rw [← hMv]
            _ = (G.indepNum : ℝ) * ‖v‖ := by
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hindep_pos_real.le]
        exact le_of_eq (mul_right_cancel₀ hv_pos.ne' h1)
    exact Or.inr ⟨1, 1, A, A, op, ⟨hcore, hfwd⟩, fun _ => rfl, fun _ => rfl, hscore⟩
  refine ⟨hsuff, ?_⟩
  rwa [literalBackwardFiniteTensorScoreSet_eq_forward]

/-- **Universal Finite-Dimensional Quantum Tensor-Product Collapse to `α(G)`
(Forward-Closed Literal Section 6.2 Formulation)**:
For **every** nonempty finite simple graph `G : SimpleGraph V`, the supremum over all
finite-dimensional quantum tensor-product Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}` (`dA, dB : ℕ`) and all
quantum operator assignments (`A_g, B_h, S, D, F`) under Meiburg's literal Section 6.2
mixed-positivity condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` equals the classical single-letter
independence number `(G.indepNum : ℝ)` (`= α(G)`). -/
theorem meiburgLiteralForwardFiniteTensorValue_eq_indepNum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    meiburgLiteralForwardFiniteTensorValue G = (G.indepNum : ℝ) :=
  le_antisymm (meiburgLiteralForwardFiniteTensorValue_le_indepNum G)
    (le_csSup (bddAbove_literalForwardFiniteTensorScoreSet G)
      (indepNum_mem_literalFiniteTensorScoreSets G).1)

/-- **Universal Finite-Dimensional Quantum Tensor-Product Collapse to `α(G)`
(Backwards-Closed Literal Section 6.2 Formulation)**:
For **every** nonempty finite simple graph `G : SimpleGraph V`,
`meiburgLiteralBackwardFiniteTensorValue G = (G.indepNum : ℝ)` (`= α(G)`). -/
theorem meiburgLiteralBackwardFiniteTensorValue_eq_indepNum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    meiburgLiteralBackwardFiniteTensorValue G = (G.indepNum : ℝ) := by
  rw [← meiburgLiteralForwardFiniteTensorValue_eq_backward]
  exact meiburgLiteralForwardFiniteTensorValue_eq_indepNum G

/-- **Strict Incompleteness of Arbitrary Finite-Dimensional Quantum Tensor-Product Models on `C_5`
Under Literal Section 6.2**:
Across **all** finite bipartite dimensions `dA, dB : ℕ` and **all** quantum operator assignments
(`A_g, B_h, S, D, F`) on `ℂ^{dA} ⊗ ℂ^{dB}`, both forward- and backwards-closed literal Section 6.2
finite-dimensional quantum tensor-product suprema on `C_5 = SimpleGraph.cycleGraph 5` equal `2`
and lie strictly below `√5 ≤ Θ(C_5)`. -/
theorem meiburgLiteralFiniteTensorValues_cycleGraph5_lt_shannonCapacity :
    meiburgLiteralForwardFiniteTensorValue (SimpleGraph.cycleGraph 5) = 2 ∧
      meiburgLiteralBackwardFiniteTensorValue (SimpleGraph.cycleGraph 5) = 2 ∧
      meiburgLiteralForwardFiniteTensorValue (SimpleGraph.cycleGraph 5) <
        shannonCapacity (SimpleGraph.cycleGraph 5) ∧
      meiburgLiteralBackwardFiniteTensorValue (SimpleGraph.cycleGraph 5) <
        shannonCapacity (SimpleGraph.cycleGraph 5) := by
  have hf : meiburgLiteralForwardFiniteTensorValue (SimpleGraph.cycleGraph 5) = 2 := by
    rw [meiburgLiteralForwardFiniteTensorValue_eq_indepNum, cycleGraph5_indepNum_eq_two]
    norm_num
  have hb : meiburgLiteralBackwardFiniteTensorValue (SimpleGraph.cycleGraph 5) = 2 := by
    rw [← meiburgLiteralForwardFiniteTensorValue_eq_backward, hf]
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : (2 : ℝ) < shannonCapacity (SimpleGraph.cycleGraph 5) :=
    lt_of_lt_of_le h2_lt sqrt_five_le_shannonCapacity_cycleGraph5
  exact ⟨hf, hb, hf ▸ hlt, hb ▸ hlt⟩

end FiniteQuantumTensorCollapse

end

end TruthMines.ShannonCapacityComputability
