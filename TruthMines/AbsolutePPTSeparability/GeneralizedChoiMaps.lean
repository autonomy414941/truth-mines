import TruthMines.AbsolutePPTSeparability.GeneralizedChoiDefs
import TruthMines.AbsolutePPTSeparability.TwoQutritPurity

/-!
# All Positive Generalized Choi Maps Fail to Detect Entanglement in Two-Qutrit `APPT` States

Resolves the open problem posed by S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute
Separability Determined by the Partial Transpose?"*, *Quantum Inf. Comput.* **15** (2015),
0694–0720 (`arXiv:1405.5853v3`, Section 5.3 & Section 7 "Outlook"), proving that **every**
positive Cho–Kye–Lee generalized Choi map `Φ_{b, c}` (`IsPositiveGeneralizedChoiParam b c`,
including the entire exposed curved boundary `(b + c - 1)^2 ≤ b * c`) satisfies
`((id_3 ⊗ Φ_{b, c})(ρ)).PosSemidef` for every two-qutrit state `ρ ∈ APPT_{3, 3}`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

private theorem idTensorGeneralizedChoi_sphere_posSemidef
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : b + c ≤ 2)
    (hsphere : (2 - b - c) ^ 2 + b ^ 2 + c ^ 2 = 2)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hρ : IsAbsolutelyPPT ρ) :
    (idTensorGeneralizedChoi b c ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨idTensorGeneralizedChoi_isHermitian b c hρ.1.1.1, fun v => ?_⟩
  have him0 : (star v ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v).im = 0 := by
    have hherm := idTensorGeneralizedChoi_isHermitian b c hρ.1.1.1
    have hconj : star (star v ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v) =
        star v ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hsr : star (idTensorGeneralizedChoi b c ρ s r) =
          idTensorGeneralizedChoi b c ρ r s := congrFun (congrFun hherm r) s
      rw [hsr]; ring
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  by_cases hv0 : (∑ r : Fin 3 × Fin 3, Complex.normSq (v r)) = 0
  · have hall : ∀ r, v r = 0 := fun r =>
      Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => Complex.normSq_nonneg _).mp
          hv0 r (Finset.mem_univ r))
    have hv_eq : v = 0 := funext hall
    simp [hv_eq]
  · have hv_pos : 0 < ∑ r : Fin 3 × Fin 3, Complex.normSq (v r) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _) (Ne.symm hv0)
    let nv : ℝ := Real.sqrt (∑ r : Fin 3 × Fin 3, Complex.normSq (v r))
    have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hv_pos
    let v_unit : Fin 3 × Fin 3 → ℂ := fun r => ((nv⁻¹ : ℝ) : ℂ) * v r
    have hv_unit_norm : (∑ r : Fin 3 × Fin 3, Complex.normSq (v_unit r)) = 1 := by
      simp only [v_unit, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      dsimp [nv]
      rw [← sq, inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    let W := idTensorGeneralizedChoi c b (projVec v_unit)
    have ⟨hW_tr, hW_frob⟩ := dual_witness_trace_and_frob_le hb hc habc hsphere hv_unit_norm
    have hW_herm : W.IsHermitian :=
      idTensorGeneralizedChoi_isHermitian c b (projVec_posSemidef v_unit).1
    have hpurity : (ρ * ρ).trace.re ≤ (17 : ℝ) / 121 :=
      (twoQutrit_purity_le_of_isAbsolutelyPPT hρ).2
    let Idx := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
    let A0 : Idx → ℂ := fun p => ρ p.1 p.2 - if p.1 = p.2 then ((1 : ℂ) / 9) else 0
    let B0 : Idx → ℂ := fun p => W p.1 p.2 - if p.1 = p.2 then ((1 : ℂ) / 9) else 0
    have hHerm_frob : ∀ {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ},
        M.IsHermitian → M.trace = 1 →
        (∑ p : Idx, Complex.normSq (M p.1 p.2 - if p.1 = p.2 then ((1 : ℂ) / 9) else 0)) =
          (M * M).trace.re - (1 : ℝ) / 9 := by
      intro M hMh hMt
      have hMf : (M * M).trace.re = ∑ p : Idx, Complex.normSq (M p.1 p.2) := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
        have hq := congrFun (congrFun hMh p₂) p₁
        simp only [Matrix.conjTranspose_apply] at hq
        rw [← hq]; simp [Complex.normSq_apply]
      have hMtr_re : (∑ q : Fin 3 × Fin 3, (M q q).re) = 1 := by
        have := congrArg Complex.re hMt
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
      rw [hMf]
      have hpt : ∀ p : Idx,
          Complex.normSq (M p.1 p.2 - if p.1 = p.2 then ((1 : ℂ) / 9) else 0) =
            Complex.normSq (M p.1 p.2) -
              (if p.1 = p.2 then ((2 : ℝ) / 9) * (M p.1 p.2).re - ((1 : ℝ) / 81) else 0) := by
        intro p
        by_cases hp : p.1 = p.2
        · simp [hp, Complex.normSq_apply]; ring
        · simp [hp, Complex.normSq_apply]
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hdiag_sum : (∑ p : Idx,
          if p.1 = p.2 then ((2 : ℝ) / 9) * (M p.1 p.2).re - ((1 : ℝ) / 81) else 0) =
          (1 : ℝ) / 9 := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ q : Fin 3 × Fin 3,
            (∑ q' : Fin 3 × Fin 3,
              if q = q' then ((2 : ℝ) / 9) * (M q q').re - ((1 : ℝ) / 81) else 0) =
            ((2 : ℝ) / 9) * (M q q).re - ((1 : ℝ) / 81) := fun q => by
          rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hqq'; simp [Ne.symm hqq']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hMtr_re, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      linarith
    have hA0_norm : (∑ p : Idx, Complex.normSq (A0 p)) = (ρ * ρ).trace.re - (1 : ℝ) / 9 :=
      hHerm_frob hρ.1.1.1 hρ.1.2
    have hB0_norm : (∑ p : Idx, Complex.normSq (B0 p)) = (W * W).trace.re - (1 : ℝ) / 9 :=
      hHerm_frob hW_herm hW_tr
    have hpair_eq : (ρ * W).trace.re =
        (1 : ℝ) / 9 + (∑ p : Idx, A0 p * star (B0 p)).re := by
      have h1 : (ρ * W).trace.re = (∑ p : Idx, ρ p.1 p.2 * star (W p.1 p.2)).re := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        have hq : star (W q₁ q₂) = W q₂ q₁ := congrFun (congrFun hW_herm q₂) q₁
        rw [hq]
      rw [h1]
      have hρ_re : (∑ q : Fin 3 × Fin 3, (ρ q q).re) = 1 := by
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re hρ.1.2
      have hW_re : (∑ q : Fin 3 × Fin 3, (W q q).re) = 1 := by
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re hW_tr
      simp only [A0, B0, Complex.re_sum]
      have hpt : ∀ p : Idx,
          ((ρ p.1 p.2 - if p.1 = p.2 then ((1 : ℂ) / 9) else 0) *
            star (W p.1 p.2 - if p.1 = p.2 then ((1 : ℂ) / 9) else 0)).re =
          (ρ p.1 p.2 * star (W p.1 p.2)).re -
            if p.1 = p.2 then
              ((1 : ℝ) / 9) * (ρ p.1 p.2).re + ((1 : ℝ) / 9) * (W p.1 p.2).re - ((1 : ℝ) / 81)
            else 0 := by
        intro p
        by_cases hp : p.1 = p.2
        · simp [hp, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        · simp [hp, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hdiag : (∑ p : Idx,
          if p.1 = p.2 then
            ((1 : ℝ) / 9) * (ρ p.1 p.2).re + ((1 : ℝ) / 9) * (W p.1 p.2).re - ((1 : ℝ) / 81)
          else 0) = (1 : ℝ) / 9 := by
        rw [Fintype.sum_prod_type]
        have h2 : ∀ q : Fin 3 × Fin 3,
            (∑ q' : Fin 3 × Fin 3,
              if q = q' then
                ((1 : ℝ) / 9) * (ρ q q').re + ((1 : ℝ) / 9) * (W q q').re - ((1 : ℝ) / 81)
              else 0) =
            ((1 : ℝ) / 9) * (ρ q q).re + ((1 : ℝ) / 9) * (W q q).re - ((1 : ℝ) / 81) := fun q => by
          rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hqq'; simp [Ne.symm hqq']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hρ_re, hW_re, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num
      linarith
    have hcs := complex_frob_re_sq_le (Finset.univ : Finset Idx) A0 B0
    have hB_nn : 0 ≤ (W * W).trace.re - (1 : ℝ) / 9 := by
      rw [← hB0_norm]; exact Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
    rw [hA0_norm, hB0_norm] at hcs
    have hprod_bound : ((∑ p : Idx, A0 p * star (B0 p)).re) ^ 2 < ((1 : ℝ) / 9) ^ 2 := by
      have h1 : ((ρ * ρ).trace.re - (1 : ℝ) / 9) * ((W * W).trace.re - (1 : ℝ) / 9) ≤
          ((32 : ℝ) / 1089) * ((7 : ℝ) / 18) :=
        mul_le_mul (by linarith) (by linarith) hB_nn (by norm_num)
      have h2 : ((32 : ℝ) / 1089) * ((7 : ℝ) / 18) < ((1 : ℝ) / 9) ^ 2 := by norm_num
      linarith
    have habs_lt : |(∑ p : Idx, A0 p * star (B0 p)).re| ≤ (1 : ℝ) / 9 := by
      have := sq_le_sq.mp hprod_bound.le
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)] using this
    have hunit_nn : 0 ≤ (star v_unit ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v_unit).re := by
      rw [idTensorGeneralizedChoi_duality b c ρ v_unit]
      change 0 ≤ (ρ * W).trace.re
      rw [hpair_eq]
      linarith [(abs_le.mp habs_lt).1]
    have hscale : (star v ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v).re =
        nv ^ 2 * (star v_unit ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v_unit).re := by
      have hc : star v ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v =
          ((nv ^ 2 : ℝ) : ℂ) * (star v_unit ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v_unit) := by
        simp only [v_unit, dotProduct, Matrix.mulVec, Pi.star_apply, star_mul,
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        have hnv_ne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv_pos.ne'
        push_cast
        field_simp [hnv_ne]
      have hre := congrArg Complex.re hc
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      exact hre
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, him0, and_true]
    rw [hscale]
    exact mul_nonneg (sq_nonneg nv) hunit_nn

/-- **Resolution of Arunachalam–Johnston–Russo's Open Generalized Choi Map Problem**
(`arXiv:1405.5853v3`, *Quantum Inf. Comput.* **15** (2015), Section 5.3 & Section 7):
every positive Cho–Kye–Lee generalized Choi map `Φ_{b, c}` (`IsPositiveGeneralizedChoiParam b c`,
including the entire exposed curved boundary `(b + c - 1)^2 ≤ b * c`) fails to detect entanglement
in any two-qutrit absolutely PPT state `ρ ∈ APPT_{3, 3}`: `(id_3 ⊗ Φ_{b, c})(ρ)` is positive
semidefinite. -/
theorem twoQutrit_generalizedChoi_posSemidef_of_isAbsolutelyPPT
    {b c : ℝ} (hbc : IsPositiveGeneralizedChoiParam b c)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hρ : IsAbsolutelyPPT ρ) :
    (idTensorGeneralizedChoi b c ρ).PosSemidef := by
  rcases hbc with ⟨hb, hc, habc, hreg⟩
  by_cases hzero : b = 0 ∧ c = 0
  · rw [hzero.1, hzero.2]
    exact idTensorGeneralizedChoi_zero_zero_posSemidef hρ.1.1
  · let θ : ℝ := b - Real.sqrt (b * c) + c
    have hsq_bc : Real.sqrt (b * c) ^ 2 = b * c := Real.sq_sqrt (mul_nonneg hb hc)
    have hθ_pos : 0 < θ := by
      have hdiff : θ = (Real.sqrt b - Real.sqrt c) ^ 2 + Real.sqrt (b * c) := by
        dsimp [θ]
        rw [Real.sqrt_mul hb]
        nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hc]
      by_cases hprod0 : b * c = 0
      · rcases mul_eq_zero.mp hprod0 with hb0 | hc0
        · have hc_pos : 0 < c := lt_of_le_of_ne hc fun h => hzero ⟨hb0, h.symm⟩
          dsimp [θ]; rw [hb0, zero_mul, Real.sqrt_zero]; linarith
        · have hb_pos : 0 < b := lt_of_le_of_ne hb fun h => hzero ⟨h.symm, hc0⟩
          dsimp [θ]; rw [hc0, mul_zero, Real.sqrt_zero]; linarith
      · have hbc_pos : 0 < b * c := lt_of_le_of_ne (mul_nonneg hb hc) (Ne.symm hprod0)
        have : 0 < Real.sqrt (b * c) := Real.sqrt_pos.mpr hbc_pos
        nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt c), hdiff]
    have hθ_le_one : θ ≤ 1 := by
      rcases hreg with hle1 | hell
      · have : 0 ≤ Real.sqrt (b * c) := Real.sqrt_nonneg _
        dsimp [θ]; linarith
      · have hprod_le : (b - Real.sqrt (b * c) + c - 1) *
            (b + Real.sqrt (b * c) + c - 1) ≤ 0 := by
          nlinarith [hell, hsq_bc]
        by_cases hsum_gt : 1 < b + Real.sqrt (b * c) + c
        · have hfac_pos : 0 < b + Real.sqrt (b * c) + c - 1 := by linarith
          have : b - Real.sqrt (b * c) + c - 1 ≤ 0 :=
            nonpos_of_mul_nonpos_left hprod_le hfac_pos
          dsimp [θ]; linarith
        · have : 0 ≤ Real.sqrt (b * c) := Real.sqrt_nonneg _
          dsimp [θ]; linarith
    let bStar : ℝ := b / θ
    let cStar : ℝ := c / θ
    have hbStar_nn : 0 ≤ bStar := div_nonneg hb hθ_pos.le
    have hcStar_nn : 0 ≤ cStar := div_nonneg hc hθ_pos.le
    have hsqrt_star : Real.sqrt (bStar * cStar) = Real.sqrt (b * c) / θ := by
      have h1 : bStar * cStar = (b * c) / (θ ^ 2) := by dsimp [bStar, cStar]; ring
      rw [h1, Real.sqrt_div (mul_nonneg hb hc), Real.sqrt_sq hθ_pos.le]
    have hstar_eq1 : bStar - Real.sqrt (bStar * cStar) + cStar = 1 := by
      have hne : θ ≠ 0 := hθ_pos.ne'
      have hnum : b - Real.sqrt (b * c) + c = θ := rfl
      calc bStar - Real.sqrt (bStar * cStar) + cStar
          = (b - Real.sqrt (b * c) + c) / θ := by
              rw [hsqrt_star]; dsimp [bStar, cStar]; ring
        _ = 1 := by rw [hnum, div_self hne]
    have hsqrt_star_le1 : Real.sqrt (bStar * cStar) ≤ 1 := by
      have h2am : 2 * Real.sqrt (bStar * cStar) ≤ bStar + cStar := by
        have hsq : 0 ≤ (Real.sqrt bStar - Real.sqrt cStar) ^ 2 := sq_nonneg _
        rw [Real.sqrt_mul hbStar_nn]
        nlinarith [Real.sq_sqrt hbStar_nn, Real.sq_sqrt hcStar_nn, hsq]
      linarith [hstar_eq1, h2am]
    have habc_star : bStar + cStar ≤ 2 := by
      linarith [hstar_eq1, hsqrt_star_le1]
    have hsphere_star : (2 - bStar - cStar) ^ 2 + bStar ^ 2 + cStar ^ 2 = 2 := by
      have hsq_s : Real.sqrt (bStar * cStar) ^ 2 = bStar * cStar :=
        Real.sq_sqrt (mul_nonneg hbStar_nn hcStar_nn)
      have hbc_ell : (bStar + cStar - 1) ^ 2 = bStar * cStar := by
        have : bStar + cStar - 1 = Real.sqrt (bStar * cStar) := by linarith [hstar_eq1]
        rw [this, hsq_s]
      nlinarith [hbc_ell]
    have hdecomp : idTensorGeneralizedChoi b c ρ =
        ((1 - θ : ℝ) : ℂ) • idTensorGeneralizedChoi 0 0 ρ +
          (θ : ℂ) • idTensorGeneralizedChoi bStar cStar ρ := by
      ext ⟨i, p⟩ ⟨j, q⟩
      have hb_eq : b = θ * bStar := by dsimp [bStar]; rw [mul_div_cancel₀ _ hθ_pos.ne']
      have hc_eq : c = θ * cStar := by dsimp [cStar]; rw [mul_div_cancel₀ _ hθ_pos.ne']
      simp only [idTensorGeneralizedChoi, generalizedChoiMap, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hpq : p = q <;> simp only [hpq, ↓reduceIte]
      · rw [hb_eq, hc_eq]; push_cast; ring
      · push_cast; ring
    rw [hdecomp]
    have h0_psd := idTensorGeneralizedChoi_zero_zero_posSemidef hρ.1.1
    have hS_psd := idTensorGeneralizedChoi_sphere_posSemidef hbStar_nn hcStar_nn
      habc_star hsphere_star hρ
    have h1θ_c : (0 : ℂ) ≤ ((1 - θ : ℝ) : ℂ) := by
      rw [Complex.le_def]; simp [sub_nonneg.mpr hθ_le_one]
    have hθ_c : (0 : ℂ) ≤ (θ : ℂ) := by
      rw [Complex.le_def]; simp [hθ_pos.le]
    exact (h0_psd.smul h1θ_c).add (hS_psd.smul hθ_c)

end TruthMines.AbsolutePPTSeparability
