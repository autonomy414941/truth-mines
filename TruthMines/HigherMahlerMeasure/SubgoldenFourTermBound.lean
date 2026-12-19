import TruthMines.HigherMahlerMeasure.NewtonGirardEdgeIdentity
import TruthMines.HigherMahlerMeasure.SchurDilogIdentity
import TruthMines.HigherMahlerMeasure.TrinomialMomentBound

/-!
# Subgolden Four-or-More-Term Bound and Unconditional Settlement of Remark 17

This module establishes the strict inequality
`intHigherMahlerMeasure 2 (X^2 - X - 1) < intHigherMahlerMeasure 2 P₀`
for all subgolden unbalanced non-trinomials (`1 < M(P₀) < φ`, `1 ≤ k`, `2 * k < P₀.natDegree`,
`|P₀.coeff 0| = |P₀.leadingCoeff| = 1`, two-sided edge gap `k`, `|a - b| ≤ 1`, `1 ≤ |a + b|`,
and `4 ≤ ∑ (P₀.coeff j)^2`), completing the unconditional proof of the `m_2` minimum over
`ℤ[X] \ {± X^n}` at `X^2 - X - 1` (Remark 17, p. 267 of M. N. Lalín and K. Sinha,
*Ramanujan J.* **26** (2011), 257–294), its exact golden-family equality characterization
`± (X^{2k} ± X^k - 1) X^m`, and the sharp non-reciprocal even-moment inequality
`m_{2h}(P) ≥ m_2(X^2 - X - 1)^h` (`h ≥ 1`, Theorem 4).
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset MeasureTheory

/-! ## Section 1: Tight certified rational upper bound `m_2(X^2 - X - 1) < 30737 / 100000` -/

private lemma realDilog_le_three_term_add_geom {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    realDilog w ≤ w + w ^ 2 / 4 + w ^ 3 / 9 + w ^ 4 / (16 * (1 - w)) := by
  have hsum := summable_realDilog_term (by rw [abs_of_nonneg hw0]; exact hw1.le)
  rw [realDilog, ← hsum.sum_add_tsum_nat_add 3]
  have hpref :
      (∑ i ∈ Finset.range 3, w ^ (i + 1) / ((i + 1 : ℝ) ^ 2)) =
        w + w ^ 2 / 4 + w ^ 3 / 9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hpref]
  have hshift : Summable (fun k : ℕ ↦ w ^ (k + 3 + 1) / (((k + 3 : ℕ) + 1 : ℝ) ^ 2)) :=
    (summable_nat_add_iff 3).2 hsum
  have hgeom : Summable (fun k : ℕ ↦ (w ^ 4 / 16) * w ^ k) :=
    (summable_geometric_of_lt_one hw0 hw1).mul_left (w ^ 4 / 16)
  have hterm : ∀ k : ℕ,
      w ^ (k + 3 + 1) / (((k + 3 : ℕ) + 1 : ℝ) ^ 2) ≤ (w ^ 4 / 16) * w ^ k := by
    intro k
    have hden : (16 : ℝ) ≤ (((k + 3 : ℕ) + 1 : ℝ) ^ 2) := by
      have hk : (4 : ℝ) ≤ ((k + 3 : ℕ) + 1 : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hpow : w ^ (k + 3 + 1) = w ^ 4 * w ^ k := by ring
    rw [hpow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have htail := hshift.tsum_le_tsum hterm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hw0 hw1] at htail
  have hrw : (w ^ 4 / 16) * (1 - w)⁻¹ = w ^ 4 / (16 * (1 - w)) := by
    have h1w : 1 - w ≠ 0 := by linarith
    field_simp [h1w]
  linarith

/-- Tight rational upper bound `intHigherMahlerMeasure 2 (X^2 - X - 1) < 30737 / 100000`. -/
theorem intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_30737 :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < (30737 : ℝ) / 100000 := by
  rw [intHigherMahlerMeasure_two_X_sq_sub_X_sub_one]
  have hφ_gt : (161803 : ℝ) / 100000 < Real.goldenRatio := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hφ_lt : Real.goldenRatio < (1618035 : ℝ) / 1000000 := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hexp_lb : (1618035 : ℝ) / 1000000 < Real.exp ((481215 : ℝ) / 1000000) := by
    have hsum_le := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 481215 / 1000000) 7
    have hpoly : (1618035 : ℝ) / 1000000 <
        ∑ i ∈ Finset.range 7, ((481215 : ℝ) / 1000000) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    exact hpoly.trans_le hsum_le
  have hlog_lt : Real.log Real.goldenRatio < (481215 : ℝ) / 1000000 :=
    (Real.log_lt_iff_lt_exp Real.goldenRatio_pos).mpr (hφ_lt.trans hexp_lb)
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog_sq_lt : (Real.log Real.goldenRatio) ^ 2 < ((481215 : ℝ) / 1000000) ^ 2 :=
    pow_lt_pow_left₀ hlog_lt hlog_pos.le (by omega)
  have hw_nonneg : 0 ≤ Real.goldenRatio⁻¹ ^ 4 := by positivity
  have hw_lt : Real.goldenRatio⁻¹ ^ 4 < (14590 : ℝ) / 100000 := by
    have hpow4 : ((161803 : ℝ) / 100000) ^ 4 < Real.goldenRatio ^ 4 :=
      pow_lt_pow_left₀ hφ_gt (by norm_num) (by omega)
    have hφ4_gt : (100000 : ℝ) / 14590 < Real.goldenRatio ^ 4 := by
      norm_num at hpow4
      linarith
    have hinv : (Real.goldenRatio ^ 4)⁻¹ < ((100000 : ℝ) / 14590)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hφ4_gt
    rw [inv_pow]
    norm_num at hinv
    linarith
  have hdilog_le1 : realDilog (Real.goldenRatio⁻¹ ^ 4) ≤ realDilog ((14590 : ℝ) / 100000) :=
    realDilog_mono hw_nonneg hw_lt.le (by norm_num)
  have hdilog_le2 :=
    realDilog_le_three_term_add_geom (w := (14590 : ℝ) / 100000) (by norm_num) (by norm_num)
  norm_num at hlog_sq_lt hdilog_le2
  linarith

/-! ## Section 2: Reversal-symmetrized Cauchy–Schwarz inequality for low-mode convolutions -/

private lemma sum_Ico_reflect (k : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.Ico 1 k, f (k - r)) = ∑ r ∈ Finset.Ico 1 k, f r := by
  refine Finset.sum_nbij (fun r ↦ k - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Ico] at hr ⊢
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
    dsimp at heq
    omega
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_Ico] at hr
    refine ⟨k - r, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Ico]; omega
    · dsimp; omega
  · intro _ _; rfl

/-- **Reversal-Symmetrized Cauchy–Schwarz Inequality**: for every `1 ≤ k` and real sequences
`ψ, h : ℕ → ℝ`, setting `E := ∑ r ∈ Ico 1 k, (ψ r)^2`, `H := ∑ r ∈ Ico 1 k, (h r)^2`,
`σ := ∑ r ∈ Ico 1 k, h r * h (k - r)`, and `dh := ∑ r ∈ Ico 1 k, ((r : ℝ) / k) * ψ r * h (k - r)`,
we have `|σ| ≤ H`, `dh^2 ≤ E * H`, and the sharper coupled bound
`2 * dh^2 ≤ E * (H + √(H^2 - σ^2))`. -/
theorem reversal_symmetrized_cauchy_schwarz {k : ℕ} (hk : 1 ≤ k) (ψ h : ℕ → ℝ) :
    let E := ∑ r ∈ Finset.Ico 1 k, (ψ r) ^ 2
    let H := ∑ r ∈ Finset.Ico 1 k, (h r) ^ 2
    let σ := ∑ r ∈ Finset.Ico 1 k, h r * h (k - r)
    let dh := ∑ r ∈ Finset.Ico 1 k, ((r : ℝ) / k) * ψ r * h (k - r)
    |σ| ≤ H ∧ dh ^ 2 ≤ E * H ∧ 2 * dh ^ 2 ≤ E * (H + Real.sqrt (H ^ 2 - σ ^ 2)) := by
  intro E H σ dh
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hH_nonneg : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH_rev : (∑ r ∈ Finset.Ico 1 k, (h (k - r)) ^ 2) = H :=
    sum_Ico_reflect k (fun r ↦ (h r) ^ 2)
  have hE_rev : (∑ r ∈ Finset.Ico 1 k, (ψ (k - r)) ^ 2) = E :=
    sum_Ico_reflect k (fun r ↦ (ψ r) ^ 2)
  have hσ_sq : σ ^ 2 ≤ H ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 k) h (fun r ↦ h (k - r))
    rw [hH_rev] at hcs
    dsimp [σ, H]
    linarith [show H * H = H ^ 2 by ring]
  have hσ_abs : |σ| ≤ H := abs_le.mpr (abs_le_of_sq_le_sq' hσ_sq hH_nonneg)
  let u : ℕ → ℝ := fun r ↦ ((r : ℝ) / k) * ψ r
  have hu_le : (∑ r ∈ Finset.Ico 1 k, (u r) ^ 2) ≤ E := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hr_le : (r : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hr.2.le)
    have hr_nn : 0 ≤ (r : ℝ) / k := by positivity
    dsimp [u]
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr_nn hr_le)
  have hdh_cs : dh ^ 2 ≤ E * H := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 k) u (fun r ↦ h (k - r))
    rw [hH_rev] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hu_le hH_nonneg)
  -- Symmetrized / antisymmetrized decomposition
  let up : ℕ → ℝ := fun r ↦ (u r + u (k - r)) / 2
  let um : ℕ → ℝ := fun r ↦ (u r - u (k - r)) / 2
  let vp : ℕ → ℝ := fun r ↦ (h (k - r) + h r) / 2
  let vm : ℕ → ℝ := fun r ↦ (h (k - r) - h r) / 2
  have hdh_split : dh =
      (∑ r ∈ Finset.Ico 1 k, up r * vp r) + ∑ r ∈ Finset.Ico 1 k, um r * vm r := by
    have hrev_dh : dh = ∑ r ∈ Finset.Ico 1 k, u (k - r) * h r := by
      have h1 := sum_Ico_reflect k (fun r ↦ u r * h (k - r))
      refine h1.symm.trans (Finset.sum_congr rfl fun r hr ↦ ?_)
      rw [Finset.mem_Ico] at hr
      have hk_sub : k - (k - r) = r := by omega
      rw [hk_sub]
    have hhalf : dh = (1 / 2) * (dh + ∑ r ∈ Finset.Ico 1 k, u (k - r) * h r) := by
      rw [← hrev_dh]; ring
    rw [hhalf]
    dsimp [dh, u, up, um, vp, vm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hvp_sq : (∑ r ∈ Finset.Ico 1 k, (vp r) ^ 2) = (H + σ) / 2 := by
    have h1 : ∀ r, (vp r) ^ 2 = ((h (k - r)) ^ 2 + (h r) ^ 2 + 2 * (h r * h (k - r))) / 4 :=
      fun r ↦ by dsimp [vp]; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hH_rev]
    dsimp [H, σ]; ring
  have hvm_sq : (∑ r ∈ Finset.Ico 1 k, (vm r) ^ 2) = (H - σ) / 2 := by
    have h1 : ∀ r, (vm r) ^ 2 = ((h (k - r)) ^ 2 + (h r) ^ 2 - 2 * (h r * h (k - r))) / 4 :=
      fun r ↦ by dsimp [vm]; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hH_rev]
    dsimp [H, σ]; ring
  have hpoint_wt : ∀ r ∈ Finset.Ico 1 k,
      ((r : ℝ) / k) ^ 2 + (((k - r : ℕ) : ℝ) / k) ^ 2 ≤ 1 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hsub_cast : (((k - r : ℕ) : ℝ)) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr.2.le
    rw [hsub_cast]
    set t : ℝ := (r : ℝ) / k
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hr.2.le)
    have h1mt : ((k : ℝ) - (r : ℝ)) / k = 1 - t := by
      dsimp [t]; field_simp [hk_pos.ne']
    rw [h1mt]
    nlinarith
  have hup_le : (∑ r ∈ Finset.Ico 1 k, (up r) ^ 2) ≤ E / 2 := by
    have hterm : ∀ r ∈ Finset.Ico 1 k, (up r) ^ 2 ≤ ((ψ r) ^ 2 + (ψ (k - r)) ^ 2) / 4 := by
      intro r hr
      have hw := hpoint_wt r hr
      dsimp [up, u]
      have hcs2 :
          (((r : ℝ) / k) * ψ r + (((k - r : ℕ) : ℝ) / k) * ψ (k - r)) ^ 2 ≤
            (((r : ℝ) / k) ^ 2 + (((k - r : ℕ) : ℝ) / k) ^ 2) *
              ((ψ r) ^ 2 + (ψ (k - r)) ^ 2) := by
        nlinarith [sq_nonneg (((r : ℝ) / k) * ψ (k - r) - (((k - r : ℕ) : ℝ) / k) * ψ r)]
      have hle1 := hcs2.trans (mul_le_of_le_one_left (by positivity) hw)
      linarith
    calc
      (∑ r ∈ Finset.Ico 1 k, (up r) ^ 2)
        ≤ ∑ r ∈ Finset.Ico 1 k, ((ψ r) ^ 2 + (ψ (k - r)) ^ 2) / 4 := Finset.sum_le_sum hterm
      _ = (E + E) / 4 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib, hE_rev]; rfl
      _ = E / 2 := by ring
  have hum_le : (∑ r ∈ Finset.Ico 1 k, (um r) ^ 2) ≤ E / 2 := by
    have hterm : ∀ r ∈ Finset.Ico 1 k, (um r) ^ 2 ≤ ((ψ r) ^ 2 + (ψ (k - r)) ^ 2) / 4 := by
      intro r hr
      have hw := hpoint_wt r hr
      dsimp [um, u]
      have hcs2 :
          (((r : ℝ) / k) * ψ r - (((k - r : ℕ) : ℝ) / k) * ψ (k - r)) ^ 2 ≤
            (((r : ℝ) / k) ^ 2 + (((k - r : ℕ) : ℝ) / k) ^ 2) *
              ((ψ r) ^ 2 + (ψ (k - r)) ^ 2) := by
        nlinarith [sq_nonneg (((r : ℝ) / k) * ψ (k - r) + (((k - r : ℕ) : ℝ) / k) * ψ r)]
      have hle1 := hcs2.trans (mul_le_of_le_one_left (by positivity) hw)
      linarith
    calc
      (∑ r ∈ Finset.Ico 1 k, (um r) ^ 2)
        ≤ ∑ r ∈ Finset.Ico 1 k, ((ψ r) ^ 2 + (ψ (k - r)) ^ 2) / 4 := Finset.sum_le_sum hterm
      _ = (E + E) / 4 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib, hE_rev]; rfl
      _ = E / 2 := by ring
  set Sp : ℝ := ∑ r ∈ Finset.Ico 1 k, up r * vp r
  set Sm : ℝ := ∑ r ∈ Finset.Ico 1 k, um r * vm r
  have hHp_nn : 0 ≤ (H + σ) / 2 := by linarith [(abs_le.mp hσ_abs).1]
  have hHm_nn : 0 ≤ (H - σ) / 2 := by linarith [(abs_le.mp hσ_abs).2]
  have hSp_sq : Sp ^ 2 ≤ (E / 2) * ((H + σ) / 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 k) up vp
    rw [hvp_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hup_le hHp_nn)
  have hSm_sq : Sm ^ 2 ≤ (E / 2) * ((H - σ) / 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 k) um vm
    rw [hvm_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hum_le hHm_nn)
  have hprod_sq : (4 * (Sp * Sm)) ^ 2 ≤ (E * Real.sqrt (H ^ 2 - σ ^ 2)) ^ 2 := by
    have hdiff_nn : 0 ≤ H ^ 2 - σ ^ 2 := by linarith
    have hrhs_eq : (E * Real.sqrt (H ^ 2 - σ ^ 2)) ^ 2 = E ^ 2 * (H ^ 2 - σ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hdiff_nn]
    rw [hrhs_eq]
    calc
      (4 * (Sp * Sm)) ^ 2 = 16 * (Sp ^ 2 * Sm ^ 2) := by ring
      _ ≤ 16 * (((E / 2) * ((H + σ) / 2)) * ((E / 2) * ((H - σ) / 2))) := by
          gcongr
      _ = E ^ 2 * (H ^ 2 - σ ^ 2) := by ring
  have hprod_le : 4 * (Sp * Sm) ≤ E * Real.sqrt (H ^ 2 - σ ^ 2) :=
    (abs_le_of_sq_le_sq' hprod_sq (by positivity)).2
  refine ⟨hσ_abs, hdh_cs, ?_⟩
  rw [hdh_split]
  calc
    2 * (Sp + Sm) ^ 2 = 2 * Sp ^ 2 + 2 * Sm ^ 2 + 4 * (Sp * Sm) := by ring
    _ ≤ 2 * ((E / 2) * ((H + σ) / 2)) + 2 * ((E / 2) * ((H - σ) / 2)) +
        E * Real.sqrt (H ^ 2 - σ ^ 2) := by linarith
    _ = E * (H + Real.sqrt (H ^ 2 - σ ^ 2)) := by ring

/-! ## Section 3: Real-symmetry of `powerSum`, `conjOuterPoly`, and `truncExpSeq` for `ℤ[X]` -/

private lemma diskRoot_conj (α : ℂ) :
    diskRoot (starRingEnd ℂ α) = starRingEnd ℂ (diskRoot α) := by
  unfold diskRoot
  rw [RingHomIsometric.norm_map]
  by_cases h : ‖α‖ ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- For every integer polynomial `P₀ : ℤ[X]`, all disk-reflected root power sums
`powerSum d lam n` of `p = P₀.map (Int.castRingHom ℂ)` are real (`conj = self`). -/
theorem powerSum_conj_of_intPoly (P₀ : ℤ[X]) (n : ℕ) :
    let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
    let d : ℕ := p.natDegree
    let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots p j)
    starRingEnd ℂ (powerSum d lam n) = powerSum d lam n := by
  intro p d lam
  by_cases hp : p = 0
  · have hd0 : d = 0 := by dsimp [d]; simp [hp]
    have hempty : (Finset.univ : Finset (Fin d)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (by rw [Fin.isEmpty_iff]; exact hd0)
    simp [powerSum, hempty]
  · have hp_conj : p.map (starRingEnd ℂ) = p := by
      ext j
      rw [Polynomial.coeff_map]
      dsimp only [p]
      rw [Polynomial.coeff_map]
      exact map_intCast (starRingEnd ℂ) (P₀.coeff j)
    have hfac : p = C p.leadingCoeff * reflectedRootPoly d (polyRoots p) :=
      eq_C_leadingCoeff_mul_prod_polyRoots hp
    have hfac_conj : p = C (starRingEnd ℂ p.leadingCoeff) *
        reflectedRootPoly d (fun j ↦ starRingEnd ℂ (polyRoots p j)) := by
      have hm := congr_arg (Polynomial.map (starRingEnd ℂ)) hfac
      rw [hp_conj, Polynomial.map_mul, Polynomial.map_C] at hm
      conv_lhs => rw [hm]
      congr 1
      dsimp [reflectedRootPoly]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hlc_conj_ne : starRingEnd ℂ p.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hlc_ne
    have hroots1 : p.roots = Finset.univ.val.map (polyRoots p) := by
      conv_lhs => rw [hfac]
      rw [Polynomial.roots_C_mul _ hlc_ne, roots_reflectedRootPoly]
    have hroots2 : p.roots = Finset.univ.val.map (fun j ↦ starRingEnd ℂ (polyRoots p j)) := by
      conv_lhs => rw [hfac_conj]
      rw [Polynomial.roots_C_mul _ hlc_conj_ne, roots_reflectedRootPoly]
    have hmset_eq : Finset.univ.val.map (fun j ↦ starRingEnd ℂ (polyRoots p j)) =
        Finset.univ.val.map (polyRoots p) := hroots2.symm.trans hroots1
    have hps_mset : powerSum d lam n =
        (((Finset.univ.val.map (polyRoots p)).map diskRoot).map (fun w : ℂ ↦ w ^ n)).sum := by
      show (Finset.univ.val.map fun j ↦ (diskRoot (polyRoots p j)) ^ n).sum = _
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    rw [hps_mset, map_multiset_sum, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    have hcomp :
        (((starRingEnd ℂ ∘ fun w : ℂ ↦ w ^ n) ∘ diskRoot) ∘ polyRoots p) =
          (((fun w : ℂ ↦ w ^ n) ∘ diskRoot) ∘ fun j ↦ starRingEnd ℂ (polyRoots p j)) := by
      ext j
      change starRingEnd ℂ ((diskRoot (polyRoots p j)) ^ n) =
        (diskRoot (starRingEnd ℂ (polyRoots p j))) ^ n
      rw [map_pow, diskRoot_conj]
    rw [hcomp, ← Multiset.map_map ((fun w : ℂ ↦ w ^ n) ∘ diskRoot), hmset_eq,
      Multiset.map_map (fun w : ℂ ↦ w ^ n) diskRoot]

/-- For every integer polynomial `P₀ : ℤ[X]`, all coefficients of `conjOuterPoly d lam` are real. -/
theorem conjOuterPoly_coeff_conj_of_intPoly (P₀ : ℤ[X]) (m : ℕ) :
    let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
    let d : ℕ := p.natDegree
    let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots p j)
    starRingEnd ℂ ((conjOuterPoly d lam).coeff m) = (conjOuterPoly d lam).coeff m := by
  intro p d lam
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [conjOuterPoly_coeff, outerPoly_coeff_zero]
      · have hng := mul_conjOuterPoly_coeff_newtonGirard d lam hm_pos
        have hm_ne : ((m : ℂ)) ≠ 0 := by exact_mod_cast hm_pos.ne'
        have hconj := congr_arg (starRingEnd ℂ) hng
        rw [map_mul, map_natCast, map_neg, map_sum] at hconj
        have hsum_eq :
            (∑ x ∈ Finset.range m,
              (starRingEnd ℂ) ((starRingEnd ℂ) (powerSum d lam (x + 1)) *
                (conjOuterPoly d lam).coeff (m - (x + 1)))) =
            ∑ x ∈ Finset.range m,
              (starRingEnd ℂ) (powerSum d lam (x + 1)) *
                (conjOuterPoly d lam).coeff (m - (x + 1)) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_lt : m - (s + 1) < m := by
            have := Finset.mem_range.mp hs; omega
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            powerSum_conj_of_intPoly P₀ (s + 1), ih (m - (s + 1)) hs_lt]
        rw [hsum_eq, ← hng] at hconj
        exact mul_left_cancel₀ hm_ne hconj

/-- For every integer polynomial `P₀ : ℤ[X]`, all entries of `truncExpSeq d lam` are real. -/
theorem truncExpSeq_conj_of_intPoly (P₀ : ℤ[X]) (m : ℕ) :
    let p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
    let d : ℕ := p.natDegree
    let lam : Fin d → ℂ := fun j ↦ diskRoot (polyRoots p j)
    starRingEnd ℂ (truncExpSeq d lam m) = truncExpSeq d lam m := by
  intro p d lam
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · have hrec := mul_truncExpSeq_eq_sum d lam hm_pos
        have hm_ne : ((m : ℂ)) ≠ 0 := by exact_mod_cast hm_pos.ne'
        have hconj := congr_arg (starRingEnd ℂ) hrec
        rw [map_mul, map_natCast, map_sum] at hconj
        have hsum_eq :
            (∑ s ∈ Finset.range m,
              starRingEnd ℂ (truncConjPowerSum d lam (s + 1) *
                truncExpSeq d lam (m - (s + 1)))) =
            ∑ s ∈ Finset.range m,
              truncConjPowerSum d lam (s + 1) * truncExpSeq d lam (m - (s + 1)) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_lt : m - (s + 1) < m := by
            have := Finset.mem_range.mp hs; omega
          rw [map_mul, ih (m - (s + 1)) hs_lt]
          congr 1
          unfold truncConjPowerSum
          split_ifs with hc
          · rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
            exact (powerSum_conj_of_intPoly P₀ (s + 1)).symm
          · simp
        rw [hsum_eq, ← hrec] at hconj
        exact mul_left_cancel₀ hm_ne hconj

/-! ## Section 4: Unimodular Parseval–Toeplitz autocorrelation and Subcase A1 (`3 ≤ |a + b|`) -/

private lemma circleAverage_holomorphic_zero_at_origin {G : ℂ → ℂ}
    (hcont : ContinuousOn G (Metric.closedBall 0 1))
    (hdiff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ G z)
    (h0 : G 0 = 0) :
    circleAverage G 0 1 = 0 := by
  have hcont' : ContinuousOn G (Metric.closedBall 0 |1|) := by rwa [abs_one]
  have hdiff' : ∀ z ∈ Metric.ball (0 : ℂ) |1| \ (∅ : Set ℂ), DifferentiableAt ℂ G z := by
    intro z hz
    rw [abs_one, Set.sdiff_empty] at hz
    exact hdiff z hz
  rw [circleAverage_of_differentiable_on_off_countable Set.countable_empty hcont' hdiff', h0]

private lemma circleAverage_conj_eq {G : ℂ → ℂ}
    (hcont : Continuous fun θ : ℝ ↦ G (circleMap 0 1 θ)) :
    circleAverage (fun z ↦ starRingEnd ℂ (G z)) 0 1 =
      starRingEnd ℂ (circleAverage G 0 1) := by
  simp only [Real.circleAverage_def, Complex.real_smul]
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  simpa using ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)))

private lemma circleAverage_re_of_continuous {G : ℂ → ℂ}
    (hcont : Continuous fun θ : ℝ ↦ G (circleMap 0 1 θ)) :
    circleAverage (fun z ↦ (G z).re) 0 1 = (circleAverage G 0 1).re := by
  simp only [Real.circleAverage_def, smul_eq_mul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa using (Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)))

/-- **Unimodular Parseval–Toeplitz Autocorrelation Inequality**: if `F, R : ℂ → ℂ` are continuous on
`closedBall 0 1` and differentiable on `ball 0 1`, `1 ≤ k`, `1 < S`, `q : ℕ → ℝ` has `q 0 = 1`,
`F z = (∑ m ∈ range (k + 1), (q m : ℂ) * z^m) + z^(k + 1) * R z` on `closedBall 0 1`, and
`‖F z‖ = S` on `‖z‖ = 1`, then
`(∑ m ∈ Ico 1 k, (q m)^2) + (S^2 / (S^2 - 1)) * (q k)^2 ≤ S^2 - 1`. -/
theorem unimodular_parseval_toeplitz {F R : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    {S : ℝ} (hS : 1 < S) {q : ℕ → ℝ} (hq0 : q 0 = 1)
    (hF_cont : ContinuousOn F (Metric.closedBall 0 1))
    (_hF_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F z)
    (hR_cont : ContinuousOn R (Metric.closedBall 0 1))
    (hR_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R z)
    (hdecomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F z = (∑ m ∈ Finset.range (k + 1), ((q m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * R z)
    (hunimod : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = S) :
    (∑ m ∈ Finset.Ico 1 k, (q m) ^ 2) + (S ^ 2 / (S ^ 2 - 1)) * (q k) ^ 2 ≤ S ^ 2 - 1 := by
  let P : ℂ[X] := ∑ m ∈ Finset.range (k + 1), C ((q m : ℝ) : ℂ) * X ^ m
  have hP_eval : ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (k + 1), ((q m : ℝ) : ℂ) * z ^ m := by
    intro z; dsimp [P]; rw [Polynomial.eval_finsetSum]; simp
  have hP_deg : P.natDegree ≤ k := by
    dsimp [P]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun m hm ↦ ?_⟩
    exact Polynomial.natDegree_C_mul_X_pow_le _ _ |>.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hP_coeff : ∀ m ∈ Finset.range (k + 1), P.coeff m = ((q m : ℝ) : ℂ) := by
    intro m hm
    dsimp [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; rw [Polynomial.coeff_C_mul_X_pow]; simp [hjm.symm]
    · intro hnot; exact absurd hm hnot
  -- Orthogonality `<P, z^(k+1) R> = 0` on `‖z‖ = 1`
  have horth : circleAverage (fun z ↦ starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) 0 1 = 0 := by
    have hcongr : circleAverage (fun z ↦ starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) 0 1 =
        circleAverage (fun z ↦
          (∑ m ∈ Finset.range (k + 1), ((q m : ℝ) : ℂ) * z ^ (k + 1 - m)) * R z) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzz : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
      rw [hP_eval, map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsplit : k + 1 = m + (k + 1 - m) := by omega
      rw [map_mul, Complex.conj_ofReal, map_pow]
      calc
        (((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ m) * (z ^ (k + 1) * R z)
          = ((q m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ m * z ^ (k + 1)) * R z := by ring
        _ = ((q m : ℝ) : ℂ) * z ^ (k + 1 - m) * R z := by
              conv_lhs => rw [hsplit]
              rw [pow_add, ← mul_assoc ((starRingEnd ℂ z) ^ m), ← mul_pow, hzz,
                one_pow, one_mul]
    rw [hcongr]
    refine circleAverage_holomorphic_zero_at_origin ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ hR_cont
      exact continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul (continuousOn_id.pow _)
    · intro z hz
      refine DifferentiableAt.mul ?_ (hR_diff z hz)
      exact DifferentiableAt.fun_sum fun m _ ↦
        (differentiableAt_const _).mul (differentiableAt_fun_id.pow _)
    · simp only [mul_eq_zero]; left
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [zero_pow (by omega), mul_zero]
  -- Parseval on `F = P + z^(k+1) * R`: `S^2 = circleAverage ‖P‖^2 + circleAverage ‖R‖^2`
  have hP_l2 : circleAverage (fun z ↦ ‖P.eval z‖ ^ 2) 0 1 =
      1 + (∑ m ∈ Finset.Ico 1 k, (q m) ^ 2) + (q k) ^ 2 := by
    rw [circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq hP_deg]
    have hcoeff_sq : (∑ m ∈ Finset.range (k + 1), ‖P.coeff m‖ ^ 2) =
        ∑ m ∈ Finset.range (k + 1), (q m) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hP_coeff m hm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hrk : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hcoeff_sq, Finset.sum_range_succ, hrk, Finset.sum_insert (by simp), hq0, one_pow]
  have hF_l2 : circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 1 = S ^ 2 := by
    have hc : circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 1 = circleAverage (fun _ ↦ S ^ 2) 0 1 :=
      circleAverage_congr_sphere fun z hz ↦ by rw [hunimod z (by simpa using hz)]
    rw [hc, Real.circleAverage_const]
  have hP_circ : Continuous fun θ : ℝ ↦ P.eval (circleMap 0 1 θ) :=
    P.continuous.comp (continuous_circleMap 0 1)
  have hR_circ : Continuous fun θ : ℝ ↦ R (circleMap 0 1 θ) :=
    hR_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, circleMap]
  have hF_circ : Continuous fun θ : ℝ ↦ F (circleMap 0 1 θ) :=
    hF_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, circleMap]
  have hpyth : S ^ 2 = (1 + (∑ m ∈ Finset.Ico 1 k, (q m) ^ 2) + (q k) ^ 2) +
      circleAverage (fun z ↦ ‖R z‖ ^ 2) 0 1 := by
    rw [← hF_l2, ← hP_l2]
    have hpt : circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 1 =
        circleAverage (fun z ↦ ‖P.eval z‖ ^ 2 + ‖R z‖ ^ 2 +
          2 * (starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)).re) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
      rw [hdecomp z hzb, ← hP_eval]
      have hnorm_zk : ‖z ^ (k + 1) * R z‖ = ‖R z‖ := by
        rw [norm_mul, norm_pow, hz1, one_pow, one_mul]
      simp only [← Complex.normSq_eq_norm_sq] at hnorm_zk ⊢
      have hnsq : Complex.normSq (z ^ (k + 1) * R z) = Complex.normSq (R z) := by
        simp [Complex.normSq_eq_norm_sq, norm_pow, hz1]
      rw [Complex.normSq_add, hnsq]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hpt]
    simp only [Real.circleAverage_def, smul_eq_mul]
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ‖P.eval (circleMap 0 1 θ)‖ ^ 2)
        volume 0 (2 * Real.pi) := ((continuous_norm.comp hP_circ).pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ ‖R (circleMap 0 1 θ)‖ ^ 2)
        volume 0 (2 * Real.pi) := ((continuous_norm.comp hR_circ).pow 2).intervalIntegrable _ _
    have hcross_cont : Continuous fun θ : ℝ ↦
        starRingEnd ℂ (P.eval (circleMap 0 1 θ)) *
          ((circleMap 0 1 θ) ^ (k + 1) * R (circleMap 0 1 θ)) :=
      (continuous_star.comp hP_circ).mul (((continuous_circleMap 0 1).pow (k + 1)).mul hR_circ)
    have hi3 : IntervalIntegrable (fun θ : ℝ ↦
        2 * (starRingEnd ℂ (P.eval (circleMap 0 1 θ)) *
          ((circleMap 0 1 θ) ^ (k + 1) * R (circleMap 0 1 θ))).re) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp hcross_cont)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul]
    have hre0 : (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (P.eval (circleMap 0 1 θ)) *
            ((circleMap 0 1 θ) ^ (k + 1) * R (circleMap 0 1 θ))).re = 0 := by
      have hcr := circleAverage_re_of_continuous
        (G := fun z ↦ starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) hcross_cont
      rw [horth, Complex.zero_re] at hcr
      simpa [Real.circleAverage_def, smul_eq_mul] using hcr
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P.eval (circleMap 0 1 θ)) *
          ((circleMap 0 1 θ) ^ (k + 1) * R (circleMap 0 1 θ))).re = 0 :=
      (mul_eq_zero.mp hre0).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    rw [hint0, mul_zero, add_zero, mul_add]
  -- Autocorrelation identity `circleAverage ((z * R z) * conj (F z - 1)).re = - q k`
  have hF0 : F 0 = 1 := by
    rw [hdecomp 0 (by simp), Finset.sum_eq_single 0]
    · simp [hq0]
    · intro m _ hm0; rw [zero_pow hm0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot
  have hF1_l2 : circleAverage (fun z ↦ ‖F z - 1‖ ^ 2) 0 1 = S ^ 2 - 1 := by
    have hpt : circleAverage (fun z ↦ ‖F z - 1‖ ^ 2) 0 1 =
        circleAverage (fun z ↦ (S ^ 2 + 1) - 2 * (F z).re) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hFz : ‖F z‖ ^ 2 = S ^ 2 := by rw [hunimod z hz1]
      simp only [← Complex.normSq_eq_norm_sq] at hFz ⊢
      rw [Complex.normSq_sub, Complex.normSq_one, hFz]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    rw [hpt]
    have hF_avg : circleAverage F 0 1 = 1 := by
      have h0 := circleAverage_holomorphic_zero_at_origin (G := fun z ↦ F z - 1)
        (hF_cont.sub continuousOn_const)
        (fun z hz ↦ (_hF_diff z hz).sub (differentiableAt_const 1))
        (by rw [hF0, sub_self])
      simp only [Real.circleAverage_def, Complex.real_smul] at h0 ⊢
      rw [intervalIntegral.integral_sub (hF_circ.intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const, intervalIntegral.integral_const] at h0
      have hinv_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')
      have hmul0 := (mul_eq_zero.mp h0).resolve_left hinv_ne
      have hint_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 x)) =
          ((2 * Real.pi : ℝ) : ℂ) := by
        simpa [sub_zero, Complex.real_smul] using sub_eq_zero.mp hmul0
      rw [hint_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ Real.two_pi_pos.ne', Complex.ofReal_one]
    have hre1 : circleAverage (fun z ↦ (F z).re) 0 1 = 1 := by
      rw [circleAverage_re_of_continuous hF_circ, hF_avg, Complex.one_re]
    simp only [Real.circleAverage_def, smul_eq_mul] at hre1 ⊢
    have hi_c1 : IntervalIntegrable (fun _ : ℝ ↦ S ^ 2 + 1) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi_c2 : IntervalIntegrable (fun θ : ℝ ↦ 2 * (F (circleMap 0 1 θ)).re)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp hF_circ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi_c1 hi_c2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    have h2pi_pos := Real.two_pi_pos
    have hint_re : ∫ x in (0 : ℝ)..(2 * Real.pi), (F (circleMap 0 1 x)).re = 2 * Real.pi := by
      have hmul := congr_arg (fun y : ℝ ↦ (2 * Real.pi) * y) hre1
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul, mul_one] at hmul
      exact hmul
    rw [hint_re, sub_zero, smul_eq_mul]
    field_simp [h2pi_pos.ne']
    ring
  have htoeplitz :
      circleAverage (fun z ↦ ((z * R z) * starRingEnd ℂ (F z - 1)).re) 0 1 = -(q k) := by
    -- `z^k * S^2` vanishes at `0`, and on `‖z‖ = 1` equals `z^k * conj(F z) * F z`
    have hzero_S : circleAverage (fun z ↦ z ^ k * ((S ^ 2 : ℝ) : ℂ)) 0 1 = 0 :=
      circleAverage_holomorphic_zero_at_origin
        ((continuousOn_id.pow k).mul continuousOn_const)
        (fun z _ ↦ (differentiableAt_id.pow k).mul (differentiableAt_const _))
        (by rw [zero_pow (by omega), zero_mul])
    -- Split `z^k * conj(F z) * F z = conj(z * R z) * (F z - 1) + conj(z * R z) + z^k * conj(P z) * P z + z^(2k+1) * conj(P z) * R z`
    have hR1_zero : circleAverage (fun z ↦ z * R z) 0 1 = 0 :=
      circleAverage_holomorphic_zero_at_origin (continuousOn_id.mul hR_cont)
        (fun z hz ↦ differentiableAt_id.mul (hR_diff z hz)) (by simp)
    have hPR_zero : circleAverage (fun z ↦
        z ^ k * starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) 0 1 = 0 := by
      have hc : circleAverage (fun z ↦
          z ^ k * starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) 0 1 =
          circleAverage (fun z ↦
            (∑ m ∈ Finset.range (k + 1), ((q m : ℝ) : ℂ) * z ^ (2 * k + 1 - m)) * R z) 0 1 := by
        refine circleAverage_congr_sphere fun z hz ↦ ?_
        have hz1 : ‖z‖ = 1 := by simpa using hz
        have hzz : starRingEnd ℂ z * z = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
        rw [hP_eval, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsplit : 2 * k + 1 = m + (2 * k + 1 - m) := by omega
        rw [map_mul, Complex.conj_ofReal, map_pow]
        calc
          z ^ k * (((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ m) * (z ^ (k + 1) * R z)
            = ((q m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ m * z ^ (2 * k + 1)) * R z := by
                have hzk : z ^ k * z ^ (k + 1) = z ^ (2 * k + 1) := by
                  rw [← pow_add]; congr 1; omega
                calc
                  z ^ k * (((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ m) * (z ^ (k + 1) * R z)
                    = ((q m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ m * (z ^ k * z ^ (k + 1))) * R z := by ring
                  _ = ((q m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ m * z ^ (2 * k + 1)) * R z := by rw [hzk]
          _ = ((q m : ℝ) : ℂ) * z ^ (2 * k + 1 - m) * R z := by
                conv_lhs => rw [hsplit]
                rw [pow_add, ← mul_assoc ((starRingEnd ℂ z) ^ m), ← mul_pow, hzz,
                  one_pow, one_mul]
      rw [hc]
      refine circleAverage_holomorphic_zero_at_origin ?_ ?_ ?_
      · exact (continuousOn_finsetSum _ fun m _ ↦
          continuousOn_const.mul (continuousOn_id.pow _)).mul hR_cont
      · intro z hz
        exact (DifferentiableAt.fun_sum fun m _ ↦
          (differentiableAt_const _).mul (differentiableAt_fun_id.pow _)).mul (hR_diff z hz)
      · simp only [mul_eq_zero]; left
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [zero_pow (by omega), mul_zero]
    have hPP_qk : circleAverage (fun z ↦ z ^ k * starRingEnd ℂ (P.eval z) * P.eval z) 0 1 =
        ((q k : ℝ) : ℂ) := by
      have hc : circleAverage (fun z ↦ z ^ k * starRingEnd ℂ (P.eval z) * P.eval z) 0 1 =
          circleAverage (fun z ↦ ((q k : ℝ) : ℂ) +
            ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              if m = k ∧ j = 0 then 0
              else ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m)) 0 1 := by
        refine circleAverage_congr_sphere fun z hz ↦ ?_
        have hz1 : ‖z‖ = 1 := by simpa using hz
        have hzz : starRingEnd ℂ z * z = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
        rw [hP_eval, map_sum]
        simp only [map_mul, Complex.conj_ofReal, map_pow, Finset.mul_sum, Finset.sum_mul]
        have hrew : (∑ x ∈ Finset.range (k + 1),
            ∑ x_1 ∈ Finset.range (k + 1),
              (z ^ k * (((q x : ℝ) : ℂ) * (starRingEnd ℂ z) ^ x)) * (((q x_1 : ℝ) : ℂ) * z ^ x_1)) =
            ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m) := by
          refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hsplit : k + j = m + (k + j - m) := by omega
          have hzkj : z ^ k * z ^ j = z ^ (k + j) := (pow_add z k j).symm
          push_cast
          calc
            (z ^ k * (((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ m)) * (((q j : ℝ) : ℂ) * z ^ j)
              = ((q m : ℝ) : ℂ) * ((q j : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ m * (z ^ k * z ^ j)) := by ring
            _ = ((q m : ℝ) : ℂ) * ((q j : ℝ) : ℂ) * z ^ (k + j - m) := by
                  rw [hzkj]
                  conv_lhs => rw [hsplit]
                  rw [pow_add, ← mul_assoc ((starRingEnd ℂ z) ^ m), ← mul_pow,
                    hzz, one_pow, one_mul]
        rw [Finset.sum_comm, hrew]
        have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        have h0_mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
        calc
          (∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m))
            = ((q k * q 0 : ℝ) : ℂ) * z ^ (k + 0 - k) +
                ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                  if m = k ∧ j = 0 then 0 else ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m) := by
                rw [← Finset.add_sum_erase _ _ hk_mem,
                  ← Finset.add_sum_erase _ _ h0_mem]
                conv_rhs =>
                  rw [← Finset.add_sum_erase (Finset.range (k + 1))
                    (fun m ↦ ∑ j ∈ Finset.range (k + 1),
                      if m = k ∧ j = 0 then (0 : ℂ) else ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m))
                    hk_mem]
                  rw [← Finset.add_sum_erase (Finset.range (k + 1))
                    (fun j ↦ if k = k ∧ j = 0 then (0 : ℂ) else ((q k * q j : ℝ) : ℂ) * z ^ (k + j - k))
                    h0_mem]
                have hite0 :
                    (if k = k ∧ (0 : ℕ) = 0 then (0 : ℂ)
                      else ((q k * q 0 : ℝ) : ℂ) * z ^ (k + 0 - k)) = 0 := by simp
                rw [hite0, zero_add]
                have hs1 : (∑ j ∈ (Finset.range (k + 1)).erase 0,
                    if k = k ∧ j = 0 then (0 : ℂ) else ((q k * q j : ℝ) : ℂ) * z ^ (k + j - k)) =
                    ∑ j ∈ (Finset.range (k + 1)).erase 0,
                      ((q k * q j : ℝ) : ℂ) * z ^ (k + j - k) :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
                    simp [hj0]
                have hs2 : (∑ m ∈ (Finset.range (k + 1)).erase k, ∑ j ∈ Finset.range (k + 1),
                    if m = k ∧ j = 0 then (0 : ℂ) else ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m)) =
                    ∑ m ∈ (Finset.range (k + 1)).erase k, ∑ j ∈ Finset.range (k + 1),
                      ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m) :=
                  Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j _ ↦ by
                    have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
                    simp [hmk]
                rw [hs1, hs2, add_assoc]
          _ = ((q k : ℝ) : ℂ) + _ := by
                rw [hq0, mul_one, Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
      rw [hc]
      have hzero_tail : circleAverage (fun z ↦ (((q k : ℝ) : ℂ) +
          ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            if m = k ∧ j = 0 then 0 else ((q m * q j : ℝ) : ℂ) * z ^ (k + j - m)) -
          ((q k : ℝ) : ℂ)) 0 1 = 0 := by
        refine circleAverage_holomorphic_zero_at_origin ?_ ?_ ?_
        · simp only [add_sub_cancel_left]
          exact continuousOn_finsetSum _ fun m _ ↦ continuousOn_finsetSum _ fun j _ ↦ by
            split_ifs
            · exact continuousOn_const
            · exact continuousOn_const.mul (continuousOn_id.pow _)
        · intro z _
          simp only [add_sub_cancel_left]
          exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun j _ ↦ by
            split_ifs
            · exact differentiableAt_const 0
            · exact (differentiableAt_const _).mul (differentiableAt_fun_id.pow _)
        · simp only [add_sub_cancel_left]
          refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          split_ifs with hmj
          · rfl
          · have hpos : 0 < k + j - m := by
              by_contra h0; have : m = k ∧ j = 0 := by omega
              exact hmj this
            rw [zero_pow hpos.ne', mul_zero]
      -- Extract `circleAverage (... + ...) = q k` from `circleAverage ((... + ...) - q k) = 0`
      simp only [add_sub_cancel_left] at hzero_tail
      have hcont_tail : Continuous fun θ : ℝ ↦
          ∑ m ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            if m = k ∧ j = 0 then (0 : ℂ)
            else ((q m * q j : ℝ) : ℂ) * (circleMap 0 1 θ) ^ (k + j - m) := by
        refine continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
        split_ifs
        · exact continuous_const
        · exact continuous_const.mul ((continuous_circleMap 0 1).pow _)
      simp only [Real.circleAverage_def, Complex.real_smul] at hzero_tail ⊢
      rw [intervalIntegral.integral_add intervalIntegrable_const (hcont_tail.intervalIntegrable _ _),
        intervalIntegral.integral_const, mul_add, hzero_tail, add_zero]
      simp only [Complex.real_smul, sub_zero]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ Real.two_pi_pos.ne',
        Complex.ofReal_one, one_mul]
    -- Combine `z^k * conj(F z) * F z = z^k * S^2` on `‖z‖ = 1`
    have hsplit_all : circleAverage (fun z ↦ z ^ k * ((S ^ 2 : ℝ) : ℂ)) 0 1 =
        circleAverage (fun z ↦
          starRingEnd ℂ (z * R z) * (F z - 1) +
            starRingEnd ℂ (z * R z) +
            (z ^ k * starRingEnd ℂ (P.eval z) * P.eval z) +
            (z ^ k * starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z))) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
      have hzz : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
      have hFF : starRingEnd ℂ (F z) * F z = ((S ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunimod z hz1]
      have hF_eq : F z = P.eval z + z ^ (k + 1) * R z := by
        rw [hdecomp z hzb, hP_eval]
      have hzk_R : z ^ k * starRingEnd ℂ (z ^ (k + 1) * R z) = starRingEnd ℂ (z * R z) := by
        rw [map_mul, map_pow, map_mul, pow_succ, ← mul_assoc, ← mul_assoc]
        have h1 : z ^ k * (starRingEnd ℂ z) ^ k = 1 := by
          rw [mul_comm (z ^ k), ← mul_pow, hzz, one_pow]
        rw [h1, one_mul, mul_comm]
      calc
        z ^ k * ((S ^ 2 : ℝ) : ℂ)
          = (z ^ k * starRingEnd ℂ (P.eval z) +
              z ^ k * starRingEnd ℂ (z ^ (k + 1) * R z)) * F z := by
              rw [← hFF, ← mul_assoc, hF_eq, map_add]; ring
        _ = (z ^ k * starRingEnd ℂ (P.eval z) + starRingEnd ℂ (z * R z)) * F z := by
              rw [hzk_R]
        _ = starRingEnd ℂ (z * R z) * (F z - 1) + starRingEnd ℂ (z * R z) +
              (z ^ k * starRingEnd ℂ (P.eval z)) * F z := by ring
        _ = starRingEnd ℂ (z * R z) * (F z - 1) +
              starRingEnd ℂ (z * R z) +
              (z ^ k * starRingEnd ℂ (P.eval z) * P.eval z) +
              (z ^ k * starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) := by
              rw [hF_eq]; ring
    rw [hzero_S] at hsplit_all
    -- Take real parts of `hsplit_all`:
    have hc1 : Continuous fun θ : ℝ ↦
        starRingEnd ℂ (circleMap 0 1 θ * R (circleMap 0 1 θ)) * (F (circleMap 0 1 θ) - 1) :=
      (continuous_star.comp ((continuous_circleMap 0 1).mul hR_circ)).mul
        (hF_circ.sub continuous_const)
    have hc2 : Continuous fun θ : ℝ ↦ starRingEnd ℂ (circleMap 0 1 θ * R (circleMap 0 1 θ)) :=
      continuous_star.comp ((continuous_circleMap 0 1).mul hR_circ)
    have hc3 : Continuous fun θ : ℝ ↦
        (circleMap 0 1 θ) ^ k * starRingEnd ℂ (P.eval (circleMap 0 1 θ)) *
          P.eval (circleMap 0 1 θ) :=
      (((continuous_circleMap 0 1).pow k).mul (continuous_star.comp hP_circ)).mul hP_circ
    have hc4 : Continuous fun θ : ℝ ↦
        (circleMap 0 1 θ) ^ k * starRingEnd ℂ (P.eval (circleMap 0 1 θ)) *
          ((circleMap 0 1 θ) ^ (k + 1) * R (circleMap 0 1 θ)) :=
      (((continuous_circleMap 0 1).pow k).mul (continuous_star.comp hP_circ)).mul
        (((continuous_circleMap 0 1).pow (k + 1)).mul hR_circ)
    have hc2_zero : circleAverage (fun z ↦ starRingEnd ℂ (z * R z)) 0 1 = 0 := by
      rw [circleAverage_conj_eq (G := fun z ↦ z * R z)
        ((continuous_circleMap 0 1).mul hR_circ), hR1_zero, map_zero]
    -- Linearity of `circleAverage` on the 4-term sum:
    have hsum_avg :
        circleAverage (fun z ↦
          starRingEnd ℂ (z * R z) * (F z - 1) +
            starRingEnd ℂ (z * R z) +
            (z ^ k * starRingEnd ℂ (P.eval z) * P.eval z) +
            (z ^ k * starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z))) 0 1 =
        circleAverage (fun z ↦ starRingEnd ℂ (z * R z) * (F z - 1)) 0 1 +
          circleAverage (fun z ↦ starRingEnd ℂ (z * R z)) 0 1 +
          circleAverage (fun z ↦ z ^ k * starRingEnd ℂ (P.eval z) * P.eval z) 0 1 +
          circleAverage (fun z ↦ z ^ k * starRingEnd ℂ (P.eval z) * (z ^ (k + 1) * R z)) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      have i1 := hc1.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      have i2 := hc2.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      have i3 := hc3.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      have i4 := hc4.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2]
      ring
    rw [hsum_avg, hc2_zero, hPP_qk, hPR_zero, add_zero, add_zero] at hsplit_all
    have hre_eq := congr_arg Complex.re hsplit_all
    rw [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hre_eq
    have hc1_conj : Continuous fun θ : ℝ ↦
        (circleMap 0 1 θ * R (circleMap 0 1 θ)) * starRingEnd ℂ (F (circleMap 0 1 θ) - 1) :=
      ((continuous_circleMap 0 1).mul hR_circ).mul
        (continuous_star.comp (hF_circ.sub continuous_const))
    rw [circleAverage_re_of_continuous
      (G := fun z ↦ (z * R z) * starRingEnd ℂ (F z - 1)) hc1_conj]
    have hre_same :
        (circleAverage (fun z ↦ (z * R z) * starRingEnd ℂ (F z - 1)) 0 1).re =
          (circleAverage (fun z ↦ starRingEnd ℂ (z * R z) * (F z - 1)) 0 1).re := by
      have hconj_fn : (fun z : ℂ ↦ starRingEnd ℂ (z * R z) * (F z - 1)) =
          fun z : ℂ ↦ starRingEnd ℂ ((z * R z) * starRingEnd ℂ (F z - 1)) := by
        ext z; simp
      rw [hconj_fn, circleAverage_conj_eq
        (G := fun z ↦ (z * R z) * starRingEnd ℂ (F z - 1)) hc1_conj, Complex.conj_re]
    linarith
  -- Conclude via `0 ≤ circleAverage (‖z * R z + t * (F z - 1)‖^2) 0 1` at `t = q k / (S^2 - 1)`
  have hS2_pos : 0 < S ^ 2 - 1 := by nlinarith
  set t : ℝ := q k / (S ^ 2 - 1)
  have hnn : 0 ≤ circleAverage (fun z ↦ ‖z * R z + (t : ℂ) * (F z - 1)‖ ^ 2) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (by linarith [Real.two_pi_pos]))
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  have hexpand : circleAverage (fun z ↦ ‖z * R z + (t : ℂ) * (F z - 1)‖ ^ 2) 0 1 =
      circleAverage (fun z ↦ ‖R z‖ ^ 2) 0 1 +
        t ^ 2 * circleAverage (fun z ↦ ‖F z - 1‖ ^ 2) 0 1 +
        (2 * t) * circleAverage (fun z ↦ ((z * R z) * starRingEnd ℂ (F z - 1)).re) 0 1 := by
    have hpt : circleAverage (fun z ↦ ‖z * R z + (t : ℂ) * (F z - 1)‖ ^ 2) 0 1 =
        circleAverage (fun z ↦ ‖R z‖ ^ 2 + t ^ 2 * ‖F z - 1‖ ^ 2 +
          (2 * t) * ((z * R z) * starRingEnd ℂ (F z - 1)).re) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzr : Complex.normSq (z * R z) = Complex.normSq (R z) := by
        simp [Complex.normSq_eq_norm_sq, hz1]
      simp only [← Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_add, hzr, Complex.normSq_mul, Complex.normSq_ofReal]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpt]
    simp only [Real.circleAverage_def, smul_eq_mul]
    have ir : IntervalIntegrable (fun θ : ℝ ↦ ‖R (circleMap 0 1 θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
      ((continuous_norm.comp hR_circ).pow 2).intervalIntegrable _ _
    have if1 : IntervalIntegrable (fun θ : ℝ ↦ t ^ 2 * ‖F (circleMap 0 1 θ) - 1‖ ^ 2)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((continuous_norm.comp (hF_circ.sub continuous_const)).pow 2)).intervalIntegrable _ _
    have ic : IntervalIntegrable (fun θ : ℝ ↦
        (2 * t) * ((circleMap 0 1 θ * R (circleMap 0 1 θ)) *
          starRingEnd ℂ (F (circleMap 0 1 θ) - 1)).re) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp
        (((continuous_circleMap 0 1).mul hR_circ).mul
          (continuous_star.comp (hF_circ.sub continuous_const))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (ir.add if1) ic, intervalIntegral.integral_add ir if1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hexpand, hF1_l2, htoeplitz] at hnn
  have hR_val : circleAverage (fun z ↦ ‖R z‖ ^ 2) 0 1 =
      S ^ 2 - 1 - (∑ m ∈ Finset.Ico 1 k, (q m) ^ 2) - (q k) ^ 2 := by linarith
  rw [hR_val] at hnn
  have halg : t ^ 2 * (S ^ 2 - 1) + 2 * t * -(q k) = -((q k) ^ 2 / (S ^ 2 - 1)) := by
    dsimp [t]; field_simp [hS2_pos.ne']; ring
  have hfrac_eq : (S ^ 2 / (S ^ 2 - 1)) * (q k) ^ 2 =
      (q k) ^ 2 + (q k) ^ 2 / (S ^ 2 - 1) := by
    field_simp [hS2_pos.ne']; ring
  linarith

private lemma unimodular_cross_schur_inner {F₁ R₁ F₂ R₂ : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    {h : ℕ → ℝ} (hh0 : h 0 = 1) (a' b' c₁ c₂ : ℝ)
    (hF₁_cont : ContinuousOn F₁ (Metric.closedBall 0 1))
    (hF₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F₁ z)
    (hR₁_cont : ContinuousOn R₁ (Metric.closedBall 0 1))
    (hR₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₁ z)
    (hF₂_cont : ContinuousOn F₂ (Metric.closedBall 0 1))
    (hF₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F₂ z)
    (hR₂_cont : ContinuousOn R₂ (Metric.closedBall 0 1))
    (hR₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₂ z)
    (hdecomp₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F₁ z = (∑ m ∈ Finset.range (k + 1), (((if m < k then h m else a') : ℝ) : ℂ) * z ^ m) +
        z ^ (k + 1) * R₁ z)
    (hdecomp₂ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F₂ z = (∑ m ∈ Finset.range (k + 1), (((if m < k then h m else b') : ℝ) : ℂ) * z ^ m) +
        z ^ (k + 1) * R₂ z) :
    let w₁ : ℂ → ℂ := fun z ↦ z * R₁ z + (c₁ : ℂ) * (F₁ z - 1)
    let w₂ : ℂ → ℂ := fun z ↦ z * R₂ z + (c₂ : ℂ) * (F₂ z - 1)
    let H_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (h m) ^ 2
    circleAverage (fun z ↦ w₁ z * starRingEnd ℂ (w₂ z)) 0 1 =
      circleAverage (fun z ↦
        (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
          F₁ z * starRingEnd ℂ (F₂ z)) 0 1 -
        ((1 + H_low + (a' + c₁) * (b' + c₂) : ℝ) : ℂ) := by
  intro w₁ w₂ H_low
  have hk_ne0 : k ≠ 0 := by omega
  have hF₁0 : F₁ 0 = 1 := by
    rw [hdecomp₁ 0 (by simp), Finset.sum_eq_single 0]
    · simp [Nat.pos_of_ne_zero hk_ne0, hh0]
    · intro m _ hm0; rw [zero_pow hm0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot
  have hF₂0 : F₂ 0 = 1 := by
    rw [hdecomp₂ 0 (by simp), Finset.sum_eq_single 0]
    · simp [Nat.pos_of_ne_zero hk_ne0, hh0]
    · intro m _ hm0; rw [zero_pow hm0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot
  have hw₁_cont : ContinuousOn w₁ (Metric.closedBall 0 1) :=
    (continuousOn_id.mul hR₁_cont).add (continuousOn_const.mul (hF₁_cont.sub continuousOn_const))
  have hw₂_cont : ContinuousOn w₂ (Metric.closedBall 0 1) :=
    (continuousOn_id.mul hR₂_cont).add (continuousOn_const.mul (hF₂_cont.sub continuousOn_const))
  have hw₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ w₁ z := fun z hz ↦
    (differentiableAt_id.mul (hR₁_diff z hz)).add
      ((differentiableAt_const _).mul ((hF₁_diff z hz).sub (differentiableAt_const 1)))
  have hw₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ w₂ z := fun z hz ↦
    (differentiableAt_id.mul (hR₂_diff z hz)).add
      ((differentiableAt_const _).mul ((hF₂_diff z hz).sub (differentiableAt_const 1)))
  have hw₁0 : w₁ 0 = 0 := by dsimp [w₁]; simp [hF₁0]
  have hw₂0 : w₂ 0 = 0 := by dsimp [w₂]; simp [hF₂0]
  let T_rev : ℂ[X] := ∑ m ∈ Finset.range k, C ((h m : ℝ) : ℂ) * X ^ (k - m)
  have hT_eval : ∀ z : ℂ, T_rev.eval z = ∑ m ∈ Finset.range k, ((h m : ℝ) : ℂ) * z ^ (k - m) := by
    intro z; dsimp [T_rev]; rw [Polynomial.eval_finsetSum]; simp
  have hT0 : T_rev.eval 0 = 0 := by
    rw [hT_eval]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m < k := Finset.mem_range.mp hm
    rw [zero_pow (by omega), mul_zero]
  let A₁_rev : ℂ[X] := C ((a' + c₁ : ℝ) : ℂ) + T_rev
  let A₂_rev : ℂ[X] := C ((b' + c₂ : ℝ) : ℂ) + T_rev
  have hpt_F₁ : ∀ z : ℂ, ‖z‖ = 1 →
      ((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z = w₁ z + starRingEnd ℂ (A₁_rev.eval z) := by
    intro z hz1
    have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
    have hzz : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
    have hzk : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
    have hzk_R : (starRingEnd ℂ z) ^ k * (z ^ (k + 1) * R₁ z) = z * R₁ z := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, hzk, one_mul]
    have hsum_split :
        (starRingEnd ℂ z) ^ k *
          (∑ m ∈ Finset.range (k + 1), (((if m < k then h m else a') : ℝ) : ℂ) * z ^ m) =
        ((a' : ℝ) : ℂ) + starRingEnd ℂ (T_rev.eval z) := by
      rw [Finset.sum_range_succ, mul_add]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hlast : (starRingEnd ℂ z) ^ k * (((a' : ℝ) : ℂ) * z ^ k) = ((a' : ℝ) : ℂ) := by
        calc
          (starRingEnd ℂ z) ^ k * (((a' : ℝ) : ℂ) * z ^ k)
            = ((a' : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ k) := by ring
          _ = ((a' : ℝ) : ℂ) := by rw [hzk, mul_one]
      rw [hlast, add_comm, hT_eval, map_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hsplit : k = m + (k - m) := by omega
      simp only [hm_lt, ↓reduceIte, map_mul, Complex.conj_ofReal, map_pow]
      calc
        (starRingEnd ℂ z) ^ k * (((h m : ℝ) : ℂ) * z ^ m)
          = ((h m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ m) := by ring
        _ = ((h m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m) := by
              conv_lhs => rw [hsplit]
              rw [pow_add, mul_comm ((starRingEnd ℂ z) ^ m), mul_assoc, ← mul_pow, hzz, one_pow,
                mul_one]
    dsimp [w₁, A₁_rev]
    rw [eval_add, eval_C, map_add, Complex.conj_ofReal]
    calc
      ((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z
        = (starRingEnd ℂ z) ^ k * F₁ z + (c₁ : ℂ) * (F₁ z - 1) + (c₁ : ℂ) := by ring
      _ = (starRingEnd ℂ z) ^ k *
            ((∑ m ∈ Finset.range (k + 1), (((if m < k then h m else a') : ℝ) : ℂ) * z ^ m) +
              z ^ (k + 1) * R₁ z) + (c₁ : ℂ) * (F₁ z - 1) + (c₁ : ℂ) := by
            rw [← hdecomp₁ z hzb]
      _ = z * R₁ z + (c₁ : ℂ) * (F₁ z - 1) +
            (((a' + c₁ : ℝ) : ℂ) + starRingEnd ℂ (T_rev.eval z)) := by
            rw [mul_add, hsum_split, hzk_R]; push_cast; ring
  have hpt_F₂ : ∀ z : ℂ, ‖z‖ = 1 →
      ((starRingEnd ℂ z) ^ k + (c₂ : ℂ)) * F₂ z = w₂ z + starRingEnd ℂ (A₂_rev.eval z) := by
    intro z hz1
    have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
    have hzz : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
    have hzk : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
    have hzk_R : (starRingEnd ℂ z) ^ k * (z ^ (k + 1) * R₂ z) = z * R₂ z := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc, hzk, one_mul]
    have hsum_split :
        (starRingEnd ℂ z) ^ k *
          (∑ m ∈ Finset.range (k + 1), (((if m < k then h m else b') : ℝ) : ℂ) * z ^ m) =
        ((b' : ℝ) : ℂ) + starRingEnd ℂ (T_rev.eval z) := by
      rw [Finset.sum_range_succ, mul_add]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hlast : (starRingEnd ℂ z) ^ k * (((b' : ℝ) : ℂ) * z ^ k) = ((b' : ℝ) : ℂ) := by
        calc
          (starRingEnd ℂ z) ^ k * (((b' : ℝ) : ℂ) * z ^ k)
            = ((b' : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ k) := by ring
          _ = ((b' : ℝ) : ℂ) := by rw [hzk, mul_one]
      rw [hlast, add_comm, hT_eval, map_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hsplit : k = m + (k - m) := by omega
      simp only [hm_lt, ↓reduceIte, map_mul, Complex.conj_ofReal, map_pow]
      calc
        (starRingEnd ℂ z) ^ k * (((h m : ℝ) : ℂ) * z ^ m)
          = ((h m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ m) := by ring
        _ = ((h m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m) := by
              conv_lhs => rw [hsplit]
              rw [pow_add, mul_comm ((starRingEnd ℂ z) ^ m), mul_assoc, ← mul_pow, hzz, one_pow,
                mul_one]
    dsimp [w₂, A₂_rev]
    rw [eval_add, eval_C, map_add, Complex.conj_ofReal]
    calc
      ((starRingEnd ℂ z) ^ k + (c₂ : ℂ)) * F₂ z
        = (starRingEnd ℂ z) ^ k * F₂ z + (c₂ : ℂ) * (F₂ z - 1) + (c₂ : ℂ) := by ring
      _ = (starRingEnd ℂ z) ^ k *
            ((∑ m ∈ Finset.range (k + 1), (((if m < k then h m else b') : ℝ) : ℂ) * z ^ m) +
              z ^ (k + 1) * R₂ z) + (c₂ : ℂ) * (F₂ z - 1) + (c₂ : ℂ) := by
            rw [← hdecomp₂ z hzb]
      _ = z * R₂ z + (c₂ : ℂ) * (F₂ z - 1) +
            (((b' + c₂ : ℝ) : ℂ) + starRingEnd ℂ (T_rev.eval z)) := by
            rw [mul_add, hsum_split, hzk_R]; push_cast; ring
  have horth₁ : circleAverage (fun z ↦ w₁ z * A₂_rev.eval z) 0 1 = 0 :=
    circleAverage_holomorphic_zero_at_origin (hw₁_cont.mul A₂_rev.continuousOn)
      (fun z hz ↦ (hw₁_diff z hz).mul A₂_rev.differentiableAt) (by rw [hw₁0, zero_mul])
  have hw₂_circ : Continuous fun θ : ℝ ↦ w₂ (circleMap 0 1 θ) :=
    hw₂_cont.comp_continuous (continuous_circleMap 0 1) fun _ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right]
  have hw₁_circ : Continuous fun θ : ℝ ↦ w₁ (circleMap 0 1 θ) :=
    hw₁_cont.comp_continuous (continuous_circleMap 0 1) fun _ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right]
  have horth₂ : circleAverage (fun z ↦ starRingEnd ℂ (w₂ z * A₁_rev.eval z)) 0 1 = 0 := by
    have h0_w₂ : circleAverage (fun z ↦ w₂ z * A₁_rev.eval z) 0 1 = 0 :=
      circleAverage_holomorphic_zero_at_origin (hw₂_cont.mul A₁_rev.continuousOn)
        (fun z hz ↦ (hw₂_diff z hz).mul A₁_rev.differentiableAt) (by rw [hw₂0, zero_mul])
    rw [circleAverage_conj_eq (G := fun z ↦ w₂ z * A₁_rev.eval z)
      (hw₂_circ.mul (A₁_rev.continuous.comp (continuous_circleMap 0 1))), h0_w₂, map_zero]
  have hT_deg : T_rev.natDegree ≤ k := by
    dsimp [T_rev]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun m _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le k m)
  have hT_l2 : circleAverage (fun z ↦ ‖T_rev.eval z‖ ^ 2) 0 1 = 1 + H_low := by
    rw [circleAverage_norm_eval_sq_eq_sum_norm_coeff_sq hT_deg]
    have h0_coeff : T_rev.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hT0]
    have hr_split : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr_split, Finset.sum_insert (by simp), h0_coeff, norm_zero, sq, zero_mul, zero_add]
    have hbij : (∑ r ∈ Finset.Ico 1 (k + 1), ‖T_rev.coeff r‖ ^ 2) =
        ∑ m ∈ Finset.range k, (h m) ^ 2 := by
      refine Finset.sum_bij (fun r _ ↦ k - r)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by
          have := Finset.mem_Ico.mp hr₁; have := Finset.mem_Ico.mp hr₂; omega)
        (fun m hm ↦ ⟨k - m, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hm; omega),
          by have := Finset.mem_range.mp hm; omega⟩)
        (fun r hr ↦ ?_)
      have hr' := Finset.mem_Ico.mp hr
      have hcoeff : T_rev.coeff r = ((h (k - r) : ℝ) : ℂ) := by
        dsimp [T_rev]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (k - r)]
        · rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with heq
          · rfl
          · exfalso; exact heq (by omega)
        · intro m hm hne
          have hm_lt : m < k := Finset.mem_range.mp hm
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with heq
          · exfalso; exact hne (by omega)
          · rfl
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hcoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hbij]
    have hrk : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrk, Finset.sum_insert (by simp), hh0, one_pow]
  have hT_zero : circleAverage (fun z ↦ T_rev.eval z) 0 1 = 0 :=
    circleAverage_holomorphic_zero_at_origin T_rev.continuousOn
      (fun _ _ ↦ T_rev.differentiableAt) hT0
  have hT_conj_zero : circleAverage (fun z ↦ starRingEnd ℂ (T_rev.eval z)) 0 1 = 0 := by
    rw [circleAverage_conj_eq (G := fun z ↦ T_rev.eval z)
      (T_rev.continuous.comp (continuous_circleMap 0 1)), hT_zero, map_zero]
  have hAA_avg :
      circleAverage (fun z ↦ starRingEnd ℂ (A₁_rev.eval z) * A₂_rev.eval z) 0 1 =
        ((1 + H_low + (a' + c₁) * (b' + c₂) : ℝ) : ℂ) := by
    have hpt_A : circleAverage (fun z ↦ starRingEnd ℂ (A₁_rev.eval z) * A₂_rev.eval z) 0 1 =
        circleAverage (fun z ↦
          (((a' + c₁) * (b' + c₂) : ℝ) : ℂ) + ((‖T_rev.eval z‖ ^ 2 : ℝ) : ℂ) +
            ((a' + c₁ : ℝ) : ℂ) * T_rev.eval z +
            ((b' + c₂ : ℝ) : ℂ) * starRingEnd ℂ (T_rev.eval z)) 0 1 := by
      refine circleAverage_congr_sphere fun z _ ↦ ?_
      dsimp [A₁_rev, A₂_rev]
      rw [eval_add, eval_C, eval_add, eval_C, map_add, Complex.conj_ofReal]
      have hTT : starRingEnd ℂ (T_rev.eval z) * T_rev.eval z = ((‖T_rev.eval z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        (((a' + c₁ : ℝ) : ℂ) + starRingEnd ℂ (T_rev.eval z)) *
            (((b' + c₂ : ℝ) : ℂ) + T_rev.eval z)
          = ((a' + c₁ : ℝ) : ℂ) * ((b' + c₂ : ℝ) : ℂ) +
              starRingEnd ℂ (T_rev.eval z) * T_rev.eval z +
              ((a' + c₁ : ℝ) : ℂ) * T_rev.eval z +
              ((b' + c₂ : ℝ) : ℂ) * starRingEnd ℂ (T_rev.eval z) := by ring
        _ = (((a' + c₁) * (b' + c₂) : ℝ) : ℂ) + ((‖T_rev.eval z‖ ^ 2 : ℝ) : ℂ) +
              ((a' + c₁ : ℝ) : ℂ) * T_rev.eval z +
              ((b' + c₂ : ℝ) : ℂ) * starRingEnd ℂ (T_rev.eval z) := by
              rw [hTT, Complex.ofReal_mul]
    rw [hpt_A]
    have hTc : Continuous fun θ : ℝ ↦ T_rev.eval (circleMap 0 1 θ) :=
      T_rev.continuous.comp (continuous_circleMap 0 1)
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (((a' + c₁) * (b' + c₂) : ℝ) : ℂ))
        volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ ((‖T_rev.eval (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp ((continuous_norm.comp hTc).pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable
        (fun θ : ℝ ↦ ((a' + c₁ : ℝ) : ℂ) * T_rev.eval (circleMap 0 1 θ))
        volume 0 (2 * Real.pi) := (continuous_const.mul hTc).intervalIntegrable _ _
    have hi4 : IntervalIntegrable
        (fun θ : ℝ ↦ ((b' + c₂ : ℝ) : ℂ) * starRingEnd ℂ (T_rev.eval (circleMap 0 1 θ)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (continuous_star.comp hTc)).intervalIntegrable _ _
    have hlin :
        circleAverage (fun z ↦
          (((a' + c₁) * (b' + c₂) : ℝ) : ℂ) + ((‖T_rev.eval z‖ ^ 2 : ℝ) : ℂ) +
            ((a' + c₁ : ℝ) : ℂ) * T_rev.eval z +
            ((b' + c₂ : ℝ) : ℂ) * starRingEnd ℂ (T_rev.eval z)) 0 1 =
        circleAverage (fun _ ↦ (((a' + c₁) * (b' + c₂) : ℝ) : ℂ)) 0 1 +
          ((circleAverage (fun z ↦ ‖T_rev.eval z‖ ^ 2) 0 1 : ℝ) : ℂ) +
          ((a' + c₁ : ℝ) : ℂ) * circleAverage (fun z ↦ T_rev.eval z) 0 1 +
          ((b' + c₂ : ℝ) : ℂ) * circleAverage (fun z ↦ starRingEnd ℂ (T_rev.eval z)) 0 1 := by
      have hint_T :
          (∫ x in (0 : ℝ)..(2 * Real.pi), ((‖T_rev.eval (circleMap 0 1 x)‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ x in (0 : ℝ)..(2 * Real.pi), ‖T_rev.eval (circleMap 0 1 x)‖ ^ 2 : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      dsimp only [Real.circleAverage_def]
      simp only [smul_eq_mul, Complex.real_smul]
      rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_T]
      push_cast; ring
    rw [hlin, Real.circleAverage_const, hT_l2, hT_zero, hT_conj_zero, mul_zero, mul_zero,
      add_zero, add_zero]
    push_cast; ring
  have hmain_congr :
      circleAverage (fun z ↦
        (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
          F₁ z * starRingEnd ℂ (F₂ z)) 0 1 =
      circleAverage (fun z ↦
        w₁ z * starRingEnd ℂ (w₂ z) +
          w₁ z * A₂_rev.eval z +
          starRingEnd ℂ (w₂ z * A₁_rev.eval z) +
          starRingEnd ℂ (A₁_rev.eval z) * A₂_rev.eval z) 0 1 := by
    refine circleAverage_congr_sphere fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hzz : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
    have hzk : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
    have hprod :
        (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
          F₁ z * starRingEnd ℂ (F₂ z) =
        (((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z) *
          starRingEnd ℂ (((starRingEnd ℂ z) ^ k + (c₂ : ℂ)) * F₂ z) := by
      rw [map_mul, map_add, map_pow, starRingEnd_self_apply, Complex.conj_ofReal]
      push_cast
      calc
        ((1 + (c₁ : ℂ) * (c₂ : ℂ)) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
            F₁ z * starRingEnd ℂ (F₂ z)
          = ((starRingEnd ℂ z) ^ k * z ^ k + (c₁ : ℂ) * (c₂ : ℂ) +
              (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
              F₁ z * starRingEnd ℂ (F₂ z) := by rw [hzk]
        _ = (((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z) *
              ((z ^ k + (c₂ : ℂ)) * starRingEnd ℂ (F₂ z)) := by ring
    rw [hprod, hpt_F₁ z hz1, hpt_F₂ z hz1, map_add, starRingEnd_self_apply, map_mul]
    ring
  have hA₁c : Continuous fun θ : ℝ ↦ A₁_rev.eval (circleMap 0 1 θ) :=
    A₁_rev.continuous.comp (continuous_circleMap 0 1)
  have hA₂c : Continuous fun θ : ℝ ↦ A₂_rev.eval (circleMap 0 1 θ) :=
    A₂_rev.continuous.comp (continuous_circleMap 0 1)
  have j1 : IntervalIntegrable
      (fun θ : ℝ ↦ w₁ (circleMap 0 1 θ) * starRingEnd ℂ (w₂ (circleMap 0 1 θ)))
      volume 0 (2 * Real.pi) :=
    (hw₁_circ.mul (continuous_star.comp hw₂_circ)).intervalIntegrable _ _
  have j2 : IntervalIntegrable
      (fun θ : ℝ ↦ w₁ (circleMap 0 1 θ) * A₂_rev.eval (circleMap 0 1 θ))
      volume 0 (2 * Real.pi) := (hw₁_circ.mul hA₂c).intervalIntegrable _ _
  have j3 : IntervalIntegrable
      (fun θ : ℝ ↦ starRingEnd ℂ (w₂ (circleMap 0 1 θ) * A₁_rev.eval (circleMap 0 1 θ)))
      volume 0 (2 * Real.pi) :=
    (continuous_star.comp (hw₂_circ.mul hA₁c)).intervalIntegrable _ _
  have j4 : IntervalIntegrable
      (fun θ : ℝ ↦ starRingEnd ℂ (A₁_rev.eval (circleMap 0 1 θ)) * A₂_rev.eval (circleMap 0 1 θ))
      volume 0 (2 * Real.pi) :=
    ((continuous_star.comp hA₁c).mul hA₂c).intervalIntegrable _ _
  have hsum4 :
      circleAverage (fun z ↦
        w₁ z * starRingEnd ℂ (w₂ z) +
          w₁ z * A₂_rev.eval z +
          starRingEnd ℂ (w₂ z * A₁_rev.eval z) +
          starRingEnd ℂ (A₁_rev.eval z) * A₂_rev.eval z) 0 1 =
      circleAverage (fun z ↦ w₁ z * starRingEnd ℂ (w₂ z)) 0 1 +
        circleAverage (fun z ↦ w₁ z * A₂_rev.eval z) 0 1 +
        circleAverage (fun z ↦ starRingEnd ℂ (w₂ z * A₁_rev.eval z)) 0 1 +
        circleAverage (fun z ↦ starRingEnd ℂ (A₁_rev.eval z) * A₂_rev.eval z) 0 1 := by
    simp only [Real.circleAverage_def, Complex.real_smul]
    rw [intervalIntegral.integral_add ((j1.add j2).add j3) j4,
      intervalIntegral.integral_add (j1.add j2) j3,
      intervalIntegral.integral_add j1 j2]
    ring
  rw [hmain_congr, hsum4, horth₁, horth₂, hAA_avg, add_zero, add_zero, add_sub_cancel_right]

/-- **Cross-Blaschke Schur-Complement Pinpoint Inequality**: pairing the Schur-deflated residuals
`w₁ = z R₁ + c₁ (F₁ - 1)` and `w₂ = z R₂ + c₂ (F₂ - 1)` of two unimodular-modulus analytic
functions sharing Taylor prefix `1, h 1, ..., h (k - 1)` up to `z^(k - 1)` pins down the weighted
unit-circle inner product of `F₁ * conj F₂` within `(1/2) * (τ Δ₁² + Δ₂² / τ)` for any `c₁, c₂ : ℝ`
and every `τ > 0`. -/
theorem unimodular_cross_schur_pinpoint {F₁ R₁ F₂ R₂ : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    {S : ℝ} {h : ℕ → ℝ} (hh0 : h 0 = 1) (a' b' c₁ c₂ : ℝ)
    (hF₁_cont : ContinuousOn F₁ (Metric.closedBall 0 1))
    (hF₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F₁ z)
    (hR₁_cont : ContinuousOn R₁ (Metric.closedBall 0 1))
    (hR₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₁ z)
    (hF₂_cont : ContinuousOn F₂ (Metric.closedBall 0 1))
    (hF₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F₂ z)
    (hR₂_cont : ContinuousOn R₂ (Metric.closedBall 0 1))
    (hR₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₂ z)
    (hdecomp₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F₁ z = (∑ m ∈ Finset.range (k + 1), (((if m < k then h m else a') : ℝ) : ℂ) * z ^ m) +
        z ^ (k + 1) * R₁ z)
    (hdecomp₂ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F₂ z = (∑ m ∈ Finset.range (k + 1), (((if m < k then h m else b') : ℝ) : ℂ) * z ^ m) +
        z ^ (k + 1) * R₂ z)
    (hunimod₁ : ∀ z : ℂ, ‖z‖ = 1 → ‖F₁ z‖ = S)
    (hunimod₂ : ∀ z : ℂ, ‖z‖ = 1 → ‖F₂ z‖ = S)
    {τ : ℝ} (hτ : 0 < τ) :
    let H_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (h m) ^ 2
    2 * ‖circleAverage (fun z ↦
        (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
          F₁ z * starRingEnd ℂ (F₂ z)) 0 1 -
        ((1 + H_low + (a' + c₁) * (b' + c₂) : ℝ) : ℂ)‖ ≤
      τ * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) +
        ((1 + c₂ ^ 2) * S ^ 2 - 1 - H_low - (b' + c₂) ^ 2) / τ := by
  intro H_low
  let w₁ : ℂ → ℂ := fun z ↦ z * R₁ z + (c₁ : ℂ) * (F₁ z - 1)
  let w₂ : ℂ → ℂ := fun z ↦ z * R₂ z + (c₂ : ℂ) * (F₂ z - 1)
  have hcross := unimodular_cross_schur_inner hk hh0 a' b' c₁ c₂
    hF₁_cont hF₁_diff hR₁_cont hR₁_diff hF₂_cont hF₂_diff hR₂_cont hR₂_diff hdecomp₁ hdecomp₂
  have hself₁ := unimodular_cross_schur_inner hk hh0 a' a' c₁ c₁
    hF₁_cont hF₁_diff hR₁_cont hR₁_diff hF₁_cont hF₁_diff hR₁_cont hR₁_diff hdecomp₁ hdecomp₁
  have hself₂ := unimodular_cross_schur_inner hk hh0 b' b' c₂ c₂
    hF₂_cont hF₂_diff hR₂_cont hR₂_diff hF₂_cont hF₂_diff hR₂_cont hR₂_diff hdecomp₂ hdecomp₂
  dsimp only at hcross hself₁ hself₂
  rw [← hcross]
  have hzk_zero : circleAverage (fun z : ℂ ↦ z ^ k) 0 1 = 0 :=
    circleAverage_holomorphic_zero_at_origin (continuousOn_id.pow k)
      (fun _ _ ↦ differentiableAt_id.pow k) (zero_pow (by omega))
  have hzconj_zero : circleAverage (fun z : ℂ ↦ (starRingEnd ℂ z) ^ k) 0 1 = 0 := by
    have hfn : (fun z : ℂ ↦ (starRingEnd ℂ z) ^ k) = fun z : ℂ ↦ starRingEnd ℂ (z ^ k) := by
      ext z; simp
    rw [hfn, circleAverage_conj_eq (G := fun z ↦ z ^ k) ((continuous_circleMap 0 1).pow k),
      hzk_zero, map_zero]
  have hnorm_formula : ∀ (F : ℂ → ℂ) (c x : ℝ)
      (_ : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = S)
      (w : ℂ → ℂ)
      (_ : Continuous fun θ : ℝ ↦ w (circleMap 0 1 θ))
      (_ : circleAverage (fun z ↦ w z * starRingEnd ℂ (w z)) 0 1 =
        circleAverage (fun z ↦
          (((1 + c * c : ℝ) : ℂ) + (c : ℂ) * z ^ k + (c : ℂ) * (starRingEnd ℂ z) ^ k) *
            F z * starRingEnd ℂ (F z)) 0 1 -
          ((1 + H_low + (x + c) * (x + c) : ℝ) : ℂ)),
      circleAverage (fun z ↦ ‖w z‖ ^ 2) 0 1 =
        (1 + c ^ 2) * S ^ 2 - 1 - H_low - (x + c) ^ 2 := by
    intro F c x hunim w hw_c hid
    have hlhs_re :
        (circleAverage (fun z ↦ w z * starRingEnd ℂ (w z)) 0 1).re =
          circleAverage (fun z ↦ ‖w z‖ ^ 2) 0 1 := by
      rw [← circleAverage_re_of_continuous (hw_c.mul (continuous_star.comp hw_c))]
      refine circleAverage_congr_sphere fun z _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hrhs_eq :
        circleAverage (fun z ↦
          (((1 + c * c : ℝ) : ℂ) + (c : ℂ) * z ^ k + (c : ℂ) * (starRingEnd ℂ z) ^ k) *
            F z * starRingEnd ℂ (F z)) 0 1 =
        (((1 + c * c) * S ^ 2 : ℝ) : ℂ) := by
      have hc_sp :
          circleAverage (fun z ↦
            (((1 + c * c : ℝ) : ℂ) + (c : ℂ) * z ^ k + (c : ℂ) * (starRingEnd ℂ z) ^ k) *
              F z * starRingEnd ℂ (F z)) 0 1 =
          circleAverage (fun z ↦
            (((1 + c * c) * S ^ 2 : ℝ) : ℂ) +
              ((c * S ^ 2 : ℝ) : ℂ) * z ^ k +
              ((c * S ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ k) 0 1 := by
        refine circleAverage_congr_sphere fun z hz ↦ ?_
        have hz1 : ‖z‖ = 1 := by simpa using hz
        have hFF : F z * starRingEnd ℂ (F z) = ((S ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunim z hz1]
        rw [mul_assoc, hFF]; push_cast; ring
      rw [hc_sp]
      have i1 : IntervalIntegrable (fun _ : ℝ ↦ (((1 + c * c) * S ^ 2 : ℝ) : ℂ))
          volume 0 (2 * Real.pi) := intervalIntegrable_const
      have i2 : IntervalIntegrable
          (fun θ : ℝ ↦ ((c * S ^ 2 : ℝ) : ℂ) * (circleMap 0 1 θ) ^ k)
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_circleMap 0 1).pow k)).intervalIntegrable _ _
      have i3 : IntervalIntegrable
          (fun θ : ℝ ↦ ((c * S ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (circleMap 0 1 θ)) ^ k)
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul
          ((continuous_star.comp (continuous_circleMap 0 1)).pow k)).intervalIntegrable _ _
      have hlin3 :
          circleAverage (fun z ↦
            (((1 + c * c) * S ^ 2 : ℝ) : ℂ) +
              ((c * S ^ 2 : ℝ) : ℂ) * z ^ k +
              ((c * S ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ k) 0 1 =
          circleAverage (fun _ ↦ (((1 + c * c) * S ^ 2 : ℝ) : ℂ)) 0 1 +
            ((c * S ^ 2 : ℝ) : ℂ) * circleAverage (fun z : ℂ ↦ z ^ k) 0 1 +
            ((c * S ^ 2 : ℝ) : ℂ) * circleAverage (fun z : ℂ ↦ (starRingEnd ℂ z) ^ k) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul]
        rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      rw [hlin3, Real.circleAverage_const, hzk_zero, hzconj_zero, mul_zero,
        add_zero, add_zero]
    rw [hrhs_eq] at hid
    have hre := congr_arg Complex.re hid
    rw [hlhs_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    rw [hre]; ring
  have hw₁_circ : Continuous fun θ : ℝ ↦ w₁ (circleMap 0 1 θ) :=
    ((continuousOn_id.mul hR₁_cont).add
      (continuousOn_const.mul (hF₁_cont.sub continuousOn_const))).comp_continuous
      (continuous_circleMap 0 1) fun _ ↦ by simp [Metric.mem_closedBall, dist_zero_right]
  have hw₂_circ : Continuous fun θ : ℝ ↦ w₂ (circleMap 0 1 θ) :=
    ((continuousOn_id.mul hR₂_cont).add
      (continuousOn_const.mul (hF₂_cont.sub continuousOn_const))).comp_continuous
      (continuous_circleMap 0 1) fun _ ↦ by simp [Metric.mem_closedBall, dist_zero_right]
  have hD₁ : circleAverage (fun z ↦ ‖w₁ z‖ ^ 2) 0 1 =
      (1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2 :=
    hnorm_formula F₁ c₁ a' hunimod₁ w₁ hw₁_circ hself₁
  have hD₂ : circleAverage (fun z ↦ ‖w₂ z‖ ^ 2) 0 1 =
      (1 + c₂ ^ 2) * S ^ 2 - 1 - H_low - (b' + c₂) ^ 2 :=
    hnorm_formula F₂ c₂ b' hunimod₂ w₂ hw₂_circ hself₂
  have hD₁_nn : 0 ≤ circleAverage (fun z ↦ ‖w₁ z‖ ^ 2) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  have hD₂_nn : 0 ≤ circleAverage (fun z ↦ ‖w₂ z‖ ^ 2) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  set J : ℂ := circleAverage (fun z ↦ w₁ z * starRingEnd ℂ (w₂ z)) 0 1
  by_cases hJ0 : J = 0
  · rw [hJ0, norm_zero, mul_zero, ← hD₁, ← hD₂]
    exact add_nonneg (mul_nonneg hτ.le hD₁_nn) (div_nonneg hD₂_nn hτ.le)
  · have hJ_pos : 0 < ‖J‖ := norm_pos_iff.mpr hJ0
    let η : ℂ := starRingEnd ℂ J / ((‖J‖ : ℝ) : ℂ)
    have hη_nsq : Complex.normSq η = 1 := by
      dsimp [η]
      rw [Complex.normSq_div, Complex.normSq_conj, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, sq]
      exact div_self (mul_ne_zero hJ_pos.ne' hJ_pos.ne')
    have hηJ_re : (η * J).re = ‖J‖ := by
      dsimp [η]
      have hmul : (starRingEnd ℂ J / ((‖J‖ : ℝ) : ℂ)) * J = ((‖J‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ J), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        have hne : ((‖J‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ_pos.ne'
        push_cast; field_simp [hne]
      rw [hmul, Complex.ofReal_re]
    have hnn_diff :
        0 ≤ circleAverage (fun z ↦ ‖((τ : ℂ) * η) * w₁ z - w₂ z‖ ^ 2) 0 1 := by
      rw [Real.circleAverage_def, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
    have hexp_diff :
        circleAverage (fun z ↦ ‖((τ : ℂ) * η) * w₁ z - w₂ z‖ ^ 2) 0 1 =
          τ ^ 2 * circleAverage (fun z ↦ ‖w₁ z‖ ^ 2) 0 1 +
            circleAverage (fun z ↦ ‖w₂ z‖ ^ 2) 0 1 -
            (2 * τ) * ‖J‖ := by
      have hpt :
          circleAverage (fun z ↦ ‖((τ : ℂ) * η) * w₁ z - w₂ z‖ ^ 2) 0 1 =
          circleAverage (fun z ↦
            τ ^ 2 * ‖w₁ z‖ ^ 2 + ‖w₂ z‖ ^ 2 -
              (2 * τ) * (η * (w₁ z * starRingEnd ℂ (w₂ z))).re) 0 1 := by
        refine circleAverage_congr_sphere fun z _ ↦ ?_
        simp only [← Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
          hη_nsq, mul_one]
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hpt]
      have k1 : IntervalIntegrable
          (fun θ : ℝ ↦ τ ^ 2 * ‖w₁ (circleMap 0 1 θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_norm.comp hw₁_circ).pow 2)).intervalIntegrable _ _
      have k2 : IntervalIntegrable
          (fun θ : ℝ ↦ ‖w₂ (circleMap 0 1 θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
        ((continuous_norm.comp hw₂_circ).pow 2).intervalIntegrable _ _
      have hcross_c : Continuous fun θ : ℝ ↦
          η * (w₁ (circleMap 0 1 θ) * starRingEnd ℂ (w₂ (circleMap 0 1 θ))) :=
        continuous_const.mul (hw₁_circ.mul (continuous_star.comp hw₂_circ))
      have k3 : IntervalIntegrable
          (fun θ : ℝ ↦ (2 * τ) *
            (η * (w₁ (circleMap 0 1 θ) * starRingEnd ℂ (w₂ (circleMap 0 1 θ)))).re)
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_re.comp hcross_c)).intervalIntegrable _ _
      have hlin_r :
          circleAverage (fun z ↦
            τ ^ 2 * ‖w₁ z‖ ^ 2 + ‖w₂ z‖ ^ 2 -
              (2 * τ) * (η * (w₁ z * starRingEnd ℂ (w₂ z))).re) 0 1 =
          τ ^ 2 * circleAverage (fun z ↦ ‖w₁ z‖ ^ 2) 0 1 +
            circleAverage (fun z ↦ ‖w₂ z‖ ^ 2) 0 1 -
            (2 * τ) * circleAverage (fun z ↦ (η * (w₁ z * starRingEnd ℂ (w₂ z))).re) 0 1 := by
        simp only [Real.circleAverage_def, smul_eq_mul]
        rw [intervalIntegral.integral_sub (k1.add k2) k3,
          intervalIntegral.integral_add k1 k2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      have havg_ηJ :
          circleAverage (fun z ↦ (η * (w₁ z * starRingEnd ℂ (w₂ z))).re) 0 1 = ‖J‖ := by
        rw [circleAverage_re_of_continuous hcross_c]
        have hmul_c :
            circleAverage (fun z ↦ η * (w₁ z * starRingEnd ℂ (w₂ z))) 0 1 = η * J := by
          dsimp [J]
          simp only [Real.circleAverage_def, Complex.real_smul]
          rw [intervalIntegral.integral_const_mul]; ring
        rw [hmul_c, hηJ_re]
      rw [hlin_r, havg_ηJ]
    rw [hexp_diff, hD₁, hD₂] at hnn_diff
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : (2 * τ) * ‖J‖ ≤
        τ ^ 2 * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) +
          ((1 + c₂ ^ 2) * S ^ 2 - 1 - H_low - (b' + c₂) ^ 2)) hτ.le
    have h1 : ((2 * τ) * ‖J‖) / τ = 2 * ‖J‖ := by field_simp [hτ.ne']
    have h2 : (τ ^ 2 * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) +
        ((1 + c₂ ^ 2) * S ^ 2 - 1 - H_low - (b' + c₂) ^ 2)) / τ =
      τ * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) +
        ((1 + c₂ ^ 2) * S ^ 2 - 1 - H_low - (b' + c₂) ^ 2) / τ := by
      field_simp [hτ.ne']
    linarith

/-- **Shifted Single-Blaschke Schur Recurrence Inequality**: for every `1 ≤ m`, `c₁ : ℝ`, and
`0 < τ`, multiplying `((conj z)^k + c₁) F₁(z) = w₁(z) + conj(A₁_rev(z))` by `(conj z)^(m * k)`
annihilates `conj(A₁_rev)` and bounds `circleAverage (((conj z)^((m+1)*k) + c₁ (conj z)^(m*k)) F₁)`
by `(1 / 2) * (τ Δ₁(c₁)² + 1 / τ)` without square roots. -/
theorem unimodular_shifted_schur_pinpoint {F₁ R₁ : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    {S : ℝ} {h : ℕ → ℝ} (hh0 : h 0 = 1) (a' c₁ : ℝ)
    (hF₁_cont : ContinuousOn F₁ (Metric.closedBall 0 1))
    (hF₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F₁ z)
    (hR₁_cont : ContinuousOn R₁ (Metric.closedBall 0 1))
    (hR₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₁ z)
    (hdecomp₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      F₁ z = (∑ n ∈ Finset.range (k + 1), (((if n < k then h n else a') : ℝ) : ℂ) * z ^ n) +
        z ^ (k + 1) * R₁ z)
    (hunimod₁ : ∀ z : ℂ, ‖z‖ = 1 → ‖F₁ z‖ = S)
    {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ) :
    let H_low : ℝ := ∑ n ∈ Finset.Ico 1 k, (h n) ^ 2
    2 * ‖circleAverage (fun z ↦
        ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
          F₁ z) 0 1‖ ≤
      τ * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) + 1 / τ := by
  intro H_low
  let w₁ : ℂ → ℂ := fun z ↦ z * R₁ z + (c₁ : ℂ) * (F₁ z - 1)
  have hmk_pos : 0 < m * k := Nat.mul_pos hm hk
  -- Extract `circleAverage ‖w₁‖^2` from `unimodular_cross_schur_inner`
  have hself := unimodular_cross_schur_inner hk hh0 a' a' c₁ c₁
    hF₁_cont hF₁_diff hR₁_cont hR₁_diff hF₁_cont hF₁_diff hR₁_cont hR₁_diff hdecomp₁ hdecomp₁
  dsimp only at hself
  have hzk_zero : circleAverage (fun z : ℂ ↦ z ^ k) 0 1 = 0 :=
    circleAverage_holomorphic_zero_at_origin (continuousOn_id.pow k)
      (fun _ _ ↦ differentiableAt_id.pow k) (zero_pow (by omega))
  have hzconj_zero : circleAverage (fun z : ℂ ↦ (starRingEnd ℂ z) ^ k) 0 1 = 0 := by
    have hfn : (fun z : ℂ ↦ (starRingEnd ℂ z) ^ k) = fun z : ℂ ↦ starRingEnd ℂ (z ^ k) := by
      ext z; simp
    rw [hfn, circleAverage_conj_eq (G := fun z ↦ z ^ k) ((continuous_circleMap 0 1).pow k),
      hzk_zero, map_zero]
  have hw₁_circ : Continuous fun θ : ℝ ↦ w₁ (circleMap 0 1 θ) :=
    ((continuousOn_id.mul hR₁_cont).add
      (continuousOn_const.mul (hF₁_cont.sub continuousOn_const))).comp_continuous
      (continuous_circleMap 0 1) fun _ ↦ by simp [Metric.mem_closedBall, dist_zero_right]
  have hD₁ : circleAverage (fun z ↦ ‖w₁ z‖ ^ 2) 0 1 =
      (1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2 := by
    have hlhs_re :
        (circleAverage (fun z ↦ w₁ z * starRingEnd ℂ (w₁ z)) 0 1).re =
          circleAverage (fun z ↦ ‖w₁ z‖ ^ 2) 0 1 := by
      rw [← circleAverage_re_of_continuous (hw₁_circ.mul (continuous_star.comp hw₁_circ))]
      refine circleAverage_congr_sphere fun z _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hc_sp :
        circleAverage (fun z ↦
          (((1 + c₁ * c₁ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₁ : ℂ) * (starRingEnd ℂ z) ^ k) *
            F₁ z * starRingEnd ℂ (F₁ z)) 0 1 =
        circleAverage (fun z ↦
          (((1 + c₁ * c₁) * S ^ 2 : ℝ) : ℂ) +
            ((c₁ * S ^ 2 : ℝ) : ℂ) * z ^ k +
            ((c₁ * S ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ k) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hFF : F₁ z * starRingEnd ℂ (F₁ z) = ((S ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunimod₁ z hz1]
      rw [mul_assoc, hFF]; push_cast; ring
    have i1 : IntervalIntegrable (fun _ : ℝ ↦ (((1 + c₁ * c₁) * S ^ 2 : ℝ) : ℂ))
        volume 0 (2 * Real.pi) := intervalIntegrable_const
    have i2 : IntervalIntegrable
        (fun θ : ℝ ↦ ((c₁ * S ^ 2 : ℝ) : ℂ) * (circleMap 0 1 θ) ^ k)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((continuous_circleMap 0 1).pow k)).intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun θ : ℝ ↦ ((c₁ * S ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (circleMap 0 1 θ)) ^ k)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        ((continuous_star.comp (continuous_circleMap 0 1)).pow k)).intervalIntegrable _ _
    have hlin3 :
        circleAverage (fun z ↦
          (((1 + c₁ * c₁) * S ^ 2 : ℝ) : ℂ) +
            ((c₁ * S ^ 2 : ℝ) : ℂ) * z ^ k +
            ((c₁ * S ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ k) 0 1 =
        circleAverage (fun _ ↦ (((1 + c₁ * c₁) * S ^ 2 : ℝ) : ℂ)) 0 1 +
          ((c₁ * S ^ 2 : ℝ) : ℂ) * circleAverage (fun z : ℂ ↦ z ^ k) 0 1 +
          ((c₁ * S ^ 2 : ℝ) : ℂ) * circleAverage (fun z : ℂ ↦ (starRingEnd ℂ z) ^ k) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hc_sp, hlin3, Real.circleAverage_const, hzk_zero, hzconj_zero, mul_zero,
      add_zero, add_zero] at hself
    have hre := congr_arg Complex.re hself
    rw [hlhs_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    rw [hre]; ring
  -- Identify `circleAverage (((conj z)^((m+1)*k) + c₁ (conj z)^(m*k)) * F₁)` with `circleAverage ((conj z)^(m*k) * w₁)`
  let A₁_rev : ℂ[X] := C ((a' + c₁ : ℝ) : ℂ) +
    ∑ n ∈ Finset.range k, C ((h n : ℝ) : ℂ) * X ^ (k - n)
  have hshift_eq :
      circleAverage (fun z ↦
        ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
          F₁ z) 0 1 =
      circleAverage (fun z ↦ (starRingEnd ℂ z) ^ (m * k) * w₁ z) 0 1 := by
    have hc_sp :
        circleAverage (fun z ↦
          ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
            F₁ z) 0 1 =
        circleAverage (fun z ↦
          (starRingEnd ℂ z) ^ (m * k) * w₁ z +
            starRingEnd ℂ (z ^ (m * k) * A₁_rev.eval z)) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
      have hzz : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
      have hzk : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
      have hzk_R : (starRingEnd ℂ z) ^ k * (z ^ (k + 1) * R₁ z) = z * R₁ z := by
        rw [pow_succ, ← mul_assoc, ← mul_assoc, hzk, one_mul]
      have hA_ev : A₁_rev.eval z =
          ((a' + c₁ : ℝ) : ℂ) + ∑ n ∈ Finset.range k, ((h n : ℝ) : ℂ) * z ^ (k - n) := by
        dsimp [A₁_rev]; rw [eval_add, eval_C, Polynomial.eval_finsetSum]; simp
      have hsum_split :
          (starRingEnd ℂ z) ^ k *
            (∑ n ∈ Finset.range (k + 1), (((if n < k then h n else a') : ℝ) : ℂ) * z ^ n) =
          ((a' : ℝ) : ℂ) +
            starRingEnd ℂ (∑ n ∈ Finset.range k, ((h n : ℝ) : ℂ) * z ^ (k - n)) := by
        rw [Finset.sum_range_succ, mul_add]
        simp only [lt_self_iff_false, ↓reduceIte]
        have hlast : (starRingEnd ℂ z) ^ k * (((a' : ℝ) : ℂ) * z ^ k) = ((a' : ℝ) : ℂ) := by
          calc
            (starRingEnd ℂ z) ^ k * (((a' : ℝ) : ℂ) * z ^ k)
              = ((a' : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ k) := by ring
            _ = ((a' : ℝ) : ℂ) := by rw [hzk, mul_one]
        rw [hlast, add_comm, map_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_lt : n < k := Finset.mem_range.mp hn
        have hsplit : k = n + (k - n) := by omega
        simp only [hn_lt, ↓reduceIte, map_mul, Complex.conj_ofReal, map_pow]
        calc
          (starRingEnd ℂ z) ^ k * (((h n : ℝ) : ℂ) * z ^ n)
            = ((h n : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ n) := by ring
          _ = ((h n : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - n) := by
                conv_lhs => rw [hsplit]
                rw [pow_add, mul_comm ((starRingEnd ℂ z) ^ n), mul_assoc, ← mul_pow, hzz, one_pow,
                  mul_one]
      have hpt1 : ((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z =
          w₁ z + starRingEnd ℂ (A₁_rev.eval z) := by
        dsimp [w₁]
        rw [hA_ev, map_add, Complex.conj_ofReal]
        calc
          ((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z
            = (starRingEnd ℂ z) ^ k * F₁ z + (c₁ : ℂ) * (F₁ z - 1) + (c₁ : ℂ) := by ring
          _ = (starRingEnd ℂ z) ^ k *
                ((∑ n ∈ Finset.range (k + 1), (((if n < k then h n else a') : ℝ) : ℂ) * z ^ n) +
                  z ^ (k + 1) * R₁ z) + (c₁ : ℂ) * (F₁ z - 1) + (c₁ : ℂ) := by
                rw [← hdecomp₁ z hzb]
          _ = z * R₁ z + (c₁ : ℂ) * (F₁ z - 1) +
                (((a' + c₁ : ℝ) : ℂ) +
                  starRingEnd ℂ (∑ n ∈ Finset.range k, ((h n : ℝ) : ℂ) * z ^ (k - n))) := by
                rw [mul_add, hsum_split, hzk_R]; push_cast; ring
      have hpow_m : (starRingEnd ℂ z) ^ ((m + 1) * k) =
          (starRingEnd ℂ z) ^ (m * k) * (starRingEnd ℂ z) ^ k := by
        rw [← pow_add]; congr 1; ring
      calc
        ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) * F₁ z
          = (starRingEnd ℂ z) ^ (m * k) * (((starRingEnd ℂ z) ^ k + (c₁ : ℂ)) * F₁ z) := by
              rw [hpow_m]; ring
        _ = (starRingEnd ℂ z) ^ (m * k) * w₁ z +
              starRingEnd ℂ (z ^ (m * k) * A₁_rev.eval z) := by
              rw [hpt1, map_mul, map_pow]; ring
    rw [hc_sp]
    have h0_holo : circleAverage (fun z ↦ z ^ (m * k) * A₁_rev.eval z) 0 1 = 0 :=
      circleAverage_holomorphic_zero_at_origin
        ((continuousOn_id.pow (m * k)).mul A₁_rev.continuousOn)
        (fun _ _ ↦ (differentiableAt_id.pow (m * k)).mul A₁_rev.differentiableAt)
        (by rw [zero_pow hmk_pos.ne', zero_mul])
    have h0_conj : circleAverage (fun z ↦ starRingEnd ℂ (z ^ (m * k) * A₁_rev.eval z)) 0 1 = 0 := by
      rw [circleAverage_conj_eq (G := fun z ↦ z ^ (m * k) * A₁_rev.eval z)
        (((continuous_circleMap 0 1).pow (m * k)).mul
          (A₁_rev.continuous.comp (continuous_circleMap 0 1))), h0_holo, map_zero]
    have j1 : IntervalIntegrable
        (fun θ : ℝ ↦ (starRingEnd ℂ (circleMap 0 1 θ)) ^ (m * k) * w₁ (circleMap 0 1 θ))
        volume 0 (2 * Real.pi) :=
      (((continuous_star.comp (continuous_circleMap 0 1)).pow (m * k)).mul
        hw₁_circ).intervalIntegrable _ _
    have j2 : IntervalIntegrable
        (fun θ : ℝ ↦ starRingEnd ℂ ((circleMap 0 1 θ) ^ (m * k) * A₁_rev.eval (circleMap 0 1 θ)))
        volume 0 (2 * Real.pi) :=
      (continuous_star.comp (((continuous_circleMap 0 1).pow (m * k)).mul
        (A₁_rev.continuous.comp (continuous_circleMap 0 1)))).intervalIntegrable _ _
    have hlin2 :
        circleAverage (fun z ↦
          (starRingEnd ℂ z) ^ (m * k) * w₁ z +
            starRingEnd ℂ (z ^ (m * k) * A₁_rev.eval z)) 0 1 =
        circleAverage (fun z ↦ (starRingEnd ℂ z) ^ (m * k) * w₁ z) 0 1 +
          circleAverage (fun z ↦ starRingEnd ℂ (z ^ (m * k) * A₁_rev.eval z)) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      rw [intervalIntegral.integral_add j1 j2]; ring
    rw [hlin2, h0_conj, add_zero]
  rw [hshift_eq]
  let u : ℂ → ℂ := fun z ↦ (starRingEnd ℂ z) ^ (m * k) * w₁ z
  have hu_circ : Continuous fun θ : ℝ ↦ u (circleMap 0 1 θ) :=
    ((continuous_star.comp (continuous_circleMap 0 1)).pow (m * k)).mul hw₁_circ
  have hu_l2 : circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 1 =
      (1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2 := by
    rw [← hD₁]
    refine circleAverage_congr_sphere fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    dsimp [u]
    rw [norm_mul, norm_pow, RingHomIsometric.norm_map, hz1, one_pow, one_mul]
  have hu_nn : 0 ≤ circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  set J : ℂ := circleAverage u 0 1
  by_cases hJ0 : J = 0
  · rw [hJ0, norm_zero, mul_zero, ← hu_l2]
    exact add_nonneg (mul_nonneg hτ.le hu_nn) (div_nonneg zero_le_one hτ.le)
  · have hJ_pos : 0 < ‖J‖ := norm_pos_iff.mpr hJ0
    let η : ℂ := starRingEnd ℂ J / ((‖J‖ : ℝ) : ℂ)
    have hη_nsq : Complex.normSq η = 1 := by
      dsimp [η]
      rw [Complex.normSq_div, Complex.normSq_conj, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, sq]
      exact div_self (mul_ne_zero hJ_pos.ne' hJ_pos.ne')
    have hηJ_re : (η * J).re = ‖J‖ := by
      dsimp [η]
      have hmul : (starRingEnd ℂ J / ((‖J‖ : ℝ) : ℂ)) * J = ((‖J‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ J), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        have hne : ((‖J‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ_pos.ne'
        push_cast; field_simp [hne]
      rw [hmul, Complex.ofReal_re]
    have hnn_diff : 0 ≤ circleAverage (fun z ↦ ‖((τ : ℂ) * η) * u z - 1‖ ^ 2) 0 1 := by
      rw [Real.circleAverage_def, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
    have hexp_diff :
        circleAverage (fun z ↦ ‖((τ : ℂ) * η) * u z - 1‖ ^ 2) 0 1 =
          τ ^ 2 * circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 1 + 1 - (2 * τ) * ‖J‖ := by
      have hpt :
          circleAverage (fun z ↦ ‖((τ : ℂ) * η) * u z - 1‖ ^ 2) 0 1 =
          circleAverage (fun z ↦
            (τ ^ 2 * ‖u z‖ ^ 2 + 1) - (2 * τ) * (η * u z).re) 0 1 := by
        refine circleAverage_congr_sphere fun z _ ↦ ?_
        simp only [← Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
          hη_nsq, mul_one, Complex.normSq_one, map_one, mul_one]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hpt]
      have k1 : IntervalIntegrable
          (fun θ : ℝ ↦ τ ^ 2 * ‖u (circleMap 0 1 θ)‖ ^ 2 + 1) volume 0 (2 * Real.pi) :=
        ((continuous_const.mul ((continuous_norm.comp hu_circ).pow 2)).add
          continuous_const).intervalIntegrable _ _
      have hcross_c : Continuous fun θ : ℝ ↦ η * u (circleMap 0 1 θ) :=
        continuous_const.mul hu_circ
      have k2 : IntervalIntegrable
          (fun θ : ℝ ↦ (2 * τ) * (η * u (circleMap 0 1 θ)).re) volume 0 (2 * Real.pi) :=
        (continuous_const.mul (Complex.continuous_re.comp hcross_c)).intervalIntegrable _ _
      have k1a : IntervalIntegrable
          (fun θ : ℝ ↦ τ ^ 2 * ‖u (circleMap 0 1 θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_norm.comp hu_circ).pow 2)).intervalIntegrable _ _
      have hlin_r :
          circleAverage (fun z ↦ (τ ^ 2 * ‖u z‖ ^ 2 + 1) - (2 * τ) * (η * u z).re) 0 1 =
          τ ^ 2 * circleAverage (fun z ↦ ‖u z‖ ^ 2) 0 1 + 1 -
            (2 * τ) * circleAverage (fun z ↦ (η * u z).re) 0 1 := by
        simp only [Real.circleAverage_def, smul_eq_mul]
        rw [intervalIntegral.integral_sub k1 k2,
          intervalIntegral.integral_add k1a intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul, sub_zero]
        have h2pi := Real.two_pi_pos.ne'
        field_simp [h2pi]
      have havg_ηJ : circleAverage (fun z ↦ (η * u z).re) 0 1 = ‖J‖ := by
        rw [circleAverage_re_of_continuous hcross_c]
        have hmul_c : circleAverage (fun z ↦ η * u z) 0 1 = η * J := by
          dsimp [J]
          simp only [Real.circleAverage_def, Complex.real_smul]
          rw [intervalIntegral.integral_const_mul]; ring
        rw [hmul_c, hηJ_re]
      rw [hlin_r, havg_ηJ]
    rw [hexp_diff, hu_l2] at hnn_diff
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : (2 * τ) * ‖J‖ ≤
        τ ^ 2 * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) + 1) hτ.le
    have h1 : ((2 * τ) * ‖J‖) / τ = 2 * ‖J‖ := by field_simp [hτ.ne']
    have h2 : (τ ^ 2 * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) + 1) / τ =
      τ * ((1 + c₁ ^ 2) * S ^ 2 - 1 - H_low - (a' + c₁) ^ 2) + 1 / τ := by
      field_simp [hτ.ne']
    linarith

private lemma two_le_abs_left_or_right_of_edge {a b : ℤ}
    (hdiff : |a - b| ≤ 1) (hsum : 3 ≤ |a + b|) :
    2 ≤ |a| ∨ 2 ≤ |b| := by
  rcases abs_cases (a - b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (a + b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega

/-- **Algebraic energy bound for Subcase A1 (`2 ≤ |a|`)**: whenever `1 < M < φ`, `0 ≤ E_low`,
`0 ≤ H_low`, `2 ≤ |(a : ℝ)|`, `H_low + (h_k + a)^2 ≤ M^2 - 1`, and `(h_k - ψ_k)^2 ≤ E_low * H_low`,
we have `30737 / 100000 < (log M)^2 + (1 / 2) * (E_low + ψ_k^2)`. -/
theorem subcase_A1_energy_lower_bound {M E_low H_low h_k ψ_k : ℝ} {a : ℤ}
    (hM1 : 1 < M) (hMφ : M < Real.goldenRatio)
    (hE_nn : 0 ≤ E_low) (_hH_nn : 0 ≤ H_low)
    (ha2 : (2 : ℝ) ≤ |(a : ℝ)|)
    (hparseval : H_low + (h_k + (a : ℝ)) ^ 2 ≤ M ^ 2 - 1)
    (hcs : (h_k - ψ_k) ^ 2 ≤ E_low * H_low) :
    (30737 : ℝ) / 100000 < (Real.log M) ^ 2 + (1 / 2) * (E_low + ψ_k ^ 2) := by
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hφ_lt : Real.goldenRatio < (13 : ℝ) / 8 := by
    dsimp [Real.goldenRatio]
    have h5 : Real.sqrt 5 < 9 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_cases hψ2 : 2 ≤ |ψ_k|
  · have h4 : (4 : ℝ) ≤ ψ_k ^ 2 := by rw [← sq_abs]; nlinarith
    have hlog_nn : 0 ≤ (Real.log M) ^ 2 := sq_nonneg _
    linarith
  · push Not at hψ2
    have hψa_sq : (ψ_k + (a : ℝ)) ^ 2 ≤ (1 + E_low) * (M ^ 2 - 1) := by
      rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
      · have hdh0 : (h_k - ψ_k) ^ 2 ≤ 0 := by rw [← hE0, zero_mul] at hcs; exact hcs
        have hhk : h_k = ψ_k := by nlinarith [sq_nonneg (h_k - ψ_k)]
        rw [← hE0, add_zero, one_mul, ← hhk]
        linarith
      · have hid :
            E_low * ((1 + E_low) * ((h_k + (a : ℝ)) ^ 2 + H_low) - (ψ_k + (a : ℝ)) ^ 2) =
              (E_low * (h_k + (a : ℝ)) + (h_k - ψ_k)) ^ 2 +
                (1 + E_low) * (E_low * H_low - (h_k - ψ_k) ^ 2) := by
          ring
        have hrhs_nn :
            0 ≤ (E_low * (h_k + (a : ℝ)) + (h_k - ψ_k)) ^ 2 +
              (1 + E_low) * (E_low * H_low - (h_k - ψ_k) ^ 2) :=
          add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
        have h1 : (ψ_k + (a : ℝ)) ^ 2 ≤ (1 + E_low) * ((h_k + (a : ℝ)) ^ 2 + H_low) := by
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2sub_sq : (2 - |ψ_k|) ^ 2 ≤ (ψ_k + (a : ℝ)) ^ 2 := by
      have habs : 2 - |ψ_k| ≤ |ψ_k + (a : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub (a : ℝ) (-ψ_k)
        rw [abs_neg, sub_neg_eq_add, add_comm] at htri
        linarith
      have hpos2 : 0 ≤ 2 - |ψ_k| := by linarith
      calc
        (2 - |ψ_k|) ^ 2 ≤ |ψ_k + (a : ℝ)| ^ 2 := by nlinarith
        _ = (ψ_k + (a : ℝ)) ^ 2 := sq_abs _
    have h2sub_le : (2 - |ψ_k|) ^ 2 ≤ (1 + E_low) * (M ^ 2 - 1) := h2sub_sq.trans hψa_sq
    have hM2_pos : 0 < M ^ 2 := by positivity
    have ht_pos : 0 < M ^ 2 - 1 := by nlinarith
    have hid2 :
        M ^ 2 * (M ^ 2 - 1) * (E_low + |ψ_k| ^ 2) - (M ^ 2 - 1) * (4 - M ^ 2) =
          M ^ 2 * ((1 + E_low) * (M ^ 2 - 1) - (2 - |ψ_k|) ^ 2) + (M ^ 2 * |ψ_k| - 2) ^ 2 := by
      ring
    rw [sq_abs] at hid2
    have hnn2 : 0 ≤ M ^ 2 * (M ^ 2 - 1) * (E_low + ψ_k ^ 2) - (M ^ 2 - 1) * (4 - M ^ 2) := by
      nlinarith [sq_nonneg (M ^ 2 * |ψ_k| - 2)]
    have hdiv : (4 - M ^ 2) / M ^ 2 ≤ E_low + ψ_k ^ 2 := by
      rw [div_le_iff₀ hM2_pos]; nlinarith
    have hrew4 : (4 - M ^ 2) / M ^ 2 = 4 * (M⁻¹) ^ 2 - 1 := by
      field_simp [hM2_pos.ne', hM_pos.ne']
    have hexp : 1 - Real.log M ≤ M⁻¹ := by
      have h := Real.add_one_le_exp (-Real.log M)
      rw [Real.exp_neg, Real.exp_log hM_pos] at h
      linarith
    have hinv_lt1 : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
    have hinv_gt : (8 : ℝ) / 13 < M⁻¹ := by
      have hlt : M < 13 / 8 := hMφ.trans hφ_lt
      rw [lt_inv_comm₀ (by norm_num) hM_pos]
      norm_num
      exact hlt
    have hlog_sq : (1 - M⁻¹) ^ 2 ≤ (Real.log M) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (M⁻¹ - 8 / 13)]

/-- **Dilogarithm lower window on `M(P₀)`**: any unit-endpoint integer polynomial `P₀ : ℤ[X]` with
`1 ≤ P₀.natDegree`, `1 < M(P₀)`, and `intHigherMahlerMeasure 2 P₀ ≤ 30737 / 100000` satisfies
`(19 : ℝ) / 16 < M(P₀)`. -/
theorem mahler_dilog_lower_window {P₀ : ℤ[X]}
    (hd : 1 ≤ P₀.natDegree) (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hle : intHigherMahlerMeasure 2 P₀ ≤ (30737 : ℝ) / 100000) :
    (19 : ℝ) / 16 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure := by
  set p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  set M : ℝ := p.mahlerMeasure
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hcd_ne : P₀.leadingCoeff ≠ 0 := fun h0 ↦ by simp [h0] at hcd
  have hdeg_p : p.natDegree = P₀.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) (by simpa using hcd_ne)
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_p; omega
  have hplc : ‖p.leadingCoeff‖ = 1 := by
    rw [← Polynomial.coeff_natDegree, hdeg_p]
    dsimp [p]; rw [Polynomial.coeff_map]
    change ‖((P₀.leadingCoeff : ℤ) : ℂ)‖ = 1
    rw [Complex.norm_intCast]
    exact_mod_cast hcd
  have hpc0 : ‖p.coeff 0‖ = 1 := by
    dsimp [p]; rw [Polynomial.coeff_map]
    change ‖((P₀.coeff 0 : ℤ) : ℂ)‖ = 1
    rw [Complex.norm_intCast]
    exact_mod_cast hc0
  let lam : Fin p.natDegree → ℂ := fun j ↦ diskRoot (polyRoots p j)
  have hlam_le1 : ∀ j : Fin p.natDegree, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  have hprod_id : (∏ j : Fin p.natDegree, ‖lam j‖) * M ^ 2 = 1 := by
    have h := prod_norm_diskRoot_polyRoots_mul_mahlerMeasure_sq hp_ne
    rw [hplc, hpc0, mul_one] at h
    exact h
  have hρ_eq : ∏ j : Fin p.natDegree, ‖lam j‖ = (M ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod_id
  set u : ℝ := M⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hM_pos
  have hu_lt1 : u < 1 := inv_lt_one_of_one_lt₀ hM1
  have hρ2 : (∏ j : Fin p.natDegree, ‖lam j‖) ^ 2 = u ^ 4 := by
    rw [hρ_eq]; dsimp [u]; field_simp [hM_pos.ne']
  have houter : realDilog (u ^ 4) ≤ outerPowerSumEnergy p.natDegree lam := by
    rw [← hρ2]
    exact outerPowerSumEnergy_ge_realDilog (hdeg_p ▸ hd) hlam_le1
  have hvar : intHigherMahlerMeasure 2 P₀ =
      (Real.log M) ^ 2 + (1 / 2) * outerPowerSumEnergy p.natDegree lam := by
    change higherMahlerMeasure 2 p = _
    rw [higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp_ne,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  have hdilog4 :
      ∑ n ∈ Finset.range 4, (u ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) ≤ realDilog (u ^ 4) :=
    sum_range_le_realDilog (by positivity) (pow_le_one₀ hu_pos.le hu_lt1.le) 4
  have hlog_ge : 1 - u ≤ Real.log M := by
    have h := Real.add_one_le_exp (-Real.log M)
    rw [Real.exp_neg, Real.exp_log hM_pos] at h
    dsimp [u]; linarith
  have hlog_sq : (1 - u) ^ 2 ≤ (Real.log M) ^ 2 := by nlinarith
  have hcomb :
      (1 - u) ^ 2 + (1 / 2) * ∑ n ∈ Finset.range 4, (u ^ 4) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) ≤
        (30737 : ℝ) / 100000 := by
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcomb
  by_contra hnot
  have hM_le : M ≤ (19 : ℝ) / 16 := le_of_not_gt hnot
  have hu_ge : (16 : ℝ) / 19 ≤ u := by
    dsimp [u]; rw [le_inv_comm₀ (by norm_num) hM_pos]; linarith
  by_cases h1 : (6 : ℝ) / 7 ≤ u
  · have hp1 : ((6 : ℝ) / 7) ^ 4 ≤ u ^ 4 := by gcongr
    have hp2 : (((6 : ℝ) / 7) ^ 4) ^ 2 ≤ (u ^ 4) ^ 2 := by gcongr
    have hp3 : (((6 : ℝ) / 7) ^ 4) ^ 3 ≤ (u ^ 4) ^ 3 := by gcongr
    have hp4 : (((6 : ℝ) / 7) ^ 4) ^ 4 ≤ (u ^ 4) ^ 4 := by gcongr
    norm_num at hp1 hp2 hp3 hp4 hcomb
    nlinarith [sq_nonneg (1 - u)]
  · push Not at h1
    by_cases h2 : (17 : ℝ) / 20 ≤ u
    · have h1u : ((1 : ℝ) / 7) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
      have hp1 : ((17 : ℝ) / 20) ^ 4 ≤ u ^ 4 := by gcongr
      have hp2 : (((17 : ℝ) / 20) ^ 4) ^ 2 ≤ (u ^ 4) ^ 2 := by gcongr
      have hp3 : (((17 : ℝ) / 20) ^ 4) ^ 3 ≤ (u ^ 4) ^ 3 := by gcongr
      have hp4 : 0 ≤ (u ^ 4) ^ 4 := by positivity
      norm_num at h1u hp1 hp2 hp3 hcomb
      linarith
    · push Not at h2
      have h1u : ((3 : ℝ) / 20) ^ 2 ≤ (1 - u) ^ 2 := by nlinarith
      have hp1 : ((16 : ℝ) / 19) ^ 4 ≤ u ^ 4 := by gcongr
      have hp2 : (((16 : ℝ) / 19) ^ 4) ^ 2 ≤ (u ^ 4) ^ 2 := by gcongr
      have hp3 : (((16 : ℝ) / 19) ^ 4) ^ 3 ≤ (u ^ 4) ^ 3 := by gcongr
      have hp4 : 0 ≤ (u ^ 4) ^ 4 := by positivity
      norm_num at h1u hp1 hp2 hp3 hcomb
      linarith

private lemma circleAverage_holomorphic_at_origin {G : ℂ → ℂ}
    (hcont : ContinuousOn G (Metric.closedBall 0 1))
    (hdiff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ G z) :
    circleAverage G 0 1 = G 0 := by
  have hcont' : ContinuousOn G (Metric.closedBall 0 |1|) := by rwa [abs_one]
  have hdiff' : ∀ z ∈ Metric.ball (0 : ℂ) |1| \ (∅ : Set ℂ), DifferentiableAt ℂ G z := by
    intro z hz
    rw [abs_one, Set.sdiff_empty] at hz
    exact hdiff z hz
  exact circleAverage_of_differentiable_on_off_countable Set.countable_empty hcont' hdiff'

private lemma coeff_zero_lt_of_mul_coeff_zero_lt_local {A E : ℂ[X]} {m₀ : ℕ}
    (hA0 : A.coeff 0 ≠ 0)
    (hzero : ∀ m : ℕ, m < m₀ → (A * E).coeff m = 0) :
    ∀ m : ℕ, m < m₀ → E.coeff m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hmk
      have hmul_m := hzero m hmk
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ A.coeff i * E.coeff j) m] at hmul_m
      rw [Finset.sum_eq_single 0] at hmul_m
      · simp only [Nat.sub_zero] at hmul_m
        exact (mul_eq_zero.mp hmul_m).resolve_left hA0
      · intro i hi hi0
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub_lt : m - i < m := by omega
        rw [ih (m - i) hsub_lt (hsub_lt.trans hmk), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot

private lemma exists_eq_X_pow_mul_of_coeff_lt_zero_local (E : ℂ[X]) (m₀ : ℕ)
    (hzero : ∀ m : ℕ, m < m₀ → E.coeff m = 0) :
    ∃ R : ℂ[X], E = X ^ m₀ * R ∧ R.eval 0 = E.coeff m₀ := by
  let R : ℂ[X] := ∑ i ∈ Finset.range (E.natDegree + 1), C (E.coeff (i + m₀)) * X ^ i
  refine ⟨R, ?_, ?_⟩
  · ext m
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ i : ℕ,
        (X ^ m₀ * (C (E.coeff (i + m₀)) * X ^ i)).coeff m =
          if m = i + m₀ then E.coeff (i + m₀) else 0 := fun i ↦ by
      have hcomm : X ^ m₀ * (C (E.coeff (i + m₀)) * X ^ i) =
          C (E.coeff (i + m₀)) * X ^ (i + m₀) := by
        rw [← mul_assoc, mul_comm (X ^ m₀), mul_assoc, ← pow_add, add_comm m₀ i]
      rw [hcomm, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hmk : m < m₀
    · rw [hzero m hmk, Finset.sum_eq_zero]
      intro i _; have hne : m ≠ i + m₀ := by omega
      simp [hne]
    · by_cases hmd : m ≤ E.natDegree
      · rw [Finset.sum_eq_single (m - m₀)]
        · have heq : m - m₀ + m₀ = m := by omega
          simp [heq]
        · intro i _ hne; have hne' : m ≠ i + m₀ := by omega
          simp [hne']
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hgt : E.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Finset.sum_eq_zero]
        intro i _
        by_cases heq : m = i + m₀
        · subst heq; simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        · simp [heq]
  · rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp [R]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro i _ hi0; rw [Polynomial.coeff_C_mul_X_pow]; simp [hi0.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

private lemma mahlerMeasure_eq_prod_polyRoots_local {p : ℂ[X]}
    (hcd : ‖p.leadingCoeff‖ = 1) :
    p.mahlerMeasure = ∏ j : Fin p.natDegree, max (1 : ℝ) ‖polyRoots p j‖ := by
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hcd, one_mul]
  rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get p.roots.toList]
  rw [List.map_ofFn, Fin.prod_ofFn]
  exact (Finset.prod_congr rfl fun _ _ ↦ rfl).trans
    (Fin.prod_congr' (M := ℝ) (fun j : Fin p.natDegree ↦ max (1 : ℝ) ‖polyRoots p j‖) hlen)

private lemma blaschkePair_closedDisk_local {ι : Type*} (S : Finset ι) (β : ι → ℂ)
    {η : ℂ} (hη : ‖η‖ = 1) (hβ : ∀ i ∈ S, ‖β i‖ < 1) :
    let U : ℂ[X] := C η * ∏ i ∈ S, (X - C (β i))
    let D : ℂ[X] := ∏ i ∈ S, (1 - C (starRingEnd ℂ (β i)) * X)
    D.eval 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖U.eval z‖ = ‖D.eval z‖) := by
  intro U D
  refine ⟨by dsimp [D]; simp [Polynomial.eval_prod], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp [D]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    intro h0
    have h1 : starRingEnd ℂ (β i) * z = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖starRingEnd ℂ (β i) * z‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, RingHomIsometric.norm_map] at hn
    have hlt : ‖β i‖ * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by simpa using hβ i hi)
    linarith
  · dsimp [U, D]
    rw [eval_mul, eval_C, Polynomial.eval_prod, Polynomial.eval_prod,
      norm_mul, hη, one_mul, norm_prod, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have hdiff := norm_one_sub_conj_mul_sq_sub_norm_sub_sq (β i) z
    rw [hz, one_pow, sub_self, mul_zero] at hdiff
    nlinarith [norm_nonneg (z - β i), norm_nonneg (1 - starRingEnd ℂ (β i) * z)]

private lemma trunc_square_decomp {k : ℕ} (hk : 1 ≤ k) (h : ℕ → ℝ) (h0 : h 0 = 1) (u v : ℝ) :
    let T₀ : ℂ[X] := ∑ m ∈ Finset.range k, C ((h m : ℝ) : ℂ) * X ^ m
    let P_u : ℂ[X] := T₀ + C (u : ℂ) * X ^ k
    let P_v : ℂ[X] := T₀ + C (v : ℂ) * X ^ k
    let w : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), h j * h (m - j)
    let σ : ℝ := ∑ j ∈ Finset.Ico 1 k, h j * h (k - j)
    let P_uv : ℂ[X] :=
      (∑ m ∈ Finset.range k, C ((w m : ℝ) : ℂ) * X ^ m) + C ((u + v + σ : ℝ) : ℂ) * X ^ k
    ∃ Q : ℂ[X], P_u * P_v - P_uv = X ^ (k + 1) * Q := by
  intro T₀ P_u P_v w σ P_uv
  have hT₀_coeff : ∀ m : ℕ, T₀.coeff m = if m < k then ((h m : ℝ) : ℂ) else 0 := by
    intro m
    dsimp [T₀]
    rw [Polynomial.finsetSum_coeff]
    by_cases hmk : m < k
    · rw [Finset.sum_eq_single m]
      · simp [hmk]
      · intro j _ hjm; rw [Polynomial.coeff_C_mul_X_pow]; simp [hjm.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hmk) hnot
    · simp only [hmk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hne : m ≠ j := by omega
      rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
  have hzero : ∀ n : ℕ, n < k + 1 → (P_u * P_v - P_uv).coeff n = 0 := by
    intro n hnk1
    rw [Polynomial.coeff_sub]
    have hPu : ∀ j : ℕ, P_u.coeff j =
        if j < k then ((h j : ℝ) : ℂ) else if j = k then (u : ℂ) else 0 := by
      intro j; dsimp [P_u]
      rw [Polynomial.coeff_add, hT₀_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j < k
      · have hne : j ≠ k := by omega
        simp [hjk, hne]
      · simp [hjk]
    have hPv : ∀ j : ℕ, P_v.coeff j =
        if j < k then ((h j : ℝ) : ℂ) else if j = k then (v : ℂ) else 0 := by
      intro j; dsimp [P_v]
      rw [Polynomial.coeff_add, hT₀_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j < k
      · have hne : j ≠ k := by omega
        simp [hjk, hne]
      · simp [hjk]
    have hPuv : ∀ j : ℕ, j ≤ k → P_uv.coeff j =
        if j < k then ((w j : ℝ) : ℂ) else ((u + v + σ : ℝ) : ℂ) := by
      intro j hjk_le; dsimp [P_uv]
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hjk : j < k
      · have hne : j ≠ k := by omega
        rw [Finset.sum_eq_single j]
        · simp [hjk, hne]
        · intro i _ hij; rw [Polynomial.coeff_C_mul_X_pow]; simp [hij.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hjk) hnot
      · have heq : j = k := by omega
        subst j
        simp only [lt_self_iff_false, ↓reduceIte, mul_one]
        have hs0 : (∑ x ∈ Finset.range k, (C ((w x : ℝ) : ℂ) * X ^ x).coeff k) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : k ≠ i := (Finset.mem_range.mp hi).ne'
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
        rw [hs0, zero_add]
    rw [hPuv n (Nat.lt_succ_iff.mp hnk1), Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P_u.coeff i * P_v.coeff j) n]
    by_cases hnk : n < k
    · simp only [hnk, ↓reduceIte]
      have hsum : (∑ i ∈ Finset.range (n + 1), P_u.coeff i * P_v.coeff (n - i)) =
          ((w n : ℝ) : ℂ) := by
        dsimp [w]; push_cast
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : i < k := by omega
        have h2 : n - i < k := by omega
        simp [hPu i, hPv (n - i), h1, h2]
      rw [hsum, sub_self]
    · have hne_eq : n = k := by omega
      subst n
      simp only [lt_self_iff_false, ↓reduceIte]
      have hr : Finset.range (k + 1) = insert k (insert 0 (Finset.Ico 1 k)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have h_at_k : P_u.coeff k * P_v.coeff (k - k) = (u : ℂ) := by
        rw [Nat.sub_self, hPu k, hPv 0]; simp [Nat.pos_of_ne_zero (by omega : k ≠ 0), h0]
      have h_at_0 : P_u.coeff 0 * P_v.coeff (k - 0) = (v : ℂ) := by
        rw [Nat.sub_zero, hPu 0, hPv k]; simp [Nat.pos_of_ne_zero (by omega : k ≠ 0), h0]
      have h_mid : (∑ i ∈ Finset.Ico 1 k, P_u.coeff i * P_v.coeff (k - i)) = (σ : ℂ) := by
        dsimp [σ]; push_cast
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_Ico.mp hi
        have h2 : k - i < k := by omega
        simp [hPu i, hPv (k - i), hi'.2, h2]
      rw [h_at_k, h_at_0, h_mid]; push_cast; ring
  obtain ⟨Q, hQ, _⟩ := exists_eq_X_pow_mul_of_coeff_lt_zero_local _ (k + 1) hzero
  exact ⟨Q, hQ⟩

/-- Bundled Hardy–Blaschke–Parseval system for a subgolden unit-endpoint integer polynomial `P₀`
with two-sided edge gap `k` (`1 ≤ k`, `2 * k < P₀.natDegree`). -/
structure SubgoldenAnalyticSystem (P₀ : ℤ[X]) (k : ℕ) where
  ψ : ℕ → ℝ
  h : ℕ → ℝ
  w : ℕ → ℝ
  E_low : ℝ
  E_tail : ℝ
  H_low : ℝ
  W_low : ℝ
  σ : ℝ
  Φ_k : ℝ
  B₁ : ℂ → ℂ
  B₂ : ℂ → ℂ
  hm2_eq :
    intHigherMahlerMeasure 2 P₀ =
      (Real.log ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure)) ^ 2 +
        (1 / 2) * (E_low + (ψ k) ^ 2 + E_tail)
  hE_low_def : E_low = ∑ m ∈ Finset.Ico 1 k, (ψ m) ^ 2
  hE_low_nonneg : 0 ≤ E_low
  hE_tail_nonneg : 0 ≤ E_tail
  hH_low_nonneg : 0 ≤ H_low
  hW_low_nonneg : 0 ≤ W_low
  hψ_radial :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ r ^ (n + 1) * |ψ (n + 1)|) ∧
        (∑' n : ℕ, r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2) ≤ E_tail
  hσ_abs : |σ| ≤ H_low
  hcs_hk : (h k - ψ k) ^ 2 ≤ E_low * H_low
  hcs_coupled : 2 * (h k - ψ k) ^ 2 ≤ E_low * (H_low + Real.sqrt (H_low ^ 2 - σ ^ 2))
  hcs_wk :
    (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 * Φ_k -
      (2 * ψ k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) +
        ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ))) ^ 2 ≤
      4 * E_low * W_low
  hΦ_k_def :
    ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 * Φ_k =
      2 * h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) +
        ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ) + σ
  hH_a :
    H_low +
      (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 /
        (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 - 1)) *
        (h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)) ^ 2 ≤
      ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 - 1
  hH_b :
    H_low +
      (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 /
        (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 - 1)) *
        (h k + ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) ^ 2 ≤
      ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 - 1
  hW_plus :
    W_low +
      (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 4 /
        (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 4 - 1)) *
        (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 * Φ_k +
          (((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) -
            ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ))) ^ 2 ≤
      ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 4 - 1
  hW_minus :
    W_low +
      (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 4 /
        (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 4 - 1)) *
        (((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 * Φ_k -
          (((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) -
            ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ))) ^ 2 ≤
      ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 4 - 1
  hB₁_cont : ContinuousOn B₁ (Metric.closedBall 0 1)
  hB₂_cont : ContinuousOn B₂ (Metric.closedBall 0 1)
  hB₁_unimod : ∀ z : ℂ, ‖z‖ = 1 → ‖B₁ z‖ = 1
  hB₂_unimod : ∀ z : ℂ, ‖z‖ = 1 → ‖B₂ z‖ = 1
  havg_B₁ :
    ∀ r n : ℕ,
      circleAverage (fun z ↦ (B₁ z * B₂ z) ^ r * (B₁ z) ^ n) 0 1 =
        (((((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (2 * r + n))⁻¹ : ℝ) : ℂ)
  havg_B₂ :
    ∀ r n : ℕ,
      circleAverage (fun z ↦ (B₁ z * B₂ z) ^ r * (B₂ z) ^ n) 0 1 =
        (((((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (2 * r + n))⁻¹ : ℝ) : ℂ)
  havg_pos_B₁ :
    ∀ r n m : ℕ, 1 ≤ m →
      circleAverage (fun z ↦ z ^ (m * k) * ((B₁ z * B₂ z) ^ r * (B₁ z) ^ n)) 0 1 = 0
  havg_pos_B₂ :
    ∀ r n m : ℕ, 1 ≤ m →
      circleAverage (fun z ↦ z ^ (m * k) * ((B₁ z * B₂ z) ^ r * (B₂ z) ^ n)) 0 1 = 0
  havg_diff :
    ∀ r n : ℕ, 1 ≤ n →
      circleAverage (fun z ↦
        (starRingEnd ℂ z) ^ k * ((B₁ z * B₂ z) ^ r * ((B₁ z) ^ n - (B₂ z) ^ n))) 0 1 =
        ((((n : ℝ) * (((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) -
          ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ))) /
          ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (2 * r + n) : ℝ) : ℂ)
  havg_k_B₁ :
    circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * B₁ z) 0 1 =
      (((h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)) /
        (P₀.map (Int.castRingHom ℂ)).mahlerMeasure : ℝ) : ℂ)
  havg_k_B₂ :
    circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * B₂ z) 0 1 =
      (((h k + ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) /
        (P₀.map (Int.castRingHom ℂ)).mahlerMeasure : ℝ) : ℂ)
  havg_k_B₁_sq :
    circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z) ^ 2) 0 1 =
      ((Φ_k + (((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) -
        ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) /
        ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 : ℝ) : ℂ)
  havg_k_B₂_sq :
    circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₂ z) ^ 2) 0 1 =
      ((Φ_k - (((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ) -
        ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) /
        ((P₀.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 : ℝ) : ℂ)
  havg_k_Φ :
    circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z * B₂ z)) 0 1 = (Φ_k : ℂ)
  hschur_cross :
    ∀ c₁ c₂ τ : ℝ, 0 < τ →
      let M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
      let a' : ℝ := h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)
      let b' : ℝ := h k + ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)
      2 * ‖((M ^ 2 : ℝ) : ℂ) *
          circleAverage (fun z ↦
            (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
              B₁ z * starRingEnd ℂ (B₂ z)) 0 1 -
          ((1 + H_low + (a' + c₁) * (b' + c₂) : ℝ) : ℂ)‖ ≤
        τ * ((1 + c₁ ^ 2) * M ^ 2 - 1 - H_low - (a' + c₁) ^ 2) +
          ((1 + c₂ ^ 2) * M ^ 2 - 1 - H_low - (b' + c₂) ^ 2) / τ
  hschur_shift_B₁ :
    ∀ (m : ℕ), 1 ≤ m → ∀ (c₁ τ : ℝ), 0 < τ →
      let M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
      let a' : ℝ := h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)
      2 * ‖(M : ℂ) *
          circleAverage (fun z ↦
            ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
              B₁ z) 0 1‖ ≤
        τ * ((1 + c₁ ^ 2) * M ^ 2 - 1 - H_low - (a' + c₁) ^ 2) + 1 / τ
  hradial_ae :
    ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      Filter.Tendsto
        (fun r : ℝ ↦
          (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) *
            Complex.exp (-Complex.I * ((((P₀.natDegree : ℕ) : ℝ) * t +
              2 * ∑' n : ℕ, r ^ (n + 1) * ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) : ℝ)))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (starRingEnd ℂ (B₁ (circleMap 0 1 t) * B₂ (circleMap 0 1 t))))

private lemma conv_exp_recurrence_cs {k : ℕ} (hk : 1 ≤ k) (ψ h : ℕ → ℝ) (hh0 : h 0 = 1)
    (hrec : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      ((r : ℝ)) * h r =
        ∑ s ∈ Finset.range r, (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * h (r - (s + 1))) :
    let w : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), h j * h (m - j)
    let σ : ℝ := ∑ m ∈ Finset.Ico 1 k, h m * h (k - m)
    let E_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (ψ m) ^ 2
    let W_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (w m) ^ 2
    (2 * h k + σ - 2 * ψ k) ^ 2 ≤ 4 * E_low * W_low := by
  intro w σ E_low W_low
  have hw0 : w 0 = 1 := by dsimp [w]; simp [hh0]
  have hwk_eq : w k = 2 * h k + σ := by
    dsimp [w]
    have hr : Finset.range (k + 1) = insert k (insert 0 (Finset.Ico 1 k)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Nat.sub_self, Nat.sub_zero, hh0]
    dsimp [σ]; ring
  have hkw : ((k : ℝ)) * w k =
      2 * ∑ s ∈ Finset.range k, (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * w (k - (s + 1)) := by
    have hsplit : ((k : ℝ)) * w k =
        (∑ j ∈ Finset.range (k + 1), (((j : ℝ)) * h j) * h (k - j)) +
          ∑ j ∈ Finset.range (k + 1), h j * ((((k - j : ℕ) : ℝ)) * h (k - j)) := by
      dsimp [w]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnat : ((j + (k - j) : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.add_sub_of_le hj_le]
      rw [Nat.cast_add] at hnat
      rw [← hnat]; ring
    have hrefl : (∑ j ∈ Finset.range (k + 1), h j * ((((k - j : ℕ) : ℝ)) * h (k - j))) =
        ∑ j ∈ Finset.range (k + 1), (((j : ℝ)) * h j) * h (k - j) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : k + 1 - 1 - j = k - j := by omega
      have h2 : k - (k - j) = j := by omega
      rw [h1, h2]; ring
    rw [hsplit, hrefl, ← two_mul]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hsub_sum :
        (∑ j ∈ Finset.range k, ((((j + 1 : ℕ) : ℝ)) * h (j + 1)) * h (k - (j + 1))) =
        ∑ j ∈ Finset.range k,
          ∑ s ∈ Finset.range (j + 1),
            (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * (h (j - s) * h (k - 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [hrec (j + 1) (by omega) (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : j + 1 - (s + 1) = j - s := by omega
      have h2 : k - (j + 1) = k - 1 - j := by omega
      rw [h1, h2]; ring
    rw [hsub_sum]
    have hrhs :
        (∑ s ∈ Finset.range k, (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * w (k - (s + 1))) =
        ∑ s ∈ Finset.range k,
          ∑ i ∈ Finset.range (k - (s + 1) + 1),
            (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * (h i * h (k - (s + 1) - i)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [w]; rw [Finset.mul_sum]
    rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ j : ℕ, ℕ) _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ s : ℕ, ℕ))
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hj, hs⟩
      have hj' : p.1 < k := Finset.mem_range.mp hj
      have hs' : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · rcases Finset.mem_sigma.mp hp₁ with ⟨_, hs₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hs₂⟩
      have hs₁' : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
      have hs₂' : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂)
      have hfst : p₁.2 = p₂.2 := congr_arg Sigma.fst heq
      have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congr_arg Sigma.snd heq
      rcases p₁ with ⟨j₁, s₁⟩; rcases p₂ with ⟨j₂, s₂⟩
      dsimp at hs₁' hs₂' hfst hsnd
      have hj_eq : j₁ = j₂ := by omega
      subst hfst hj_eq; rfl
    · rcases Finset.mem_sigma.mp hq with ⟨hs, hi⟩
      have hs' : q.1 < k := Finset.mem_range.mp hs
      have hi' : q.2 ≤ k - (q.1 + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ⟨⟨q.1 + q.2, q.1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
      rcases q with ⟨s, i⟩; simp
    · rcases Finset.mem_sigma.mp hp with ⟨hj, hs⟩
      have hj' : p.1 < k := Finset.mem_range.mp hj
      have hs' : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : k - 1 - p.1 = k - (p.2 + 1) - (p.1 - p.2) := by omega
      dsimp; rw [hsub]
  -- Split off `s = k - 1` (`s + 1 = k`) and apply Cauchy–Schwarz on `Ico 1 k`
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
  rw [Finset.sum_range_succ, Nat.sub_self, hw0, mul_one] at hkw
  have hreindex :
      (∑ s ∈ Finset.range k', (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * w (k' + 1 - (s + 1))) =
        ∑ m ∈ Finset.Ico 1 (k' + 1), (((m : ℝ)) * ψ m) * w (k' + 1 - m) := by
    refine Finset.sum_bij (fun s _ ↦ s + 1)
      (fun s hs ↦ Finset.mem_Ico.mpr ⟨by omega, Nat.add_lt_add_right (Finset.mem_range.mp hs) 1⟩)
      (fun s₁ _ s₂ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega),
        Nat.sub_add_cancel (Finset.mem_Ico.mp hm).1⟩)
      (fun _ _ ↦ rfl)
  rw [hreindex, hwk_eq] at hkw
  have hdiff_eq :
      2 * h (k' + 1) + σ - 2 * ψ (k' + 1) =
        2 * ∑ m ∈ Finset.Ico 1 (k' + 1),
          (((m : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ m) * w (k' + 1 - m) := by
    have hdiv := congr_arg (fun y : ℝ ↦ y / ((k' + 1 : ℕ) : ℝ)) hkw
    rw [mul_div_cancel_left₀ (2 * h (k' + 1) + σ) hk_pos.ne'] at hdiv
    have hrhs_div :
        (2 * (∑ m ∈ Finset.Ico 1 (k' + 1), ((m : ℝ) * ψ m) * w (k' + 1 - m) +
          ((k' + 1 : ℕ) : ℝ) * ψ (k' + 1))) / ((k' + 1 : ℕ) : ℝ) =
        2 * (∑ m ∈ Finset.Ico 1 (k' + 1),
          (((m : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ m) * w (k' + 1 - m)) + 2 * ψ (k' + 1) := by
      have hsum_div :
          (∑ m ∈ Finset.Ico 1 (k' + 1), ((m : ℝ) * ψ m) * w (k' + 1 - m)) /
            ((k' + 1 : ℕ) : ℝ) =
          ∑ m ∈ Finset.Ico 1 (k' + 1),
            (((m : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ m) * w (k' + 1 - m) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      calc
        (2 * (∑ m ∈ Finset.Ico 1 (k' + 1), ((m : ℝ) * ψ m) * w (k' + 1 - m) +
            ((k' + 1 : ℕ) : ℝ) * ψ (k' + 1))) / ((k' + 1 : ℕ) : ℝ)
          = 2 * ((∑ m ∈ Finset.Ico 1 (k' + 1), ((m : ℝ) * ψ m) * w (k' + 1 - m)) /
              ((k' + 1 : ℕ) : ℝ)) +
            2 * ((((k' + 1 : ℕ) : ℝ) * ψ (k' + 1)) / ((k' + 1 : ℕ) : ℝ)) := by ring
        _ = 2 * (∑ m ∈ Finset.Ico 1 (k' + 1),
              (((m : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ m) * w (k' + 1 - m)) + 2 * ψ (k' + 1) := by
            rw [hsum_div, mul_div_cancel_left₀ _ hk_pos.ne']
    linarith
  rw [hdiff_eq]
  have hW_rev : (∑ m ∈ Finset.Ico 1 (k' + 1), (w (k' + 1 - m)) ^ 2) = W_low :=
    sum_Ico_reflect (k' + 1) (fun m ↦ (w m) ^ 2)
  have hu_le :
      (∑ m ∈ Finset.Ico 1 (k' + 1), (((m : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ m) ^ 2) ≤ E_low := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_lt : m < k' + 1 := (Finset.mem_Ico.mp hm).2
    have hle1 : (m : ℝ) / ((k' + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hk_pos).mpr (by exact_mod_cast hm_lt.le)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hle1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 (k' + 1))
    (fun m ↦ ((m : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ m) (fun m ↦ w (k' + 1 - m))
  rw [hW_rev] at hcs
  have hW_nn : 0 ≤ W_low := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_right hu_le hW_nn)
  nlinarith

private lemma circleMap_zero_one_roots_ae_ne_zero {G : ℂ[X]} (hG : G ≠ 0) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → G.eval (circleMap 0 1 t) ≠ 0 := by
  have hinj : Set.InjOn (circleMap 0 1) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨m, hm⟩ := heq
    have hm' : (t₁ : ℂ) = (t₂ : ℂ) + (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc
        (t₁ : ℂ) * Complex.I = (t₂ : ℂ) * Complex.I + (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
        _ = ((t₂ : ℂ) + (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    have hre := congr_arg Complex.re hm'
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have h2pi := Real.two_pi_pos
    rcases ht₁ with ⟨ht₁0, ht₁2⟩
    rcases ht₂ with ⟨ht₂0, ht₂2⟩
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by
      have : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
      nlinarith
    have hm_lt : (m : ℝ) < 1 := by
      have : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
      nlinarith
    have hm0 : m = 0 := by
      have h1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
      have h2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    subst hm0
    push_cast at hre
    linarith
  let Z : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | G.eval (circleMap 0 1 t) = 0}
  let Z₀ : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    circleMap 0 1 t ∈ (G.roots.toFinset : Set ℂ)}
  have hZ₀_fin : Z₀.Finite := by
    refine Set.Finite.of_finite_image ?_ (hinj.mono fun t ht ↦ ht.1)
    refine (G.roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ht.2
  have hZ_sub : Z ⊆ insert (2 * Real.pi) Z₀ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1.2 with rfl | hlt
    · exact Set.mem_insert _ _
    · right
      refine ⟨⟨ht.1.1, hlt⟩, ?_⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hG]
      exact ht.2
  have hZ_fin : Z.Finite := (hZ₀_fin.insert (2 * Real.pi)).subset hZ_sub
  have hmeas0 : volume Z = 0 := hZ_fin.measure_zero volume
  rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
  have hcompl :
      {t : ℝ | t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → G.eval (circleMap 0 1 t) ≠ 0}ᶜ = Z := by
    ext t
    change (¬ (t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → G.eval (circleMap 0 1 t) ≠ 0)) ↔
      (t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ G.eval (circleMap 0 1 t) = 0)
    tauto
  rw [hcompl]
  exact hmeas0

set_option maxHeartbeats 800000 in
/-- **Master Hardy–Blaschke–Parseval System**: every unit-endpoint integer polynomial `P₀ : ℤ[X]`
with `1 < M(P₀)`, `1 ≤ k`, `2 * k < P₀.natDegree`, and two-sided edge gap `k` admits a
`SubgoldenAnalyticSystem P₀ k`. -/
theorem blaschke_taylor_and_parseval_system {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) :
    Nonempty (SubgoldenAnalyticSystem P₀ k) := by
  set d : ℕ := P₀.natDegree
  set p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
  set M : ℝ := p.mahlerMeasure
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hu0_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hd1 : 1 ≤ d := by omega
  have hcd_ne_int : P₀.leadingCoeff ≠ 0 := fun h0 ↦ by simp [h0] at hcd
  have hdeg_p : p.natDegree = d :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) (by simpa using hcd_ne_int)
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_p; omega
  set c₀ : ℂ := p.coeff 0
  set c_d : ℂ := p.leadingCoeff
  have hc0_eq : c₀ = ((P₀.coeff 0 : ℤ) : ℂ) := by dsimp [c₀, p]; simp [Polynomial.coeff_map]
  have hcd_eq : c_d = ((P₀.leadingCoeff : ℤ) : ℂ) := by
    dsimp [c_d]; rw [← Polynomial.coeff_natDegree, hdeg_p]
    dsimp [p, d]; simp [Polynomial.coeff_map]
  have hc0_norm : ‖c₀‖ = 1 := by rw [hc0_eq, Complex.norm_intCast]; exact_mod_cast hc0
  have hcd_norm : ‖c_d‖ = 1 := by rw [hcd_eq, Complex.norm_intCast]; exact_mod_cast hcd
  have hc0_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc0_norm]; exact one_ne_zero)
  have hcd_ne : c_d ≠ 0 := norm_ne_zero_iff.mp (by rw [hcd_norm]; exact one_ne_zero)
  have hc0_sq : P₀.coeff 0 * P₀.coeff 0 = 1 := by
    rcases abs_cases (P₀.coeff 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  have hcd_sq : P₀.leadingCoeff * P₀.leadingCoeff = 1 := by
    rcases abs_cases (P₀.leadingCoeff) with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  have hc0_inv : c₀⁻¹ = c₀ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hc0_eq, ← Int.cast_mul, hc0_sq, Int.cast_one]
  have hcd_conj : starRingEnd ℂ c_d = c_d := by rw [hcd_eq]; exact map_intCast _ _
  have hcd_conj_inv : (starRingEnd ℂ c_d)⁻¹ = c_d := by
    rw [hcd_conj]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hcd_eq, ← Int.cast_mul, hcd_sq, Int.cast_one]
  set a : ℤ := P₀.coeff 0 * P₀.coeff k
  set b : ℤ := P₀.leadingCoeff * P₀.coeff (d - k)
  let α : Fin p.natDegree → ℂ := polyRoots p
  let lam : Fin p.natDegree → ℂ := fun j ↦ diskRoot (α j)
  have hlam_le1 : ∀ j : Fin p.natDegree, ‖lam j‖ ≤ 1 := fun j ↦ norm_diskRoot_le_one _
  let G : ℂ[X] := conjOuterPoly p.natDegree lam
  have hG0 : G.coeff 0 = 1 := outerPoly_coeff_zero p.natDegree _
  have hG_eval0 : G.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hG0]
  have hG_ne : G ≠ 0 := fun h0 ↦ by simp [h0] at hG_eval0
  -- Real sequences `ψ, h, w`
  let ψ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (powerSum p.natDegree lam n).re / (n : ℝ)
  let h : ℕ → ℝ := fun m ↦ (truncExpSeq p.natDegree lam m).re
  let w : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), h j * h (m - j)
  let E_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (ψ m) ^ 2
  let E_tail : ℝ := outerPowerSumEnergy p.natDegree lam - E_low - (ψ k) ^ 2
  let H_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (h m) ^ 2
  let W_low : ℝ := ∑ m ∈ Finset.Ico 1 k, (w m) ^ 2
  let σ : ℝ := ∑ m ∈ Finset.Ico 1 k, h m * h (k - m)
  let Φ_k : ℝ := (2 * h k + (a : ℝ) + (b : ℝ) + σ) / M ^ 2
  have hps_real : ∀ n : ℕ, powerSum p.natDegree lam n = ((powerSum p.natDegree lam n).re : ℂ) := by
    intro n
    exact (Complex.conj_eq_iff_re.mp (powerSum_conj_of_intPoly P₀ n)).symm
  have hps_eq_ψ : ∀ n : ℕ, 1 ≤ n →
      powerSum p.natDegree lam n = (((n : ℝ) * ψ n : ℝ) : ℂ) := by
    intro n hn
    have hnn0 : n ≠ 0 := by omega
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hnn0
    rw [hps_real n]
    congr 1
    dsimp [ψ]
    simp [hnn0, mul_div_cancel₀ _ hne]
  have htrunc_real : ∀ m : ℕ, truncExpSeq p.natDegree lam m = ((h m : ℝ) : ℂ) := by
    intro m
    exact (Complex.conj_eq_iff_re.mp (truncExpSeq_conj_of_intPoly P₀ m)).symm
  have hh0 : h 0 = 1 := by dsimp [h]; simp
  have hw0 : w 0 = 1 := by dsimp [w]; simp [hh0]
  -- Energy decomposition & tail summability
  have hm2_eq : intHigherMahlerMeasure 2 P₀ =
      (Real.log M) ^ 2 + (1 / 2) * (E_low + (ψ k) ^ 2 + E_tail) := by
    change higherMahlerMeasure 2 p = _
    rw [higherMahlerMeasure_two_eq_add_half_outerPowerSumEnergy hp_ne,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    dsimp [E_tail]; ring
  have hps_term_eq : ∀ n : ℕ,
      ‖powerSum p.natDegree lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) = (ψ (n + 1)) ^ 2 := by
    intro n
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hne : ((n + 1 : ℝ)) ≠ 0 := by positivity
    rw [hps_eq_ψ (n + 1) hn1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast; field_simp [hne]
  have hsum_energy : Summable (fun n : ℕ ↦ (ψ (n + 1)) ^ 2) := by
    have h0 : ∀ i : Fin 0, ‖(Fin.elim0 i : ℂ)‖ ≤ 1 := fun i ↦ Fin.elim0 i
    have hs := summable_translatedOuterEnergy_term hlam_le1 h0
    have hps0 : ∀ m : ℕ, powerSum 0 Fin.elim0 m = 0 := fun _ ↦ by simp [powerSum]
    have hs' : Summable (fun n : ℕ ↦
        ‖powerSum p.natDegree lam (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
      simpa [hps0] using hs
    exact hs'.congr hps_term_eq
  have hprefix_k : (∑ n ∈ Finset.range k, (ψ (n + 1)) ^ 2) = E_low + (ψ k) ^ 2 := by
    obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    rw [Finset.sum_range_succ]
    congr 1
    dsimp [E_low]
    refine Finset.sum_bij (fun s _ ↦ s + 1)
      (fun s hs ↦ Finset.mem_Ico.mpr ⟨by omega, Nat.add_lt_add_right (Finset.mem_range.mp hs) 1⟩)
      (fun s₁ _ s₂ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega),
        Nat.sub_add_cancel (Finset.mem_Ico.mp hm).1⟩)
      (fun _ _ ↦ rfl)
  have hE_tail_tsum : E_tail = ∑' n : ℕ, (ψ (k + 1 + n)) ^ 2 := by
    have htsum_eq : outerPowerSumEnergy p.natDegree lam = ∑' n : ℕ, (ψ (n + 1)) ^ 2 :=
      tsum_congr hps_term_eq
    have hsplit := hsum_energy.sum_add_tsum_nat_add k
    have htail_congr : (∑' i : ℕ, (ψ (i + k + 1)) ^ 2) = ∑' n : ℕ, (ψ (k + 1 + n)) ^ 2 :=
      tsum_congr fun n ↦ by congr 2; omega
    rw [hprefix_k, htail_congr] at hsplit
    dsimp [E_tail]
    linarith
  have hE_tail_nn : 0 ≤ E_tail := by
    rw [hE_tail_tsum]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hψ_radial : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ r ^ (n + 1) * |ψ (n + 1)|) ∧
        (∑' n : ℕ, r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2) ≤ E_tail := by
    intro r hr0 hr1
    refine ⟨?_, ?_⟩
    · have hgeom : Summable (fun n : ℕ ↦ ((p.natDegree : ℝ) * r) * r ^ n) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left _
      refine Summable.of_norm_bounded hgeom fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _), abs_abs, pow_succ']
      have hψ_le : |ψ (n + 1)| ≤ (p.natDegree : ℝ) := by
        have h1 : ‖powerSum p.natDegree lam (n + 1)‖ ≤ (p.natDegree : ℝ) :=
          norm_powerSum_le_of_le_one hlam_le1 (n + 1)
        rw [hps_eq_ψ (n + 1) (Nat.succ_pos n), Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))] at h1
        have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith [abs_nonneg (ψ (n + 1))]
      have hrr_nn : 0 ≤ r * r ^ n := mul_nonneg hr0 (pow_nonneg hr0 n)
      calc
        r * r ^ n * |ψ (n + 1)| ≤ r * r ^ n * (p.natDegree : ℝ) :=
          mul_le_mul_of_nonneg_left hψ_le hrr_nn
        _ = (p.natDegree : ℝ) * r * r ^ n := by ring
    · rw [hE_tail_tsum]
      have hsum_tail : Summable (fun n : ℕ ↦ (ψ (k + 1 + n)) ^ 2) := by
        have hs := (summable_nat_add_iff k).mpr hsum_energy
        exact hs.congr fun n ↦ by congr 2; omega
      have hle_term : ∀ n : ℕ,
          r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2 ≤ (ψ (k + 1 + n)) ^ 2 := fun n ↦
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)
      have hsum_r : Summable (fun n : ℕ ↦ r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2) :=
        Summable.of_norm_bounded hsum_tail fun n ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _))]
          exact hle_term n
      exact hsum_r.tsum_le_tsum hle_term hsum_tail
  -- Recurrence for `h` and Cauchy–Schwarz bounds
  have hh_rec : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      ((r : ℝ)) * h r =
        ∑ s ∈ Finset.range r, (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * h (r - (s + 1)) := by
    intro r hr1 hrk
    have hm := mul_truncExpSeq_eq_sum p.natDegree lam hr1
    have hre := congr_arg Complex.re hm
    rw [htrunc_real r] at hre
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < r := Finset.mem_range.mp hs
    have hs_le_d : s + 1 ≤ p.natDegree := by omega
    rw [htrunc_real (r - (s + 1))]
    unfold truncConjPowerSum
    have hs1_pos : 1 ≤ s + 1 := Nat.succ_pos s
    simp only [hs1_pos, hs_le_d, and_self, ↓reduceIte]
    rw [powerSum_conj_of_intPoly P₀ (s + 1), hps_eq_ψ (s + 1) (Nat.succ_pos s)]
    simp [Complex.mul_re]
  have hdh_eq : h k - ψ k = ∑ r ∈ Finset.Ico 1 k, ((r : ℝ) / k) * ψ r * h (k - r) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hrec_k := hh_rec k hk1 le_rfl
    obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    rw [Finset.sum_range_succ, Nat.sub_self, hh0, mul_one] at hrec_k
    have hreindex :
        (∑ s ∈ Finset.range k', (((s + 1 : ℕ) : ℝ) * ψ (s + 1)) * h (k' + 1 - (s + 1))) =
          ∑ r ∈ Finset.Ico 1 (k' + 1), (((r : ℝ)) * ψ r) * h (k' + 1 - r) := by
      refine Finset.sum_bij (fun s _ ↦ s + 1)
        (fun s hs ↦ Finset.mem_Ico.mpr ⟨by omega, Nat.add_lt_add_right (Finset.mem_range.mp hs) 1⟩)
        (fun s₁ _ s₂ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
          Nat.sub_add_cancel (Finset.mem_Ico.mp hr).1⟩)
        (fun _ _ ↦ rfl)
    rw [hreindex] at hrec_k
    have hdiv := congr_arg (fun y : ℝ ↦ y / ((k' + 1 : ℕ) : ℝ)) hrec_k
    rw [mul_div_cancel_left₀ (h (k' + 1)) hk_pos.ne', add_div,
      mul_div_cancel_left₀ (ψ (k' + 1)) hk_pos.ne', Finset.sum_div] at hdiv
    have hcongr :
        (∑ x ∈ Finset.Ico 1 (k' + 1), ((x : ℝ) * ψ x * h (k' + 1 - x)) / ((k' + 1 : ℕ) : ℝ)) =
          ∑ r ∈ Finset.Ico 1 (k' + 1), ((r : ℝ) / ((k' + 1 : ℕ) : ℝ)) * ψ r * h (k' + 1 - r) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  obtain ⟨hσ_abs, hcs_hk', hcs_coupled'⟩ := reversal_symmetrized_cauchy_schwarz hk1 ψ h
  rw [← hdh_eq] at hcs_hk' hcs_coupled'
  have hcs_wk_raw := conv_exp_recurrence_cs hk1 ψ h hh0 hh_rec
  have hΦ_k_def : M ^ 2 * Φ_k = 2 * h k + (a : ℝ) + (b : ℝ) + σ := by
    dsimp [Φ_k]; field_simp [hM_pos.ne']
  have hcs_wk : (M ^ 2 * Φ_k - (2 * ψ k + (a : ℝ) + (b : ℝ))) ^ 2 ≤ 4 * E_low * W_low := by
    have heq : M ^ 2 * Φ_k - (2 * ψ k + (a : ℝ) + (b : ℝ)) = 2 * h k + σ - 2 * ψ k := by
      rw [hΦ_k_def]; ring
    rw [heq]; exact hcs_wk_raw
  -- Construct Blaschke rational pairs `B₁ = U₁ / D₁` and `B₂ = U₂ / D₂`
  have hp_fac : p = C c_d * ∏ j : Fin p.natDegree, (X - C (α j)) :=
    eq_C_leadingCoeff_mul_prod_polyRoots hp_ne
  have hpstar_fac : conjReflect p.natDegree p =
      C (starRingEnd ℂ c_d) * ∏ j : Fin p.natDegree, (1 - C (starRingEnd ℂ (α j)) * X) := by
    conv_lhs => rhs; rw [hp_fac]
    exact conjReflect_C_mul_prod p.natDegree c_d α
  have hM_prod : M = ∏ j : Fin p.natDegree, max (1 : ℝ) ‖α j‖ :=
    mahlerMeasure_eq_prod_polyRoots_local hcd_norm
  have hα_ne : ∀ j : Fin p.natDegree, α j ≠ 0 := by
    intro j h0
    have hev0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hp_fac, eval_mul, eval_C, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0]))
    have : ‖c₀‖ = 0 := by dsimp [c₀]; rw [hev0, norm_zero]
    linarith
  let S₁ : Finset (Fin p.natDegree) := Finset.univ.filter fun j ↦ ‖α j‖ < 1
  let S₁c : Finset (Fin p.natDegree) := Finset.univ.filter fun j ↦ ¬ ‖α j‖ < 1
  let η₁ : ℂ := c₀⁻¹ * c_d * ((M⁻¹ : ℝ) : ℂ) * ∏ j ∈ S₁c, (-α j)
  have hprod_S1c : ∏ j ∈ S₁c, ‖-α j‖ = M := by
    rw [hM_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ ‖α j‖ < 1)]
    have h1 : ∏ j ∈ S₁, max (1 : ℝ) ‖α j‖ = 1 :=
      Finset.prod_eq_one fun j hj ↦ max_eq_left (Finset.mem_filter.mp hj).2.le
    have h2 : ∏ j ∈ S₁c, max (1 : ℝ) ‖α j‖ = ∏ j ∈ S₁c, ‖-α j‖ :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [norm_neg, max_eq_right (le_of_not_gt (Finset.mem_filter.mp hj).2)]
    rw [h1, one_mul, h2]
  have hη₁_norm : ‖η₁‖ = 1 := by
    dsimp [η₁]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, hc0_norm, inv_one, one_mul, hcd_norm, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_pos, norm_prod, hprod_S1c]
    exact inv_mul_cancel₀ hM_pos.ne'
  let U₁ : ℂ[X] := C η₁ * ∏ j ∈ S₁, (X - C (α j))
  let D₁ : ℂ[X] := ∏ j ∈ S₁, (1 - C (starRingEnd ℂ (α j)) * X)
  let K₁ : ℂ[X] := ∏ j ∈ S₁c, (1 - C ((α j)⁻¹) * X)
  have hG_eq1 : G = D₁ * K₁ := by
    dsimp [G, conjOuterPoly, outerPoly, D₁, K₁]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ ‖α j‖ < 1)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hlt : ‖α j‖ < 1 := (Finset.mem_filter.mp hj).2
      have hd_eq : lam j = α j := by dsimp [lam]; simp [diskRoot, hlt.le]
      rw [hd_eq]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hge1 : 1 ≤ ‖α j‖ := le_of_not_gt (Finset.mem_filter.mp hj).2
      by_cases hle1 : ‖α j‖ ≤ 1
      · have hnorm1 : ‖α j‖ = 1 := le_antisymm hle1 hge1
        have hd_eq : lam j = α j := by dsimp [lam]; simp [diskRoot, hle1]
        have hconj_inv : starRingEnd ℂ (α j) = (α j)⁻¹ := by
          refine (inv_eq_of_mul_eq_one_left ?_).symm
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
        rw [hd_eq, hconj_inv]
      · have hd_eq : starRingEnd ℂ (lam j) = (α j)⁻¹ := by
          dsimp [lam, diskRoot]
          simp only [hle1, ↓reduceIte, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [hd_eq]
  have hp_eq1 : C (c₀⁻¹) * p = C (M : ℂ) * U₁ * K₁ := by
    have hM_η₁ : (M : ℂ) * η₁ = c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j) := by
      dsimp [η₁]
      have hMc : (M : ℂ) * ((M⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one]
      calc
        (M : ℂ) * (c₀⁻¹ * c_d * ((M⁻¹ : ℝ) : ℂ) * ∏ j ∈ S₁c, (-α j))
          = ((M : ℂ) * ((M⁻¹ : ℝ) : ℂ)) * (c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j)) := by ring
        _ = c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j) := by rw [hMc, one_mul]
    have hS1c_prod : (∏ j ∈ S₁c, C (-α j)) * K₁ = ∏ j ∈ S₁c, (X - C (α j)) := by
      dsimp [K₁]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne := hα_ne j
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
      have hmul : (-α j) * (α j)⁻¹ = -1 := by field_simp [hne]
      simp only [hmul, map_neg, map_one]; ring
    dsimp [U₁]
    calc
      C (c₀⁻¹) * p
        = C (c₀⁻¹) * (C c_d * ((∏ j ∈ S₁, (X - C (α j))) * ∏ j ∈ S₁c, (X - C (α j)))) := by
            conv_lhs => rw [hp_fac]
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ ‖α j‖ < 1)]
      _ = C (c₀⁻¹ * c_d) * (∏ j ∈ S₁, (X - C (α j))) * ((∏ j ∈ S₁c, C (-α j)) * K₁) := by
            rw [← hS1c_prod, ← mul_assoc, ← C_mul]; ring
      _ = C (c₀⁻¹ * c_d * ∏ j ∈ S₁c, (-α j)) * (∏ j ∈ S₁, (X - C (α j))) * K₁ := by
            rw [← map_prod C (fun j ↦ -α j) S₁c, map_mul C (c₀⁻¹ * c_d)]; ring
      _ = C (M : ℂ) * (C η₁ * ∏ j ∈ S₁, (X - C (α j))) * K₁ := by
            rw [← hM_η₁, map_mul]; ring
  have hK₁0 : K₁.eval 0 = 1 := by dsimp [K₁]; simp [Polynomial.eval_prod]
  have hU₁0 : U₁.eval 0 = ((M⁻¹ : ℝ) : ℂ) := by
    have hev := congr_arg (fun q : ℂ[X] ↦ q.eval 0) hp_eq1
    simp only [eval_mul, eval_C, hK₁0, mul_one] at hev
    rw [← Polynomial.coeff_zero_eq_eval_zero p] at hev
    change c₀⁻¹ * c₀ = (M : ℂ) * U₁.eval 0 at hev
    rw [inv_mul_cancel₀ hc0_ne] at hev
    rw [Complex.ofReal_inv]
    exact (inv_eq_of_mul_eq_one_right hev.symm).symm
  let S₂ : Finset (Fin p.natDegree) := Finset.univ.filter fun j ↦ ¬ ‖α j‖ ≤ 1
  let S₂c : Finset (Fin p.natDegree) := Finset.univ.filter fun j ↦ ‖α j‖ ≤ 1
  let β₂ : Fin p.natDegree → ℂ := fun j ↦ (starRingEnd ℂ (α j))⁻¹
  have hβ₂_lt1 : ∀ j ∈ S₂, ‖β₂ j‖ < 1 := by
    intro j hj
    have hgt : 1 < ‖α j‖ := lt_of_not_ge (Finset.mem_filter.mp hj).2
    dsimp [β₂]; rw [norm_inv, RingHomIsometric.norm_map]
    exact inv_lt_one_of_one_lt₀ hgt
  let η₂ : ℂ := ((M⁻¹ : ℝ) : ℂ) * ∏ j ∈ S₂, (-starRingEnd ℂ (α j))
  have hprod_S2 : ∏ j ∈ S₂, ‖-starRingEnd ℂ (α j)‖ = M := by
    rw [hM_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ ‖α j‖ ≤ 1)]
    have h1 : ∏ j ∈ S₂c, max (1 : ℝ) ‖α j‖ = 1 :=
      Finset.prod_eq_one fun j hj ↦ max_eq_left (Finset.mem_filter.mp hj).2
    have h2 : ∏ j ∈ S₂, max (1 : ℝ) ‖α j‖ = ∏ j ∈ S₂, ‖-starRingEnd ℂ (α j)‖ :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [norm_neg, RingHomIsometric.norm_map,
          max_eq_right (lt_of_not_ge (Finset.mem_filter.mp hj).2).le]
    rw [h1, one_mul, h2]
  have hη₂_norm : ‖η₂‖ = 1 := by
    dsimp [η₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0_pos, norm_prod, hprod_S2]
    exact inv_mul_cancel₀ hM_pos.ne'
  let U₂ : ℂ[X] := C η₂ * ∏ j ∈ S₂, (X - C (β₂ j))
  let D₂ : ℂ[X] := ∏ j ∈ S₂, (1 - C (starRingEnd ℂ (β₂ j)) * X)
  let K₂ : ℂ[X] := ∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X)
  have hG_eq2 : G = D₂ * K₂ := by
    dsimp [G, conjOuterPoly, outerPoly, D₂, K₂]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ ‖α j‖ ≤ 1), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnot : ¬ ‖α j‖ ≤ 1 := (Finset.mem_filter.mp hj).2
      have hd_eq : lam j = β₂ j := by dsimp [lam, β₂]; simp [diskRoot, hnot]
      rw [hd_eq]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hle1 : ‖α j‖ ≤ 1 := (Finset.mem_filter.mp hj).2
      have hd_eq : lam j = α j := by dsimp [lam]; simp [diskRoot, hle1]
      rw [hd_eq]
  have hpstar_eq2 : C ((starRingEnd ℂ c_d)⁻¹) * conjReflect p.natDegree p =
      C (M : ℂ) * U₂ * K₂ := by
    have hM_η₂ : (M : ℂ) * η₂ = ∏ j ∈ S₂, (-starRingEnd ℂ (α j)) := by
      dsimp [η₂]
      have hMc : (M : ℂ) * ((M⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one]
      rw [← mul_assoc, hMc, one_mul]
    have hS2_prod : (∏ j ∈ S₂, C (-starRingEnd ℂ (α j))) * (∏ j ∈ S₂, (X - C (β₂ j))) =
        ∏ j ∈ S₂, (1 - C (starRingEnd ℂ (α j)) * X) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : starRingEnd ℂ (α j) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [RingHomIsometric.norm_map]; exact norm_ne_zero_iff.mpr (hα_ne j))
      dsimp [β₂]; rw [mul_sub, ← C_mul]
      have hmul : (-starRingEnd ℂ (α j)) * (starRingEnd ℂ (α j))⁻¹ = -1 := by field_simp [hne]
      simp only [hmul, map_neg, map_one]; ring
    have hcd_conj_ne : starRingEnd ℂ c_d ≠ 0 := by rw [hcd_conj]; exact hcd_ne
    dsimp [U₂, K₂]
    calc
      C ((starRingEnd ℂ c_d)⁻¹) * conjReflect p.natDegree p
        = C ((starRingEnd ℂ c_d)⁻¹ * starRingEnd ℂ c_d) *
            ((∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X)) *
              ∏ j ∈ S₂, (1 - C (starRingEnd ℂ (α j)) * X)) := by
            rw [hpstar_fac, ← mul_assoc, ← C_mul,
              ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ ‖α j‖ ≤ 1)]
      _ = (∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X)) *
            ((∏ j ∈ S₂, C (-starRingEnd ℂ (α j))) * ∏ j ∈ S₂, (X - C (β₂ j))) := by
            rw [inv_mul_cancel₀ hcd_conj_ne, map_one, one_mul, hS2_prod]
      _ = C (M : ℂ) * (C η₂ * ∏ j ∈ S₂, (X - C (β₂ j))) *
            ∏ j ∈ S₂c, (1 - C (starRingEnd ℂ (α j)) * X) := by
            rw [← map_prod C (fun j ↦ -starRingEnd ℂ (α j)) S₂, ← hM_η₂, map_mul]; ring
  have hK₂0 : K₂.eval 0 = 1 := by dsimp [K₂]; simp [Polynomial.eval_prod]
  have hU₂0 : U₂.eval 0 = ((M⁻¹ : ℝ) : ℂ) := by
    have hev := congr_arg (fun q : ℂ[X] ↦ q.eval 0) hpstar_eq2
    simp only [eval_mul, eval_C, hK₂0, mul_one] at hev
    rw [← Polynomial.coeff_zero_eq_eval_zero (conjReflect p.natDegree p),
      conjReflect_coeff p (Nat.zero_le p.natDegree), Nat.sub_zero] at hev
    have hcd_conj_ne : starRingEnd ℂ c_d ≠ 0 := by rw [hcd_conj]; exact hcd_ne
    change (starRingEnd ℂ c_d)⁻¹ * starRingEnd ℂ c_d = (M : ℂ) * U₂.eval 0 at hev
    rw [inv_mul_cancel₀ hcd_conj_ne] at hev
    rw [Complex.ofReal_inv]
    exact (inv_eq_of_mul_eq_one_right hev.symm).symm
  obtain ⟨hD₁0, hD₁_ne, hcirc₁⟩ := blaschkePair_closedDisk_local S₁ α hη₁_norm
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  obtain ⟨hD₂0, hD₂_ne, hcirc₂⟩ := blaschkePair_closedDisk_local S₂ β₂ hη₂_norm hβ₂_lt1
  let B₁ : ℂ → ℂ := fun z ↦ U₁.eval z / D₁.eval z
  let B₂ : ℂ → ℂ := fun z ↦ U₂.eval z / D₂.eval z
  have hB₁_0 : B₁ 0 = ((M⁻¹ : ℝ) : ℂ) := by dsimp [B₁]; rw [hU₁0, hD₁0, div_one]
  have hB₂_0 : B₂ 0 = ((M⁻¹ : ℝ) : ℂ) := by dsimp [B₂]; rw [hU₂0, hD₂0, div_one]
  have hzb_le1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hball_le1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz ↦
    (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1).le
  have hB₁_cont : ContinuousOn B₁ (Metric.closedBall 0 1) :=
    U₁.continuousOn.div D₁.continuousOn fun z hz ↦ hD₁_ne z (hzb_le1 z hz)
  have hB₂_cont : ContinuousOn B₂ (Metric.closedBall 0 1) :=
    U₂.continuousOn.div D₂.continuousOn fun z hz ↦ hD₂_ne z (hzb_le1 z hz)
  have hB₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ B₁ z := fun z hz ↦
    (U₁.differentiableAt).div (D₁.differentiableAt) (hD₁_ne z (hball_le1 z hz))
  have hB₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ B₂ z := fun z hz ↦
    (U₂.differentiableAt).div (D₂.differentiableAt) (hD₂_ne z (hball_le1 z hz))
  have hB₁_unimod : ∀ z : ℂ, ‖z‖ = 1 → ‖B₁ z‖ = 1 := fun z hz ↦ by
    dsimp [B₁]; rw [norm_div, hcirc₁ z hz, div_self (norm_ne_zero_iff.mpr (hD₁_ne z hz.le))]
  have hB₂_unimod : ∀ z : ℂ, ‖z‖ = 1 → ‖B₂ z‖ = 1 := fun z hz ↦ by
    dsimp [B₂]; rw [norm_div, hcirc₂ z hz, div_self (norm_ne_zero_iff.mpr (hD₂_ne z hz.le))]
  -- Taylor decompositions up to `z^k` for `M * B₁` and `M * B₂`
  let T₀ : ℂ[X] := ∑ m ∈ Finset.range k, C ((h m : ℝ) : ℂ) * X ^ m
  let P₁_tr : ℂ[X] := T₀ + C ((h k + (a : ℝ) : ℝ) : ℂ) * X ^ k
  let P₂_tr : ℂ[X] := T₀ + C ((h k + (b : ℝ) : ℝ) : ℂ) * X ^ k
  let T_exp : ℂ[X] := ∑ m ∈ Finset.range (k + 1), C (truncExpSeq p.natDegree lam m) * X ^ m
  have hGT_coeff : ∀ n : ℕ, n ≤ k →
      (G * T_exp).coeff n = if n = 0 then 1 else 0 := by
    intro n hnk
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ G.coeff i * T_exp.coeff j) n]
    have hsum_eq : (∑ i ∈ Finset.range (n + 1), G.coeff i * T_exp.coeff (n - i)) =
        outerTruncExpConv p.natDegree lam n := by
      dsimp [outerTruncExpConv, G, T_exp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      congr 1
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - i)]
      · simp
      · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · simp only [hn_pos.ne', ↓reduceIte]
      exact sum_conjOuterPoly_mul_truncExpSeq_eq_zero p.natDegree lam hn_pos (by omega)
  have hP₁_eq_T : P₁_tr = T_exp + C (a : ℂ) * X ^ k := by
    dsimp [P₁_tr, T₀, T_exp]
    rw [Finset.sum_range_succ, htrunc_real k, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ by rw [htrunc_real m]
    · push_cast; rw [map_add, add_mul]
  have hP₂_eq_T : P₂_tr = T_exp + C (b : ℂ) * X ^ k := by
    dsimp [P₂_tr, T₀, T_exp]
    rw [Finset.sum_range_succ, htrunc_real k, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ by rw [htrunc_real m]
    · push_cast; rw [map_add, add_mul]
  have hN₁_zero : ∀ n : ℕ, n < k + 1 → (C (M : ℂ) * U₁ - D₁ * P₁_tr).coeff n = 0 := by
    have hK₁_c0 : K₁.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hK₁0]; exact one_ne_zero
    refine coeff_zero_lt_of_mul_coeff_zero_lt_local hK₁_c0 fun n hnk1 ↦ ?_
    have hmul_eq : K₁ * (C (M : ℂ) * U₁ - D₁ * P₁_tr) = C (c₀⁻¹) * p - G * P₁_tr := by
      calc
        K₁ * (C (M : ℂ) * U₁ - D₁ * P₁_tr)
          = (C (M : ℂ) * U₁ * K₁) - (D₁ * K₁) * P₁_tr := by ring
        _ = C (c₀⁻¹) * p - G * P₁_tr := by rw [← hp_eq1, ← hG_eq1]
    rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hc0_inv, hP₁_eq_T, mul_add,
      Polynomial.coeff_add, hGT_coeff n (Nat.lt_succ_iff.mp hnk1)]
    have hGa : (G * (C (a : ℂ) * X ^ k)).coeff n = if n = k then (a : ℂ) else 0 := by
      have hcomm : G * (C (a : ℂ) * X ^ k) = X ^ k * (C (a : ℂ) * G) := by ring
      rw [hcomm, Polynomial.coeff_X_pow_mul']
      by_cases hkn : k ≤ n
      · have heq : n = k := by omega
        simp only [heq, le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul, hG0, mul_one]
      · have hne : n ≠ k := by omega
        simp only [hkn, hne, ↓reduceIte]
    rw [hGa]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hk_ne : (0 : ℕ) ≠ k := by omega
      simp only [↓reduceIte, hk_ne, add_zero]
      change c₀ * c₀ - 1 = 0
      rw [hc0_eq, ← Int.cast_mul, hc0_sq, Int.cast_one, sub_self]
    · simp only [hn_pos.ne', ↓reduceIte, zero_add]
      by_cases hnk : n < k
      · have hne : n ≠ k := by omega
        have hp_n : p.coeff n = 0 := by
          dsimp [p]; rw [Polynomial.coeff_map, (hgap n hn_pos hnk).1, map_zero]
        simp [hne, hp_n]
      · have heq : n = k := by omega
        subst n
        simp only [↓reduceIte]
        rw [hc0_eq]; dsimp [p]; rw [Polynomial.coeff_map]
        change ((P₀.coeff 0 : ℤ) : ℂ) * ((P₀.coeff k : ℤ) : ℂ) - (a : ℂ) = 0
        dsimp [a]; push_cast; ring
  have hN₂_zero : ∀ n : ℕ, n < k + 1 → (C (M : ℂ) * U₂ - D₂ * P₂_tr).coeff n = 0 := by
    have hK₂_c0 : K₂.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hK₂0]; exact one_ne_zero
    refine coeff_zero_lt_of_mul_coeff_zero_lt_local hK₂_c0 fun n hnk1 ↦ ?_
    have hmul_eq : K₂ * (C (M : ℂ) * U₂ - D₂ * P₂_tr) =
        C ((starRingEnd ℂ c_d)⁻¹) * conjReflect p.natDegree p - G * P₂_tr := by
      calc
        K₂ * (C (M : ℂ) * U₂ - D₂ * P₂_tr)
          = (C (M : ℂ) * U₂ * K₂) - (D₂ * K₂) * P₂_tr := by ring
        _ = C ((starRingEnd ℂ c_d)⁻¹) * conjReflect p.natDegree p - G * P₂_tr := by
            rw [← hpstar_eq2, ← hG_eq2]
    rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcd_conj_inv, hP₂_eq_T, mul_add,
      Polynomial.coeff_add, hGT_coeff n (Nat.lt_succ_iff.mp hnk1),
      conjReflect_coeff p (by omega : n ≤ p.natDegree)]
    have hGb : (G * (C (b : ℂ) * X ^ k)).coeff n = if n = k then (b : ℂ) else 0 := by
      have hcomm : G * (C (b : ℂ) * X ^ k) = X ^ k * (C (b : ℂ) * G) := by ring
      rw [hcomm, Polynomial.coeff_X_pow_mul']
      by_cases hkn : k ≤ n
      · have heq : n = k := by omega
        simp only [heq, le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul, hG0, mul_one]
      · have hne : n ≠ k := by omega
        simp only [hkn, hne, ↓reduceIte]
    rw [hGb]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hk_ne : (0 : ℕ) ≠ k := by omega
      simp only [↓reduceIte, hk_ne, add_zero, Nat.sub_zero]
      change c_d * starRingEnd ℂ c_d - 1 = 0
      rw [hcd_conj, hcd_eq, ← Int.cast_mul, hcd_sq, Int.cast_one, sub_self]
    · simp only [hn_pos.ne', ↓reduceIte, zero_add]
      by_cases hnk : n < k
      · have hne : n ≠ k := by omega
        have hp_dn : p.coeff (p.natDegree - n) = 0 := by
          rw [hdeg_p]; dsimp [p]; rw [Polynomial.coeff_map, (hgap n hn_pos hnk).2, map_zero]
        simp [hne, hp_dn]
      · have heq : n = k := by omega
        subst n
        simp only [↓reduceIte]
        rw [hcd_eq, hdeg_p]; dsimp [p]; rw [Polynomial.coeff_map]
        change ((P₀.leadingCoeff : ℤ) : ℂ) * starRingEnd ℂ ((P₀.coeff (d - k) : ℤ) : ℂ) -
          (b : ℂ) = 0
        rw [map_intCast]; dsimp [b]; push_cast; ring
  obtain ⟨N₁, hN₁_fac, _⟩ := exists_eq_X_pow_mul_of_coeff_lt_zero_local _ (k + 1) hN₁_zero
  obtain ⟨N₂, hN₂_fac, _⟩ := exists_eq_X_pow_mul_of_coeff_lt_zero_local _ (k + 1) hN₂_zero
  let R₁ : ℂ → ℂ := fun z ↦ N₁.eval z / D₁.eval z
  let R₂ : ℂ → ℂ := fun z ↦ N₂.eval z / D₂.eval z
  have hR₁_cont : ContinuousOn R₁ (Metric.closedBall 0 1) :=
    N₁.continuousOn.div D₁.continuousOn fun z hz ↦ hD₁_ne z (hzb_le1 z hz)
  have hR₂_cont : ContinuousOn R₂ (Metric.closedBall 0 1) :=
    N₂.continuousOn.div D₂.continuousOn fun z hz ↦ hD₂_ne z (hzb_le1 z hz)
  have hR₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₁ z := fun z hz ↦
    N₁.differentiableAt.div D₁.differentiableAt (hD₁_ne z (hball_le1 z hz))
  have hR₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R₂ z := fun z hz ↦
    N₂.differentiableAt.div D₂.differentiableAt (hD₂_ne z (hball_le1 z hz))
  let q₁ : ℕ → ℝ := fun m ↦ if m < k then h m else h k + (a : ℝ)
  let q₂ : ℕ → ℝ := fun m ↦ if m < k then h m else h k + (b : ℝ)
  have hP₁_eval : ∀ z : ℂ, P₁_tr.eval z =
      ∑ m ∈ Finset.range (k + 1), ((q₁ m : ℝ) : ℂ) * z ^ m := by
    intro z; dsimp [P₁_tr, T₀, q₁]
    rw [Finset.sum_range_succ, eval_add, Polynomial.eval_finsetSum]
    simp only [lt_self_iff_false, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
  have hP₂_eval : ∀ z : ℂ, P₂_tr.eval z =
      ∑ m ∈ Finset.range (k + 1), ((q₂ m : ℝ) : ℂ) * z ^ m := by
    intro z; dsimp [P₂_tr, T₀, q₂]
    rw [Finset.sum_range_succ, eval_add, Polynomial.eval_finsetSum]
    simp only [lt_self_iff_false, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
  have hF₁_decomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (M : ℂ) * B₁ z =
        (∑ m ∈ Finset.range (k + 1), ((q₁ m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * R₁ z := by
    intro z hz
    have hDne := hD₁_ne z (hzb_le1 z hz)
    have hev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hN₁_fac
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hev
    rw [← hP₁_eval]
    dsimp [B₁, R₁]
    have hU : (M : ℂ) * U₁.eval z = D₁.eval z * P₁_tr.eval z + z ^ (k + 1) * N₁.eval z :=
      sub_eq_iff_eq_add'.mp hev
    calc
      (M : ℂ) * (U₁.eval z / D₁.eval z)
        = ((M : ℂ) * U₁.eval z) / D₁.eval z := (mul_div_assoc _ _ _).symm
      _ = (D₁.eval z * P₁_tr.eval z + z ^ (k + 1) * N₁.eval z) / D₁.eval z := by rw [hU]
      _ = P₁_tr.eval z + z ^ (k + 1) * (N₁.eval z / D₁.eval z) := by
            rw [add_div, mul_div_cancel_left₀ _ hDne, mul_div_assoc]
  have hF₂_decomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (M : ℂ) * B₂ z =
        (∑ m ∈ Finset.range (k + 1), ((q₂ m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * R₂ z := by
    intro z hz
    have hDne := hD₂_ne z (hzb_le1 z hz)
    have hev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hN₂_fac
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hev
    rw [← hP₂_eval]
    dsimp [B₂, R₂]
    have hU : (M : ℂ) * U₂.eval z = D₂.eval z * P₂_tr.eval z + z ^ (k + 1) * N₂.eval z :=
      sub_eq_iff_eq_add'.mp hev
    calc
      (M : ℂ) * (U₂.eval z / D₂.eval z)
        = ((M : ℂ) * U₂.eval z) / D₂.eval z := (mul_div_assoc _ _ _).symm
      _ = (D₂.eval z * P₂_tr.eval z + z ^ (k + 1) * N₂.eval z) / D₂.eval z := by rw [hU]
      _ = P₂_tr.eval z + z ^ (k + 1) * (N₂.eval z / D₂.eval z) := by
            rw [add_div, mul_div_cancel_left₀ _ hDne, mul_div_assoc]
  -- Apply `unimodular_parseval_toeplitz` to `M * B₁`, `M * B₂`, `(M * B₁)^2`, `(M * B₂)^2`
  have hH_a : H_low + (M ^ 2 / (M ^ 2 - 1)) * (h k + (a : ℝ)) ^ 2 ≤ M ^ 2 - 1 := by
    have hpt := unimodular_parseval_toeplitz (F := fun z ↦ (M : ℂ) * B₁ z) hk1 hM1
      (q := q₁) (by dsimp [q₁]; simp [Nat.pos_of_ne_zero (by omega : k ≠ 0), hh0])
      (continuousOn_const.mul hB₁_cont)
      (fun z hz ↦ (differentiableAt_const _).mul (hB₁_diff z hz))
      hR₁_cont hR₁_diff hF₁_decomp
      (fun z hz ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, hB₁_unimod z hz,
          mul_one])
    have hsum_eq : (∑ m ∈ Finset.Ico 1 k, (q₁ m) ^ 2) = H_low :=
      Finset.sum_congr rfl fun m hm ↦ by dsimp [q₁]; simp [(Finset.mem_Ico.mp hm).2]
    have hqk : q₁ k = h k + (a : ℝ) := by dsimp [q₁]; simp
    rw [hsum_eq, hqk] at hpt; exact hpt
  have hH_b : H_low + (M ^ 2 / (M ^ 2 - 1)) * (h k + (b : ℝ)) ^ 2 ≤ M ^ 2 - 1 := by
    have hpt := unimodular_parseval_toeplitz (F := fun z ↦ (M : ℂ) * B₂ z) hk1 hM1
      (q := q₂) (by dsimp [q₂]; simp [Nat.pos_of_ne_zero (by omega : k ≠ 0), hh0])
      (continuousOn_const.mul hB₂_cont)
      (fun z hz ↦ (differentiableAt_const _).mul (hB₂_diff z hz))
      hR₂_cont hR₂_diff hF₂_decomp
      (fun z hz ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, hB₂_unimod z hz,
          mul_one])
    have hsum_eq : (∑ m ∈ Finset.Ico 1 k, (q₂ m) ^ 2) = H_low :=
      Finset.sum_congr rfl fun m hm ↦ by dsimp [q₂]; simp [(Finset.mem_Ico.mp hm).2]
    have hqk : q₂ k = h k + (b : ℝ) := by dsimp [q₂]; simp
    rw [hsum_eq, hqk] at hpt; exact hpt
  obtain ⟨Q₁₁, hQ₁₁⟩ := trunc_square_decomp hk1 h hh0 (h k + (a : ℝ)) (h k + (a : ℝ))
  obtain ⟨Q₂₂, hQ₂₂⟩ := trunc_square_decomp hk1 h hh0 (h k + (b : ℝ)) (h k + (b : ℝ))
  obtain ⟨Q₁₂, hQ₁₂⟩ := trunc_square_decomp hk1 h hh0 (h k + (a : ℝ)) (h k + (b : ℝ))
  have hM2_gt1 : 1 < M ^ 2 := by nlinarith
  have hW_plus : W_low + (M ^ 4 / (M ^ 4 - 1)) * (M ^ 2 * Φ_k + ((a : ℝ) - (b : ℝ))) ^ 2 ≤
      M ^ 4 - 1 := by
    let qw₁ : ℕ → ℝ := fun m ↦ if m < k then w m else (h k + (a : ℝ)) + (h k + (a : ℝ)) + σ
    let Rw₁ : ℂ → ℂ := fun z ↦
      (Q₁₁.eval z + (2 : ℂ) * P₁_tr.eval z * R₁ z) + z ^ (k + 1) * (R₁ z) ^ 2
    have hRw₁_cont : ContinuousOn Rw₁ (Metric.closedBall 0 1) :=
      (Q₁₁.continuousOn.add (((continuousOn_const (c := (2 : ℂ))).mul P₁_tr.continuousOn).mul
        hR₁_cont)).add ((continuousOn_id.pow (k + 1)).mul (hR₁_cont.pow 2))
    have hRw₁_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ Rw₁ z := fun z hz ↦ by
      dsimp [Rw₁]
      exact (Q₁₁.differentiableAt.add
        ((((differentiableAt_const (2 : ℂ)).mul P₁_tr.differentiableAt).mul (hR₁_diff z hz)))).add
        ((differentiableAt_fun_id.pow (k + 1)).mul ((hR₁_diff z hz).pow 2))
    have hFw₁_decomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ((M : ℂ) * B₁ z) ^ 2 =
          (∑ m ∈ Finset.range (k + 1), ((qw₁ m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * Rw₁ z := by
      intro z hz
      have hf := hF₁_decomp z hz
      rw [← hP₁_eval z] at hf
      have hsq_ev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hQ₁₁
      simp only [eval_sub, eval_mul, eval_add, Polynomial.eval_finsetSum, eval_C, eval_pow,
        eval_X] at hsq_ev
      have hsum_qw : (∑ m ∈ Finset.range (k + 1), ((qw₁ m : ℝ) : ℂ) * z ^ m) =
          (∑ x ∈ Finset.range k, ((w x : ℝ) : ℂ) * z ^ x) +
            (((h k + (a : ℝ)) + (h k + (a : ℝ)) + σ : ℝ) : ℂ) * z ^ k := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ by dsimp [qw₁]; simp [Finset.mem_range.mp hm]
        · dsimp [qw₁]; simp
      rw [hf, hsum_qw]; dsimp [Rw₁]
      have hP1e : P₁_tr.eval z =
          (∑ x ∈ Finset.range k, ((h x : ℝ) : ℂ) * z ^ x) +
            ((h k + (a : ℝ) : ℝ) : ℂ) * z ^ k := by
        dsimp [P₁_tr, T₀]; simp [Polynomial.eval_finsetSum]
      rw [hP1e]
      linear_combination hsq_ev
    have hpt := unimodular_parseval_toeplitz (F := fun z ↦ ((M : ℂ) * B₁ z) ^ 2) hk1 hM2_gt1
      (q := qw₁) (by dsimp [qw₁]; simp [Nat.pos_of_ne_zero (by omega : k ≠ 0), hw0])
      ((continuousOn_const.mul hB₁_cont).pow 2)
      (fun z hz ↦ ((differentiableAt_const _).mul (hB₁_diff z hz)).pow 2)
      hRw₁_cont hRw₁_diff hFw₁_decomp
      (fun z hz ↦ by
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
          hB₁_unimod z hz, mul_one])
    have hsum_eq : (∑ m ∈ Finset.Ico 1 k, (qw₁ m) ^ 2) = W_low :=
      Finset.sum_congr rfl fun m hm ↦ by dsimp [qw₁]; simp [(Finset.mem_Ico.mp hm).2]
    have hqk : qw₁ k = M ^ 2 * Φ_k + ((a : ℝ) - (b : ℝ)) := by
      dsimp [qw₁]; simp only [lt_self_iff_false, ↓reduceIte]; rw [hΦ_k_def]; ring
    have hM4 : (M ^ 2) ^ 2 = M ^ 4 := by ring
    rw [hsum_eq, hqk, hM4] at hpt; exact hpt
  have hW_minus : W_low + (M ^ 4 / (M ^ 4 - 1)) * (M ^ 2 * Φ_k - ((a : ℝ) - (b : ℝ))) ^ 2 ≤
      M ^ 4 - 1 := by
    let qw₂ : ℕ → ℝ := fun m ↦ if m < k then w m else (h k + (b : ℝ)) + (h k + (b : ℝ)) + σ
    let Rw₂ : ℂ → ℂ := fun z ↦
      (Q₂₂.eval z + (2 : ℂ) * P₂_tr.eval z * R₂ z) + z ^ (k + 1) * (R₂ z) ^ 2
    have hRw₂_cont : ContinuousOn Rw₂ (Metric.closedBall 0 1) :=
      (Q₂₂.continuousOn.add (((continuousOn_const (c := (2 : ℂ))).mul P₂_tr.continuousOn).mul
        hR₂_cont)).add ((continuousOn_id.pow (k + 1)).mul (hR₂_cont.pow 2))
    have hRw₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ Rw₂ z := fun z hz ↦ by
      dsimp [Rw₂]
      exact (Q₂₂.differentiableAt.add
        ((((differentiableAt_const (2 : ℂ)).mul P₂_tr.differentiableAt).mul (hR₂_diff z hz)))).add
        ((differentiableAt_fun_id.pow (k + 1)).mul ((hR₂_diff z hz).pow 2))
    have hFw₂_decomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ((M : ℂ) * B₂ z) ^ 2 =
          (∑ m ∈ Finset.range (k + 1), ((qw₂ m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * Rw₂ z := by
      intro z hz
      have hf := hF₂_decomp z hz
      rw [← hP₂_eval z] at hf
      have hsq_ev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hQ₂₂
      simp only [eval_sub, eval_mul, eval_add, Polynomial.eval_finsetSum, eval_C, eval_pow,
        eval_X] at hsq_ev
      have hsum_qw : (∑ m ∈ Finset.range (k + 1), ((qw₂ m : ℝ) : ℂ) * z ^ m) =
          (∑ x ∈ Finset.range k, ((w x : ℝ) : ℂ) * z ^ x) +
            (((h k + (b : ℝ)) + (h k + (b : ℝ)) + σ : ℝ) : ℂ) * z ^ k := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ by dsimp [qw₂]; simp [Finset.mem_range.mp hm]
        · dsimp [qw₂]; simp
      rw [hf, hsum_qw]; dsimp [Rw₂]
      have hP2e : P₂_tr.eval z =
          (∑ x ∈ Finset.range k, ((h x : ℝ) : ℂ) * z ^ x) +
            ((h k + (b : ℝ) : ℝ) : ℂ) * z ^ k := by
        dsimp [P₂_tr, T₀]; simp [Polynomial.eval_finsetSum]
      rw [hP2e]
      linear_combination hsq_ev
    have hpt := unimodular_parseval_toeplitz (F := fun z ↦ ((M : ℂ) * B₂ z) ^ 2) hk1 hM2_gt1
      (q := qw₂) (by dsimp [qw₂]; simp [Nat.pos_of_ne_zero (by omega : k ≠ 0), hw0])
      ((continuousOn_const.mul hB₂_cont).pow 2)
      (fun z hz ↦ ((differentiableAt_const _).mul (hB₂_diff z hz)).pow 2)
      hRw₂_cont hRw₂_diff hFw₂_decomp
      (fun z hz ↦ by
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
          hB₂_unimod z hz, mul_one])
    have hsum_eq : (∑ m ∈ Finset.Ico 1 k, (qw₂ m) ^ 2) = W_low :=
      Finset.sum_congr rfl fun m hm ↦ by dsimp [qw₂]; simp [(Finset.mem_Ico.mp hm).2]
    have hqk : qw₂ k = M ^ 2 * Φ_k - ((a : ℝ) - (b : ℝ)) := by
      dsimp [qw₂]; simp only [lt_self_iff_false, ↓reduceIte]; rw [hΦ_k_def]; ring
    have hM4 : (M ^ 2) ^ 2 = M ^ 4 := by ring
    rw [hsum_eq, hqk, hM4] at hpt; exact hpt
  -- Circle-average Fourier identities
  have havg_B₁ : ∀ r n : ℕ,
      circleAverage (fun z ↦ (B₁ z * B₂ z) ^ r * (B₁ z) ^ n) 0 1 =
        (((M ^ (2 * r + n))⁻¹ : ℝ) : ℂ) := by
    intro r n
    have horig := circleAverage_holomorphic_at_origin
      (G := fun z ↦ (B₁ z * B₂ z) ^ r * (B₁ z) ^ n)
      (((hB₁_cont.mul hB₂_cont).pow r).mul (hB₁_cont.pow n))
      (fun z hz ↦ (((hB₁_diff z hz).mul (hB₂_diff z hz)).pow r).mul ((hB₁_diff z hz).pow n))
    rw [horig, hB₁_0, hB₂_0]
    push_cast
    simp only [mul_pow, pow_add, pow_mul]
    ring_nf
  have havg_B₂ : ∀ r n : ℕ,
      circleAverage (fun z ↦ (B₁ z * B₂ z) ^ r * (B₂ z) ^ n) 0 1 =
        (((M ^ (2 * r + n))⁻¹ : ℝ) : ℂ) := by
    intro r n
    have horig := circleAverage_holomorphic_at_origin
      (G := fun z ↦ (B₁ z * B₂ z) ^ r * (B₂ z) ^ n)
      (((hB₁_cont.mul hB₂_cont).pow r).mul (hB₂_cont.pow n))
      (fun z hz ↦ (((hB₁_diff z hz).mul (hB₂_diff z hz)).pow r).mul ((hB₂_diff z hz).pow n))
    rw [horig, hB₁_0, hB₂_0]
    push_cast
    simp only [mul_pow, pow_add, pow_mul]
    ring_nf
  have havg_pos_B₁ : ∀ r n m : ℕ, 1 ≤ m →
      circleAverage (fun z ↦ z ^ (m * k) * ((B₁ z * B₂ z) ^ r * (B₁ z) ^ n)) 0 1 = 0 := by
    intro r n m hm
    have hmk_pos : 0 < m * k := Nat.mul_pos hm hk1
    exact circleAverage_holomorphic_zero_at_origin
      ((continuousOn_id.pow (m * k)).mul (((hB₁_cont.mul hB₂_cont).pow r).mul (hB₁_cont.pow n)))
      (fun z hz ↦ ((differentiableAt_fun_id.pow (m * k))).mul
        ((((hB₁_diff z hz).mul (hB₂_diff z hz)).pow r).mul ((hB₁_diff z hz).pow n)))
      (by rw [zero_pow hmk_pos.ne', zero_mul])
  have havg_pos_B₂ : ∀ r n m : ℕ, 1 ≤ m →
      circleAverage (fun z ↦ z ^ (m * k) * ((B₁ z * B₂ z) ^ r * (B₂ z) ^ n)) 0 1 = 0 := by
    intro r n m hm
    have hmk_pos : 0 < m * k := Nat.mul_pos hm hk1
    exact circleAverage_holomorphic_zero_at_origin
      ((continuousOn_id.pow (m * k)).mul (((hB₁_cont.mul hB₂_cont).pow r).mul (hB₂_cont.pow n)))
      (fun z hz ↦ ((differentiableAt_fun_id.pow (m * k))).mul
        ((((hB₁_diff z hz).mul (hB₂_diff z hz)).pow r).mul ((hB₂_diff z hz).pow n)))
      (by rw [zero_pow hmk_pos.ne', zero_mul])
  -- Helper extracting `[z^k]` from any `F z = (∑ m ∈ range (k+1), c_m z^m) + z^(k+1) * R z`
  have hcoeff_k_extract : ∀ (F R : ℂ → ℂ) (q : ℕ → ℝ),
      ContinuousOn R (Metric.closedBall 0 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ R z) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        F z = (∑ m ∈ Finset.range (k + 1), ((q m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * R z) →
      circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * F z) 0 1 = ((q k : ℝ) : ℂ) := by
    intro F R q hRc hRd hFdec
    have hc : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * F z) 0 1 =
        circleAverage (fun z ↦
          (∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m)) +
            (((q k : ℝ) : ℂ) + z * R z)) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
      have hzz : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
      have hzk_cancel : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
      rw [hFdec z hzb, Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum]
      have hmid : (starRingEnd ℂ z) ^ k * (((q k : ℝ) : ℂ) * z ^ k) = ((q k : ℝ) : ℂ) := by
        calc
          (starRingEnd ℂ z) ^ k * (((q k : ℝ) : ℂ) * z ^ k)
            = ((q k : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ k) := by ring
          _ = ((q k : ℝ) : ℂ) := by rw [hzk_cancel, mul_one]
      have htail : (starRingEnd ℂ z) ^ k * (z ^ (k + 1) * R z) = z * R z := by
        rw [pow_succ, ← mul_assoc, ← mul_assoc, hzk_cancel, one_mul]
      have hlow : (∑ x ∈ Finset.range k, (starRingEnd ℂ z) ^ k * (((q x : ℝ) : ℂ) * z ^ x)) =
          ∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hlt : m < k := Finset.mem_range.mp hm
        have hsp : k = (k - m) + m := by omega
        calc
          (starRingEnd ℂ z) ^ k * (((q m : ℝ) : ℂ) * z ^ m)
            = ((q m : ℝ) : ℂ) * ((starRingEnd ℂ z) ^ k * z ^ m) := by ring
          _ = ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m) := by
                conv_lhs => rw [hsp]
                rw [pow_add, mul_assoc ((starRingEnd ℂ z) ^ (k - m)), ← mul_pow, hzz, one_pow,
                  mul_one]
      rw [hmid, htail, hlow, add_assoc]
    rw [hc]
    have hlow_zero : circleAverage
        (fun z ↦ ∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m)) 0 1 = 0 := by
      have hfn : (fun z : ℂ ↦ ∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m)) =
          fun z : ℂ ↦ starRingEnd ℂ
            (∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * z ^ (k - m)) := by
        ext z; rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, Complex.conj_ofReal, map_pow]
      rw [hfn, circleAverage_conj_eq
        (continuous_finsetSum _ fun m _ ↦ continuous_const.mul ((continuous_circleMap 0 1).pow _))]
      have hz0 : circleAverage
          (fun z : ℂ ↦ ∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * z ^ (k - m)) 0 1 = 0 :=
        circleAverage_holomorphic_zero_at_origin
          (continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul (continuousOn_id.pow _))
          (fun z _ ↦ DifferentiableAt.fun_sum fun m _ ↦
            (differentiableAt_const _).mul (differentiableAt_fun_id.pow _))
          (Finset.sum_eq_zero fun m hm ↦ by
            have : 0 < k - m := Nat.sub_pos_of_lt (Finset.mem_range.mp hm)
            rw [zero_pow this.ne', mul_zero])
      rw [hz0, map_zero]
    have hhi_val : circleAverage (fun z ↦ ((q k : ℝ) : ℂ) + z * R z) 0 1 = ((q k : ℝ) : ℂ) := by
      have horig := circleAverage_holomorphic_at_origin
        (G := fun z ↦ ((q k : ℝ) : ℂ) + z * R z)
        (continuousOn_const.add (continuousOn_id.mul hRc))
        (fun z hz ↦ (differentiableAt_const _).add (differentiableAt_fun_id.mul (hRd z hz)))
      rw [horig]; simp
    have hcont1 : Continuous fun θ : ℝ ↦
        ∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ (circleMap 0 1 θ)) ^ (k - m) :=
      continuous_finsetSum _ fun m _ ↦
        continuous_const.mul ((continuous_star.comp (continuous_circleMap 0 1)).pow _)
    have hcont2 : Continuous fun θ : ℝ ↦
        ((q k : ℝ) : ℂ) + circleMap 0 1 θ * R (circleMap 0 1 θ) :=
      continuous_const.add ((continuous_circleMap 0 1).mul
        (hRc.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
          simp [Metric.mem_closedBall, dist_zero_right, circleMap]))
    have hlin : circleAverage (fun z ↦
        (∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m)) +
          (((q k : ℝ) : ℂ) + z * R z)) 0 1 =
        circleAverage (fun z ↦
          ∑ m ∈ Finset.range k, ((q m : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (k - m)) 0 1 +
          circleAverage (fun z ↦ ((q k : ℝ) : ℂ) + z * R z) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _), mul_add]
    rw [hlin, hlow_zero, hhi_val, zero_add]
  have havg_k_B₁ : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * B₁ z) 0 1 =
      (((h k + (a : ℝ)) / M : ℝ) : ℂ) := by
    have hm := hcoeff_k_extract (fun z ↦ (M : ℂ) * B₁ z) R₁ q₁ hR₁_cont hR₁_diff hF₁_decomp
    have hqk : q₁ k = h k + (a : ℝ) := by dsimp [q₁]; simp
    rw [hqk] at hm
    have hmul : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * ((M : ℂ) * B₁ z)) 0 1 =
        (M : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * B₁ z) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      have heq_fn : (fun θ : ℝ ↦ (starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
          ((M : ℂ) * B₁ (circleMap 0 1 θ))) =
          fun θ : ℝ ↦ (M : ℂ) * ((starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
            B₁ (circleMap 0 1 θ)) := by ext θ; ring
      rw [heq_fn, intervalIntegral.integral_const_mul]; ring
    rw [hmul] at hm
    have hM_ne_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    apply mul_left_cancel₀ hM_ne_c
    rw [hm]; push_cast; field_simp [hM_ne_c]
  have havg_k_B₂ : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * B₂ z) 0 1 =
      (((h k + (b : ℝ)) / M : ℝ) : ℂ) := by
    have hm := hcoeff_k_extract (fun z ↦ (M : ℂ) * B₂ z) R₂ q₂ hR₂_cont hR₂_diff hF₂_decomp
    have hqk : q₂ k = h k + (b : ℝ) := by dsimp [q₂]; simp
    rw [hqk] at hm
    have hmul : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * ((M : ℂ) * B₂ z)) 0 1 =
        (M : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * B₂ z) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      have heq_fn : (fun θ : ℝ ↦ (starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
          ((M : ℂ) * B₂ (circleMap 0 1 θ))) =
          fun θ : ℝ ↦ (M : ℂ) * ((starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
            B₂ (circleMap 0 1 θ)) := by ext θ; ring
      rw [heq_fn, intervalIntegral.integral_const_mul]; ring
    rw [hmul] at hm
    have hM_ne_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    apply mul_left_cancel₀ hM_ne_c
    rw [hm]; push_cast; field_simp [hM_ne_c]
  have havg_k_Φ : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z * B₂ z)) 0 1 =
      (Φ_k : ℂ) := by
    let qw₁₂ : ℕ → ℝ := fun m ↦ if m < k then w m else (h k + (a : ℝ)) + (h k + (b : ℝ)) + σ
    let Rw₁₂ : ℂ → ℂ := fun z ↦
      ((Q₁₂.eval z + P₁_tr.eval z * R₂ z) + P₂_tr.eval z * R₁ z) +
        z ^ (k + 1) * (R₁ z * R₂ z)
    have hRw₁₂_cont : ContinuousOn Rw₁₂ (Metric.closedBall 0 1) :=
      ((Q₁₂.continuousOn.add (P₁_tr.continuousOn.mul hR₂_cont)).add
        (P₂_tr.continuousOn.mul hR₁_cont)).add
          ((continuousOn_id.pow (k + 1)).mul (hR₁_cont.mul hR₂_cont))
    have hRw₁₂_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ Rw₁₂ z := fun z hz ↦ by
      dsimp [Rw₁₂]
      exact ((Q₁₂.differentiableAt.add (P₁_tr.differentiableAt.mul (hR₂_diff z hz))).add
        (P₂_tr.differentiableAt.mul (hR₁_diff z hz))).add
          ((differentiableAt_fun_id.pow (k + 1)).mul ((hR₁_diff z hz).mul (hR₂_diff z hz)))
    have hFw₁₂_decomp : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ((M : ℂ) ^ 2) * (B₁ z * B₂ z) =
          (∑ m ∈ Finset.range (k + 1), ((qw₁₂ m : ℝ) : ℂ) * z ^ m) + z ^ (k + 1) * Rw₁₂ z := by
      intro z hz
      have hf1 := hF₁_decomp z hz; rw [← hP₁_eval z] at hf1
      have hf2 := hF₂_decomp z hz; rw [← hP₂_eval z] at hf2
      have hprod : ((M : ℂ) ^ 2) * (B₁ z * B₂ z) = ((M : ℂ) * B₁ z) * ((M : ℂ) * B₂ z) := by ring
      have hsq_ev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hQ₁₂
      simp only [eval_sub, eval_mul, eval_add, Polynomial.eval_finsetSum, eval_C, eval_pow,
        eval_X] at hsq_ev
      have hsum_qw : (∑ m ∈ Finset.range (k + 1), ((qw₁₂ m : ℝ) : ℂ) * z ^ m) =
          (∑ x ∈ Finset.range k, ((w x : ℝ) : ℂ) * z ^ x) +
            (((h k + (a : ℝ)) + (h k + (b : ℝ)) + σ : ℝ) : ℂ) * z ^ k := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ by dsimp [qw₁₂]; simp [Finset.mem_range.mp hm]
        · dsimp [qw₁₂]; simp
      rw [hprod, hf1, hf2, hsum_qw]; dsimp [Rw₁₂]
      have hP1e : P₁_tr.eval z =
          (∑ x ∈ Finset.range k, ((h x : ℝ) : ℂ) * z ^ x) +
            ((h k + (a : ℝ) : ℝ) : ℂ) * z ^ k := by
        dsimp [P₁_tr, T₀]; simp [Polynomial.eval_finsetSum]
      have hP2e : P₂_tr.eval z =
          (∑ x ∈ Finset.range k, ((h x : ℝ) : ℂ) * z ^ x) +
            ((h k + (b : ℝ) : ℝ) : ℂ) * z ^ k := by
        dsimp [P₂_tr, T₀]; simp [Polynomial.eval_finsetSum]
      rw [hP1e, hP2e]
      linear_combination hsq_ev
    have hm := hcoeff_k_extract _ Rw₁₂ qw₁₂ hRw₁₂_cont hRw₁₂_diff hFw₁₂_decomp
    have hqk : qw₁₂ k = M ^ 2 * Φ_k := by
      dsimp [qw₁₂]; simp only [lt_self_iff_false, ↓reduceIte]; rw [hΦ_k_def]; ring
    rw [hqk] at hm
    have hmul : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (((M : ℂ) ^ 2) * (B₁ z * B₂ z))) 0 1 =
        ((M : ℂ) ^ 2) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z * B₂ z)) 0 1 := by
      simp only [Real.circleAverage_def, Complex.real_smul]
      have heq_fn : (fun θ : ℝ ↦ (starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
          (((M : ℂ) ^ 2) * (B₁ (circleMap 0 1 θ) * B₂ (circleMap 0 1 θ)))) =
          fun θ : ℝ ↦ ((M : ℂ) ^ 2) * ((starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
            (B₁ (circleMap 0 1 θ) * B₂ (circleMap 0 1 θ))) := by ext θ; ring
      rw [heq_fn, intervalIntegral.integral_const_mul]; ring
    rw [hmul] at hm
    have hM2_ne_c : ((M : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hM_pos.ne')
    apply mul_left_cancel₀ hM2_ne_c
    rw [hm]; push_cast; ring
  have havg_diff : ∀ r n : ℕ, 1 ≤ n →
      circleAverage (fun z ↦
        (starRingEnd ℂ z) ^ k * ((B₁ z * B₂ z) ^ r * ((B₁ z) ^ n - (B₂ z) ^ n))) 0 1 =
        ((((n : ℝ) * ((a : ℝ) - (b : ℝ))) / M ^ (2 * r + n) : ℝ) : ℂ) := by
    intro r n _hn
    let δB : ℂ → ℂ := fun z ↦ (((((a : ℝ) - (b : ℝ)) / M : ℝ) : ℂ)) + z * ((R₁ z - R₂ z) / (M : ℂ))
    have hδB_cont : ContinuousOn δB (Metric.closedBall 0 1) :=
      continuousOn_const.add (continuousOn_id.mul ((hR₁_cont.sub hR₂_cont).div_const _))
    have hδB_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ δB z := fun z hz ↦
      (differentiableAt_const _).add (differentiableAt_fun_id.mul
        (((hR₁_diff z hz).sub (hR₂_diff z hz)).div_const _))
    have hB_sub : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, B₁ z - B₂ z = z ^ k * δB z := by
      intro z hz
      have hf1 := hF₁_decomp z hz; rw [← hP₁_eval z] at hf1
      have hf2 := hF₂_decomp z hz; rw [← hP₂_eval z] at hf2
      have hP_sub : P₁_tr.eval z - P₂_tr.eval z = (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) * z ^ k := by
        dsimp [P₁_tr, P₂_tr]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        push_cast; ring
      have hM_ne_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      apply mul_left_cancel₀ hM_ne_c
      have hdiff_M : (M : ℂ) * (B₁ z - B₂ z) = (M : ℂ) * B₁ z - (M : ℂ) * B₂ z := by ring
      rw [hdiff_M, hf1, hf2]
      dsimp [δB]
      have hsub_eq : (P₁_tr.eval z + z ^ (k + 1) * R₁ z) - (P₂_tr.eval z + z ^ (k + 1) * R₂ z) =
          (P₁_tr.eval z - P₂_tr.eval z) + z ^ (k + 1) * (R₁ z - R₂ z) := by ring
      rw [hsub_eq, hP_sub, pow_succ]
      push_cast; field_simp [hM_ne_c]
    let H_rn : ℂ → ℂ := fun z ↦
      (B₁ z * B₂ z) ^ r * δB z * ∑ j ∈ Finset.range n, (B₁ z) ^ j * (B₂ z) ^ (n - 1 - j)
    have hH_cont : ContinuousOn H_rn (Metric.closedBall 0 1) :=
      (((hB₁_cont.mul hB₂_cont).pow r).mul hδB_cont).mul
        (continuousOn_finsetSum _ fun j _ ↦ (hB₁_cont.pow j).mul (hB₂_cont.pow _))
    have hH_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ H_rn z := fun z hz ↦
      ((((hB₁_diff z hz).mul (hB₂_diff z hz)).pow r).mul (hδB_diff z hz)).mul
        (DifferentiableAt.fun_sum fun j _ ↦ ((hB₁_diff z hz).pow j).mul ((hB₂_diff z hz).pow _))
    have hc : circleAverage (fun z ↦
        (starRingEnd ℂ z) ^ k * ((B₁ z * B₂ z) ^ r * ((B₁ z) ^ n - (B₂ z) ^ n))) 0 1 =
        circleAverage H_rn 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
      have hzz : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
      have hzk : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
      have hgeom := (geom_sum₂_mul (B₁ z) (B₂ z) n).symm
      rw [hgeom, hB_sub z hzb]
      dsimp [H_rn]
      calc
        (starRingEnd ℂ z) ^ k *
            ((B₁ z * B₂ z) ^ r *
              ((∑ i ∈ Finset.range n, B₁ z ^ i * B₂ z ^ (n - 1 - i)) * (z ^ k * δB z)))
          = ((starRingEnd ℂ z) ^ k * z ^ k) *
              ((B₁ z * B₂ z) ^ r * δB z *
                ∑ i ∈ Finset.range n, B₁ z ^ i * B₂ z ^ (n - 1 - i)) := by ring
        _ = _ := by rw [hzk, one_mul]
    rw [hc, circleAverage_holomorphic_at_origin hH_cont hH_diff]
    dsimp [H_rn, δB]
    rw [hB₁_0, hB₂_0, zero_mul, add_zero]
    have hsum0 : (∑ j ∈ Finset.range n,
        (((M⁻¹ : ℝ) : ℂ)) ^ j * (((M⁻¹ : ℝ) : ℂ)) ^ (n - 1 - j)) =
        (n : ℂ) * (((M⁻¹ : ℝ) : ℂ)) ^ (n - 1) := by
      have hterm : ∀ j ∈ Finset.range n,
          (((M⁻¹ : ℝ) : ℂ)) ^ j * (((M⁻¹ : ℝ) : ℂ)) ^ (n - 1 - j) =
            (((M⁻¹ : ℝ) : ℂ)) ^ (n - 1) := fun j hj ↦ by
        rw [← pow_add]; congr 1
        have := Finset.mem_range.mp hj; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum0]
    have hn_split : 2 * r + n = 2 * r + 1 + (n - 1) := by omega
    have hM_ne_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hM2r_ne : (M : ℂ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hM_ne_c
    have hMn1_ne : (M : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hM_ne_c
    rw [hn_split]; push_cast
    rw [pow_add, pow_add, pow_one, mul_pow]
    simp only [inv_pow]
    field_simp [hM_ne_c, hM2r_ne, hMn1_ne]
    rw [mul_comm 2 r, pow_mul]; ring
  -- `B₁^2` and `B₂^2` at frequency `k` follow immediately from `B₁^2 + B₂^2`? Wait:
  -- `2 * B₁^2 = (B₁ + B₂)^2`? No! `(B₁ - B₂)^2` vanishes up to `z^(2k-1)` (`2 * k > k` since `1 ≤ k`!)!!
  -- Look: `B₁^2 + B₂^2 - 2 * B₁ * B₂ = (B₁ - B₂)^2 = z^(2*k) * δB(z)^2`!
  -- So `[z^k](B₁^2 + B₂^2) = 2 * Φ_k`, AND `[z^k](B₁^2 - B₂^2) = 2 * (a - b) / M^2` (from `havg_diff 0 2`)!!
  have havg_sq_sum :
      circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * ((B₁ z) ^ 2 + (B₂ z) ^ 2 - 2 * (B₁ z * B₂ z))) 0 1 = 0 := by
    let δB : ℂ → ℂ := fun z ↦ (((((a : ℝ) - (b : ℝ)) / M : ℝ) : ℂ)) + z * ((R₁ z - R₂ z) / (M : ℂ))
    have hδB_cont : ContinuousOn δB (Metric.closedBall 0 1) :=
      continuousOn_const.add (continuousOn_id.mul ((hR₁_cont.sub hR₂_cont).div_const _))
    have hδB_diff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ δB z := fun z hz ↦
      (differentiableAt_const _).add (differentiableAt_fun_id.mul
        (((hR₁_diff z hz).sub (hR₂_diff z hz)).div_const _))
    have hc : circleAverage
        (fun z ↦ (starRingEnd ℂ z) ^ k * ((B₁ z) ^ 2 + (B₂ z) ^ 2 - 2 * (B₁ z * B₂ z))) 0 1 =
        circleAverage (fun z ↦ z ^ k * (δB z) ^ 2) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simp [Metric.mem_closedBall, dist_zero_right, hz1.le]
      have hzz : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
      have hzk : (starRingEnd ℂ z) ^ k * z ^ k = 1 := by rw [← mul_pow, hzz, one_pow]
      have hf1 := hF₁_decomp z hzb; rw [← hP₁_eval z] at hf1
      have hf2 := hF₂_decomp z hzb; rw [← hP₂_eval z] at hf2
      have hP_sub : P₁_tr.eval z - P₂_tr.eval z = (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) * z ^ k := by
        dsimp [P₁_tr, P₂_tr]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        push_cast; ring
      have hM_ne_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have hB_sub : B₁ z - B₂ z = z ^ k * δB z := by
        apply mul_left_cancel₀ hM_ne_c
        have hdiff_M : (M : ℂ) * (B₁ z - B₂ z) = (M : ℂ) * B₁ z - (M : ℂ) * B₂ z := by ring
        rw [hdiff_M, hf1, hf2]; dsimp [δB]
        have hsub_eq : (P₁_tr.eval z + z ^ (k + 1) * R₁ z) - (P₂_tr.eval z + z ^ (k + 1) * R₂ z) =
            (P₁_tr.eval z - P₂_tr.eval z) + z ^ (k + 1) * (R₁ z - R₂ z) := by ring
        rw [hsub_eq, hP_sub, pow_succ]; push_cast; field_simp [hM_ne_c]
      have hid_sq : (B₁ z) ^ 2 + (B₂ z) ^ 2 - 2 * (B₁ z * B₂ z) = (B₁ z - B₂ z) ^ 2 := by ring
      rw [hid_sq, hB_sub]
      calc
        (starRingEnd ℂ z) ^ k * (z ^ k * δB z) ^ 2
          = ((starRingEnd ℂ z) ^ k * z ^ k) * (z ^ k * (δB z) ^ 2) := by ring
        _ = z ^ k * (δB z) ^ 2 := by rw [hzk, one_mul]
    rw [hc]
    exact circleAverage_holomorphic_zero_at_origin
      ((continuousOn_id.pow k).mul (hδB_cont.pow 2))
      (fun z hz ↦ (differentiableAt_fun_id.pow k).mul ((hδB_diff z hz).pow 2))
      (by rw [zero_pow (by omega : k ≠ 0), zero_mul])
  have hB1sq_c : Continuous fun θ : ℝ ↦
      (starRingEnd ℂ (circleMap 0 1 θ)) ^ k * (B₁ (circleMap 0 1 θ)) ^ 2 :=
    ((continuous_star.comp (continuous_circleMap 0 1)).pow k).mul
      ((hB₁_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
        simp [Metric.mem_closedBall, dist_zero_right, circleMap]).pow 2)
  have hB2sq_c : Continuous fun θ : ℝ ↦
      (starRingEnd ℂ (circleMap 0 1 θ)) ^ k * (B₂ (circleMap 0 1 θ)) ^ 2 :=
    ((continuous_star.comp (continuous_circleMap 0 1)).pow k).mul
      ((hB₂_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
        simp [Metric.mem_closedBall, dist_zero_right, circleMap]).pow 2)
  have hΦ_c : Continuous fun θ : ℝ ↦
      (starRingEnd ℂ (circleMap 0 1 θ)) ^ k * (B₁ (circleMap 0 1 θ) * B₂ (circleMap 0 1 θ)) :=
    ((continuous_star.comp (continuous_circleMap 0 1)).pow k).mul
      ((hB₁_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
        simp [Metric.mem_closedBall, dist_zero_right, circleMap]).mul
        (hB₂_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
          simp [Metric.mem_closedBall, dist_zero_right, circleMap]))
  have hdiff02 := havg_diff 0 2 (by omega)
  simp only [pow_zero, one_mul, Nat.mul_zero, zero_add] at hdiff02
  have hlin_diff :
      circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * ((B₁ z) ^ 2 - (B₂ z) ^ 2)) 0 1 =
        circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z) ^ 2) 0 1 -
          circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₂ z) ^ 2) 0 1 := by
    simp only [Real.circleAverage_def, Complex.real_smul, mul_sub]
    rw [intervalIntegral.integral_sub (hB1sq_c.intervalIntegrable _ _)
      (hB2sq_c.intervalIntegrable _ _), mul_sub]
  have hlin_sum :
      circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * ((B₁ z) ^ 2 + (B₂ z) ^ 2 - 2 * (B₁ z * B₂ z))) 0 1 =
        circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z) ^ 2) 0 1 +
          circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₂ z) ^ 2) 0 1 -
          2 * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z * B₂ z)) 0 1 := by
    simp only [Real.circleAverage_def, Complex.real_smul]
    have hrew_fn : (fun θ : ℝ ↦ (starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
        ((B₁ (circleMap 0 1 θ)) ^ 2 + (B₂ (circleMap 0 1 θ)) ^ 2 -
          2 * (B₁ (circleMap 0 1 θ) * B₂ (circleMap 0 1 θ)))) =
        fun θ : ℝ ↦
          ((starRingEnd ℂ (circleMap 0 1 θ)) ^ k * (B₁ (circleMap 0 1 θ)) ^ 2 +
            (starRingEnd ℂ (circleMap 0 1 θ)) ^ k * (B₂ (circleMap 0 1 θ)) ^ 2) -
            2 * ((starRingEnd ℂ (circleMap 0 1 θ)) ^ k *
              (B₁ (circleMap 0 1 θ) * B₂ (circleMap 0 1 θ))) := by ext θ; ring
    rw [hrew_fn, intervalIntegral.integral_sub
      ((hB1sq_c.intervalIntegrable _ _).add (hB2sq_c.intervalIntegrable _ _))
      ((hΦ_c.const_mul (2 : ℂ)).intervalIntegrable _ _),
      intervalIntegral.integral_add (hB1sq_c.intervalIntegrable _ _)
        (hB2sq_c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    ring
  rw [hlin_diff] at hdiff02
  rw [hlin_sum, havg_k_Φ] at havg_sq_sum
  have havg_k_B₁_sq : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₁ z) ^ 2) 0 1 =
      ((Φ_k + ((a : ℝ) - (b : ℝ)) / M ^ 2 : ℝ) : ℂ) := by
    push_cast at hdiff02 ⊢
    linear_combination (havg_sq_sum + hdiff02) / 2
  have havg_k_B₂_sq : circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (B₂ z) ^ 2) 0 1 =
      ((Φ_k - ((a : ℝ) - (b : ℝ)) / M ^ 2 : ℝ) : ℂ) := by
    push_cast at hdiff02 ⊢
    linear_combination (havg_sq_sum - hdiff02) / 2
  -- Radial phase limit almost everywhere on `[0, 2π]`
  have hradial_ae :
      ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
        Filter.Tendsto
          (fun r : ℝ ↦
            (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) *
              Complex.exp (-Complex.I * ((((d : ℕ) : ℝ) * t +
                2 * ∑' n : ℕ, r ^ (n + 1) * ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) : ℝ)))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (starRingEnd ℂ (B₁ (circleMap 0 1 t) * B₂ (circleMap 0 1 t)))) := by
    filter_upwards [circleMap_zero_one_roots_ae_ne_zero hG_ne] with t ht_ne ht_mem
    have hG_zt_ne : G.eval (circleMap 0 1 t) ≠ 0 := ht_ne ht_mem
    set z : ℂ := circleMap 0 1 t
    have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
    have hzz : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
    -- 1. Identify `starRingEnd ℂ (B₁ z * B₂ z)` with `ε₀ * (starRingEnd ℂ z)^d * G.eval z / starRingEnd ℂ (G.eval z)`
    have hK₁_ne : K₁.eval z ≠ 0 := by
      intro h0; apply hG_zt_ne; rw [hG_eq1, eval_mul, h0, mul_zero]
    have hK₂_ne : K₂.eval z ≠ 0 := by
      intro h0; apply hG_zt_ne; rw [hG_eq2, eval_mul, h0, mul_zero]
    have hD₁z_ne := hD₁_ne z hz1.le
    have hD₂z_ne := hD₂_ne z hz1.le
    have hMB1 : (M : ℂ) * B₁ z = (c₀ * p.eval z) / G.eval z := by
      have hev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hp_eq1
      rw [hc0_inv] at hev
      simp only [eval_mul, eval_C] at hev
      have hGe : G.eval z = D₁.eval z * K₁.eval z := by rw [hG_eq1, eval_mul]
      dsimp [B₁]; rw [hGe, hev]; field_simp [hD₁z_ne, hK₁_ne]
    have hMB2 : (M : ℂ) * B₂ z = (c_d * (conjReflect p.natDegree p).eval z) / G.eval z := by
      have hev := congr_arg (fun Q : ℂ[X] ↦ Q.eval z) hpstar_eq2
      rw [hcd_conj_inv] at hev
      simp only [eval_mul, eval_C] at hev
      have hGe : G.eval z = D₂.eval z * K₂.eval z := by rw [hG_eq2, eval_mul]
      dsimp [B₂]; rw [hGe, hev]; field_simp [hD₂z_ne, hK₂_ne]
    have hpstar_eval : (conjReflect p.natDegree p).eval z = z ^ d * starRingEnd ℂ (p.eval z) := by
      rw [hpstar_fac, eval_mul, eval_C, Polynomial.eval_prod]
      conv_rhs => rw [hp_fac, eval_mul, eval_C, Polynomial.eval_prod, map_mul, map_prod]
      have hprod_z : ∏ j : Fin p.natDegree, (1 - starRingEnd ℂ (α j) * z) =
          z ^ p.natDegree * ∏ j : Fin p.natDegree, starRingEnd ℂ (z - α j) := by
        have hzd : z ^ p.natDegree = ∏ _j : Fin p.natDegree, z := by simp
        rw [hzd, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_sub, mul_sub, mul_comm z (starRingEnd ℂ z), hzz]
        ring
      have hzd_eq : z ^ p.natDegree = z ^ d := by rw [hdeg_p]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [hprod_z, hzd_eq]; ring
    have hp_norm_sq : p.eval z * starRingEnd ℂ (p.eval z) =
        ((M : ℂ) ^ 2) * (G.eval z * starRingEnd ℂ (G.eval z)) := by
      have hn := norm_eval_eq_mahlerMeasure_mul_conjOuterPoly hp_ne hcd_norm hz1
      have hnsq1 : p.eval z * starRingEnd ℂ (p.eval z) = ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnsq2 : G.eval z * starRingEnd ℂ (G.eval z) = ((‖G.eval z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnsq1, hnsq2, hn]; dsimp [M, G, lam, α]; push_cast; ring
    have hM2_ne_c : ((M : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hM_pos.ne')
    have hG_conj_ne : starRingEnd ℂ (G.eval z) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hG_zt_ne
    have hΦ_boundary : starRingEnd ℂ (B₁ z * B₂ z) =
        (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) * (starRingEnd ℂ z) ^ d *
          (G.eval z / starRingEnd ℂ (G.eval z)) := by
      have hΦ_raw : B₁ z * B₂ z =
          (c₀ * c_d) * z ^ d * (starRingEnd ℂ (G.eval z) / G.eval z) := by
        apply mul_left_cancel₀ hM2_ne_c
        have hlhs : ((M : ℂ) ^ 2) * (B₁ z * B₂ z) = ((M : ℂ) * B₁ z) * ((M : ℂ) * B₂ z) := by ring
        rw [hlhs, hMB1, hMB2, hpstar_eval]
        have hnum : (c₀ * p.eval z / G.eval z) * (c_d * (z ^ d * starRingEnd ℂ (p.eval z)) / G.eval z) =
            (c₀ * c_d * z ^ d * (p.eval z * starRingEnd ℂ (p.eval z))) / (G.eval z) ^ 2 := by
          field_simp [hG_zt_ne]
        rw [hnum, hp_norm_sq]
        field_simp [hG_zt_ne]
      rw [hΦ_raw, map_mul, map_mul, map_mul, map_pow, map_div₀,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hc0_conj : starRingEnd ℂ c₀ = c₀ := by rw [hc0_eq]; exact map_intCast _ _
      rw [hc0_conj, hcd_conj, hc0_eq, hcd_eq, Int.cast_mul]
    -- 2. For `r ∈ (0, 1)`, match the exponential formula with `G.eval (r * z) / starRingEnd ℂ (G.eval (r * z))`
    have heq_on_Ioo : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) *
            Complex.exp (-Complex.I * ((((d : ℕ) : ℝ) * t +
              2 * ∑' n : ℕ, r ^ (n + 1) * ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) : ℝ)) =
          (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) * (starRingEnd ℂ z) ^ d *
            (G.eval ((r : ℂ) * z) / starRingEnd ℂ (G.eval ((r : ℂ) * z))) := by
      intro r hr
      rcases hr with ⟨hr0, hr1⟩
      have hrz_lt1 : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]; exact hr1
      have hG_rz : G.eval ((r : ℂ) * z) = Complex.exp (-logPotential p.natDegree lam ((r : ℂ) * z)) :=
        eval_conjOuterPoly_eq_exp_neg_logPotential hlam_le1 hrz_lt1
      have hzd_exp : (starRingEnd ℂ z) ^ d = Complex.exp (-Complex.I * (((d : ℕ) : ℝ) * t : ℝ)) := by
        have hzc : starRingEnd ℂ z = Complex.exp (-(t : ℂ) * Complex.I) := by
          dsimp [z, circleMap]
          simp only [zero_add, one_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
            Complex.conj_I]
          ring_nf
        rw [hzc, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      -- Relate `(logPotential p.natDegree lam (r * z)).im` to the sine series
      have hpsi_im : (logPotential p.natDegree lam ((r : ℂ) * z)).im =
          ∑' n : ℕ, r ^ (n + 1) * ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t) := by
        dsimp [logPotential]
        have hsum_lp := summable_logPotential_term hlam_le1 hrz_lt1
        rw [Complex.im_tsum hsum_lp]
        refine tsum_congr fun n ↦ ?_
        rw [powerSum_conj_of_intPoly P₀ (n + 1), hps_eq_ψ (n + 1) (Nat.succ_pos n)]
        have hden_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hdiv_c : (((((n + 1 : ℕ) : ℝ) * ψ (n + 1) : ℝ) : ℂ)) / ((n : ℂ) + 1) =
            ((ψ (n + 1) : ℝ) : ℂ) := by
          have hnc : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [hnc]; push_cast; field_simp [hden_ne]
        have hrz_pow : ((r : ℂ) * z) ^ (n + 1) =
            ((r ^ (n + 1) : ℝ) : ℂ) * Complex.exp (((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
          rw [mul_pow, Complex.ofReal_pow]
          congr 1
          dsimp [z, circleMap]
          simp only [zero_add, one_mul, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rw [hdiv_c, hrz_pow, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
        ring
      rw [hG_rz, ← Complex.exp_conj, ← Complex.exp_sub, hzd_exp, mul_assoc, ← Complex.exp_add]
      congr 1
      congr 1
      set w_lp : ℂ := logPotential p.natDegree lam ((r : ℂ) * z)
      have hw_diff : (-w_lp) - starRingEnd ℂ (-w_lp) = -Complex.I * ((2 * w_lp.im : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.mul_im]
        · simp [Complex.mul_re, Complex.mul_im]; ring
      rw [hw_diff, hpsi_im]
      push_cast; ring
    -- 3. Continuity of `r ↦ G.eval (r * z) / conj (G.eval (r * z))` at `r = 1`
    have hcont_at1 : Filter.Tendsto
        (fun r : ℝ ↦ (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) * (starRingEnd ℂ z) ^ d *
          (G.eval ((r : ℂ) * z) / starRingEnd ℂ (G.eval ((r : ℂ) * z))))
        (nhds (1 : ℝ))
        (nhds (starRingEnd ℂ (B₁ z * B₂ z))) := by
      rw [hΦ_boundary]
      have hG_r_cont : Continuous (fun r : ℝ ↦ G.eval ((r : ℂ) * z)) :=
        G.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
      have ht1 : Filter.Tendsto (fun r : ℝ ↦ G.eval ((r : ℂ) * z)) (nhds 1) (nhds (G.eval z)) := by
        simpa using (hG_r_cont.continuousAt (x := (1 : ℝ))).tendsto
      have ht2 : Filter.Tendsto (fun r : ℝ ↦ starRingEnd ℂ (G.eval ((r : ℂ) * z)))
          (nhds 1) (nhds (starRingEnd ℂ (G.eval z))) :=
        (continuous_star.continuousAt.tendsto).comp ht1
      exact tendsto_const_nhds.mul (ht1.div ht2 hG_conj_ne)
    have hnhds_le : Filter.Tendsto
        (fun r : ℝ ↦ (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) * (starRingEnd ℂ z) ^ d *
          (G.eval ((r : ℂ) * z) / starRingEnd ℂ (G.eval ((r : ℂ) * z))))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (starRingEnd ℂ (B₁ z * B₂ z))) :=
      hcont_at1.mono_left nhdsWithin_le_nhds
    have hev_eq :
        (fun r : ℝ ↦ (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) *
          Complex.exp (-Complex.I * ((((d : ℕ) : ℝ) * t +
            2 * ∑' n : ℕ, r ^ (n + 1) * ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) : ℝ)))
        =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        (fun r : ℝ ↦ (((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) * (starRingEnd ℂ z) ^ d *
          (G.eval ((r : ℂ) * z) / starRingEnd ℂ (G.eval ((r : ℂ) * z)))) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi (zero_lt_one : (0 : ℝ) < 1)] with r hr0 hr1
      exact heq_on_Ioo r ⟨hr0, hr1⟩
    exact hnhds_le.congr' hev_eq.symm
  exact ⟨{
    ψ := ψ, h := h, w := w,
    E_low := E_low, E_tail := E_tail, H_low := H_low, W_low := W_low,
    σ := σ, Φ_k := Φ_k, B₁ := B₁, B₂ := B₂,
    hm2_eq := hm2_eq,
    hE_low_def := rfl,
    hE_low_nonneg := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    hE_tail_nonneg := hE_tail_nn,
    hH_low_nonneg := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    hW_low_nonneg := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    hψ_radial := hψ_radial,
    hσ_abs := hσ_abs,
    hcs_hk := hcs_hk',
    hcs_coupled := hcs_coupled',
    hcs_wk := hcs_wk,
    hΦ_k_def := hΦ_k_def,
    hH_a := hH_a,
    hH_b := hH_b,
    hW_plus := hW_plus,
    hW_minus := hW_minus,
    hB₁_cont := hB₁_cont,
    hB₂_cont := hB₂_cont,
    hB₁_unimod := hB₁_unimod,
    hB₂_unimod := hB₂_unimod,
    havg_B₁ := havg_B₁,
    havg_B₂ := havg_B₂,
    havg_pos_B₁ := havg_pos_B₁,
    havg_pos_B₂ := havg_pos_B₂,
    havg_diff := havg_diff,
    havg_k_B₁ := havg_k_B₁,
    havg_k_B₂ := havg_k_B₂,
    havg_k_B₁_sq := havg_k_B₁_sq,
    havg_k_B₂_sq := havg_k_B₂_sq,
    havg_k_Φ := havg_k_Φ,
    hschur_cross := fun c₁ c₂ τ hτ ↦ by
      have hpin := unimodular_cross_schur_pinpoint
        (F₁ := fun z ↦ (M : ℂ) * B₁ z) (R₁ := R₁)
        (F₂ := fun z ↦ (M : ℂ) * B₂ z) (R₂ := R₂)
        hk1 hh0 (h k + (a : ℝ)) (h k + (b : ℝ)) c₁ c₂
        (continuousOn_const.mul hB₁_cont)
        (fun z hz ↦ (differentiableAt_const _).mul (hB₁_diff z hz))
        hR₁_cont hR₁_diff
        (continuousOn_const.mul hB₂_cont)
        (fun z hz ↦ (differentiableAt_const _).mul (hB₂_diff z hz))
        hR₂_cont hR₂_diff
        hF₁_decomp hF₂_decomp
        (fun z hz ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
            hB₁_unimod z hz, mul_one])
        (fun z hz ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
            hB₂_unimod z hz, mul_one])
        hτ
      dsimp only at hpin ⊢
      have hpull :
          circleAverage (fun z ↦
            (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
              ((M : ℂ) * B₁ z) * starRingEnd ℂ ((M : ℂ) * B₂ z)) 0 1 =
          ((M ^ 2 : ℝ) : ℂ) *
            circleAverage (fun z ↦
              (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
                B₁ z * starRingEnd ℂ (B₂ z)) 0 1 := by
        have hfn :
            (fun z : ℂ ↦
              (((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
                ((M : ℂ) * B₁ z) * starRingEnd ℂ ((M : ℂ) * B₂ z)) =
            fun z : ℂ ↦
              ((M ^ 2 : ℝ) : ℂ) *
                ((((1 + c₁ * c₂ : ℝ) : ℂ) + (c₁ : ℂ) * z ^ k + (c₂ : ℂ) * (starRingEnd ℂ z) ^ k) *
                  B₁ z * starRingEnd ℂ (B₂ z)) := by
          ext z; rw [map_mul, Complex.conj_ofReal]; push_cast; ring
        rw [hfn]
        simp only [Real.circleAverage_def, Complex.real_smul]
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hpull] at hpin
      exact hpin,
    hschur_shift_B₁ := fun m hm c₁ τ hτ ↦ by
      have hsh := unimodular_shifted_schur_pinpoint
        (F₁ := fun z ↦ (M : ℂ) * B₁ z) (R₁ := R₁)
        hk1 hh0 (h k + (a : ℝ)) c₁
        (continuousOn_const.mul hB₁_cont)
        (fun z hz ↦ (differentiableAt_const _).mul (hB₁_diff z hz))
        hR₁_cont hR₁_diff hF₁_decomp
        (fun z hz ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
            hB₁_unimod z hz, mul_one])
        hm hτ
      dsimp only at hsh ⊢
      have hpull :
          circleAverage (fun z ↦
            ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
              ((M : ℂ) * B₁ z)) 0 1 =
          (M : ℂ) *
            circleAverage (fun z ↦
              ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
                B₁ z) 0 1 := by
        have hfn :
            (fun z : ℂ ↦
              ((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
                ((M : ℂ) * B₁ z)) =
            fun z : ℂ ↦
              (M : ℂ) *
                (((starRingEnd ℂ z) ^ ((m + 1) * k) + (c₁ : ℂ) * (starRingEnd ℂ z) ^ (m * k)) *
                  B₁ z) := by
          ext z; ring
        rw [hfn]
        simp only [Real.circleAverage_def, Complex.real_smul]
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hpull] at hsh
      exact hsh,
    hradial_ae := hradial_ae
  }⟩

/-- **Subcase A1 (`3 ≤ |a + b|`, `|a - b| ≤ 1`)**: every subgolden unit-endpoint integer polynomial
`P₀ : ℤ[X]` with two-sided edge gap `k` (`1 ≤ k`, `2 * k < P₀.natDegree`), `|a - b| ≤ 1`, and
`3 ≤ |a + b|` strictly exceeds `intHigherMahlerMeasure 2 (X^2 - X - 1)`. -/
theorem subgolden_subcase_A1 {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hMφ : (P₀.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1)
    (hsum3 : 3 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)|) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  obtain ⟨sys⟩ := blaschke_taylor_and_parseval_system hc0 hcd hM1 hk1 h2k hgap
  set M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
  have hfac_ge1 : 1 ≤ M ^ 2 / (M ^ 2 - 1) := by
    have hpos : 0 < M ^ 2 - 1 := by nlinarith
    rw [one_le_div hpos]; linarith
  have hgold_lt := intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_30737
  rcases two_le_abs_left_or_right_of_edge hdiff hsum3 with ha2 | hb2
  · have ha2_r : (2 : ℝ) ≤ |((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)| := by exact_mod_cast ha2
    have hH_le : sys.H_low + (sys.h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)) ^ 2 ≤ M ^ 2 - 1 := by
      have h1 : (sys.h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)) ^ 2 ≤
          (M ^ 2 / (M ^ 2 - 1)) * (sys.h k + ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hfac_ge1
      linarith [sys.hH_a]
    have hgt := subcase_A1_energy_lower_bound hM1 hMφ sys.hE_low_nonneg sys.hH_low_nonneg
      ha2_r hH_le sys.hcs_hk
    rw [sys.hm2_eq]
    linarith [sys.hE_tail_nonneg]
  · have hb2_r : (2 : ℝ) ≤ |((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)| := by
      exact_mod_cast hb2
    have hH_le : sys.H_low +
        (sys.h k + ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) ^ 2 ≤ M ^ 2 - 1 := by
      have h1 : (sys.h k + ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) ^ 2 ≤
          (M ^ 2 / (M ^ 2 - 1)) *
            (sys.h k + ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hfac_ge1
      linarith [sys.hH_b]
    have hgt := subcase_A1_energy_lower_bound hM1 hMφ sys.hE_low_nonneg sys.hH_low_nonneg
      hb2_r hH_le sys.hcs_hk
    rw [sys.hm2_eq]
    linarith [sys.hE_tail_nonneg]

end TruthMines.HigherMahlerMeasure
