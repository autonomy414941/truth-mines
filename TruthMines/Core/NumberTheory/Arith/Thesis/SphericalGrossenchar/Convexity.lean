module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.StripGrowth

/-!
# Uniform spherical Größencharakter convexity

The existing vertical-strip Phragmén–Lindelöf inequalities, uniform over all characters whose finite-unit kernel contains the specified subgroup, together with the pole-removed trivial-character bound.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology ComplexConjugate FourierTransform

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory

namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

set_option maxHeartbeats 800000 in
/-- Zero-Stirling Phragmén–Lindelöf vertical-strip convexity bound for nontrivial spherical
Grossencharacters `ψ ≠ 1` with finite-unit kernel containing `H₀`. -/
theorem uniform_vertical_strip_convexity
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (hCof : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : SphericalGrossenchar F), ψ ≠ 1 → H₀ ≤ ψ.toHom.ker →
        ∀ {u : ℂ}, (-1 / 2 : ℝ) ≤ u.re → u.re ≤ 1 + ε →
          ‖ψ.L u‖ ≤ C * (2 + |u.im| + ψ.archNorm) ^
            ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
  obtain ⟨C_left, hC_left_pos, hC_left⟩ := exists_norm_L_neg_half_le hOpen hCof
  let C_right : ℝ := ((1 : SphericalGrossenchar F).L ((1 + ε : ℝ) : ℂ)).re
  have hC_right_pos : 0 < C_right :=
    (L_one_real_pos (F := F) (by linarith : 1 < 1 + ε)).2
  let d : ℝ := (Module.finrank ℚ F : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let W : ℝ := 3 / 2 + ε
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let C : ℝ := max (C_right * Real.exp (W ^ 2))
    (C_left * Real.exp (W ^ 2 + d ^ 2 / 4))
  have hC_pos : 0 < C := lt_max_of_lt_left (mul_pos hC_right_pos (Real.exp_pos _))
  refine ⟨C, hC_pos, fun ψ hψ hker {u} hulo huhi => ?_⟩
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + ε
  have hba : b - a = W := by dsimp [a, b, W]; ring
  let M₀ : ℝ := 2 + |u.im| + ψ.archNorm
  have hM₀_ge2 : 2 ≤ M₀ := by dsimp [M₀]; linarith [abs_nonneg u.im, ψ.archNorm_nonneg]
  have hM₀_pos : 0 < M₀ := by linarith
  let lam : ℝ := d * Real.log M₀ / W
  have hlam_nn : 0 ≤ lam :=
    div_nonneg (mul_nonneg hd_nn (Real.log_nonneg (by linarith))) hW_pos.le
  let f : ℂ → ℂ := fun z =>
    ψ.L z * Complex.exp ((z - u) ^ 2) * Complex.exp ((lam : ℂ) * (z - (b : ℂ)))
  have hf_diff : Differentiable ℂ f :=
    ((ψ.differentiable_L_of_ne_one hψ).mul
      (((differentiable_id.sub_const u).pow 2).cexp)).mul
      (((differentiable_id.sub_const (b : ℂ)).const_mul (lam : ℂ)).cexp)
  have hB : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, by rw [hba]; exact div_pos Real.pi_pos hW_pos, 0, ?_⟩
    obtain ⟨C_arch, B_arch, hCa_pos, hBa_pos, hArch⟩ := exists_norm_invArch_strip_le ψ
    obtain ⟨C_zc, hCzc_pos, hZc⟩ := exists_norm_zetaCentered_strip_le ψ.test_standard
    let K_bound : ℝ := C_arch * C_zc *
      Real.exp (W ^ 2 + B_arch * |u.im| + B_arch ^ 2 / 4)
    refine Asymptotics.IsBigO.of_bound K_bound ?_
    have hev_im : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop,
        ψ.archNorm + 4 ≤ |z.im| :=
      Filter.preimage_mem_comap (Filter.Ici_mem_atTop (ψ.archNorm + 4))
    filter_upwards [Filter.mem_inf_of_left hev_im,
      Filter.mem_inf_of_right (Filter.mem_principal_self (Complex.re ⁻¹' Ioo a b))]
      with z him hstrip
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    have hz_lo : (-1 / 2 : ℝ) ≤ z.re := hstrip.1.le
    have hz_hi : z.re ≤ 1 + ε := hstrip.2.le
    obtain ⟨bz, hbz_ne, hbz1, hbze, hden_ge⟩ := exists_single_inf_denom_ge_one ψ him
    have hden_ne : ψ.denom bz z ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    have hL_val := L_eq_zetaCentered (ψ := ψ) hbz_ne (fun h => (hψ h).elim) hden_ne
    have hL_le : ‖ψ.L z‖ ≤ C_arch * C_zc * Real.exp (B_arch * |z.im|) := by
      rw [hL_val, norm_mul, norm_div]
      have h1 : ‖ψ.invArch z‖ ≤ C_arch * Real.exp (B_arch * |z.im|) :=
        hArch hz_lo (by linarith) (by linarith)
      have h2 : ‖zetaCentered ψ.standard ψ bz z‖ / ‖ψ.denom bz z‖ ≤ C_zc :=
        (div_le_self (norm_nonneg _) hden_ge).trans
          (hZc ψ hbz1 hbze (by linarith) (by linarith))
      calc
        ‖ψ.invArch z‖ * (‖zetaCentered ψ.standard ψ bz z‖ / ‖ψ.denom bz z‖) ≤
            (C_arch * Real.exp (B_arch * |z.im|)) * C_zc :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C_arch * C_zc * Real.exp (B_arch * |z.im|) := by ring
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hlam_nn (by dsimp [b]; linarith)
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq]
      have hdiff_le : |z.re - u.re| ≤ W := by
        rw [abs_le]; dsimp [W] at *; constructor <;> linarith
      have hsq_le : (z.re - u.re) ^ 2 ≤ W ^ 2 := by
        nlinarith [abs_le.mp hdiff_le, hW_pos]
      linarith
    dsimp only [f]
    rw [norm_mul, norm_mul]
    calc
      ‖ψ.L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ * ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤
          (C_arch * C_zc * Real.exp (B_arch * |z.im|)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * 1 := by
        refine mul_le_mul (mul_le_mul hL_le hexp_gauss (norm_nonneg _) (by positivity))
          hexp_lam (norm_nonneg _) (by positivity)
      _ = C_arch * C_zc * Real.exp (B_arch * |z.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        rw [mul_one, mul_assoc (C_arch * C_zc), ← Real.exp_add]
      _ ≤ K_bound := by
        dsimp only [K_bound]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have htri : |z.im| ≤ |z.im - u.im| + |u.im| := by
          simpa using abs_add_le (z.im - u.im) u.im
        have hsq_nn : 0 ≤ (|z.im - u.im| - B_arch / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith
  have hle_a : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C := by
    intro z hza
    dsimp only [f]
    rw [norm_mul, norm_mul]
    have hL := hC_left ψ hker hza
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = M₀ ^ (-d) := by
      rw [Complex.norm_exp]
      have hre : ((lam : ℂ) * (z - (b : ℂ))).re = -d * Real.log M₀ := by
        have h1 : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
        rw [h1, hza, show a - b = -W by dsimp [a, b, W]; ring]
        dsimp [lam]
        field_simp [hW_pos.ne']
      rw [hre, Real.rpow_def_of_pos hM₀_pos]
      congr 1; ring
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hza]
      have hdiff_le : |a - u.re| ≤ W := by
        rw [abs_le]; dsimp [a, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    have hbase_ratio : (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) * M₀ ^ (-d) ≤
        Real.exp (d * |z.im - u.im|) := by
      rw [← Real.rpow_natCast (2 + |z.im| + ψ.archNorm)]
      change (2 + |z.im| + ψ.archNorm) ^ d * M₀ ^ (-d) ≤ _
      rw [Real.rpow_neg hM₀_pos.le, ← div_eq_mul_inv,
        ← Real.div_rpow (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) hM₀_pos.le]
      have hquot : (2 + |z.im| + ψ.archNorm) / M₀ ≤ 1 + |z.im - u.im| := by
        rw [div_le_iff₀ hM₀_pos]
        have htri : |z.im| ≤ |u.im| + |z.im - u.im| := by
          have := abs_add_le u.im (z.im - u.im); simpa using this
        dsimp [M₀] at *
        nlinarith [abs_nonneg (z.im - u.im)]
      calc
        ((2 + |z.im| + ψ.archNorm) / M₀) ^ d ≤ (1 + |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow
            (div_nonneg (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) hM₀_pos.le)
            hquot hd_nn
        _ ≤ (Real.exp |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow (by linarith [abs_nonneg (z.im - u.im)])
            (by linarith [Real.add_one_le_exp |z.im - u.im|]) hd_nn
        _ = Real.exp (d * |z.im - u.im|) := by
          rw [← Real.exp_mul, mul_comm]
    rw [hexp_lam]
    calc
      ‖ψ.L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ * M₀ ^ (-d) ≤
          (C_left * (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * M₀ ^ (-d) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hL hexp_gauss (norm_nonneg _)
            (mul_nonneg hC_left_pos.le
              (pow_nonneg (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) _)))
          (Real.rpow_nonneg hM₀_pos.le _)
      _ = C_left * (((2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) * M₀ ^ (-d)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) := by ring
      _ ≤ C_left * (Real.exp (d * |z.im - u.im|) * Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbase_ratio (Real.exp_pos _).le) hC_left_pos.le
      _ = C_left * Real.exp (d * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        rw [← Real.exp_add]
      _ ≤ C_left * Real.exp (W ^ 2 + d ^ 2 / 4) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_left_pos.le
        have hsq_nn : 0 ≤ (|z.im - u.im| - d / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith
      _ ≤ C := le_max_right _ _
  have hle_b : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ C := by
    intro z hzb
    dsimp only [f]
    rw [norm_mul, norm_mul]
    have hL : ‖ψ.L z‖ ≤ C_right :=
      ψ.norm_L_le_of_re_ge (by linarith [show b = 1 + ε from rfl]) (by rw [hzb])
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have : ((lam : ℂ) * (z - (b : ℂ))).re = 0 := by simp [hzb]
      rw [this, Real.exp_zero]
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤ Real.exp (W ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hzb]
      have hdiff_le : |b - u.re| ≤ W := by
        rw [abs_le]; dsimp [b, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos, sq_nonneg (z.im - u.im)]
    rw [hexp_lam, mul_one]
    exact (mul_le_mul hL hexp_gauss (norm_nonneg _) hC_right_pos.le).trans (le_max_left _ _)
  have hfu : ‖f u‖ ≤ C :=
    PhragmenLindelof.vertical_strip hf_diff.diffContOnCl hB hle_a hle_b hulo huhi
  have hfu_eq : ‖f u‖ = ‖ψ.L u‖ * M₀ ^ (-(d * (1 + ε - u.re) / W)) := by
    dsimp only [f]
    rw [sub_self, zero_pow two_ne_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp]
    have hre : ((lam : ℂ) * (u - (b : ℂ))).re = -(d * (1 + ε - u.re) / W) * Real.log M₀ := by
      have h1 : ((lam : ℂ) * (u - (b : ℂ))).re = lam * (u.re - b) := by simp
      rw [h1]
      dsimp [lam, b]
      ring
    rw [hre, Real.rpow_def_of_pos hM₀_pos]
    congr 2; ring
  rw [hfu_eq] at hfu
  have hrpow_pos : 0 < M₀ ^ (d * (1 + ε - u.re) / W) := Real.rpow_pos_of_pos hM₀_pos _
  have hmul := mul_le_mul_of_nonneg_right hfu hrpow_pos.le
  rw [mul_assoc, ← Real.rpow_add hM₀_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

set_option maxHeartbeats 800000 in
/-- Zero-Stirling Phragmén–Lindelöf vertical-strip convexity bound for the entire pole-removed
Dedekind zeta function `poleRemovedL1 F`. -/
theorem poleRemovedL1_vertical_strip_convexity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {u : ℂ}, (-1 / 2 : ℝ) ≤ u.re → u.re ≤ 1 + ε →
        ‖poleRemovedL1 F u‖ ≤ C₁ * (2 + |u.im|) *
          (2 + |u.im|) ^ ((Module.finrank ℚ F : ℝ) * (1 + ε - u.re) / (3 / 2 + ε)) := by
  let H_triv : Subgroup (Idele F) := ⊤
  have hOpen_top : ∀ w : FinPlace F,
      IsOpen ((H_triv.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)) :=
    fun _ => by change IsOpen (Set.univ : Set _); exact isOpen_univ
  have hCof_top : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H_triv.comap (Idele.single (.fin w)) :=
    Eventually.of_forall fun _ _ _ => trivial
  obtain ⟨C_left, hC_left_pos, hC_left⟩ := exists_norm_L_neg_half_le hOpen_top hCof_top
  let C_right : ℝ := ((1 : SphericalGrossenchar F).L ((1 + ε : ℝ) : ℂ)).re
  have hC_right_pos : 0 < C_right :=
    (L_one_real_pos (F := F) (by linarith : 1 < 1 + ε)).2
  let d : ℝ := (Module.finrank ℚ F : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let W : ℝ := 3 / 2 + ε
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let C₁ : ℝ := max (C_right * Real.exp (W ^ 2 + 1 / 4))
    (C_left * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4))
  have hC₁_pos : 0 < C₁ := lt_max_of_lt_left (mul_pos hC_right_pos (Real.exp_pos _))
  refine ⟨C₁, hC₁_pos, fun {u} hulo huhi => ?_⟩
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + ε
  have hba : b - a = W := by dsimp [a, b, W]; ring
  have harch1 : (1 : SphericalGrossenchar F).archNorm = 0 := by
    unfold archNorm
    apply le_antisymm
    · exact sup'_le _ _ fun w _ => by simp
    · exact (1 : SphericalGrossenchar F).archNorm_nonneg
  let M₀ : ℝ := 2 + |u.im|
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [abs_nonneg u.im]
  let lam : ℝ := d * Real.log M₀ / W
  have hlam_nn : 0 ≤ lam :=
    div_nonneg (mul_nonneg hd_nn (Real.log_nonneg (by dsimp [M₀]; linarith [abs_nonneg u.im]))) hW_pos.le
  let f : ℂ → ℂ := fun z =>
    poleRemovedL1 F z * Complex.exp ((z - u) ^ 2) * Complex.exp ((lam : ℂ) * (z - (b : ℂ)))
  have hf_diff : Differentiable ℂ f :=
    ((differentiable_poleRemovedL1 (F := F)).mul
      (((differentiable_id.sub_const u).pow 2).cexp)).mul
      (((differentiable_id.sub_const (b : ℂ)).const_mul (lam : ℂ)).cexp)
  have hnorm_z_sub_one : ∀ {z : ℂ}, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 1 + ε →
      ‖z - 1‖ ≤ M₀ * Real.exp |z.im - u.im| := by
    intro z h1 h2
    have hn1 : ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im (z - 1)
    have hn2 : |(z - 1).re| ≤ 2 := by
      rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
    have hn3 : |(z - 1).im| = |z.im| := by simp
    have htri : |z.im| ≤ |u.im| + |z.im - u.im| := by
      have := abs_add_le u.im (z.im - u.im); simpa using this
    have h4 : ‖z - 1‖ ≤ M₀ * (1 + |z.im - u.im|) := by
      dsimp [M₀]; nlinarith [abs_nonneg (z.im - u.im), abs_nonneg u.im]
    exact h4.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp |z.im - u.im|]) hM₀_pos.le)
  have hB : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, by rw [hba]; exact div_pos Real.pi_pos hW_pos, 0, ?_⟩
    obtain ⟨C_arch, B_arch, hCa_pos, hBa_pos, hArch⟩ :=
      exists_norm_invArch_strip_le (1 : SphericalGrossenchar F)
    obtain ⟨C_zc, hCzc_pos, hZc⟩ :=
      exists_norm_zetaCentered_strip_le (1 : SphericalGrossenchar F).test_standard
    let B' : ℝ := B_arch + 1
    let K_bound : ℝ := C_arch * C_zc * M₀ *
      Real.exp (W ^ 2 + B' * |u.im| + B' ^ 2 / 4)
    refine Asymptotics.IsBigO.of_bound K_bound ?_
    have hev_im : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop,
        (1 : SphericalGrossenchar F).archNorm + 4 ≤ |z.im| :=
      Filter.preimage_mem_comap (Filter.Ici_mem_atTop ((1 : SphericalGrossenchar F).archNorm + 4))
    filter_upwards [Filter.mem_inf_of_left hev_im,
      Filter.mem_inf_of_right (Filter.mem_principal_self (Complex.re ⁻¹' Ioo a b))]
      with z him hstrip
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    have hz_lo : (-1 / 2 : ℝ) ≤ z.re := hstrip.1.le
    have hz_hi : z.re ≤ 1 + ε := hstrip.2.le
    have hz_ne1 : z ≠ 1 := fun h1 => by
      rw [h1, Complex.one_im, abs_zero, harch1, zero_add] at him; linarith
    have hz_ne0 : z ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_im, abs_zero, harch1, zero_add] at him; linarith
    obtain ⟨bz, hbz_ne, hbz1, hbze, hden_ge⟩ :=
      exists_single_inf_denom_ge_one (1 : SphericalGrossenchar F) him
    have hden_ne : (1 : SphericalGrossenchar F).denom bz z ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    have hL_val := (1 : SphericalGrossenchar F).L_eq_zetaCentered hbz_ne
      (fun _ => ⟨hz_ne0, hz_ne1⟩) hden_ne
    have hL_le : ‖(1 : SphericalGrossenchar F).L z‖ ≤ C_arch * C_zc * Real.exp (B_arch * |z.im|) := by
      rw [hL_val, norm_mul, norm_div]
      have h1 : ‖(1 : SphericalGrossenchar F).invArch z‖ ≤ C_arch * Real.exp (B_arch * |z.im|) :=
        hArch hz_lo (by linarith) (by linarith)
      have h2 : ‖zetaCentered (1 : SphericalGrossenchar F).standard 1 bz z‖ /
          ‖(1 : SphericalGrossenchar F).denom bz z‖ ≤ C_zc :=
        (div_le_self (norm_nonneg _) hden_ge).trans
          (hZc 1 hbz1 hbze (by linarith) (by linarith))
      calc
        ‖(1 : SphericalGrossenchar F).invArch z‖ *
          (‖zetaCentered (1 : SphericalGrossenchar F).standard 1 bz z‖ /
            ‖(1 : SphericalGrossenchar F).denom bz z‖) ≤
            (C_arch * Real.exp (B_arch * |z.im|)) * C_zc :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C_arch * C_zc * Real.exp (B_arch * |z.im|) := by ring
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hlam_nn (by dsimp [b]; linarith)
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq]
      have hdiff_le : |z.re - u.re| ≤ W := by
        rw [abs_le]; dsimp [W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    dsimp only [f]
    rw [poleRemovedL1_eq_of_ne_one hz_ne1, norm_mul, norm_mul, norm_mul]
    calc
      ‖z - 1‖ * ‖(1 : SphericalGrossenchar F).L z‖ *
        ‖Complex.exp ((z - u) ^ 2)‖ * ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ ≤
          (M₀ * Real.exp |z.im - u.im|) *
            (C_arch * C_zc * Real.exp (B_arch * |z.im|)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * 1 := by
        refine mul_le_mul
          (mul_le_mul
            (mul_le_mul (hnorm_z_sub_one hz_lo hz_hi) hL_le (norm_nonneg _) (by positivity))
            hexp_gauss (norm_nonneg _) (by positivity))
          hexp_lam (norm_nonneg _) (by positivity)
      _ = C_arch * C_zc * M₀ *
          Real.exp (|z.im - u.im| + B_arch * |z.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        have : (M₀ * Real.exp |z.im - u.im|) *
            (C_arch * C_zc * Real.exp (B_arch * |z.im|)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * 1 =
            C_arch * C_zc * M₀ *
              (Real.exp |z.im - u.im| * Real.exp (B_arch * |z.im|) *
                Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) := by ring
        rw [this, ← Real.exp_add, ← Real.exp_add]
      _ ≤ K_bound := by
        dsimp only [K_bound, B']
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have htri : |z.im| ≤ |z.im - u.im| + |u.im| := by
          simpa using abs_add_le (z.im - u.im) u.im
        have hsq_nn : 0 ≤ (|z.im - u.im| - (B_arch + 1) / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith [abs_nonneg u.im]
  have hle_a : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ C₁ * M₀ := by
    intro z hza
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1] at hza; norm_num [a] at hza
    dsimp only [f]
    rw [poleRemovedL1_eq_of_ne_one hz_ne1, norm_mul, norm_mul, norm_mul]
    have hL := hC_left 1 (fun _ _ => rfl) hza
    rw [harch1, add_zero] at hL
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = M₀ ^ (-d) := by
      rw [Complex.norm_exp]
      have hre : ((lam : ℂ) * (z - (b : ℂ))).re = -d * Real.log M₀ := by
        have h1 : ((lam : ℂ) * (z - (b : ℂ))).re = lam * (z.re - b) := by simp
        rw [h1, hza, show a - b = -W by dsimp [a, b, W]; ring]
        dsimp [lam]; field_simp [hW_pos.ne']
      rw [hre, Real.rpow_def_of_pos hM₀_pos]; congr 1; ring
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hza]
      have hdiff_le : |a - u.re| ≤ W := by
        rw [abs_le]; dsimp [a, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    have hbase_ratio : (2 + |z.im|) ^ (Module.finrank ℚ F) * M₀ ^ (-d) ≤
        Real.exp (d * |z.im - u.im|) := by
      rw [← Real.rpow_natCast (2 + |z.im|)]
      change (2 + |z.im|) ^ d * M₀ ^ (-d) ≤ _
      rw [Real.rpow_neg hM₀_pos.le, ← div_eq_mul_inv,
        ← Real.div_rpow (by linarith [abs_nonneg z.im]) hM₀_pos.le]
      have hquot : (2 + |z.im|) / M₀ ≤ 1 + |z.im - u.im| := by
        rw [div_le_iff₀ hM₀_pos]
        have htri : |z.im| ≤ |u.im| + |z.im - u.im| := by
          have := abs_add_le u.im (z.im - u.im); simpa using this
        dsimp [M₀] at *; nlinarith [abs_nonneg (z.im - u.im), abs_nonneg u.im]
      calc
        ((2 + |z.im|) / M₀) ^ d ≤ (1 + |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow (div_nonneg (by linarith [abs_nonneg z.im]) hM₀_pos.le) hquot hd_nn
        _ ≤ (Real.exp |z.im - u.im|) ^ d :=
          Real.rpow_le_rpow (by linarith [abs_nonneg (z.im - u.im)])
            (by linarith [Real.add_one_le_exp |z.im - u.im|]) hd_nn
        _ = Real.exp (d * |z.im - u.im|) := by rw [← Real.exp_mul, mul_comm]
    rw [hexp_lam]
    calc
      ‖z - 1‖ * ‖(1 : SphericalGrossenchar F).L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ * M₀ ^ (-d) ≤
          (M₀ * Real.exp |z.im - u.im|) * (C_left * (2 + |z.im|) ^ (Module.finrank ℚ F)) *
            Real.exp (W ^ 2 - (z.im - u.im) ^ 2) * M₀ ^ (-d) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul (hnorm_z_sub_one (by rw [hza]) (by rw [hza]; dsimp [a]; linarith))
              hL (norm_nonneg _) (mul_nonneg hM₀_pos.le (Real.exp_pos _).le))
            hexp_gauss (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM₀_pos.le (Real.exp_pos _).le)
              (mul_nonneg hC_left_pos.le (pow_nonneg (by linarith [abs_nonneg z.im]) _))))
          (Real.rpow_nonneg hM₀_pos.le _)
      _ = C_left * M₀ * (((2 + |z.im|) ^ (Module.finrank ℚ F) * M₀ ^ (-d)) *
            (Real.exp |z.im - u.im| * Real.exp (W ^ 2 - (z.im - u.im) ^ 2))) := by ring
      _ ≤ C_left * M₀ * (Real.exp (d * |z.im - u.im|) *
            (Real.exp |z.im - u.im| * Real.exp (W ^ 2 - (z.im - u.im) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbase_ratio (by positivity))
          (mul_nonneg hC_left_pos.le hM₀_pos.le)
      _ = C_left * M₀ * Real.exp ((d + 1) * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ C_left * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) * M₀ := by
        have hexp_le : Real.exp ((d + 1) * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) ≤
            Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq_nn : 0 ≤ (|z.im - u.im| - (d + 1) / 2) ^ 2 := sq_nonneg _
          have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
          nlinarith
        calc
          C_left * M₀ * Real.exp ((d + 1) * |z.im - u.im| + (W ^ 2 - (z.im - u.im) ^ 2)) ≤
              C_left * M₀ * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC_left_pos.le hM₀_pos.le)
          _ = C_left * Real.exp (W ^ 2 + (d + 1) ^ 2 / 4) * M₀ := by ring
      _ ≤ C₁ * M₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀_pos.le
  have hle_b : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ C₁ * M₀ := by
    intro z hzb
    have hz_ne1 : z ≠ 1 := fun h1 => by
      have : z.re = 1 := by rw [h1, Complex.one_re]
      linarith [show b = 1 + ε from rfl]
    dsimp only [f]
    rw [poleRemovedL1_eq_of_ne_one hz_ne1, norm_mul, norm_mul, norm_mul]
    have hL : ‖(1 : SphericalGrossenchar F).L z‖ ≤ C_right :=
      (1 : SphericalGrossenchar F).norm_L_le_of_re_ge
        (by linarith [show b = 1 + ε from rfl]) (by rw [hzb])
    have hexp_lam : ‖Complex.exp ((lam : ℂ) * (z - (b : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have : ((lam : ℂ) * (z - (b : ℂ))).re = 0 := by simp [hzb]
      rw [this, Real.exp_zero]
    have hexp_gauss : ‖Complex.exp ((z - u) ^ 2)‖ ≤
        Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre_sq : ((z - u) ^ 2).re = (z.re - u.re) ^ 2 - (z.im - u.im) ^ 2 := by
        rw [sq, Complex.mul_re]; simp [sq]
      rw [hre_sq, hzb]
      have hdiff_le : |b - u.re| ≤ W := by
        rw [abs_le]; dsimp [b, W] at *; constructor <;> linarith
      nlinarith [abs_le.mp hdiff_le, hW_pos]
    rw [hexp_lam, mul_one]
    calc
      ‖z - 1‖ * ‖(1 : SphericalGrossenchar F).L z‖ * ‖Complex.exp ((z - u) ^ 2)‖ ≤
          (M₀ * Real.exp |z.im - u.im|) * C_right * Real.exp (W ^ 2 - (z.im - u.im) ^ 2) := by
        refine mul_le_mul
          (mul_le_mul
            (hnorm_z_sub_one (by rw [hzb]; linarith [show b = 1 + ε from rfl]) (by rw [hzb]))
            hL (norm_nonneg _) (mul_nonneg hM₀_pos.le (Real.exp_pos _).le))
          hexp_gauss (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM₀_pos.le (Real.exp_pos _).le) hC_right_pos.le)
      _ = C_right * (Real.exp |z.im - u.im| * Real.exp (W ^ 2 - (z.im - u.im) ^ 2)) * M₀ := by ring
      _ ≤ C_right * Real.exp (W ^ 2 + 1 / 4) * M₀ := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_right_pos.le) hM₀_pos.le
        have hsq_nn : 0 ≤ (|z.im - u.im| - 1 / 2) ^ 2 := sq_nonneg _
        have hsq_abs : |z.im - u.im| ^ 2 = (z.im - u.im) ^ 2 := sq_abs _
        nlinarith
      _ ≤ C₁ * M₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀_pos.le
  have hfu : ‖f u‖ ≤ C₁ * M₀ :=
    PhragmenLindelof.vertical_strip hf_diff.diffContOnCl hB hle_a hle_b hulo huhi
  have hfu_eq : ‖f u‖ = ‖poleRemovedL1 F u‖ * M₀ ^ (-(d * (1 + ε - u.re) / W)) := by
    dsimp only [f]
    rw [sub_self, zero_pow two_ne_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp]
    have hre : ((lam : ℂ) * (u - (b : ℂ))).re = -(d * (1 + ε - u.re) / W) * Real.log M₀ := by
      have h1 : ((lam : ℂ) * (u - (b : ℂ))).re = lam * (u.re - b) := by simp
      rw [h1]; dsimp [lam, b]; ring
    rw [hre, Real.rpow_def_of_pos hM₀_pos]; congr 2; ring
  rw [hfu_eq] at hfu
  have hrpow_pos : 0 < M₀ ^ (d * (1 + ε - u.re) / W) := Real.rpow_pos_of_pos hM₀_pos _
  have hmul := mul_le_mul_of_nonneg_right hfu hrpow_pos.le
  rw [mul_assoc, ← Real.rpow_add hM₀_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

end SphericalGrossenchar

end TruthMines.Core.NumberTheory.Arith
