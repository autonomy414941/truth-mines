/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

/-!
# Hyperbolic Height Generation and Small-Denominator Isometric Covering

This module proves two foundational geometric ingredients for small-conductor converse theorems:

1. **Hyperbolic Height Generation (`height_generation`)**:
   If `H ≤ G ≤ GL(2, ℝ)` consists of matrices with `|det g| = 1`, contains the unit translation
   `T₁` and every element of `G` fixing `∞` (`g 1 0 = 0`), has locally finite lower rows in `G`
   with a uniform positive lower bound `c₀` on nonzero lower-left entries, and admits finitely
   many elements `h_j ∈ H` (`h_j 1 0 ≠ 0`) whose open isometric intervals
   `{x ∈ ℝ | |c_j x + d_j| < 1}` cover `[0, 1]`, then `H = G`.

2. **Dirichlet Small-Denominator Rational Approximation (`exists_coprime_small_denom_approx`)**:
   For any `Q ≥ 1` and any `x ∈ ℝ`, there exist integers `q, b` with `1 ≤ q ≤ Q`,
   `Int.gcd q b = 1`, and `|(q : ℝ) * x - (b : ℝ)| ≤ 1 / ((Q : ℝ) + 1)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix UpperHalfPlane Set Filter
open scoped MatrixGroups Topology

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Real shift matrix `T_r = !![1, r; 0, 1]` in `GL (Fin 2) ℝ`. -/
def transGL (r : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, r; 0, 1] (by simp)

@[simp]
lemma transGL_det (r : ℝ) : (transGL r).det.val = 1 := by
  simp [transGL]

@[simp]
lemma transGL_apply_00 (r : ℝ) : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
@[simp]
lemma transGL_apply_01 (r : ℝ) : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = r := rfl
@[simp]
lemma transGL_apply_10 (r : ℝ) : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
@[simp]
lemma transGL_apply_11 (r : ℝ) : (transGL r : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl

lemma transGL_add (r s : ℝ) : transGL (r + s) = transGL r * transGL s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transGL, Matrix.mul_apply, add_comm]

lemma transGL_zero : transGL 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transGL]

lemma transGL_zpow (n : ℤ) : (transGL 1) ^ n = transGL (n : ℝ) := by
  induction n using Int.induction_on with
  | zero => simp [transGL_zero]
  | succ k ih =>
      rw [zpow_add_one, ih, Int.cast_add, Int.cast_one, transGL_add]
  | pred k ih =>
      have hinv : (transGL 1)⁻¹ = transGL (-1) := by
        apply mul_eq_one_iff_inv_eq.mp
        rw [← transGL_add, add_neg_cancel, transGL_zero]
      rw [zpow_sub_one, ih, hinv, Int.cast_sub, Int.cast_one, sub_eq_add_neg, transGL_add]

lemma coe_transGL_smul (r : ℝ) (z : ℍ) : ((transGL r • z : ℍ) : ℂ) = (z : ℂ) + r := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [transGL_det]; exact zero_lt_one)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

@[simp]
lemma re_transGL_smul (r : ℝ) (z : ℍ) : (transGL r • z).re = z.re + r := by
  have h := congr_arg Complex.re (coe_transGL_smul r z)
  simpa using h

@[simp]
lemma im_transGL_smul (r : ℝ) (z : ℍ) : (transGL r • z).im = z.im := by
  have h := congr_arg Complex.im (coe_transGL_smul r z)
  simpa using h

/-- Lower row `(c, d)` of an element of `GL (Fin 2) ℝ` as a pair in `ℝ × ℝ`. -/
def lowerRow (g : GL (Fin 2) ℝ) : ℝ × ℝ := (g 1 0, g 1 1)

lemma normSq_denom_eq_lowerRow (g : GL (Fin 2) ℝ) (z : ℍ) :
    Complex.normSq (UpperHalfPlane.denom g z) =
      (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
  have hz : (z : ℂ) = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
  rw [UpperHalfPlane.denom, hz]
  simp [Complex.normSq_apply]
  ring

/-- **Hyperbolic Height Generation Lemma** (`small_cond.pdf` Lemma 2, generalized to `GL(2, ℝ)`
subgroups with unit absolute determinant):
if `H ≤ G` contains `T₁`, contains all elements of `G` with vanishing `(1, 0)`-entry, has
finitely many lower rows in `G` below any denominator bound, has a uniform gap `|g 1 0| ≥ c₀ > 0`
for nonzero `g 1 0`, and admits a finite open isometric cover of `[0, 1]` from elements of `H`,
then `H = G`. -/
theorem height_generation
    {H G : Subgroup (GL (Fin 2) ℝ)}
    (hHG : H ≤ G)
    (hdet : ∀ g ∈ G, |g.det.val| = 1)
    (hT1 : transGL 1 ∈ H)
    (h_inf : ∀ g ∈ G, g 1 0 = 0 → g ∈ H)
    (h_fin : ∀ (z : ℍ) (B : ℝ),
      Set.Finite (lowerRow '' {g : GL (Fin 2) ℝ | g ∈ G ∧ Complex.normSq (denom g z) ≤ B}))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h_gap : ∀ g ∈ G, g 1 0 ≠ 0 → c₀ ≤ |g 1 0|)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (h_cov_elem : ι → GL (Fin 2) ℝ)
    (h_cov_mem : ∀ j : ι, h_cov_elem j ∈ H)
    (h_cov_c : ∀ j : ι, (h_cov_elem j) 1 0 ≠ 0)
    (h_cov : ∀ x ∈ Icc (0 : ℝ) 1, ∃ j : ι, |(h_cov_elem j) 1 0 * x + (h_cov_elem j) 1 1| < 1) :
    H = G := by
  apply le_antisymm hHG
  -- Step 1: Uniform positive minimum height η on [0, 1] from compactness of [0, 1].
  let m : ℝ → ℝ := fun x =>
    Finset.univ.sup' Finset.univ_nonempty fun j : ι =>
      ((h_cov_elem j) 1 0)⁻¹ ^ 2 - (x + (h_cov_elem j) 1 1 / (h_cov_elem j) 1 0) ^ 2
  have hm_cont : Continuous m := by
    classical
    unfold m
    exact Continuous.finset_sup'_apply _ fun j _ => by fun_prop
  have hm_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < m x := by
    intro x hx
    obtain ⟨j, hj⟩ := h_cov x hx
    unfold m
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := fun i : ι =>
      ((h_cov_elem i) 1 0)⁻¹ ^ 2 - (x + (h_cov_elem i) 1 1 / (h_cov_elem i) 1 0) ^ 2)
      (Finset.mem_univ j))
    have hcj : (h_cov_elem j) 1 0 ≠ 0 := h_cov_c j
    have hsq : ((h_cov_elem j) 1 0 * x + (h_cov_elem j) 1 1) ^ 2 < 1 := by
      nlinarith [abs_lt.mp hj]
    have hdiv : (x + (h_cov_elem j) 1 1 / (h_cov_elem j) 1 0) ^ 2 < ((h_cov_elem j) 1 0)⁻¹ ^ 2 := by
      have h1 : x + (h_cov_elem j) 1 1 / (h_cov_elem j) 1 0 =
          ((h_cov_elem j) 1 0 * x + (h_cov_elem j) 1 1) / (h_cov_elem j) 1 0 := by
        field_simp [hcj]
      rw [h1, div_pow, inv_pow, ← one_div]
      exact div_lt_div_of_pos_right hsq (sq_pos_of_ne_zero hcj)
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hm_cont.continuousOn
  set η : ℝ := Real.sqrt (m x₀)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (hm_pos x₀ hx₀_mem)
  have hη_sq : η ^ 2 = m x₀ := Real.sq_sqrt (hm_pos x₀ hx₀_mem).le
  -- Step 2: Every H-orbit on ℍ contains a point of imaginary part ≥ η.
  have h_orbit_height : ∀ z : ℍ, ∃ h ∈ H, η ≤ (h • z).im := by
    intro z
    let S_rows : Set (ℝ × ℝ) :=
      lowerRow '' {g : GL (Fin 2) ℝ | g ∈ H ∧ Complex.normSq (denom g z) ≤ 1}
    have hS_fin : S_rows.Finite := by
      refine (h_fin z 1).subset ?_
      refine Set.image_mono fun g hg => ⟨hHG hg.1, hg.2⟩
    have h1_in : lowerRow (1 : GL (Fin 2) ℝ) ∈ S_rows := by
      refine ⟨1, ⟨H.one_mem, ?_⟩, rfl⟩
      simp
    -- Map each lower row `(c, d)` in `S_rows` to its height `z.im / ((c*z.re + d)^2 + (c*z.im)^2)`
    let heightOfRow : ℝ × ℝ → ℝ := fun p =>
      z.im / ((p.1 * z.re + p.2) ^ 2 + (p.1 * z.im) ^ 2)
    have h_heights_fin : (heightOfRow '' S_rows).Finite := hS_fin.image heightOfRow
    have h_heights_ne : (heightOfRow '' S_rows).Nonempty := ⟨_, ⟨_, h1_in, rfl⟩⟩
    -- Obtain a maximum element in the finite nonempty set of heights ≥ z.im
    let hfset := h_heights_fin.toFinset
    have hfs_ne : hfset.Nonempty := h_heights_fin.toFinset_nonempty.mpr h_heights_ne
    obtain ⟨M_val, hM_mem, hM_max⟩ : ∃ M ∈ hfset, ∀ v ∈ hfset, v ≤ M :=
      ⟨hfset.max' hfs_ne, Finset.max'_mem hfset hfs_ne, fun v hv => Finset.le_max' hfset v hv⟩
    rw [Set.Finite.mem_toFinset] at hM_mem
    obtain ⟨_, ⟨h₀, ⟨hh₀H, _⟩, rfl⟩, rfl⟩ := hM_mem
    -- Maximize over the ENTIRE H-orbit
    have hh₀_max : ∀ h ∈ H, (h • z).im ≤ (h₀ • z).im := by
      intro h hhH
      have him_eq : ∀ g ∈ H, (g • z).im = heightOfRow (lowerRow g) := by
        intro g hg
        rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet g (hHG hg), one_mul,
          normSq_denom_eq_lowerRow]
        rfl
      by_cases hle1 : Complex.normSq (denom h z) ≤ 1
      · rw [him_eq h hhH, him_eq h₀ hh₀H]
        apply hM_max
        rw [Set.Finite.mem_toFinset]
        exact ⟨lowerRow h, ⟨h, ⟨hhH, hle1⟩, rfl⟩, rfl⟩
      · push Not at hle1
        have hz_le_h0 : z.im ≤ (h₀ • z).im := by
          have hz1 : z.im = heightOfRow (lowerRow 1) := by
            simp [heightOfRow, lowerRow]
          rw [hz1, him_eq h₀ hh₀H]
          apply hM_max
          rw [Set.Finite.mem_toFinset]
          exact ⟨lowerRow 1, h1_in, rfl⟩
        have hh_lt_z : (h • z).im < z.im := by
          rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet h (hHG hhH), one_mul]
          exact div_lt_self z.im_pos hle1
        linarith
    -- Shift real part of `h₀ • z` into `[0, 1]` via an integer power of `T₁`
    let n : ℤ := -⌊(h₀ • z).re⌋
    let h₁ : GL (Fin 2) ℝ := (transGL 1) ^ n * h₀
    have hh₁H : h₁ ∈ H := H.mul_mem (H.zpow_mem hT1 n) hh₀H
    have hh₁_smul : h₁ • z = transGL (n : ℝ) • (h₀ • z) := by
      dsimp [h₁]
      rw [mul_smul, transGL_zpow]
    let z' : ℍ := h₁ • z
    have hz'_re_mem : z'.re ∈ Icc (0 : ℝ) 1 := by
      dsimp [z']
      rw [hh₁_smul, re_transGL_smul]
      dsimp [n]
      rw [Int.cast_neg]
      constructor
      · linarith [Int.floor_le (h₀ • z).re]
      · linarith [Int.lt_floor_add_one (h₀ • z).re]
    have hz'_im_eq : z'.im = (h₀ • z).im := by
      dsimp [z']
      rw [hh₁_smul, im_transGL_smul]
    -- Maximality at `z'` forces `normSq (denom (h_cov_elem j) z') ≥ 1` for every `j : ι`
    have h_denom_ge : ∀ j : ι, 1 ≤ Complex.normSq (denom (h_cov_elem j) z') := by
      intro j
      by_contra hlt
      push Not at hlt
      have hjH : h_cov_elem j * h₁ ∈ H := H.mul_mem (h_cov_mem j) hh₁H
      have him_gt : (h₀ • z).im < ((h_cov_elem j * h₁) • z).im := by
        have hstep : ((h_cov_elem j * h₁) • z).im = (h_cov_elem j • z').im := by
          dsimp [z']
          rw [mul_smul]
        rw [hstep, ← hz'_im_eq, UpperHalfPlane.im_smul_eq_div_normSq (h_cov_elem j) z',
          hdet (h_cov_elem j) (hHG (h_cov_mem j)), one_mul]
        exact (lt_div_iff₀ (normSq_denom_pos _ z'.im_ne_zero)).mpr (by nlinarith [z'.im_pos, hlt])
      linarith [hh₀_max _ hjH]
    -- Deduce `(z'.im)^2 ≥ m (z'.re) ≥ m x₀ = η^2`
    have hz'_sq_ge : m z'.re ≤ z'.im ^ 2 := by
      unfold m
      rw [Finset.sup'_le_iff]
      intro j _
      have hcj : (h_cov_elem j) 1 0 ≠ 0 := h_cov_c j
      have h1 := h_denom_ge j
      rw [normSq_denom_eq_lowerRow] at h1
      have hdiv : ((h_cov_elem j) 1 0)⁻¹ ^ 2 ≤
          (z'.re + (h_cov_elem j) 1 1 / (h_cov_elem j) 1 0) ^ 2 + z'.im ^ 2 := by
        have hfac : ((h_cov_elem j) 1 0 * z'.re + (h_cov_elem j) 1 1) ^ 2 +
            ((h_cov_elem j) 1 0 * z'.im) ^ 2 =
            ((h_cov_elem j) 1 0) ^ 2 *
              ((z'.re + (h_cov_elem j) 1 1 / (h_cov_elem j) 1 0) ^ 2 + z'.im ^ 2) := by
          field_simp [hcj]
        rw [hfac] at h1
        rw [inv_pow]
        exact (inv_le_iff_one_le_mul₀' (sq_pos_of_ne_zero hcj)).mpr h1
      linarith
    have hm_ge : η ^ 2 ≤ z'.im ^ 2 := by
      rw [hη_sq]
      exact (hx₀_min hz'_re_mem).trans hz'_sq_ge
    refine ⟨h₁, hh₁H, ?_⟩
    nlinarith [hη_pos, z'.im_pos]
  -- Step 3: Take `g ∈ G` and evaluate `h_orbit_height` at `g • (I * Y)` for `Y > 1 / (c₀^2 * η)`.
  intro g hgG
  let Y : ℝ := 1 / (c₀ ^ 2 * η) + 1
  have hY_pos : 0 < Y := by positivity
  let zY : ℍ := ⟨Complex.I * Y, by simp [hY_pos]⟩
  have hzY_re : zY.re = 0 := by
    change (Complex.I * (Y : ℂ)).re = 0
    simp
  have hzY_im : zY.im = Y := by
    change (Complex.I * (Y : ℂ)).im = Y
    simp
  obtain ⟨h, hhH, h_im_ge⟩ := h_orbit_height (g • zY)
  rw [← mul_smul] at h_im_ge
  have hhgG : h * g ∈ G := G.mul_mem (hHG hhH) hgG
  have hc_zero : (h * g) 1 0 = 0 := by
    by_contra hc_ne
    have hc_ge : c₀ ≤ |(h * g) 1 0| := h_gap (h * g) hhgG hc_ne
    have hc_sq : c₀ ^ 2 ≤ ((h * g) 1 0) ^ 2 := by
      rw [← sq_abs ((h * g) 1 0)]
      exact pow_le_pow_left₀ hc₀.le hc_ge 2
    have hdenom_ge : c₀ ^ 2 * Y ^ 2 ≤ Complex.normSq (denom (h * g) zY) := by
      calc c₀ ^ 2 * Y ^ 2
        _ ≤ ((h * g) 1 0) ^ 2 * zY.im ^ 2 := by
            rw [hzY_im]
            exact mul_le_mul_of_nonneg_right hc_sq (sq_nonneg Y)
        _ = ((h * g) 1 0 * zY.im) ^ 2 := by ring
        _ ≤ Complex.normSq (denom (h * g) zY) := c_mul_im_sq_le_normSq_denom (h * g) zY
    have him_ub : ((h * g) • zY).im < η := by
      rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet (h * g) hhgG, one_mul, hzY_im]
      have hpos_cY : 0 < c₀ ^ 2 * Y ^ 2 := by positivity
      have h1 : Y / Complex.normSq (denom (h * g) zY) ≤ Y / (c₀ ^ 2 * Y ^ 2) :=
        div_le_div_of_nonneg_left hY_pos.le hpos_cY hdenom_ge
      have h2 : Y / (c₀ ^ 2 * Y ^ 2) = 1 / (c₀ ^ 2 * Y) := by
        field_simp [hY_pos.ne', hc₀.ne']
      have h3 : 1 / (c₀ ^ 2 * Y) < η := by
        rw [div_lt_iff₀ (by positivity)]
        have hY_gt : 1 / (c₀ ^ 2 * η) < Y := by dsimp [Y]; linarith
        have h4 : 1 < η * (c₀ ^ 2 * Y) := by
          have := mul_lt_mul_of_pos_left hY_gt (show 0 < c₀ ^ 2 * η by positivity)
          have hcancel : (c₀ ^ 2 * η) * (1 / (c₀ ^ 2 * η)) = 1 := by
            field_simp [hc₀.ne', hη_pos.ne']
          linarith
        linarith
      linarith
    linarith
  have hhgH : h * g ∈ H := h_inf (h * g) hhgG hc_zero
  have hgH : h⁻¹ * (h * g) ∈ H := H.mul_mem (H.inv_mem hhH) hhgH
  simpa using hgH

/-- **Dirichlet's Small-Denominator Rational Approximation Theorem** (coprime form):
for every `Q ≥ 1` and every `x ∈ ℝ`, there exist `q : ℕ` and `b : ℤ` such that
`1 ≤ q ≤ Q`, `Int.gcd q b = 1`, and `|(q : ℝ) * x - (b : ℝ)| ≤ 1 / ((Q : ℝ) + 1)`. -/
theorem exists_coprime_small_denom_approx (Q : ℕ) (hQ : 1 ≤ Q) (x : ℝ) :
    ∃ (q : ℕ) (b : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime q b.natAbs ∧
      |(q : ℝ) * x - (b : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
  -- First obtain a not-necessarily-coprime pair `(q₀, b₀)` with `1 ≤ q₀ ≤ Q`.
  suffices h_raw : ∃ (q₀ : ℕ) (b₀ : ℤ), 1 ≤ q₀ ∧ q₀ ≤ Q ∧
      |(q₀ : ℝ) * x - (b₀ : ℝ)| ≤ 1 / ((Q : ℝ) + 1) by
    obtain ⟨q₀, b₀, hq₀_ge, hq₀_le, h_dist⟩ := h_raw
    let g : ℕ := Nat.gcd q₀ b₀.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hq₀_ge
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    let q : ℕ := q₀ / g
    have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_left q₀ b₀.natAbs
    have hg_dvd_b : (g : ℤ) ∣ b₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right q₀ b₀.natAbs)
    let b : ℤ := b₀ / (g : ℤ)
    have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
    have hb_mul : b * (g : ℤ) = b₀ := Int.ediv_mul_cancel hg_dvd_b
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀_ge hg_dvd_q) hg_pos
    have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
    have hcop : Nat.Coprime q b.natAbs := by
      have hb_abs : b.natAbs * g = b₀.natAbs := by
        have h1 := congr_arg Int.natAbs hb_mul
        simpa [Int.natAbs_mul] using h1
      have hbn : b.natAbs = b₀.natAbs / g := by
        rw [← hb_abs, Nat.mul_div_cancel _ hg_pos]
      rw [hbn]
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.coprime_div_gcd_div_gcd hg_pos)
    refine ⟨q, b, hq_pos, hq_le, hcop, ?_⟩
    have hscale : (q₀ : ℝ) * x - (b₀ : ℝ) = (g : ℝ) * ((q : ℝ) * x - (b : ℝ)) := by
      have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
      have hbR : (b₀ : ℝ) = (b : ℝ) * (g : ℝ) := by exact_mod_cast hb_mul.symm
      rw [hqR, hbR]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (by positivity)] at h_dist
    calc |(q : ℝ) * x - (b : ℝ)|
      _ ≤ (g : ℝ) * |(q : ℝ) * x - (b : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hg_ge1
      _ ≤ 1 / ((Q : ℝ) + 1) := h_dist
  -- Pigeonhole proof for `h_raw` on the `Q + 2` values `j * x - ⌊j * x⌋` (`0 ≤ j ≤ Q`)
  -- vs `Q + 1` bins `[k / (Q + 1), (k + 1) / (Q + 1))` (`0 ≤ k ≤ Q`)?
  -- Note: `j ∈ Fin (Q + 1)` gives `Q + 1` values `0, 1, ..., Q`; to have `Q + 2` points with
  -- difference `≤ Q`, check first if any `1 ≤ j ≤ Q` lands in bin `0` or bin `Q`!
  let N1 : ℝ := (Q : ℝ) + 1
  have hN1_pos : 0 < N1 := by positivity
  let frac : ℕ → ℝ := fun j => (j : ℝ) * x - (⌊(j : ℝ) * x⌋ : ℝ)
  have hfrac_nonneg : ∀ j, 0 ≤ frac j := fun j => sub_nonneg.mpr (Int.floor_le _)
  have hfrac_lt_one : ∀ j, frac j < 1 := fun j => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  by_cases h_edge : ∃ j : ℕ, 1 ≤ j ∧ j ≤ Q ∧ (frac j ≤ 1 / N1 ∨ 1 - 1 / N1 ≤ frac j)
  · obtain ⟨j, hj1, hjQ, hcase⟩ := h_edge
    rcases hcase with hlow | hhigh
    · refine ⟨j, ⌊(j : ℝ) * x⌋, hj1, hjQ, ?_⟩
      rw [abs_of_nonneg (hfrac_nonneg j)]
      exact hlow
    · refine ⟨j, ⌊(j : ℝ) * x⌋ + 1, hj1, hjQ, ?_⟩
      have hdiff : (j : ℝ) * x - ((⌊(j : ℝ) * x⌋ + 1 : ℤ) : ℝ) = frac j - 1 := by
        dsimp only [frac]; push_cast; ring
      rw [hdiff, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hfrac_lt_one j)))]
      linarith
  · push Not at h_edge
    -- Every `1 ≤ j ≤ Q` satisfies `1 / (Q + 1) < frac j < Q / (Q + 1)`.
    -- In particular `Q ≥ 2` (if `Q = 1`, `1 / 2 < frac 1 < 1 / 2` is impossible).
    rcases eq_or_lt_of_le hQ with rfl | hQ2
    · exfalso
      have h1 := h_edge 1 le_rfl le_rfl
      dsimp only [N1] at h1
      norm_num at h1
      linarith [h1.1, h1.2]
    · -- Map `Fin Q` (`j + 1` for `j : Fin Q`) into `Fin (Q - 1)` via `⌊N1 * frac (j + 1)⌋ - 1`
      let bin : Fin Q → Fin (Q - 1) := fun i =>
        let j := i.val + 1
        have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
        have hjQ : j ≤ Q := Nat.succ_le_of_lt i.isLt
        let k : ℤ := ⌊N1 * frac j⌋
        have hk_ge1 : 1 ≤ k := by
          refine Int.le_floor.mpr ?_
          have hgt := (h_edge j hj1 hjQ).1
          have hmul : 1 < frac j * N1 := (div_lt_iff₀ hN1_pos).mp hgt
          rw [Int.cast_one]
          linarith
        have hk_ltQ : k < (Q : ℤ) := by
          refine Int.floor_lt.mpr ?_
          have hlt := (h_edge j hj1 hjQ).2
          have hmul := mul_lt_mul_of_pos_left hlt hN1_pos
          have hrhs : N1 * (1 - 1 / N1) = (Q : ℝ) := by
            dsimp only [N1]; field_simp [hN1_pos.ne']; ring
          rw [hrhs] at hmul
          exact_mod_cast hmul
        ⟨(k - 1).toNat, by omega⟩
      have hcard : Fintype.card (Fin (Q - 1)) < Fintype.card (Fin Q) := by
        simp; omega
      obtain ⟨i₁, i₂, hne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
      -- Order `i₁, i₂` so `a < b`
      have h_ord : ∃ a b : Fin Q, a.val < b.val ∧ bin a = bin b := by
        rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
        · exact ⟨i₁, i₂, hlt, hbin_eq⟩
        · exact absurd (Fin.ext heq) hne
        · exact ⟨i₂, i₁, hgt, hbin_eq.symm⟩
      obtain ⟨a, b, hab_lt, hab_bin⟩ := h_ord
      let j₁ := a.val + 1
      let j₂ := b.val + 1
      have hj₁_1 : 1 ≤ j₁ := Nat.succ_le_succ (Nat.zero_le _)
      have hj₁_Q : j₁ ≤ Q := Nat.succ_le_of_lt a.isLt
      have hj₂_1 : 1 ≤ j₂ := Nat.succ_le_succ (Nat.zero_le _)
      have hj₂_Q : j₂ ≤ Q := Nat.succ_le_of_lt b.isLt
      have hk1_ge : 1 ≤ ⌊N1 * frac j₁⌋ := by
        refine Int.le_floor.mpr ?_
        have hmul : 1 < frac j₁ * N1 := (div_lt_iff₀ hN1_pos).mp (h_edge j₁ hj₁_1 hj₁_Q).1
        rw [Int.cast_one]; linarith
      have hk2_ge : 1 ≤ ⌊N1 * frac j₂⌋ := by
        refine Int.le_floor.mpr ?_
        have hmul : 1 < frac j₂ * N1 := (div_lt_iff₀ hN1_pos).mp (h_edge j₂ hj₂_1 hj₂_Q).1
        rw [Int.cast_one]; linarith
      have hfl_eq : ⌊N1 * frac j₁⌋ = ⌊N1 * frac j₂⌋ := by
        have hv := congr_arg Fin.val hab_bin
        dsimp only [bin] at hv
        change (⌊N1 * frac j₁⌋ - 1).toNat = (⌊N1 * frac j₂⌋ - 1).toNat at hv
        omega
      refine ⟨j₂ - j₁, ⌊(j₂ : ℝ) * x⌋ - ⌊(j₁ : ℝ) * x⌋, by omega, by omega, ?_⟩
      have hsub_cast : ((j₂ - j₁ : ℕ) : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) :=
        Nat.cast_sub (Nat.le_of_lt (Nat.succ_lt_succ hab_lt))
      have hdiff_eq : ((j₂ - j₁ : ℕ) : ℝ) * x -
          ((⌊(j₂ : ℝ) * x⌋ - ⌊(j₁ : ℝ) * x⌋ : ℤ) : ℝ) = frac j₂ - frac j₁ := by
        rw [hsub_cast]; dsimp only [frac]; push_cast; ring
      rw [hdiff_eq]
      set k := ⌊N1 * frac j₁⌋
      have h1L : (k : ℝ) ≤ N1 * frac j₁ := Int.floor_le _
      have h1U : N1 * frac j₁ < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2L : (k : ℝ) ≤ N1 * frac j₂ := hfl_eq ▸ Int.floor_le _
      have h2U : N1 * frac j₂ < (k : ℝ) + 1 := hfl_eq ▸ Int.lt_floor_add_one _
      have habs_mul : N1 * |frac j₂ - frac j₁| ≤ 1 := by
        rw [← abs_of_pos hN1_pos, ← abs_mul, mul_sub]
        rw [abs_le]
        constructor <;> linarith
      exact (le_div_iff₀' hN1_pos).mpr habs_mul

end TruthMines.SquarefreeSmallConductorConverse
