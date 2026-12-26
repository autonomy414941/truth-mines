module

public import TruthMines.Results.CyclicShiftRearrangement.FourierPerturbation

/-!
# Exact Dihedral Stabilizer of the First-Harmonic Kernel `L = {c ∈ ℝ^n : ĉ_1 = 0}`

This module proves that for every `n ≥ 3`, a permutation `P : Equiv.Perm (Fin n)` preserves the
codimension-2 real subspace
```
L = { c : Fin n → ℝ | fourierCoeff n c 1 = 0 }
```
if and only if `P` is a dihedral permutation (`IsDihedralPerm P`).

The proof avoids any external geometric library:
1. For `P ∈ D_n`, `P⁻¹` acts by a cyclic shift or reversal, multiplying `ĉ_1` by a unit phase
   or conjugating it and multiplying by a unit phase.
2. Conversely, if `P` preserves `L`, orthogonal projection of `u ∘ P⁻¹` and `v ∘ P⁻¹` onto
   `span{u, v}` (where `u_j = cos(2π j/n)`, `v_j = sin(2π j/n)`) leaves a residual in `L` that
   must vanish, forcing `P⁻¹` to act orthogonally on the regular `n`-gon vertices `(u_j, v_j)`.
   Orthogonality preserves all pairwise cosines `cos(2π(i - j)/n)`, hence preserves adjacency on
   the `n`-cycle, and a two-step induction with injectivity forces `P⁻¹ ∈ D_n`, hence `P ∈ D_n`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.CyclicShiftRearrangement

/-- The real codimension-2 subspace `L = {c : Fin n → ℝ | ĉ_1 = 0}`. -/
def fourierKernel (n : ℕ) : Set (Fin n → ℝ) :=
  {c : Fin n → ℝ | fourierCoeff n c 1 = 0}

/-! ### Forward direction: dihedral permutations preserve `L` -/

lemma isDihedralPerm_preserves_fourierKernel {n : ℕ} (hn : 0 < n) {P : Equiv.Perm (Fin n)}
    (hP : IsDihedralPerm P) {c : Fin n → ℝ} (hc : c ∈ fourierKernel n) :
    c ∘ P ∈ fourierKernel n := by
  change fourierCoeff n (c ∘ P) 1 = 0
  have hc1 : fourierCoeff n c 1 = 0 := hc
  have hQ : IsDihedralPerm P⁻¹ := isDihedralPerm_inv hP
  have hreidx : fourierCoeff n (c ∘ P) 1 =
      ∑ k : Fin n, (c k : ℂ) * (zeta n) ^ (-(((P⁻¹ k).val : ℤ))) := by
    unfold fourierCoeff
    rw [← Equiv.sum_comp P⁻¹]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Function.comp_apply]
  rw [hreidx]
  rcases hQ with ⟨s, hshift | hrev⟩
  · have hterm : ∀ k : Fin n,
        (c k : ℂ) * (zeta n) ^ (-(((P⁻¹ k).val : ℤ))) =
          (zeta n) ^ (-(s : ℤ)) * ((c k : ℂ) * (zeta n) ^ (-((1 : ℤ) * (k.val : ℤ)))) := by
      intro k
      rw [hshift k]
      have hmod : (zeta n) ^ (-((((k.val + s) % n : ℕ) : ℤ))) =
          (zeta n) ^ (-(s : ℤ)) * (zeta n) ^ (-((k.val : ℤ))) := by
        have hpos : (zeta n) ^ ((k.val + s) % n) = (zeta n) ^ (k.val + s) := zeta_pow_mod hn _
        have hinv : (zeta n) ^ (-((((k.val + s) % n : ℕ) : ℤ))) =
            ((zeta n) ^ ((k.val + s) % n))⁻¹ := by rw [zpow_neg, zpow_natCast]
        rw [hinv, hpos, pow_add, mul_inv, ← zpow_natCast, ← zpow_natCast,
          ← zpow_neg, ← zpow_neg, mul_comm]
      rw [hmod, one_mul]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    change (zeta n) ^ (-(s : ℤ)) * fourierCoeff n c 1 = 0
    rw [hc1, mul_zero]
  · have hterm : ∀ k : Fin n,
        (c k : ℂ) * (zeta n) ^ (-(((P⁻¹ k).val : ℤ))) =
          (zeta n) ^ (-((s : ℤ) + (n : ℤ) - 1)) *
            ((c k : ℂ) * (zeta n) ^ (-(((-1 : ℤ)) * (k.val : ℤ)))) := by
      intro k
      rw [hrev k]
      have hmod : (zeta n) ^ (-((((s + (n - 1 - k.val)) % n : ℕ) : ℤ))) =
          (zeta n) ^ (-((s : ℤ) + (n : ℤ) - 1)) * (zeta n) ^ (k.val : ℤ) := by
        have hpos : (zeta n) ^ ((s + (n - 1 - k.val)) % n) =
            (zeta n) ^ (s + (n - 1 - k.val)) := zeta_pow_mod hn _
        have hinv : (zeta n) ^ (-((((s + (n - 1 - k.val)) % n : ℕ) : ℤ))) =
            ((zeta n) ^ ((s + (n - 1 - k.val)) % n))⁻¹ := by rw [zpow_neg, zpow_natCast]
        rw [hinv, hpos, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (zeta_ne_zero n)]
        congr 1
        have hk : k.val < n := k.isLt
        omega
      rw [hmod]
      have h1 : -((-1 : ℤ) * (k.val : ℤ)) = (k.val : ℤ) := by ring
      rw [h1]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    change (zeta n) ^ (-((s : ℤ) + (n : ℤ) - 1)) * fourierCoeff n c (-1) = 0
    rw [← star_fourierCoeff, hc1, star_zero, mul_zero]

/-! ### Trigonometric basis and orthogonality for `n ≥ 3` -/

private noncomputable def cosVec (n : ℕ) (j : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (j.val : ℝ) / (n : ℝ))

private noncomputable def sinVec (n : ℕ) (j : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * (j.val : ℝ) / (n : ℝ))

private lemma mem_fourierKernel_iff {n : ℕ} (c : Fin n → ℝ) :
    c ∈ fourierKernel n ↔
      (∑ j : Fin n, c j * cosVec n j = 0) ∧ (∑ j : Fin n, c j * sinVec n j = 0) := by
  change fourierCoeff n c 1 = 0 ↔ _
  have hre : (fourierCoeff n c 1).re = ∑ j : Fin n, c j * cosVec n j := by
    unfold fourierCoeff cosVec
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_mul, zeta_zpow]
    have harg : (((-(j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
        -(2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by push_cast; ring
    rw [harg]
    have hargC : ((-(2 * Real.pi * (j.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
        -(((2 * Real.pi * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hargC, exp_neg_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
  have him : (fourierCoeff n c 1).im = -(∑ j : Fin n, c j * sinVec n j) := by
    unfold fourierCoeff sinVec
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_mul, zeta_zpow]
    have harg : (((-(j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
        -(2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by push_cast; ring
    rw [harg]
    have hargC : ((-(2 * Real.pi * (j.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
        -(((2 * Real.pi * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hargC, exp_neg_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.sub_im, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero]
    ring
  constructor
  · intro h0
    rw [h0, Complex.zero_re] at hre
    rw [h0, Complex.zero_im] at him
    exact ⟨hre.symm, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · simp [hre, h1]
    · simp [him, h2]

private lemma sum_cosVec_sinVec_ortho {n : ℕ} (hn : 3 ≤ n) :
    (∑ j : Fin n, (cosVec n j) ^ 2 = (n : ℝ) / 2) ∧
    (∑ j : Fin n, (sinVec n j) ^ 2 = (n : ℝ) / 2) ∧
    (∑ j : Fin n, cosVec n j * sinVec n j = 0) := by
  have hn0 : 0 < n := by omega
  have hsum2 : ∑ j : Fin n, (zeta n) ^ ((2 : ℤ) * (j.val : ℤ)) = 0 := by
    rw [sum_zeta_zpow_fin hn0 2]
    have hndvd : ¬ ((n : ℤ) ∣ (2 : ℤ)) := by
      rintro ⟨q, hq⟩
      have h1 : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
      rcases lt_or_gt_of_ne hq_ne with hneg | hpos <;> nlinarith
    simp [hndvd]
  have hre : ∑ j : Fin n, ((cosVec n j) ^ 2 - (sinVec n j) ^ 2) = 0 := by
    have h0 := congrArg Complex.re hsum2
    rw [Complex.zero_re, Complex.re_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zeta_zpow]
    have harg : ((((2 : ℤ) * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
        2 * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero]
    unfold cosVec sinVec
    rw [Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.val : ℝ) / (n : ℝ))
    linarith
  have him : ∑ j : Fin n, (2 * cosVec n j * sinVec n j) = 0 := by
    have h0 := congrArg Complex.im hsum2
    rw [Complex.zero_im, Complex.im_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zeta_zpow]
    have harg : ((((2 : ℤ) * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
        2 * (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_one, add_zero, zero_add]
    unfold cosVec sinVec
    rw [Real.sin_two_mul]; ring
  have hpyth_sum : ∑ j : Fin n, ((cosVec n j) ^ 2 + (sinVec n j) ^ 2) = (n : ℝ) := by
    have hterm : ∀ j : Fin n, (cosVec n j) ^ 2 + (sinVec n j) ^ 2 = 1 := fun j ↦ by
      unfold cosVec sinVec
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (j.val : ℝ) / (n : ℝ))]
    simp [hterm]
  rw [Finset.sum_sub_distrib] at hre
  rw [Finset.sum_add_distrib] at hpyth_sum
  have hprod : ∑ j : Fin n, cosVec n j * sinVec n j = 0 := by
    have : ∑ j : Fin n, (2 * cosVec n j * sinVec n j) =
        2 * ∑ j : Fin n, cosVec n j * sinVec n j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  exact ⟨by linarith, by linarith, hprod⟩

/-! ### Cosine adjacency characterization on the regular `n`-gon -/

private lemma cos_eq_cos_adj_imp {n : ℕ} (hn : 3 ≤ n) (a b : Fin n)
    (hcos : Real.cos (2 * Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ)) =
      Real.cos (2 * Real.pi / (n : ℝ))) :
    a.val = (b.val + 1) % n ∨ a.val = (b.val + (n - 1)) % n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le_pi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  let d : ℕ := if b.val ≤ a.val then a.val - b.val else b.val - a.val
  have hd_lt : d < n := by
    have ha := a.isLt; have hb := b.isLt
    dsimp only [d]; split_ifs <;> omega
  have hcos_d : Real.cos (2 * Real.pi * (d : ℝ) / (n : ℝ)) = Real.cos (2 * Real.pi / (n : ℝ)) := by
    dsimp only [d]
    split_ifs with hle
    · rw [Nat.cast_sub hle]; exact hcos
    · have hle' : a.val ≤ b.val := by omega
      rw [Nat.cast_sub hle']
      have hneg : 2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (n : ℝ) =
          -(2 * Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (n : ℝ)) := by ring
      rw [hneg, Real.cos_neg]; exact hcos
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    rw [hd0] at hcos_d
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hcos_d
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, h2_le_pi⟩
      (by positivity : (0 : ℝ) < 2 * Real.pi / (n : ℝ))
    rw [Real.cos_zero] at hlt
    linarith
  have hd_cases : d = 1 ∨ d = n - 1 := by
    by_contra hneither
    push Not at hneither
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    have hd_le : (d : ℝ) ≤ (n : ℝ) - 2 := by
      have : d + 2 ≤ n := by omega
      have hcast : (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    set φ : ℝ := 2 * Real.pi * (d : ℝ) / (n : ℝ)
    have hlow : 2 * Real.pi / (n : ℝ) < φ := by
      dsimp only [φ]
      rw [div_lt_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hhigh : φ < 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
      dsimp only [φ]
      have hsub : 2 * Real.pi - 2 * Real.pi / (n : ℝ) = 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      rw [hsub, div_lt_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hlt : Real.cos φ < Real.cos (2 * Real.pi / (n : ℝ)) := by
      have h2_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
      by_cases hpi : φ ≤ Real.pi
      · exact Real.strictAntiOn_cos ⟨by positivity, h2_le_pi⟩ ⟨by linarith, hpi⟩ hlow
      · push Not at hpi
        rw [← Real.cos_two_pi_sub φ]
        exact Real.strictAntiOn_cos ⟨by positivity, h2_le_pi⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  -- Translate `|a - b| ∈ {1, n - 1}` into `a = (b ± 1) % n`
  have ha := a.isLt; have hb := b.isLt
  dsimp only [d] at hd_cases
  split_ifs at hd_cases with hle
  · rcases hd_cases with h1 | hn1
    · left
      have hlt : b.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · right
      have hlt : b.val + (n - 1) < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  · rcases hd_cases with h1 | hn1
    · right
      have hval : (b.val + (n - 1)) % n = (a.val + n) % n := by congr 1; omega
      rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · left
      have hval : (b.val + 1) % n = (a.val + n) % n := by congr 1; omega
      rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-! ### Reverse direction: stabilizer of `L` is contained in `D_n` -/

/-- Exact dihedral stabilizer theorem: for every `n ≥ 3`, a permutation `P` preserves the
codimension-2 subspace `L = {c ∈ ℝ^n : ĉ_1 = 0}` if and only if `P` is dihedral. -/
theorem preserves_fourierKernel_iff_isDihedral {n : ℕ} (hn : 3 ≤ n) (P : Equiv.Perm (Fin n)) :
    (∀ c ∈ fourierKernel n, c ∘ P ∈ fourierKernel n) ↔ IsDihedralPerm P := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hpres
    let Q : Equiv.Perm (Fin n) := P⁻¹
    obtain ⟨hcu, hcv, huv⟩ := sum_cosVec_sinVec_ortho hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Every `c ∈ L` is orthogonal to both `u ∘ Q` and `v ∘ Q`
    have horth_Q : ∀ c ∈ fourierKernel n,
        (∑ k : Fin n, c k * cosVec n (Q k) = 0) ∧ (∑ k : Fin n, c k * sinVec n (Q k) = 0) := by
      intro c hc
      have hP_mem := (mem_fourierKernel_iff (c ∘ P)).mp (hpres c hc)
      have h1 : ∑ k : Fin n, c k * cosVec n (Q k) = ∑ j : Fin n, c (P j) * cosVec n j := by
        rw [← Equiv.sum_comp P]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Q]
      have h2 : ∑ k : Fin n, c k * sinVec n (Q k) = ∑ j : Fin n, c (P j) * sinVec n j := by
        rw [← Equiv.sum_comp P]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Q]
      exact ⟨h1.trans hP_mem.1, h2.trans hP_mem.2⟩
    -- Project `u ∘ Q` and `v ∘ Q` onto `span{u, v}`
    let a : ℝ := (2 / (n : ℝ)) * ∑ k : Fin n, cosVec n (Q k) * cosVec n k
    let b : ℝ := (2 / (n : ℝ)) * ∑ k : Fin n, cosVec n (Q k) * sinVec n k
    let c₀ : ℝ := (2 / (n : ℝ)) * ∑ k : Fin n, sinVec n (Q k) * cosVec n k
    let d : ℝ := (2 / (n : ℝ)) * ∑ k : Fin n, sinVec n (Q k) * sinVec n k
    have huQ : ∀ k : Fin n, cosVec n (Q k) = a * cosVec n k + b * sinVec n k := by
      let r : Fin n → ℝ := fun k ↦ cosVec n (Q k) - a * cosVec n k - b * sinVec n k
      have hr_u : ∑ k : Fin n, r k * cosVec n k = 0 := by
        have h1 : ∑ k : Fin n, r k * cosVec n k =
            (∑ k : Fin n, cosVec n (Q k) * cosVec n k) -
            a * (∑ k : Fin n, (cosVec n k) ^ 2) -
            b * (∑ k : Fin n, cosVec n k * sinVec n k) := by
          simp only [r, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hcu, huv, mul_zero, sub_zero]
        dsimp only [a]; field_simp [hn_ne]; ring
      have hr_v : ∑ k : Fin n, r k * sinVec n k = 0 := by
        have h1 : ∑ k : Fin n, r k * sinVec n k =
            (∑ k : Fin n, cosVec n (Q k) * sinVec n k) -
            a * (∑ k : Fin n, cosVec n k * sinVec n k) -
            b * (∑ k : Fin n, (sinVec n k) ^ 2) := by
          simp only [r, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hcv, huv, mul_zero, sub_zero]
        dsimp only [b]; field_simp [hn_ne]; ring
      have hr_mem : r ∈ fourierKernel n := (mem_fourierKernel_iff r).mpr ⟨hr_u, hr_v⟩
      have hr_uQ : ∑ k : Fin n, r k * cosVec n (Q k) = 0 := (horth_Q r hr_mem).1
      have hr_sq : ∑ k : Fin n, (r k) ^ 2 = 0 := by
        have h1 : ∑ k : Fin n, (r k) ^ 2 =
            (∑ k : Fin n, r k * cosVec n (Q k)) -
            a * (∑ k : Fin n, r k * cosVec n k) -
            b * (∑ k : Fin n, r k * sinVec n k) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [r]; ring
        rw [h1, hr_uQ, hr_u, hr_v]; ring
      intro k
      have hk0 : (r k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (r i)).mp hr_sq k (Finset.mem_univ k)
      have hrk : r k = 0 := sq_eq_zero_iff.mp hk0
      dsimp only [r] at hrk; linarith
    have hvQ : ∀ k : Fin n, sinVec n (Q k) = c₀ * cosVec n k + d * sinVec n k := by
      let r : Fin n → ℝ := fun k ↦ sinVec n (Q k) - c₀ * cosVec n k - d * sinVec n k
      have hr_u : ∑ k : Fin n, r k * cosVec n k = 0 := by
        have h1 : ∑ k : Fin n, r k * cosVec n k =
            (∑ k : Fin n, sinVec n (Q k) * cosVec n k) -
            c₀ * (∑ k : Fin n, (cosVec n k) ^ 2) -
            d * (∑ k : Fin n, cosVec n k * sinVec n k) := by
          simp only [r, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hcu, huv, mul_zero, sub_zero]
        dsimp only [c₀]; field_simp [hn_ne]; ring
      have hr_v : ∑ k : Fin n, r k * sinVec n k = 0 := by
        have h1 : ∑ k : Fin n, r k * sinVec n k =
            (∑ k : Fin n, sinVec n (Q k) * sinVec n k) -
            c₀ * (∑ k : Fin n, cosVec n k * sinVec n k) -
            d * (∑ k : Fin n, (sinVec n k) ^ 2) := by
          simp only [r, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hcv, huv, mul_zero, sub_zero]
        dsimp only [d]; field_simp [hn_ne]; ring
      have hr_mem : r ∈ fourierKernel n := (mem_fourierKernel_iff r).mpr ⟨hr_u, hr_v⟩
      have hr_vQ : ∑ k : Fin n, r k * sinVec n (Q k) = 0 := (horth_Q r hr_mem).2
      have hr_sq : ∑ k : Fin n, (r k) ^ 2 = 0 := by
        have h1 : ∑ k : Fin n, (r k) ^ 2 =
            (∑ k : Fin n, r k * sinVec n (Q k)) -
            c₀ * (∑ k : Fin n, r k * cosVec n k) -
            d * (∑ k : Fin n, r k * sinVec n k) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [r]; ring
        rw [h1, hr_vQ, hr_u, hr_v]; ring
      intro k
      have hk0 : (r k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (r i)).mp hr_sq k (Finset.mem_univ k)
      have hrk : r k = 0 := sq_eq_zero_iff.mp hk0
      dsimp only [r] at hrk; linarith
    -- The `2 × 2` matrix `[[a, b], [c₀, d]]` is orthogonal
    have hab1 : a ^ 2 + b ^ 2 = 1 := by
      have hsum : ∑ k : Fin n, (cosVec n (Q k)) ^ 2 = (n : ℝ) / 2 := by
        rw [Equiv.sum_comp Q (fun j ↦ (cosVec n j) ^ 2), hcu]
      have hexp : ∑ k : Fin n, (cosVec n (Q k)) ^ 2 =
          a ^ 2 * (∑ k : Fin n, (cosVec n k) ^ 2) +
          2 * a * b * (∑ k : Fin n, cosVec n k * sinVec n k) +
          b ^ 2 * (∑ k : Fin n, (sinVec n k) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [huQ k]; ring
      rw [hcu, hcv, huv, mul_zero, add_zero] at hexp
      have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      nlinarith
    have hcd1 : c₀ ^ 2 + d ^ 2 = 1 := by
      have hsum : ∑ k : Fin n, (sinVec n (Q k)) ^ 2 = (n : ℝ) / 2 := by
        rw [Equiv.sum_comp Q (fun j ↦ (sinVec n j) ^ 2), hcv]
      have hexp : ∑ k : Fin n, (sinVec n (Q k)) ^ 2 =
          c₀ ^ 2 * (∑ k : Fin n, (cosVec n k) ^ 2) +
          2 * c₀ * d * (∑ k : Fin n, cosVec n k * sinVec n k) +
          d ^ 2 * (∑ k : Fin n, (sinVec n k) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hvQ k]; ring
      rw [hcu, hcv, huv, mul_zero, add_zero] at hexp
      have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      nlinarith
    have habcd : a * c₀ + b * d = 0 := by
      have hsum : ∑ k : Fin n, cosVec n (Q k) * sinVec n (Q k) = 0 := by
        rw [Equiv.sum_comp Q (fun j ↦ cosVec n j * sinVec n j), huv]
      have hexp : ∑ k : Fin n, cosVec n (Q k) * sinVec n (Q k) =
          a * c₀ * (∑ k : Fin n, (cosVec n k) ^ 2) +
          (a * d + b * c₀) * (∑ k : Fin n, cosVec n k * sinVec n k) +
          b * d * (∑ k : Fin n, (sinVec n k) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [huQ k, hvQ k]; ring
      rw [hcu, hcv, huv, mul_zero, add_zero] at hexp
      have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      nlinarith
    -- Columns are also orthonormal
    have hcol : a ^ 2 + c₀ ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c₀ * d = 0 := by
      have hdet_sq : (a * d - b * c₀) ^ 2 = 1 := by
        nlinarith [hab1, hcd1, habcd]
      set s : ℝ := a * d - b * c₀
      have hs_sq : s ^ 2 = 1 := hdet_sq
      have hc0_eq : c₀ = -(s * b) := by
        have h1 : c₀ * (a ^ 2 + b ^ 2) = -(s * b) := by dsimp only [s]; linear_combination a * habcd
        rw [hab1, mul_one] at h1; exact h1
      have hd_eq : d = s * a := by
        have h1 : d * (a ^ 2 + b ^ 2) = s * a := by dsimp only [s]; linear_combination b * habcd
        rw [hab1, mul_one] at h1; exact h1
      refine ⟨by rw [hc0_eq]; linear_combination hab1 + b ^ 2 * hs_sq,
        by rw [hd_eq]; linear_combination hab1 + a ^ 2 * hs_sq,
        by rw [hc0_eq, hd_eq]; linear_combination -a * b * hs_sq⟩
    -- Hence `Q` preserves all pairwise cosines and thus cycle adjacency
    have hcos_pres : ∀ i j : Fin n,
        Real.cos (2 * Real.pi * (((Q i).val : ℝ) - ((Q j).val : ℝ)) / (n : ℝ)) =
          Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ)) := by
      intro i j
      have hdot : cosVec n (Q i) * cosVec n (Q j) + sinVec n (Q i) * sinVec n (Q j) =
          cosVec n i * cosVec n j + sinVec n i * sinVec n j := by
        rw [huQ i, huQ j, hvQ i, hvQ j]
        linear_combination (cosVec n i * cosVec n j) * hcol.1 +
          (sinVec n i * sinVec n j) * hcol.2.1 +
          (cosVec n i * sinVec n j + sinVec n i * cosVec n j) * hcol.2.2
      have hLHS : cosVec n (Q i) * cosVec n (Q j) + sinVec n (Q i) * sinVec n (Q j) =
          Real.cos (2 * Real.pi * (((Q i).val : ℝ) - ((Q j).val : ℝ)) / (n : ℝ)) := by
        unfold cosVec sinVec
        rw [← Real.cos_sub]
        congr 1; ring
      have hRHS : cosVec n i * cosVec n j + sinVec n i * sinVec n j =
          Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (n : ℝ)) := by
        unfold cosVec sinVec
        rw [← Real.cos_sub]
        congr 1; ring
      linarith
    have hadj : ∀ (k : ℕ) (hk : k + 1 < n),
        (Q ⟨k + 1, hk⟩).val = ((Q ⟨k, by omega⟩).val + 1) % n ∨
        (Q ⟨k + 1, hk⟩).val = ((Q ⟨k, by omega⟩).val + (n - 1)) % n := by
      intro k hk
      apply cos_eq_cos_adj_imp hn (Q ⟨k + 1, hk⟩) (Q ⟨k, by omega⟩)
      rw [hcos_pres ⟨k + 1, hk⟩ ⟨k, by omega⟩]
      congr 1; push_cast; ring
    -- Two-step induction shows `Q` is either a cyclic shift or a reversal
    have hQ_dihedral : IsDihedralPerm Q := by
      set s : ℕ := (Q ⟨0, hn0⟩).val
      have h1 := hadj 0 (by omega)
      rcases h1 with hstep_pos | hstep_neg
      · -- Cyclic shift by `s`
        have hind : ∀ k : ℕ, (hk : k < n) → (Q ⟨k, hk⟩).val = (k + s) % n := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            match k with
            | 0 => simp [s, Nat.mod_eq_of_lt (Q ⟨0, hn0⟩).isLt]
            | 1 =>
              have : (1 + s) % n = (s + 1) % n := by congr 1; omega
              rw [this]; exact hstep_pos
            | m + 2 =>
              have hm0 := ih m (by omega) (by omega)
              have hm1 := ih (m + 1) (by omega) (by omega)
              rcases hadj (m + 1) hk with hpos | hneg
              · rw [hpos, hm1, Nat.mod_add_mod]; congr 1; omega
              · exfalso
                have heq_val : (Q ⟨m + 2, hk⟩).val = (Q ⟨m, by omega⟩).val := by
                  rw [hneg, hm1, hm0, Nat.mod_add_mod]
                  calc (m + 1 + s + (n - 1)) % n = ((m + s) + n) % n := by congr 1; omega
                    _ = (m + s) % n := Nat.add_mod_right _ _
                have heq : (⟨m + 2, hk⟩ : Fin n) = ⟨m, by omega⟩ := Q.injective (Fin.ext heq_val)
                have := congrArg Fin.val heq
                dsimp at this; omega
        exact ⟨s, Or.inl fun i ↦ hind i.val i.isLt⟩
      · -- Reversal with shift `s + 1`
        have hind : ∀ k : ℕ, (hk : k < n) → (Q ⟨k, hk⟩).val = (s + 1 + (n - 1 - k)) % n := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            match k with
            | 0 =>
              calc (Q ⟨0, hn0⟩).val = s := rfl
                _ = s % n := (Nat.mod_eq_of_lt (Q ⟨0, hn0⟩).isLt).symm
                _ = (s + n) % n := (Nat.add_mod_right s n).symm
                _ = (s + 1 + (n - 1 - 0)) % n := by congr 1; omega
            | 1 =>
              rw [hstep_neg]; congr 1; omega
            | m + 2 =>
              have hm0 := ih m (by omega) (by omega)
              have hm1 := ih (m + 1) (by omega) (by omega)
              rcases hadj (m + 1) hk with hpos | hneg
              · exfalso
                have heq_val : (Q ⟨m + 2, hk⟩).val = (Q ⟨m, by omega⟩).val := by
                  rw [hpos, hm1, hm0, Nat.mod_add_mod]
                  congr 1; omega
                have heq : (⟨m + 2, hk⟩ : Fin n) = ⟨m, by omega⟩ := Q.injective (Fin.ext heq_val)
                have := congrArg Fin.val heq
                dsimp at this; omega
              · rw [hneg, hm1, Nat.mod_add_mod]
                calc (s + 1 + (n - 1 - (m + 1)) + (n - 1)) % n
                    = ((s + 1 + (n - 1 - (m + 2))) + n) % n := by congr 1; omega
                  _ = (s + 1 + (n - 1 - (m + 2))) % n := Nat.add_mod_right _ _
        exact ⟨s + 1, Or.inr fun i ↦ hind i.val i.isLt⟩
    have hP_eq : P = Q⁻¹ := (inv_inv P).symm
    rw [hP_eq]
    exact isDihedralPerm_inv hQ_dihedral
  · intro hP c hc
    exact isDihedralPerm_preserves_fourierKernel hn0 hP hc

end TruthMines.Results.CyclicShiftRearrangement
