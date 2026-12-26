module

public import Mathlib.Topology.MetricSpace.Basic
public import TruthMines.Results.CyclicShiftRearrangement.DihedralStabilizer

/-!
# Uniform Counterexamples for All Dimensions `n ≥ 6`

This module completes the negative half of the classification for every `n ≥ 6`:

1. **Second-order bilinear form and mode-2/mode-3 separation**:
   For the adjacent transposition `T = Equiv.swap 0 1` and the pure cosine modes
   `c_m(j) = cos(2π m j / n)` (`m = 2, 3`), both `c_2, c_3` lie in the first-harmonic kernel
   `L = {c | ĉ_1 = 0}`, satisfy `d(c_m) = c_m(0) - c_m(1) = 1 - cos(2π m/n) > 0`, and have
   bilinear pairing `B(e_0 - e_1, c_m) = (1/n) cot²(π m/n) d(c_m)` uniformly for all `n ≥ 6`
   (including `n = 6`, where `cot(3π/6) = 0`). Since `cot²(2π/n) > cot²(3π/n)`, there exists
   `c₀ ∈ L` with `Q(c₀ ∘ T) < Q(c₀)`.

2. **Finite subspace avoidance**:
   Using the exact dihedral stabilizer theorem (`preserves_fourierKernel_iff_isDihedral`), finite
   list induction perturbs `c₀` inside `L` to a direction `c ∈ L` satisfying simultaneously
   `Q(c ∘ T) < Q(c)` and `ĉ(c ∘ P)_1 ≠ 0` for every non-dihedral permutation `P ∉ D_n`.

3. **Open neighborhood of counterexamples & pairwise distinct positive rationals**:
   Combining Equations (1) and (2) (`shiftSupport_pi_div_n_ge/le`, `shiftSupport_zero_ge/le`) with
   Lipschitz stability (`abs_shiftSupport_sub_le`), for every `n ≥ 6` and every `r > 0`, there is a
   nonempty open set `B` of positive weight vectors inside `{v | ∀ i, |v i - 1| < r}` such that
   no `v ∈ B` admits a least rearrangement, and `B` contains a pairwise distinct positive rational
   weight vector `q : Fin n → ℚ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Results.CyclicShiftRearrangement

/-! ### Bilinear form associated with `secondOrderQuad` -/

/-- Symmetric real bilinear form associated with `secondOrderQuad`:
`B(x, y) = (1/n²) ∑_{m=1}^{n-1} cot²(π m / n) Re(ĉ(x)_m * conj(ĉ(y)_m))`. -/
noncomputable def secondOrderBilin (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ m : Fin n, if m.val = 0 then 0 else
      (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 *
        (fourierCoeff n x (m.val : ℤ) * star (fourierCoeff n y (m.val : ℤ))).re

lemma fourierCoeff_add (n : ℕ) (x y : Fin n → ℝ) (k : ℤ) :
    fourierCoeff n (x + y) k = fourierCoeff n x k + fourierCoeff n y k := by
  unfold fourierCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul]

lemma fourierCoeff_sub (n : ℕ) (x y : Fin n → ℝ) (k : ℤ) :
    fourierCoeff n (x - y) k = fourierCoeff n x k - fourierCoeff n y k := by
  unfold fourierCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul]

lemma fourierCoeff_smul (n : ℕ) (a : ℝ) (x : Fin n → ℝ) (k : ℤ) :
    fourierCoeff n (a • x) k = (a : ℂ) * fourierCoeff n x k := by
  unfold fourierCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

lemma secondOrderQuad_add_smul (n : ℕ) (x y : Fin n → ℝ) (t : ℝ) :
    secondOrderQuad n (x + t • y) =
      secondOrderQuad n x + 2 * t * secondOrderBilin n x y + t ^ 2 * secondOrderQuad n y := by
  unfold secondOrderQuad secondOrderBilin
  have hterm : ∀ m : Fin n,
      (if m.val = 0 then (0 : ℝ) else
        (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 * ‖fourierCoeff n (x + t • y) (m.val : ℤ)‖ ^ 2) =
      (if m.val = 0 then 0 else
        (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 * ‖fourierCoeff n x (m.val : ℤ)‖ ^ 2) +
      2 * t * (if m.val = 0 then 0 else
        (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 *
          (fourierCoeff n x (m.val : ℤ) * star (fourierCoeff n y (m.val : ℤ))).re) +
      t ^ 2 * (if m.val = 0 then 0 else
        (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 * ‖fourierCoeff n y (m.val : ℤ)‖ ^ 2) := by
    intro m
    by_cases hm : m.val = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, fourierCoeff_add, fourierCoeff_smul]
      set zx : ℂ := fourierCoeff n x (m.val : ℤ)
      set zy : ℂ := fourierCoeff n y (m.val : ℤ)
      have hnorm : ‖zx + (t : ℂ) * zy‖ ^ 2 =
          ‖zx‖ ^ 2 + 2 * t * (zx * star zy).re + t ^ 2 * ‖zy‖ ^ 2 := by
        have h1 : ‖zx + (t : ℂ) * zy‖ ^ 2 =
            ((zx + (t : ℂ) * zy) * star (zx + (t : ℂ) * zy)).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [h1, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        have hexp : (zx + (t : ℂ) * zy) * (star zx + star zy * (t : ℂ)) =
            zx * star zx + (t : ℂ) * (zx * star zy + star (zx * star zy)) +
            ((t ^ 2 : ℝ) : ℂ) * (zy * star zy) := by
          rw [star_mul, star_star]; push_cast; ring
        rw [hexp, Complex.add_re, Complex.add_re]
        have hzx : (zx * star zx).re = ‖zx‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hzy : (((t ^ 2 : ℝ) : ℂ) * (zy * star zy)).re = t ^ 2 * ‖zy‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have hcross : ((t : ℂ) * (zx * star zy + star (zx * star zy))).re =
            2 * t * (zx * star zy).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.add_re, Complex.star_def, Complex.conj_re]
          ring
        rw [hzx, hzy, hcross]
      rw [hnorm]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma secondOrderBilin_add_right (n : ℕ) (x y₁ y₂ : Fin n → ℝ) :
    secondOrderBilin n x (y₁ + y₂) = secondOrderBilin n x y₁ + secondOrderBilin n x y₂ := by
  unfold secondOrderBilin
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m.val = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, fourierCoeff_add, star_add, mul_add, Complex.add_re]

lemma secondOrderBilin_sub_right (n : ℕ) (x y₁ y₂ : Fin n → ℝ) :
    secondOrderBilin n x (y₁ - y₂) = secondOrderBilin n x y₁ - secondOrderBilin n x y₂ := by
  unfold secondOrderBilin
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m.val = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, fourierCoeff_sub, star_sub, mul_sub, Complex.sub_re]

lemma secondOrderBilin_smul_right (n : ℕ) (x y : Fin n → ℝ) (a : ℝ) :
    secondOrderBilin n x (a • y) = a * secondOrderBilin n x y := by
  unfold secondOrderBilin
  have h1 : a * (1 / (n : ℝ) ^ 2 * ∑ m : Fin n,
      if m.val = 0 then 0 else (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 *
        (fourierCoeff n x (m.val : ℤ) * star (fourierCoeff n y (m.val : ℤ))).re) =
      1 / (n : ℝ) ^ 2 * ∑ m : Fin n,
      a * (if m.val = 0 then 0 else (Real.cot (Real.pi * (m.val : ℝ) / (n : ℝ))) ^ 2 *
        (fourierCoeff n x (m.val : ℤ) * star (fourierCoeff n y (m.val : ℤ))).re) := by
    rw [← Finset.mul_sum]; ring
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m.val = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, fourierCoeff_smul, star_mul]
    have hstar_a : star (a : ℂ) = (a : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [hstar_a]
    have hre : (fourierCoeff n x (m.val : ℤ) * (star (fourierCoeff n y (m.val : ℤ)) * (a : ℂ))).re =
        a * (fourierCoeff n x (m.val : ℤ) * star (fourierCoeff n y (m.val : ℤ))).re := by
      have : fourierCoeff n x (m.val : ℤ) * (star (fourierCoeff n y (m.val : ℤ)) * (a : ℂ)) =
          (a : ℂ) * (fourierCoeff n x (m.val : ℤ) * star (fourierCoeff n y (m.val : ℤ))) := by ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre]; ring

/-! ### Pure cosine modes `cosMode n m` and adjacent transposition `T = (0, 1)` -/

/-- Pure cosine mode `c_m(j) = cos(2π m j / n)`. -/
noncomputable def cosMode (n m : ℕ) (j : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ))

/-- Adjacent-transposition difference vector `h = e_0 - e_1` on `Fin n`. -/
def adjDiffVec (n : ℕ) (j : Fin n) : ℝ :=
  if j.val = 0 then 1 else if j.val = 1 then -1 else 0

/-- Adjacent transposition `T = (0, 1)` on `Fin n` (for `n ≥ 2`). -/
def adjSwap {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

lemma comp_adjSwap_eq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    x ∘ adjSwap hn = x + (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) • adjDiffVec n := by
  ext j
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, adjSwap, adjDiffVec]
  by_cases hj0 : j.val = 0
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj]; simp
  · by_cases hj1 : j.val = 1
    · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj]; simp
    · have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
      have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      simp [hj0, hj1]

lemma fourierCoeff_adjDiffVec {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    fourierCoeff n (adjDiffVec n) k = 1 - (zeta n) ^ (-k) := by
  unfold fourierCoeff adjDiffVec
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)))]
  · rw [Finset.sum_pair hne]; simp [sub_eq_add_neg]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hj1 : j.val ≠ 1 := fun h ↦
      hj (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
    simp [hj0, hj1]

lemma fourierCoeff_cosMode {n : ℕ} (hn : 0 < n) (m : ℕ) (k : ℤ) :
    fourierCoeff n (cosMode n m) k =
      (2 : ℂ)⁻¹ *
        ((if (n : ℤ) ∣ ((m : ℤ) - k) then (n : ℂ) else 0) +
         (if (n : ℤ) ∣ (-(m : ℤ) - k) then (n : ℂ) else 0)) := by
  unfold fourierCoeff cosMode
  have hterm : ∀ j : Fin n,
      (Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ)) : ℂ) *
        (zeta n) ^ (-(k * (j.val : ℤ))) =
      (2 : ℂ)⁻¹ *
        ((zeta n) ^ (((m : ℤ) - k) * (j.val : ℤ)) +
         (zeta n) ^ ((-(m : ℤ) - k) * (j.val : ℤ))) := by
    intro j
    have hcos : (Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ)) : ℂ) =
        (2 : ℂ)⁻¹ * ((zeta n) ^ ((m : ℤ) * (j.val : ℤ)) + (zeta n) ^ (-(m : ℤ) * (j.val : ℤ))) := by
      rw [zeta_zpow, zeta_zpow]
      have ha1 : ((((m : ℤ) * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
          2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ) := by push_cast; ring
      have ha2 : (((-(m : ℤ) * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
          -(2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ)) := by push_cast; ring
      rw [ha1, ha2]
      have ha2C : ((-(2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
          -(((2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [ha2C, exp_ofReal_mul_I_add_neg]
      push_cast; ring
    rw [hcos, mul_assoc, add_mul, ← zpow_add₀ (zeta_ne_zero n), ← zpow_add₀ (zeta_ne_zero n)]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_zeta_zpow_fin hn, sum_zeta_zpow_fin hn]

lemma cosMode_mem_fourierKernel {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m + 2 ≤ n) :
    cosMode n m ∈ fourierKernel n := by
  have hn0 : 0 < n := by omega
  change fourierCoeff n (cosMode n m) 1 = 0
  rw [fourierCoeff_cosMode hn0 m 1]
  have h1 : ¬ ((n : ℤ) ∣ ((m : ℤ) - 1)) := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
    rcases lt_or_gt_of_ne hq_ne with hneg | hpos <;> nlinarith
  have h2 : ¬ ((n : ℤ) ∣ (-(m : ℤ) - 1)) := by
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
    rcases lt_or_gt_of_ne hq_ne with hneg | hpos <;> nlinarith
  simp [h1, h2]

lemma secondOrderBilin_adjDiffVec_cosMode {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    secondOrderBilin n (adjDiffVec n) (cosMode n m) =
      (1 / (n : ℝ)) * (Real.cot (Real.pi * (m : ℝ) / (n : ℝ))) ^ 2 *
        (1 - Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold secondOrderBilin
  -- Split each Fourier coefficient of `cosMode n m` into the `k = m` and `k = n - m` deltas
  have hterm : ∀ k : Fin n,
      (if k.val = 0 then (0 : ℝ) else
        (Real.cot (Real.pi * (k.val : ℝ) / (n : ℝ))) ^ 2 *
          (fourierCoeff n (adjDiffVec n) (k.val : ℤ) * star (fourierCoeff n (cosMode n m) (k.val : ℤ))).re) =
      (if k = ⟨m, hmn⟩ then
        ((n : ℝ) / 2) * (Real.cot (Real.pi * (m : ℝ) / (n : ℝ))) ^ 2 *
          (1 - Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ))) else 0) +
      (if k = ⟨n - m, by omega⟩ then
        ((n : ℝ) / 2) * (Real.cot (Real.pi * ((n - m : ℕ) : ℝ) / (n : ℝ))) ^ 2 *
          (1 - Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) / (n : ℝ))) else 0) := by
    intro k
    have hk_re : (1 - (zeta n) ^ (-(k.val : ℤ))).re = 1 - Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
      rw [zeta_zpow]
      have ha : (((-(k.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi / (n : ℝ))) =
          -(2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by push_cast; ring
      rw [ha]
      have haC : ((-(2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I =
          -(((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [haC, exp_neg_ofReal_mul_I]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
      ring
    by_cases hk0 : k.val = 0
    · have hne1 : k ≠ ⟨m, hmn⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : k ≠ ⟨n - m, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [hk0, hne1, hne2]
    · simp only [hk0, ↓reduceIte, fourierCoeff_adjDiffVec hn2, fourierCoeff_cosMode hn0]
      have hdvd1 : (n : ℤ) ∣ ((m : ℤ) - (k.val : ℤ)) ↔ k = ⟨m, hmn⟩ := by
        constructor
        · rintro ⟨q, hq⟩
          have hklt := k.isLt
          have hq0 : q = 0 := by nlinarith
          subst hq0; exact Fin.ext (by dsimp; omega)
        · rintro rfl; simp
      have hdvd2 : (n : ℤ) ∣ (-(m : ℤ) - (k.val : ℤ)) ↔ k = ⟨n - m, by omega⟩ := by
        constructor
        · rintro ⟨q, hq⟩
          have hklt := k.isLt
          have hq1 : q = -1 := by nlinarith
          subst hq1; exact Fin.ext (by dsimp; omega)
        · rintro rfl
          refine ⟨-1, ?_⟩; dsimp; omega
      simp only [hdvd1, hdvd2]
      have hstar_half : star ((2 : ℂ)⁻¹) = ((2 : ℝ)⁻¹ : ℂ) := by simp
      have hstar_ite : ∀ (p : Prop) [Decidable p],
          star (if p then (n : ℂ) else 0) = if p then (n : ℂ) else 0 := by
        intro p _; split_ifs <;> simp
      rw [star_mul, star_add, hstar_half, hstar_ite, hstar_ite]
      have hmul : (1 - (zeta n) ^ (-(k.val : ℤ))) *
          (((if k = ⟨m, hmn⟩ then (n : ℂ) else 0) + (if k = ⟨n - m, by omega⟩ then (n : ℂ) else 0)) *
            ((2 : ℝ)⁻¹ : ℂ)) =
          ((if k = ⟨m, hmn⟩ then ((n : ℝ) / 2 : ℂ) else 0) +
           (if k = ⟨n - m, by omega⟩ then ((n : ℝ) / 2 : ℂ) else 0)) *
            (1 - (zeta n) ^ (-(k.val : ℤ))) := by
        split_ifs <;> push_cast <;> ring
      rw [hmul, add_mul, Complex.add_re]
      have hre_ite : ∀ (p : Prop) [Decidable p],
          ((if p then ((n : ℝ) / 2 : ℂ) else 0) * (1 - (zeta n) ^ (-(k.val : ℤ)))).re =
          if p then ((n : ℝ) / 2) * (1 - Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) else 0 := by
        intro p _
        split_ifs
        · rw [show ((n : ℝ) / 2 : ℂ) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.re_ofReal_mul, hk_re]
        · simp
      rw [hre_ite, hre_ite]
      by_cases hkm : k = ⟨m, hmn⟩ <;> by_cases hknm : k = ⟨n - m, by omega⟩
      · subst hkm
        have hmn_eq : m = n - m := congrArg Fin.val hknm
        simp only [hknm, ↓reduceIte]
        rw [← hmn_eq]; ring
      · subst hkm; simp only [hknm, ↓reduceIte]; ring
      · subst hknm; simp only [hkm, ↓reduceIte]; ring
      · simp [hkm, hknm]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  -- Symmetry `cot²(π(n-m)/n) = cot²(π m/n)` and `cos(2π(n-m)/n) = cos(2π m/n)`
  have hcot_sym : (Real.cot (Real.pi * ((n - m : ℕ) : ℝ) / (n : ℝ))) ^ 2 =
      (Real.cot (Real.pi * (m : ℝ) / (n : ℝ))) ^ 2 := by
    have harg : Real.pi * ((n - m : ℕ) : ℝ) / (n : ℝ) = Real.pi - Real.pi * (m : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hmn)]; field_simp [hn_ne]
    rw [harg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  have hcos_sym : Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) := by
    have harg : 2 * Real.pi * ((n - m : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (m : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hmn)]; field_simp [hn_ne]
    rw [harg, Real.cos_two_pi_sub]
  rw [hcot_sym, hcos_sym]
  field_simp [hn_ne]; ring

private lemma cot_sq_three_lt_cot_sq_two {n : ℕ} (hn : 6 ≤ n) :
    (Real.cot (Real.pi * 3 / (n : ℝ))) ^ 2 < (Real.cot (Real.pi * 2 / (n : ℝ))) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set α : ℝ := Real.pi * 2 / (n : ℝ)
  set β : ℝ := Real.pi * 3 / (n : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_lt_β : α < β := by
    dsimp only [α, β]
    rw [div_lt_div_iff_of_pos_right hn_pos]; nlinarith [Real.pi_pos]
  have hβ_le : β ≤ Real.pi / 2 := by
    dsimp only [β]
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin α < Real.sin β :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], le_trans (le_of_lt hα_lt_β) hβ_le⟩
      ⟨by linarith [Real.pi_pos], hβ_le⟩ hα_lt_β
  have hsin_β_pos : 0 < Real.sin β := lt_trans hsin_α_pos hsin_lt
  have hcos_β_nn : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ_le⟩
  have hcos_lt : Real.cos β < Real.cos α :=
    Real.strictAntiOn_cos ⟨le_of_lt hα_pos, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ hα_lt_β
  have hcot_nn : 0 ≤ Real.cot β := by
    rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos_β_nn (le_of_lt hsin_β_pos)
  have hcot_lt : Real.cot β < Real.cot α := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsin_β_pos hsin_α_pos]
    nlinarith
  nlinarith

/-- Existence of a direction `c₀ ∈ L` strictly decreasing `secondOrderQuad` under `T = (0, 1)`. -/
lemma exists_dir_in_kernel_quad_strict_decrease {n : ℕ} (hn : 6 ≤ n) :
    ∃ c₀ ∈ fourierKernel n, secondOrderQuad n (c₀ ∘ adjSwap (by omega : 2 ≤ n)) < secondOrderQuad n c₀ := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let c2 : Fin n → ℝ := cosMode n 2
  let c3 : Fin n → ℝ := cosMode n 3
  have hc2_mem : c2 ∈ fourierKernel n := cosMode_mem_fourierKernel (by omega) (by omega)
  have hc3_mem : c3 ∈ fourierKernel n := cosMode_mem_fourierKernel (by omega) (by omega)
  set d2 : ℝ := 1 - Real.cos (2 * Real.pi * 2 / (n : ℝ))
  set d3 : ℝ := 1 - Real.cos (2 * Real.pi * 3 / (n : ℝ))
  have hd2_pos : 0 < d2 := by
    dsimp only [d2]
    have harg : 2 * Real.pi * 2 / (n : ℝ) = 2 * (Real.pi * 2 / (n : ℝ)) := by ring
    rw [harg, Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * 2 / (n : ℝ))
    have hsin : 0 < Real.sin (Real.pi * 2 / (n : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ hn_pos]
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    nlinarith [sq_pos_of_pos hsin]
  have hd3_pos : 0 < d3 := by
    dsimp only [d3]
    have harg : 2 * Real.pi * 3 / (n : ℝ) = 2 * (Real.pi * 3 / (n : ℝ)) := by ring
    rw [harg, Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * 3 / (n : ℝ))
    have hsin : 0 < Real.sin (Real.pi * 3 / (n : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ hn_pos]
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    nlinarith [sq_pos_of_pos hsin]
  let u₀ : Fin n → ℝ := d2⁻¹ • c2 - d3⁻¹ • c3
  let v₀ : Fin n → ℝ := d3⁻¹ • c3
  have hu₀_mem : u₀ ∈ fourierKernel n := by
    change fourierCoeff n (d2⁻¹ • c2 - d3⁻¹ • c3) 1 = 0
    rw [fourierCoeff_sub, fourierCoeff_smul, fourierCoeff_smul, hc2_mem, hc3_mem]
    simp
  have hv₀_mem : v₀ ∈ fourierKernel n := by
    change fourierCoeff n (d3⁻¹ • c3) 1 = 0
    rw [fourierCoeff_smul, hc3_mem]; simp
  have hc2_diff : c2 ⟨0, hn0⟩ - c2 ⟨1, by omega⟩ = d2 := by
    simp [c2, cosMode, d2]
  have hc3_diff : c3 ⟨0, hn0⟩ - c3 ⟨1, by omega⟩ = d3 := by
    simp [c3, cosMode, d3]
  have hu₀_diff : u₀ ⟨0, hn0⟩ - u₀ ⟨1, by omega⟩ = 0 := by
    simp only [u₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc d2⁻¹ * c2 ⟨0, hn0⟩ - d3⁻¹ * c3 ⟨0, hn0⟩ - (d2⁻¹ * c2 ⟨1, by omega⟩ - d3⁻¹ * c3 ⟨1, by omega⟩)
        = d2⁻¹ * (c2 ⟨0, hn0⟩ - c2 ⟨1, by omega⟩) - d3⁻¹ * (c3 ⟨0, hn0⟩ - c3 ⟨1, by omega⟩) := by ring
      _ = d2⁻¹ * d2 - d3⁻¹ * d3 := by rw [hc2_diff, hc3_diff]
      _ = 0 := by rw [inv_mul_cancel₀ (ne_of_gt hd2_pos), inv_mul_cancel₀ (ne_of_gt hd3_pos), sub_self]
  have hv₀_diff : v₀ ⟨0, hn0⟩ - v₀ ⟨1, by omega⟩ = 1 := by
    simp only [v₀, Pi.smul_apply, smul_eq_mul]
    calc d3⁻¹ * c3 ⟨0, hn0⟩ - d3⁻¹ * c3 ⟨1, by omega⟩
        = d3⁻¹ * (c3 ⟨0, hn0⟩ - c3 ⟨1, by omega⟩) := by ring
      _ = d3⁻¹ * d3 := by rw [hc3_diff]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hd3_pos)
  have hB_u₀ : 0 < secondOrderBilin n (adjDiffVec n) u₀ := by
    dsimp only [u₀]
    rw [secondOrderBilin_sub_right, secondOrderBilin_smul_right, secondOrderBilin_smul_right,
      secondOrderBilin_adjDiffVec_cosMode (by omega) (by omega),
      secondOrderBilin_adjDiffVec_cosMode (by omega) (by omega)]
    have h2 : d2⁻¹ * (1 / (n : ℝ) * (Real.cot (Real.pi * (2 : ℕ) / (n : ℝ))) ^ 2 *
        (1 - Real.cos (2 * Real.pi * (2 : ℕ) / (n : ℝ)))) =
        (1 / (n : ℝ)) * (Real.cot (Real.pi * 2 / (n : ℝ))) ^ 2 := by
      have : 1 - Real.cos (2 * Real.pi * (2 : ℕ) / (n : ℝ)) = d2 := by push_cast; rfl
      rw [this]; field_simp [ne_of_gt hd2_pos, ne_of_gt hn_pos]; push_cast; ring
    have h3 : d3⁻¹ * (1 / (n : ℝ) * (Real.cot (Real.pi * (3 : ℕ) / (n : ℝ))) ^ 2 *
        (1 - Real.cos (2 * Real.pi * (3 : ℕ) / (n : ℝ)))) =
        (1 / (n : ℝ)) * (Real.cot (Real.pi * 3 / (n : ℝ))) ^ 2 := by
      have : 1 - Real.cos (2 * Real.pi * (3 : ℕ) / (n : ℝ)) = d3 := by push_cast; rfl
      rw [this]; field_simp [ne_of_gt hd3_pos, ne_of_gt hn_pos]; push_cast; ring
    rw [h2, h3]
    have hcot := cot_sq_three_lt_cot_sq_two hn
    have hinv : 0 < 1 / (n : ℝ) := by positivity
    nlinarith
  set A : ℝ := 2 * secondOrderBilin n (adjDiffVec n) u₀
  have hA : 0 < A := by linarith
  set B : ℝ := |secondOrderQuad n (adjDiffVec n) - 2 * secondOrderBilin n (adjDiffVec n) v₀| + 1
  have hB : 0 < B := by positivity
  let t : ℝ := A / (2 * B)
  have ht_pos : 0 < t := by positivity
  let c₀ : Fin n → ℝ := u₀ + t • v₀
  have hc₀_mem : c₀ ∈ fourierKernel n := by
    change fourierCoeff n (u₀ + t • v₀) 1 = 0
    rw [fourierCoeff_add, fourierCoeff_smul, hu₀_mem, hv₀_mem]; simp
  refine ⟨c₀, hc₀_mem, ?_⟩
  have hdiff_c0 : c₀ ⟨1, by omega⟩ - c₀ ⟨0, hn0⟩ = -t := by
    simp only [c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hu₀_diff - t * hv₀_diff
  rw [comp_adjSwap_eq (by omega : 2 ≤ n) c₀, hdiff_c0, secondOrderQuad_add_smul]
  have hB_sym : secondOrderBilin n c₀ (adjDiffVec n) = secondOrderBilin n (adjDiffVec n) c₀ := by
    unfold secondOrderBilin
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hconj : (fourierCoeff n c₀ (m.val : ℤ) * star (fourierCoeff n (adjDiffVec n) (m.val : ℤ))).re =
          (fourierCoeff n (adjDiffVec n) (m.val : ℤ) * star (fourierCoeff n c₀ (m.val : ℤ))).re := by
        have hst : star (fourierCoeff n c₀ (m.val : ℤ) * star (fourierCoeff n (adjDiffVec n) (m.val : ℤ))) =
            fourierCoeff n (adjDiffVec n) (m.val : ℤ) * star (fourierCoeff n c₀ (m.val : ℤ)) := by
          rw [star_mul, star_star]
        rw [← hst, Complex.star_def, Complex.conj_re]
      rw [hconj]
  rw [hB_sym]
  have hB_c0 : secondOrderBilin n (adjDiffVec n) c₀ =
      secondOrderBilin n (adjDiffVec n) u₀ + t * secondOrderBilin n (adjDiffVec n) v₀ := by
    dsimp only [c₀]
    rw [secondOrderBilin_add_right, secondOrderBilin_smul_right]
  rw [hB_c0]
  have hquad_le : secondOrderQuad n (adjDiffVec n) - 2 * secondOrderBilin n (adjDiffVec n) v₀ ≤ B := by
    dsimp only [B]; linarith [le_abs_self (secondOrderQuad n (adjDiffVec n) - 2 * secondOrderBilin n (adjDiffVec n) v₀)]
  have hBt : B * t = A / 2 := by dsimp only [t]; field_simp [ne_of_gt hB]
  nlinarith

/-! ### Finite subspace avoidance inside `L = fourierKernel n` -/

/-- Existence of a direction `c ∈ L` that simultaneously decreases `secondOrderQuad` under
`T = (0, 1)` and has nonzero first Fourier coefficient `ĉ(c ∘ P)_1 ≠ 0` for every non-dihedral
permutation `P ∉ D_n`. -/
lemma exists_generic_counterexample_direction {n : ℕ} (hn : 6 ≤ n) :
    ∃ c ∈ fourierKernel n,
      secondOrderQuad n (c ∘ adjSwap (by omega : 2 ≤ n)) < secondOrderQuad n c ∧
      ∀ P : Equiv.Perm (Fin n), ¬ IsDihedralPerm P → fourierCoeff n (c ∘ P) 1 ≠ 0 := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let T : Equiv.Perm (Fin n) := adjSwap hn2
  -- Prove by induction on any list of non-dihedral permutations
  have hind : ∀ L : List (Equiv.Perm (Fin n)), (∀ P ∈ L, ¬ IsDihedralPerm P) →
      ∃ c ∈ fourierKernel n,
        secondOrderQuad n (c ∘ T) < secondOrderQuad n c ∧
        ∀ P ∈ L, fourierCoeff n (c ∘ P) 1 ≠ 0 := by
    intro L
    induction L with
    | nil =>
      intro _
      obtain ⟨c₀, hc₀, hq₀⟩ := exists_dir_in_kernel_quad_strict_decrease hn
      exact ⟨c₀, hc₀, hq₀, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons P L' ih =>
      intro hL
      have hP_nd : ¬ IsDihedralPerm P := hL P (List.mem_cons_self ..)
      have hL'_nd : ∀ P' ∈ L', ¬ IsDihedralPerm P' := fun P' h' ↦ hL P' (List.mem_cons_of_mem P h')
      obtain ⟨c, hc_mem, hq_lt, hL'_ne⟩ := ih hL'_nd
      by_cases hP_ne : fourierCoeff n (c ∘ P) 1 ≠ 0
      · refine ⟨c, hc_mem, hq_lt, ?_⟩
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hP_ne
        · exact hL'_ne Q hQ'
      · push Not at hP_ne
        -- Since `P ∉ D_n`, `preserves_fourierKernel_iff_isDihedral` gives `v ∈ L` with `ĉ(v ∘ P)_1 ≠ 0`
        have hex_v : ∃ v ∈ fourierKernel n, fourierCoeff n (v ∘ P) 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hP_nd ((preserves_fourierKernel_iff_isDihedral hn3 P).mp hall)
        obtain ⟨v, hv_mem, hvP_ne⟩ := hex_v
        -- Pick `δ > 0` small enough to preserve `Q(c_δ ∘ T) < Q(c_δ)` and `ĉ(c_δ ∘ P')_1 ≠ 0` for `P' ∈ L'`
        have hex_delta_list : ∀ M : List (Equiv.Perm (Fin n)),
            (∀ P' ∈ M, fourierCoeff n (c ∘ P') 1 ≠ 0) →
            ∃ δ > 0, ∀ P' ∈ M, ∀ t : ℝ, 0 < t → t ≤ δ →
              fourierCoeff n ((c + t • v) ∘ P') 1 ≠ 0 := by
          intro M
          induction M with
          | nil => intro _; exact ⟨1, by norm_num, fun _ h ↦ (List.not_mem_nil h).elim⟩
          | cons Q M' ihM =>
            intro hM
            have hQ_ne : fourierCoeff n (c ∘ Q) 1 ≠ 0 := hM Q (List.mem_cons_self ..)
            obtain ⟨δ₁, hδ₁_pos, hM'⟩ := ihM (fun P' h' ↦ hM P' (List.mem_cons_of_mem Q h'))
            let δ₂ : ℝ := ‖fourierCoeff n (c ∘ Q) 1‖ / (2 * (‖fourierCoeff n (v ∘ Q) 1‖ + 1))
            have hδ₂_pos : 0 < δ₂ := by
              have hnum : 0 < ‖fourierCoeff n (c ∘ Q) 1‖ := norm_pos_iff.mpr hQ_ne
              have hden : 0 < 2 * (‖fourierCoeff n (v ∘ Q) 1‖ + 1) := by positivity
              exact div_pos hnum hden
            refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
            intro P' hP' t ht_pos ht_le
            rcases List.mem_cons.mp hP' with hEq | hP''
            · rw [hEq]
              intro h0
              have hcomp : (c + t • v) ∘ Q = c ∘ Q + t • (v ∘ Q) := by ext j; simp
              rw [hcomp, fourierCoeff_add, fourierCoeff_smul] at h0
              have hnorm_eq : fourierCoeff n (c ∘ Q) 1 = -((t : ℂ) * fourierCoeff n (v ∘ Q) 1) :=
                eq_neg_of_add_eq_zero_left h0
              have hn_eq : ‖fourierCoeff n (c ∘ Q) 1‖ = t * ‖fourierCoeff n (v ∘ Q) 1‖ := by
                rw [hnorm_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
              have ht_le2 : t ≤ δ₂ := le_trans ht_le (min_le_right _ _)
              have hden_pos : 0 < 2 * (‖fourierCoeff n (v ∘ Q) 1‖ + 1) := by positivity
              have hmul_le : t * (2 * (‖fourierCoeff n (v ∘ Q) 1‖ + 1)) ≤ ‖fourierCoeff n (c ∘ Q) 1‖ := by
                have := mul_le_mul_of_nonneg_right ht_le2 (le_of_lt hden_pos)
                dsimp only [δ₂] at this
                field_simp [ne_of_gt hden_pos] at this
                linarith
              nlinarith [norm_nonneg (fourierCoeff n (v ∘ Q) 1)]
            · exact hM' P' hP'' t ht_pos (le_trans ht_le (min_le_left _ _))
        obtain ⟨δ_L, hδ_L_pos, hδ_L⟩ := hex_delta_list L' hL'_ne
        -- Quadratic perturbation of `Q((c + t • v) ∘ T) - Q(c + t • v)`
        set gap : ℝ := secondOrderQuad n c - secondOrderQuad n (c ∘ T)
        have hgap : 0 < gap := sub_pos.mpr hq_lt
        set B1 : ℝ := |2 * secondOrderBilin n (c ∘ T) (v ∘ T) - 2 * secondOrderBilin n c v| + 1
        set B2 : ℝ := |secondOrderQuad n (v ∘ T) - secondOrderQuad n v| + 1
        let δ_Q : ℝ := min 1 (gap / (2 * (B1 + B2)))
        have hB1 : 0 < B1 := by positivity
        have hB2 : 0 < B2 := by positivity
        have hδ_Q_pos : 0 < δ_Q := lt_min (by norm_num) (by positivity)
        let δ : ℝ := min δ_L δ_Q
        have hδ_pos : 0 < δ := lt_min hδ_L_pos hδ_Q_pos
        let c' : Fin n → ℝ := c + δ • v
        have hc'_mem : c' ∈ fourierKernel n := by
          change fourierCoeff n (c + δ • v) 1 = 0
          rw [fourierCoeff_add, fourierCoeff_smul, hc_mem, hv_mem]; simp
        refine ⟨c', hc'_mem, ?_, ?_⟩
        · have hcompT : c' ∘ T = c ∘ T + δ • (v ∘ T) := by ext j; simp [c']
          rw [hcompT, secondOrderQuad_add_smul, secondOrderQuad_add_smul]
          have hδ_le1 : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hδ_le2 : δ ≤ gap / (2 * (B1 + B2)) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
          have h1 : 2 * δ * secondOrderBilin n (c ∘ T) (v ∘ T) - 2 * δ * secondOrderBilin n c v ≤ δ * B1 := by
            have := le_abs_self (2 * secondOrderBilin n (c ∘ T) (v ∘ T) - 2 * secondOrderBilin n c v)
            dsimp only [B1]; nlinarith
          have h2 : δ ^ 2 * secondOrderQuad n (v ∘ T) - δ ^ 2 * secondOrderQuad n v ≤ δ * B2 := by
            have := le_abs_self (secondOrderQuad n (v ∘ T) - secondOrderQuad n v)
            dsimp only [B2]; nlinarith
          have hsum : δ * (B1 + B2) ≤ gap / 2 := by
            have hpos : 0 < 2 * (B1 + B2) := by positivity
            have := mul_le_mul_of_nonneg_right hδ_le2 (le_of_lt hpos)
            field_simp [ne_of_gt hpos] at this
            linarith
          linarith
        · intro Q hQ
          rcases List.mem_cons.mp hQ with hEq | hQ'
          · rw [hEq]
            have hcompP : c' ∘ P = c ∘ P + δ • (v ∘ P) := by ext j; simp [c']
            rw [hcompP, fourierCoeff_add, fourierCoeff_smul, hP_ne, zero_add]
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)) hvP_ne
          · exact hδ_L Q hQ' δ hδ_pos (min_le_left _ _)
  let allND : List (Equiv.Perm (Fin n)) :=
    (Finset.univ.filter (fun P : Equiv.Perm (Fin n) ↦ ¬ IsDihedralPerm P)).toList
  have hallND : ∀ P ∈ allND, ¬ IsDihedralPerm P := by
    intro P hP
    rw [Finset.mem_toList, Finset.mem_filter] at hP
    exact hP.2
  obtain ⟨c, hc_mem, hq_lt, hc_nd⟩ := hind allND hallND
  refine ⟨c, hc_mem, hq_lt, fun P hP ↦ hc_nd P ?_⟩
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨Finset.mem_univ P, hP⟩

/-! ### Open neighborhood of counterexamples around the constant vector `1` -/

/-- For every `n ≥ 6` and every `r > 0`, there is a nonempty open set `B` of positive weight vectors
within `ℓ∞`-distance `r` of the constant vector `1` such that no `v ∈ B` admits a least numerical
range rearrangement. -/
theorem exists_open_counterexample_set {n : ℕ} (hn : 6 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ B : Set (Fin n → ℝ),
      IsOpen B ∧ B.Nonempty ∧
      (∀ v ∈ B, (∀ i, 0 < v i) ∧ (∀ i, |v i - 1| < r)) ∧
      (∀ v ∈ B, ¬ HasLeastRearrangement v) := by
  classical
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let T : Equiv.Perm (Fin n) := adjSwap hn2
  obtain ⟨c, hc_mem, hq_lt, hc_nd⟩ := exists_generic_counterexample_direction hn
  -- Uniform sup-norm bound `M` valid for every permutation `c ∘ P`
  let M : ℝ := (∑ i : Fin n, |c i|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin n, |c i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
    dsimp only [M]; linarith
  have hM_bound : ∀ (P : Equiv.Perm (Fin n)) (i : Fin n), |(c ∘ P) i| ≤ M := fun P i ↦ by
    have hle : |c (P i)| ≤ ∑ j : Fin n, |c j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ (P i))
    dsimp only [M, Function.comp_apply]; linarith
  -- Upper bound at `θ = π / n` for `c` (note `ĉ_1(c) = 0`)
  obtain ⟨ε₁, C₁, hε₁_pos, hC₁_nn, hpi_ub⟩ :=
    shiftSupport_pi_div_n_le hn4 c M (hM_bound 1)
  -- Lower bound at `θ = 0` for `c` and upper bound at `θ = 0` for `c ∘ T`
  obtain ⟨ε₂, C₂, hε₂_pos, hC₂_nn, h0_lb⟩ :=
    shiftSupport_zero_ge hn3 c M (hM_bound 1)
  obtain ⟨ε₃, C₃, hε₃_pos, hC₃_nn, h0_ub⟩ :=
    shiftSupport_zero_le hn3 (c ∘ T) M (hM_bound T)
  -- Positive minimum `α₁` of `‖ĉ(c ∘ P)_1‖` over all non-dihedral `P`
  let ndSet : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun P : Equiv.Perm (Fin n) ↦ ¬ IsDihedralPerm P)
  have hT_nd : ¬ IsDihedralPerm T := by
    intro hT_d
    -- `T` swaps 0 and 1, fixes 2; any dihedral perm fixing 2 either fixes 0 or maps 0 to 4 ≠ 1 (n ≥ 6)
    rcases hT_d with ⟨s, hshift | hrev⟩
    · have h0 := hshift ⟨0, hn0⟩
      have h2 := hshift ⟨2, by omega⟩
      have hT0 : (T ⟨0, hn0⟩).val = 1 := by simp [T, adjSwap]
      have hT2 : (T ⟨2, by omega⟩).val = 2 := by
        have hne0 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, hn0⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [T, adjSwap, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hT0] at h0; rw [hT2] at h2; dsimp at h0 h2
      have hmod : (2 + s) % n = (2 + (s % n)) % n := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < n)]
      have hs1 : s % n = 1 := by simpa using h0.symm
      rw [hmod, hs1, Nat.mod_eq_of_lt (by omega : 2 + 1 < n)] at h2
      omega
    · have h0 := hrev ⟨0, hn0⟩
      have h1 := hrev ⟨1, by omega⟩
      have h2 := hrev ⟨2, by omega⟩
      have hT0 : (T ⟨0, hn0⟩).val = 1 := by simp [T, adjSwap]
      have hT1 : (T ⟨1, by omega⟩).val = 0 := by simp [T, adjSwap]
      have hT2 : (T ⟨2, by omega⟩).val = 2 := by
        have hne0 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, hn0⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [T, adjSwap, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hT0] at h0; rw [hT1] at h1; rw [hT2] at h2; dsimp at h0 h1 h2
      have hstep : ((s + (n - 1 - 2)) + 2) % n = (s + (n - 1 - 0)) % n := by congr 1; omega
      have hstep' : (2 + 2) % n = 1 := by
        calc (2 + 2) % n = ((s + (n - 1 - 2)) % n + 2) % n := by rw [← h2]
          _ = ((s + (n - 1 - 2)) + 2) % n := by rw [Nat.mod_add_mod]
          _ = (s + (n - 1 - 0)) % n := hstep
          _ = 1 := h0.symm
      rw [Nat.mod_eq_of_lt (by omega : 2 + 2 < n)] at hstep'
      omega
  have hnd_ne : ndSet.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_nd⟩⟩
  obtain ⟨P_min, hP_min_mem, hP_min_le⟩ :=
    Finset.exists_min_image ndSet (fun P ↦ ‖fourierCoeff n (c ∘ P) 1‖) hnd_ne
  set m₁ : ℝ := ‖fourierCoeff n (c ∘ P_min) 1‖
  have hm₁_pos : 0 < m₁ := norm_pos_iff.mpr (hc_nd P_min (Finset.mem_filter.mp hP_min_mem).2)
  set α₁ : ℝ := m₁ / (n : ℝ)
  have hα₁_pos : 0 < α₁ := by positivity
  set α₀ : ℝ := (secondOrderQuad n c - secondOrderQuad n (c ∘ T)) / 2
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀, T]; linarith [hq_lt]
  -- Choose a single small `ε > 0` satisfying all perturbation and radius constraints simultaneously
  let ε : ℝ :=
    min (min ε₁ (min ε₂ ε₃))
      (min (min (r / (2 * M)) (1 / (2 * M)))
        (min (α₁ / (C₁ + 1)) (α₀ / (C₂ + C₃ + 1))))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    refine lt_min (lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le3 : ε ≤ ε₃ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_r : ε * M ≤ r / 2 := by
    have h1 : ε ≤ r / (2 * M) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
    field_simp [ne_of_gt hM_pos] at h2
    linarith
  have hε_half : ε * M ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * M) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
    field_simp [ne_of_gt hM_pos] at h2
    linarith
  have hε_C1 : C₁ * ε ≤ α₁ := by
    have h1 : ε ≤ α₁ / (C₁ + 1) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hden : 0 < C₁ + 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
    field_simp [ne_of_gt hden] at h2
    nlinarith
  have hε_C23 : (C₂ + C₃) * ε ≤ α₀ := by
    have h1 : ε ≤ α₀ / (C₂ + C₃ + 1) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hden : 0 < C₂ + C₃ + 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
    field_simp [ne_of_gt hden] at h2
    nlinarith
  let w₀ : Fin n → ℝ := fun j ↦ 1 + ε * c j
  -- Separation margins at `w₀`
  have hgap_pi : ∀ P : Equiv.Perm (Fin n), ¬ IsDihedralPerm P →
      α₁ * ε ≤ shiftSupport (Real.pi / (n : ℝ)) (w₀ ∘ P) - shiftSupport (Real.pi / (n : ℝ)) w₀ := by
    intro P hP
    have hcomp : w₀ ∘ P = fun j ↦ 1 + ε * (c ∘ P) j := rfl
    rw [hcomp]
    have hlb := shiftSupport_pi_div_n_ge hn4 (c ∘ P) ε
    have hub := hpi_ub ε (le_of_lt hε_pos) hε_le1
    have hsum_eq : ∑ j : Fin n, (c ∘ P) j = ∑ j : Fin n, c j := Equiv.sum_comp P c
    have hc1_zero : ‖fourierCoeff n c 1‖ = 0 := by rw [show fourierCoeff n c 1 = 0 from hc_mem, norm_zero]
    have hP_ge : m₁ ≤ ‖fourierCoeff n (c ∘ P) 1‖ :=
      hP_min_le P (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩)
    rw [hsum_eq] at hlb
    rw [hc1_zero, add_zero] at hub
    have h2α : (2 * ε / (n : ℝ)) * m₁ = 2 * (α₁ * ε) := by dsimp only [α₁]; ring
    have hmul_ge : (2 * ε / (n : ℝ)) * m₁ ≤ (2 * ε / (n : ℝ)) * ‖fourierCoeff n (c ∘ P) 1‖ :=
      mul_le_mul_of_nonneg_left hP_ge (by positivity)
    have hC1_sq : C₁ * ε ^ 2 ≤ α₁ * ε := by nlinarith
    linarith
  have hgap_zero :
      α₀ * ε ^ 2 ≤ shiftSupport 0 w₀ - shiftSupport 0 (w₀ ∘ T) := by
    have hcompT : w₀ ∘ T = fun j ↦ 1 + ε * (c ∘ T) j := rfl
    rw [hcompT]
    have hlb := h0_lb ε (le_of_lt hε_pos) hε_le2
    have hub := h0_ub ε (le_of_lt hε_pos) hε_le3
    have hsum_eq : ∑ j : Fin n, (c ∘ T) j = ∑ j : Fin n, c j := Equiv.sum_comp T c
    rw [hsum_eq] at hub
    have hC23_cu : (C₂ + C₃) * ε ^ 3 ≤ α₀ * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hdiffQ : ε ^ 2 * secondOrderQuad n c - ε ^ 2 * secondOrderQuad n (c ∘ T) = 2 * (α₀ * ε ^ 2) := by
      dsimp only [α₀]; ring
    linarith
  -- Choose open ball radius `ρ > 0` around `w₀`
  let ρ : ℝ := min (min (r / 4) (1 / 4)) (min (α₁ * ε / 8) (α₀ * ε ^ 2 / 8))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  let B : Set (Fin n → ℝ) := {v : Fin n → ℝ | ∀ i : Fin n, |v i - w₀ i| < ρ}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · -- `B` is open in the product topology on `Fin n → ℝ`
    have hB_eq : B = ⋂ i : Fin n, (fun v : Fin n → ℝ ↦ v i) ⁻¹' Metric.ball (w₀ i) ρ := by
      ext v
      simp [B, Metric.mem_ball, Real.dist_eq]
    rw [hB_eq]
    exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (continuous_apply i)
  · -- `w₀ ∈ B`
    refine ⟨w₀, fun i ↦ ?_⟩
    simp [hρ_pos]
  · -- Every `v ∈ B` is strictly positive and satisfies `|v i - 1| < r`
    intro v hv
    have hρ_r : ρ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hρ_q : ρ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 : |v i - w₀ i| < ρ := hv i
      have h2 : |w₀ i - 1| ≤ 1 / 2 := by
        have : w₀ i - 1 = ε * c i := by dsimp only [w₀]; ring
        rw [this, abs_mul, abs_of_pos hε_pos]
        have hcM : |c i| ≤ M := hM_bound 1 i
        nlinarith
      rw [abs_lt] at h1
      rw [abs_le] at h2
      linarith
    · have h1 : |v i - w₀ i| < ρ := hv i
      have h2 : |w₀ i - 1| ≤ r / 2 := by
        have : w₀ i - 1 = ε * c i := by dsimp only [w₀]; ring
        rw [this, abs_mul, abs_of_pos hε_pos]
        have hcM : |c i| ≤ M := hM_bound 1 i
        nlinarith
      calc |v i - 1| = |(v i - w₀ i) + (w₀ i - 1)| := by ring_nf
        _ ≤ |v i - w₀ i| + |w₀ i - 1| := abs_add_le _ _
        _ < ρ + r / 2 := by linarith
        _ ≤ r / 4 + r / 2 := by linarith
        _ < r := by linarith
  · -- No `v ∈ B` admits a least numerical range rearrangement
    intro v hv ⟨σ, hσ⟩
    have hσ_sup : ∀ (τ : Equiv.Perm (Fin n)) (θ : ℝ),
        shiftSupport θ (v ∘ σ) ≤ shiftSupport θ (v ∘ τ) := fun τ θ ↦
      (numericalRange_subset_iff_supportMax_le hn0 _ _).mp (hσ τ) θ
    have hlip : ∀ (P : Equiv.Perm (Fin n)) (θ : ℝ),
        |shiftSupport θ (v ∘ P) - shiftSupport θ (w₀ ∘ P)| ≤ 2 * ρ := fun P θ ↦
      abs_shiftSupport_sub_le hn0 θ (v ∘ P) (w₀ ∘ P) ρ (fun i ↦ le_of_lt (hv (P i)))
    have hρ_pi : ρ ≤ α₁ * ε / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ_0 : ρ ≤ α₀ * ε ^ 2 / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    by_cases hσ_d : IsDihedralPerm σ
    · -- Dihedral `σ` is beaten at `θ = 0` by `T`
      have hle := hσ_sup T 0
      rw [shiftSupport_dihedral hn0 0 v hσ_d] at hle
      have hl1 := (abs_le.mp (hlip 1 0)).1
      have hl2 := (abs_le.mp (hlip T 0)).2
      change -(2 * ρ) ≤ shiftSupport 0 v - shiftSupport 0 w₀ at hl1
      linarith [hgap_zero]
    · -- Non-dihedral `σ` is beaten at `θ = π / n` by `1`
      have hle := hσ_sup 1 (Real.pi / (n : ℝ))
      change shiftSupport (Real.pi / (n : ℝ)) (v ∘ σ) ≤ shiftSupport (Real.pi / (n : ℝ)) v at hle
      have hl1 := (abs_le.mp (hlip σ (Real.pi / (n : ℝ)))).1
      have hl2 := (abs_le.mp (hlip 1 (Real.pi / (n : ℝ)))).2
      change shiftSupport (Real.pi / (n : ℝ)) v - shiftSupport (Real.pi / (n : ℝ)) w₀ ≤ 2 * ρ at hl2
      have hg := hgap_pi σ hσ_d
      linarith

/-! ### Pairwise distinct positive rational counterexamples in every neighborhood of `1` -/

private lemma exists_rat_btwn_not_mem_finset :
    ∀ (k : ℕ) (a b : ℝ), a < b → ∀ (S : Finset ℚ), S.card ≤ k →
      ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ q ∉ S := by
  intro k
  induction k with
  | zero =>
    intro a b hab S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    exact ⟨q, haq, hqb, by simp [hS]⟩
  | succ k ih =>
    intro a b hab S hcard
    obtain ⟨q₀, haq₀, hq₀b⟩ := exists_rat_btwn hab
    by_cases hmem : q₀ ∈ S
    · have hcard' : (S.erase q₀).card ≤ k := by
        have := Finset.card_erase_of_mem hmem
        omega
      obtain ⟨q, haq, hqq₀, hnot⟩ := ih a (q₀ : ℝ) haq₀ (S.erase q₀) hcard'
      refine ⟨q, haq, lt_trans hqq₀ hq₀b, ?_⟩
      intro hqS
      have hne : q ≠ q₀ := by
        intro heq; subst heq; linarith
      exact hnot (Finset.mem_erase.mpr ⟨hne, hqS⟩)
    · exact ⟨q₀, haq₀, hq₀b, hmem⟩

/-- Every nonempty open subset `B ⊆ (Fin n → ℝ)` contains an injective rational vector. -/
lemma exists_distinct_rat_mem_of_isOpen_nonempty {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) :
    ∃ q : Fin n → ℚ, Function.Injective q ∧ (fun i ↦ (q i : ℝ)) ∈ B := by
  obtain ⟨w₀, hw₀⟩ := hB_ne
  -- Extract a coordinate-box radius `δ > 0` around `w₀` contained in `B`
  have hball : ∃ δ > 0, ∀ v : Fin n → ℝ, (∀ i, |v i - w₀ i| < δ) → v ∈ B := by
    rw [Metric.isOpen_iff] at hB_open
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hB_open w₀ hw₀
    refine ⟨δ, hδ_pos, fun v hv ↦ hδ_sub ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    rw [Real.dist_eq]
    exact hv i
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hball
  -- Construct pairwise distinct rationals `q i ∈ (w₀ i - δ, w₀ i + δ)` by induction on prefix length
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ q : Fin m → ℚ, Function.Injective q ∧
        ∀ i : Fin m, |(q i : ℝ) - w₀ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩| < δ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨q', hq'_inj, hq'_dist⟩ := ih (by omega)
      let used : Finset ℚ := Finset.univ.image q'
      have hlt : w₀ ⟨m, hm⟩ - δ < w₀ ⟨m, hm⟩ + δ := by linarith
      obtain ⟨q_new, hlo, hhi, hnot_used⟩ :=
        exists_rat_btwn_not_mem_finset used.card (w₀ ⟨m, hm⟩ - δ) (w₀ ⟨m, hm⟩ + δ) hlt used le_rfl
      let q : Fin (m + 1) → ℚ := fun i ↦
        if h : i.val < m then q' ⟨i.val, h⟩ else q_new
      refine ⟨q, ?_, ?_⟩
      · intro i j hij
        dsimp only [q] at hij
        split_ifs at hij with hi hj hj
        · have heq := hq'_inj hij
          exact Fin.ext (congrArg (Fin.val (n := m)) heq)
        · exfalso
          exact hnot_used (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩)
        · exfalso
          exact hnot_used (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩)
        · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
      · intro i
        dsimp only [q]
        split_ifs with hi
        · exact hq'_dist ⟨i.val, hi⟩
        · have hi_eq : (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin n) = ⟨m, hm⟩ :=
            Fin.ext (by dsimp; have := i.isLt; omega)
          rw [hi_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
  obtain ⟨q, hq_inj, hq_dist⟩ := hprefix n le_rfl
  exact ⟨q, hq_inj, hδ_sub _ (fun i ↦ hq_dist i)⟩

/-- For every `n ≥ 6` and every `r > 0`, there exists a pairwise distinct positive rational weight
vector `q : Fin n → ℚ` within `ℓ∞`-distance `r` of `1` whose weighted cyclic shift admits no least
numerical range rearrangement. -/
theorem exists_distinct_positive_rational_counterexample {n : ℕ} (hn : 6 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ q : Fin n → ℚ,
      Function.Injective q ∧
      (∀ i, 0 < q i) ∧
      (∀ i, |(q i : ℝ) - 1| < r) ∧
      ¬ HasLeastRearrangement (fun i ↦ (q i : ℝ)) := by
  obtain ⟨B, hB_open, hB_ne, hB_bounds, hB_no⟩ := exists_open_counterexample_set hn hr
  obtain ⟨q, hq_inj, hq_mem⟩ := exists_distinct_rat_mem_of_isOpen_nonempty hB_open hB_ne
  have hbounds := hB_bounds _ hq_mem
  refine ⟨q, hq_inj, fun i ↦ ?_, hbounds.2, hB_no _ hq_mem⟩
  exact_mod_cast hbounds.1 i

/-- Direct existence of a nonnegative weight counterexample for every `n ≥ 6`. -/
theorem exists_nonneg_counterexample_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ¬ HasLeastRearrangement w := by
  obtain ⟨q, _, hq_pos, _, hq_no⟩ :=
    exists_distinct_positive_rational_counterexample hn (by norm_num : (0 : ℝ) < 1)
  exact ⟨fun i ↦ (q i : ℝ), fun i ↦ le_of_lt (Rat.cast_pos.mpr (hq_pos i)), hq_no⟩

end TruthMines.Results.CyclicShiftRearrangement
