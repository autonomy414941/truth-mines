module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Algebra.BigOperators.Field

/-!
# Discrete cosine phase distributions with compactly supported kernels
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddCosine

open Finset Function Real
open scoped Classical ComplexConjugate

open TruthMines.Core.InformationTheory.SubsetSum

abbrev Mode (s : ℕ) := Fin (s + 2)

def theta (s : ℕ) (m : Mode s) : ℝ :=
  π + (2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ)

def rotor (s : ℕ) (m : Mode s) : ℂ :=
  Complex.exp ((theta s m : ℂ) * Complex.I)

theorem rotor_norm (s : ℕ) (m : Mode s) : ‖rotor s m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (theta s m)

theorem rotor_add_conj (s : ℕ) (m : Mode s) :
    rotor s m + conj (rotor s m) = 2 * (Real.cos (theta s m) : ℂ) := by
  rw [rotor, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

def rCos (s : ℕ) : ℝ :=
  1 / (2 * Real.cos (π / (s + 2 : ℕ)))

theorem cos_step_pos {s : ℕ} (hs : 1 ≤ s) : 0 < Real.cos (π / (s + 2 : ℕ)) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 : (3 : ℝ) ≤ (s + 2 : ℕ) := by exact_mod_cast (show 3 ≤ s + 2 by omega)
  have hp := Real.pi_pos
  constructor
  · linarith [div_pos hp (by linarith : (0 : ℝ) < (s + 2 : ℕ))]
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith

theorem rCos_pos {s : ℕ} (hs : 1 ≤ s) : 0 < rCos s := by
  have hc := cos_step_pos hs
  unfold rCos
  positivity

def prob (s : ℕ) (m : Mode s) : ℝ :=
  (1 + 2 * rCos s * Real.cos (theta s m)) / (s + 2 : ℕ)

theorem prob_nonneg {s : ℕ} (hs : 1 ≤ s) (m : Mode s) : 0 ≤ prob s m := by
  have hc := cos_step_pos hs
  have hp := Real.pi_pos
  have hN : (0 : ℝ) < (s + 2 : ℕ) := by positivity
  unfold prob
  apply div_nonneg _ hN.le
  have hth : Real.cos (theta s m) = -Real.cos ((2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ)) := by
    unfold theta
    rw [add_comm π, Real.cos_add_pi]
  rw [hth, rCos]
  have hcos : Real.cos ((2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ)) ≤
      Real.cos (π / (s + 2 : ℕ)) := by
    let α := π / (s + 2 : ℕ)
    have hα_eq : (2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ) = (2 * (m.val : ℝ) + 1) * α := by
      dsimp [α]; ring
    rw [hα_eq]
    change Real.cos ((2 * (m.val : ℝ) + 1) * α) ≤ Real.cos α
    have hα0 : 0 ≤ α := by positivity
    have hαπ : α ≤ π := div_le_self hp.le (by exact_mod_cast (show 1 ≤ s + 2 by omega))
    have hmul : ((s + 2 : ℕ) : ℝ) * α = π := mul_div_cancel₀ π hN.ne'
    by_cases hle : 2 * m.val + 1 ≤ s + 2
    · have h1 : α ≤ (2 * (m.val : ℝ) + 1) * α := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m.val]
      have h2 : (2 * (m.val : ℝ) + 1) * α ≤ π := by
        have hc' : (2 * (m.val : ℝ) + 1) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast hle
        nlinarith
      exact Real.strictAntiOn_cos.antitoneOn ⟨hα0, hαπ⟩ ⟨by linarith, h2⟩ h1
    · have hm_lt : m.val ≤ s + 1 := Nat.le_of_lt_succ m.isLt
      let k : ℕ := s + 1 - m.val
      have hk_eq : (2 * (k : ℝ) + 1) * α = 2 * π - (2 * (m.val : ℝ) + 1) * α := by
        have hk_cast : (k : ℝ) = (s : ℝ) + 1 - m.val := by
          dsimp [k]
          rw [Nat.cast_sub hm_lt]
          push_cast
          ring
        push_cast at hmul
        nlinarith
      rw [← Real.cos_two_pi_sub, ← hk_eq]
      have h1 : α ≤ (2 * (k : ℝ) + 1) * α := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (2 * (k : ℝ) + 1) * α ≤ π := by
        have hk_le : 2 * k + 1 ≤ s + 2 := by omega
        have hc' : (2 * (k : ℝ) + 1) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast hk_le
        nlinarith
      exact Real.strictAntiOn_cos.antitoneOn ⟨hα0, hαπ⟩ ⟨by linarith, h2⟩ h1
  have hdiv : Real.cos ((2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ)) /
      Real.cos (π / (s + 2 : ℕ)) ≤ 1 := (div_le_one hc).mpr hcos
  have hrew : 1 + 2 * (1 / (2 * Real.cos (π / (s + 2 : ℕ)))) *
      -Real.cos ((2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ)) =
      1 - Real.cos ((2 * (m.val : ℝ) + 1) * π / (s + 2 : ℕ)) /
        Real.cos (π / (s + 2 : ℕ)) := by
    have hne : Real.cos (π / (s + 2 : ℕ)) ≠ 0 := hc.ne'
    field_simp
    ring
  linarith

private def modeRoot (s : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / (s + 2 : ℕ))

private def modeBase (s : ℕ) : ℂ :=
  Complex.exp (((π + π / (s + 2 : ℕ) : ℝ) : ℂ) * Complex.I)

private theorem rotor_split (s : ℕ) (m : Mode s) :
    rotor s m = modeBase s * modeRoot s ^ m.val := by
  rw [rotor, modeBase, modeRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  unfold theta
  push_cast
  ring

private theorem mode_orthog {s a b : ℕ} (ha : a < s + 2) (hb : b < s + 2) :
    ∑ m : Mode s, rotor s m ^ a * conj (rotor s m ^ b) =
      if a = b then ((s + 2 : ℕ) : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (modeRoot s) (s + 2) :=
    Complex.isPrimitiveRoot_exp (s + 2) (by omega)
  split
  · subst b
    simp only [conj_pair, norm_pow, rotor_norm, one_pow, Complex.ofReal_one]
    simp [Mode]
  · rename_i hne
    let x : ℂ := modeRoot s ^ a * conj (modeRoot s ^ b)
    have hx : x ≠ 1 := by
      intro he
      apply hne
      apply hprim.pow_inj ha hb
      have hn : ‖modeRoot s ^ b‖ = 1 := by
        rw [norm_pow, hprim.norm'_eq_one (by omega), one_pow]
      calc
        modeRoot s ^ a = modeRoot s ^ a * (modeRoot s ^ b * conj (modeRoot s ^ b)) := by
          rw [conj_pair, hn]; simp
        _ = x * modeRoot s ^ b := by unfold x; ring
        _ = modeRoot s ^ b := by rw [he, one_mul]
    have hpow : x ^ (s + 2) = 1 := by
      unfold x
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm a, Nat.mul_comm b, pow_mul, pow_mul, hprim.pow_eq_one]
      simp
    have hterm (m : Mode s) :
        rotor s m ^ a * conj (rotor s m ^ b) =
          (modeBase s ^ a * conj (modeBase s ^ b)) * x ^ m.val := by
      rw [rotor_split]
      unfold x
      simp only [mul_pow, map_mul, map_pow, ← pow_mul]
      rw [Nat.mul_comm m.val a, Nat.mul_comm m.val b]
      ring
    simp_rw [hterm, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j)]
    have hsum : ∑ j ∈ range (s + 2), x ^ j = 0 :=
      (mul_eq_zero.mp ((geom_sum_mul x (s + 2)).trans
        (by rw [hpow, sub_self]))).resolve_right (sub_ne_zero.mpr hx)
    rw [hsum, mul_zero]

/-- Difference zero has weight one, differences of size one have weight `rCos s`,
and differences of size two or more vanish. -/
def K (s i j : ℕ) : ℝ :=
  if i = j then 1 else if i + 1 = j ∨ j + 1 = i then rCos s else 0

theorem K_nonneg {s : ℕ} (hs : 1 ≤ s) (i j : ℕ) : 0 ≤ K s i j := by
  have hr := (rCos_pos hs).le
  unfold K
  split_ifs <;> linarith

theorem rotate_kernel {s i j : ℕ} (hi : i ≤ s) (hj : j ≤ s) :
    ∑ m : Mode s, (prob s m : ℂ) * (rotor s m ^ i * conj (rotor s m ^ j)) =
      (K s i j : ℂ) := by
  have hterm (m : Mode s) :
      (prob s m : ℂ) * (rotor s m ^ i * conj (rotor s m ^ j)) =
        ((rotor s m ^ i * conj (rotor s m ^ j) +
          (rCos s : ℂ) * (rotor s m ^ (i + 1) * conj (rotor s m ^ j)) +
          (rCos s : ℂ) * (rotor s m ^ i * conj (rotor s m ^ (j + 1)))) /
          ((s + 2 : ℕ) : ℂ)) := by
    have hprob : (prob s m : ℂ) =
        (1 + (rCos s : ℂ) * (rotor s m + conj (rotor s m))) / ((s + 2 : ℕ) : ℂ) := by
      rw [prob, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
        show (2 * rCos s * Real.cos (theta s m) : ℝ) = rCos s * (2 * Real.cos (theta s m)) by ring,
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← rotor_add_conj]
    rw [hprob, div_mul_eq_mul_div]
    congr 1
    simp only [pow_succ, map_mul]
    ring
  simp_rw [hterm, ← sum_div, sum_add_distrib, ← mul_sum]
  rw [mode_orthog (by omega) (by omega), mode_orthog (by omega) (by omega),
    mode_orthog (by omega) (by omega)]
  have hne : ((s : ℂ) + 2) ≠ 0 := by exact_mod_cast (show s + 2 ≠ 0 by omega)
  unfold K
  split_ifs <;> first | omega | (push_cast; field_simp [hne]; ring)

theorem prob_sum (s : ℕ) : ∑ m : Mode s, prob s m = 1 := by
  have h := rotate_kernel (s := s) (Nat.zero_le s) (Nat.zero_le s)
  simp only [pow_zero, map_one, mul_one, K, ↓reduceIte, Complex.ofReal_one] at h
  exact Complex.ofReal_inj.mp (by simpa using h)

end TruthMines.OddCosine
