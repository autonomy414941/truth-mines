module

public import TruthMines.Results.CuspidalDensity.Gram

/-! # A second choice of the column gives every short inverse -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Results.HybridDensity
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X δ H : ℝ} {M k : ℕ}
open scoped Classical

def auxReal (δ : ℝ) := (1 + 3 * δ) / 2

def translateRow (δ : ℝ) (z : ι × ℂ) : ι × ℂ := (z.1, line (auxReal δ) z.2.im)

def invAtom (B : Family ι) (X δ : ℝ) (k : ℕ) (t : ℝ) (b : Mode) : ℂ :=
  if b ∈ B.q.box X then
    (sign b : ℂ) * conj (monomial B.v b) * (B.q.size b : ℂ) ^ line (auxReal δ - δ) (-t) /
      band k 1 (2*X) (B.q.size b)
  else 0

def invValue (B : Family ι) (X δ t : ℝ) (z : ι × ℂ) : ℂ :=
  short B.q (B.u z.1) B.v X (line δ (z.2.im + t))

theorem lower_band (hX : 1 ≤ X) (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ X) :
    1 / 2 ^ k ≤ band k 1 (2*X) n := by
  rw [band, cutoff_vanish hk one_pos hn, sub_zero, cutoff, show 1 / (2:ℝ) ^ k = (1/2:ℝ)^k by rw [div_pow, one_pow]]
  refine pow_le_pow_left₀ (by norm_num) (le_max_of_le_left ?_) _
  have ht : (n:ℝ) / (2*X) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith : 0 < 2*X) (by norm_num)]
    linarith
  linarith

theorem inv_atom_norm (B : Family ι) (hX : 1 ≤ X) (hδ : 0 < δ) (hk : 1 ≤ k)
    (t : ℝ) (b : Mode) :
    ‖invAtom B X δ k t b‖ ≤ ‖monomial B.v b‖ * X ^ ((1+δ)/2) * 2 ^ k := by
  rw [invAtom]
  split
  · rename_i hb
    have hx := (B.q.mem_box _ _).mp hb
    have hw := lower_band hX hk (B.q.one_le b) hx
    have hw0 : 0 < band k 1 (2*X) (B.q.size b) := lt_of_lt_of_le (by positivity) hw
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sign, one_mul,
      RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0,
      norm_natCast_cpow_of_pos (B.q.size_pos b), line_re,
      show auxReal δ - δ = (1+δ)/2 by unfold auxReal; ring]
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hw).trans
    rw [div_div_eq_mul_div, div_one]
    gcongr
  · rw [norm_zero]; positivity

theorem inv_column (h : B.Valid T p e δ H M) (hX : 1 ≤ X) (hδ : 0 < δ) (hk : 1 ≤ k)
    (t : ℝ) :
    ∑ b ∈ B.q.box (2*X), ‖invAtom B X δ k t b‖ ^ 2 * bandMass B.q 1 (2*X) δ k b ≤
      (2 ^ k : ℝ) ^ 2 * X ^ (1+δ) * T ^ δ := by
  have hd (b : Mode) : 0 ≤ diagonalTerm B.q B.v δ b := by
    have := mass_pos b
    unfold diagonalTerm
    positivity
  have hh := (h.column.1.sum_le_tsum (B.q.box (2*X)) fun b _ => hd b).trans h.column.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hm := mass_pos b
  have hb := band_nonneg k one_pos (by linarith : 1 ≤ 2*X) (B.q.size b)
  have hu := band_le_one k 1 (by linarith : 0 ≤ 2*X) (B.q.size b)
  unfold bandMass
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (inv_atom_norm B hX hδ hk t b) 2)
    (mul_le_of_le_one_right (by positivity) hu) (by positivity) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ X), Nat.cast_ofNat,
    show (1+δ)/2 * 2 = 1+δ by ring]
  calc
    _ = (2 ^ k : ℝ) ^ 2 * X ^ (1+δ) *
        (1 * mass b * ‖monomial B.v b‖ ^ 2 / (B.q.size b : ℝ) ^ (1+δ)) := by ring
    _ ≤ _ := by
      unfold diagonalTerm
      gcongr
      exact one_le_pow₀ (by norm_num)

theorem gram_inverse (B : Family ι) (hX : 1 ≤ X) (δ : ℝ) (hk : 1 ≤ k)
    (t : ℝ) (z : ι × ℂ) :
    ∑ b ∈ B.q.box (2*X), invAtom B X δ k t b * gramRow B δ (translateRow δ z) b *
      bandMass B.q 1 (2*X) δ k b = invValue B X δ t z := by
  have hs : B.q.box X ⊆ B.q.box (2*X) := by
    intro b hb
    rw [B.q.mem_box] at hb ⊢
    linarith
  rw [← sum_subset hs (fun b _ hb => by simp [invAtom,hb])]
  refine sum_congr rfl fun b hb => ?_
  have hw := lower_band hX hk (B.q.one_le b) ((B.q.mem_box _ _).mp hb)
  have hw0 : (band k 1 (2*X) (B.q.size b) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by positivity) hw).ne'
  have he : (B.q.size b : ℂ) ^ line (auxReal δ - δ) (-t) *
      (B.q.size b : ℂ) ^ (↑(1 + δ : ℝ) - line (auxReal δ) z.2.im) *
      (B.q.size b : ℂ) ^ (-((1 + δ : ℝ) : ℂ)) =
      (B.q.size b : ℂ) ^ (-line δ (z.2.im + t)) := by
    rw [← cpow_add _ _ (B.q.ne b), ← cpow_add _ _ (B.q.ne b)]
    congr 1
    apply Complex.ext <;> simp
  rw [invAtom, ite_eq_left hb, gramRow, cast_bandMass, pairTerm, ← he, translateRow]
  dsimp only
  field_simp

end TruthMines.Results.CuspidalDensity
