module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Gram
public import TruthMines.Results.CuspidalDensity.Joint

/-! # A common column on the critical line for both products -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band cutoff_vanish band_nonneg band_le_one)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {T p e X δ H : ℝ} {M k : ℕ}
open scoped Classical

variable {c : Mode → ℂ}

def auxReal (δ : ℝ) := (1 + 3 * δ) / 2

def translateRow (δ : ℝ) (z : ι × ℂ) : ι × ℂ := (z.1, line (auxReal δ) z.2.im)

def boxAtom (B : Family ι) (c : Mode → ℂ) (X δ : ℝ) (k : ℕ) (t : ℝ) (b : Mode) : ℂ :=
  if b ∈ B.q.box X then
    c b * conj (monomial B.v b) * (B.q.size b : ℂ) ^ line (auxReal δ - 1/2) (-t) /
      band k 1 (2*X) (B.q.size b)
  else 0

def boxValue (B : Family ι) (c : Mode → ℂ) (X t : ℝ) (z : ι × ℂ) : ℂ :=
  ∑ b ∈ B.q.box X, c b * pairTerm B.q (B.u z.1) B.v (line (1/2) (z.2.im + t)) b

theorem lower_band (hX : 1 ≤ X) (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ X) :
    1 / 2 ^ k ≤ band k 1 (2*X) n := by
  rw [band, cutoff_vanish hk one_pos hn, sub_zero, cutoff, show 1 / (2:ℝ) ^ k = (1/2:ℝ)^k by rw [div_pow, one_pow]]
  refine pow_le_pow_left₀ (by norm_num) (le_max_of_le_left ?_) _
  have ht : (n:ℝ) / (2*X) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith : 0 < 2*X) (by norm_num)]
    linarith
  linarith

theorem box_atom_norm (B : Family ι) (hX : 1 ≤ X) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hc : ∀ a, ‖c a‖ ≤ 2 ^ degree a) (t : ℝ) (b : Mode) :
    ‖boxAtom B c X δ k t b‖ ≤ 2 ^ degree b * ‖monomial B.v b‖ * X ^ ((3*δ)/2) * 2 ^ k := by
  rw [boxAtom]
  split
  · rename_i hb
    have hx := (B.q.mem_box _ _).mp hb
    have hw := lower_band hX hk (B.q.one_le b) hx
    have hw0 : 0 < band k 1 (2*X) (B.q.size b) := lt_of_lt_of_le (by positivity) hw
    rw [norm_div, norm_mul, norm_mul,
      RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0,
      norm_natCast_cpow_of_pos (B.q.size_pos b), line_re,
      show auxReal δ - 1/2 = (3*δ)/2 by unfold auxReal; ring]
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hw).trans
    rw [div_div_eq_mul_div, div_one]
    gcongr
    exact hc b
  · rw [norm_zero]; positivity

theorem box_column (h : B.Valid T p e δ H M) (hX : 1 ≤ X) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hc : ∀ a, ‖c a‖ ≤ 2 ^ degree a) (t : ℝ) :
    ∑ b ∈ B.q.box (2*X), ‖boxAtom B c X δ k t b‖ ^ 2 * bandMass B.q 1 (2*X) δ k b ≤
      (2 ^ k : ℝ) ^ 2 * X ^ (3*δ) * T ^ δ := by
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
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (box_atom_norm B hX hδ hk hc t b) 2)
    (mul_le_of_le_one_right (by positivity) hu) (by positivity) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, mul_pow, pow_right_comm (2:ℝ) (degree b) 2,
    show (2:ℝ)^2 = 4 by norm_num, ← Real.rpow_mul_natCast (by linarith : 0 ≤ X), Nat.cast_ofNat,
    show (3*δ)/2 * 2 = 3*δ by ring]
  unfold diagonalTerm
  apply le_of_eq
  ring

theorem gram_box (B : Family ι) (c : Mode → ℂ) (hX : 1 ≤ X) (δ : ℝ) (hk : 1 ≤ k)
    (t : ℝ) (z : ι × ℂ) :
    ∑ b ∈ B.q.box (2*X), boxAtom B c X δ k t b * gramRow B δ (translateRow δ z) b *
      bandMass B.q 1 (2*X) δ k b = boxValue B c X t z := by
  have hs : B.q.box X ⊆ B.q.box (2*X) := by
    intro b hb
    rw [B.q.mem_box] at hb ⊢
    linarith
  rw [← sum_subset hs (fun b _ hb => by simp [boxAtom,hb])]
  refine sum_congr rfl fun b hb => ?_
  have hw := lower_band hX hk (B.q.one_le b) ((B.q.mem_box _ _).mp hb)
  have hw0 : (band k 1 (2*X) (B.q.size b) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by positivity) hw).ne'
  have he : (B.q.size b : ℂ) ^ line (auxReal δ - 1/2) (-t) *
      (B.q.size b : ℂ) ^ (↑(1 + δ : ℝ) - line (auxReal δ) z.2.im) *
      (B.q.size b : ℂ) ^ (-((1 + δ : ℝ) : ℂ)) =
      (B.q.size b : ℂ) ^ (-line (1/2) (z.2.im + t)) := by
    rw [← cpow_add _ _ (B.q.ne b), ← cpow_add _ _ (B.q.ne b)]
    congr 1
    apply Complex.ext <;> simp
    ring
  rw [boxAtom, ite_eq_left hb, gramRow, cast_bandMass, pairTerm, ← he, translateRow]
  dsimp only
  field_simp

end TruthMines.Results.CuspidalDensity
