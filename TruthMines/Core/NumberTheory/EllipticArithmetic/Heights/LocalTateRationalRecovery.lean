module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateCorrection

/-!
# Rational recovery of the finite-place Tate correction

A short rational interval uniquely determines its point of bounded
denominator. The mathematical reconstruction below uses a finite search;
there is no complexity claim about continued fractions or integer arithmetic.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve TateKummer
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped BigOperators

set_option autoImplicit false

private theorem rational_gap {a b : ℤ} {m n D : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmD : m ≤ D) (hnD : n ≤ D)
    (hne : (a : ℝ) / m ≠ (b : ℝ) / n) :
    1 / (D : ℝ)^2 ≤ |(a : ℝ) / m - (b : ℝ) / n| := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let z : ℤ := a * n - b * m
  have hz : z ≠ 0 := by
    intro h
    apply hne
    apply (div_eq_div_iff hm'.ne' hn'.ne').mpr
    exact_mod_cast sub_eq_zero.mp h
  have hz' : (1 : ℤ) ≤ |z| := by
    have hpos := abs_pos.mpr hz
    omega
  have habs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz'
  have hmn : 0 < (m : ℝ) * n := mul_pos hm' hn'
  have hprod : (m : ℝ) * n ≤ (D : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hmD) (by exact_mod_cast hnD) hn'.le (by positivity)
  calc
    1 / (D : ℝ)^2 ≤ 1 / ((m : ℝ) * n) := one_div_le_one_div_of_le hmn hprod
    _ ≤ |(z : ℝ)| / ((m : ℝ) * n) := div_le_div_of_nonneg_right habs hmn.le
    _ = |(a : ℝ) / m - (b : ℝ) / n| := by
      rw [← abs_of_pos hmn, ← abs_div]
      congr 1
      dsimp [z]
      push_cast
      field_simp [hm'.ne', hn'.ne']

private theorem quarterTail_lt_rational_gap {d N : ℕ}
    (hd : 0 < d) (h : d^3 < 3*4^N) :
    (1 / 4 : ℝ)^N * d / 3 < 1 / (d : ℝ)^2 := by
  have h' : (d : ℝ)^3 < 3*4^N := by exact_mod_cast h
  apply (lt_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mpr
  calc
    (1 / 4 : ℝ)^N * d / 3 * (d : ℝ)^2 = (d : ℝ)^3 / (3*4^N) := by
      rw [div_pow, one_pow]
      ring
    _ < 1 := (div_lt_one₀ (by positivity)).mpr h'

/-- Enumerate exactly the ratios used in our rational search. The use of
a finset identifies duplicate representations of the same rational number. -/
def tateCorrectionRationals (d : ℕ) : Finset ℚ :=
  (Finset.range (d*d+1)).biUnion fun a ↦ (Finset.Icc 1 d).image fun b : ℕ ↦ (a : ℚ) / (b : ℚ)

/-- Reconstruct the rational value from the partial sum. At depth zero or
one the correction is identically zero; for valid higher-depth inputs the
filtered set has exactly one member. -/
def recoverRationalTateCorrection (d N : ℕ) (s : ℚ) : ℚ :=
  if d ≤ 1 then 0
  else ∑ q ∈ (tateCorrectionRationals d).filter
    (fun q ↦ s ≤ q ∧ q ≤ s + (1 / 4 : ℚ)^N*d/3), q

variable {A : Type*} [Field A] [NumberField A]

/-- Once bounded-denominator rationality is established, the geometric
interval gives the exact value by finite rational search. -/
theorem recoverRationalTateCorrection_eq (v : FinPlace A)
    (W : WeierstrassCurve v.place.Completion) [W.IsElliptic]
    [W.IsIntegral (integers v.place.Completion)] (P : W.toAffine.Point)
    {d N : ℕ} (hd : completionOrder v W.Δ = d) (hCut : d^3 < 3*4^N)
    (hRational : ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧
      finiteTateCorrection v W P = (a : ℝ) / b) :
    (recoverRationalTateCorrection d N (finiteTateCorrectionPartial v W P N) : ℝ) =
      finiteTateCorrection v W P := by
  obtain ⟨a,b,hb,hbD,hQ⟩ := hRational
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hμ := finiteTateCorrection_tail_interval v W P 0
  have hμ' : 0 ≤ finiteTateCorrection v W P ∧ finiteTateCorrection v W P ≤ (d : ℝ) / 3 := by
    simpa [finiteTateCorrectionPartial, hd] using hμ
  have ha : 0 ≤ a := by
    have hh := hμ'.1
    rw [hQ] at hh
    have ha' := (le_div_iff₀ hb').mp hh
    rw [zero_mul] at ha'
    exact_mod_cast ha'
  unfold recoverRationalTateCorrection
  by_cases hd₁ : d ≤ 1
  · rw [ite_eq_left hd₁, hQ]
    have hb1 : b = 1 := by
      rw [max_eq_left hd₁] at hbD
      omega
    have ha0 : a = 0 := by
      by_contra hn
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
      have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd₁
      have hh := hμ'.2
      rw [hQ, hb1] at hh
      norm_num at hh
      linarith only [ha1, hd', hh]
    simp [ha0]
  · rw [ite_eq_right hd₁]
    have hdPos : 0 < d := by omega
    have hbD' : b ≤ d := by simpa only [max_eq_right (by omega : 1 ≤ d)] using hbD
    have hbD'' : (b : ℝ) ≤ d := by exact_mod_cast hbD'
    have hnum : a.toNat ≤ d * d := by
      have hh := hμ'.2
      rw [hQ, div_le_iff₀ hb'] at hh
      have hab : (a : ℝ) ≤ (d : ℝ) * d := by
        calc
          (a : ℝ) ≤ (d : ℝ) / 3 * b := hh
          _ ≤ (d : ℝ) * d := by
            exact mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) d])
              hbD'' hb'.le (by positivity)
      rw [← Int.toNat_of_nonneg ha] at hab
      exact_mod_cast hab
    let q : ℚ := (a.toNat : ℚ) / b
    let s := finiteTateCorrectionPartial v W P N
    let width : ℚ := (1 / 4 : ℚ)^N*d/3
    have hq : (q : ℝ) = finiteTateCorrection v W P := by
      rw [hQ]
      dsimp [q]
      push_cast
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha]
    have hWidth : (width : ℝ) = (1 / 4 : ℝ)^N*d/3 := by
      dsimp [width]
      push_cast
      rfl
    have hTail := finiteTateCorrection_tail_interval v W P N
    have hqInterval : s ≤ q ∧ q ≤ s + width := by
      have hl : (s : ℝ) ≤ q := by
        rw [hq]
        linarith only [hTail.1]
      have hu : (q : ℝ) ≤ (s : ℝ) + (width : ℝ) := by
        rw [hq, hWidth]
        rw [hd, Int.cast_natCast] at hTail
        linarith only [hTail.2]
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    have hqMem : q ∈ tateCorrectionRationals d := by
      apply Finset.mem_biUnion.mpr
      exact ⟨a.toNat, Finset.mem_range.mpr (Nat.lt_succ_of_le hnum),
        Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨(Nat.succ_le_iff).mpr hb,hbD'⟩,rfl⟩⟩
    have hS : (tateCorrectionRationals d).filter (fun r ↦ s ≤ r ∧ r ≤ s + width) = {q} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hrMem,hrI⟩
        by_contra hn
        have hn' : (r : ℝ) ≠ q := fun h ↦ hn (Rat.cast_injective h)
        obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hrMem
        obtain ⟨e,he,her⟩ := Finset.mem_image.mp hc
        have heD := (Finset.mem_Icc.mp he).2
        have he₀ : 0 < e := by have := (Finset.mem_Icc.mp he).1; omega
        have hrR : (r : ℝ) = (c : ℝ)/e := by rw [← her]; push_cast; rfl
        have hqR : (q : ℝ) = (a.toNat : ℝ)/b := by dsimp [q]; push_cast; rfl
        have hneR : ((c : ℤ) : ℝ)/e ≠ ((a.toNat : ℤ) : ℝ)/b := by
          simpa only [Int.cast_natCast, ← hrR, ← hqR] using hn'
        have hsep := rational_gap he₀ hb heD hbD' hneR
        rw [Int.cast_natCast, Int.cast_natCast, ← hrR, ← hqR] at hsep
        have hRange : |(r : ℝ) - q| ≤ (width : ℝ) := by
          have hr₁ : (s : ℝ) ≤ r := by exact_mod_cast hrI.1
          have hr₂ : (r : ℝ) ≤ (s : ℝ) + (width : ℝ) := by exact_mod_cast hrI.2
          have hq₁ : (s : ℝ) ≤ q := by exact_mod_cast hqInterval.1
          have hq₂ : (q : ℝ) ≤ (s : ℝ) + (width : ℝ) := by exact_mod_cast hqInterval.2
          exact abs_le.mpr ⟨by linarith only [hr₁,hq₂], by linarith only [hr₂,hq₁]⟩
        rw [hWidth] at hRange
        exact (quarterTail_lt_rational_gap hdPos hCut).not_ge (hsep.trans hRange)
      · intro hr
        subst r
        exact ⟨hqMem,hqInterval⟩
    change (((∑ r ∈ (tateCorrectionRationals d).filter
      (fun r ↦ s ≤ r ∧ r ≤ s + width), r) : ℚ) : ℝ) = _
    rw [hS, Finset.sum_singleton, hq]

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
