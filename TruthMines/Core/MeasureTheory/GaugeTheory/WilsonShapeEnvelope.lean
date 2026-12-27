module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

/-!
# Uniform growth estimates between integer boxes

Scale a numerical bound by an arbitrary geometric factor in [0,1].
This estimate drops the excited part of the spatial denominator. It is
useful for the eventual dyadic induction and covers all intervening
integer sides, including odd ones.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

variable {k l n s a b c m N : ℕ} {β x y t q : ℝ} {hβ : 0 ≤ β}

private theorem chord (hk : 0 < k) (hkl : k ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1+x)^l ≤ (1+y)^k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+x*t)^l ≤ (1+y*t)^k := by
  let p := (l:ℝ)/k
  have hk' : (0:ℝ) < k := by positivity
  have hp : 1 ≤ p := (one_le_div hk').mpr (by exact_mod_cast hkl)
  have hp' (b : ℝ) (hb : 0 ≤ b) : (b^p)^k = b^l := by
    unfold p
    rw [← Real.rpow_mul_natCast hb, div_mul_cancel₀ _ hk'.ne', Real.rpow_natCast]
  have hxy : (1+x)^p ≤ 1+y := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
    rwa [hp' _ (by positivity)]
  have hch := (convexOn_rpow hp).2
    (show (1:ℝ) ∈ Set.Ici 0 from zero_le_one)
    (show 1+x ∈ Set.Ici (0:ℝ) from by exact add_nonneg zero_le_one hx)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul, Real.one_rpow] at hch
  rw [show (1-t)*1 + t*(1+x) = 1+x*t by ring] at hch
  have h' : (1+x*t)^p ≤ 1+y*t := by
    linarith only [hch, mul_le_mul_of_nonneg_left hxy ht]
  rw [← hp' _ (by positivity : 0 ≤ 1+x*t)]
  exact pow_le_pow_left₀ (by positivity) h' k

/-- A scalar test stable under multiplication of both caps by a
common factor. -/
def Slope (k l : ℕ) (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ y < 1 ∧ (1+x)^(2*l) ≤ (1+twoMode y)^k

theorem Slope.scale (h : Slope k l x y) (hk : 0 < k) (hkl : k ≤ l)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : (1+x*t)^(2*l) ≤ (1+twoMode (y*t))^k := by
  obtain ⟨hx, hy, _, hb⟩ := h
  have hle : twoMode y * t ≤ twoMode (y*t) := by
    rw [twoMode, twoMode, div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg hy ht) (mul_le_of_le_one_right hy ht') 2))
  have hch := chord hk (by omega : k ≤ 2*l) hx (twoMode_nonneg hy) hb ht ht'
  exact hch.trans (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (twoMode_nonneg hy) ht))
    (add_le_add le_rfl hle) _)

private theorem powerChange {u v : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v) (hn : 0 < n)
    (h : u^n ≤ v^(2*s)) (he : s*k ≤ n*l) : u^k ≤ v^(2*l) := by
  have hv' := zero_le_one.trans hv
  apply (pow_le_pow_iff_left₀ (pow_nonneg hu _) (pow_nonneg hv' _) hn.ne').mp
  rw [← pow_mul, Nat.mul_comm k n, pow_mul, ← pow_mul v]
  apply (pow_le_pow_left₀ (pow_nonneg hu n) h k).trans
  rw [← pow_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm l n]
  exact pow_le_pow_right₀ hv (Nat.mul_le_mul_left _ he)

variable [NeZero n] [NeZero a] [NeZero b] [NeZero c] [NeZero m] [NeZero s]

theorem Dominated.rotate (h : Dominated N hβ n (2*n) b c x) (hx : 0 ≤ x)
    (hs : 2*n ≤ s) : ratio N β n b c s ^ (2*n) ≤ (1+x)^(2*s) := by
  let T := transfer N (axes (2*n) b c) hβ
  obtain ⟨i, hi, hu⟩ := h
  have hb : T.Z n ≤ (1+x)*T.value i^n := by
    rw [← div_le_iff₀ (pow_pos hi n), ← excitation_trace]
    exact add_le_add le_rfl hu
  have hz : T.value i ^ s ≤ T.Z s :=
    le_hasSum (T.powers s (NeZero.pos s)) i fun j _ => pow_nonneg (T.nonneg j) _
  refine (rotate_bound N hβ b c (NeZero.pos (2*n)) hs (by ring : s*(2*n) = 2*n*s)).trans ?_
  rw [div_le_iff₀ (pow_pos (T.pos s (NeZero.pos s)) _)]
  refine (pow_le_pow_left₀ (T.pos n (NeZero.pos n)).le hb (2*s)).trans ?_
  rw [mul_pow, ← pow_mul, show n*(2*s) = s*(2*n) by ring, pow_mul (T.value i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos hi _).le hz _)
    (pow_nonneg (add_nonneg zero_le_one hx) _)

theorem Dominated.side_scaled (h : Dominated N hβ n (2*n) b c (x*t))
    (hk : 0 < k) (hkl : k ≤ l) (hs : 2*n ≤ s) (he : s*k ≤ 2*n*l)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hxy : Slope k l x y) :
    Dominated N hβ n b c s (y*t) := by
  have hx := mul_nonneg hxy.1 ht
  have hy := hxy.2.1
  apply select hβ ((mul_le_of_le_one_right hy ht').trans_lt hxy.2.2.1)
  apply (pow_le_pow_iff_left₀ (ratio_pos _ _ _ _ _ _).le
    (add_nonneg zero_le_one (twoMode_nonneg (mul_nonneg hy ht))) hk.ne').mp
  exact (powerChange (ratio_pos _ _ _ _ _ _).le
    (le_add_of_nonneg_right hx) (NeZero.pos (2*n)) (h.rotate hx hs) he).trans
    (hxy.scale hk hkl ht ht')

/-- An entire fractional step with the geometric factor carried in
units of the *physical time*, even as the shape changes. -/
theorem Dominated.grow {u v w : ℝ} (h : Dominated N hβ n (2*n) (2*n) (2*n) (x*q^n))
    (hk : 0 < k) (hkl : k ≤ l) (hnm : n ≤ m) (he : m*k = n*l)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h1 : Slope k l x u) (h2 : Slope k l u v)
    (h3 : Slope k l v w) (hy : 0 ≤ y) (hy' : w^l ≤ y^k) :
    Dominated N hβ m (2*m) (2*m) (2*m) (y*q^m) := by
  have hs := Nat.mul_le_mul_left 2 hnm
  have he' : 2*m*k ≤ 2*n*l := by rw [Nat.mul_assoc, he, Nat.mul_assoc]
  have ht := pow_nonneg hq n
  have ht' := pow_le_one₀ hq hq' (n := n)
  have ha := h.side_scaled hk hkl hs he' ht ht' h1
  have hb := ha.side_scaled hk hkl hs he' ht ht' h2
  have hc := hb.side_scaled hk hkl hs he' ht ht' h3
  apply hc.time hk hkl he (mul_nonneg hy (pow_nonneg hq m))
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, he]
  exact mul_le_mul_of_nonneg_right hy' (pow_nonneg hq _)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
