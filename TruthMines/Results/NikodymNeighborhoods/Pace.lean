module

public import TruthMines.Results.NikodymNeighborhoods.Blocks

/-!
# Choosing where neighboring candidate lines meet

With s = i/n and a = 1/√v, the coefficient of the vertical
distance in the i-th increment is ((1−s)₊/(a+s))². Its reciprocal
sweeps the heights from 1/v to infinity. A height at distance d
needs a prefix of about n(√d−a)/(1+√d) bits.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def rate (a s : ℝ) : ℝ := (max (1-s) 0 / (a+s))^2

def crossing (a D : ℝ) := (D-a) / (1+D)

def halt (a d : ℝ) (n : ℕ) := ⌈crossing a (√d) * n⌉₊

def price (d : ℝ) := 2 * (1+√d)^2 / √d

lemma rate_nonneg (a s : ℝ) : 0 ≤ rate a s := sq_nonneg _

lemma rate_zero {v : ℝ} (hv : 0 < v) : rate (√v⁻¹) 0 = v := by
  simp only [rate,sub_zero,max_eq_left zero_le_one,add_zero,one_div,inv_pow,
    Real.sq_sqrt (inv_nonneg.mpr hv.le),inv_inv]

lemma rate_le {s t a : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (h : s ≤ t) :
    rate a t ≤ rate a s := by
  apply pow_le_pow_left₀ (div_nonneg (le_max_right _ _) ((add_pos_of_pos_of_nonneg ha (hs.trans h)).le))
  apply (div_le_div_of_nonneg_right
    (max_le_max (show 1-t ≤ 1-s by linarith) (le_refl (0:ℝ))) (show 0 ≤ a+t by linarith)).trans
  exact div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) (by linarith)

variable {a d D s : ℝ} {n i : ℕ}

lemma crossing_range (ha : 0 < a) (hD : a ≤ D) : crossing a D ∈ Icc (0:ℝ) 1 := by
  have hp := ha.trans_le hD
  exact ⟨div_nonneg (sub_nonneg.mpr hD) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 1+D)).mpr (by linarith)⟩

lemma halt_le (ha : 0 < a) (hD : a ≤ √d) (n : ℕ) : halt a d n ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (crossing_range ha hD).2)

private lemma ratio_bounds (ha : 0 < a) (hD : a ≤ D) (hs : crossing a D ≤ s) :
    D * (max (1-s) 0 / (a+s)) ≤ 1 ∧
    1 - D * (max (1-s) 0 / (a+s)) ≤ (1+D)^2 / D * (s-crossing a D) := by
  have hD' := ha.trans_le hD
  have hs' := (crossing_range ha hD).1.trans hs
  have h := (div_le_iff₀ (by positivity : 0 < 1+D)).mp hs
  have hp : 0 < a+s := by positivity
  have hh : D ≤ (a+s) * (1+D) := by nlinarith
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    rw [mul_max_of_nonneg _ _ hD'.le]
    exact max_le (by linarith) (by linarith)
  have he : (1+D) * (s - crossing a D) = (a+s) - D*(1-s) := by
    unfold crossing
    field_simp
    ring
  have hb : 1 - D * (max (1-s) 0 / (a+s)) ≤
      (1+D) * (s - crossing a D) / (a+s) := by
    rw [he,← mul_div_assoc,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hD'.le) _
  apply hb.trans
  rw [div_le_iff₀ hp,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hD']
  have hh' := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (show 0 ≤ 1+D by positivity) (sub_nonneg.mpr hs))
  linarith only [hh']

theorem after_halt (ha : 0 < a) (hd : 0 < d) (hD : a ≤ √d) (hn : 0 < n)
    (hi : halt a d n ≤ i) :
    |1 - d * rate a (i/n)| ≤ price d / n * ((i:ℝ)+1-halt a d n) := by
  let D := √d
  let x := crossing a D
  have hn' : 0 < (n:ℝ) := by positivity
  have hx : 0 ≤ x := (crossing_range ha hD).1
  have hx' : x ≤ i/n := by
    rw [le_div_iff₀ hn']
    exact (Nat.le_ceil _).trans (by exact_mod_cast hi)
  have he : i/(n:ℝ)-x ≤ ((i:ℝ)+1-halt a d n)/n := by
    have H : (halt a d n:ℝ) < x*n + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith
  obtain ⟨hl,hu⟩ := ratio_bounds ha hD hx'
  let r := max (1 - (i:ℝ)/n) 0 / (a + i/n)
  have hD' : 0 < D := Real.sqrt_pos_of_pos hd
  have hr : 0 ≤ D*r := mul_nonneg hD'.le (div_nonneg (le_max_right _ _) (by positivity))
  have hr' : D*r ≤ 1 := hl
  have h : d * rate a (i/n) = (D*r)^2 := by rw [mul_pow,Real.sq_sqrt hd.le]; rfl
  rw [h,abs_of_nonneg (by nlinarith : 0 ≤ 1-(D*r)^2)]
  calc
    _ ≤ 2*(1-D*r) := by nlinarith [sq_nonneg (1-D*r)]
    _ ≤ 2*((1+D)^2/D * ((i:ℝ)/n - x)) := by gcongr
    _ ≤ 2*((1+D)^2/D * (((i:ℝ)+1-halt a d n)/n)) := by gcongr
    _ = _ := by unfold price D; ring

end TruthMines.Results.NikodymNeighborhoods.Uniform
