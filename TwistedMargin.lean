module
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Uniform free margin on the twisted box of aspect four

The longitudinal index is m and the two short indices have maximum
absolute value r. In units of π/ℓ the short momenta are integers, with
at least one odd. We include extra modes by allowing all nonzero pairs.
-/
@[expose] public section
namespace TwistedMargin
open Real Finset
noncomputable section

private theorem small_arsinh {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/8) :
    99/100*s ≤ arsinh s := by
  rcases eq_or_lt_of_le hs with hx|hx
  · subst s; simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope arsinh
    (fun x => (√(1+x^2))⁻¹) hx continuous_arsinh.continuousOn
    (fun x _ => hasDerivAt_arsinh x)
  simp only [arsinh_zero, sub_zero] at he
  have h : √(1 + c^2) ≤ 100/99 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [hc.1, hc.2]
  rw [← le_div_iff₀ hx, ← he, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private theorem near_sin {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/2) (hs : sin x ≤ 1/8) :
    99/100*x ≤ sin x := by
  have h := (Real.mul_le_sin hx hu).trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
  have hh : x ≤ 1/5 := by linarith [pi_lt_d2]
  nlinarith [Real.sin_ge_sub_cube hx,
    mul_nonneg hx (show 0 ≤ 1/25 - x^2 by nlinarith)]

theorem dispersion {L x y s : ℝ} (hL : 256 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x ≤ π/2) (hY : y ≤ π/2) (hs : 0 ≤ s) (hsq : sin x ^ 2 + sin y ^ 2 ≤ s^2)
    (m r : ℕ) (hm : 8*L*x=π*m) (hr : 2*L*y=π*r) :
    L/2 ≤ 8*L*arsinh s ∨ (m : ℝ)+11*r ≤ 8*L*arsinh s := by
  have lp : 0 < L := by linarith
  by_cases hu : s ≤ 1/8
  · right
    have ha := near_sin hx hX (by nlinarith [sq_nonneg (sin y)])
    have hb := near_sin hy hY (by nlinarith [sq_nonneg (sin x)])
    have hc : 4*sin x + 9*sin y ≤ 10*s := by
      nlinarith [sq_nonneg (9*sin x-4*sin y), sq_nonneg s]
    have ht : (99/100)^2*(4*x+9*y) ≤ 10*arsinh s := by
      linarith [small_arsinh hs hu]
    have h1 := mul_le_mul_of_nonneg_left ht lp.le
    have h2 := mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α:=ℝ) m)
    have h3 := mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α:=ℝ) r)
    linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) r]
  · left
    have h := (small_arsinh (s:=1/8) (by norm_num) le_rfl).trans
      (arsinh_le_arsinh.mpr (le_of_not_ge hu))
    nlinarith

abbrev Code := Fin 16 × ℕ × ℕ × ℕ

def major (i : Code) : ℝ :=
  (2/5:ℝ)^i.2.1 * (1/58000:ℝ)^i.2.2.1 * (1/58000:ℝ)^i.2.2.2 / 58000

def logFactor (a : ℝ) : ℝ := 2 * log ((1 + exp (-a)) / (1 - exp (-a)))

private theorem logFactor_le {a : ℝ} (h : exp (-a) ≤ 1/1000) :
    logFactor a ≤ 401/100 * exp (-a) := by
  have hp := exp_pos (-a)
  have hd : 0 < 1 - exp (-a) := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1 + exp (-a)) hd)
  unfold logFactor
  have hq : (1 + exp (-a)) / (1 - exp (-a)) ≤ 1 + 401/200 * exp (-a) := by
    rw [div_le_iff₀ hd]
    nlinarith
  linarith

theorem majorant {L a : ℝ} (hL : 256 ≤ L) (i : Code)
    (ha : L/2 ≤ a ∨ (i.2.1:ℝ) + 11*((i.2.2.1:ℝ)+i.2.2.2+1) ≤ a) :
    logFactor a ≤ 401/100 * (major i + exp (-(L/2))) := by
  have h11 : exp (-11) ≤ 1/58000 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have ht := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 11
    rw [← Real.exp_nat_mul] at ht
    norm_num at ht
    linarith
  have h1 : exp (-1) ≤ 2/5 := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have hm : 0 ≤ major i := by unfold major; positivity
  have hh : exp (-a) ≤ 1/1000 := by
    have hle : 11 ≤ a := by
      rcases ha with h|h <;> linarith [Nat.cast_nonneg (α:=ℝ) i.2.1,
        Nat.cast_nonneg (α:=ℝ) i.2.2.1, Nat.cast_nonneg (α:=ℝ) i.2.2.2]
    linarith [(Real.exp_le_exp.mpr (neg_le_neg hle))]
  apply (logFactor_le hh).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases ha with h|h
  · exact le_add_of_nonneg_of_le hm (Real.exp_le_exp.mpr (neg_le_neg h))
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  calc
    _ ≤ exp (↑i.2.1 * (-1) + ↑i.2.2.1 * (-11) + ↑i.2.2.2 * (-11) + (-11)) :=
      exp_le_exp.mpr (by linarith)
    _ ≤ major i := by
      simp only [exp_add, exp_nat_mul, major]
      rw [div_eq_mul_one_div _ 58000]
      gcongr

def box (L : ℕ) : Finset Code :=
  univ ×ˢ range (4*L+1) ×ˢ range (L+1) ×ˢ range (L+1)

private theorem major_sum (L : ℕ) :
    ∑ i ∈ box L, major i ≤ 461/1000000 := by
  have ha : ∑ m ∈ range (4*L+1), (2/5:ℝ)^m ≤ 5/3 := by
    linarith [geom_sum_mul (2/5:ℝ) (4*L+1), show (0:ℝ) ≤ (2/5:ℝ)^(4*L+1) by positivity]
  have hb : ∑ u ∈ range (L+1), (1/58000:ℝ)^u ≤ 58000/57999 := by
    linarith [geom_sum_mul (1/58000:ℝ) (L+1), show (0:ℝ) ≤ (1/58000:ℝ)^(L+1) by positivity]
  calc
    _ = 16 * ((∑ m ∈ range (4*L+1), (2/5:ℝ)^m) *
        (∑ u ∈ range (L+1), (1/58000:ℝ)^u) *
        (∑ u ∈ range (L+1), (1/58000:ℝ)^u) / 58000) := by
      simp only [box, major, sum_product, ← sum_div, ← mul_sum, ← sum_mul, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ 16 * (5/3 * (58000/57999) * (58000/57999) / 58000) := by gcongr
    _ ≤ _ := by norm_num

private theorem high_sum (L : ℕ) (hl : 256 ≤ L) :
    (box L).card * exp (-((L:ℝ)/2)) ≤ 1/1000000 := by
  have h : (256:ℝ) ≤ L := by exact_mod_cast hl
  have lp : (0:ℝ) < L := by linarith
  have he : ((L:ℝ)/48)^24 ≤ exp (L/2) := by
    have ha : (L:ℝ)/48 ≤ exp (L/48) := by linarith [Real.add_one_le_exp ((L:ℝ)/48)]
    have ht := pow_le_pow_left₀ (by positivity) ha 24
    rw [← Real.exp_nat_mul] at ht
    convert ht using 2
    norm_num
    ring
  have hc : ((box L).card : ℝ) ≤ 320*(L:ℝ)^3 := by
    simp only [box, card_product, card_range, card_univ, Fintype.card_fin]
    push_cast
    calc
      _ ≤ 16 * (5*(L:ℝ) * ((2*(L:ℝ))*(2*(L:ℝ)))) := by gcongr <;> linarith
      _ = _ := by ring
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hs := pow_le_pow_left₀ (by norm_num) h 21
  have ht := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ (L:ℝ)^3 by positivity)
  linarith [show 0 ≤ (L:ℝ)^3 by positivity]

def halfLong (L : ℕ) (i : Code) : ℝ := π*i.2.1/(8*L)
def halfShort (L : ℕ) (i : Code) : ℝ := π*(i.2.2.1+i.2.2.2+1)/(2*L)

def mode (L : ℕ) (i : Code) (z : ℝ) :=
  8*(L:ℝ)*arsinh (√(sin (halfLong L i)^2 + sin (halfShort L i)^2 + sin z ^ 2))

/-- Each shell of radius r has 8r signed short pairs. For each there
are at most two signs of the long momentum. A code consists of the
16 choices, its absolute long index, and u,v with u+v+1=r.
The other short momentum z can be arbitrary. -/
theorem free_margin (L : ℕ) (hl : 256 ≤ L) (S : Finset Code) (z : Code → ℝ)
    (hs : S ⊆ box L) (hr : ∀ i ∈ S, i.2.2.1+i.2.2.2+1 ≤ L) :
    ∑ i ∈ S, logFactor (mode L i (z i)) ≤ 19/10000 := by
  have h : (256:ℝ) ≤ L := by exact_mod_cast hl
  have lp : (0:ℝ) < L := by linarith
  have hmode (i : Code) (hi : i ∈ S) :
      logFactor (mode L i (z i)) ≤ 401/100 * (major i + exp (-((L:ℝ)/2))) := by
    apply majorant h
    have hm : (i.2.1:ℝ) ≤ 4*L := by
      have hh := hs hi
      simp only [box, mem_product, mem_range] at hh
      exact_mod_cast Nat.le_of_lt_succ hh.2.1
    have hy : (i.2.2.1:ℝ)+i.2.2.2+1 ≤ L := by exact_mod_cast hr i hi
    unfold mode
    have hx : halfLong L i ≤ π/2 := by
      unfold halfLong
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    have hz : halfShort L i ≤ π/2 := by
      unfold halfShort
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    have ht := dispersion h (by unfold halfLong; positivity) (by unfold halfShort; positivity)
      hx hz (Real.sqrt_nonneg (sin (halfLong L i)^2 + sin (halfShort L i)^2 + sin (z i)^2))
      (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (sin (z i))])
      i.2.1 (i.2.2.1+i.2.2.2+1)
      (by unfold halfLong; field_simp) (by unfold halfShort; push_cast; field_simp)
    push_cast at ht
    exact ht
  calc
    _ ≤ ∑ i ∈ S, 401/100 * (major i + exp (-((L:ℝ)/2))) := sum_le_sum hmode
    _ ≤ ∑ i ∈ box L, 401/100 * (major i + exp (-((L:ℝ)/2))) :=
      sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold major; positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith [major_sum L, high_sum L hl]


/-- A finite-volume error budget in log units. -/
theorem with_remainder (L : ℕ) (hl : 256 ≤ L) (S : Finset Code) (z : Code → ℝ)
    (hs : S ⊆ box L) (hr : ∀ i ∈ S, i.2.2.1+i.2.2.2+1 ≤ L)
    {R : ℝ} (hR : R ≤ 9/100000) :
    exp (R + ∑ i ∈ S, logFactor (mode L i (z i))) ≤ 1 + 1/500 := by
  rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 1+1/500)]
  linarith [free_margin L hl S z hs hr,
    one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1+1/500)]


/-- Encode the perimeter of the square at radius u+v+1 in four rotated
half-open faces. The sign bit for the long index discards the duplicate
zero and Nyquist endpoint. -/
def other (i : Code) : ℕ :=
  if i.1.val % 2 = 0 then i.2.2.1 else i.2.2.2 + 1

def radius (i : Code) := i.2.2.1 + i.2.2.2 + 1

def momenta (L : ℕ) : Finset Code :=
  (box L).filter fun i =>
    radius i ≤ L ∧
    (i.1.val < 8 ∨ (0 < i.2.1 ∧ i.2.1 < 4*L)) ∧
    (radius i < L ∨
      (i.1.val / 2 % 4 = 0 ∧ other i ≠ L) ∨ (i.1.val / 2 % 4 = 1)) ∧
    (radius i % 2 = 1 ∨ other i % 2 = 1)

def projectedFreeLog (L : ℕ) : ℝ :=
  ∑ i ∈ momenta L, logFactor (mode L i (π*other i/(2*L)))

theorem projectedFreeLog_le (L : ℕ) (hl : 256 ≤ L) :
    projectedFreeLog L ≤ 19/10000 :=
  free_margin L hl _ _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2.1)

end
end TwistedMargin
