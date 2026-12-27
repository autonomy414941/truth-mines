module
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A uniform three-trace margin with two independent polarization speeds

The short momenta in units of π/R are the nonzero pairs with at least one
odd coordinate. Enlarge the sum by including the other nonzero pairs,
four choices of dominant signed coordinate, and the full signed interval
for the other short component. Each longitudinal or secondary zero occurs
only once per choice. No comparison between the two polarizations is needed.
-/

@[expose] public section
namespace AnisotropicMargin
open Real Finset
noncomputable section
set_option autoImplicit false

private theorem small_arsinh {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 7/100) :
    997/1000*s ≤ arsinh s := by
  rcases eq_or_lt_of_le hs with hx|hx
  · subst s; simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope arsinh
    (fun x => (√(1+x^2))⁻¹) hx continuous_arsinh.continuousOn
    (fun x _ => hasDerivAt_arsinh x)
  simp only [arsinh_zero,sub_zero] at he
  have h : √(1+c^2) ≤ 1000/997 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by nlinarith [hc.1,hc.2]⟩
  rw [← le_div_iff₀ hx,← he,← one_div]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private theorem near_sin {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/2) (hs : sin x ≤ 7/97) :
    997/1000*x ≤ sin x := by
  have h := (Real.mul_le_sin hx hu).trans hs
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
  have hh : x ≤ 13/100 := by linarith [pi_lt_d2]
  nlinarith [Real.sin_ge_sub_cube hx,
    mul_nonneg hx (show 0 ≤ 169/10000 - x^2 by nlinarith)]

private theorem angle_le {x y z s : ℝ} (hs : 0 ≤ s)
    (he : (97/100)^2 * (x^2+y^2+z^2) ≤ s^2) :
    (97/100)*(34/5*x+45/2*y+5*z) ≤ 241/10 * s := by
  nlinarith [sq_nonneg (34/5*y-45/2*x),sq_nonneg (34/5*z-5*x),
    sq_nonneg (45/2*z-5*y),sq_nonneg x,sq_nonneg y,sq_nonneg z]

set_option maxHeartbeats 500000 in
theorem dispersion {L x y z s : ℝ} (hL : 256 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : x ≤ π/2) (hY : y ≤ π/2) (hZ : z ≤ π/2) (hs : 0 ≤ s)
    (he : (97/100)^2 * (sin x^2+sin y^2+sin z^2) ≤ s^2)
    (m u v : ℕ) (hm : 8*L*x=π*m) (hu : 2*L*y=π*(u+1:ℝ)) (hv : 2*L*z=π*v) :
    L/2 ≤ 8*L*arsinh s ∨
      17/20*m+45/4*(u+1:ℝ)+5/2*v ≤ 8*L*arsinh s := by
  have lp : 0 < L := by linarith
  by_cases hh : s ≤ 7/100
  · right
    have ha := near_sin hx hX (by nlinarith [sq_nonneg (sin y),sq_nonneg (sin z)])
    have hb := near_sin hy hY (by nlinarith [sq_nonneg (sin x),sq_nonneg (sin z)])
    have hc := near_sin hz hZ (by nlinarith [sq_nonneg (sin x),sq_nonneg (sin y)])
    have ht : (97/100)*(997/1000)^2*(34/5*x+45/2*y+5*z) ≤ 241/10*arsinh s := by
      linarith [angle_le hs he,small_arsinh hs hh]
    have h₁ := mul_le_mul_of_nonneg_left ht lp.le
    have h₂ := mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α:=ℝ) m)
    have h₃ := mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α:=ℝ) u)
    have h₄ := mul_le_mul_of_nonneg_right pi_gt_d2.le (Nat.cast_nonneg (α:=ℝ) v)
    linarith [pi_gt_d2,Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) u,
      Nat.cast_nonneg (α:=ℝ) v]
  · left
    have h := (small_arsinh (s:=7/100) (by norm_num) le_rfl).trans
      (arsinh_le_arsinh.mpr (le_of_not_ge hh))
    nlinarith

abbrev D (n : ℕ) := Option (Fin 2 × Fin n)
def mag {n : ℕ} (i : D n) : ℕ :=
  match i with
  | none => 0
  | some (_,j) => j.val+1

abbrev Code (L : ℕ) := Fin 2 × Fin 4 × D (4*L) × Fin L × D L

def long {L : ℕ} (i : Code L) := mag i.2.2.1
def main {L : ℕ} (i : Code L) := i.2.2.2.1.val
def other {L : ℕ} (i : Code L) := mag i.2.2.2.2

def longAngle {L : ℕ} (i : Code L) := π*long i/(8*L)
def mainAngle {L : ℕ} (i : Code L) := π*(main i+1:ℝ)/(2*L)
def otherAngle {L : ℕ} (i : Code L) := π*other i/(2*L)

def stiffness {L : ℕ} (i : Code L) :=
  sin (longAngle i)^2 + sin (mainAngle i)^2 + sin (otherAngle i)^2

def major {L : ℕ} (i : Code L) :=
  (44/100:ℝ)^long i * (1/74000:ℝ)^main i * (9/100:ℝ)^other i / 74000

private theorem exp_bounds :
    exp (-(17/20)) ≤ 44/100 ∧ exp (-(45/4)) ≤ 1/74000 ∧ exp (-(5/2)) ≤ 9/100 := by
  simp only [exp_neg,← one_div]
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ (exp_pos _),show (17/20:ℝ)=1+(-3/20) by norm_num,exp_add]
    nlinarith [exp_one_gt_d9, Real.add_one_le_exp (-3/20)]
  · rw [div_le_iff₀ (exp_pos _),show (45/4:ℝ)=(11:ℕ)*1+1/4 by norm_num,exp_add,exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 11
    nlinarith [Real.add_one_le_exp (1/4)]
  · rw [div_le_iff₀ (exp_pos _),show (5/2:ℝ)=(2:ℕ)*1+(2:ℕ)*(1/4) by norm_num,
      exp_add,exp_nat_mul,exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4)
      (show (5:ℝ)/4 ≤ exp (1/4) by linarith [Real.add_one_le_exp (1/4)]) 2
    have he := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2
    nlinarith

theorem majorant {L : ℕ} (hL : 256 ≤ L) (i : Code L) {s : ℝ} (hs : 0 ≤ s)
    (he : (97/100)^2 * stiffness i ≤ s^2) :
    exp (-(8*L*arsinh s)) ≤ major i + exp (-((L:ℝ)/2)) := by
  have lp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hm {k : ℕ} (j : D k) : mag j ≤ k := by
    cases j with
    | none => simp [mag]
    | some a => exact Nat.succ_le_of_lt a.2.isLt
  have h₁ : (long i:ℝ) ≤ 4*L := by exact_mod_cast hm i.2.2.1
  have h₂ : (main i:ℝ)+1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt i.2.2.2.1.isLt
  have h₃ : (other i:ℝ) ≤ L := by exact_mod_cast hm i.2.2.2.2
  have h := dispersion (x := longAngle i) (y := mainAngle i) (z := otherAngle i)
    (L := L) (by exact_mod_cast hL)
    (by unfold longAngle; positivity)
    (by unfold mainAngle; positivity)
    (by unfold otherAngle; positivity)
    (by unfold longAngle; rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos])
    (by unfold mainAngle; rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos])
    (by unfold otherAngle; rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos])
    hs he (long i) (main i) (other i)
    (by unfold longAngle; field_simp)
    (by unfold mainAngle; field_simp)
    (by unfold otherAngle; field_simp)
  rcases h with h|h
  · have hm₀ : 0 ≤ major i := by unfold major; positivity
    exact le_add_of_nonneg_of_le hm₀ (exp_le_exp.mpr (neg_le_neg h))
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  calc
    _ ≤ exp (↑(long i) * (-(17/20)) + ↑(main i)* (-(45/4)) + ↑(other i) * (-(5/2))
          + (-(45/4))) := exp_le_exp.mpr (by linarith)
    _ ≤ major i := by
      obtain ⟨ha,hb,hc⟩ := exp_bounds
      simp only [exp_add,exp_nat_mul,major]
      rw [div_eq_mul_one_div _ 74000]
      gcongr

private theorem two_sided (n : ℕ) (q : ℝ) (h₁ : 0 ≤ q) (h₂ : q < 1) :
    ∑ i : D n, q ^ mag i ≤ (1+q)/(1-q) := by
  have hc : (∑ i : Fin n, q ^ i.val) * (1-q) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => q^i)]
    linarith [geom_sum_mul q n,show 0 ≤ q^n by positivity]
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  simp only [D,Fintype.sum_option,Fintype.sum_prod_type,mag,pow_zero,pow_succ,
    ← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left hc h₁]

theorem geometric (L : ℕ) : ∑ i : Code L, major i ≤ 334/1000000 := by
  have ha := two_sided (4*L) (44/100) (by norm_num) (by norm_num)
  have hb : (∑ i : Fin L, (1/74000:ℝ)^i.val) ≤ 74000/73999 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1/74000:ℝ)^i)]
    linarith [geom_sum_mul (1/74000:ℝ) L,show (0:ℝ) ≤ (1/74000)^L by positivity]
  have hc := two_sided L (9/100) (by norm_num) (by norm_num)
  calc
    _ = 2*(4*((∑ i : D (4*L), (44/100:ℝ)^mag i) *
        (∑ i : Fin L, (1/74000:ℝ)^i.val) * (∑ i : D L, (9/100:ℝ)^mag i) / 74000)) := by
      simp only [Code,major,long,main,other,Fintype.sum_prod_type,← sum_div,← mul_sum,
        ← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring
    _ ≤ 2*(4*((1+44/100)/(1-44/100)*(74000/73999)*((1+9/100)/(1-9/100))/74000)) := by
      gcongr
    _ ≤ _ := by norm_num

private theorem high (L : ℕ) (hl : 256 ≤ L) :
    Fintype.card (Code L) * exp (-((L:ℝ)/2)) ≤ 1/1000000 := by
  have h : (256:ℝ) ≤ L := by exact_mod_cast hl
  have lp : (0:ℝ) < L := by linarith
  have he : ((L:ℝ)/48)^24 ≤ exp (L/2) := by
    have ha : (L:ℝ)/48 ≤ exp (L/48) := by linarith [Real.add_one_le_exp ((L:ℝ)/48)]
    have ht := pow_le_pow_left₀ (by positivity) ha 24
    rw [← Real.exp_nat_mul] at ht
    convert ht using 2
    norm_num
    ring
  have hc : (Fintype.card (Code L) : ℝ) ≤ 320*(L:ℝ)^3 := by
    simp only [Code,D,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    push_cast
    calc
      _ ≤ 2*(4*((9*(L:ℝ))*(L*(3*(L:ℝ))))) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [show 0 ≤ (L:ℝ)^3 by positivity]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hs := pow_le_pow_left₀ (by norm_num) h 21
  have ht := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ (L:ℝ)^3 by positivity)
  linarith [show 0 ≤ (L:ℝ)^3 by positivity]

def modeLoss (q : ℝ) := Real.log ((1+q)^2/(1+q+q^2))

theorem modeLoss_le {q : ℝ} (hq : 0 ≤ q) : modeLoss q ≤ q := by
  apply (Real.log_le_sub_one_of_pos
    (show 0 < (1+q)^2/(1+q+q^2) by positivity)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  nlinarith [show 0 ≤ q^3 by positivity]

def total {L : ℕ} (S : Finset (Code L)) (s : Code L → ℝ) :=
  ∑ i ∈ S, modeLoss (exp (-(8*L*arsinh (s i))))

theorem three_trace (L : ℕ) (hl : 256 ≤ L) (S : Finset (Code L)) (s : Code L → ℝ)
    (hs : ∀ i ∈ S, 0 ≤ s i) (he : ∀ i ∈ S, (97/100)^2 * stiffness i ≤ (s i)^2) :
    total S s ≤ 335/1000000 := by
  calc
    _ ≤ ∑ i ∈ S, (major i + exp (-((L:ℝ)/2))) :=
      sum_le_sum fun i hi =>
        (modeLoss_le (exp_pos _).le).trans (majorant hl i (hs i hi) (he i hi))
    _ ≤ ∑ i : Code L, (major i + exp (-((L:ℝ)/2))) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      unfold major
      positivity
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      linarith [geometric L,high L hl]

theorem with_error (L : ℕ) (hl : 256 ≤ L) (S : Finset (Code L)) (s : Code L → ℝ)
    (hs : ∀ i ∈ S, 0 ≤ s i) (he : ∀ i ∈ S, (97/100)^2 * stiffness i ≤ (s i)^2)
    {x : ℝ} (hx : 0 < x) (h : Real.log x ≤ total S s + 6/100000) :
    x ≤ 2501/2500 := by
  have h' : 1 - Real.log x ≤ x⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hx),
      Real.log_inv x]
  have h'' : 1-395/1000000 ≤ x⁻¹ := by linarith [three_trace L hl S s hs he]
  rw [← one_div,le_div_iff₀ hx] at h''
  linarith

end
end AnisotropicMargin

