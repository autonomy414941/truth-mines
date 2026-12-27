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

private theorem near_sin {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ π/2) (hs : sin x ≤ 7/90) :
    997/1000*x ≤ sin x := by
  have h := (Real.mul_le_sin hx hu).trans hs
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
  have hh : x ≤ 13/100 := by linarith [pi_lt_d2]
  nlinarith [Real.sin_ge_sub_cube hx,
    mul_nonneg hx (show 0 ≤ 169/10000 - x^2 by nlinarith)]


private theorem angle_le {x y z s : ℝ} (hs : 0 ≤ s)
    (he : (9/10)^2 * (x^2+y^2+z^2) ≤ s^2) (a b c : ℝ)
    (h : a^2+b^2+c^2 ≤ (561/200)^2) :
    (9/10)*(a*x+b*y+c*z) ≤ 561/200 * s := by
  have hl : (a*x+b*y+c*z)^2 ≤ (561/200)^2 * (x^2+y^2+z^2) := by
    calc
      _ ≤ (a^2+b^2+c^2)*(x^2+y^2+z^2) := by
        nlinarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  nlinarith only [he,hl,hs]

def slope (L s : ℝ) (m u v : ℕ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a^2+b^2+c^2 ≤ (561/200)^2 →
    a*m+4*b*(u+1:ℝ)+4*c*v ≤ 8*L*arsinh s

set_option maxHeartbeats 500000 in
theorem dispersion {L x y z s : ℝ} (hL : 256 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : x ≤ π/2) (hY : y ≤ π/2) (hZ : z ≤ π/2) (hs : 0 ≤ s)
    (he : (9/10)^2 * (sin x^2+sin y^2+sin z^2) ≤ s^2)
    (m u v : ℕ) (hm : 8*L*x=π*m) (hu : 2*L*y=π*(u+1:ℝ)) (hv : 2*L*z=π*v) :
    L/2 ≤ 8*L*arsinh s ∨ slope L s m u v := by
  have lp : 0 < L := by linarith
  by_cases hh : s ≤ 7/100
  · right
    intro a b c ha hb hc hq
    have h₁ := mul_le_mul_of_nonneg_left
      (near_sin hx hX (by nlinarith [sq_nonneg (sin y),sq_nonneg (sin z)])) ha
    have h₂ := mul_le_mul_of_nonneg_left
      (near_sin hy hY (by nlinarith [sq_nonneg (sin x),sq_nonneg (sin z)])) hb
    have h₃ := mul_le_mul_of_nonneg_left
      (near_sin hz hZ (by nlinarith [sq_nonneg (sin x),sq_nonneg (sin y)])) hc
    have ht : (9/10)*(997/1000)^2*(a*x+b*y+c*z) ≤ 561/200*arsinh s := by
      linarith only [h₁,h₂,h₃,angle_le hs he a b c hq,small_arsinh hs hh]
    have h₄ := mul_le_mul_of_nonneg_left ht lp.le
    let w := a*m+4*b*(u+1:ℝ)+4*c*v
    have heq : 8*L*(a*x+b*y+c*z) = π*w := by
      unfold w
      linear_combination a*hm + 4*b*hu + 4*c*hv
    have hn : 0 ≤ w := by unfold w; positivity
    change w ≤ _
    linarith only [h₄,heq,hn,mul_le_mul_of_nonneg_right pi_gt_d2.le hn]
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

private theorem lower_exp (n m : ℕ) (y : ℝ) (hy : -1 ≤ y) {t u : ℝ}
    (ht : t=n*1+m*y) (hu : (1:ℝ) ≤ u*((2718/1000)^n*(1+y)^m)) (hp : 0 ≤ u) :
    exp (-t) ≤ u := by
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (show 2718/1000 ≤ exp 1 by linarith [exp_one_gt_d9]) n
  have hb := pow_le_pow_left₀ (by linarith : 0 ≤ 1+y)
    (show 1+y ≤ exp y by linarith [Real.add_one_le_exp y]) m
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos t),ht,exp_add,exp_nat_mul,exp_nat_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (pow_nonneg (by linarith) m) (by positivity)) hp)

def axial : ℕ → ℝ
  | 0 => 1/72000
  | 1 => 1/96000
  | k+2 => (21/100)^k/230000

def secondary (n : ℕ) : ℝ := if n=0 then 0 else (1/1700)^n

def atZero (k : ℕ) : ℝ := if k=0 then 1 else 0

def major {L : ℕ} (i : Code L) : ℝ :=
  (axial (long i) * (1/8000)^main i * atZero (other i)) +
  ((1/2)^long i * (1/1700)^main i * secondary (other i) / 1700)

private theorem major_nonneg {L : ℕ} (i : Code L) : 0 ≤ major i := by
  have h : 0 ≤ axial (long i) := by unfold axial; split <;> positivity
  unfold major secondary atZero
  split <;> positivity

theorem on_axis {m u : ℕ} {L s : ℝ} (h : slope L s m u 0) :
    exp (-(8*L*arsinh s)) ≤ axial m * (1/8000)^u := by
  have h₀ : exp (-9) ≤ 1/8000 :=
    lower_exp 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases m with _|_|k
  · have hn : exp (-(56/5)) ≤ 1/72000 :=
      lower_exp 11 2 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht := h 0 (14/5) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at ht
    apply le_trans (b := exp (-(56/5)+u*(-9)))
    · exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) u])
    rw [exp_add,exp_nat_mul,axial]
    gcongr
  · have hn : exp (-(23/2)) ≤ 1/96000 :=
      lower_exp 11 5 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht := h (7/10) (27/10) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at ht
    apply le_trans (b := exp (-(23/2)+u*(-9)))
    · exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) u])
    rw [exp_add,exp_nat_mul,axial]
    gcongr
  · have hn : exp (-(62/5)) ≤ 1/230000 :=
      lower_exp 12 2 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hq : exp (-(8/5)) ≤ 21/100 :=
      lower_exp 2 4 (-1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht := h (8/5) (23/10) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at ht
    apply le_trans (b := exp (k*(-(8/5))+(-(62/5))+u*(-9)))
    · exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) u])
    rw [exp_add,exp_add,exp_nat_mul,exp_nat_mul,axial,div_eq_mul_one_div _ 230000]
    gcongr

theorem off_axis {m u v : ℕ} {L s : ℝ} (h : slope L s m u v) :
    exp (-(8*L*arsinh s)) ≤ (1/2)^m * (1/1700)^u * (1/1700)^v / 1700 := by
  have ha : exp (-(4/5)) ≤ 1/2 :=
    lower_exp 1 1 (-1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb : exp (-(15/2)) ≤ 1/1700 :=
    lower_exp 7 2 (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht := h (4/5) (15/8) (15/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply le_trans (b := exp (m*(-(4/5))+u*(-(15/2))+v*(-(15/2))+(-(15/2))))
  · exact exp_le_exp.mpr (by linarith)
  simp only [exp_add,exp_nat_mul]
  rw [div_eq_mul_one_div _ 1700]
  gcongr

theorem majorant {L : ℕ} (hL : 256 ≤ L) (i : Code L) {s : ℝ} (hs : 0 ≤ s)
    (he : (9/10)^2 * stiffness i ≤ s^2) :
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
  · exact le_add_of_nonneg_of_le (major_nonneg _) (exp_le_exp.mpr (neg_le_neg h))
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  rcases eq_or_ne (other i) 0 with hv|hv
  · rw [hv] at h
    simpa [major, secondary,atZero,hv] using on_axis h
  simpa [major, secondary,atZero,hv] using off_axis h


theorem signed_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : D n, f (mag i)) = f 0 + 2*∑ j ∈ range n, f (j+1) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (j+1))]
  simp only [D,Fintype.sum_option,Fintype.sum_prod_type,mag,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

private theorem geom (n : ℕ) (q : ℝ) (h₁ : 0 ≤ q) (h₂ : q < 1) :
    ∑ j ∈ range n, q^j ≤ 1/(1-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  linarith [geom_sum_mul q n,show 0 ≤ q^n by positivity]

private theorem one_sided (n : ℕ) (q : ℝ) (h₁ : 0 ≤ q) (h₂ : q < 1) :
    ∑ j : Fin n, q^j.val ≤ 1/(1-q) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => q^i)]
  exact geom n q h₁ h₂

theorem axial_sum (n : ℕ) :
    ∑ i : D n, axial (mag i) ≤ 1/72000 + 2*(1/96000 + 1/230000*100/79) := by
  rw [signed_sum,axial]
  rcases n with _|n
  · norm_num
  rw [sum_range_succ']
  simp only [axial,← sum_div]
  linarith [geom n (21/100) (by norm_num) (by norm_num)]

theorem secondary_sum (n : ℕ) :
    ∑ i : D n, secondary (mag i) ≤ 2/1699 := by
  rw [signed_sum]
  simp only [secondary,Nat.succ_ne_zero,↓reduceIte,pow_succ,← sum_mul,zero_add]
  linarith [geom n (1/1700) (by norm_num) (by norm_num)]

private theorem geometric (L : ℕ) : ∑ i : Code L, major i ≤ 383/1000000 := by
  have ha := axial_sum (4*L)
  have hb := one_sided L (1/8000) (by norm_num) (by norm_num)
  have hc : (∑ i : D L, atZero (mag i)) = 1 := by
    rw [signed_sum L atZero]
    simp [atZero]
  have hd : (∑ i : D (4*L), (1/2:ℝ)^mag i) ≤ 3 := by
    rw [signed_sum (4*L) (fun v => (1/2:ℝ)^v)]
    simp only [pow_succ,pow_zero,← sum_mul]
    linarith [geom (4*L) (1/2) (by norm_num) (by norm_num)]
  have he := one_sided L (1/1700) (by norm_num) (by norm_num)
  have hf := secondary_sum L
  have hn : 0 ≤ ∑ i : D (4*L), axial (mag i) := by
    apply sum_nonneg
    intro i _
    unfold axial
    split <;> positivity
  have hm : 0 ≤ ∑ i : D L, secondary (mag i) := by
    apply sum_nonneg
    intro i _
    unfold secondary
    split <;> positivity
  calc
    _ = 8*((∑ i : D (4*L), axial (mag i)) * (∑ i : Fin L, (1/8000:ℝ)^i.val) +
      (∑ i : D (4*L), (1/2:ℝ)^mag i) * (∑ i : Fin L, (1/1700:ℝ)^i.val) *
        (∑ i : D L, secondary (mag i)) / 1700) := by
      simp only [Code,major,long,main,other,Fintype.sum_prod_type,sum_add_distrib,
        ← sum_div,← mul_sum,← sum_mul,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_ofNat,hc]
      ring
    _ ≤ 8*((1/72000 + 2*(1/96000 + 1/230000*100/79)) * (1/(1-1/8000)) +
        3 * (1/(1-1/1700)) * (2/1699) / 1700) := by gcongr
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
    (hs : ∀ i ∈ S, 0 ≤ s i) (he : ∀ i ∈ S, (9/10)^2 * stiffness i ≤ (s i)^2) :
    total S s ≤ 384/1000000 := by
  calc
    _ ≤ ∑ i ∈ S, (major i + exp (-((L:ℝ)/2))) :=
      sum_le_sum fun i hi =>
        (modeLoss_le (exp_pos _).le).trans (majorant hl i (hs i hi) (he i hi))
    _ ≤ ∑ i : Code L, (major i + exp (-((L:ℝ)/2))) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      exact add_nonneg (major_nonneg i) (exp_pos _).le
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      linarith [geometric L,high L hl]

theorem with_error (L : ℕ) (hl : 256 ≤ L) (S : Finset (Code L)) (s : Code L → ℝ)
    (hs : ∀ i ∈ S, 0 ≤ s i) (he : ∀ i ∈ S, (9/10)^2 * stiffness i ≤ (s i)^2)
    {x : ℝ} (hx : 0 < x) (h : Real.log x ≤ total S s + 11/1000000) :
    x ≤ 2501/2500 := by
  have h' : 1 - Real.log x ≤ x⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hx),
      Real.log_inv x]
  have h'' : 1-395/1000000 ≤ x⁻¹ := by linarith [three_trace L hl S s hs he]
  rw [← one_div,le_div_iff₀ hx] at h''
  linarith

end
end AnisotropicMargin

