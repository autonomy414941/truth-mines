module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Accumulation of local two-loop errors

The estimates are conditional on the nonlinear recurrence. In particular
the coefficient of the inverse coupling is an input. A bounded shift of
the coupling can absorb a difference of successive finite parts.
-/

@[expose] public section
namespace TwoLoopTransport
open Real Finset
noncomputable section

def potential (a c x : ℝ) := x/a - c / a^2 * log x

def budget (a c M B K : ℝ) := (K + c/a * (M+B+K))/a

def weight (a c : ℝ) := (1+c/a)/a

/-- The reciprocal difference pays for the error of the logarithm rule. -/
theorem log_remainder {s t : ℝ} (ht : 0 < t) (hle : t ≤ s) :
    |log s - log t - (s-t)/s| ≤ (s-t)*(1/t-1/s) := by
  have hs := ht.trans_le hle
  rw [← Real.log_div hs.ne' ht.ne']
  have h₁ := Real.one_sub_inv_le_log_of_pos (div_pos hs ht)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [inv_div] at h₁
  rw [abs_of_nonneg]
  · calc
      _ ≤ s/t-1-(s-t)/s := by gcongr
      _ = _ := by field_simp
  · rw [sub_nonneg]
    convert h₁ using 1
    field_simp

theorem inv_sq_cost {s t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (h : d ≤ s-t) :
    d/s^2 ≤ 1/t-1/s := by
  have hle : t ≤ s := by linarith
  have hs := ht.trans_le hle
  calc
    _ ≤ (s-t)/(s*t) := by
      gcongr
      nlinarith
    _ = _ := by field_simp

/-- One step with length u in logarithmic units. -/
theorem step {a c s t u M B K η : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (ht : 1 ≤ t) (hle : t ≤ s) (hm : s-t ≤ M)
    (hb : 0 ≤ B) (hu : 0 ≤ u) (hsize : c*u ≤ B*(s-t))
    (he : |s-t-a*u-c*u/s| ≤ K*(1/t-1/s)+η) :
    |potential a c s - potential a c t - u| ≤
      budget a c M B K * (1/t-1/s) + weight a c * η := by
  have ht' : 0 < t := by linarith
  have hs := ht'.trans_le hle
  have hg : 0 ≤ 1/t-1/s := sub_nonneg.mpr (one_div_le_one_div_of_le ht' hle)
  have e₁ : |s-t-a*u-c*u/s|/s ≤ K*(1/t-1/s)+η :=
    (div_le_self (abs_nonneg _) (ht.trans hle)).trans he
  have e₂ : c*u/s^2 ≤ B*(1/t-1/s) := by
    calc
      _ ≤ B*(s-t)/s^2 := by gcongr
      _ = B*((s-t)/s^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_sq_cost ht' (sub_nonneg.mpr hle) le_rfl) hb
  have e₃ := (log_remainder ht' hle).trans (mul_le_mul_of_nonneg_right hm hg)
  have e₄ : |log s - log t - a*u/s| ≤ (M+B+K)*(1/t-1/s)+η := by
    rw [show log s-log t-a*u/s =
      log s-log t-(s-t)/s + ((s-t-a*u-c*u/s)/s + c*u/s^2) by field_simp; ring]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add e₃ (abs_add_le _ _)).trans ?_
    rw [abs_div, abs_of_pos hs, abs_of_nonneg (show 0 ≤ c*u/s^2 by positivity)]
    linarith
  rw [show potential a c s - potential a c t - u =
      ((s-t-a*u-c*u/s) - c/a*(log s-log t-a*u/s))/a by
        unfold potential; field_simp; ring, abs_div, abs_of_pos ha]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) ha.le).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ c/a by positivity)]
  refine (div_le_div_of_nonneg_right (add_le_add he
    (mul_le_mul_of_nonneg_left e₄ (by positivity))) ha.le).trans ?_
  unfold budget weight
  exact le_of_eq (by ring)


theorem telescope {a c M B K : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hb : 0 ≤ B)
    (x u η : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, 1 ≤ x (i+1) ∧ x (i+1) ≤ x i ∧ x i-x (i+1) ≤ M ∧
      0 ≤ u i ∧ c*u i ≤ B*(x i-x (i+1)) ∧
      |x i-x (i+1)-a*u i-c*u i/x i| ≤ K*(1/x (i+1)-1/x i)+η i) :
    |potential a c (x 0) - potential a c (x n) - ∑ i ∈ range n, u i| ≤
      budget a c M B K * (1/x n-1/x 0) + weight a c * ∑ i ∈ range n, η i := by
  have hsum := sum_range_sub' (fun i => potential a c (x i)) n
  have hrec := sum_range_sub (fun i => 1/x i) n
  rw [← hsum, ← hrec, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨ht, hle, hm, hu, hsize, he⟩ := h i (mem_range.mp hi)
  exact step ha hc ht hle hm hb hu hsize he

/-- A finite counterterm z has already been added to the transported x=b+z,
but the two-loop term in the measured recurrence still uses the raw b. -/
theorem shift_error {s t b a c u d H A η : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hA : 0 ≤ A) (hH : 0 ≤ H) (ht : 0 < t)
    (hd : 0 < d) (hdrop : d ≤ s-t) (hb : 0 < b)
    (hshift : |s-b| ≤ H) (hh : H ≤ b)
    (he : |s-t-a*u-c*u/b| ≤ A/b^2+η) :
    |s-t-a*u-c*u/s| ≤ (4*A+2*c*u*H)/d*(1/t-1/s)+η := by
  have hs : 0 < s := by linarith
  have hx : s ≤ 2*b := by linarith [(abs_le.mp hshift).2]
  have h₂ : A/b^2 ≤ 4*A/s^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show 4*A*b^2 = A*(2*b)^2 by ring]
    gcongr
  have h₃ : |c*u/b-c*u/s| ≤ 2*c*u*H/s^2 := by
    rw [show c*u/b-c*u/s = c*u*(s-b)/(b*s) by field_simp]
    rw [abs_div, abs_of_pos (mul_pos hb hs), abs_mul, abs_of_nonneg (by positivity : 0 ≤ c*u)]
    calc
      _ ≤ c*u*H/((s/2)*s) := by gcongr; linarith
      _ = _ := by field_simp
  rw [show s-t-a*u-c*u/s = s-t-a*u-c*u/b+(c*u/b-c*u/s) by ring]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (4*A+2*c*u*H)/d*(d/s^2)+η := by
      rw [show (4*A+2*c*u*H)/d*(d/s^2) = 4*A/s^2 + 2*c*u*H/s^2 by field_simp]
      linarith
    _ ≤ _ := by gcongr; exact inv_sq_cost ht hd.le hdrop

def first : ℝ := 11/(3*π^2)
def second : ℝ := 17/(3*π^4)

theorem power : second / first^2 = 51/121 := by
  unfold first second
  have hp := pi_pos
  field_simp
  ring

theorem entropy : 4 / first = 12*π^2/11 := by
  unfold first
  have hp := pi_pos
  field_simp
  norm_num

theorem potential_SU2 (x : ℝ) :
    potential first second x = 3*π^2*x/11 - 51/121*log x := by
  unfold potential
  rw [power]
  unfold first
  have hp := pi_pos
  field_simp

def maxDrop (a c u : ℝ) := 2*a*u+c*u

def loss (a c u A H : ℝ) := (4*A+2*c*u*H)/(a*u/2)

/-- The sequences are unrestricted after first exit. No monotonicity of b
or convergence of the finite counterterm x-b is assumed. -/
structure Control (b x : ℕ → ℝ) (a c u A H T q : ℝ) : Prop where
  ha : 0 < a
  hc : 0 ≤ c
  hu : 0 < u
  hA : 0 ≤ A
  hH : 0 ≤ H
  hq : 0 ≤ q
  hq' : q < 1
  hT : 1 + H + maxDrop a c u ≤ T
  hsmall : 4*A ≤ T*(a*u)
  start : T ≤ b 0
  finite : ∀ i, |x i-b i| ≤ H
  localStep : ∀ i, T ≤ b i →
    |x i-x (i+1)-a*u-c*u/b i| ≤ A/(b i)^2 + A*q^i/b i

namespace Control
variable {b x : ℕ → ℝ} {a c u A H T q : ℝ} (h : Control b x a c u A H T q)
include h

theorem large : 1+H ≤ T := by
  have := h.hT
  unfold maxDrop at this
  linarith [mul_pos h.ha h.hu, mul_nonneg h.hc h.hu.le]

theorem bounds (i : ℕ) (hi : T ≤ b i) :
    a*u/2 ≤ x i-x (i+1) ∧ x i-x (i+1) ≤ maxDrop a c u ∧
      T-H-maxDrop a c u ≤ x (i+1) := by
  have h₁ : 1 ≤ b i := by linarith [h.large, h.hH]
  have hb : 0 < b i := by linarith
  have h₂ : A/(b i)^2 ≤ A/b i := by
    have := h.hA
    gcongr
    nlinarith
  have h₃ : A*q^i/b i ≤ A/b i := by
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right h.hA (pow_le_one₀ h.hq h.hq'.le)) hb.le
  have hs : 2*A/b i ≤ a*u/2 := by
    rw [div_le_iff₀ hb]
    nlinarith [h.hsmall, mul_le_mul_of_nonneg_right hi (mul_pos h.ha h.hu).le]
  have he := abs_le.mp (h.localStep i hi)
  have haux : A/(b i)^2 + A*q^i/b i ≤ a*u/2 := by
    rw [show 2*A/b i = A/b i + A/b i by ring] at hs
    exact (add_le_add h₂ h₃).trans hs
  have hl := div_nonneg (mul_nonneg h.hc h.hu.le) hb.le
  have hr := div_le_self (mul_nonneg h.hc h.hu.le) h₁
  have hbnd : x i-x (i+1) ≤ maxDrop a c u := by
    unfold maxDrop; linarith [mul_pos h.ha h.hu]
  exact ⟨by linarith, hbnd, by linarith [(abs_le.mp (h.finite i)).1]⟩

theorem eventually_below : ∃ i, b i < T := by
  by_contra! hstay
  have hd : 0 < a*u/2 := half_pos (mul_pos h.ha h.hu)
  obtain ⟨n,hn⟩ := exists_nat_gt ((x 0-T+H)/(a*u/2))
  rw [div_lt_iff₀ hd] at hn
  have hs : ∑ _i ∈ range n, a*u/2 ≤ ∑ i ∈ range n, (x i-x (i+1)) :=
    sum_le_sum fun i _ => (h.bounds i (hstay i)).1
  rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul] at hs
  linarith [(abs_le.mp (h.finite n)).1, hstay n]

/-- The error bound for a segment in the controlled range, including the
last step. It does not grow with the number of integrations. -/
theorem segment (n : ℕ) (hn : ∀ i < n, T ≤ b i) :
    |potential a c (x 0) - potential a c (x n) - n*u| ≤
      budget a c (maxDrop a c u) (c*u/(a*u/2)) (loss a c u A H) *
        (1/x n - 1/x 0) + weight a c * (A/T/(1-q)) := by
  have hd : 0 < a*u/2 := half_pos (mul_pos h.ha h.hu)
  have ht : 0 < T := by linarith [h.large, h.hH]
  have hB := div_nonneg (mul_nonneg h.hc h.hu.le) hd.le
  have hw : 0 ≤ weight a c :=
    div_nonneg (add_nonneg zero_le_one (div_nonneg h.hc h.ha.le)) h.ha.le
  have hs := telescope (M := maxDrop a c u) (K := loss a c u A H)
    h.ha h.hc hB x (fun _ => u) (fun i => A/T*q^i) n
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs
  refine (hs ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hw))
  · intro i hi
    have hl := hn i hi
    obtain ⟨hmin,hmax,hnext⟩ := h.bounds i hl
    have ht' : 1 ≤ x (i+1) := by linarith [h.hT]
    refine ⟨ht', by linarith, hmax, h.hu.le, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm (c*u) (x i-x (i+1))]
      nlinarith [mul_le_mul_of_nonneg_left hmin (mul_nonneg h.hc h.hu.le)]
    · refine shift_error h.hc h.hu.le h.hA h.hH (by linarith) hd hmin
        (ht.trans_le hl) (h.finite i) (by linarith [h.large]) ?_
      refine (h.localStep i hl).trans (add_le_add le_rfl ?_)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg h.hA (pow_nonneg h.hq _)) ht hl
  · rw [div_eq_mul_one_div (A/T)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg h.hA ht.le)
    rw [le_div_iff₀ (sub_pos.mpr h.hq')]
    linarith [geom_sum_mul q n, pow_nonneg h.hq n]


/-- First crossing in the raw coupling, with a quantitative strip and a
two-loop length estimate in the corrected coupling. -/
theorem first_crossing :
    ∃ n, 0 < n ∧ (∀ i < n, T ≤ b i) ∧ T-2*H-maxDrop a c u ≤ b n ∧ b n < T ∧
    1 ≤ x n ∧ x n < T+H ∧
    |potential a c (x 0) - potential a c (x n) - n*u| ≤
      budget a c (maxDrop a c u) (c*u/(a*u/2)) (loss a c u A H) *
        (1/x n - 1/x 0) + weight a c * (A/T/(1-q)) := by
  classical
  let n := Nat.find h.eventually_below
  have hbelow : b n < T := Nat.find_spec h.eventually_below
  have hpos : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he] at hbelow
    exact (not_lt.mpr h.start) hbelow
  have hn : ∀ i < n, T ≤ b i :=
    fun _ hi => le_of_not_gt (Nat.find_min h.eventually_below hi)
  have hl := (h.bounds (n-1) (hn (n-1) (by omega))).2.2
  rw [Nat.sub_add_cancel hpos] at hl
  have hs := abs_le.mp (h.finite n)
  exact ⟨n,hpos,hn,by linarith,hbelow,by linarith [h.hT],by linarith,h.segment n hn⟩

end Control

/-- Exact entropy exponent including the logarithmic power. -/
theorem entropy_potential (x : ℝ) :
    4 * potential first second x = 12*π^2/11*x - 204/121*log x := by
  rw [potential_SU2]; ring


theorem numerical_gap :
    4/first < 54/5 ∧ (54:ℝ)/5 < 11 ∧ (11:ℝ) < 9*π^2/8 := by
  rw [entropy]
  constructor
  · nlinarith [pi_lt_d4, pi_pos]
  constructor
  · norm_num
  · nlinarith [pi_gt_d4]

/-- Site entropy for one marked event, keeping the logarithmic gain. -/
theorem site_bound {s t b H C σ w : ℝ}
    (hs : s-b ≤ H) (hσ : 0 ≤ σ)
    (hw : w ≤ potential first second s - potential first second t + C) :
    4*w - σ*b ≤ 4*C + σ*H - σ*t -
      (σ - 4/first)*(s-t) - 204/121*(log s-log t) := by
  rw [entropy]
  linarith [mul_le_mul_of_nonneg_left hs hσ,entropy_potential s,entropy_potential t]

def allowance (a c u A H T q : ℝ) : ℝ :=
  budget a c (maxDrop a c u) (c*u/(a*u/2)) (loss a c u A H) +
    weight a c * (A/T/(1-q))

namespace Control
variable {b x : ℕ → ℝ} {a c u A H T q : ℝ} (h : Control b x a c u A H T q)
include h

theorem track (n : ℕ) (hn : ∀ i < n, T ≤ b i) :
    1 ≤ x n ∧
    |potential a c (x 0) - potential a c (x n) - n*u| ≤ allowance a c u A H T q := by
  have hx : 1 ≤ x 0 := by linarith [(abs_le.mp (h.finite 0)).1,h.start,h.large]
  have hy : 1 ≤ x n := by
    cases n with
    | zero => exact hx
    | succ k => linarith [h.hT, (h.bounds k (hn k (by omega))).2.2]
  refine ⟨hy,(h.segment n hn).trans (add_le_add ?_ le_rfl)⟩
  apply mul_le_of_le_one_right
  · have ha := h.ha
    have hc := h.hc
    have hu := h.hu
    have hA := h.hA
    have hH := h.hH
    unfold budget maxDrop loss; positivity
  · have hx' : 0 < x 0 := by linarith
    linarith [one_div_pos.mpr hx', one_div_le_one_div_of_le zero_lt_one hy]

theorem accumulated_drop (n : ℕ) (hn : ∀ i < n, T ≤ b i) (k : ℕ) (hk : k ≤ n) :
    (k:ℝ)*(a*u/2) ≤ x (n-k) - x n := by
  have hsum : ∑ _i ∈ range k, a*u/2 ≤
      ∑ i ∈ range k, (x (n-k+i)-x (n-k+(i+1))) :=
    sum_le_sum fun i hi => by
      rw [← Nat.add_assoc]
      exact (h.bounds _ (hn _ (by have := mem_range.mp hi; omega))).1
  rw [sum_range_sub' (fun i => x (n-k+i)),Nat.add_zero,Nat.sub_add_cancel hk,
    sum_const,card_range,nsmul_eq_mul] at hsum
  exact hsum

end Control


theorem marked_sum {b x : ℕ → ℝ} {u A H T q σ : ℝ}
    (h : Control b x first second u A H T q)
    (n : ℕ) (hn : ∀ i < n, T ≤ b i) (hσ : 4/first < σ) :
    ∑ k ∈ range (n+1), exp (4*(k*u) - σ*b (n-k)) ≤
      exp (8*allowance first second u A H T q + σ*H - σ*x n) /
        (1-exp (-(σ-4/first)*(first*u/2))) := by
  set p := exp (-(σ-4/first)*(first*u/2)) with hp
  have hd := half_pos (mul_pos h.ha h.hu)
  have hp₁ : p < 1 := by
    rw [hp, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hσ)) hd
  have hgeo : ∑ k ∈ range (n+1), p^k ≤ 1/(1-p) := by
    rw [le_div_iff₀ (sub_pos.mpr hp₁)]
    linarith [geom_sum_mul p (n+1), pow_nonneg (show 0 ≤ p by rw [hp]; positivity) (n+1)]
  have hσ' : 0 ≤ σ := (div_nonneg (by norm_num) h.ha.le).trans hσ.le
  rw [div_eq_mul_one_div (exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgeo (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hx := h.track (n-k) (fun i hi => hn i (by omega))
  have hy := h.track n hn
  have hl : (k:ℝ)*u ≤ potential first second (x (n-k)) -
      potential first second (x n) + 2*allowance first second u A H T q := by
    have hh := (abs_le.mp hx.2).2
    rw [Nat.cast_sub hk'] at hh
    linarith [(abs_le.mp hy.2).1]
  have hs := site_bound (abs_le.mp (h.finite (n-k))).2 hσ' hl
  have hb := h.accumulated_drop n hn k hk'
  have hle : x n ≤ x (n-k) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le]
  have hlog := log_le_log (by linarith [hy.1] : 0 < x n) hle
  rw [hp,← exp_nat_mul,← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb (sub_pos.mpr hσ).le]

end
end TwoLoopTransport
