module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Multiplicative seam estimates for positive weights with zeros

Rows and columns label choices of local factors at the two cuts.
The fugacities can be tuned so both sign scores are centered. This
turns a log cross ratio into a covariance of two bounded observables.
No lower overlap between two weights is needed.
-/

@[expose] public section
namespace SeamBalance
open Real Finset
noncomputable section

def odds (a b c d : ℝ) := a*d/(b*c)

def spin (a b : ℝ) := (a-b)/(a+b)

def contrast (a b c d : ℝ) :=
  (a-b-c+d)/(a+b+c+d) - ((a-b+c-d)/(a+b+c+d))*((a+b-c-d)/(a+b+c+d))

theorem scale {a b c d x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    odds a (x*b) (y*c) (x*y*d) = odds a b c d := by
  unfold odds
  rw [show a*(x*y*d) = x*y*(a*d) by ring,
     show x*b*(y*c) = x*y*(b*c) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem balance {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x*b = y*c ∧ x*y*d = a := by
  let r := √(a*b*c/d)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r/b, r/c, by positivity, by positivity, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hc.ne']
  · rw [div_mul_div_comm, ← sq, show r^2 = a*b*c/d from Real.sq_sqrt (by positivity)]
    field_simp

theorem centered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    contrast a b b a = spin a b := by
  unfold contrast spin
  field_simp
  ring

theorem bounded_log {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : e < 1)
    (hs : |spin a b| ≤ e) :
    |log (a/b)| ≤ 2*e/(1-e) := by
  unfold spin at hs
  rw [abs_div, abs_of_pos (by positivity : 0 < a+b), div_le_iff₀ (by positivity)] at hs
  have hp := abs_le.mp hs
  have hf : 0 < 1-e := by linarith
  have upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x-y ≤ e*(x+y)) :
      log (x/y) ≤ 2*e/(1-e) := by
    refine (log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [div_sub_one hy.ne', div_le_div_iff₀ hy hf]
    linarith
  refine abs_le.mpr ⟨?_,upper ha hb hp.2⟩
  have h := upper hb ha (by linarith)
  rw [log_div hb.ne' ha.ne'] at h
  rw [log_div ha.ne' hb.ne']
  linarith

/-- Uniform covariance in the two independently tilted local factors
controls the log cross ratio, even for very small positive masses. -/
theorem local_log {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : e < 1)
    (hcov : ∀ x y : ℝ, 0 < x → 0 < y → |contrast a (x*b) (y*c) (x*y*d)| ≤ e) :
    |log (odds a b c d)| ≤ 4*e/(1-e) := by
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := balance ha hb hc hd
  have h := hcov x y hx hy
  rw [← scale (a := a) (b := b) (c := c) (d := d) hx hy, ← h₁, h₂]
  rw [← h₁, h₂, centered ha (by positivity)] at h
  have hlog := bounded_log ha (by positivity) he h
  unfold odds
  rw [← div_mul_div_comm, log_mul (by positivity) (by positivity)]
  rw [show 4*e/(1-e) = 2*(2*e/(1-e)) by ring]
  have hu := abs_le.mp hlog
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem spin_cancel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * spin a b = a-b := by
  unfold spin
  by_cases h : a+b = 0
  · rw [show a = 0 by linarith, show b = 0 by linarith]
    norm_num
  exact mul_div_cancel₀ _ h

section FiniteLaw
variable {Ω : Type*} [Fintype Ω]

def mass (w a b : Ω → ℝ) := ∑ i, w i * a i * b i

def covariance (w f g : Ω → ℝ) :=
  (∑ i, w i * f i * g i)/(∑ i, w i) -
    ((∑ i, w i * f i)/(∑ i, w i))*((∑ i, w i * g i)/(∑ i, w i))

theorem cov_formula (w a b c d : Ω → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    covariance (fun i => w i * (a i + b i) * (c i + d i))
      (fun i => spin (a i) (b i)) (fun i => spin (c i) (d i)) =
    contrast (mass w a c) (mass w b c) (mass w a d) (mass w b d) := by
  have hx (i : Ω) :
      w i * (a i+b i) * (c i+d i) * spin (a i) (b i) =
      w i * (a i-b i) * (c i+d i) := by
    rw [← spin_cancel (ha i) (hb i)]
    ring
  have hy (i : Ω) (t : ℝ) :
      w i * t * (c i+d i) * spin (c i) (d i) =
      w i * t * (c i-d i) := by
    rw [mul_assoc, spin_cancel (hc i) (hd i)]
  unfold covariance contrast mass
  simp only [hx, hy]
  simp only [add_mul, mul_add, sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem mass_scale {w a b : Ω → ℝ} (x y : ℝ) :
    mass w (fun i => x*a i) (fun i => y*b i) = x*y*mass w a b := by
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem finite_step (w a b c d : Ω → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (h₁ : 0 < mass w a c) (h₂ : 0 < mass w b c)
    (h₃ : 0 < mass w a d) (h₄ : 0 < mass w b d)
    {e : ℝ} (he : e < 1)
    (h : ∀ x y : ℝ, 0 < x → 0 < y →
      |covariance (fun i => w i * (a i + x*b i) * (c i + y*d i))
        (fun i => spin (a i) (x*b i)) (fun i => spin (c i) (y*d i))| ≤ e) :
    |log (odds (mass w a c) (mass w b c) (mass w a d) (mass w b d))| ≤ 4*e/(1-e) := by
  apply local_log h₁ h₂ h₃ h₄ he
  intro x y hx hy
  have hu := h x y hx hy
  have hL := mass_scale (w := w) (a := b) (b := c) x 1
  have hR := mass_scale (w := w) (a := a) (b := d) 1 y
  simp only [one_mul, mul_one] at hL hR
  rwa [cov_formula w a (fun i => x*b i) c (fun i => y*d i) ha
    (fun i => mul_nonneg hx.le (hb i)) hc (fun i => mul_nonneg hy.le (hd i)),
    hL, hR, mass_scale x y] at hu

end FiniteLaw

theorem telescope (Z : ℕ → ℕ → ℝ) (hZ : ∀ i j, 0 < Z i j) (n m : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range m,
      log (odds (Z i j) (Z (i+1) j) (Z i (j+1)) (Z (i+1) (j+1)))) =
      log (odds (Z 0 0) (Z n 0) (Z 0 m) (Z n m)) := by
  have ho (i r j s : ℕ) :
      log (odds (Z i j) (Z r j) (Z i s) (Z r s)) =
        (log (Z r s)-log (Z i s)) - (log (Z r j)-log (Z i j)) := by
    unfold odds
    rw [log_div (mul_pos (hZ _ _) (hZ _ _)).ne' (mul_pos (hZ _ _) (hZ _ _)).ne',
      log_mul (hZ _ _).ne' (hZ _ _).ne', log_mul (hZ _ _).ne' (hZ _ _).ne']
    ring
  have ht (i : ℕ) :
      (∑ j ∈ range m, log (odds (Z i j) (Z (i+1) j) (Z i (j+1)) (Z (i+1) (j+1)))) =
      (log (Z (i+1) m)-log (Z (i+1) 0)) - (log (Z i m)-log (Z i 0)) := by
    simp only [ho]
    rw [sum_range_sub (fun j => log (Z (i+1) j)-log (Z i j))]
    ring
  simp only [ht]
  rw [sum_range_sub (fun i => log (Z i m)-log (Z i 0)), ho]
  ring

theorem seam_log (Z e : ℕ → ℕ → ℝ) (hZ : ∀ i j, 0 < Z i j) (n m : ℕ)
    (he : ∀ i ∈ range n, ∀ j ∈ range m, e i j < 1)
    (h : ∀ i ∈ range n, ∀ j ∈ range m, ∀ x y : ℝ, 0 < x → 0 < y →
        |contrast (Z i j) (x*Z (i+1) j) (y*Z i (j+1)) (x*y*Z (i+1) (j+1))| ≤ e i j) :
    |log (odds (Z 0 0) (Z n 0) (Z 0 m) (Z n m))| ≤
      ∑ i ∈ range n, ∑ j ∈ range m, 4*e i j/(1-e i j) := by
  rw [← telescope Z hZ n m]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  exact local_log (hZ _ _) (hZ _ _) (hZ _ _) (hZ _ _) (he i hi j hj) (h i hi j hj)

theorem relative_error {r : ℝ} (hr : 0 < r) (h : |log r| ≤ 1/80) :
    |r-1| ≤ 1/79 := by
  have ht := abs_le.mp h
  have hu := one_sub_inv_le_log_of_pos hr
  have hl := log_le_sub_one_of_pos hr
  have hi : (79:ℝ)/80 ≤ r⁻¹ := by linarith
  have hm := mul_le_mul_of_nonneg_right hi hr.le
  rw [inv_mul_cancel₀ hr.ne'] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two geometries share their single and double weighted integrals.
All support, truncation and transport errors enter via the log allowance. -/
theorem return_to_shape {A B l r t D : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hl : 0 < l) (hr : 0 < r) (ht : 0 < t)
    (hs : |log (odds A l r t)| ≤ 1/80) (hm : |log (odds B l r t)| ≤ 1/80)
    (hw : D ≤ log (A/B) + 1/240) :
    |odds A l r t - 1| ≤ 1/79 ∧ |odds B l r t - 1| ≤ 1/79 ∧ D < 3/100 := by
  refine ⟨relative_error (by unfold odds; positivity) hs,
    relative_error (by unfold odds; positivity) hm, ?_⟩
  have he : log (A/B) = log (odds A l r t) - log (odds B l r t) := by
    unfold odds
    rw [log_div ha.ne' hb.ne', log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_mul ha.ne' ht.ne', log_mul hb.ne' ht.ne']
    ring
  linarith [(abs_le.mp hs).2, (abs_le.mp hm).1]

/-- In the two-cycle bias identity the second moment v of the signed
product dominates its squared mean r^2. Thus only the short law is needed
for a one-sided upper bound. -/
theorem short_cycle {A B v H : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hv : (spin A B)^2 ≤ v)
    (hid : (1+spin A B) * H = spin A B + v)
    (hm : H ≤ 3/250) :
    log (A/B) + 1/240 < 3/100 := by
  have hp : 0 < 1+spin A B := by
    unfold spin
    field_simp
    linarith
  have hs : spin A B ≤ H := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hu := hs.trans hm
  unfold spin at hu
  rw [div_le_iff₀ (by positivity : 0 < A+B)] at hu
  have h : A/B ≤ 253/247 := by
    rw [div_le_iff₀ hb]
    linarith
  linarith [log_le_sub_one_of_pos (div_pos ha hb)]

end
end SeamBalance
