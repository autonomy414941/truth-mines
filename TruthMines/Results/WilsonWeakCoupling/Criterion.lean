module

public import TruthMines.Results.WilsonWeakCoupling.Separation
public import TruthMines.Results.WilsonWeakCoupling.Paths
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gap bound from the cost per time step
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (W : Weight X)

open Real

private theorem gap_small {t s a : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    exp (-((200*t + 2*a) * s)) ≤ 1 / 2 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    have h : 1 ≤ t*s := one_le_mul_of_one_le_of_one_le ht hs
    have hs' : 0 ≤ s := by linarith
    linarith only [h, mul_nonneg ha hs', add_one_le_exp ((200*t+2*a)*s)])

private theorem gap_budget {t s a b : ℝ} {p : ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hp : (p : ℝ) ≤ 8*s) (hb : exp (-(t*s)) ≤ b) :
    let n := (p+1)+(p+1)
    (n : ℝ) * exp (-((200*t+2*a)*s)) * (b * exp t)^n ≤
      b * (exp (-(a*s)) * exp (-t) * (b * exp (-t))^p)^2 * (b * exp (-t) / 4)^3 := by
  let n := (p+1)+(p+1)
  have hb' : 0 < b := (exp_pos _).trans_le hb
  have hts := one_le_mul_of_one_le_of_one_le ht hs
  have hn : (n : ℝ) ≤ 18*s := by
    unfold n
    push_cast
    linarith
  have ht' : 0 ≤ t := by linarith
  have htn := mul_le_mul_of_nonneg_right hn ht'
  have hst := mul_le_mul_of_nonneg_left hs ht'
  have hts' := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ s)
  have he : 64 * n * exp (-((200*t+2*a)*s)) * (exp t)^n ≤
      b^2 * exp (-(a*s))^2 * (exp (-t))^n * (exp (-t))^3 := by
    calc
      _ ≤ exp 64 * exp n * exp (-((200*t+2*a)*s)) * (exp t)^n := by
        have he₁ : (64 : ℝ) ≤ exp 64 := by linarith [add_one_le_exp 64]
        have he₂ : (n : ℝ) ≤ exp n := by linarith [add_one_le_exp n]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul he₁ he₂ (by positivity) (exp_pos _).le) (exp_pos _).le) (by positivity)
      _ ≤ exp (-(t*s))^2 * exp (-(a*s))^2 * (exp (-t))^n * (exp (-t))^3 := by
        simp only [← exp_nat_mul, ← exp_add, exp_le_exp]
        push_cast
        linarith only [hts, hts', hn, htn, hst]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (exp_pos _).le hb 2) (by positivity))
            (by positivity)) (by positivity)
  calc
    _ = (64 * n * exp (-((200*t+2*a)*s)) * (exp t)^n) * (b^n / 64) := by
      dsimp only [n]
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ b^n / 64)
    _ = _ := by
      dsimp only [n]
      simp only [pow_add, pow_succ, mul_pow]
      ring

namespace Weight

/-- Relative separation from a common ball reached using at most 8s steps.
The exponent absorbs the box volume only twice, independent of the path length. -/
theorem gap_from_boxes
    [μ.IsOpenPosMeasure] [IsProbabilityMeasure μ]
    {Ω f : C(X, ℝ)} {v r b s t a : ℝ} {p : ℕ} (hcost : 0 ≤ a)
    (hΩ : ∀ x, 0 < Ω x) (he : W.step μ Ω = v • Ω)
    (hf : W.step μ f = r • f) (hn : ∃ x, f x ≠ 0) (hlt : r < v)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hp : (p : ℝ) ≤ 8*s) (hb : exp (-(t*s)) ≤ b)
    (D : X → Set X) (o : X) (hm : ∀ x, MeasurableSet (D x))
    (hvol : ∀ x, b ≤ μ.real (D x)) (ho : IsCompact (D o)) (hne : (D o).Nonempty)
    (hk : ∀ y ∈ D o, ∀ z ∈ D o, exp (-t) ≤ W.K y z)
    (hj : ∀ x, W.step μ 1 x ≤ b * exp t)
    (hpath : ∀ x, b * exp (-t) / 4 < W.step μ 1 x →
      ∃ u : ℕ → X, u p = o ∧
        (∀ y ∈ D (u 0), exp (-(a*s)) * exp (-t) ≤ W.K x y) ∧
        (∀ i < p, ∀ y ∈ D (u i), ∀ z ∈ D (u (i+1)), exp (-t) ≤ W.K z y)) :
    r ≤ (1 - exp (-((200*t+2*a)*s))) * v := by
  let B := b * exp (-t) / 4
  let A : C(X, ℝ) := ⟨fun x => max (W.step μ 1 x - B) 0,
    ((W.step μ 1).continuous.sub continuous_const).max continuous_const⟩
  have hb' : 0 < b := (exp_pos _).trans_le hb
  have hB : 0 < B := by unfold B; positivity
  have ha (x) : 0 ≤ A x := le_max_right _ _
  have hu (x) : A x ≤ 1 := by
    have h1 : mass μ (1 : C(X, ℝ)) = 1 := by
      change (∫ _ : X, (1 : ℝ) ∂μ) = 1
      simp
    apply max_le _ zero_le_one
    linarith only [h1, hB, W.step_le_mass μ (f := 1) (fun _ => zero_le_one) x]
  have hrow (x) : W.step μ 1 x ≤ B + A x := by
    have h : W.step μ 1 x - B ≤ A x := le_max_left _ _
    linarith only [h]
  have hpath' (x : X) (hx : 0 < A x) := hpath x (by
    change 0 < max (W.step μ 1 x - B) 0 at hx
    exact sub_pos.mp ((lt_max_iff.mp hx).resolve_right (lt_irrefl _)))
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨o, Set.mem_univ _⟩
    Ω.continuous.continuousOn
  have hJ := (W.eigen_le_row μ hΩ he (z := z) (fun x => hz (Set.mem_univ _))).trans (hj z)
  have hv : 4 * B ≤ v := by
    unfold B
    linarith only [W.eigen_ge_box μ hΩ he ho hne (hvol o) (exp_pos _).le hk]
  exact W.relative_gap μ hΩ he hf hn hlt hrow (by positivity) ha
    (W.lower_via_paths μ D b (exp (-t)) (exp (-(a*s)) * exp (-t)) hm hvol hb'.le
      (exp_pos _).le (by positivity) p o A ha hu hpath')
    hB hv hJ (by omega) (exp_pos _) (gap_small hcost ht hs) (gap_budget ht hs hp hb)

end Weight

end TruthMines.WilsonWeakCoupling
