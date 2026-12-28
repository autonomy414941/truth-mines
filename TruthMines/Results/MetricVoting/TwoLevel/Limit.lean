module

public import TruthMines.Results.MetricVoting.TwoLevel.Boundary
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing between finite and diffuse tails

At fixed leading weights, increasing r weakly increases all of a,b,c. Thus
even a limiting witness on a+b+c = 1 gives feasible finite witnesses. Only
the numerator can cost us anything, and its loss is exactly v²/k.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

variable {k : ℕ} {D : ℝ}

theorem inv_range (hk : 0 < k) :
    0 < 1/(k:ℝ) ∧ 1/(k:ℝ) ≤ 1 ∧ (1/2 ≤ 1/(k:ℝ) ∨ 1/(k:ℝ) ≤ 1/3) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_,?_⟩
  · rw [one_mul]
    exact_mod_cast (show 1 ≤ k by omega)
  rcases le_or_gt k 2 with h | h
  · exact Or.inl (one_div_le_one_div_of_le hp (by exact_mod_cast h))
  · exact Or.inr (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 3 ≤ k by omega)))

theorem family_of_limit (h : Family 0 D) (hk : 0 < k) : Family (1/(k:ℝ)) D := by
  intro x y z v a b c hv hz hu hy hx ht _ _ _ _ _ _ ha hb hc
  have hr := (inv_range hk).1.le
  have p : Point x y z v (1/(k:ℝ)) a b c := ⟨⟨hr,hu,hv,hz,hy,hx,ht⟩,ha,hb,hc⟩
  obtain ⟨d,f,g,q⟩ := (p.reduce le_rfl hr).point
  have H := family_envelope h le_rfl (by norm_num) (Or.inr (by norm_num)) _ _ _ _ _ _ _ q
  rw [p.mean]
  by_contra! hlt
  apply (p.propagate q hr (by linarith [lower_decimal h]) ?_).not_ge H
  linarith

theorem limit_of_family (h : ∀ k : ℕ, 0 < k → Family (1/(k:ℝ)) D) : Family 0 D := by
  have hD : 1 < D := by
    have H := lower_small (by norm_num) (by norm_num) (h 1 (by decide))
    linarith
  intro x y z v a b c hv hz hu hy hx ht _ _ _ _ _ hok ha hb hc
  have p : Point x y z v 0 a b c := ⟨⟨le_rfl,hu,hv,hz,hy,hx,ht⟩,ha,hb,hc⟩
  by_contra! hlt
  let δ := (1-x^2-y^2-z^2) - (D-1)*(1-x*a-y*b-z*(1-a-b))
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max (v/z) (v^2/δ))
  obtain ⟨hz',hv'⟩ := max_lt_iff.mp hn
  have hn' : (0:ℝ) < n := (div_nonneg hv hz.le).trans_lt hz'
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have w : Weights x y z v (1/(n:ℝ)) := by
    refine ⟨by positivity,?_,hv,hz,hy,hx,ht⟩
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hn', mul_comm]
    exact (div_le_iff₀ hz).mp hz'.le
  obtain ⟨d,f,g,q⟩ := w.point
  obtain ⟨h₁,h₂,h₃⟩ := q.ordered p (by positivity)
  have he := q.apply_family (h n hn₀) (by linarith)
  rw [← q.mean] at he
  have hm : 1-z-(x-z)*d-(y-z)*f ≤ 1-x*a-y*b-z*(1-a-b) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hy.trans hx)),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hy)]
  have he' : (1/(n:ℝ))*v^2 < δ := by
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hd).mp hv'
  unfold δ at he'
  linarith only [he,he',mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hD.le)]

end TruthMines.MetricVoting.TwoLevel
