import TruthMines.SquarefulTriples.PrimeRecurrence

/-!
# Local weights for squareful multiples

The two main terms have the same local factor evaluated at different
arguments. We keep separate majorants for the main terms and the error.
Their product decays with exponent 16/15, enough for the final sieve.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Hyperbola

variable {p : ℕ} {r s t : ℝ}

def decay (r : ℝ) (p : ℕ) := 1/(p:ℝ)^r

def localMass (r : ℝ) (p : ℕ) :=
  (decay (2*r) p + decay (3*r) p) / (1 + decay (3*r) p)

def mainWeight (p : ℕ) := 2 * decay (2/3) p

def errorWeight (p : ℕ) := 10 * decay (2/5) p

lemma decay_pos (hp : 0 < p) (r : ℝ) : 0 < decay r p := by unfold decay; positivity

lemma decay_anti (hp : 0 < p) (h : r ≤ s) : decay s p ≤ decay r p := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow_of_exponent_le hp' h)

lemma decay_lt_one (hp : p.Prime) (hr : 0 < r) : decay r p < 1 := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [decay,div_lt_one (by positivity)]
  exact one_lt_rpow hp' hr

lemma decay_scale (k : ℕ) (r : ℝ) (ht : 0 ≤ t) (p : ℕ) :
    (t/(p:ℝ)^k)^r = decay (k*r) p * t^r := by
  rw [div_rpow ht (by positivity),decay,rpow_natCast_mul (by positivity)]
  ring

lemma localMass_pos (hp : 0 < p) (r : ℝ) : 0 < localMass r p := by
  unfold localMass
  have := decay_pos hp (2*r)
  have := decay_pos hp (3*r)
  positivity

lemma localMass_lt (hp : p.Prime) (hr : 0 < r) : localMass r p < 1 := by
  have := decay_pos hp.pos (3*r)
  rw [localMass,div_lt_one (by positivity)]
  linarith [decay_lt_one hp (show 0 < 2*r by positivity)]

lemma localMass_eq (hp : 0 < p) (r : ℝ) :
    decay (2*r) p + decay (3*r) p = localMass r p + localMass r p * decay (3*r) p := by
  have := decay_pos hp (3*r)
  rw [← mul_one_add,localMass,div_mul_cancel₀ _ (by positivity)]

lemma mainWeight_pos (hp : 0 < p) : 0 < mainWeight p := by
  unfold mainWeight decay
  positivity

lemma errorWeight_pos (hp : 0 < p) : 0 < errorWeight p := by
  unfold errorWeight decay
  positivity

lemma mainWeight_le (hp : 0 < p) : mainWeight p ≤ errorWeight p := by
  have h := decay_anti hp (show (2:ℝ)/5 ≤ 2/3 by norm_num)
  unfold mainWeight errorWeight
  linarith [decay_pos hp (2/3)]

lemma decay_bound (hp : 0 < p) (hr : 1/3 ≤ r) :
    decay (2*r) p + decay (3*r) p ≤ mainWeight p := by
  have h₁ := decay_anti hp (by linarith : 2/3 ≤ 2*r)
  have h₂ := decay_anti hp (by linarith : 2/3 ≤ 3*r)
  unfold mainWeight
  linarith

lemma localMass_le (hp : 0 < p) (hr : 1/3 ≤ r) : localMass r p ≤ mainWeight p := by
  refine le_trans ?_ (decay_bound hp hr)
  rw [localMass_eq hp]
  exact le_add_of_nonneg_right (mul_nonneg (localMass_pos hp _).le (decay_pos hp _).le)

lemma decay_three_fifths (hp : p.Prime) : decay (3/5) p ≤ 4/5 := by
  have hh : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have he : 5/4 ≤ √(p:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    linarith
  rw [sqrt_eq_rpow] at he
  have hu := he.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (p:ℝ))
    (by norm_num : (1:ℝ)/2 ≤ 3/5))
  rw [decay,div_le_iff₀ (by positivity)]
  linarith

lemma errorWeight_step (hp : p.Prime) :
    decay (2/5) p + decay (3/5) p + errorWeight p * decay (3/5) p ≤ errorWeight p := by
  have h₁ := decay_anti hp.pos (show (2:ℝ)/5 ≤ 3/5 by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (decay_three_fifths hp) (errorWeight_pos hp.pos).le
  unfold errorWeight at *
  linarith

end SquarefulTriples.Hyperbola
