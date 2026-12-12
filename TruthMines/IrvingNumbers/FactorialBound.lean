import TruthMines.IrvingNumbers.Descent

/-!
# A factorial bound for Irving's numbers

For every fixed r ≥ 2, the maximum length M(r,k) of an interval [1,N]
colourable with k colours avoiding monochromatic sums of r distinct
positive integers satisfies M(r,k) = Oᵣ(k! (r-1)^k).
See `irving_bound` for the statement directly about colourings.
-/

namespace TruthMines.IrvingNumbers
open Finset
open scoped Classical
noncomputable section

/-- An antiderivative of the summable relative error (n+1)/2^n. -/
def phase (n : ℕ) : ℝ := 3 - (n+3:ℝ) / 2^n

theorem phase_step (n : ℕ) : phase (n+1) = phase n + ((n:ℝ)+1+1)/2^(n+1) := by
  unfold phase
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

theorem phase_nonneg (n : ℕ) : 0 ≤ phase n := by
  induction n with
  | zero => norm_num [phase]
  | succ n ih =>
    rw [phase_step]
    exact add_nonneg ih (by positivity)

def scale (a : ℕ) : ℝ := 16 * (cap a 0:ℝ) * (1 + 2*(a:ℝ)*padding a)

def factor (a n : ℕ) : ℝ :=
  scale a * Real.exp (4 + 2 * phase n)

def majorant (a n : ℕ) : ℝ :=
  factor a n * n.factorial * (a:ℝ)^n

/-- The factor 4^n absorbs the cost of searching for an early pivot. -/
theorem factor_large {a : ℕ} (ha : 1 ≤ a) (n i : ℕ) (hn : 1 ≤ n) :
    16 * (cap a 0:ℝ)^2 * 4^n ≤ factor a i * n.factorial * (a:ℝ)^n := by
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have he : Real.exp 4 ≤ Real.exp (4 + 2 * phase i) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (by have := phase_nonneg i; positivity))
  have he' := (div_le_iff₀ hf).mp ((Real.pow_div_factorial_le_exp 4 (by norm_num : (0:ℝ) ≤ 4) n).trans he)
  have han : (a:ℝ) ≤ (a:ℝ)^n := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast ha : (1:ℝ) ≤ a) hn
  have hscale : 16 * (cap a 0:ℝ)^2 ≤ scale a * (a:ℝ)^n := by
    have hl : (cap a 0:ℝ) ≤ (1 + 2*(a:ℝ)*padding a) * (a:ℝ)^n := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left han (by positivity))
      unfold cap
      push_cast
      linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]
    unfold scale
    rw [sq, ← mul_assoc, mul_assoc (16 * _)]
    gcongr
  refine (mul_le_mul hscale he' (by positivity) (by unfold scale; positivity)).trans_eq ?_
  unfold factor
  ring

theorem cap_linear (a n : ℕ) :
    1 ≤ (cap a n:ℝ) ∧ (cap a n:ℝ) ≤ (cap a 0:ℝ) * (n+1:ℝ) := by
  have hpad : 1 ≤ (padding a:ℝ) := by unfold padding; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 a)]
  unfold cap
  push_cast
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h := mul_le_mul_of_nonneg_left hpad (by positivity : 0 ≤ (a:ℝ)^2 * n)
    linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem cost_bound (a n : ℕ) {X : ℝ} (h : 16 * (cap a 0:ℝ)^2 * 4^n ≤ X) :
    cost a n X ≤ X * Real.exp (2 * ((n+1:ℝ)/2^n)) := by
  have hd := (cap_linear a 0).1
  have hp : 0 < (cap a 0:ℝ) := by linarith
  have hx : 1 ≤ X := by
    have h₁ : (1:ℝ) ≤ (cap a 0:ℝ)^2 := one_le_pow₀ hd
    have h₂ : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    exact le_trans (one_le_mul_of_one_le_of_one_le (by linarith) h₂) h
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hl,hu⟩ := cap_linear a n
  have first : 16 * (cap a 0:ℝ) * 2^n * cap a n ≤ X * ((n+1:ℝ)/2^n) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 16 * (cap a 0:ℝ) * 2^n * ((cap a 0:ℝ)*(n+1)) * 2^n := by gcongr
      _ = 16 * (cap a 0:ℝ)^2 * 4^n * (n+1) := by
        rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
        ring
      _ ≤ _ := by gcongr
  have second : 2 * ((X+1) * (2*(cap a n:ℝ)+1)) / (16 * (cap a 0:ℝ) * 2^n) ≤
      X * ((n+1:ℝ)/2^n) := by
    rw [div_le_iff₀ (by positivity)]
    have e₂ := mul_le_mul_of_nonneg_left hu hx'
    have e₃ := mul_le_mul_of_nonneg_left hl hx'
    have e₄ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (cap a n:ℝ))
    rw [show X * ((n+1:ℝ)/2^n) * (16 * (cap a 0:ℝ) * 2^n) =
        16 * X * (cap a 0:ℝ) * (n+1) by field_simp]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx')
  unfold cost
  linarith

theorem majorant_step {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    cost a (n+1) (((n:ℝ)+1)*(a*majorant a n)) ≤ majorant a (n+1) := by
  have e : ((n:ℝ)+1)*(a*majorant a n) =
      factor a n * (n+1).factorial * (a:ℝ)^(n+1) := by
    rw [majorant, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [e]
  refine (cost_bound a _ (factor_large ha _ _ (by omega))).trans_eq ?_
  unfold majorant factor
  rw [phase_step, mul_add (2:ℝ), ← add_assoc, Real.exp_add (4 + _),
    Nat.cast_add, Nat.cast_one]
  ring

theorem bounded {ι : Type} [DecidableEq ι] {χ : ℕ → ι} {N a : ℕ}
    (av : Avoids χ N (a+1)) (ha : 1 ≤ a) (k : ℕ) : Bound χ N a k (majorant a k) := by
  induction k with
  | zero =>
    intro S C d hc hn hs hd
    refine (start S C d hc hn hs hd).trans ?_
    simp only [majorant, factor, phase, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
      pow_zero, mul_one, div_one, zero_add, sub_self, mul_zero, add_zero]
    refine le_trans ?_ (le_mul_of_one_le_right (by unfold scale; positivity)
      (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)))
    unfold scale
    have hd := (cap_linear a 0).1
    have hm : 1 ≤ 1 + 2*(a:ℝ)*padding a := le_add_of_nonneg_right (by positivity)
    exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity) hm)
  | succ n ih =>
    intro S C d hc hn hs hd
    exact (step av ha ih (by unfold majorant factor scale; positivity) S C d hc hn hs hd).trans
      (majorant_step ha n)

/-- A constant independent of the number of colours. -/
def constant (a : ℕ) : ℝ :=
  scale a * Real.exp (4 + 2 * 3)

/-- The loss in the arity is at most cubic times a squared logarithm. -/
theorem constant_le {a : ℕ} (ha : 1 ≤ a) :
    constant a ≤ 8464 * Real.exp 10 * (a:ℝ)^3 * (1 + (Nat.clog 2 a:ℝ))^2 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have aux (x : ℝ) (hx : 1 ≤ x) :
      1 + 2*x*padding a ≤ 23*x*(1 + (Nat.clog 2 a:ℝ)) := by
    unfold padding
    push_cast
    linarith [mul_nonneg (zero_le_one.trans hx) (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 a))]
  have hc : (cap a 0:ℝ) ≤ 23*(a:ℝ)^2*(1 + (Nat.clog 2 a:ℝ)) := by
    unfold cap
    push_cast
    linarith [aux ((a:ℝ)^2) (one_le_pow₀ ha')]
  unfold constant scale
  rw [show (4:ℝ) + 2 * 3 = 10 by norm_num]
  calc
    _ ≤ 16 * (23*(a:ℝ)^2*(1 + (Nat.clog 2 a:ℝ))) *
        (23*(a:ℝ)*(1 + (Nat.clog 2 a:ℝ))) * Real.exp 10 := by
      gcongr
      exact aux _ ha'
    _ = _ := by ring

/-- Every weakly r-sum-free k-colouring of [1,N] obeys the factorial bound.
The value of the colouring outside [1,N] is immaterial. -/
theorem irving_bound {r k N : ℕ} (hr : 2 ≤ r) (χ : ℕ → Fin k) (av : Avoids χ N r) :
    (N:ℝ) + 1 ≤ constant (r-1) * k.factorial * ((r-1:ℕ):ℝ)^k := by
  let a := r-1
  have ha : 1 ≤ a := by unfold a; omega
  have av' : Avoids χ N (a+1) := by rwa [show a+1 = r by unfold a; omega]
  have h := bounded av' ha k (range (N+1)) univ (fun _ => 0) (by simp)
    (fun x hx => Nat.le_of_lt_succ (mem_range.mp hx))
    (clean_sparse a (fun x _ y _ h => h.2 (mem_univ _))) (by simp)
  have he : (N:ℝ)+1 ≤ majorant a k := by simpa [mass,weight] using h
  refine he.trans ?_
  change majorant a k ≤ constant a * k.factorial * (a:ℝ)^k
  unfold majorant constant factor
  have hscale : 0 ≤ scale a := by unfold scale; positivity
  have hphase : phase k ≤ 3 := sub_le_self _ (by positivity)
  gcongr

/-- Masbatin's fourth open problem, with all dependencies quantified. -/
theorem irving_fixed_arity (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℕ) (χ : ℕ → Fin k), Avoids χ N r →
      (N:ℝ) ≤ C * k.factorial * ((r-1:ℕ):ℝ)^k := by
  refine ⟨constant (r-1), by unfold constant scale cap; positivity, ?_⟩
  intro k N χ av
  exact (le_add_of_nonneg_right zero_le_one).trans (irving_bound hr χ av)

end
end TruthMines.IrvingNumbers
