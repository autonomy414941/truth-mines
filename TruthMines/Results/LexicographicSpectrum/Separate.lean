module

public import TruthMines.Results.LexicographicSpectrum.Evaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.LexicographicSpectrum.Separation

variable {S : Type*} [CommSemiring S] {r : S → S → Prop} {x y : S}

private theorem remove_error {a b c : ℝ} (h : ∀ n : ℕ, 0 < n → (a-b)*n ≤ c) :
    a ≤ b := by
  by_contra! p
  have hp := sub_pos.mpr p
  obtain ⟨n, hn⟩ := exists_nat_gt (max (c / (a-b)) 0)
  have hn' : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).2
  exact (not_lt.mpr (h n hn')) (by
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp (max_lt_iff.mp hn).1)

namespace Scale

variable (s : Scale r)
include s

theorem eval_add (x y : S) : eval r (x+y) = eval r x + eval r y := by
  have h (n : ℕ) (hn : 0 < n) :
      (eval r (x+y) - (eval r x + eval r y))*n ≤ 2 ∧
      (eval r x + eval r y - eval r (x+y))*n ≤ 2 := by
    obtain ⟨a, ha, ha'⟩ := s.bracket x n
    obtain ⟨b, hb, hb'⟩ := s.bracket y n
    have l := s.lower (x := x+y) (a := a+b) hn
      (by rw [Nat.cast_add, mul_add]; exact s.plus ha hb)
    have u := s.upper (x := x+y) (a := (a+1)+(b+1)) hn
      (by rw [Nat.cast_add, mul_add]; exact s.plus ha' hb')
    have ax := s.lower hn ha
    have ay := s.lower hn hb
    have bx := s.upper hn ha'
    have by' := s.upper hn hb'
    push_cast at l u bx by'
    constructor <;> linarith
  exact le_antisymm (remove_error fun n hn => (h n hn).1)
    (remove_error fun n hn => (h n hn).2)

theorem eval_mul (x y : S) : eval r (x*y) = eval r x * eval r y := by
  have h (n : ℕ) (hn : 0 < n) :
      (eval r (x*y) - eval r x * eval r y)*n ≤ eval r x + eval r y + 1 ∧
      (eval r x * eval r y - eval r (x*y))*n ≤ eval r x + eval r y + 1 := by
    obtain ⟨a, ha, ha'⟩ := s.bracket x n
    obtain ⟨b, hb, hb'⟩ := s.bracket y n
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have eq : ((n*n : ℕ) : S) * (x*y) = (n*x)*(n*y) := by push_cast; ring
    have l := s.lower (x := x*y) (a := a*b) (Nat.mul_pos hn hn)
      (by rw [Nat.cast_mul a b, eq]; exact s.times ha hb)
    have u := s.upper (x := x*y) (a := (a+1)*(b+1)) (Nat.mul_pos hn hn)
      (by rw [Nat.cast_mul (a+1) (b+1), eq]; exact s.times ha' hb')
    have ax := s.lower hn ha
    have ay := s.lower hn hb
    have bx := s.upper hn ha'
    have by' := s.upper hn hb'
    have l' := mul_le_mul ax ay (by positivity) (mul_nonneg (s.nonneg x) (by positivity))
    have u' := mul_le_mul bx by' (mul_nonneg (s.nonneg y) (by positivity)) (by positivity)
    push_cast at l u u'
    constructor <;> apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by positivity)
      <;> linarith only [hn', ax, ay, l, u, l', u']
  exact le_antisymm (remove_error fun n hn => (h n hn).1)
    (remove_error fun n hn => (h n hn).2)

end Scale

/-- A weak form of spectral separation sufficient here. The excluded
comparison includes arbitrary common multipliers and summands. -/
theorem separate [Nontrivial S] [NoZeroDivisors S]
    (hn : ∀ u v : S, u ≠ 0 → u+v ≠ 0) (h : Compatible r)
    (pos : ∀ a, r 0 a) (bound : ∀ a, ∃ n : ℕ, r a n) (hx : Avoids x y r) :
    ∃ f : S → ℝ, (∀ a, 0 ≤ f a) ∧ (∀ n : ℕ, f n = n) ∧
      (∀ a b, r a b → f a ≤ f b) ∧
      (∀ a b, f (a+b) = f a + f b) ∧ (∀ a b, f (a*b) = f a * f b) ∧ f y ≤ f x := by
  obtain ⟨z, he, hc, hz, ht⟩ := total_extension hn h hx
  have s := scale_of_avoid hc hz (fun a => he _ _ (pos a))
    (fun a => (bound a).imp fun _ h' => he _ _ h') ht
  have ne : ¬z x y := by simpa using hz 1 one_ne_zero 0
  exact ⟨Scale.eval z, s.nonneg, s.nat, fun _ _ h' => s.mono (he _ _ h'),
    s.eval_add, s.eval_mul, s.mono ((ht x y).resolve_left ne)⟩

end TruthMines.Results.LexicographicSpectrum.Separation
