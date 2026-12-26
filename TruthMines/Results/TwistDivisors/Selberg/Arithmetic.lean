module

public import TruthMines.Results.TwistDivisors.Statement.Selberg
public import TruthMines.Core.NumberTheory.Sieve.DivisorSubpower
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-! # Multiplication of coefficients in the Selberg axioms -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open ArithmeticFunction TruthMines.Core.NumberTheory

@[simp] lemma twist_value (f : Coeff) (i : Twist) (n : ℕ) :
    twist f i n = f n * i.χ n := rfl

@[simp] lemma twist_one (i : Twist) : twist 1 i = 1 := by
  ext1 n
  by_cases h : n = 1 <;> simp [one_apply,h]

lemma twist_mul (f g : Coeff) (i : Twist) : twist (f*g) i = twist f i * twist g i := by
  ext1 n
  rw [twist_value,mul_apply,mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,Nat.cast_mul,map_mul,twist_value,twist_value]
  ring

lemma twist_prod (fs : List Coeff) (i : Twist) :
    (fs.map fun f => twist f i).prod = twist fs.prod i := by
  induction fs with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.prod_cons,ih,List.prod_cons,twist_mul]

variable {f g : Coeff}

lemma Ramanujan.mul (hf : Ramanujan f) (hg : Ramanujan g) : Ramanujan (f*g) := by
  intro ε hε
  obtain ⟨B,hB,h₁⟩ := hf _ (half_pos hε)
  obtain ⟨C,hC,h₂⟩ := hg _ (half_pos hε)
  obtain ⟨D,hD,h₃⟩ := Sieve.card_divisors_le_rpow (half_pos hε)
  refine ⟨D*(B*C),by positivity,fun n hn => ?_⟩
  rw [mul_apply]
  have h (x : ℕ × ℕ) (hx : x ∈ n.divisorsAntidiagonal) :
      ‖f x.1 * g x.2‖ ≤ B*C*(n:ℝ)^(ε/2) := by
    have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have h₀ : 0 < x.1 ∧ 0 < x.2 := by
      exact ⟨Nat.pos_of_ne_zero (by intro hz; simp [hz] at he;omega),
        Nat.pos_of_ne_zero (by intro hz; simp [hz] at he;omega)⟩
    rw [norm_mul]
    refine (mul_le_mul (h₁ _ h₀.1) (h₂ _ h₀.2) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← he,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity), mul_mul_mul_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← Nat.map_div_right_divisors, Finset.card_map]
  refine (mul_le_mul_of_nonneg_right (h₃ n hn) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), add_halves]

def Converges (f : Coeff) := ∀ s : ℂ, 1 < s.re → LSeriesSummable f s

lemma Converges.mul (hf : Converges f) (hg : Converges g) : Converges (f*g) :=
  fun s hs => LSeriesSummable_mul (hf s hs) (hg s hs)

lemma Euler.mul (hf : Euler f) (hg : Euler g) (h₁ : Converges f) (h₂ : Converges g) :
    Euler (f*g) := by
  obtain ⟨hf, b, θ, C, hθ, hC, hb, hbc, hbe⟩ := hf
  obtain ⟨hg, d, φ, D, hφ, hD, hd, hdc, hde⟩ := hg
  refine ⟨by rw [mul_apply_one,hf,hg,one_mul],b+d,max θ φ,C+D,max_lt hθ hφ,add_pos hC hD,?_,?_,?_⟩
  · intro n hn
    by_contra he
    exact hn (by rw [ArithmeticFunction.add_apply, not_ne_iff.mp (mt (hb _) he),
      not_ne_iff.mp (mt (hd _) he), zero_add])
  · intro n hn
    rw [ArithmeticFunction.add_apply,add_mul]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact (norm_add_le _ _).trans (add_le_add ((hbc _ hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn' (le_max_left _ _)) hC.le))
      ((hdc _ hn).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn' (le_max_right _ _)) hD.le)))
  · intro s hs
    obtain ⟨hx,hx'⟩ := hbe s hs
    obtain ⟨hy,hy'⟩ := hde s hs
    refine ⟨hx.add hy,?_⟩
    rw [LSeries_mul' (h₁ s hs) (h₂ s hs),hx',hy',← exp_add,← LSeries_add hx hy]
    rfl

end TruthMines.Results.TwistDivisors.Selberg
