module

public import TruthMines.Results.TwistDivisors.Selberg.Blocks

/-! # Simultaneous prescription of the divisors and both factor membership sets -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Polar

/-- For every displacement pattern, one product has all its primitive
twists in the ordinary Selberg class. Each of its two factors stays in
the class at exactly the undisplaced twists. -/
theorem simultaneous :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ a : Twist → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ c / (i.q : ℝ) ^ 4) →
      (∀ i, dual i ≠ i → a i = 0) →
      ∃ (t v : Nat.Primes → ℝ) (Λ : Twist → ℂ → ℂ) (f g : Coeff),
        FullTwists L t v Λ ∧
        (∀ i, Member (twist (f*g) i)) ∧
        (∀ i (s : ℂ), 1 < s.re → Λ i s = arch L i s * LSeries (twist (f*g) i) s) ∧
        (∀ i, Member (twist f i) ↔ a i = 0) ∧
        (∀ i, Member (twist g i) ↔ a i = 0) ∧
        (∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 →
          (Λ i s = 0 ↔ s = 1 / 2 + (a i : ℂ) ∨ s = 1 / 2 - (a i : ℂ))) ∧
        (∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Λ i s = 0 → deriv (Λ i) s ≠ 0) ∧
        ∀ i, dual i = i → analyticOrderAt (Λ i) (1 / 2) = if a i = 0 then 2 else 0 := by
  obtain ⟨c,hc⟩ := tiny
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp eventually_ready
  refine ⟨c,hc.positive,by linarith [hc.narrow],L₀,fun L hL a ha hχ => ?_⟩
  let A : Step c := ⟨a,fun i => (abs_of_nonneg (ha i).1).le.trans (ha i).2,hχ⟩
  obtain ⟨R⟩ := realize (hL₀ L hL).1 hc A
  obtain ⟨T⟩ := realize (hL₀ L hL).2 hc A.neg
  obtain ⟨f,hf⟩ := coefficients R (by decide)
  obtain ⟨g,hg⟩ := coefficients T (by decide)
  refine ⟨R.t,T.t, pair R T,f,g,full R T, all hf hg, agree hf hg,
    block_member R (by decide) hf hc, ?_, pair_zeros R T,pair_simple R T,fun _ => pair_order R T⟩
  intro i
  exact (block_member T (by decide) hg hc i).trans neg_eq_zero

end TruthMines.Results.TwistDivisors.Selberg
