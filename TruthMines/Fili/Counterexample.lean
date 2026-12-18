module

public import TruthMines.Fili.Uniformizer
public import TruthMines.TotallyPadic.Extrema

/-!
# Counterexamples to the proposed height accumulation levels of Fili and Dimitrov

The construction works for every prime at least seven. Infinitely many
totally p-adic algebraic integers have height at most (log p)/p. Their
radicals give the proportional improvement at each exact relative degree.
-/

@[expose] public noncomputable section

namespace TruthMines.Fili

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic TotallyPadic Real
open scoped Classical
attribute [local instance] primes_fact

/-- Limit inferior over algebraic numbers in s, discarding arbitrary finite sets. -/
def level (s : Set A) : ℝ :=
  sSup (Set.range fun t : Finset A ↦ sInf (height '' {x : A | x ∉ t ∧ x ∈ s}))

private lemma level_le {s : Set A} {c : ℝ} (h : {x : A | x ∈ s ∧ height x ≤ c}.Infinite) :
    level s ≤ c := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  obtain ⟨x,⟨hx,hc⟩,ht⟩ := h.exists_notMem_finset t
  refine le_trans (b := height x) (csInf_le ?_ ⟨x,⟨ht,hx⟩,rfl⟩) hc
  refine ⟨0,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact height_nonneg y

theorem many_small_integers (p : Nat.Primes) (hp : 7 ≤ p.val) :
    {x : A | x ∈ totallyPadic p ∧ IsIntegral ℤ x ∧ height x ≤ log p.val / p.val ∧
      ∃ σ : A →+* PadicAlgCl p.val, ‖σ x‖ = (p.val : ℝ)⁻¹}.Infinite := by
  intro hfin
  apply infinite_annulus p hp
  refine (hfin.image fun x : A ↦ (x^p.val - x) / p.val).subset ?_
  intro b hb
  obtain ⟨x,hx,hs⟩ := Annulus.small hp hb
  refine ⟨x,⟨Annulus.split_last hb hx, Annulus.integral_last hb hx, hs,
    Annulus.uniformizer hp hb hx⟩, ?_⟩
  dsimp
  rw [last_iff.mp hx, add_sub_cancel_left, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr p.property.ne_zero)]

theorem many_radicals (p : Nat.Primes) (hp : 7 ≤ p.val) {n : ℕ} (hn : 0 < n) :
    {x : A | IsIntegral ℤ x ∧ relativeDegree p x = n ∧
      height x ≤ log p.val / (p.val : ℝ) / n}.Infinite := by
  intro hfin
  apply many_small_integers p hp
  refine (hfin.image fun x : A ↦ x^n).subset ?_
  rintro b ⟨hb,hi,hc,σ,hu⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  refine ⟨x,⟨IsIntegral.of_pow hn (hx.symm ▸ hi), power_degree σ hb hu hn hx,?_⟩,hx⟩
  rw [le_div_iff₀ (by positivity), mul_comm, ← height_pow, hx]
  exact hc

/-- Fili's Conjecture 1 fails already over the rationals with one split
prime. Both proposed lower bounds in Dimitrov §5.6 fail at every relative
degree, including when the points are required to be integral. -/
theorem fili_counterexample (p : Nat.Primes) (hp : 7 ≤ p.val) :
    level {x : A | x ∈ totallyPadic p ∧ IsIntegral ℤ x} < log p.val / (p.val - 1 : ℝ) ∧
    ∀ n : ℕ, 0 < n →
      level {x : A | IsIntegral ℤ x ∧ relativeDegree p x = n} <
        log p.val / (p.val - 1 : ℝ) / n ∧
      essentialMinimum p n < p.val * log p.val / ((p.val : ℝ)^2 - 1) / n := by
  have hp1 : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hl := log_pos hp1
  have hlt : log p.val / (p.val : ℝ) < log p.val / (p.val - 1 : ℝ) :=
    div_lt_div_of_pos_left hl (by linarith) (by linarith)
  constructor
  · apply lt_of_le_of_lt (level_le _) hlt
    apply (many_small_integers p hp).mono
    rintro x ⟨hs,hi,hx,_⟩
    exact ⟨⟨hs,hi⟩,hx⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlt' : log p.val / (p.val : ℝ) < p.val * log p.val / ((p.val : ℝ)^2 - 1) := by
    have hu : 0 < (p.val : ℝ)^2 - 1 := by nlinarith
    rw [div_lt_div_iff₀ hp0 hu]
    linarith
  constructor
  · apply lt_of_le_of_lt (level_le _) (div_lt_div_of_pos_right hlt hn')
    apply (many_radicals p hp hn).mono
    rintro x ⟨hi,hd,hx⟩
    exact ⟨⟨hi,hd⟩,hx⟩
  · change level {x : A | relativeDegree p x = n} < _
    apply lt_of_le_of_lt (level_le _) (div_lt_div_of_pos_right hlt' hn')
    apply (many_radicals p hp hn).mono
    rintro x ⟨_,hd,hx⟩
    exact ⟨hd,hx⟩

end TruthMines.Fili
