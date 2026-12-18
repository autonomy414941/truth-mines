module

public import TruthMines.ProjectiveSplitting.Tree
public import TruthMines.ProjectiveSplitting.Binary

/-!
# A uniform upper bound for totally p-adic numbers

We prove n_p < log(p)/p for every prime, with n_p ≤ log(p)/(p+1)
for odd primes. For every p ≥ 5 the latter bound holds for infinitely
many distinct nonzero nontorsion points.

See Pottmeyer, Small totally p-adic algebraic numbers, §5,
and Weighted error terms in lower bounds for totally p-adic integers, §1.
-/

@[expose] public noncomputable section

namespace TruthMines.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real
open scoped Classical

/-- All points beating the strict benchmark and meeting the stronger
bound whenever p is odd. Height is the absolute logarithmic Weil height. -/
def smallPoints (p : Nat.Primes) : Set A :=
  {x | x ∈ totallyPadic p ∧ Nontorsion x ∧ height x < log p.val / p.val ∧
    (p.val ≠ 2 → height x ≤ log p.val / (p.val+1 : ℝ))}

private lemma strong {p : Nat.Primes} {x : A} (ht : x ∈ totallyPadic p) (hn : Nontorsion x)
    (hh : height x ≤ log p.val / (p.val+1 : ℝ)) : x ∈ smallPoints p := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  exact ⟨ht,hn,hh.trans_lt (div_lt_div_of_pos_left (log_pos hp)
    (zero_lt_one.trans hp) (by linarith)),fun _ ↦ hh⟩

private lemma many {p : Nat.Primes} (hp : 5 ≤ p.val) : (smallPoints p).Infinite := by
  obtain ⟨e,he⟩ := twist_exists hp
  obtain ⟨m,n,h⟩ := centers_exist he
  intro hfin
  apply h.infinite
  refine (hfin.image (recover p e)).subset ?_
  intro b hb
  obtain ⟨x,ht,hn,hh,hr⟩ := he.small hb
  exact ⟨x,strong ht hn hh,hr⟩

/-- Pottmeyer's strict upper bound holds at every prime. The stronger
odd-prime estimate has infinitely many witnesses from p = 5 on. -/
theorem projective_height_bound (p : Nat.Primes) :
    (smallPoints p).Nonempty ∧ (5 ≤ p.val → (smallPoints p).Infinite) := by
  refine ⟨?_, many⟩
  by_cases hp : 5 ≤ p.val
  · exact (many hp).nonempty
  have h2 := p.property.two_le
  have h4 : p.val ≠ 4 := fun he ↦ (by decide : ¬Nat.Prime 4) (he ▸ p.property)
  rcases (show p = two ∨ p = ThreeAdic.three from
    (show p.val = 2 ∨ p.val = 3 by omega).imp Subtype.ext Subtype.ext) with rfl|rfl
  · obtain ⟨x,hx,hn,hh⟩ := binary_point
    exact ⟨x,hx,hn,by simpa [two] using hh,fun h ↦ (h rfl).elim⟩
  · obtain ⟨x,hx,hn,hh⟩ := ThreeAdic.small_point
    exact ⟨x,strong hx hn (by norm_num [ThreeAdic.three]; exact hh)⟩

end TruthMines.ProjectiveSplitting
