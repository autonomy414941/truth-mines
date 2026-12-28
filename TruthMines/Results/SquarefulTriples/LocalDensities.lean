module

public import TruthMines.Results.SquarefulTriples.LocalRows

/-!
# Multiplication of the slope densities
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples

theorem ModDensity.prod {S : Finset ℕ} {P : ℕ → Dir → Prop} {d : ℕ → ℝ}
    (h : ∀ p ∈ S, p.Prime ∧ ModDensity p (P p) (d p)) :
    ModDensity (∏ p ∈ S, p) (fun w => ∀ p ∈ S, P p w) (∏ p ∈ S, d p) := by
  induction S using Finset.induction_on with
  | empty => simpa using ModDensity.one
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp]
    have ht (q) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    obtain ⟨hpr,hpd⟩ := h p (mem_insert_self _ _)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpr (ht q hq).1).mpr (by rintro rfl; contradiction)
    apply (hpd.mul (ih ht) hc).congr
    simp

namespace Form

def odds (f : Form) := f.weight.primeFactors.erase 2

def oddDensity (f : Form) := ∏ p ∈ f.odds, (1-1/(p:ℝ))

def parityFactor (f : Form) : ℝ := if 2 ∣ f.weight then 1/2 else 1

variable {f : Form}

lemma mem_odds {p : ℕ} : p ∈ f.odds ↔ p ≠ 2 ∧ p.Prime ∧ p ∣ f.weight := by
  simp [odds,Nat.mem_primeFactors,f.weight_pos.ne']

namespace Slope

variable (h : f.Coprime) (s : Roots f.cube)

def twoFactor (b : Bool) : ℝ :=
  if 2 ∣ f.weight then if b = kept (rowAt h s 2) then 1/2 else 0 else 1/2

lemma sum_two : twoFactor h s false + twoFactor h s true = f.parityFactor := by
  cases ht : kept (rowAt h s 2) <;> simp [twoFactor,parityFactor,ht] <;> split <;> norm_num

def localUnit (b : Bool) (p : ℕ) (w : Dir) := ¬ (p : ℤ) ∣ (rowAt h s p).dot (py b w)

lemma two_density (b : Bool) :
    ModDensity 2 (fun w => mixedParity w ∧ (2 ∣ f.weight → localUnit h s b 2 w))
      (twoFactor h s b) := by
  unfold twoFactor
  split
  next hd =>
    have he (w : Dir) (hw : mixedParity w) : localUnit h s b 2 w ↔
        b = kept (rowAt h s 2) := (row_good h s Nat.prime_two hd).at_two hw b
    split
    next ht =>
      apply mixed_density.congr
      exact fun w => ⟨fun hw => ⟨hw,fun _ => (he w hw).mpr ht⟩,And.left⟩
    next ht =>
      refine ⟨∅,by simp,?_⟩
      intro w
      exact iff_of_false (fun hw => ht ((he w hw.1).mp (hw.2 hd))) (notMem_empty _)
  next hd =>
    apply mixed_density.congr
    simp [hd]

lemma density (b : Bool) :
    ModDensity (2 * ∏ p ∈ f.odds, p) (allowed h s b) (twoFactor h s b * f.oddDensity) := by
  have hc : Nat.Coprime 2 (∏ p ∈ f.odds, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨hne,hp,_⟩ := mem_odds.mp hp
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)
  have ho : ModDensity (∏ p ∈ f.odds, p)
      (fun w => ∀ p ∈ f.odds, localUnit h s b p w) f.oddDensity := by
    apply ModDensity.prod
    intro p hp
    obtain ⟨hne,hp,hd⟩ := mem_odds.mp hp
    exact ⟨hp,Coord.odd_density (row_good h s hp hd) hp hne b⟩
  apply ((two_density h s b).mul ho hc).congr
  intro w
  rw [allowed,clear_iff]
  constructor
  · rintro ⟨⟨hw,ht⟩,hu⟩
    refine ⟨hw,fun p hp hd => ?_⟩
    by_cases h2 : p = 2
    · subst p
      exact ht hd
    exact hu p (mem_odds.mpr ⟨h2,hp,hd⟩)
  · rintro ⟨hw,hu⟩
    refine ⟨⟨hw,hu 2 Nat.prime_two⟩,?_⟩
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_odds.mp hp
    exact hu p hp hd

end Slope
end Form
end SquarefulTriples
