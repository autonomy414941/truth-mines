module

public import TruthMines.Results.SquarefulTriples.Triples
public import TruthMines.Results.SquarefulTriples.Denominator

/-!
# Radical saving from squarefree parts

For a squareful integer `n = a x²` each prime divisor already divides `x`.
It follows that the square of the radical times the product of the three
squarefree parts is at most the cube of the largest entry.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

@[expose] public noncomputable section

namespace SquarefulTriples

variable {t : RawTriple}

lemma prime_dvd_root {p n : ℕ} (hn : 0 < n) (h : Squareful n)
    (hp : Nat.Prime p) (hd : p ∣ n) : p ∣ root n := by
  rw [← split n] at hd
  rcases hp.dvd_mul.mp hd with ha|hx
  · exact ha.trans (part_dvd_root hn h)
  · exact hp.dvd_of_dvd_pow hx

lemma radical_roots (ht : Good t) : rad t ≤ root t.1 * root t.2.1 * root t.2.2 := by
  obtain ⟨ha,hx,hy,hz⟩ := ht
  have hc := sum_pos ha
  have h₀ := Nat.mul_pos (Nat.mul_pos (root_pos ha.1) (root_pos ha.2.1)) (root_pos hc)
  have he : (t.1 * t.2.1 * t.2.2).primeFactors ⊆
      (root t.1 * root t.2.1 * root t.2.2).primeFactors := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,h₀.ne'⟩
    rw [hp.dvd_mul,hp.dvd_mul] at hd ⊢
    exact hd.imp (Or.imp (prime_dvd_root ha.1 hx hp) (prime_dvd_root ha.2.1 hy hp))
      (prime_dvd_root hc hz hp)
  apply Nat.le_of_dvd h₀
  exact (prod_dvd_prod_of_subset _ _ (fun n => n) he).trans (Nat.prod_primeFactors_dvd _)

lemma radical_weight (ht : Good t) : (key t).weight * (rad t)^2 ≤ t.2.2^3 := by
  have he := ht.1.2.2.1
  calc
    _ ≤ (key t).weight * (root t.1 * root t.2.1 * root t.2.2)^2 := by
      gcongr; exact radical_roots ht
    _ = part t.1 * root t.1^2 * (part t.2.1 * root t.2.1^2) *
        (part t.2.2 * root t.2.2^2) := by
      simp only [TruthMines.Core.NumberTheory.Campana.Form.weight, key]; ring
    _ = t.1 * t.2.1 * t.2.2 := by rw [split,split,split]
    _ ≤ _ := by
      rw [pow_succ,sq]
      gcongr <;> omega

lemma radical_ratio {T X : ℝ} (ht : Good t) (hX : (t.2.2 : ℝ) ≤ X^4)
    (hT : 0 < T) (hk : T ≤ (key t).weight) :
    (rad t : ℝ) ≤ X^2 / √T * t.2.2 := by
  have hm := Real.sqrt_pos_of_pos hT
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hT.le,mul_pow,← pow_mul]
  calc
    _ ≤ ((key t).weight : ℝ) * (rad t : ℝ)^2 := by rw [mul_comm]; gcongr
    _ ≤ (t.2.2 : ℝ)^3 := by exact_mod_cast radical_weight ht
    _ = (t.2.2 : ℝ)* (t.2.2 : ℝ)^2 := by ring
    _ ≤ _ := by exact mul_le_mul_of_nonneg_right hX (sq_nonneg _)

end SquarefulTriples
