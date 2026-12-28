module

public import TruthMines.Results.SquarefulTriples.RawContent

/-!
# Recovering a conic from its primitive reduction

A prime missing from the square root of a primitive summand must divide
the square root of the common content. This costs just one factor of the
latter in the estimate of the radical of the whole triple.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

@[expose] public noncomputable section

namespace SquarefulTriples

lemma factor_after_division {g n a x : ℕ} (hg : 0 < g) (hn : 0 < n)
    (ha : Squarefree a) (hx : 0 < x) (h : g^2*n = a^3*x^2) :
    part n = a ∧ part n ∣ g*root n := by
  have he : part n*(g*root n)^2 = g^2*n := by
    calc
      _ = g^2*(part n*root n^2) := by ring
      _ = _ := by rw [split]
  have he' : a*(a*x)^2 = g^2*n := by rw [h]; ring
  obtain ⟨hl,hr⟩ := identify (part_squarefree n) (Nat.mul_pos hg (root_pos hn)) he
  obtain ⟨hl',hr'⟩ := identify ha (Nat.mul_pos (Nat.pos_of_ne_zero ha.ne_zero) hx) he'
  rw [← hl,← hr,hl',hr']
  exact ⟨rfl,dvd_mul_right _ _⟩

lemma prime_after_division {g n p : ℕ} (hd : part n ∣ g*root n)
    (hp : Nat.Prime p) (hpn : p ∣ n) : p ∣ g ∨ p ∣ root n := by
  rw [← split n,hp.dvd_mul] at hpn
  exact hpn.elim (fun h => hp.dvd_mul.mp (h.trans hd))
    (fun h => .inr (hp.dvd_of_dvd_pow h))

lemma raw_radical {t : RawTriple} {g : ℕ} (hg : 0 < g) (ht : Admissible t)
    (ha : part t.1 ∣ g*root t.1) (hb : part t.2.1 ∣ g*root t.2.1)
    (hc : part t.2.2 ∣ g*root t.2.2) :
    rad t ≤ g * (root t.1 * root t.2.1 * root t.2.2) := by
  have h₀ := Nat.mul_pos hg (Nat.mul_pos (Nat.mul_pos (root_pos ht.1)
    (root_pos ht.2.1)) (root_pos (sum_pos ht)))
  have he : (t.1 * t.2.1 * t.2.2).primeFactors ⊆
      (g * (root t.1 * root t.2.1 * root t.2.2)).primeFactors := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,h₀.ne'⟩
    simp only [hp.dvd_mul] at hd ⊢
    have := prime_after_division ha hp
    have := prime_after_division hb hp
    have := prime_after_division hc hp
    tauto
  apply Nat.le_of_dvd h₀
  exact (prod_dvd_prod_of_subset _ _ (fun n => n) he).trans (Nat.prod_primeFactors_dvd _)

lemma raw_weight {t : RawTriple} {g : ℕ} (hg : 0 < g) (ht : Admissible t)
    (ha : part t.1 ∣ g*root t.1) (hb : part t.2.1 ∣ g*root t.2.1)
    (hc : part t.2.2 ∣ g*root t.2.2) :
    (key t).weight * (rad t)^2 ≤ g^2*t.2.2*t.2.2^2 := by
  have he := ht.2.2.1
  calc
    _ ≤ (key t).weight * (g * (root t.1 * root t.2.1 * root t.2.2))^2 := by
      gcongr; exact raw_radical hg ht ha hb hc
    _ = g^2 * (part t.2.2 * root t.2.2^2) *
        (part t.1 * root t.1^2 * (part t.2.1 * root t.2.1^2)) := by
      simp only [TruthMines.Core.NumberTheory.Campana.Form.weight, key]; ring
    _ = g^2*t.2.2 * (t.1*t.2.1) := by rw [split,split,split]
    _ ≤ _ := by rw [sq t.2.2]; gcongr <;> omega

end SquarefulTriples
