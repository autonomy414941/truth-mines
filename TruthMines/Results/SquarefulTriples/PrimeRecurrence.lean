module

public import TruthMines.Results.SquarefulTriples.Population

/-!
# The local recurrence for counting squareful multiples

Removing p² from a squareful multiple of p leaves either a squareful
number or a number in which p occurs exactly once and all other primes
occur at least twice.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {p d n k : ℕ}

def relaxed (p d n : ℕ) := d ∣ n ∧ Squareful (p^2*n)

lemma strip_power (hp : p.Prime) (hs : Squareful (p^k*n)) (he : p ∣ n → p^2 ∣ n) :
    Squareful n := by
  intro q hq hqn
  by_cases hh : q = p
  · subst q; exact he hqn
  have hc := (Nat.coprime_primes hq hp).mpr hh
  exact ((hc.pow_left 2).pow_right k).dvd_of_dvd_mul_left
    (hs q hq (dvd_mul_of_dvd_right hqn _))

lemma add_power (hp : p.Prime) (hk : 2 ≤ k) (hs : Squareful n) : Squareful (p^k*n) := by
  intro q hq hqn
  rcases hq.dvd_mul.mp hqn with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  exact dvd_mul_of_dvd_right (hs q hq h) _

lemma relaxed_split (hp : p.Prime) (hc : p.Coprime d) (n : ℕ) :
    relaxed p d n ↔ multiple d n ∨ dilate p (omitPrime p d) n := by
  constructor
  · rintro ⟨hd,hs⟩
    by_cases h : Squareful n
    · exact .inl ⟨hd,h⟩
    have hu : ¬(p ∣ n → p^2 ∣ n) := fun he => h (strip_power hp hs he)
    push Not at hu
    obtain ⟨⟨m,rfl⟩,hm⟩ := hu
    have hn : ¬ p ∣ m := by
      intro hd'
      exact hm (by rw [sq]; exact mul_dvd_mul (dvd_refl _) hd')
    rw [← mul_assoc,← pow_succ] at hs
    exact .inr ⟨m,rfl,⟨hc.symm.dvd_of_dvd_mul_left hd,strip_power hp hs
      (fun he => (hn he).elim)⟩,hn⟩
  · rintro (⟨hd,hs⟩|⟨m,rfl,⟨hd,hs⟩,_⟩)
    · exact ⟨hd,add_power hp le_rfl hs⟩
    refine ⟨dvd_mul_of_dvd_right hd _,?_⟩
    rw [← mul_assoc,← pow_succ]
    exact add_power hp (by decide) hs

lemma disjoint_layer (hp : p.Prime) (n : ℕ) (h : multiple d n) :
    ¬ dilate p (omitPrime p d) n := by
  rintro ⟨m,rfl,_,hn⟩
  have he := h.2 p hp (dvd_mul_right _ _)
  rw [sq] at he
  exact hn (Nat.dvd_of_mul_dvd_mul_left hp.pos he)

lemma layer_two (hp : p.Prime) (hc : p.Coprime d) (n : ℕ) :
    multiple (p*d) n ↔ dilate (p^2) (relaxed p d) n := by
  constructor
  · rintro ⟨hd,hs⟩
    obtain ⟨m,rfl⟩ := hs p hp ((dvd_mul_right _ _).trans hd)
    exact ⟨m,rfl,(hc.symm.pow_right 2).dvd_of_dvd_mul_left
      ((dvd_mul_left _ _).trans hd),hs⟩
  · rintro ⟨m,rfl,hd,hs⟩
    exact ⟨mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0)) hd,hs⟩

lemma prime_recurrence (hp : p.Prime) (hc : p.Coprime d) (t : ℝ) :
    total (multiple (p*d)) t = total (multiple d) (t/(p:ℝ)^2) +
      total (multiple d) (t/(p:ℝ)^3) - total (multiple (p*d)) (t/(p:ℝ)^3) := by
  rw [total_congr t (layer_two hp hc),total_dilate _ (pow_pos hp.pos _),Nat.cast_pow,
    total_congr _ (relaxed_split hp hc),total_union _ (disjoint_layer hp),
    total_dilate _ hp.pos,← div_mul_eq_div_div,← pow_succ,omit_split hc (t/(p:ℝ)^3)]
  ring

end SquarefulTriples.Hyperbola
