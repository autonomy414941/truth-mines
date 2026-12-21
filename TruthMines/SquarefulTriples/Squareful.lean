import TruthMines.SquarefulTriples.Quadrant
import TruthMines.Core.NumberTheory.Campana.Powerful

/-!
# Squareful integers and their canonical squarefree parts
-/

open Finset

noncomputable section

namespace SquarefulTriples

/-- Every prime divisor occurs with multiplicity at least two (`Campana.Full 2`). -/
abbrev Squareful (n : ℕ) : Prop := TruthMines.Core.NumberTheory.Campana.Full 2 n

def root (n : ℕ) := (exists_sq_mul_squarefree n).choose

def part (n : ℕ) := (exists_sq_mul_squarefree n).choose_spec.choose

lemma split (n : ℕ) : part n * root n ^ 2 = n := by
  rw [mul_comm]
  exact (exists_sq_mul_squarefree n).choose_spec.choose_spec.1

lemma part_squarefree (n : ℕ) : Squarefree (part n) :=
  (exists_sq_mul_squarefree n).choose_spec.choose_spec.2

lemma part_pos (n : ℕ) : 0 < part n := Nat.pos_of_ne_zero (part_squarefree n).ne_zero

variable {n a x : ℕ}

lemma root_pos (hn : 0 < n) : 0 < root n := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := split n
  rw [h] at he
  simp at he
  omega

lemma identify (ha : Squarefree a) (hx : 0 < x) (h : a*x^2 = n) :
    part n = a ∧ root n = x := by
  have h₀ : 0 < n := h ▸ Nat.mul_pos (Nat.pos_of_ne_zero ha.ne_zero) (pow_pos hx _)
  have he : part n = a := by
    apply Nat.eq_of_factorization_eq (part_pos n).ne' ha.ne_zero
    intro p
    have hh := congrArg (fun m => Nat.factorization m p) ((split n).trans h.symm)
    simp only [Nat.factorization_mul (part_pos n).ne' (pow_ne_zero _ (root_pos h₀).ne'),
      Nat.factorization_mul ha.ne_zero (pow_ne_zero _ hx.ne'),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
    have := ha.natFactorization_le_one p
    have := (part_squarefree n).natFactorization_le_one p
    omega
  have hh := split n
  rw [he] at hh
  have hs := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha.ne_zero) (hh.trans h.symm)
  exact ⟨he,by nlinarith⟩

lemma squareful_iff (ha : Squarefree a) (hx : 0 < x) :
    Squareful (a*x^2) ↔ a ∣ x := by
  constructor
  · intro h
    have hs : a.primeFactors ⊆ x.primeFactors := by
      intro p hp
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      refine Nat.mem_primeFactors.mpr ⟨hp,?_,hx.ne'⟩
      have hh := h p hp (dvd_mul_of_dvd_left hd _)
      have hh' := (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha.ne_zero
        (pow_ne_zero _ hx.ne'))).mp hh
      rw [Nat.factorization_mul ha.ne_zero (pow_ne_zero _ hx.ne'),Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh'
      rw [hp.dvd_iff_one_le_factorization hx.ne']
      have := ha.natFactorization_le_one p
      omega
    rw [← Nat.prod_primeFactors_of_squarefree ha]
    exact (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd x)
  · intro h p hp hd
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow_of_dvd
    rcases hp.dvd_mul.mp hd with h'|h'
    · exact h'.trans h
    · exact hp.dvd_of_dvd_pow h'

lemma part_dvd_root (hn : 0 < n) (h : Squareful n) : part n ∣ root n :=
  (squareful_iff (part_squarefree n) (root_pos hn)).mp (by rwa [split])

end SquarefulTriples
