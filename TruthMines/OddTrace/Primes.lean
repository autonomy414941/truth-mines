module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Selecting the exact odd support

Removing five from a prescribed set leaves a squarefree product of
inert odd primes. The factor two switches its square class at five
without changing its odd valuations.
-/

@[expose] public section


namespace TruthMines.OddTrace

/-- The odd primes which are not split in the quadratic field. -/
def Eligible (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ (p = 5 ∨ ¬IsSquare (5 : ZMod p))

structure Prepared (S : Finset ℕ) (N : ℕ) : Prop where
  eligible : Eligible S
  pos : 0 < N
  unit : (N : ZMod 5) ≠ 0
  five : 5 ∈ S ↔ ¬IsSquare (N : ZMod 5)
  support : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → (p ∈ S ↔ p ∣ N)
  simple : ∀ p ∈ S, p ≠ 5 → ∃ b : ℕ, N = p * b ∧ ¬p ∣ b

private theorem switch_five (x : ZMod 5) (hx : x ≠ 0) :
    IsSquare (2*x) ↔ ¬IsSquare x := by
  revert x
  unfold IsSquare
  decide

private theorem choose_factor (S : Finset ℕ) (M : ℕ) (hM : (M : ZMod 5) ≠ 0) :
    ∃ a : ℕ, (a = 1 ∨ a = 2) ∧ (5 ∈ S ↔ ¬IsSquare ((a*M : ℕ) : ZMod 5)) := by
  by_cases h : 5 ∈ S ↔ ¬IsSquare (M : ZMod 5)
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  refine ⟨2,Or.inr rfl,?_⟩
  push_cast
  rw [switch_five _ hM]
  tauto

private theorem prod_test (S : Finset ℕ) (h : ∀ q ∈ S, Nat.Prime q)
    (p : ℕ) (hp : p.Prime) : p ∣ (∏ q ∈ S, q) ↔ p ∈ S := by
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,e⟩
    have he := (Nat.prime_dvd_prime_iff_eq hp (h q hq)).mp e
    exact he.symm ▸ hq
  · intro he
    exact ⟨p,he,dvd_refl _⟩

theorem prepare {S : Finset ℕ} (h : Eligible S) : ∃ N : ℕ, Prepared S N := by
  let A := S.erase 5
  have hA : ∀ q ∈ A, Nat.Prime q := fun q hq => (h q (Finset.mem_of_mem_erase hq)).1
  let M := ∏ q ∈ A, q
  have hm : (M : ZMod 5) ≠ 0 := by
    unfold M
    rw [Ne, ZMod.natCast_eq_zero_iff, prod_test A hA 5 (by decide)]
    exact Finset.notMem_erase _ _
  obtain ⟨a,ha,he⟩ := choose_factor S M hm
  have h₀ : ((a*M : ℕ) : ZMod 5) ≠ 0 := by
    rcases ha with rfl|rfl
    · simpa using hm
    · push_cast
      have hv : ∀ x : ZMod 5, 2*x = 0 → x = 0 := by decide
      exact fun hh => hm (hv _ hh)
  have hu (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) : ¬p ∣ a := by
    rcases ha with rfl|rfl
    · exact hp.not_dvd_one
    · exact fun e => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)
  refine ⟨a*M,h, Nat.pos_of_ne_zero (fun e => h₀ (by rw [e,Nat.cast_zero])),h₀,he,?_,?_⟩
  · intro p hp hp₂ hp₅
    change p ∈ S ↔ p ∣ a * ∏ q ∈ A, q
    rw [hp.dvd_mul, or_iff_right (hu p hp hp₂), prod_test A hA p hp]
    simp [A,hp₅]
  · intro p hp hp₅
    obtain ⟨hpr,hp₂,_⟩ := h p hp
    have hm' : p ∈ A := Finset.mem_erase.mpr ⟨hp₅,hp⟩
    refine ⟨a * ∏ q ∈ A.erase p, q,?_,?_⟩
    · rw [mul_left_comm p a,Finset.mul_prod_erase A (fun q => q) hm']
    · rw [hpr.dvd_mul,or_iff_right (hu p hpr hp₂),prod_test _ (fun q hq =>
        hA q (Finset.mem_of_mem_erase hq)) p hpr]
      exact Finset.notMem_erase _ _

end TruthMines.OddTrace
