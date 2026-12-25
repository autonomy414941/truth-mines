module

public import TruthMines.Results.AbcDensity.Blocks

/-!
# The cost of the two orderings

One factorial comes from the simplex of exponents and the other from
marking one prime factor at each recursion. The prime supply is required
to survive deletion of previously chosen primes.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace TruthMines.Results.AbcDensity

def supply (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / ((p:ℝ) * log p)

def Reserve (P : Finset ℕ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ Q ⊆ P, #P ≤ #Q + n → A ≤ supply Q

variable {P Q : Finset ℕ} {m n p : ℕ} {Y H A : ℝ}

lemma Reserve.weaken (h : Reserve P m A) (hn : n ≤ m) : Reserve P n A :=
  fun _ hq hc => h _ hq (hc.trans (Nat.add_le_add_left hn _))

lemma Reserve.spend (h : Reserve P m A) (hq : Q ⊆ P) (hc : #P + n ≤ #Q + m) :
    Reserve Q n A :=
  fun _ hq' hc' => h _ (hq'.trans hq) (by omega)

lemma Reserve.remove (h : Reserve P (n+1) A) (hp : p ∈ P) : Reserve (P.erase p) n A := by
  apply h.spend (erase_subset ..)
  rw [card_erase_of_mem hp]
  have := card_pos.mpr ⟨p,hp⟩
  omega

lemma Reserve.delete {s : Finset ℕ} (h : Reserve P m A) (hs : #s + n ≤ m) :
    Reserve (P \ s) n A := by
  apply h.spend sdiff_subset
  have he : #P ≤ #(P \ s) + #s := card_le_card_sdiff_add_card
  omega

private lemma prime_step (hp : p.Prime) (ha : 0 ≤ A) (hy : 0 ≤ Y) (n : ℕ)
    (F : ℕ → ℝ)
    (h : ∀ j ∈ range (⌊Y/log p⌋₊+1), (A * (Y-j*log p))^n ≤ (n.factorial:ℝ)^2 * F j) :
    (1 / ((p:ℝ) * log p)) * (A^n * Y^(n+1)) ≤
      ((n+1:ℝ) * (n.factorial:ℝ)^2) *
        (1 / (p:ℝ) * ∑ j ∈ range (⌊Y/log p⌋₊+1), F j) := by
  have hl := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have he := simplex hy hl n
  have hs := sum_le_sum h
  simp only [mul_pow,← mul_sum] at hs
  calc
    _ ≤ (1 / ((p:ℝ) * log p)) *
        (A^n * ((n+1:ℝ) * log p * ∑ j ∈ range (⌊Y/log p⌋₊+1), (Y - j*log p)^n)) := by
          gcongr
    _ = (n+1:ℝ) / p * (A^n * ∑ j ∈ range (⌊Y/log p⌋₊+1), (Y - j*log p)^n) := by
      have hp' := hp.pos
      field_simp
    _ ≤ (n+1:ℝ) / p * ((n.factorial:ℝ)^2 * ∑ j ∈ range (⌊Y/log p⌋₊+1), F j) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem block_weight (ha : 0 ≤ A) (hr : Reserve P n A)
    (hP : ∀ p ∈ P, p.Prime ∧ log p ≤ H) (hy : 0 ≤ Y) :
    (A*Y)^n ≤ (n.factorial:ℝ)^2 * weight (block P n (n*H + Y)) := by
  induction n generalizing P Y with
  | zero =>
    have h₁ : 1 ∈ block P 0 (((0:ℕ):ℝ)*H + Y) := by
      simp [mem_block,supported,hy]
    have he := single_le_sum (f := fun w => (1:ℝ) / ABC.radical w) (fun _ _ => by positivity) h₁
    simpa [weight,ABC.radical] using he
  | succ n ih =>
    have hs (p) (hp : p ∈ P) := prime_step (hP p hp).1 ha hy n
      (fun j => weight (block (P.erase p) n (n*H + (Y-j*log p)))) (by
        intro j hj
        have hl := log_pos (show (1:ℝ) < p by exact_mod_cast (hP p hp).1.one_lt)
        exact ih (hr.remove hp) (fun q hq => hP q (mem_of_mem_erase hq))
          (budget_nonneg hy hl hj))
    have hg := sum_le_sum hs
    rw [← sum_mul,← mul_sum] at hg
    have hu := hr P Subset.rfl (Nat.le_add_right ..)
    calc
      _ = A * (A^n * Y^(n+1)) := by rw [mul_pow,pow_succ A]; ring
      _ ≤ supply P * (A^n * Y^(n+1)) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ _ := hg.trans ((mul_le_mul_of_nonneg_left (block_recursion hP n Y)
        (by positivity : 0 ≤ (n+1:ℝ) * (n.factorial:ℝ)^2)).trans_eq (by
          rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; ring))

/-- The factor on the right is valid also at zero, for an unrestricted coordinate. -/
def bonus (n : ℕ) : ℝ := exp (2*((n:ℝ)-1)) / (n+1:ℝ)^2

lemma bonus_pos (n : ℕ) : 0 < bonus n := by unfold bonus; positivity

theorem block_bonus (ha : 0 ≤ A) (hr : Reserve P n A)
    (hP : ∀ p ∈ P, p.Prime ∧ log p ≤ H) (hy : 0 ≤ Y) (hn : (n:ℝ)^2 ≤ A*Y) :
    bonus n ≤ weight (block P n (n*H + Y)) := by
  have hs := (pow_le_pow_left₀ (sq_nonneg _) hn n).trans (block_weight ha hr hP hy)
  have hf := pow_le_pow_left₀ (by positivity) (factorial_exp n) 2
  have hfn := Nat.factorial_pos n
  rw [bonus,div_le_iff₀ (by positivity),two_mul,exp_add,← sq]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n.factorial:ℝ)^2 by positivity)
  rw [mul_pow,mul_pow,← pow_mul,mul_comm n 2,pow_mul] at hf
  exact hf.trans ((mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring))

end TruthMines.Results.AbcDensity
