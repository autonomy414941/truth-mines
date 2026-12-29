module

public import TruthMines.Results.Cobham.Substitution

/-!
# Letters with two returning copies

Among the descendants of a letter b that can return to b, every
letter occurs at most once in any given iterate unless some iterate
of b contains two copies of b itself.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Finset
open scoped Classical

variable {A : Type} (σ : A → List A)

/-- A returning branch in the substitution graph. -/
def Branch (a : A) : Prop := ∃ k : ℕ, 0 < k ∧ 2 ≤ (word σ k a).count a

variable [Fintype A]

def descendants (b : A) : Finset A := univ.filter (Reach σ b)

@[simp] theorem mem_descendants (b c : A) : c ∈ descendants σ b ↔ Reach σ b c := by
  simp [descendants]

theorem descendants_pos (b : A) : 0 < (descendants σ b).card :=
  card_pos.mpr ⟨b, (mem_descendants ..).mpr (reach_self σ b)⟩

variable {σ} {a b c : A}

theorem Reach.fewer (h : Reach σ b c) (h' : ¬ Reach σ c b) :
    (descendants σ c).card < (descendants σ b).card := by
  apply card_lt_card
  constructor
  · intro d hd
    exact (mem_descendants ..).mpr (h.trans ((mem_descendants ..).mp hd))
  · intro hsub
    exact h' ((mem_descendants ..).mp (hsub ((mem_descendants ..).mpr (reach_self σ b))))

theorem count_le_one (h : ¬ Branch σ b) (h' : Reach σ c b) (p : ℕ) (hp : 0 < p) :
    (word σ p b).count c ≤ 1 := by
  obtain ⟨k,hk⟩ := h'
  by_contra! htwo
  refine h ⟨p+k,by omega,?_⟩
  rw [count_add]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun t => (word σ p b).count t * (word σ k t).count b)
    (fun _ _ => Nat.zero_le _) (mem_univ c))
  exact (show 2 ≤ _ from htwo).trans (Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr hk))

theorem Branch.replicates (h : Branch σ b) :
    ∃ k : ℕ, 0 < k ∧ ∀ n, 2 * len σ b n ≤ len σ b (n+k) := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,fun n => ?_⟩
  rw [Nat.add_comm,len_add]
  exact (Nat.mul_le_mul_right _ h).trans (Finset.single_le_sum
    (f := fun t => (word σ k b).count t * len σ t n) (fun _ _ => Nat.zero_le _) (mem_univ b))

omit [Fintype A] in
theorem double_many {u : ℕ → ℕ} {k : ℕ} (h : ∀ n, 2 * u n ≤ u (n+k)) (n j : ℕ) :
    2 ^ j * u n ≤ u (n + j*k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Nat.succ_mul j, ← Nat.add_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (h _)

theorem Branch.positive (h : Branch σ b) (n : ℕ) : 0 < len σ b n := by
  obtain ⟨k,hk,hd⟩ := h.replicates
  have he := double_many hd 0 n
  rw [len_zero, mul_one, zero_add] at he
  have hh : n ≤ n * k := Nat.le_mul_of_pos_right _ hk
  by_contra! hz
  have hl := len_upper σ b n (n*k-n)
  rw [Nat.add_sub_of_le hh,Nat.eq_zero_of_le_zero hz,zero_mul] at hl
  exact (show 0 < (2 : ℕ) ^ n by positivity).not_ge (he.trans hl)

theorem common_period (σ : A → List A) :
    ∃ m : ℕ, 0 < m ∧ ∀ b, Branch σ b → ∀ n, 2 * len σ b n ≤ len σ b (n+m) := by
  have hex (b : A) : ∃ k : ℕ, 0 < k ∧
      (Branch σ b → ∀ n, 2 * len σ b n ≤ len σ b (n+k)) := by
    by_cases h : Branch σ b
    · obtain ⟨k,hk,hd⟩ := h.replicates
      exact ⟨k,hk,fun _ => hd⟩
    exact ⟨1,by omega,fun he => (h he).elim⟩
  choose k hk hd using hex
  let m := ∏ b, k b
  have hm : 0 < m := Finset.prod_pos fun i _ => hk i
  refine ⟨m,hm,fun b hb n => ?_⟩
  obtain ⟨j,hj⟩ := show k b ∣ m from Finset.dvd_prod_of_mem k (mem_univ b)
  have hj' : 0 < j := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hj; omega)
  rw [hj,mul_comm (k b)]
  exact le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 2 ^ j from by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ j from hj')))
    (double_many (hd b hb) n j)

end TruthMines.Cobham.Morphism
