module

public import TruthMines.BlackwellPerfect.Bound
public import TruthMines.BlackwellInterleave.Capacity

/-!
# Strict separation of fixed-length zero error from vanishing error

Both capacities are measured symmetrically in bits per channel use
with arbitrary deterministic feedback codes. At every finite block
length the sum of rates of a perfect code is at most 1.246.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- For every pair of finite nonempty alphabets and every block length,
perfect decoding forces a sum rate at most 1.246 bits per use. -/
theorem blackwell_zero_error_converse {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    log (Fintype.card A) + log (Fintype.card B) ≤ 1.246 * n * log 2 := by
  convert Perfect.sum_rate talk he using 1
  ring

/-- Symmetric rates in the closure with zero error at each block
length in the witnessing sequence. -/
def ZeroErrorAchievable (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n a b : ℕ, N ≤ n ∧ 0 < a ∧ 0 < b ∧
    (r - ε) * n * log 2 ≤ log a ∧ (r - ε) * n * log 2 ≤ log b ∧
    ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
      Talk n f g ∧ ∀ i j, f i j = j ∧ g i j = i

def zeroErrorCapacity : ℝ := sSup {r | ZeroErrorAchievable r}

private theorem zero_perfect : ZeroErrorAchievable 0 := by
  intro ε hε n
  let x : Fin 1 → Word Bool n := fun _ _ ↦ false
  have ht := (talk_word n x x).post (fun _ _ ↦ (0 : Fin 1)) (fun _ _ ↦ (0 : Fin 1))
  have hz : (0 - ε) * n * log 2 ≤ log (↑(1 : ℕ)) := by
    simp only [Nat.cast_one, log_one, zero_sub, neg_mul, neg_nonpos]
    exact mul_nonneg (by positivity) (log_pos (by norm_num)).le
  exact ⟨n,1,1,le_rfl,Nat.one_pos,Nat.one_pos,hz,hz,_,_,ht,
    fun _ _ ↦ ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩⟩

theorem ZeroErrorAchievable.le {r : ℝ} (h : ZeroErrorAchievable r) : r ≤ 0.623 := by
  by_contra! hr
  let ε := (r-0.623)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n,a,b,hn,ha,hb,h₁,h₂,f,g,ht,he⟩ := h ε hε 1
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  have hc := blackwell_zero_error_converse ht he
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have he' : 0.623 < r-ε := by unfold ε; linarith
  have hl := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he' hp)
    (log_pos (show (1 : ℝ) < 2 by norm_num))
  linarith

theorem zeroErrorCapacity_le : zeroErrorCapacity ≤ 0.623 :=
  csSup_le ⟨0,zero_perfect⟩ (fun _ hr ↦ ZeroErrorAchievable.le hr)

/-- Even with feedback, the two notions of capacity differ by
at least 0.0101358 bits per use in each direction. -/
theorem zeroErrorCapacity_gap : zeroErrorCapacity + 0.0101358 ≤ symmetricCapacity := by
  linarith [zeroErrorCapacity_le, le_symmetricCapacity]

theorem zeroErrorCapacity_lt_symmetricCapacity : zeroErrorCapacity < symmetricCapacity := by
  linarith [zeroErrorCapacity_gap]


end TruthMines.BMC
