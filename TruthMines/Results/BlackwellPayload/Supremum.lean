module

public import TruthMines.Results.BlackwellPayload.Length

/-!
# Finite codes at rates approaching the supremum

Measure rates in nats for this calculation. Every finite exact
exchange repeats to give an achievable symmetric rate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical

open Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

def rates := {r : ℝ | ∃ l a : ℕ, 0 < l ∧ 0 < a ∧ r*l ≤ log a ∧ Exact (Fin a) l}

def best := sSup rates

private theorem finite_upper {r : ℝ} (h : r ∈ rates) : r ≤ zeroErrorCapacity * log 2 := by
  obtain ⟨l,a,hl,ha,hr,hx⟩ := h
  have he : Realized (r / log 2) := by
    refine ⟨l,a,hl,ha,?_,hx⟩
    rwa [mul_right_comm,div_mul_cancel₀ _ log_two.ne']
  apply (div_le_iff₀ log_two).mp
  exact le_csSup (s := {r | ZeroErrorAchievable r})
    (show BddAbove {r | ZeroErrorAchievable r} from ⟨0.623,fun _ h ↦ ZeroErrorAchievable.le h⟩)
    he.achievable

theorem finite_bdd : BddAbove rates := ⟨_,fun _ h ↦ finite_upper h⟩

theorem base_rate : log 2 / 2 ∈ rates := by
  obtain ⟨l,a,hl,ha,hr,hx⟩ := start
  exact ⟨l,a,hl,ha,by linarith,hx⟩

theorem best_lower : log 2 / 2 ≤ best := le_csSup finite_bdd base_rate

theorem best_upper : best ≤ zeroErrorCapacity * log 2 :=
  csSup_le ⟨_,base_rate⟩ (fun _ h ↦ finite_upper h)

theorem best_le : best ≤ log 2 :=
  best_upper.trans (by
    linarith only [mul_le_mul_of_nonneg_right zeroErrorCapacity_le log_two.le,log_two])

theorem code_bound {A : Type} [Fintype A] [Nonempty A] {l : ℕ} (hl : 0 < l)
    (hx : Exact A l) : log (Fintype.card A) ≤ best*l := by
  have ha := Fintype.card_pos (α := A)
  let : NeZero (Fintype.card A) := ⟨ha.ne'⟩
  have hp : (0:ℝ) < l := by positivity
  apply (div_le_iff₀ hp).mp
  apply le_csSup finite_bdd
  exact ⟨l,_,hl,ha,(div_mul_cancel₀ _ hp.ne').le,
    hx.relabel (Fintype.equivFin A).symm.toEmbedding⟩

/-- Select the number of initial silences by a largest term of the
binomial expansion, paying only a logarithmic loss. -/
theorem select (n : ℕ) (p : ℝ) :
    ∃ m ≤ n, n * log (1 + exp (-p)) ≤ log (Fintype.card (Msg n m)) - n*log 2 -
      m*p + log ((n:ℝ)+1) := by
  let f (i : ℕ) := exp (-p)^i * n.choose i
  obtain ⟨m,hm,h⟩ := exists_max_image (range (n+1)) f (by simp)
  have he : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
  refine ⟨m,he,?_⟩
  have ht : (1+exp (-p))^n ≤ ((n:ℝ)+1)*(exp (-p)^m * n.choose m) := by
    rw [add_comm (1:ℝ),add_pow]
    simp only [one_pow,mul_one]
    exact (sum_le_sum h).trans_eq (by simp [f])
  have hc := Nat.choose_pos he
  have hs := log_le_log (by positivity) ht
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp] at hs
  rw [messages,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_pow]
  linarith


end TruthMines.BMC.Payload
