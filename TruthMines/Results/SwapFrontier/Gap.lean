module

public import TruthMines.Results.SwapFrontier.Bounds

/-!
# An increasing quantity in a hypothetical infinite solo execution

If the process has rank r, the sum of its signed gaps from all m
slots is m r minus the sum of the shared ranks. Taking a higher rank
strictly increases this quantity. In the other case, before reaching
the threshold, it increases by precisely half the remaining allowance.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

structure Stream (n m : ℕ) where
  pos : 0 < m
  i : Fin n
  cfg : ℕ → Config n m
  regular : ∀ t, Regular (cfg t)
  active : ∀ t, ((cfg t).pc i).tok.rank < limit n
  step : ∀ t, cfg (t+1) = (cfg t).fire pos i

namespace Stream

variable (s : Stream n m)

def proc (t : ℕ) := (s.cfg t).pc s.i
def rank (t : ℕ) := (s.proc t).tok.rank
def index (t : ℕ) := addr s.pos (s.proc t).tick
def bank (t : ℕ) := (s.cfg t).mem
def old (t : ℕ) := s.bank t (s.index t)
def gap (t : ℕ) := (m : ℚ) * s.rank t - ∑ a, (s.bank t a).rank

theorem next (t : ℕ) : s.proc (t+1) = advance n m (s.proc t) (s.old t) := by
  unfold proc
  rw [s.step,Config.self]
  rfl

theorem write (t : ℕ) :
    s.bank (t+1) = update (s.bank t) (s.index t) (s.proc t).tok := by
  unfold bank
  rw [s.step]
  rfl

theorem rank_lt (t : ℕ) : s.rank t < limit n := s.active t

theorem fuel (t : ℕ) : 0 < (s.proc t).fuel := (s.regular t).fuel s.i

theorem rise (t : ℕ) : s.rank t < s.rank (t+1) := by
  unfold rank
  rw [s.next,advance]
  split
  next h => exact h
  next h => exact boost_gt s.pos (s.active t) (s.fuel t) (le_of_not_gt h)

theorem ranks : StrictMono s.rank := strictMono_nat_of_lt_succ s.rise

theorem grow (t : ℕ) : s.gap t < s.gap (t+1) := by
  have eq : (∑ a, (s.bank (t+1) a).rank) = (∑ a, (s.bank t a).rank) +
      s.rank t - (s.old t).rank := by
    rw [s.write,sum_replace (s.bank t) Token.rank]
    rfl
  unfold gap
  rw [eq]
  have lt := s.rank_lt (t+1)
  unfold rank at lt ⊢
  rw [s.next,advance] at lt ⊢
  split at lt
  next h =>
    rw [ite_eq_left h]
    simp only
    have pos : (0 : ℚ) < m := by exact_mod_cast s.pos
    linarith [mul_lt_mul_of_pos_left h pos]
  next h =>
    rw [ite_eq_right h]
    simp only at lt ⊢
    linarith [boost_exact s.pos lt,s.fuel t]

theorem gaps : StrictMono s.gap := strictMono_nat_of_lt_succ s.grow

end Stream
end TruthMines.Results.SwapFrontier
