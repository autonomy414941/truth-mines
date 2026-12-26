module

public import TruthMines.Results.PositiveTwists.Absolute

/-! # Reassembling the full Euler product from the interpolation variables -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

def sourceL (Q : Quadratic ℓ) (i : Idx ℓ) (s : ℂ) : ℂ :=
  match i.1 with
  | .std => (joint Q.χ i.2.η).LFunction s
  | .sym => i.2.η.LFunction s
  | .alt => 1

variable (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (i : Idx ℓ) {z : ℂ}

theorem source_eq {s : ℂ} (hs : 1 < s.re) :
    sourceL Q i s = exp (∑' p, ∑' n, logTerm (reference Q i) s p n) := by
  rcases i with ⟨v,w⟩
  cases v
  · refine (Prime.exp_log (joint Q.χ w.η) hs).symm.trans (congrArg exp (tsum_congr fun p => ?_))
    exact (Prime.log_prime _ hs p).tsum_eq.symm
  · refine (Prime.exp_log w.η hs).symm.trans (congrArg exp (tsum_congr fun p => ?_))
    exact (Prime.log_prime _ hs p).tsum_eq.symm
  · simp [sourceL, logTerm, reference]

variable (v : Free b → Nat.Primes → ℂ × ℂ) (t : Free b)

theorem log_identity (p : Nat.Primes) (hz : 1 < (1/2+z).re) :
    pairing (Blocks.row Q S.primes i p) (v t p) * rate p z +
      remainder Q S t i p (v t p) z =
        (∑' n, i.1.term (S.values Q.sign v t) i.2 (1/2+z) p n) -
        (∑' n, logTerm (reference Q i) (1/2+z) p n) := by
  have h := ((term_abs Q S i v t hz).powers p).sub ((reference_abs Q i hz).powers p)
  rw [← ((term_abs Q S i v t hz).powers p).tsum_sub ((reference_abs Q i hz).powers p)]
  let w := pairing (Blocks.row Q S.primes i p) (v t p) * rate p z
  have hl : HasSum (fun n : ℕ => if n = 0 then w else 0) w := by
    simpa using hasSum_ite_eq 0 w
  have he :
      (fun n => i.1.term (S.values Q.sign v t) i.2 (1/2+z) p n -
        logTerm (reference Q i) (1/2+z) p n) -
      (fun n : ℕ => if n = 0 then w else 0) = piece Q S t i p (v t p) z := by
    funext n
    rw [Pi.sub_apply, term_eq, logTerm, logTerm, piece, residual]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_add, ite_true, Nat.cast_one, div_one, pow_one, w, rate_step]
      ring
    simp only [ite_eq_right hn, ite_eq_right (show n+1 ≠ 1 by omega), sub_zero, sub_div, sub_mul]
  have ho := congrArg (fun f : ℕ → ℂ => ∑' n, f n) he.symm
  have hu := h.tsum_sub hl.summable
  rw [hl.tsum_eq] at hu
  exact (congrArg (w + ·) (ho.trans hu)).trans (add_sub_cancel _ _)

theorem recover (hz : 1 < (1/2+z).re) :
    sourceL Q i (1/2+z) *
      exp (∑' p, (pairing (Blocks.row Q S.primes i p) (v t p) * rate p z +
        remainder Q S t i p (v t p) z)) =
      exp (∑' p, ∑' n, i.1.term (S.values Q.sign v t) i.2 (1/2+z) p n) := by
  simp_rw [log_identity Q S i v t _ hz]
  rw [source_eq Q i hz, ← exp_add, (term_abs Q S i v t hz).primes.tsum_sub
    (reference_abs Q i hz).primes, add_sub_cancel]

end Local

end TruthMines.Results.PositiveTwists
