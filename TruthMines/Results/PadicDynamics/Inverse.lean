module

public import TruthMines.Results.PadicDynamics.Statement
public import TruthMines.Results.PadicDynamics.Residues

/-!
# Realizing every symbolic sequence

Given the desired residues, the usual series of inverse branches
converges. It gives an actual p-adic integer with exactly that
itinerary. In the 3x+1 case this is the inverse parity map Φ.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics.ResidueMap

open Core.Combinatorics.Words Filter BetaExpansions Finset PadicInt

variable {p : ℕ} [hp : Fact p.Prime] (T : ResidueMap p) (e : ℕ → ZMod p)

theorem inverse_eq (i : ℕ) :
    (p : ℤ_[p]) * T.inverse e (i+1) = T.a (e i) * T.inverse e i + T.b (e i) := by
  have hs : Summable (T.term e i) := .of_norm_bounded
    (summable_geometric_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one) (T.term_bound e i)
  have hn : (T.a (e i) : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp
    ((Padic.norm_intCast_eq_one_iff.mpr (T.unit (e i))).trans_ne one_ne_zero)
  apply PadicInt.ext
  simp only [PadicInt.coe_mul,coe_natCast,PadicInt.coe_add,coe_intCast]
  change (p : ℚ_[p]) * (∑' m, T.term e (i+1) m) =
    T.a (e i) * (∑' m, T.term e i m) + T.b (e i)
  rw [hs.tsum_eq_zero_add]
  simp only [term_succ,tsum_mul_left,show T.term e i 0 =
    -(T.b (e i) : ℚ_[p]) / T.a (e i) by simp [term]]
  field_simp
  ring

theorem realizes : T.symbols (T.inverse e 0) = digits e := by
  have hs (i : ℕ) : T.step^[i] (T.inverse e 0) = T.inverse e i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, (T.decode (T.inverse_eq e i)).2]
  funext i
  rw [symbols, hs, (T.decode (T.inverse_eq e i)).1, digits]

theorem transcendental (hn : ¬ HasPeriodicTail (digits e))
    (hl : ¬ Tendsto (fun n : ℕ => (words (digits e) n : ℝ) / n) atTop atTop) :
    Transcendental ℚ (T.inverse e 0 : ℚ_[p]) := by
  rw [← T.realizes e] at hn hl
  exact fun ha => hl (T.complexity ha hn)

end TruthMines.PadicDynamics.ResidueMap
