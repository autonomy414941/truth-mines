module

public import TruthMines.FiniteSums.Pair

/-!
# Dyadic entropy comparison for fair coins in any abelian group
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

def dyad (k : ℕ) := (1/2 : ℝ)^k

theorem dyad_pos (k : ℕ) : 0 < dyad k := by unfold dyad; positivity

theorem dyad_le (k : ℕ) : dyad k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem dyad_succ (k : ℕ) : dyad (k+1) = dyad k / 2 := by
  rw [dyad,dyad,pow_succ]; ring

/-- A version of the largest-fiber argument of Li with no restriction
on torsion in the ambient group. -/
theorem Fair.log_M {q : Law G} (hq : q.Fair) {t : G} (ht : t ∈ q.s) (k : ℕ) :
    log (q.M (dyad k)) ≤ k * (-log (q.p t)) := by
  induction k generalizing q t with
  | zero => simp [dyad]
  | succ k ih =>
    obtain ⟨u,v,hu,hv,he,h⟩ := hq.doubling t (dyad_pos (k+1)) (dyad_le _)
    have hd : dyad (k+1) + dyad (k+1) = dyad k := by rw [dyad_succ]; ring
    rw [hd] at h
    have aux (a b : Law G) (ha : a.Fair) (e : q = a.plus b) :
        a.M (dyad k) ≤ exp (k * -log (q.p t)) := by
      obtain ⟨x,hx,hm⟩ := a.maximum
      have hh : q.p t ≤ a.p x := by rw [e]; exact p_bound hm b t
      exact (log_le_iff_le_exp (a.M_pos _)).mp ((ih ha hx).trans
        (mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (q.pos ht) hh)) (by positivity)))
    have hh := h.trans (show _ ≤ exp (k * -log (q.p t)) by
      linarith [aux u v hu he, aux v u hv (he.trans (comm _ _))])
    have hn := (log_le_iff_le_exp (mul_pos (q.pos ht) (q.M_pos _))).mpr hh
    rw [log_mul (q.pos ht).ne' (q.M_pos _).ne'] at hn
    push_cast
    linarith

theorem Fair.p_le {q : Law G} (hq : q.Fair) (t : G) : q.p t ≤ exp (-q.H/2) := by
  by_cases ht : t ∈ q.s
  · have hb := (q.H_le _).trans (hq.log_M ht 1)
    norm_num [dyad] at hb
    exact (log_le_iff_le_exp (q.pos ht)).mp (by linarith)
  · rw [q.outside ht]; exact (exp_pos _).le

theorem Fair.M_le {q : Law G} (hq : q.Fair) (k : ℕ) : log (q.M (dyad k)) ≤ k * q.H := by
  obtain ⟨x,hx,hm⟩ := q.maximum
  exact (hq.log_M hx k).trans (mul_le_mul_of_nonneg_left (q.atom_le_H hm) (by positivity))

end Law

end TruthMines.FiniteSums
