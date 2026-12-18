module

public import TruthMines.FiniteSums.Block

/-!
# Averaging the entropy cost of one randomly chosen direction
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

/-- Lower bound on nonzero atoms. -/
def Floor (p : Law A) (δ : ℝ) : Prop := ∀ x ∈ p.s, δ ≤ p.p x

private theorem linear_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp (-x/2) ≤ 1 - x/4 := by
  rw [neg_div,exp_neg,inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x/2)) (by linarith : 0 ≤ 1-x/4)
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]

def cost (p q : Law G) (a : G) := ∑ b ∈ p.s, q.gain (b-a)

theorem discount {p : Law G} {δ : ℝ} (hp : p.Floor δ) (q : Law G) (a : G) :
    p.E (fun b ↦ exp (δ/4 * cost p q a - q.gain (b-a)/2)) ≤ 1 := by
  let c := δ/4 * cost p q a
  have hh (b : G) :
      exp (δ/4 * cost p q a - q.gain (b-a)/2) = exp c * exp (-q.gain (b-a)/2) := by
    rw [neg_div,← exp_add,sub_eq_add_neg]
  simp_rw [hh]
  rw [mul]
  have hw : δ * cost p q a ≤ p.E (fun b ↦ q.gain (b-a)) := by
    rw [cost,mul_sum]
    exact sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hp _ hb) (gain_nn ..)
  have he : p.E (fun b ↦ exp (-q.gain (b-a)/2)) ≤ exp (-c) := by
    refine le_trans (p.mono (h := fun b ↦ 1 - (1/4) * q.gain (b-a)) ?_) ?_
    · intro b _
      have h := linear_exp (q.gain_nn (b-a))
        ((q.gain_le (b-a)).trans (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
      linarith
    · rw [sub,const,mul]
      apply le_trans _ (add_one_le_exp _)
      unfold c
      linarith
  exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq (by rw [← exp_add]; simp)

/-- The charge for a current fair noise q and a full comparison sum r. -/
def charge (δ : ℝ) (q r : Law G) :=
  δ/4 * ((r.plus q).H - q.H) + q.H/2

theorem charge_step {δ : ℝ} (hd : 0 < δ) (p q r : Law G) (a b : G) (hb : b ∈ p.s) :
    charge δ q ((block p.s a).plus r) ≤
      charge δ ((coin (b-a)).plus q) r + δ/4 * cost p q a - q.gain (b-a)/2 := by
  have hh : ((block p.s a).plus r).plus q =
      (block (p.s.erase b) a).plus (r.plus ((coin (b-a)).plus q)) := by
    have e := block_insert (notMem_erase b p.s) a
    rw [insert_erase hb] at e
    rw [e,assoc,assoc,plus_left (coin (b-a)),plus_left (coin (b-a))]
  have hh₀ := block_cost (p.s.erase b) a (r.plus ((coin (b-a)).plus q))
  have hh₁ := hh₀.trans (sum_le_sum (g := fun j ↦ q.gain (j-a))
    (fun j _ ↦ (diminish ..).trans (diminish ..)))
  have he : (∑ j ∈ p.s.erase b, q.gain (j-a)) = cost p q a - q.gain (b-a) :=
    eq_sub_of_add_eq (sum_erase_add _ (fun j ↦ q.gain (j-a)) hb)
  rw [he] at hh₁
  unfold charge
  rw [hh]
  have h := mul_le_mul_of_nonneg_left hh₁ hd.le
  unfold gain at *
  linarith

end Law

end TruthMines.FiniteSums
