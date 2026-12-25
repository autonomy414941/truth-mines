module

public import TruthMines.Results.IsingGap.Attractive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compactness proof of the increasing-eigenfunction principle.
For a possibly nonmonotone eigenfunction f choose an odd g of least
squared norm among those dominating the absolute differences of f. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def Dominates (f g : Obs V) := Antisymmetric g ∧ ∀ i x, |diff i f x| ≤ diff i g x

omit [Fintype V] in
private theorem closed_dom (f : Obs V) : IsClosed {g : Obs V | Dominates f g} := by
  have ha : IsClosed {g : Obs V | Antisymmetric g} := by
    unfold Antisymmetric
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  refine ha.inter ?_
  change IsClosed {g : Obs V | ∀ i x, |diff i f x| ≤ diff i g x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun x =>
    isClosed_le continuous_const (by simp only [diff_apply]; fun_prop)

private theorem dom_nonempty (f : Obs V) : ∃ g, Dominates f g := by
  let r : V → ℝ := fun i => ∑ x, |diff i f x|
  refine ⟨∑ i, r i • spin i, ?_, ?_⟩
  · intro x
    simp [Finset.sum_apply, sum_neg_distrib]
  · intro i x
    rw [diff_sum, sum_eq_single i]
    · rw [diff_scale, diff_self, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
      exact single_le_sum (f := fun z => |diff i f z|) (fun _ _ => abs_nonneg _) (mem_univ x)
    · intro j _ h
      rw [diff_scale, diff_other (Ne.symm h), smul_zero]
    · simp

theorem least_dominant (J : Bonds V) (f : Obs V) :
    ∃ g, Dominates f g ∧ ∀ k, Dominates f k → pairing J g g ≤ pairing J k k := by
  obtain ⟨g, hg⟩ := dom_nonempty f
  obtain ⟨k, hk, hmin⟩ := ((compact_ball J (pairing J g g)).inter_right
    (closed_dom f)).exists_isMinOn ⟨g, le_refl (pairing J g g), hg⟩ (pair_continuous J).continuousOn
  refine ⟨k, hk.2, fun u hu => ?_⟩
  rcases le_total (pairing J u u) (pairing J g g) with h | h
  · exact hmin ⟨h, hu⟩
  · exact le_trans hk.1 h

omit [Fintype V] in
theorem diff_add (i : V) (f g : Obs V) : diff i (f + g) = diff i f + diff i g := by
  ext x
  simp only [diff_apply, Pi.add_apply]
  ring

def step (J : Bonds V) (t : ℝ) (g : Obs V) :=
  g + t • (gap J • g - generator J g)

theorem step_increasing [Nonempty V] {J : Bonds V} (hJ : Ferromagnetic J)
    {t : ℝ} (ht : 0 < t) (ht' : t * Fintype.card V ≤ 1) {g : Obs V} (hg : Increasing g) :
    Increasing (step J t g) := by
  intro i x
  have hb : diff i (generator J g) x ≤ Fintype.card V * diff i g x := by
    rw [generator, diff_sum, Finset.sum_apply]
    have h : ∀ k ∈ (univ : Finset V), diff i (residual J k g) x ≤ diff i g x := by
      intro k _
      rw [residual, diff_sub, Pi.sub_apply]
      exact sub_le_self _ (update_increasing hJ k hg i x)
    simpa using sum_le_card_nsmul _ _ _ h
  rw [step, diff_add, diff_scale, diff_sub, diff_scale, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hb ht.le, mul_le_mul_of_nonneg_right ht' (hg i x),
    mul_nonneg (mul_nonneg ht.le (gap_pos hJ).le) (hg i x)]

end TruthMines.Results.IsingGap
