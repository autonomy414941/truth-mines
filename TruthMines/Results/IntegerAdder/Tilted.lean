module

public import TruthMines.Results.IntegerAdder.Rectangles

/-!
# Two bounds for a single tilted sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

def markedCost (m : ℕ) := volume m + √2 * bump
def plainCost (m : ℕ) (h j : ℝ) := 2 * (m : ℝ) + √2 * (h+j)

theorem markedCost_pos (m : ℕ) : 0 < markedCost m :=
  add_pos (volume_pos m) (mul_pos (by positivity) bump_pos)

theorem plainCost_pos (m : ℕ) {h j : ℝ} (hh : 0 < h) (hj : 0 < j) : 0 < plainCost m h j := by
  unfold plainCost
  positivity

variable {m : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  (X : A → I → Letter m) (Y : B → I → Letter m)

def partition := ∑ z, tilt X Y z

def markedGain (z : A × B) :=
  k * (edges X Y z - centers X Y z) + (k-r) * (s * edges X (reflect Y) z)

def plainGain (h j : ℝ) (z : A × B) :=
  (log h - r) * edges X Y z + (log j + r) * centers X Y z - t * edges X (reflect Y) z

omit [Fintype A] [Fintype B] in
private theorem average_charge (z : A × B) :
    ∑ w, raw X Y w z * charge X Y w z = tilt X Y z * markedGain X Y z := by
  unfold charge markedGain
  simp only [mul_add,sum_add_distrib,← sum_mul,raw_total]
  have h := raw_count X Y z
  rw [mul_left_comm (tilt X Y z) (k-r),← h]
  simp only [mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

private theorem joint_mass :
    ∑ x : (I → Mark) × (A × B), raw X Y x.1 x.2 = partition X Y := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun z _ ↦ raw_total X Y z

private theorem total_budget :
    ∑ w : I → Mark, ∏ i, budget m (w i) = markedCost m ^ Fintype.card I := by
  have he : ∑ l, budget m l = markedCost m := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp only [budget,markedCost]
    ring
  rw [← Fintype.prod_sum (fun _ : I ↦ budget m)]
  simp [he]

variable [Nonempty A] [Nonempty B]

theorem partition_pos : 0 < partition X Y := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

theorem marked_bound (hd : Decodes X Y) :
    ∑ z, tilt X Y z * markedGain X Y z ≤
      partition X Y * (Fintype.card I * log (markedCost m) - log (partition X Y)) := by
  choose f hs hf using rectangle X Y hd
  let p (x : (I → Mark) × (A × B)) := raw X Y x.1 x.2
  have h := weighted_log p (fun x ↦ f x.1 x.2) (fun _ ↦ raw_nonneg ..)
    (by rw [show ∑ x, p x = partition X Y from joint_mass X Y]; exact partition_pos X Y)
    (pow_pos (markedCost_pos m) (Fintype.card I)) (by
      rw [Fintype.sum_prod_type,← total_budget]
      exact sum_le_sum fun _ _ ↦ hf _)
  unfold p at h
  rw [joint_mass,log_pow,Fintype.sum_prod_type] at h
  refine le_trans ?_ ((sum_le_sum (s := univ) (fun w _ ↦ hs w)).trans h)
  rw [sum_comm (f := fun w z ↦ raw X Y w z * charge X Y w z)]
  exact le_of_eq (sum_congr rfl fun z _ ↦ (average_charge X Y z).symm)

theorem plain_bound (hd : Decodes X Y) {h j : ℝ} (hh : 0 < h) (hj : 0 < j) :
    ∑ z, tilt X Y z * plainGain X Y h j z ≤
      partition X Y * (Fintype.card I * log (plainCost m h j) - log (partition X Y)) := by
  rw [← log_pow]
  apply weighted_log (tilt X Y) (plainGain X Y h j) (fun _ ↦ (exp_pos _).le)
    (partition_pos X Y) (pow_pos (plainCost_pos m hh hj) _)
  refine le_trans ?_ (pack_exp _ hd.inj _ (sum_plain hh hj))
  apply sum_le_sum
  intro z _
  rw [tilt,← exp_add]
  simp only [plainGain,plain,edges,centers,sum_add_distrib,← mul_sum]
  apply le_of_eq
  congr 1
  ring

end TruthMines.Results.IntegerAdder
