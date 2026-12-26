module

public import TruthMines.Results.IntegerAdder.Tilted
public import TruthMines.Results.IntegerAdder.Coefficients

/-!
# Combination of the two tilted bounds and the original count

The tilted sum controls the mean number of opposite endpoint pairs.
To eliminate this mean, apply the estimates also with the second
code reflected and use a third count on unweighted pairs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

def costT (m : ℕ) := plainCost m outerScale middleScale
def costU (m : ℕ) := plainCost m baseScale baseScale

/-- Upper bound on the sum rate in nats. -/
def bound (m : ℕ) :=
  (4 * log (markedCost m) + 8 * log (costT m) + 9 * log (costU m)) / 21

variable {m : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] {X : A → I → Letter m} {Y : B → I → Letter m}

private theorem partition_bound (hd : Decodes X Y) :
    3 * log (partition X Y) ≤ Fintype.card I * (log (markedCost m) + 2 * log (costT m)) := by
  have hh : 0 ≤ ∑ z, (tilt X Y z * markedGain X Y z +
      2 * (tilt X Y z * plainGain X Y outerScale middleScale z)) := by
    refine sum_nonneg fun z _ ↦ ?_
    rw [mul_left_comm 2 (tilt X Y z),← mul_add]
    exact mul_nonneg (exp_pos _).le
      (combine_gain _ _ _ (edges_nonneg ..) (edges_nonneg ..) (flipped_le ..))
  rw [sum_add_distrib,← mul_sum] at hh
  have hp := marked_bound X Y hd
  have hq := plain_bound X Y hd outer_pos middle_pos
  apply (mul_le_mul_iff_right₀ (partition_pos X Y)).mp
  unfold costT
  linarith only [hh,hp,hq]

def frequency (X : A → I → Letter m) (Y : B → I → Letter m) :=
  (Law.uniform (A × B)).mean (edges X Y)

private theorem tilt_mean (hd : Decodes X Y) :
    3 * (log (Fintype.card (A × B)) + t * frequency X (reflect Y)) ≤
      Fintype.card I * (log (markedCost m) + 2 * log (costT m)) := by
  have hh := uniform_log (fun z ↦ t * edges X (reflect Y) z) (partition_pos X Y) le_rfl
  rw [Law.mul] at hh
  unfold frequency
  linarith only [hh,partition_bound hd]

private theorem uniform_mean (hd : Decodes X Y) :
    (log baseScale - r) * frequency X Y + (log baseScale + r) * frequency X (reflect Y) ≤
      Fintype.card I * log (costU m) - log (Fintype.card (A × B)) := by
  have hh := uniform_log (fun z ↦ ∑ i, plain baseScale baseScale (output X Y z i))
    (pow_pos (plainCost_pos m base_pos base_pos) (Fintype.card I))
    (pack_exp _ hd.inj _ (sum_plain base_pos base_pos))
  rw [log_pow] at hh
  refine le_trans ?_ hh
  unfold frequency
  rw [← Law.mul,← Law.mul,← Law.add]
  apply Law.mono
  intro z _
  simp only [plain,sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (flipped_le X Y z)
    (by rw [add_comm]; exact base_coef.1))

theorem log_bound (hd : Decodes X Y) :
    log (Fintype.card (A × B)) ≤ Fintype.card I * bound m := by
  have h₁ := tilt_mean hd
  have h₂ := tilt_mean hd.flip
  have h₃ := uniform_mean hd
  have h₄ := uniform_mean hd.flip
  rw [reflect_twice] at h₂ h₄
  have hf : 0 ≤ frequency X Y + frequency X (reflect Y) :=
    add_nonneg (Law.mean_nonneg _ (fun _ ↦ edges_nonneg ..)) (Law.mean_nonneg _ (fun _ ↦ edges_nonneg ..))
  have hg := mul_nonneg base_coef.2 hf
  unfold bound
  linear_combination 4/42 * h₁ + 4/42 * h₂ + 9/42 * h₃ + 9/42 * h₄ + 6/42 * hg

end TruthMines.Results.IntegerAdder
