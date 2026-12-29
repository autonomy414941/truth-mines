module

public import TruthMines.Results.MetricVoting.ThreeTypes.Recurrence
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An anchored test must wait for the other ballot's whole prefix

R i j means the second term with anchor i reaches j through v. Cut i
is the last endpoint in order v of any name up to i in order w.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u y z : J → ℝ} {v w d : J → ℕ} {i j : J}
  {R : J → J → Prop}

structure Wait (v w d : J → ℕ) (R : J → J → Prop) : Prop where
  early : ∀ i j, R i j → w i < w j
  late : ∀ i j, R i j → d j < d i
  all : ∀ i j, R i j → ∀ k, w k ≤ w i → v k < v j

def cut (u : J → ℝ) (v w : J → ℕ) (i : J) : ℝ :=
  (univ.filter fun k => w k ≤ w i).sup'
    ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩ (finish u v)

theorem cut_ge (u : J → ℝ) (v w : J → ℕ) (i : J) :
    finish u v i ≤ cut u v w i :=
  le_sup' (finish u v) (show i ∈ univ.filter (fun k => w k ≤ w i) from
    mem_filter.mpr ⟨mem_univ _,le_rfl⟩)

theorem cut_nonneg (hu : ∀ i, 0 ≤ u i) (v w : J → ℕ) (i : J) :
    0 ≤ cut u v w i := (finish_nn hu v i).trans (cut_ge u v w i)

theorem cut_mono (u : J → ℝ) (v : J → ℕ) (h : w i ≤ w j) :
    cut u v w i ≤ cut u v w j := by
  refine sup'_le _ _ fun k hk => le_sup' (finish u v)
    (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hk).2).trans h⟩)

theorem cut_le (hu : ∀ i, 0 ≤ u i) (hv : Function.Injective v) (w : J → ℕ) (i : J) :
    cut u v w i ≤ mass u :=
  sup'_le _ _ fun k _ => finish_le hu hv k

def incoming (z : J → ℝ) (R : J → J → Prop) (j : J) : ℝ :=
  ∑ i, z i * mark (R i j)

def sent (y : J → ℝ) (R : J → J → Prop) (i : J) : ℝ :=
  ∑ j, y j * mark (R i j)

theorem transpose (y z : J → ℝ) (R : J → J → Prop) :
    value (incoming z R) y = value (sent y R) z := by
  simp only [value,incoming,sent,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace Wait

theorem point (wait : Wait v w d R) (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ i, 0 ≤ z i) (le : ∀ i, z i ≤ u i) (j : J) :
    0 ≤ incoming z R j ∧ incoming z R j ≤ start u w j ∧
    incoming z R j + start u d j ≤ mass u := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hz i) (mark_nonneg _),?_,?_⟩
  · exact sum_le_sum fun i _ => mul_le_mul (le i)
      (mark_mono (wait.early i j)) (mark_nonneg _) (hu i)
  unfold incoming start mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : R i j
  · simpa [mark,h,(wait.late i j h).not_gt] using le i
  simpa [mark,h] using mul_le_of_le_one_right (hu i) (mark_one (d i < d j))

theorem bound (wait : Wait v w d R) (hu : ∀ i, 0 ≤ u i)
    (hv : Function.Injective v) (hy : ∀ j, 0 ≤ y j) (le : ∀ j, y j ≤ u j)
    (i : J) {b : ℝ} (hb : cut u v w i ≤ b) (hi : ∀ j, 0 < y j → finish u v j ≤ b) :
    sent y R i ≤ b - cut u v w i := by
  let t (j : J) := y j * mark (R i j)
  have ht (j : J) : 0 ≤ t j := mul_nonneg (hy j) (mark_nonneg _)
  have lt (j : J) : t j ≤ y j := mul_le_of_le_one_right (hy j) (mark_one _)
  apply pack hu ht (fun j => (lt j).trans (le j)) hv hb _
    (fun j hj => hi j (hj.trans_le (lt j)))
  intro j hj
  have rij : R i j := by
    by_contra h
    simp [t,mark,h] at hj
  exact sup'_le _ _ fun k hk => before hu hv (wait.all i j rij k (mem_filter.mp hk).2)

theorem total (wait : Wait v w d R) (hu : ∀ i, 0 ≤ u i) (hv : Function.Injective v)
    (hz : ∀ i, 0 ≤ z i) :
    value (incoming z R) u ≤ mass u * mass z - value (cut u v w) z := by
  rw [transpose]
  unfold value mass
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := wait.bound hu hv hu (fun _ => le_rfl) i (cut_le hu hv w i)
    (fun j _ => finish_le hu hv j)
  unfold mass at h
  linarith only [mul_le_mul_of_nonneg_left h (hz i)]

theorem initial (wait : Wait v w d R) (hu : ∀ i, 0 ≤ u i) (hv : Function.Injective v)
    (hz : ∀ i, 0 ≤ z i) (le : ∀ i, z i ≤ u i) (f : First w u y) (hi : Last w y i) :
    value (incoming z R) y ≤ mass y * cut u v w i - value (cut u v w) y := by
  rw [transpose]
  unfold value mass
  rw [sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : w j ≤ w i
  · have hb := cut_mono u v h
    rw [← mul_sub]
    by_cases hj : 0 < sent y R j
    · obtain ⟨k,hk⟩ := exists_pos (u:=fun k => y k * mark (R j k)) hj
      have hp : 0 < y k := hk.trans_le (mul_le_of_le_one_right (f.nn k) (mark_one _))
      have hr : R j k := by
        by_contra hn
        simp [mark,hn] at hk
      have hle : z j ≤ y j := (le j).trans_eq (f.full k j hp (wait.early j k hr)).symm
      exact mul_le_mul hle (wait.bound hu hv f.nn f.le j hb
        (fun k hk => (cut_ge u v w k).trans (cut_mono u v (hi.2 k hk)))) hj.le (f.nn j)
    exact (mul_nonpos_of_nonneg_of_nonpos (hz j) (le_of_not_gt hj)).trans
      (mul_nonneg (f.nn j) (sub_nonneg.mpr hb))
  have hy : y j = 0 := le_antisymm (le_of_not_gt fun hp => h (hi.2 j hp)) (f.nn j)
  have he : sent y R j = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rcases (f.nn k).eq_or_lt with he|hk
    · simp [← he]
    have hn : ¬R j k := fun hr => h ((wait.early j k hr).le.trans (hi.2 k hk))
    simp [mark,hn]
  simp [hy,he]

end Wait

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
