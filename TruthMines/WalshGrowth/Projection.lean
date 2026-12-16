module

public import TruthMines.WalshGrowth.Cube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Information under disjoint deletions
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι J : Type*} [DecidableEq ι] {F : Finset (Finset ι)} {w : Finset ι → ℝ}

/-- Weight that remains at a label when a block of coordinates is removed. -/
def marginal (F : Finset (Finset ι)) (w : Finset ι → ℝ) (D T : Finset ι) :=
  ∑ S ∈ F with S \ D = T, w S

def cell (F : Finset (Finset ι)) (w : Finset ι → ℝ) (D S : Finset ι) :=
  marginal F w D (S \ D)

lemma cell_pos (hw : ∀ S ∈ F, 0 < w S) (D : Finset ι) {S : Finset ι} (hS : S ∈ F) :
    0 < cell F w D S :=
  sum_pos (fun _ h => hw _ (mem_filter.mp h).1) ⟨S,mem_filter.mpr ⟨hS,rfl⟩⟩

private lemma drop_ext {A B S T : Finset ι} (h : S \ A = T \ A) :
    S \ (A ∪ B) = T \ (A ∪ B) := by
  rw [sdiff_union_distrib, ← Finset.sdiff_sdiff_left', h, Finset.sdiff_sdiff_left', ← sdiff_union_distrib]

private lemma cross_unique {A B S T P Q : Finset ι} (hd : Disjoint A B)
    (hS : S \ A = P \ A) (hT : T \ A = P \ A)
    (h1 : Q \ B = S \ B) (h2 : Q \ B = T \ B) : S = T := by
  ext i
  by_cases ha : i ∈ A
  · have hb := disjoint_left.mp hd ha
    simpa [hb] using (show i ∈ S \ B ↔ i ∈ T \ B by rw [← h1, ← h2])
  · simpa [ha] using (show i ∈ S \ A ↔ i ∈ T \ A by rw [hS, hT])

private lemma cell_cross (hw : ∀ S ∈ F, 0 < w S) {A B : Finset ι} (hd : Disjoint A B)
    (P : Finset ι) :
    ∑ S ∈ F with S \ A = P \ A, cell F w B S ≤ cell F w (A ∪ B) P := by
  let G := F.filter fun S => S \ A = P \ A
  unfold cell marginal
  simp only [sum_filter (fun Q => Q \ B = _)]
  rw [sum_comm, sum_filter]
  refine sum_le_sum fun Q hQ => ?_
  by_cases h : ∃ S ∈ G, Q \ B = S \ B
  · obtain ⟨S,hs,h1⟩ := h
    have ha := (mem_filter.mp hs).2
    have he : Q \ (A ∪ B) = P \ (A ∪ B) := by
      rw [← drop_ext ha, union_comm]
      exact drop_ext h1
    rw [sum_eq_single_of_mem S hs, ite_eq_left he, ite_eq_left h1]
    intro T ht hn
    exact ite_eq_right (fun h2 => hn (cross_unique hd (mem_filter.mp ht).2 ha h2 h1))
  · rw [sum_eq_zero (fun S hs => ite_eq_right (fun h1 => h ⟨S,hs,h1⟩))]
    split <;> [exact (hw Q hQ).le; exact le_rfl]

private theorem ratio_mass (hw : ∀ S ∈ F, 0 < w S) {A B : Finset ι} (hd : Disjoint A B) :
    ∑ S ∈ F, cell F w A S * cell F w B S / cell F w (A ∪ B) S ≤ ∑ S ∈ F, w S := by
  calc
    _ = ∑ S ∈ F, ∑ P ∈ F, if S \ A = P \ A then
        w P * cell F w B S / cell F w (A ∪ B) P else 0 := by
      refine sum_congr rfl fun S _ => ?_
      unfold cell marginal
      rw [sum_mul, div_eq_mul_inv, sum_mul, sum_filter]
      refine sum_congr rfl fun P _ => ?_
      by_cases h : S \ A = P \ A
      · rw [ite_eq_left h, ite_eq_left h.symm, drop_ext h, div_eq_mul_inv]
      rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun P hP => ?_
      rw [← sum_filter]
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (cell_pos hw _ hP)).mpr
        (mul_le_mul_of_nonneg_left (cell_cross hw hd P) (hw P hP).le)

def lost (F : Finset (Finset ι)) (w : Finset ι → ℝ) (D : Finset ι) :=
  ∑ S ∈ F, w S * (log (cell F w D S) - log (w S))

private theorem lost_super (hw : ∀ S ∈ F, 0 < w S) {A B : Finset ι} (hd : Disjoint A B) :
    lost F w A + lost F w B ≤ lost F w (A ∪ B) := by
  rw [← sub_nonpos, lost, lost, lost, ← sum_add_distrib, ← sum_sub_distrib]
  refine le_trans ?_ (sub_nonpos.mpr (ratio_mass hw hd))
  rw [← sum_sub_distrib]
  refine sum_le_sum fun S hS => ?_
  have h1 := cell_pos hw A hS
  have h2 := cell_pos hw B hS
  have h3 := cell_pos hw (A ∪ B) hS
  have h4 := hw S hS
  have hh := Real.log_le_sub_one_of_pos
    (div_pos (mul_pos h1 h2) (mul_pos h3 h4))
  rw [log_div (by positivity) (by positivity), log_mul h1.ne' h2.ne', log_mul h3.ne' h4.ne'] at hh
  have hg := mul_le_mul_of_nonneg_left hh h4.le
  rw [mul_sub (w S) (_ / _), mul_one, ← div_div, mul_div_cancel₀ _ h4.ne'] at hg
  linarith

theorem deletion_entropy (hw : ∀ S ∈ F, 0 < w S) (hn : ∑ S ∈ F, w S ≤ 1)
    (I : Finset J) (D : J → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    ∑ j ∈ I, lost F w (D j) ≤ -∑ S ∈ F, w S * log (w S) := by
  have hu : ∑ j ∈ I, lost F w (D j) ≤ lost F w (I.biUnion D) := by
    induction I using Finset.induction_on with
    | empty =>
      simp [lost,cell,marginal,sum_filter]
      exact sum_nonneg fun x hx => by simp [hx]
    | @insert j I hj ih =>
      have dis : Disjoint (D j) (I.biUnion D) := by
        rw [disjoint_left]
        intro x hx h
        obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (hd j k (by rintro rfl; contradiction)) hx hx'
      rw [sum_insert hj, biUnion_insert]
      exact (add_le_add le_rfl ih).trans (lost_super hw dis)
  refine hu.trans ?_
  rw [lost, ← sum_neg_distrib]
  refine sum_le_sum fun S hS => ?_
  have ht : cell F w (I.biUnion D) S ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => (hw i hi).le).trans hn
  have hh := log_nonpos (cell_pos hw _ hS).le ht
  linarith [mul_nonpos_of_nonneg_of_nonpos (hw S hS).le hh]

end TruthMines.WalshGrowth
