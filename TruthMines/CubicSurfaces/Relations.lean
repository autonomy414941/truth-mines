import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Linear independence along powers of two coprime polynomials -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

private lemma first_term {R : Type} [CommRing R] {n : ℕ} (a : R) (f : Fin n → R)
    (i : Fin n) (h : ∀ j < i, f j = 0) :
    ∃ b, ∑ j, a ^ (j : Fin n).val * f j = a ^ i.val * (f i + a * b) := by
  refine ⟨∑ j ∈ univ.erase i, a ^ (j.val - (i.val+1)) * f j, ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i), mul_add, add_right_inj, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with l|g
  · simp [h j l]
  · have le : i.val + 1 ≤ j.val := g
    simp only [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le le]

variable {R : Type} [CommRing R] [IsDomain R] {p q : R} {n : ℕ}

lemma relation_of_powers (hp : Prime p) (hq : ¬ p ∣ q)
    (f : Fin n → Fin n → R) (s : Fin n → Fin n → Prop)
    (hf : ∀ i j, ¬ s i j → f i j = 0)
    (hs : ∑ i, p ^ i.val * ∑ j, q ^ j.val * f i j = 0)
    (hex : ∃ i j, s i j) :
    ∃ i j a b, s i j ∧ f i j + q * a = p * b := by
  obtain ⟨i, hi, hmin⟩ := (univ.filter (fun i => ∃ j, s i j)).exists_min_image id
    (by simpa [filter_nonempty_iff] using hex)
  obtain ⟨j, hj, hjmin⟩ := (univ.filter (s i)).exists_min_image id
    (by simpa [filter_nonempty_iff] using (mem_filter.mp hi).2)
  obtain ⟨c, hc⟩ := first_term p (fun k => ∑ l, q ^ l.val * f k l) i (by
    intro k hk
    refine sum_eq_zero fun l _ => ?_
    have hn : ¬ s k l := fun h =>
      (not_le_of_gt hk) (hmin k (mem_filter.mpr ⟨mem_univ _, l,h⟩))
    rw [hf _ _ hn, mul_zero])
  obtain ⟨a, ha⟩ := first_term q (f i) j (by
    intro l hl
    exact hf _ _ fun h => (not_le_of_gt hl) (hjmin l (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [hc, ha] at hs
  have hd : p ∣ q ^ j.val * (f i j + q * a) := by
    refine ⟨-c, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hp.ne_zero))
  obtain ⟨b,hb⟩ := (hp.dvd_or_dvd hd).resolve_left (fun h => hq (hp.dvd_of_dvd_pow h))
  exact ⟨i,j,a,b,(mem_filter.mp hj).2,hb⟩

end CubicSurfaces
