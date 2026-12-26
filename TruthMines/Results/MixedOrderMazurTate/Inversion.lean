module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A triangular inversion with Euler multipliers depending on the surviving set.
The cancellation pairs terms by toggling a largest-weight discarded component. -/

namespace TruthMines.Results.MixedOrderMazurTate

open Finset

variable {R : Type*} [CommRing R] (π : R) (d : ℕ → ℕ)

private theorem productBound (s : Finset ℕ) (f : ℕ → R)
    (h : ∀ i ∈ s, π ^ d i ∣ f i) :
    π ^ (∑ i ∈ s, d i) ∣ ∏ i ∈ s, f i := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ h

private theorem productDiff (s : Finset ℕ) (f g : ℕ → R)
    (hf : ∀ i ∈ s, π ^ d i ∣ f i)
    (hg : ∀ i ∈ s, π ^ d i ∣ g i)
    (he : ∀ i ∈ s, π ^ (d i + 1) ∣ f i - g i) :
    π ^ ((∑ i ∈ s, d i) + 1) ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [forall_mem_insert] at hf hg he
    rw [sum_insert ha, prod_insert ha, prod_insert ha,
      show f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) +
          g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) by ring]
    apply dvd_add
    · rw [Nat.add_right_comm, pow_add]
      exact mul_dvd_mul he.1 (productBound π d s f hf.2)
    · rw [Nat.add_assoc, pow_add]
      exact mul_dvd_mul hg.1 (ih hf.2 hg.2 he.2)

variable (E : ℕ → Finset ℕ → R) (K : Finset ℕ → R) (w : ℕ → ℕ)

private def part (u : Finset ℕ) : Finset ℕ := u.filter (fun i ↦ w i = d i)

private def factor (u : Finset ℕ) (i : ℕ) : R :=
  if i ∈ part d w u then π ^ w i else E i u

private def model (u : Finset ℕ) : R :=
  (∏ i ∈ u, factor π d E w u i) * K (part d w u)

private def term (s u : Finset ℕ) : R :=
  (-1 : R) ^ (s \ u).card * (∏ i ∈ s \ u, E i u) * K u

private theorem expandModel {s u : Finset ℕ} (hu : u ⊆ s) :
    term E (model π d E K w) s u =
      (-1 : R) ^ (s \ u).card * (∏ i ∈ s, factor π d E w u i) * K (part d w u) := by
  have h : (∏ i ∈ s \ u, E i u) = ∏ i ∈ s \ u, factor π d E w u i := by
    refine prod_congr rfl fun i hi ↦ ?_
    simp [factor, part, (mem_sdiff.mp hi).2]
  unfold term model
  rw [h, ← mul_assoc, mul_assoc ((-1 : R) ^ _) _ _, prod_sdiff hu]

private theorem atTop (s : Finset ℕ) : term E K s s = K s := by
  simp [term]

private theorem lowerTerms (s : Finset ℕ) (X Y : Finset ℕ → R)
    (hE : ∀ i ∈ s, ∀ u ⊆ s, π ^ d i ∣ E i u)
    (h : ∀ u ⊂ s, π ^ ((∑ i ∈ u, d i) + 1) ∣ X u - Y u) :
    π ^ ((∑ i ∈ s, d i) + 1) ∣
      (∑ u ∈ s.powerset.erase s, term E X s u) -
       ∑ u ∈ s.powerset.erase s, term E Y s u := by
  rw [← sum_sub_distrib]
  refine dvd_sum fun u hu ↦ ?_
  obtain ⟨hne, hsub⟩ := mem_erase.mp hu
  have hus := mem_powerset.mp hsub
  have hp := productBound π d (s \ u) (fun i ↦ E i u)
    fun i hi ↦ hE i (mem_sdiff.mp hi).1 u hus
  unfold term
  rw [← mul_sub, ← sum_sdiff hus, Nat.add_assoc, pow_add, mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hp (h u (Finset.ssubset_iff_subset_ne.mpr ⟨hus, hne⟩))) _

private theorem stepGood (s : Finset ℕ)
    (h : ∀ i ∈ s, w i = d i)
    (he : ∀ i ∈ s, ∀ u ⊆ s, π ^ (d i + 1) ∣ E i u) :
    π ^ ((∑ i ∈ s, d i) + 1) ∣
      (∑ u ∈ s.powerset, term E (model π d E K w) s u) -
        π ^ (∑ i ∈ s, w i) * K s := by
  have hp : part d w s = s := filter_true_of_mem h
  have ht : model π d E K w s = π ^ (∑ i ∈ s, w i) * K s := by
    unfold model
    rw [hp, ← prod_pow_eq_pow_sum]
    congr 1
    exact prod_congr rfl fun i hi ↦ ite_eq_left (by rw [hp]; exact hi)
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl s)), atTop, ht, add_sub_cancel_left]
  refine dvd_sum fun u hu ↦ ?_
  obtain ⟨hne, hs⟩ := mem_erase.mp hu
  have hus := mem_powerset.mp hs
  obtain ⟨j, hjs, hju⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hus,hne⟩)
  rw [expandModel _ _ _ _ _ hus, ← add_sum_erase s d hjs, Nat.add_right_comm, pow_add,
    ← mul_prod_erase _ _ hjs]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  apply mul_dvd_mul
  · simpa [factor, part, hju] using he j hjs u hus
  · apply productBound
    intro i hi
    have his := (mem_erase.mp hi).2
    unfold factor
    split
    · rw [h i his]
    · exact dvd_trans (pow_dvd_pow π (Nat.le_succ _)) (he i his u hus)

private theorem stepBad (s : Finset ℕ) (j : ℕ) (hj : j ∈ s) (hb : d j < w j)
    (hf : ∀ i ∈ s, ∀ u ⊆ s, π ^ d i ∣ E i u)
    (hd : ∀ i ∈ s, ∀ u ⊆ s, j ∉ u → π ^ (d i + 1) ∣ E i u - E i (insert j u)) :
    π ^ ((∑ i ∈ s, d i) + 1) ∣ ∑ u ∈ s.powerset, term E (model π d E K w) s u := by
  have hh : s.powerset = (insert j (s.erase j)).powerset := by rw [insert_erase hj]
  rw [hh, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine dvd_sum fun u hu ↦ ?_
  have hu' := mem_powerset.mp hu
  have hus := hu'.trans (erase_subset _ _)
  have hju : j ∉ u := fun h ↦ (mem_erase.mp (hu' h)).1 rfl
  have hi := insert_subset hj hus
  have hp : part d w (insert j u) = part d w u := by
    simp [part, filter_insert, hb.ne']
  have hc : (s \ u).card = (s \ insert j u).card + 1 := by
    have heq : s \ u = insert j (s \ insert j u) := by
      ext i
      by_cases h : i = j
      · simp [h, hj, hju]
      · simp [h]
    rw [heq, card_insert_of_notMem (by simp)]
  rw [expandModel _ _ _ _ _ hus, expandModel _ _ _ _ _ hi, hp, hc, pow_succ (-1 : R)]
  have hprod : π ^ ((∑ i ∈ s, d i) + 1) ∣
      (∏ i ∈ s, factor π d E w u i) - ∏ i ∈ s, factor π d E w (insert j u) i := by
    have aux : ∀ v ⊆ s, ∀ i ∈ s, π ^ d i ∣ factor π d E w v i := by
      intro v hv i his
      unfold factor
      split
      next h => rw [(mem_filter.mp h).2]
      next => exact hf i his v hv
    refine productDiff _ _ _ _ _ (aux u hus) (aux _ hi) ?_
    intro i his
    unfold factor
    rw [hp]
    split
    · simp
    · exact hd i his u hus hju
  convert dvd_mul_of_dvd_right hprod (-((-1 : R) ^ (s \ insert j u).card) * K (part d w u)) using 1
  all_goals ring


/-- Recover the initial coefficient from the mixed differences. The last hypothesis
expresses that a high weight variable does not affect the initial Euler multiplier
at any lower weight discarded variable. -/
public theorem invertEuler (F : Finset ℕ → R) (t : Finset ℕ)
    (hw : ∀ i ∈ t, d i ≤ w i)
    (hm : ∀ s ⊆ t,
      (∑ u ∈ s.powerset, (-1 : R) ^ (s \ u).card * (∏ i ∈ s \ u, E i u) * F u) =
        π ^ (∑ i ∈ s, w i) * K s)
    (hf : ∀ i ∈ t, ∀ u ⊆ t, π ^ d i ∣ E i u)
    (hg : ∀ i ∈ t, w i = d i → ∀ u ⊆ t, π ^ (d i + 1) ∣ E i u)
    (hd : ∀ i ∈ t, d i < w i → ∀ j ∈ t, w i ≤ w j →
      ∀ u ⊆ t, j ∉ u → π ^ (d i + 1) ∣ E i u - E i (insert j u)) :
    let A := t.filter (fun i ↦ w i = d i)
    π ^ ((∑ i ∈ t, d i) + 1) ∣
      F t - (∏ i ∈ t \ A, E i t) * π ^ (∑ i ∈ A, w i) * K A := by
  have result : ∀ s ⊆ t, π ^ ((∑ i ∈ s, d i) + 1) ∣ F s - model π d E K w s := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      have hf' : ∀ i ∈ s, ∀ u ⊆ s, π ^ d i ∣ E i u :=
        fun i hi u hu ↦ hf i (hs hi) u (hu.trans hs)
      have eq : (∑ u ∈ s.powerset, term E F s u) = π ^ (∑ i ∈ s, w i) * K s := hm s hs
      have hmain : π ^ ((∑ i ∈ s, d i) + 1) ∣
          (∑ u ∈ s.powerset, term E (model π d E K w) s u) -
          ∑ u ∈ s.powerset, term E F s u := by
        rw [eq]
        by_cases h : ∀ i ∈ s, w i = d i
        · exact stepGood π d E K w s h fun i hi u hu ↦ hg i (hs hi) (h i hi) u (hu.trans hs)
        push Not at h
        obtain ⟨i, hi, hi'⟩ := h
        let B := s.filter (fun j ↦ d j < w j)
        have hb : B.Nonempty := ⟨i, mem_filter.mpr ⟨hi, lt_of_le_of_ne (hw i (hs hi)) (Ne.symm hi')⟩⟩
        obtain ⟨j,hj,hmx⟩ := exists_max_image B w hb
        obtain ⟨hjs,hjw⟩ := mem_filter.mp hj
        apply dvd_sub
        · apply stepBad π d E K w s j hjs hjw hf'
          intro l hl u hu hju
          rcases (hw l (hs hl)).eq_or_lt with hle|hlt
          · apply dvd_sub
            · exact hg l (hs hl) hle.symm u (hu.trans hs)
            · exact hg l (hs hl) hle.symm _ (insert_subset (hs hjs) (hu.trans hs))
          · exact hd l (hs hl) hlt j (hs hjs) (hmx l (mem_filter.mpr ⟨hl,hlt⟩)) u (hu.trans hs) hju
        · apply dvd_mul_of_dvd_left
          apply pow_dvd_pow
          exact Nat.succ_le_of_lt (sum_lt_sum (fun l hl ↦ hw l (hs hl)) ⟨j,hjs,hjw⟩)
      have hl := lowerTerms π d E s (model π d E K w) F hf'
        fun u hu ↦ by simpa using (dvd_neg.mpr (ih u hu (hu.1.trans hs)))
      rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl s)), atTop,
        ← add_sum_erase _ (term E F s) (mem_powerset.mpr (Subset.refl s)), atTop] at hmain
      convert dvd_sub hl hmain using 1
      all_goals ring
  have hA : part d w t ⊆ t := filter_subset _ _
  have hprod : (∏ i ∈ t, factor π d E w t i) =
      (∏ i ∈ t \ part d w t, E i t) * π ^ (∑ i ∈ part d w t, w i) := by
    rw [← prod_sdiff hA, ← prod_pow_eq_pow_sum]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi ↦ ite_eq_right (mem_sdiff.mp hi).2)
      (prod_congr rfl fun i hi ↦ ite_eq_left hi)
  have h := result t (Subset.refl _)
  unfold model at h
  rw [hprod] at h
  exact h

end TruthMines.Results.MixedOrderMazurTate
