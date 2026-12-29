module

public import TruthMines.Results.StabilizerEnergy.Dephase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
noncomputable section

variable {n m : ℕ}

/-! ## The label cost of applying a polynomial in the energy -/

@[simp] theorem mem_labels {x : Bits n} {v : Vec n} :
    x ∈ labels v ↔ v x ≠ 0 := by simp [labels]

theorem entropy_le_log (v : Vec n) (hv : ‖v‖ = 1) (N : ℕ) (hN : (labels v).card ≤ N) :
    (born v hv).entropy ≤ Real.log N := by
  have ht : 0 < (labels v).card := by
    by_contra! h
    have hz : v = 0 := by
      apply PiLp.ext
      intro x
      change v x = 0
      by_contra hn
      exact (card_pos.mpr ⟨x, mem_labels.mpr hn⟩).not_ge h
    simp [hz] at hv
  have hp : (0 : ℝ) < N := by exact_mod_cast ht.trans_le hN
  let q := fun x => if x ∈ labels v then (N : ℝ)⁻¹ else 0
  have hq : ∀ x, 0 ≤ q x := by
    intro x
    unfold q
    split
    · exact inv_nonneg.mpr hp.le
    · exact le_rfl
  have hsum : ∑ x, q x ≤ 1 := by
    unfold q
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_iff₀ hp, one_mul]
    exact_mod_cast hN
  have hw (x : Bits n) (hx : 0 < (born v hv).w x) : x ∈ labels v := by
    rw [mem_labels]
    intro hn
    simp [born, hn] at hx
  refine ((born v hv).gibbs q hq hsum ?_).trans ((born v hv).mean_le ?_)
  · intro x hx
    simp only [q, ite_eq_left (hw x hx)]
    exact inv_pos.mpr hp
  · intro x hx
    rw [show q x = (N : ℝ)⁻¹ by exact ite_eq_left (hw x hx), Real.log_inv, neg_neg]

theorem labels_normalized (v : Vec n) : labels (normalized v) ⊆ labels v := by
  intro x hx
  rw [mem_labels] at hx ⊢
  intro hn
  exact hx (by simp [normalized, PiLp.smul_apply, hn])

theorem elements_sup_le {α : Type} [AddCommGroup α] [Fintype α] (A B : AddSubgroup α) :
    (elements (A ⊔ B)).card ≤ (elements A).card * (elements B).card := by
  let F : α × α → α := fun z => z.1 + z.2
  have hs : elements (A ⊔ B) ⊆ ((elements A) ×ˢ (elements B)).image F := by
    intro x hx
    obtain ⟨y, hy, z, hz, he⟩ := AddSubgroup.mem_sup.mp (mem_elements.mp hx)
    exact mem_image.mpr ⟨(y, z), mem_product.mpr ⟨mem_elements.mpr hy, mem_elements.mpr hz⟩, he⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

namespace Model

variable (S : Model n m)

/-- Input shifts of all products using only terms from I. -/
def possible (I : Finset (Fin m)) : AddSubgroup (Bits n) :=
  I.sup fun i => shifts (S.block i)

theorem possible_card {r : ℕ} (hr : ∀ i, (elements (shifts (S.block i))).card ≤ r)
    (I : Finset (Fin m)) : (elements (S.possible I)).card ≤ r ^ I.card := by
  induction I using Finset.induction_on with
  | empty =>
    have he : elements (S.possible ∅) = {0} := by
      ext x
      simp [possible]
    simp [he]
  | @insert i I hi ih =>
    rw [possible, sup_insert, card_insert_of_notMem hi, pow_succ', ← possible]
    exact (elements_sup_le _ _).trans (Nat.mul_le_mul (hr i) ih)

/-- Filter (mI-H)^t. -/
def filtered (v : Vec n) : ℕ → Vec n
  | 0 => v
  | t + 1 => (m : ℂ) • filtered v t - S.hamiltonian (filtered v t)

theorem predecessor (u : Vec n) (x : Bits n) (h : S.hamiltonian u x ≠ 0) :
    ∃ i, ∃ p ∈ S.block i, u (x + p.1) ≠ 0 := by
  by_contra! hz
  apply h
  rw [hamiltonian, LinearMap.sum_apply, vec_sum_apply]
  apply sum_eq_zero
  intro i _
  rw [S.term_row i x (w := 0) (fun p hp => hz i p hp), map_zero]
  rfl

theorem filtered_reach (v : Vec n) (t : ℕ) {x : Bits n} (h : S.filtered v t x ≠ 0) :
    ∃ I : Finset (Fin m), I.card ≤ t ∧ ∃ y ∈ labels v, x - y ∈ S.possible I := by
  induction t generalizing x with
  | zero =>
    exact ⟨∅, le_rfl, x, mem_labels.mpr h, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩
  | succ t ih =>
    by_cases hx : S.filtered v t x = 0
    · have hn : S.hamiltonian (S.filtered v t) x ≠ 0 := by
        intro hu
        exact h (by rw [filtered, PiLp.sub_apply, PiLp.smul_apply, hx, hu, smul_zero, sub_zero])
      obtain ⟨i, p, hp, hy⟩ := S.predecessor _ x hn
      obtain ⟨I, hi, y, hv, hw⟩ := ih hy
      refine ⟨insert i I, (card_insert_le i I).trans (Nat.succ_le_succ hi), y, hv, ?_⟩
      rw [possible, sup_insert]
      have he : (x + p.1 - y) - p.1 = x - y := by abel
      rw [← he]
      exact AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_right hw)
        (AddSubgroup.mem_sup_left (shift_mem hp))
    · obtain ⟨I, hi, y, hv, hw⟩ := ih hx
      exact ⟨I, Nat.le_succ_of_le hi, y, hv, hw⟩


open scoped Pointwise

theorem filtered_card {r : ℕ} (hr : 0 < r)
    (hc : ∀ i, (elements (shifts (S.block i))).card ≤ r) (v : Vec n) (t : ℕ) :
    (labels (S.filtered v t)).card ≤ (labels v).card * growth m r t := by
  let J := fun j => powersetCard j (univ : Finset (Fin m))
  let F := fun I => labels v + elements (S.possible I)
  have hsub : labels (S.filtered v t) ⊆
      (range (t + 1)).biUnion (fun j => (J j).biUnion F) := by
    intro x hx
    obtain ⟨I, hi, y, hy, hh⟩ := S.filtered_reach v t (mem_labels.mp hx)
    apply mem_biUnion.mpr
    refine ⟨I.card, mem_range.mpr (Nat.lt_succ_of_le hi), mem_biUnion.mpr
      ⟨I, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩⟩
    exact mem_add.mpr ⟨y, hy, x - y, mem_elements.mpr hh, by abel⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [growth, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro j hj
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _I ∈ J j, (labels v).card * r ^ t := by
      apply sum_le_sum
      intro I hI
      have hi : I.card ≤ t := (mem_powersetCard.mp hI).2.le.trans
        (Nat.le_of_lt_succ (mem_range.mp hj))
      exact card_add_le.trans (Nat.mul_le_mul_left _ ((S.possible_card hc I).trans
        (Nat.pow_le_pow_right hr hi)))
    _ = _ := by simp [J, Nat.mul_comm]

end Model

end
end TruthMines.Results.StabilizerEnergy
