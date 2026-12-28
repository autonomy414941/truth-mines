-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ConductorBoxTransform4
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite valuation-shell masses and cumulative sums

Both the inverse-residue tail probabilities and the uniqueness of a
finite shell partition follow by exact finite summation. No analytic
or asymptotic approximation to the conductor quotient is involved. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Geometric mass of a conductor-truncated individual valuation. -/
def conductorShellWeight4 {R : Type*} [CommRing R] (r : R) {d : ℕ} (t : Fin (d+1)) : R :=
  r^t.val * (if t.val < d then 1-r else 1)

theorem conductorShellWeight4_tail {R : Type*} [CommRing R] (r : R) {d : ℕ} (k : Fin (d+1)) :
    ∑ t : Fin (d+1), (if k.val ≤ t.val then conductorShellWeight4 r t else 0) = r^k.val := by
  have h (m : ℕ) : ∀ j : Fin (d+1), d-j.val=m →
      (∑ t : Fin (d+1), (if j.val≤t.val then conductorShellWeight4 r t else 0)) = r^j.val := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      by_cases hlt : j.val < d
      · let j' : Fin (d+1) := ⟨j.val+1,by omega⟩
        have he (t : Fin (d+1)) :
            (if j.val≤t.val then conductorShellWeight4 r t else 0) =
              (if t=j then conductorShellWeight4 r j else 0) +
              (if j'.val≤t.val then conductorShellWeight4 r t else 0) := by
          by_cases h : t=j
          · subst t
            have h' : ¬ j'.val≤j.val := by dsimp [j']; omega
            simp [h']
          · have hne : t.val ≠ j.val := fun e => h (Fin.ext e)
            by_cases hh : j.val≤t.val
            · have hh' : j'.val≤t.val := by dsimp [j']; omega
              simp [h,hh,hh']
            · have hh' : ¬ j'.val≤t.val := by dsimp [j']; omega
              simp [h,hh,hh']
        simp_rw [he]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        rw [ih (d-j'.val) (by dsimp [j']; omega) j' rfl]
        simp only [conductorShellWeight4,ite_eq_left hlt,j',pow_succ]
        ring
      · have he (t : Fin (d+1)) : j.val≤t.val ↔ t=j :=
          ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
        simp [he,conductorShellWeight4,hlt]
  exact h _ k rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
local notation "T" => (ConductorBox4 d)

theorem conductorUpperBoxMass4 {R : Type*} [CommRing R] (r : ι → R) (k : T) :
    ∑ t : T, (if k≤t then ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) =
      ∏ i : ι, r i^(k i).val := by
  have he (t : T) :
      (if k≤t then ∏ i : ι, conductorShellWeight4 (r i) (t i) else 0) =
        ∏ i : ι, (if (k i).val≤(t i).val then conductorShellWeight4 (r i) (t i) else 0) := by
    by_cases ht : k≤t
    · rw [ite_eq_left ht]
      apply Finset.prod_congr rfl
      intro i _
      rw [ite_eq_left (show (k i).val ≤ (t i).val from ht i)]
    · have hex : ∃ i, ¬ (k i).val≤(t i).val := not_forall.mp ht
      obtain ⟨i,hi⟩ := hex
      rw [ite_eq_right ht,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i x => if (k i).val≤x.val then
    conductorShellWeight4 (r i) x else 0)]
  simp_rw [conductorShellWeight4_tail]

private def conductorBoxRank4 (k : T) : ℕ :=
  ∑ i : ι, (d i - (k i).val)

omit [DecidableEq ι] in
private theorem conductorBoxRank4_strict {k t : T} (h : k≤t) (hne : t≠k) :
    conductorBoxRank4 d t < conductorBoxRank4 d k := by
  unfold conductorBoxRank4
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.sub_le_sub_left (h i) _
  · have hex : ∃ i, t i ≠ k i := not_forall.mp (fun e => hne (funext e))
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,Finset.mem_univ i,?_⟩
    have hle : (k i).val≤(t i).val := h i
    have h' : (t i).val ≠ (k i).val := fun e => hi (Fin.ext e)
    omega

/-- The masses of a finite shell partition are uniquely determined by
the cumulative upper-box masses. -/
theorem conductorUpperBoxSum4_injective :
    Function.Injective (fun a : T → ℝ => fun k : T =>
      ∑ t : T, if k≤t then a t else 0) := by
  intro a b h
  funext k
  have hh (n : ℕ) : ∀ k : T, conductorBoxRank4 d k=n → a k=b k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hk
      have he := congrFun h k
      change (∑ t : T, if k≤t then a t else 0) =
        (∑ t : T, if k≤t then b t else 0) at he
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at he
      have htail :
          (∑ t ∈ (Finset.univ : Finset T).erase k, if k≤t then a t else 0) =
            (∑ t ∈ (Finset.univ : Finset T).erase k, if k≤t then b t else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases ht' : k≤t
        · simp only [ite_eq_left ht']
          have hr := conductorBoxRank4_strict d ht' (Finset.ne_of_mem_erase ht)
          exact ih _ (hr.trans_eq hk) t rfl
        · simp [ht']
      simp only [le_refl,ite_true] at he
      rw [htail] at he
      exact add_left_cancel he
  exact hh _ k rfl

end TruthMines.Results.GL4BeyondEndoscopy
