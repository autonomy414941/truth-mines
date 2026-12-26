module

public import TruthMines.Results.FixedOrderBases.Free

/-! # An integer row supporting arbitrary masks

An independent set of lower rows can be completed simultaneously
for every pattern of zeros except a completely masked first row.
-/

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T R : Type} [Fintype R]

noncomputable def mask (S : Finset T) (w : T → ℤ) (t : T) := if t ∈ S then 0 else w t

private lemma unit_row {d : T → R → ℤ} (h : Full d) (f : Option R ↪ T)
    (j : Option R) (w : T → ℤ) (hw : ∀ i, w (f i) = if i = j then 1 else 0) :
    Free (atop w d) f := by
  intro x hx
  have hj : x j = 0 := by
    have := hx none
    simpa [atop, hw] using this
  apply zero_others j hj
  have he : (fun i => x (others j i)) = 0 := by
    apply h ((others j).trans f)
    intro i
    have hh := hx (some i)
    rw [sum_others j, hj, mul_zero, zero_add] at hh
    exact hh
  exact fun i => congrFun he i

private lemma det_affine (d : T → R → ℤ) (f : Option R ↪ T) (S : Finset T)
    (x y : T → ℤ) (a : ℕ) :
    (columns (atop (mask S (x + (a : ℤ) • y)) d) f).det =
      (columns (atop (mask S x) d) f).det + a * (columns (atop (mask S y) d) f).det := by
  let M := columns (atop 0 d) f
  let row (w : T → ℤ) := mask S w ∘ f
  have he (w : T → ℤ) : columns (atop (mask S w) d) f = M.updateRow none (row w) := by
    ext (_ | i) j <;> simp [columns, atop, M, updateRow_apply, row]
  have hr : row (x + (a : ℤ) • y) = row x + (a : ℤ) • row y := by
    ext i
    simp [row, mask]
    split <;> simp
  rw [he, he, he, hr, det_updateRow_add, det_updateRow_smul]

theorem complete_masks [Fintype T] {d : T → R → ℤ} (h : Full d) :
    ∃ w : T → ℤ, ∀ (S : Finset T) (f : Option R ↪ T),
      (∃ j, f j ∉ S) → Free (atop (mask S w) d) f := by
  let bad (p : Finset T × (Option R ↪ T)) (x : T → ℤ) :=
    (∃ j, p.2 j ∉ p.1) ∧ (columns (atop (mask p.1 x) d) p.2).det = 0
  have ht (p) (x y : T → ℤ) (a b : ℕ) (hne : a ≠ b)
      (ha : bad p (x + (a : ℤ) • (y - x))) (hb : bad p (x + (b : ℤ) • (y - x))) :
      bad p x ∧ bad p y := by
    let F (z : T → ℤ) := (columns (atop (mask p.1 z) d) p.2).det
    have ha' : F x + a * F (y - x) = 0 := (det_affine d p.2 p.1 x (y-x) a).symm.trans ha.2
    have hb' : F x + b * F (y - x) = 0 := (det_affine d p.2 p.1 x (y-x) b).symm.trans hb.2
    have hd : F (y - x) = 0 := by
      apply (mul_eq_zero.mp (show ((a : ℤ) - b) * F (y - x) = 0 by
        rw [sub_mul]; omega)).resolve_left
      exact sub_ne_zero.mpr (by exact_mod_cast hne)
    rw [hd, mul_zero, add_zero] at ha'
    refine ⟨⟨ha.1, ha'⟩, ha.1, ?_⟩
    have hh : F (x + ((1 : ℕ) : ℤ) • (y - x)) = F x + ((1 : ℕ) : ℤ) * F (y-x) :=
      det_affine d p.2 p.1 x (y-x) 1
    simpa [hd, ha'] using hh
  have he (p : Finset T × (Option R ↪ T)) : ∃ x, ¬bad p x := by
    by_cases hj : ∃ j, p.2 j ∉ p.1
    · obtain ⟨j, hj⟩ := hj
      let x : T → ℤ := Pi.single (p.2 j) 1
      refine ⟨x, fun hh => (free_iff _ _).mp (unit_row h p.2 j (mask p.1 x) ?_) hh.2⟩
      intro i
      by_cases hi : i = j
      · simp [hi, mask, hj, x]
      · simp [hi, mask, x, p.2.injective.ne hi]
    · exact ⟨0, fun hh => hj hh.1⟩
  obtain ⟨x, hx⟩ := avoid bad (fun x y a => x + (a : ℤ) • (y - x)) ht he
  exact ⟨x, fun S f h => (free_iff _ _).mpr fun hn => hx (S, f) ⟨h, hn⟩⟩

end TruthMines.Results.FixedOrderBases
