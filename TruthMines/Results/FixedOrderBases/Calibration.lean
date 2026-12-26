module

public import TruthMines.Results.FixedOrderBases.Free
public import TruthMines.Results.CyclicTripleBasis.Columns

/-! # Adjoining the first axis to a family with integral inverse columns -/

@[expose] public section

open Finset Matrix TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T R J : Type} [Fintype R]

def initial (R : Type) (i : Option R) : ℤ := i.elim 1 (fun _ => 0)

omit [Fintype R] in
lemma initial_eq [DecidableEq R] : initial R = Pi.single none (1 : ℤ) := by
  ext (_ | a) <;> simp [initial]

/-- Every square submatrix has an integral first column of its inverse. -/
structure Balanced (d : T → Option R → ℤ) : Prop where
  full : Full d
  first : ∀ f : Option R ↪ T, ∃ z, columns d f *ᵥ z = initial R

structure Ready (d : T → Option R → ℤ) : Prop extends Balanced d where
  radial : Full (tail d)

def adjoinFirst (d : T → Option R → ℤ) : Option T → Option R → ℤ :=
  fun i => i.elim (initial R) d

theorem Balanced.comp {d : T → Option R → ℤ} (h : Balanced d) (f : J ↪ T) :
    Balanced (d ∘ f) := ⟨h.full.comp f, fun g => h.first (g.trans f)⟩

theorem Ready.comp {d : T → Option R → ℤ} (h : Ready d) (f : J ↪ T) :
    Ready (d ∘ f) := ⟨h.toBalanced.comp f, h.radial.comp f⟩

theorem adjoin_balanced {d : T → Option R → ℤ} (h : Ready d) :
    Balanced (adjoinFirst d) := by
  have H (f : Option R ↪ Option T) :
      Free (adjoinFirst d) f ∧ ∃ z, columns (adjoinFirst d) f *ᵥ z = initial R := by
    by_cases he : ∃ j, f j = none
    · obtain ⟨j, hj⟩ := he
      obtain ⟨g, hg⟩ := just_some ((others j).trans f)
        (fun i => (f.injective.ne (others_ne j i)).trans_eq hj)
      change ∀ i, f (others j i) = some (g i) at hg
      refine ⟨?_, Pi.single j 1, ?_⟩
      · intro x hx
        have hh : (fun i => x (others j i)) = 0 := by
          apply h.radial g
          intro i
          have ht := hx (some i)
          rw [sum_others j, hj] at ht
          simpa [hg, adjoinFirst, initial, tail] using ht
        have hx' : x j = 0 := by
          have ht := hx none
          rw [sum_others j, hj] at ht
          simpa [adjoinFirst, initial, show ∀ i, x (others j i) = 0 from fun i => congrFun hh i]
            using ht
        exact zero_others j hx' (fun i => congrFun hh i)
      · rw [mulVec_single, MulOpposite.op_one, one_smul]
        ext i
        change adjoinFirst d (f j) i = _
        rw [hj]
        rfl
    · obtain ⟨g, hg⟩ := just_some f (not_exists.mp he)
      have hd : columns (adjoinFirst d) f = columns d g := by
        ext i j
        simp [columns, hg, adjoinFirst]
      rw [free_iff, hd]
      exact ⟨h.full.det _, h.first g⟩
  exact ⟨fun f => (H f).1, fun f => (H f).2⟩

def shear (d : T → Option R → ℤ) (D : ℤ) (u : R → ℤ) : T → Option R → ℤ :=
  fun l i => i.elim (d l none) fun j => d l (some j) + D * u j * d l none

lemma shear_det [DecidableEq R] (d : T → Option R → ℤ) (D : ℤ) (u : R → ℤ) (f : Option R ↪ T) :
    (columns (shear d D u) f).det = (columns d f).det := by
  apply det_eq_of_forall_row_eq_smul_add_const (fun i => i.elim 0 (fun j => D * u j)) none rfl
  rintro (_ | i) j <;> simp [columns, shear]

omit [Fintype R] in
lemma shear_zero (d : T → Option R → ℤ) (D : ℤ) (u : R → ℤ) (l : T) (h : d l none = 0) :
    shear d D u l = d l := by
  ext (_ | i) <;> simp [shear, h]

theorem shear_balanced [DecidableEq R] {d : T → Option R → ℤ} (h : Balanced d)
    {D : ℤ} (hd : ∀ f, (columns d f).det ∣ D) (u : R → ℤ) :
    Balanced (shear d D u) := by
  refine ⟨fun f => (free_iff _ _).mpr (by rw [shear_det]; exact h.full.det _), ?_⟩
  intro f
  let _ : Zero (Option R) := ⟨none⟩
  have hf : First (columns d f) := by
    obtain ⟨z, hz⟩ := h.first f
    rw [initial_eq] at hz
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hf.shift (hd f) (fun i => i.elim 0 (fun j => -u j))
  change columns d f *ᵥ z = Pi.single none (1 : ℤ) + _ at hz
  have h0 : ∑ j, d (f j) none * z j = 1 := by
    simpa [columns, mulVec, dotProduct] using congrFun hz none
  refine ⟨z, ?_⟩
  ext (_ | i)
  · exact h0
  · have hi : ∑ j, d (f j) (some i) * z j = D * -u i := by
      simpa [columns, mulVec, dotProduct] using congrFun hz (some i)
    change ∑ j, (d (f j) (some i) + D * u i * d (f j) none) * z j = 0
    simp_rw [add_mul, mul_assoc (D * u i), sum_add_distrib, ← mul_sum, h0, hi]
    ring

end TruthMines.Results.FixedOrderBases
