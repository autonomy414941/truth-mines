module

public import TruthMines.Results.BicyclicCoinvariants.Statement
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Scaling a relation in a saturated presentation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

open Matrix

theorem mem_image {A : Mat p s} {v : Vectors p s} :
    v ∈ imageOf A ↔ ∃ w, A *ᵥ w = v := Iff.rfl

theorem image_mem (A : Mat p s) (v : Vectors p s) : A *ᵥ v ∈ imageOf A :=
  mem_image.mpr ⟨v, rfl⟩

theorem image_mul_le (A B : Mat p s) : imageOf (A * B) ≤ imageOf A := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨B *ᵥ y, mulVec_mulVec ..⟩

theorem image_mul_unit (A : Mat p s) {U : Mat p s} (h : IsUnit U) :
    imageOf (A * U) = imageOf A := by
  obtain ⟨V, hV⟩ := h.exists_right_inv
  refine le_antisymm (image_mul_le ..) ?_
  simpa [mul_assoc, hV] using image_mul_le (A * U) V

theorem image_pair (A B C : Mat p s) :
    imageOf A ⊔ imageOf (A * B + C) = imageOf A ⊔ imageOf C := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    intro x hx
    obtain ⟨w, rfl⟩ := mem_image.mp hx
    rw [add_mulVec]
    exact AddSubgroup.mem_sup.mpr ⟨_, image_mul_le _ _ (image_mem _ w),
      _, image_mem _ w, rfl⟩
  · refine sup_le le_sup_left ?_
    intro x hx
    obtain ⟨w, rfl⟩ := mem_image.mp hx
    exact AddSubgroup.mem_sup.mpr ⟨_, (imageOf A).neg_mem
      (image_mul_le A B (image_mem _ w)), _, image_mem _ w, by rw [add_mulVec, neg_add_cancel_left]⟩

theorem image_pair' (A B C : Mat p s) :
    imageOf A ⊔ imageOf (C + A * B) = imageOf A ⊔ imageOf C := by
  rw [add_comm C, image_pair]

/-- The two index facts needed from a Weierstrass presentation. -/
structure Regular (A : Mat p s) (d : ℕ) : Prop where
  sat : ∀ v, (p : Mat p s) *ᵥ v ∈ imageOf A → v ∈ imageOf A
  index : (imageOf A ⊔ imageOf (p : Mat p s)).index = p^(s*d)

/-- Number of elements in the coinvariants modulo p^n. The T-direction
has order dividing p^a and the scalar direction has order dividing p^b. -/
def orderAt (T : Mat p s) (a b n : ℕ) : ℕ :=
  Nat.card (Vectors p s ⧸ (imageOf (omegaAt b (Y p s)) ⊔ imageOf (omegaAt a T) ⊔
    imageOf ((p : Mat p s)^n)))

/-- Truncated order for any two relations. -/
def sizeAt (A B : Mat p s) (n : ℕ) : ℕ :=
  (imageOf A ⊔ imageOf B ⊔ imageOf ((p : Mat p s)^n)).index

theorem size_congr {A B A' B' : Mat p s} (h : imageOf A ⊔ imageOf B =
    imageOf A' ⊔ imageOf B') (n : ℕ) : sizeAt A B n = sizeAt A' B' n := by
  unfold sizeAt
  rw [h]

theorem size_zero (A B : Mat p s) : sizeAt A B 0 = 1 := by
  have h : imageOf (1 : Mat p s) = ⊤ :=
    top_unique (fun x _ ↦ mem_image.mpr ⟨x, one_mulVec _⟩)
  simp [sizeAt, h]

private theorem pull_p {A : Mat p s} {d : ℕ} (h : Regular A d) (B C : Mat p s) :
    (imageOf A ⊔ imageOf ((p : Mat p s) * B) ⊔ imageOf ((p : Mat p s) * C)).comap
        (p : Mat p s).mulVecLin.toAddMonoidHom =
      imageOf A ⊔ imageOf B ⊔ imageOf C := by
  ext v
  rw [AddSubgroup.mem_comap]
  change (p : Mat p s) *ᵥ v ∈ _ ↔ _
  simp only [AddSubgroup.mem_sup, mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, _, ⟨z, rfl⟩, he⟩
    have hv : v - B *ᵥ y - C *ᵥ z ∈ imageOf A := by
      apply h.sat
      rw [mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← he]
      convert image_mem A x using 1
      abel
    refine ⟨_, ⟨_, mem_image.mp hv, _, ⟨y, rfl⟩, rfl⟩, _, ⟨z, rfl⟩, ?_⟩
    abel
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨(p : Mat p s) *ᵥ x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, _, ⟨z, rfl⟩, ?_⟩
    simp only [mulVec_add, mulVec_mulVec, Nat.cast_comm p A]

theorem scale_succ {A : Mat p s} {d : ℕ} (h : Regular A d) (B : Mat p s) (n : ℕ) :
    sizeAt A ((p : Mat p s) * B) (n+1) = p^(s*d) * sizeAt A B n := by
  let J := imageOf A ⊔ imageOf ((p : Mat p s) * B) ⊔
    imageOf ((p : Mat p s) * (p : Mat p s)^n)
  have hj : J ⊔ imageOf (p : Mat p s) = imageOf A ⊔ imageOf (p : Mat p s) := by
    unfold J
    rw [sup_assoc, sup_eq_right.mpr (image_mul_le _ _), sup_assoc,
      sup_eq_right.mpr (image_mul_le _ _)]
  have hk : J.relIndex (imageOf (p : Mat p s)) = sizeAt A B n := by
    rw [show imageOf (p : Mat p s) = (p : Mat p s).mulVecLin.toAddMonoidHom.range from rfl,
      ← AddSubgroup.index_comap]
    unfold J
    rw [pull_p h]
    rfl
  rw [sizeAt, pow_succ']
  change J.index = _
  rw [← AddSubgroup.relIndex_mul_index (show J ≤ J ⊔ imageOf (p : Mat p s) from le_sup_left),
    AddSubgroup.relIndex_sup_left, hk, hj, h.index, mul_comm]

theorem scale {A : Mat p s} {d : ℕ} (h : Regular A d) (B : Mat p s) (r n : ℕ) :
    sizeAt A ((p : Mat p s)^r * B) n = p^(s*d*min n r) * sizeAt A B (n-r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => simp [size_zero]
    | succ n =>
      rw [pow_succ', mul_assoc, scale_succ h, ih, Nat.succ_sub_succ_eq_sub,
        Nat.succ_min_succ, mul_comm _ (min n r).succ]
      simp only [Nat.succ_eq_add_one, add_mul, one_mul, pow_add]
      ac_rfl

theorem size_zero_right {A : Mat p s} {d : ℕ} (h : Regular A d) (n : ℕ) :
    sizeAt A 0 n = p^(s*d*n) := by
  simpa [size_zero] using scale h 0 n n

theorem size_pos {A : Mat p s} {d : ℕ} (h : Regular A d) (B : Mat p s) (n : ℕ) :
    0 < sizeAt A B n := by
  have h0 : imageOf (0 : Mat p s) ≤ imageOf B := by
    intro v hv
    obtain ⟨w, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨0, by simp⟩
  have hd : sizeAt A B n ∣ sizeAt A 0 n :=
    AddSubgroup.index_dvd_of_le (sup_le_sup (sup_le_sup le_rfl h0) le_rfl)
  rw [size_zero_right h] at hd
  exact Nat.pos_of_dvd_of_pos hd (pow_pos (Fact.out : p.Prime).pos _)

end TruthMines.Results.BicyclicCoinvariants
