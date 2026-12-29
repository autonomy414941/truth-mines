module

public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Weighted families and the vacant coordinates

A mask C is allowed when it is disjoint from both sets. Given
the mask the two families are sampled independently, each with
its own weights restricted to the allowed sets. The mask law
will assign mass zero whenever a restriction is empty.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I A B : Type}

def odds : ℝ := 13/7

theorem odds_pos : 0 < odds := by norm_num [odds]

def vacant [Fintype I] (x y : Finset I) := (x ∪ y)ᶜ

def kernel [Fintype I] (x y : Finset I) (t : ℝ := odds) : ℝ := (1+t)^(vacant x y).card

theorem kernel_ge [Fintype I] {t : ℝ} (ht : 0 < t) (x y : Finset I) : 1 ≤ kernel x y t :=
  one_le_pow₀ (le_add_of_nonneg_right ht.le)

theorem kernel_symm [Fintype I] {t : ℝ} (x y : Finset I) : kernel x y t = kernel y x t := by
  simp only [kernel,vacant,union_comm x y]

def restrict (x c : Finset I) (r : ℝ) : ℝ := if Disjoint c x then r else 0

theorem restrict_insert (x c : Finset I) (r : ℝ) (i : I) :
    restrict x (insert i c) r = restrict x c r * off i x := by
  by_cases h : i ∈ x <;> simp [restrict,off,disjoint_insert_left,h]

structure Side (I A : Type) where
  set : A → Finset I
  wt : A → ℝ
  pos : ∀ a, 0 < wt a

namespace Side

variable (X : Side I A)

def raw (c : Finset I) (a : A) := restrict (X.set a) c (X.wt a)

theorem raw_nonneg (c : Finset I) (a : A) : 0 ≤ X.raw c a := by
  unfold raw restrict
  split
  · exact (X.pos _).le
  · exact le_rfl

theorem raw_pos {c : Finset I} {a : A} (h : 0 < X.raw c a) : Disjoint c (X.set a) := by
  by_contra he
  simp [raw,restrict,he] at h

variable [Fintype A]

def Z (c : Finset I) := ∑ a, X.raw c a

theorem Z_nonneg (c : Finset I) : 0 ≤ X.Z c := sum_nonneg fun a _ ↦ X.raw_nonneg c a

theorem raw_le (c : Finset I) (a : A) : X.raw c a ≤ X.Z c :=
  single_le_sum (f := X.raw c) (fun b _ ↦ X.raw_nonneg c b) (mem_univ a)

variable [Nonempty A]

def given (c : Finset I) : Law A :=
  if h : 0 < X.Z c then
    ⟨fun a ↦ X.raw c a / X.Z c, fun a ↦ div_nonneg (X.raw_nonneg c a) h.le, by
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h.ne'⟩
  else Law.uniform A

theorem recover_raw (c : Finset I) (a : A) :
    X.Z c * (X.given c).w a = X.raw c a := by
  unfold given
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have he := (X.Z_nonneg c).antisymm (le_of_not_gt h)
    rw [← he,zero_mul]
    exact (X.raw_nonneg c a).antisymm ((X.raw_le c a).trans he.ge)

theorem allowed {c : Finset I} (hc : 0 < X.Z c) {a : A} (ha : 0 < (X.given c).w a) :
    Disjoint c (X.set a) :=
  X.raw_pos ((mul_pos hc ha).trans_eq (X.recover_raw ..))

def missing (c : Finset I) (i : I) := (X.given c).absent X.set i

theorem missing_nonneg (c : Finset I) (i : I) : 0 ≤ X.missing c i :=
  Law.absent_nonneg ..

theorem missing_le (c : Finset I) (i : I) : X.missing c i ≤ 1 :=
  Law.absent_le ..

theorem missing_of_mem {c : Finset I} (hc : 0 < X.Z c) {i : I} (hi : i ∈ c) :
    X.missing c i = 1 := by
  refine Eq.trans ((X.given c).congr (g := fun _ ↦ 1) ?_) ((X.given c).const 1)
  exact fun a ha ↦ by simp [off, disjoint_left.mp (X.allowed hc ha) hi]

theorem Z_insert (i : I) (c : Finset I) :
    X.Z (insert i c) = X.Z c * X.missing c i := by
  unfold missing Law.absent Law.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc,X.recover_raw]
  exact restrict_insert ..

end Side

end TruthMines.Sandglass
