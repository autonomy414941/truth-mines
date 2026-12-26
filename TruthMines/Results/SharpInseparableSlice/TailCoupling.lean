/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.LayerCoupling
import Mathlib.Tactic

/-! The coupling of lower-tail words. All ordinary rows may use the
*same* randomly sampled row total; the slack row fills the remaining
capacity. Averaging the uniform conditional laws gives exactly the
uniform distribution on the whole lower tail. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.TailCoupling

open Finset FiniteWeights Layers LayerCoupling
open scoped Classical

noncomputable section

def Low (d r M : ℕ) :=
  {x : Fin r → Fin (M+1) // d*(∑ j, (x j).val) ≤ r*M}

instance {d r M : ℕ} : Fintype (Low d r M) := by
  unfold Low
  infer_instance

instance {d r M : ℕ} : Nonempty (Low d r M) :=
  ⟨⟨fun _ => 0,by simp⟩⟩

variable {d r M : ℕ}

def total (x : Low d r M) : ℕ := ∑ j, (x.val j).val

theorem total_le (x : Low d r M) : d*total x ≤ r*M := x.prop

def asRow (x : Low d r M) : Row r M (total x) := ⟨x.val,rfl⟩

def includeLayer (x : Low d r M) (y : Row r M (total x)) : Low d r M :=
  ⟨y.val,by have h := val_sum y; exact h.symm ▸ total_le x⟩

@[simp] theorem include_total (x : Low d r M) (y : Row r M (total x)) :
    total (includeLayer x y)=total x := val_sum y

theorem include_injective (x : Low d r M) : Function.Injective (includeLayer x) :=
  fun y z h => Subtype.ext (congrArg (fun X : Low d r M => X.val) h)

theorem include_range (x y : Low d r M) :
    (∃ z, includeLayer x z=y) ↔ total x=total y := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (include_total x z).symm
  · intro he
    exact ⟨⟨y.val,he.symm⟩,Subtype.ext rfl⟩

/-- Conditional uniform distribution on the layer of the sampled word. -/
def conditional (x : Low d r M) : Low d r M → ℝ :=
  push (includeLayer x) (uniform (Row r M (total x)))

theorem conditional_mass (x : Low d r M) : IsMass (conditional x) := by
  letI : Nonempty (Row r M (total x)) := ⟨asRow x⟩
  exact push_mass _ uniform_mass

theorem conditional_formula (x y : Low d r M) :
    conditional x y =
      if total x=total y then ((Fintype.card (Row r M (total x)) : ℕ) : ℝ)⁻¹ else 0 := by
  unfold conditional push
  by_cases h : total x=total y
  · rw [if_pos h]
    obtain ⟨z,hz⟩ := (include_range x y).2 h
    rw [sum_eq_single z]
    · simp [hz,uniform]
    · intro w _ hne
      have hn : includeLayer x w ≠ y := by
        rw [← hz]
        exact (include_injective x).ne hne
      simp [hn]
    · simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro z _
    have hn : includeLayer x z ≠ y := fun he => h ((include_range x y).1 ⟨z,he⟩)
    simp [hn]

theorem conditional_symm (x y : Low d r M) : conditional x y=conditional y x := by
  rw [conditional_formula,conditional_formula]
  by_cases h : total x=total y
  · rw [if_pos h,if_pos h.symm,h]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem conditional_uniform :
    act (conditional (d:=d) (r:=r) (M:=M)) (uniform (Low d r M)) =
      uniform (Low d r M) := by
  funext y
  unfold act
  simp_rw [conditional_symm _ y]
  change (∑ x : Low d r M, (Fintype.card (Low d r M) : ℝ)⁻¹ * conditional y x) =
    (Fintype.card (Low d r M) : ℝ)⁻¹
  rw [← mul_sum,(conditional_mass y).2,mul_one]

def Good (d r M : ℕ) :=
  {x : Fin d → Low d r M // ∀ j, ∑ i, ((x i).val j).val ≤ M}

instance {d r M : ℕ} : Fintype (Good d r M) := by
  unfold Good
  infer_instance

def project (X : Good d r M) (i : Fin d) := X.val i

private abbrev totals (x : Low d r M) : Option (Fin d) → ℕ
  | none => r*M-d*total x
  | some _ => total x

private theorem totals_sum (x : Low d r M) : ∑ i, totals x i = r*M := by
  rw [Fintype.sum_option]
  simp only [totals,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact Nat.sub_add_cancel (total_le x)

private def forgetSlack (x : Low d r M) (Y : Mat r M (totals x)) : Good d r M :=
  ⟨fun i => includeLayer x (row Y (some i)),fun j => by
    have h := col_sum Y j
    rw [Fintype.sum_option] at h
    change (∑ i : Fin d, val (row Y (some i)) j) ≤ M
    omega⟩

/-- The lower-tail words admit a simultaneous ordinary uniform coupling
whose coordinatewise sums do not overflow the digit bound. -/
theorem exists_good (hd : 3 ≤ d) :
    ∃ μ : Good d r M → ℝ, IsMass μ ∧
      ∀ i, push (fun X => project X i) μ = uniform (Low d r M) := by
  classical
  by_cases hr : r=0
  · subst r
    let x : Low d 0 M := Classical.choice inferInstance
    let X : Good d 0 M := ⟨fun _ => x,fun j => Fin.elim0 j⟩
    have hsub : Subsingleton (Low d 0 M) := ⟨fun x y =>
      Subtype.ext (funext fun j => Fin.elim0 j)⟩
    letI := hsub
    letI : Unique (Low d 0 M) := uniqueOfSubsingleton x
    refine ⟨push (fun _ : Unit => X) (uniform Unit),push_mass _ uniform_mass,?_⟩
    intro i
    rw [push_comp]
    funext y
    simp [push,uniform,Subsingleton.elim (project X i) y]
  have hr' : 0<r := Nat.pos_of_ne_zero hr
  have hm : 2 ≤ Fintype.card (Option (Fin d)) := by simp; omega
  choose μ hμ hMarg using fun x : Low d r M =>
    exists_uniform_layers hr' hm (totals_sum x)
  let P (x : Low d r M) := push (forgetSlack x) (μ x)
  have hP (x : Low d r M) : IsMass (P x) := push_mass _ (hμ x)
  have hCompat (x : Low d r M) (i : Fin d) :
      push (fun X => project X i) (P x) = conditional x := by
    unfold P conditional
    rw [push_comp]
    have he : (fun X => project X i) ∘ forgetSlack x =
        includeLayer x ∘ (fun Y : Mat r M (totals x) => row Y (some i)) := rfl
    rw [he]
    exact (push_comp (includeLayer x)
      (fun Y : Mat r M (totals x) => row Y (some i)) (μ x)).symm.trans
      (congrArg (push (includeLayer x)) (hMarg x (some i)))
  refine ⟨act P (uniform (Low d r M)),act_mass P hP uniform_mass,?_⟩
  intro i
  rw [push_act]
  simp_rw [fun x => hCompat x i]
  exact conditional_uniform

end
end TruthMines.Results.SharpInseparableSlice.TailCoupling
