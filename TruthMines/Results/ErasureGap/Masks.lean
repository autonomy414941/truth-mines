module

public import TruthMines.Results.ErasureGap.Binary

/-!
# Counting code pairs by their sets of exceptional positions
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {A B C I : Type} [Fintype I]

def exception (l r x : C) : ℝ := if x = l ∨ x = r then 0 else 1

def mistakes (l r x : I → C) := ∑ i, exception (l i) (r i) (x i)

def mask (l r x : I → C) := univ.filter fun i ↦ ¬(x i = l i ∨ x i = r i)

theorem mistakes_eq (l r x : I → C) : mistakes l r x = (mask l r x).card := by
  unfold mistakes mask
  rw [← sum_boole]
  simp only [exception,ite_not]

variable [Fintype A] [Fintype B] {X : A → I → C} {Y : B → I → C}

def layer (X : A → I → C) (l r : I → C) (m : Finset I) :=
  univ.filter fun a ↦ mask l r (X a) = m

theorem on_layer {l r : I → C} {m : Finset I} {a : A} (ha : a ∈ layer X l r m)
    {i : I} (hi : i ∉ m) : X a i = l i ∨ X a i = r i := by
  rw [← (mem_filter.mp ha).2] at hi
  exact not_not.mp fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem off_layer {l r : I → C} {m : Finset I} {a : A} (ha : a ∈ layer X l r m)
    {i : I} (hi : i ∈ m) : ¬(X a i = l i ∨ X a i = r i) := by
  rw [← (mem_filter.mp ha).2] at hi
  exact (mem_filter.mp hi).2

/-- Only joint exceptions need to be fixed. A single exception
already forces erasure whatever the other letter is. -/
theorem count_layers [Fintype C] (hd : Injective (output X Y)) (l r : I → C)
    (u v : Finset I) :
    ((layer X l r u).card:ℝ) * (layer Y l r v).card ≤
    8^(u ∩ v).card * binaryPrice ^ (u ∪ v)ᶜ.card := by
  obtain ⟨U,hU,V,hV,hc,hl⟩ :=
    restrict_rows X Y (u ∩ v) (layer X l r u) (layer Y l r v)
  have he : FixedOutputs X Y (u ∪ v) U V := by
    intro i hi
    by_cases h : i ∈ u ∩ v
    · exact hl i h
    refine ⟨none, fun a ha b hb ↦ ite_eq_right ?_⟩
    intro he
    rcases mem_union.mp hi with hu|hv
    · have h' := on_layer (hV hb) (fun hv ↦ h (mem_inter.mpr ⟨hu,hv⟩))
      exact off_layer (hU ha) hu (he.symm ▸ h')
    have h' := on_layer (hU ha) (fun hu ↦ h (mem_inter.mpr ⟨hu,hv⟩))
    exact off_layer (hV hb) hv (he ▸ h')
  have hh := restricted_bound hd l r he
    (fun _ ha _ hi ↦ on_layer (hU ha) (fun h ↦ hi (mem_union_left _ h)))
    (fun _ hb _ hi ↦ on_layer (hV hb) (fun h ↦ hi (mem_union_right _ h)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (8:ℝ)^(u ∩ v).card))
  exact_mod_cast hc

theorem layer_sum (X : A → I → C) (l r : I → C) :
    (∑ a, exp (-6 * mistakes l r (X a))) =
    ∑ m : Finset I, ((layer X l r m).card:ℝ) * exp (-6) ^ m.card := by
  rw [← sum_fiberwise univ (fun a ↦ mask l r (X a)) (fun a ↦ exp (-6 * mistakes l r (X a)))]
  apply sum_congr rfl
  intro m _
  trans ∑ _a ∈ layer X l r m, exp (-6) ^ m.card
  · apply sum_congr rfl
    intro a ha
    rw [mistakes_eq,(mem_filter.mp ha).2,mul_comm,exp_nat_mul]
  simp [nsmul_eq_mul]

end TruthMines.Results.ErasureGap
