module

public import TruthMines.Results.SparseFractions.Directions

/-!
# Separating slots by commutators

An available diagonal direction acts by pointwise multiplication on
upper and lower directions, up to a nonzero constant. Interpolation
then separates any labels distinguished by such directions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {K I J : Type} [Field K] [Fintype J]

theorem interpolate [Fintype I] (V : Submodule K (I → K)) (w : I → K)
    (hs : ∀ i j : I, i ≠ j → ∃ h : I → K, h i ≠ h j ∧ ∀ x ∈ V, h * x ∈ V)
    (hn : ∀ i, w i ≠ 0 → ∃ x ∈ V, x i ≠ 0) : w ∈ V := by
  have he : w = ∑ i, Pi.single i (w i) := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne hij.symm _
    · simp
  rw [he]
  refine V.sum_mem fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  have key (s : Finset I) : ∃ x ∈ V, x i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx,he⟩ := hn i hi
      exact ⟨x,hx,he,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨x,hx,hne,hz⟩ := ih
      by_cases hji : j = i
      · exact ⟨x,hx,hne,fun k hk hki => hz k
          ((mem_insert.mp hk).resolve_left (hji ▸ hki)) hki⟩
      obtain ⟨h,hh,hm⟩ := hs i j (Ne.symm hji)
      refine ⟨h * x - h j • x,V.sub_mem (hm x hx) (V.smul_mem _ hx),?_,?_⟩
      · simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hh) hne
      · intro k hk hki
        rcases mem_insert.mp hk with rfl | hk
        · simp
        · simp [hz k hk hki]
  obtain ⟨x,hx,hne,hz⟩ := key univ
  have eq : Pi.single i (w i) = (w i / x i) • x := by
    funext j
    by_cases h : j = i
    · simp [h, hne]
    · simp [Pi.single_eq_of_ne h, hz j (mem_univ _) h]
  rw [eq]
  exact V.smul_mem _ hx

variable {S : Subalgebra K (Tensor J K)}

def weights (S : Subalgebra K (Tensor J K)) (p : J → I) (M : Mat K) :
    Submodule K (I → K) where
  carrier := {f | Good S (fun j => f (p j) • M)}
  zero_mem' := by
    change Good S _
    exact ((show Good S (fun _ => (0 : Mat K)) from by
      simp only [Good, tangent]
      have h (j : J) : place j (0 : Mat K) = 0 := by
        ext r c; simp [place_apply]
      simp [h]).cong fun j => by simp)
  add_mem' := by
    intro f g hf hg
    exact (Good.add hf hg).cong fun j => by simp [add_smul]
  smul_mem' := by
    intro a f hf
    exact (Good.smul hf a).cong fun j => by simp [mul_smul]

theorem upper_weight {p : J → I} {x : I → K} :
    x ∈ weights S p (upper 1) ↔ Good S (fun j => upper (x (p j))) := by
  have h (t : K) : t • upper 1 = upper t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper]
  change Good S _ ↔ _
  simp only [h]

theorem lower_weight {p : J → I} {x : I → K} :
    x ∈ weights S p (lower 1) ↔ Good S (fun j => lower (x (p j))) := by
  have h (t : K) : t • lower 1 = lower t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower]
  change Good S _ ↔ _
  simp only [h]

variable [CharZero K] {p : J → I} {h : I → K}

theorem upper_mul (hd : Good S (fun j => diag (h (p j)))) :
    ∀ x ∈ weights S p (upper 1), h * x ∈ weights S p (upper 1) := by
  intro x hx
  rw [upper_weight] at hx ⊢
  refine ((hd.bracket hx).smul (2 : K)⁻¹).cong fun j => ?_
  ext r c; fin_cases r <;> fin_cases c <;> simp [diag, upper]; ring

theorem lower_mul (hd : Good S (fun j => diag (h (p j)))) :
    ∀ x ∈ weights S p (lower 1), h * x ∈ weights S p (lower 1) := by
  intro x hx
  rw [lower_weight] at hx ⊢
  refine ((hx.bracket hd).smul (2 : K)⁻¹).cong fun j => ?_
  ext r c; fin_cases r <;> fin_cases c <;> simp [diag, lower]; ring

end TruthMines.SparseFractions
