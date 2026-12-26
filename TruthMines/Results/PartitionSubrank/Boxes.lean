module

public import TruthMines.Results.PartitionSubrank.Ramsey
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Results.PartitionSubrank.Box

/-! The analogous Ramsey dichotomy with independently chosen input spaces.
Build a whole s-dimensional subspace when the last slot of a cut is reached. -/

@[expose] public section

open Finset Module
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {n s t : ℕ} {ι ο K A : Type} [Field K] [Fintype ι] [Fintype A]

theorem nullspace (M : A → ι → K) (hd : Fintype.card A + s ≤ Fintype.card ι) :
    ∃ z : Fin s → ι → K, LinearIndependent K z ∧ ∀ a i, ∑ j, M a j * z i j = 0 := by
  let L := (Matrix.of M).mulVecLin
  have hn := L.finrank_range_add_finrank_ker
  have hr := L.range.finrank_le
  rw [finrank_pi] at hn hr
  obtain ⟨z,hz⟩ := exists_linearIndependent_of_le_finrank (show s ≤ finrank K L.ker by omega)
  exact ⟨_,hz.map (f := L.ker.subtype) (by simp),
    fun a i => congrFun (LinearMap.mem_ker.mp (z i).property) a⟩

private def partialBox (c : A → Cut n ι K) (k : ℕ) (v : Fin n → Fin s → ι → K) : Prop :=
  (∀ i : Fin n, i.val < k → LinearIndependent K (v i)) ∧
  ∀ a, (c a).last.val < k → ∀ f : Fin n → Fin s, (c a).eval (fun i => v i (f i)) = 0

private theorem boxes (c : A → Cut n ι K)
    (hd : Fintype.card A * s^(n-1) + s ≤ Fintype.card ι) (k : ℕ) (hk : k ≤ n) :
    ∃ v : Fin n → Fin s → ι → K, partialBox c k v := by
  induction k with
  | zero => exact ⟨0,by simp [partialBox]⟩
  | succ k ih =>
    obtain ⟨v,hv,hg⟩ := ih (by omega)
    let w (f : Fin (n-1) → Fin s) (i : Fin n) :=
      if h : i.val < n-1 then v i (f ⟨i.val,h⟩) else 0
    let M (p : A × (Fin (n-1) → Fin s)) := (c p.1).row (w p.2)
    obtain ⟨z,hz,he⟩ := nullspace M (s := s) (by simpa [Fintype.card_fun] using hd)
    let b : Fin n := ⟨k,hk⟩
    refine ⟨Function.update v b z,fun i hi => ?_,fun a ha f => ?_⟩
    · by_cases h : i = b
      · rw [h,Function.update_self]
        exact hz
      rw [Function.update_of_ne h]
      exact hv i (by have : i.val ≠ k := fun he => h (Fin.ext he); omega)
    rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with heq|hlt
    · let g (j : Fin (n-1)) := f ⟨j.val,by omega⟩
      have hh := he (a,g) (f b)
      unfold M at hh
      rw [← Cut.linear] at hh
      refine ((c a).congr _ _ ?_).trans hh
      intro i hi
      have hb : (c a).last = b := Fin.ext heq
      rcases hi.eq_or_lt with h|h
      · subst i
        simp [hb]
      rw [Function.update_of_ne (show i ≠ b by rw [← hb]; exact h.ne),
        Function.update_of_ne h.ne]
      have h' : i.val < n-1 := by have : i.val < k := heq ▸ h; omega
      simp [w,h',g]
    · refine ((c a).congr _ _ ?_).trans (hg a hlt f)
      intro i hi
      rw [Function.update_of_ne (show i ≠ b from
        fun he => (lt_of_le_of_lt (show i.val ≤ _ from hi) hlt).ne (congrArg Fin.val he))]

omit [Fintype ι] in
theorem independent_lists (F : MultilinearMap K (fun _ : Fin n => ι → K) (ο → K))
    (v : Fin n → Fin t → ι → K)
    (h : LinearIndependent K (fun f : Fin n → Fin t => F (fun i => v i (f i)))) :
    ∀ i, LinearIndependent K (v i) := by
  intro i
  cases t with
  | zero => exact linearIndependent_empty_type
  | succ t =>
    let f (j : Fin (t+1)) : Fin n → Fin (t+1) := Function.update (fun _ => 0) i j
    have hf : Function.Injective f := fun j k he => by simpa [f] using congrFun he i
    refine LinearIndependent.of_comp (F.toLinearMap (fun j => v j 0) i) ?_
    have he : (F.toLinearMap (fun j => v j 0) i) ∘ v i =
        (fun g : Fin n → Fin (t+1) => F (fun j => v j (g j))) ∘ f := by
      funext a
      simp only [Function.comp_apply,MultilinearMap.toLinearMap_apply,f,Function.apply_update]
    rw [he]
    exact h.comp _ hf

theorem box_ramsey_proof [Infinite K] [Fintype ο] (hn : 0 < n)
    (F : MultilinearMap K (fun _ : Fin n => ι → K) (ο → K))
    (hd : ((t+1)^n - 2^n) * s^(n-1) + s ≤ Fintype.card ι) :
    (∃ v : Fin n → Fin s → ι → K, (∀ i, LinearIndependent K (v i)) ∧
      ∀ x : Fin n → ι → K, (∀ i, x i ∈ Submodule.span K (Set.range (v i))) → F x = 0) ∨
    (∃ y : Fin n → Fin t → ι → K, (∀ i, LinearIndependent K (y i)) ∧
      LinearIndependent K (fun f : Fin n → Fin t => F (fun i => y i (f i)))) := by
  obtain ⟨T,hT⟩ := table F
  by_cases h : Complete T (Fin t)
  · obtain ⟨y,hy⟩ := h
    have hi : LinearIndependent K (fun f : Fin n → Fin t => F (fun i => y i (f i))) := by
      simp only [hT]
      exact hy
    exact Or.inr ⟨y,independent_lists F y hi,hi⟩
  have hh := bound_proof hn T h
  rw [Fintype.card_fin] at hh
  obtain ⟨A,hA,P,hc,hP⟩ := attained hn T
  have he : Fintype.card A ≤ (t+1)^n - 2^n := by omega
  obtain ⟨v,hv,hg⟩ := boxes (s := s) (fun a => (P a).toCut)
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _).trans hd) n le_rfl
  refine Or.inl ⟨v,fun i => hv i i.isLt,on_span F v (fun f => ?_)⟩
  rw [hT]
  exact funext (hP.zero _ (fun a => hg a (P a).last.isLt f))

end
end TruthMines.Results.PartitionSubrank
