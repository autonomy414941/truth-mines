module

public import TruthMines.Results.BorderStrength.Statement
public import TruthMines.Results.BorderStrength.Free
public import Mathlib.LinearAlgebra.Vandermonde

/-! A diagonal system of quadrics whose differentials stay independent on
every linear subspace of sufficiently small codimension. -/

@[expose] public section

open Finset Module

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {I J K D : Type} [Fintype I] [Fintype J] [Field K] [AddCommGroup D] [Module K D]
  [FiniteDimensional K D]

def Separates (w : I → J → K) : Prop :=
  ∀ (c : I → K) (s : Finset J), Fintype.card I ≤ s.card →
    (∀ j ∈ s, ∑ i, c i * w i j = 0) → c = 0

omit [Fintype J] in
theorem vandermonde {t : ℕ} (e : I ≃ Fin t) (v : J → K) (hv : Function.Injective v) :
    Separates (weights e v) := by
  intro c s hc h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card ↥s by
      rw [← Fintype.card_congr e,Fintype.card_coe]; exact hc)
  let u (i : Fin t) := v (f i)
  have hu : Function.Injective u := hv.comp (Subtype.val_injective.comp f.injective)
  have he (j : Fin t) : ∑ i : Fin t, c (e.symm i) * u j ^ i.val = 0 := by
    rw [← Equiv.sum_comp e]
    simpa [u,weights] using h (f j) (f j).property
  have hh := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (v := fun i => c (e.symm i)) hu he
  ext i
  simpa using congrFun hh (e i)

theorem faithful (L : (I → K) →ₗ[K] D) :
    ∃ a : I → K, L a = 0 ∧ ∀ x : I → K, L x = 0 → (∀ i, a i * x i = 0) → x = 0 := by
  obtain ⟨p,_,h,hz⟩ := pivots L
  obtain ⟨a,ha,he⟩ := h (fun _ => 1)
  exact ⟨a,ha,fun x hx hh => hz x hx fun i hi => by simpa [he i hi] using hh i⟩

/-- One vector tests all diagonal bilinear forms on a common set of nodes. -/
theorem tests (L : (J → K) →ₗ[K] D) :
    ∃ (a : J → K) (s : Finset J), L a = 0 ∧ Fintype.card J ≤ s.card + 2 * finrank K D ∧
      ∀ f : J → K, (∀ y : J → K, L y = 0 → ∑ j, f j * a j * y j = 0) →
      ∀ j ∈ s, f j = 0 := by
  classical
  obtain ⟨p,hp,h, _⟩ := pivots L
  let R : (J → K) →ₗ[K] (↥p → K) := LinearMap.pi fun i => LinearMap.proj i.val
  obtain ⟨q,hq,h',_⟩ := pivots (L.prod R)
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at hq
  obtain ⟨a,ha,he⟩ := h' (fun _ => 1)
  have hl : L a = 0 := congrArg Prod.fst ha
  have hr (j) (hj : j ∈ p) : a j = 0 :=
    congrFun (show R a = 0 from congrArg Prod.snd ha) ⟨j,hj⟩
  refine ⟨a,qᶜ,hl,by rw [card_compl]; omega,fun c hc => ?_⟩
  intro j hj
  have haj : a j = 1 := he j (mem_compl.mp hj)
  have hjp : j ∉ p := fun h => one_ne_zero (haj.symm.trans (hr _ h))
  obtain ⟨y,hy,hy'⟩ := h (fun k => if k = j then 1 else 0)
  have hh := hc y hy
  rw [sum_eq_single j] at hh
  · simpa [haj,hy' j hjp] using hh
  · intro k _ hkj
    by_cases hk : k ∈ p
    · simp [hr k hk]
    · simp [hy' k hk,hkj]
  · simp

open scoped Classical in
theorem supplement (s : Finset J) (t : ℕ) (ht : t ≤ Fintype.card J) :
    ∃ d : Finset J, d.card = t - s.card ∧ t ≤ (s ∪ d).card := by
  classical
  obtain ⟨d,h,c⟩ := exists_subset_card_eq (s := sᶜ)
    (n := t-s.card) (by rw [card_compl]; omega)
  have he : Disjoint s d := disjoint_left.mpr fun j hj hd => (mem_compl.mp (h hd)) hj
  exact ⟨d,c,by rw [card_union_of_disjoint he]; omega⟩

end
end TruthMines.Results.BorderStrength
