module

public import TruthMines.Results.FiveBody.Labels

/-!
# Ordering labels around specified particles and disjoint pairs
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} {i j k l : ι}

lemma order_pair (e : Fin 5 ≃ ι) (hij : i ≠ j) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j := by
  classical
  let f := e.trans (Equiv.swap (e 0) i)
  have he : f 0 = i := Equiv.swap_apply_left _ _
  refine ⟨f.trans (Equiv.swap (f 1) j),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) (he ▸ hij)]
  exact he

lemma order_triple (e : Fin 5 ≃ ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j ∧ p 2 = k := by
  classical
  obtain ⟨f,rfl,rfl⟩ := order_pair e hij
  refine ⟨f.trans (Equiv.swap (f 2) k),?_,?_,Equiv.swap_apply_left _ _⟩
  · exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hik
  · exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hjk

lemma order_disjoint (e : Fin 5 ≃ ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ p : Fin 5 ≃ ι, p 0 = i ∧ p 1 = j ∧ p 3 = k ∧ p 4 = l := by
  classical
  obtain ⟨f,rfl,rfl,rfl⟩ := order_triple e hij hik hjk
  let g := f.trans (Equiv.swap (f 3) l)
  have h₀ : g 0 = f 0 := Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hil
  have h₁ : g 1 = f 1 := Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hjl
  have h₂ : g 2 = f 2 := Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) hkl
  have h₃ : g 3 = l := Equiv.swap_apply_left _ _
  let a : Fin 5 ≃ Fin 5 := (Equiv.swap 3 2).trans (Equiv.swap 4 3)
  exact ⟨a.trans g,h₀,h₁,h₂,h₃⟩

end TruthMines.FiveBody
