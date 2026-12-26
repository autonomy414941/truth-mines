module

public import TruthMines.Results.SevenTermProgressions.Energy
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translating the admissible radii

An average over all translates supplies both the restrictions on squared
norms and a final window of the requested length.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

variable {H M q m : ℤ} {A B : Finset ℤ} {d : ℕ}

theorem translate (hH : 0 < H) (hM : 0 < M) (hB : B ⊆ Ico 0 M)
    (E : ℤ → ℤ) (he : ∀ x ∈ A, E x ∈ Ico 0 H) :
    ∃ C ⊆ A, ∃ t : ℤ, (∀ x ∈ C, E x - t ∈ B) ∧
      (#A : ℤ) * #B ≤ (H+M) * #C := by
  let F : ℤ × ℤ → ℤ := fun p => E p.1 - p.2
  have maps : ∀ p ∈ A ×ˢ B, F p ∈ Ico (-M) H := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := mem_Ico.mp (he x hx)
    obtain ⟨c,d⟩ := mem_Ico.mp (hB hy)
    change E x - y ∈ Ico (-M) H
    rw [mem_Ico]
    omega
  obtain ⟨t,_,ht⟩ := large_fiber F ⟨0, mem_Ico.mpr ⟨by omega,hH⟩⟩ maps
  let T := {p ∈ A ×ˢ B | F p = t}
  have Tmem {p : ℤ × ℤ} (hp : p ∈ T) :
      p.1 ∈ A ∧ p.2 ∈ B ∧ E p.1 - p.2 = t := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, he⟩
  refine ⟨T.image Prod.fst, ?_, t, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (Tmem hp).1
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hy,he⟩ := Tmem hp
    rwa [show E p.1 - t = p.2 by omega]
  · have inj : Set.InjOn Prod.fst (T : Set (ℤ × ℤ)) := by
      intro p hp z hz e
      have ep := (Tmem hp).2.2
      have ez := (Tmem hz).2.2
      rw [e] at ep
      exact Prod.ext e (by omega)
    rw [card_image_iff.mpr inj]
    rw [card_product] at ht
    have hh : (#A : ℤ) * #B ≤ (#(Ico (-M) H) : ℤ) * #T := by exact_mod_cast ht
    rwa [Int.card_Ico_of_le _ _ (by omega), sub_neg_eq_add] at hh

theorem restrict_energy {P : Seq → Prop} (hq : 0 < q) (hM : 0 < M)
    (hA : A ⊆ Ico 0 (q^d)) (hl : Lift P q m d A) (hB : B ⊆ Ico 0 M) :
    ∃ C : Finset ℤ, C ⊆ Ico 0 (q^d) ∧ Lift P q m d C ∧
      (∃ t : ℤ, ∀ x ∈ C, energy q m d x - t ∈ B) ∧
      (#A : ℤ) * #B ≤ (((d : ℤ)+1)*q^2+M) * #C := by
  obtain ⟨C,hC,t,he,h⟩ := translate (A := A) (by positivity) hM hB
    (energy q m d) (fun x _ => energy_bound hq m d x)
  exact ⟨C, hC.trans hA, fun f hf => hl f (fun i hi => hC (hf i hi)), ⟨t,he⟩, h⟩

theorem window {N : ℕ} (hN : 0 < N) (hn : (N : ℤ) ≤ M)
    (hA : A ⊆ Ico 0 M) (hl : NoLinear A) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 7 → a + i * r ∈ S) → r = 0) ∧
      (#A : ℤ) * N ≤ 2*M * #S := by
  obtain ⟨C,hC,t,he,h⟩ := translate (A := A) (H := M) (M := N)
    (by omega) (by omega) (Subset.refl _) id (fun _ hx => hA hx)
  let F : ℤ → ℕ := fun x => (x-t).toNat+1
  have eq : ∀ x ∈ C, (F x : ℤ) = x-t+1 := by
    intro x hx
    have a : 0 ≤ x-t := (mem_Ico.mp (he x hx)).1
    simp [F, Int.toNat_of_nonneg a]
  refine ⟨C.image F, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have a : x-t < (N : ℤ) := (mem_Ico.mp (he x hx)).2
    have b : 0 ≤ x-t := (mem_Ico.mp (he x hx)).1
    have e := eq x hx
    rw [mem_Icc]
    omega
  · intro a r hs
    let f : Seq := fun i => (a : ℤ) + i * (r : ℤ) - 1 + t
    have hf : InSet A f := by
      intro i hi
      obtain ⟨x,hx,e⟩ := mem_image.mp (hs i hi)
      have ee := eq x hx
      rw [e] at ee
      push_cast at ee
      have ex : f i = x := by unfold f; omega
      exact ex.symm ▸ hC hx
    have hp : Linear f := by
      intro i hi
      simp only [f, d2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    have hh := hl f hf hp
    simp [f] at hh
    omega
  · have inj : Set.InjOn F ↑C := by
      intro a ha b hb e
      have ea := eq a ha
      have eb := eq b hb
      omega
    rw [card_image_iff.mpr inj]
    rw [Int.card_Ico_of_le _ _ (by omega), sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))

end TruthMines.Results.SevenTermProgressions
