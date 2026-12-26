module

public import TruthMines.Results.FixedOrderBases.Savings

/-! # From a two-witness coincidence to the compressed support -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I : Type} {L K C R : ℕ}

noncomputable def designate (x y : T) : T ↪ Bool ⊕ T where
  toFun i := if i = x then .inl true else if i = y then .inl false else .inr i
  inj' := by intro i j h; dsimp at h; grind

def inclusion (W : Finset T) : W ↪ T := Function.Embedding.subtype _

namespace Codec

variable {W : Finset T} (E : Codec (inclusion W) L K C R)

theorem padded (x y : T) (hx : x ∉ W) (hy : y ∉ W) (S : Finset T)
    (hs : S ⊆ W) (u : T → E.U) :
    ∃ z, ∑ l ∈ S, E.points (designate x y l) (u l) = E.plain (inclusion W) z := by
  let a : E.U := fun _ => ⟨0, E.s.npos⟩
  let v (l : T) := if l ∈ S then u l else a
  refine ⟨fun i => v i, ?_⟩
  have ha (l) : E.ordinary l a = 0 := by ext <;> simp [ordinary, a, dig]
  have he (l) (hl : l ∈ S) : designate x y l = .inr l := by
    have h₁ : l ≠ x := fun he => hx (he ▸ hs hl)
    have h₂ : l ≠ y := fun he => hy (he ▸ hs hl)
    change (if l = x then _ else if l = y then _ else _) = _
    rw [ite_eq_right h₁, ite_eq_right h₂]
  rw [plain, arraySum, map_sum]
  change _ = ∑ i : W, E.render (E.ordinary i.val (v i.val))
  rw [sum_coe_sort W (fun l => E.render (E.ordinary l (v l)))]
  rw [← sum_subset hs (fun l _ hn => by simp [v, hn, ha])]
  exact sum_congr rfl fun l hl => by rw [he l hl]; simp [points, v, hl]

theorem signed_support {x y : T} (hxy : x ≠ y) (hx : x ∉ W) (hy : y ∉ W)
    {P : I → Finset T} {b : Finset I} {i j : I} (hi : i ∈ b) (hj : j ∉ b)
    (h₁ : x ∈ P j) (h₂ : y ∈ P i) (h₃ : (P j).erase x ⊆ W) (h₄ : (P i).erase y ⊆ W)
    (v : I → E.G) (z : E.G)
    (hz : Concurrent (E.points ∘ designate x y) P b v z) :
    z + (v i - v j) ∈ outputs E.skew := by
  obtain ⟨t, ht⟩ := hz
  obtain ⟨u, hu⟩ := ht j
  obtain ⟨a, ha⟩ := ht i
  obtain ⟨u', hu'⟩ := E.padded x y hx hy _ h₃ u
  obtain ⟨a', ha'⟩ := E.padded x y hx hy _ h₄ a
  simp only [Function.comp_apply, ite_eq_right hj, add_zero, ite_eq_left hi] at hu ha
  rw [← add_sum_erase _ _ h₁, hu'] at hu
  rw [← add_sum_erase _ _ h₂, ha'] at ha
  have he : designate x y x = .inl true := by simp [designate]
  have hf : designate x y y = .inl false := by simp [designate, hxy.symm]
  rw [he, points] at hu
  rw [hf, points] at ha
  refine mem_outputs.mpr ⟨(u x, a y, u', a'), ?_⟩
  change _ - _ + (_ - _) = _
  calc
    _ = (t - v j) - (t - (v i + z)) := by
      conv_rhs => lhs; rw [hu]
      conv_rhs => rhs; rw [ha]
      abel
    _ = _ := by abel

end Codec

end TruthMines.Results.FixedOrderBases
