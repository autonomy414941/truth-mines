module

public import TruthMines.Results.AdderRate.Rectangles

/-!
# Applying the independent-input estimate inside each rectangle
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {I A B : Type} [Fintype I] (X : A → I → Letter 0) (Y : B → I → Letter 0)
  (b : I → ℝ)

private theorem separable (m : I → Mark) (w : ℝ) :
    Independent (fun u ↦ weight X Y b w (embed X Y m u)) := by
  let f (a : A) := ∑ i, (2*b i*(X a i).val-(b i)^2)
  let g (a : B) := ∑ i, -(2*b i*(Y a i).val)
  refine ⟨fun a ↦ exp (w*f a.val),fun a ↦ exp (w*g a.val),?_⟩
  intro u
  dsimp only
  rw [weight,← exp_add,← mul_add]
  congr 2
  unfold f g
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by unfold field changeBit embed; dsimp; ring

variable [Fintype A] [Fintype B] {base slope C r : ℝ}

private theorem weighted_line (hd : Decodes X Y) (line : Line base slope C r)
    (ρ : A × B → ℝ) (hp : ∀ z, 0 < ρ z) (hind : Independent ρ) :
    ∃ F : A × B → ℝ,
      ∑ z, ρ z * (r*fields X Y b z - slope*centers X Y z) ≤ ∑ z, ρ z * F z ∧
      ∑ z, exp (F z) ≤ ∏ i, exp (base+(r^2/C-r)*(b i)^2) := by
  rcases isEmpty_or_nonempty (A × B) with he|he
  · exact ⟨fun _ ↦ 0, by simp, by simp; exact prod_nonneg fun _ _ ↦ (exp_pos _).le⟩
  let S := ∑ z, ρ z
  have hs : 0 < S := sum_pos (fun z _ ↦ hp z) univ_nonempty
  let p : Law (A × B) := ⟨fun z ↦ S⁻¹ * ρ z, fun z ↦ mul_nonneg (by positivity) (hp z).le,
    by rw [← mul_sum]; exact inv_mul_cancel₀ hs.ne'⟩
  have hi : Independent p.w := by
    obtain ⟨f,g,h⟩ := hind
    refine ⟨fun a ↦ S⁻¹*f a,g,fun z ↦ ?_⟩
    change S⁻¹*ρ z = _
    rw [h, mul_assoc]
  obtain ⟨F,hF,hc⟩ := line X Y hd b p hi
  refine ⟨F,?_,hc⟩
  simp only [Law.mean, p, mul_assoc, ← mul_sum] at hF
  exact le_of_mul_le_mul_left hF (by positivity : 0 < S⁻¹)

theorem conditional (hd : Decodes X Y) (line : Line base slope C r)
    {β : ℝ} (hβ : 0 ≤ β) (w ν : ℝ) (m : I → Mark) :
    ∃ F : A × B → ℝ,
      ∑ z, joint X Y b β w m z *
        ((r-w)*fields X Y b z - slope*centers X Y z + (slope-ν)*markCount m) ≤
          ∑ z, joint X Y b β w m z * F z ∧
      ∑ z, joint X Y b β w m z * exp (F z) ≤ ∏ i, budget base C r ν β (b i) (m i) := by
  let e := embed X Y m
  let ρ (u : Left X m × Right Y m) := weight X Y b w (e u)
  let v (i : Free m) := b i.val
  obtain ⟨f,hf,hc⟩ := weighted_line _ _ v (restrict_decodes X Y m hd) line ρ
    (fun _ ↦ exp_pos _) (separable X Y b m w)
  let t (u : Left X m × Right Y m) := r*imposed m b - ν*markCount m - w*fields X Y b (e u)
  let F := extend e (fun u ↦ f u + t u) (fun _ ↦ 0)
  have he (u) : F (e u) = f u + t u := (embed_inj X Y m).extend_apply ..
  have hp : 0 ≤ ∏ i, scale β (m i) := prod_nonneg fun _ _ ↦ scale_nonneg hβ _
  refine ⟨F,?_,?_⟩
  · rw [transport, transport]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have hh := add_le_add_left hf (∑ u, ρ u * t u)
    simp only [← sum_add_distrib, ← mul_add] at hh
    refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
    · refine sum_congr rfl fun u _ ↦ ?_
      change ρ u * _ = ρ u * _
      congr 1
      simp only [t, e, fields_embed, centers_embed, v]
      ring
    exact sum_congr rfl fun u _ ↦ by rw [he]
  rw [transport, budget_split]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hc (exp_pos _).le)) hp
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  change exp (w*fields X Y b (e u)) * exp (F (e u)) = _
  rw [he, ← exp_add, ← exp_add]
  unfold t
  congr 1
  ring

end TruthMines.Results.AdderRate
