import TruthMines.DihedralPoints.Variation

/-!
# Absolute convergence and positivity

For every k the label (1,1,1) has a primitive signed point with one
zero coordinate. Descent through its class proves positivity even
though the triples being counted must have both summands positive.
-/

open Finset SquarefulTriples
open scoped Classical

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {σ : ℝ}

lemma choose_saving (hk : 0 < k) (hs : σ < gain k) :
    ∃ δ : ℝ, 0 < δ ∧ σ + heightPower k * δ < gain k := by
  have hp := heightPower_pos hk
  have hd := sub_pos.mpr hs
  refine ⟨(gain k-σ)/heightPower k/2, by positivity, ?_⟩
  rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith

lemma triples_one (k : ℕ) : triples k 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨⟨⟨h₁,h₂,he,_⟩,_⟩,hh⟩ := mem_triples.mp ht
  have hc : t.2.2 ≤ 1 := by exact_mod_cast hh
  omega

theorem moments (hk : 2 ≤ k) (hσ : 0 ≤ σ) (hs : σ < gain k) :
    Summable fun f : Form => (f.weight : ℝ)^σ * coefficient k f := by
  obtain ⟨δ,hδ,he⟩ := choose_saving (by omega) hs
  obtain ⟨_,_,h⟩ := variation hk hσ hδ he
  refine (h 1 le_rfl).1.congr ?_
  intro f
  simp [error,slice,triples_one,abs_of_nonneg (coefficient_nonneg k f)]

lemma summable_coefficient (hk : 2 ≤ k) : Summable (coefficient k) := by
  simpa using moments hk (le_refl 0) (gain_pos (by omega))

def constant (k : ℕ) := ∑' f : Form, coefficient k f

def unitLabel : Form := ⟨1,1,1,one_pos,one_pos,one_pos⟩

lemma unit_pos (hk : 0 < k) : 0 < coefficient k unitLabel := by
  have hr : Reduced k unitLabel := ⟨residual_one _,residual_one _,residual_one _⟩
  have hp : Point unitLabel k 1 0 1 := by
    constructor <;> simp [unitLabel]
  have he : (signed unitLabel k 1).Nonempty :=
    ⟨pack unitLabel 1 0,(mem_signed _).mpr ⟨1,0,1,hp,by simp [unitLabel],rfl⟩⟩
  rw [coefficient,ite_eq_left hr]
  exact div_pos (signedMass_pos hk he) (by norm_num)

theorem constant_pos (hk : 2 ≤ k) : 0 < constant k :=
  lt_of_lt_of_le (unit_pos (show 0 < k by omega))
    ((summable_coefficient hk).le_tsum unitLabel fun f _ => coefficient_nonneg k f)

lemma slice_card (k : ℕ) (B : ℝ) :
    HasSum (fun f : Form => (#(slice k B f) : ℝ)) (#(triples k B) : ℝ) := by
  let S := (triples k B).image (label k)
  have he : #(triples k B) = ∑ f ∈ S, #(slice k B f) :=
    card_eq_sum_card_fiberwise (f := label k) (fun _ ht => mem_image_of_mem _ ht)
  rw [he,Nat.cast_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro f hf
  have h : slice k B f = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht,he'⟩ := mem_filter.mp ht
    exact hf (mem_image.mpr ⟨t,ht,he'⟩)
  simp [h]

end DihedralPoints
