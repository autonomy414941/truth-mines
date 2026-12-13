import TruthMines.SquarefulTriples.Variation

/-!
# An absolutely convergent sum of conic coefficients

The label of the Pythagorean triple `(9,16,25)` already contributes
positive mass.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace SquarefulTriples

lemma triples_one : triples 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨⟨⟨h₁,h₂,he,_⟩,_⟩,hh⟩ := mem_triples.mp ht
  have hc : t.2.2 ≤ 1 := by exact_mod_cast hh
  omega

lemma moments {σ : ℝ} (hσ : 0 ≤ σ) (hs : σ < 1/2) :
    Summable fun f : Form => (f.weight : ℝ)^σ * f.coefficient := by
  obtain ⟨_,_,h⟩ := variation hσ (show 0 < (1/2-σ)/288 by linarith) (by linarith)
  refine (h 1 le_rfl).1.congr ?_
  intro f
  simp [error,Form.fiber,triples_one,abs_of_nonneg f.coefficient_nonneg]

lemma summable_coefficient : Summable Form.coefficient := by
  simpa using moments (le_refl 0) (by norm_num)

def constant : ℝ := ∑' f : Form, f.coefficient

lemma square_squareful (n : ℕ) : Squareful (n^2) := by
  intro p hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _

lemma pythagorean : Good (9,16,25) :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,square_squareful 3,
    square_squareful 4,square_squareful 5⟩

theorem constant_pos : 0 < constant := by
  let t : RawTriple := (9,16,25)
  have he : t ∈ (key t).fiber ((3 : ℝ)^4) :=
    Form.mem_fiber.mpr ⟨pythagorean,by norm_num [t],rfl⟩
  exact lt_of_lt_of_le (Form.coefficient_pos (by norm_num : (0 : ℝ) < 3) he)
    (summable_coefficient.le_tsum (key t) fun f _ => f.coefficient_nonneg)

lemma fiber_card (B : ℝ) :
    HasSum (fun f : Form => (#(f.fiber B) : ℝ)) (#(triples B) : ℝ) := by
  let S := (triples B).image key
  have he : #(triples B) = ∑ f ∈ S, #(f.fiber B) :=
    card_eq_sum_card_fiberwise (f := key) (fun _ ht => mem_image_of_mem key ht)
  rw [he,Nat.cast_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro f hf
  have h : f.fiber B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht,he'⟩ := mem_filter.mp ht
    exact hf (mem_image.mpr ⟨t,ht,he'⟩)
  simp [h]

end SquarefulTriples
