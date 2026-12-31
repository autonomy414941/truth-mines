module

public import TruthMines.Results.ThreeOrbits.Counting

/-!
# Counterexamples to Granville's three-orbit finiteness prediction

For every genus g ≥ 2 an explicit hyperelliptic curve has infinitely
many positive squarefree twists with at least three automorphism classes
of nontrivial rational points. This disproves Conjecture 2(ii) of
Granville's preprint on rational and integral points on quadratic twists.
The exponent in the lower bound is 1/(2g+1) for g ≡ 1 mod 3 and
1/(2g) in the two other residue classes.
-/

@[expose] public section

open Polynomial Finset TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical

noncomputable section

namespace ThreeOrbits

open Real Filter
open RationalTwists (binaryDegree rational_twists twists)
open scoped Topology

lemma order_ge {g : ℕ} (hg : 2 ≤ g) : 4 ≤ order g := by
  unfold order; split <;> omega

theorem lower_bound {g : ℕ} (hg : 2 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(1/(order g : ℝ)) ≤ (#(labels (curve g) D) : ℝ) := by
  have hn := parameter_degree hg
  have ho := order_ge hg
  obtain ⟨κ,hκ,ht⟩ := rational_twists (parameter_simple hg) (by omega)
  have he : 2/(binaryDegree (parameter g) : ℝ) = 1/(order g : ℝ) := by
    rw [binaryDegree,hn,show (2*order g)%2 = 0 by omega,add_zero]
    push_cast
    ring
  simp only [he] at ht
  obtain ⟨C,hC⟩ := compare_labels hg
  have hb := (tendsto_rpow_atTop (show 0 < 1/(order g : ℝ) by positivity)).const_mul_atTop
    (by linarith : 0 < κ/4)
  refine ⟨κ/4,by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (show κ/2 < κ by linarith)),
    hb.eventually (eventually_ge_atTop (C:ℝ)),eventually_gt_atTop (0:ℝ)] with D h h' hd
  have hu : (#(twists (parameter g) D) : ℝ) ≤ #(labels (curve g) D) + (C:ℝ) := by
    exact_mod_cast hC D
  have hl := (lt_div_iff₀ (by positivity : 0 < D^(1/(order g:ℝ)))).mp h
  linarith

/-- The models cover every genus at least two. The separation test
even allows projective symmetries over the algebraic closure. -/
theorem three_orbits (g : ℕ) (hg : 2 ≤ g) :
    ((curve g).map (algebraMap ℤ ℚ)).Separable ∧
    ((curve g).natDegree = 2*g+1 ∨ (curve g).natDegree = 2*g+2) ∧
    {d : ℤ | 0 < d ∧ Squarefree d ∧ three (curve g) d}.Infinite ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(1/(order g : ℝ)) ≤ (#(labels (curve g) D) : ℝ) := by
  refine ⟨curve_simple hg,by rw [curve_degree hg]; split <;> simp,?_,lower_bound hg⟩
  intro hf
  obtain ⟨c,hc,h⟩ := lower_bound hg
  have ho := order_ge hg
  have ht := (tendsto_rpow_atTop (show 0 < 1/(order g : ℝ) by positivity)).const_mul_atTop hc
  obtain ⟨D,h₁,h₂⟩ := (h.and (ht.eventually (eventually_gt_atTop (#hf.toFinset:ℝ)))).exists
  have hle : labels (curve g) D ⊆ hf.toFinset := by
    intro d hd
    obtain ⟨hp,_,hs,hr⟩ := mem_labels.mp hd
    exact hf.mem_toFinset.mpr ⟨hp,hs,hr⟩
  exact (not_lt_of_ge (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hle))) (h₂.trans_le h₁)

end ThreeOrbits
