module

public import TruthMines.Results.PadicDynamics.Elimination
import TruthMines.Results.PadicDynamics.Extraction
import TruthMines.Results.PadicDynamics.Support

/-!
# An obstruction to approximation at two places

A nonzero target in a finite table of shifted blocks cannot be
exponentially approximated to every precision at one place by terms
all exponentially smaller than the target at a second place. Both
the shifts and the sizes of the gaps may depend on the precision.
-/

public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.PadicDynamics

open Core Core.NumberTheory Arith Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.Analysis
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling] [Fintype A]
  {x b : A → ℕ → K} {y : ℕ → K} {v w : Place K}

private theorem free_case (hm : ∀ a, Moderate (x a)) (hx : Free x)
    (hy : ∀ᶠ n in along, y n ≠ 0) (hb : ∀ a, b a ∈ coeff K)
    (he : atScale (∑ a, x a * b a) = atScale y) (h : Approaches v w x y) : False := by
  have hx' : ∃ a, atScale (x a) ≠ 0 := by
    by_contra! hz
    simp only [map_sum,map_mul,hz,zero_mul,Finset.sum_const_zero] at he
    have hh := atScale_eq.mp (he.symm.trans (map_zero _).symm)
    obtain ⟨_,hne,heq⟩ := (hy.and hh).exists
    exact hne heq
  have hg (a : A) : ExpGap w.abv along (x a * b a) y := by
    obtain ⟨R,hR⟩ := match_gap (hb a) v w (x a) y
    obtain ⟨W,hW,ha⟩ := Free.accuracy hx hm hx' v R
    obtain ⟨c,hc,ht,hg⟩ := h W hW
    refine hR _ (hc a) (ha (fun i => b i - c i)
      (fun i => (coeff K).sub_mem (hb i) (hc i)) (ht.congr ?_) a) (hg a)
    apply atScale_eq.mp
    simp only [mul_sub,Finset.sum_sub_distrib,map_sub,he]
  exact ExpGap.not_self along_le hy ((ExpGap.sum (s := Finset.univ) along_le
    (fun a _ => hg a)).congr (atScale_eq.mp he) .rfl)

theorem no_gap {A : Type} [Fintype A] {x b : A → ℕ → K} {y : ℕ → K}
    (hm : ∀ a, Moderate (x a)) (hy : ∀ᶠ n in along, y n ≠ 0)
    (hb : ∀ a, b a ∈ coeff K) (he : atScale (∑ a, x a * b a) = atScale y) :
    ¬ Approaches v w x y := by
  intro h
  by_cases hx : Free x
  · exact free_case hm hx hy hb he h
  unfold Free FreeOn at hx
  push Not at hx
  obtain ⟨p,hp,hz,hp'⟩ := hx
  obtain ⟨j,hj,hmax⟩ := pivot w x hp'
  have hy' : ∀ᶠ n in along, (y * p j) n ≠ 0 := by
    filter_upwards [hy,ne_along hj] with n hn hn'
    exact mul_ne_zero hn hn'
  have he' : atScale (∑ i : {i // i ≠ j}, x i * reduce p j b i) = atScale (y * p j) := by
    rw [reduced_sum hz j b,map_mul,he,map_mul]
  exact no_gap (x := fun i : {i // i ≠ j} => x i) (fun i => hm i) hy'
    (reduced_mem hp j hb) he' (h.reduce hp hz j hmax)
termination_by Fintype.card A
decreasing_by exact Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)

/-- The target can also be adjoined to the block family. -/
theorem no_approximation (hm : ∀ a, Moderate (x a)) (hmy : Moderate y)
    (hy : ∀ᶠ n in along, y n ≠ 0) : ¬ Approaches v w x y := by
  intro h
  let z : Option A → ℕ → K := fun a => Option.elim a y x
  let b : Option A → ℕ → K := fun a => Option.elim a 1 (fun _ => 0)
  have hz : ∀ a, Moderate (z a) := by
    rintro (_|a)
    · exact hmy
    · exact hm a
  have hb : ∀ a, b a ∈ coeff K := by
    rintro (_|a)
    · exact coeff_mem (shifts K).one_mem
    · exact (coeff K).zero_mem
  apply no_gap (v := v) (w := w) hz hy hb
  · simp [Fintype.sum_option,z,b]
  intro W hW
  obtain ⟨c,hc,ht,hg⟩ := h W hW
  refine ⟨fun a => Option.elim a 0 c, ?_, ?_, ?_⟩
  · rintro (_|a)
    · exact (coeff K).zero_mem
    · exact hc a
  · simpa only [Fintype.sum_option,Option.elim_none,Option.elim_some,mul_zero,zero_add,z] using ht
  · rintro (_|a)
    · simp [z]; exact .zero
    · exact hg a

end TruthMines.PadicDynamics
