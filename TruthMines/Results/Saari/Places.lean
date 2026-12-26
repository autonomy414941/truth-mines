module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Analysis.Real.Cardinality

/-!
# Detecting variation by a finite place

An interval of real values cannot lie in the relative algebraic closure of
a countable field. At any outside point some valuation, trivial on the
given field, has value greater than one. This needs no continuity of that
valuation and no extension of the motion to complex time.
-/

@[expose] public section

noncomputable section

open Cardinal

namespace TruthMines.Results.Saari

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- At the chosen place the number is either zero or a unit. -/
def Flat (v : Valuation ℂ Γ) (z : ℂ) : Prop :=
  v z ≤ 1 ∧ (z ≠ 0 → v z = 1)

/-- The only valuation rings we need are subrings of the scalar field of
the original motion. -/
theorem constant_of_no_pole {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) {C : Set ℂ} (hC : C.Countable)
    (h : ∀ (V : ValuationSubring ℂ), (∀ z ∈ C, Flat V.valuation z) →
      ∀ t ∈ s, V.valuation (f t : ℂ) ≤ 1)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  let F := Subfield.closure C
  let A := integralClosure F ℂ
  have hc : #(A) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max F A).trans <|
      max_le ((Subfield.cardinalMk_closure_le_max C).trans
        (max_le (le_aleph0_iff_set_countable.mpr hC) le_rfl)) le_rfl
  have hmem : ∀ t ∈ s, (f t : ℂ) ∈ A := by
    intro t ht
    by_contra ht'
    obtain ⟨V,hV,hout⟩ :=
      Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
        (R := A.toSubring) ht'
    apply hout
    apply (V.valuation_le_one_iff _).mp
    refine h V ?_ t ht
    have hu : ∀ z ∈ F, V.valuation z ≤ 1 := fun z hz =>
      (V.valuation_le_one_iff _).mpr (hV (A.algebraMap_mem ⟨z,hz⟩))
    intro z hz
    have hz' : z ∈ F := Subfield.subset_closure hz
    refine ⟨hu z hz', fun hn => le_antisymm (hu z hz') ?_⟩
    have hi := hu z⁻¹ (F.inv_mem hz')
    rw [map_inv₀] at hi
    exact (inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hn))).mp hi
  have him : (f '' s).Countable := by
    have hc' : (A : Set ℂ).Countable := le_aleph0_iff_set_countable.mp hc
    apply (hc'.image Complex.re).mono
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,hmem t ht,Complex.ofReal_re _⟩
  exact le_antisymm
    (Cardinal.Real.Icc_countable_iff.mp (him.mono (hs.intermediate_value hb ha hf)))
    (Cardinal.Real.Icc_countable_iff.mp (him.mono (hs.intermediate_value ha hb hf)))

end TruthMines.Results.Saari
