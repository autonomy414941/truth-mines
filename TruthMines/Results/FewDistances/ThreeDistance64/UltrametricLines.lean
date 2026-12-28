module

public import TruthMines.Results.FewDistances.ThreeDistance64.Noncollinear
public import Mathlib.Data.Finset.Card

/-! # Reanchoring lines in a finite ultrametric configuration -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ultrametric inequality restricted to a finite set of marks. -/
def UltrametricMarks (S : Finset E) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ‖a-c‖ ≤ max ‖a-b‖ ‖b-c‖

/-- A line containing two distinct marks can be oriented by their
difference without changing any of its points. -/
theorem reanchor_common_line {o v a b x : E} (hab : b ≠ a)
    (ha : ∃ r : ℝ, a = o+r • v) (hb : ∃ r : ℝ, b = o+r • v)
    (hx : ∃ r : ℝ, x = o+r • v) : ∃ t : ℝ, x = a+t • (b-a) := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  obtain ⟨u,hu⟩ := hx
  have hden : s-r ≠ 0 := sub_ne_zero.mpr (fun he => hab (by rw [hr,hs,he]))
  have hb' : b-a = (s-r) • v := by rw [hs,hr]; module
  have hx' : x-a = (u-r) • v := by rw [hu,hr]; module
  refine ⟨(u-r)/(s-r),?_⟩
  calc
    x = a+(x-a) := by abel
    _ = _ := by rw [hx',hb',smul_smul,div_mul_cancel₀ _ hden]

/-- At most two marks of an ultrametric configuration can lie on one line. -/
theorem card_le_two_of_ultrametric_line {S : Finset E} (hU : UltrametricMarks S)
    {o v : E} (hl : ∀ x ∈ S, ∃ t : ℝ, x=o+t • v) : S.card ≤ 2 := by
  by_contra! hS
  obtain ⟨a,ha,b,hb,x,hx,hab,hax,hbx⟩ := Finset.two_lt_card.mp hS
  obtain ⟨t,ht⟩ := reanchor_common_line hab.symm (hl a ha) (hl b hb) (hl x hx)
  have hu₀ := hU a ha x hx b hb
  have hu₁ := hU x hx b hb a ha
  have hu₂ := hU x hx a ha b hb
  rw [norm_sub_rev a b,norm_sub_rev a x] at hu₀
  rw [norm_sub_rev a b] at hu₂
  exact (not_collinear_of_ultrametric hab.symm hax.symm hbx.symm hu₀ hu₁ hu₂ t) ht

omit [NormedSpace ℝ E] in
theorem UltrametricMarks.restrict {S T : Finset E} (h : UltrametricMarks S) (hsub : T ⊆ S) :
    UltrametricMarks T :=
  fun x hx y hy z hz => h x (hsub hx) y (hsub hy) z (hsub hz)

end TruthMines.FewDistances.ThreeDistance64
