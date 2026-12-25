module

public import TruthMines.Results.BorsukEightDimensionalCover.AxisAngle
public import TruthMines.Results.BorsukEightDimensionalCover.SectorMembership

/-! # The 78 horizontal sectors of the lower layer -/

public section

namespace TruthMines.Results.BorsukEightDimensionalCover

private abbrev Direction := EuclideanSpace ℝ (Fin 7)
private abbrev Label := (Fin 7 × Bool) ⊕ EvenSign

private def orient (s : EvenSign) (x : Direction) : Direction :=
  WithLp.toLp 2 fun i => signAt s i * x i

private lemma orient_inner (s : EvenSign) (x y : Direction) :
    inner ℝ (orient s x) (orient s y) = inner ℝ x y := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (signAt s i * x i) * (signAt s i * y i) = x i * y i
  unfold signAt
  split <;> ring

private lemma orient_norm (s : EvenSign) (x : Direction) : ‖orient s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using orient_inner s x x

private def belongs (x : Direction) : Label → Prop
  | .inl (i, positive) => (∑ k ∈ Finset.univ.erase i, (x k)^2) ≤ (706/625 : ℝ)*(x i)^2 ∧
      (if positive then 0 ≤ x i else x i ≤ 0)
  | .inr s => InSignCone (fun i => orient s x i) ∧ 0 < ∑ i, orient s x i

private theorem sector_exists (x : Direction) : ∃ c, belongs x c := by
  rcases lower_membership x with ⟨i, hi⟩ | ⟨s, hs⟩
  · rcases le_total 0 (x i) with h | h
    · exact ⟨.inl (i, true), hi, h⟩
    · exact ⟨.inl (i, false), hi, h⟩
  · exact ⟨.inr s, hs⟩

/-- Fourteen signed axes and sixty-four even sign vectors suffice to partition all
horizontal directions at the tolerance required by the lower layer. -/
theorem lowerSectorColoring :
    ∃ color : EuclideanSpace ℝ (Fin 7) → Fin 78, ∀ x y, color x = color y →
      -(61 / 1000 : ℝ) * ‖x‖ * ‖y‖ ≤ inner ℝ x y := by
  classical
  have hcard : Fintype.card Label = 78 := by simp [Label, evenSign_card]
  let e := Fintype.equivFinOfCardEq hcard
  choose color hcolor using sector_exists
  refine ⟨fun x => e (color x), fun x y heq => ?_⟩
  have hxy : color x = color y := e.injective heq
  have hx := hcolor x
  have hy := hcolor y
  rw [← hxy] at hy
  cases h : color x with
  | inl l =>
    obtain ⟨i, b⟩ := l
    rw [h] at hx hy
    apply axis_angle x y i hx.1 hy.1
    cases b
    · exact mul_nonneg_of_nonpos_of_nonpos hx.2 hy.2
    · exact mul_nonneg hx.2 hy.2
  | inr s =>
    rw [h] at hx hy
    simpa only [orient_norm, orient_inner] using
      sign_angle (orient s x) (orient s y) hx.1 hy.1 hx.2 hy.2

end TruthMines.Results.BorsukEightDimensionalCover
