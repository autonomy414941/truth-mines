module

public import TruthMines.Results.ReciprocalIsotropy.Localization
public import TruthMines.Results.ReciprocalIsotropy.Dual

/-!
# The fourth moment of two off-diagonal products

For two distinct pairs of indices the fourth moment is supported on
a common flat. Within the flat, the partial fraction identity expresses
it in terms of just two vector contractions. Only shared indices of
the two pairs can contribute.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Submodule Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable (A : Arrangement ι E) (n : ℕ) {B : Finset ι} {i j k l : ι}

omit [BorelSpace E] in
lemma fourth_pairs (i j k l : ι) : A.fourth n k l i j = A.fourth n i j k l := by
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

variable [Nonempty ι]

theorem fourth_outside (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (hk : k ∉ B ∨ l ∉ B) : A.fourth n k l i j = 0 := by
  rw [A.fourth_pairs]
  rcases hk with hk | hl
  · exact A.fourth_triple n (A.outside hB hi hj hij hk) _
  · rw [A.fourth_end]
    exact A.fourth_triple n (A.outside hB hi hj hij hl) _

lemma contraction_flat (hB : B ∈ A.flats) (hk : k ∈ B) (hl : l ∈ B) (h : k ≠ l) (i : ι) :
    A.contraction n k l i = ∑ r ∈ B, (A.w r * A.fourth n k l i r) • A.v r := by
  unfold contraction
  apply (sum_subset (subset_univ B) ?_).symm
  intro r _ hr
  rw [A.fourth_end, A.fourth_triple n (A.outside hB hk hl h hr), mul_zero, zero_smul]

private lemma contraction_mem (h : k ≠ l) (i : ι) : A.contraction n k l i ∈ A.plane k l := by
  rw [A.contraction_flat n (A.flat_mem h) (A.flat_left _ _) (A.flat_right _ _) h]
  exact Submodule.sum_mem _ fun _ hr => Submodule.smul_mem _ _ (A.mem_flat.mp hr)

theorem contraction_pair [DecidableEq ι] (h : k ≠ l) (i : ι) :
    A.contraction n k l i =
      (if k = i then (A.alpha n / A.w k) • A.dual k l else 0) +
      (if l = i then (A.alpha n / A.w l) • A.dual l k else 0) := by
  rw [A.expand_dual h (A.contraction_mem n h i)]
  congr 1
  · by_cases he : k = i
    · subst i
      rw [← A.contraction_rotate n k k l, A.contraction_diag n h]
      simp
    · have ho : ⟪A.v l,A.contraction n k l i⟫ = 0 := by
        rw [← A.contraction_rotate n i k l, A.contraction_off n (Ne.symm he)]
      simp [ho, he]
  · by_cases he : l = i
    · subst i
      rw [A.contraction_rotate n k l l, A.contraction_diag n h.symm]
      simp
    · have ho : ⟪A.v k,A.contraction n k l i⟫ = 0 := by
        rw [A.contraction_rotate n k l i, A.contraction_off n he]
      simp [ho, he]

omit [Nonempty ι] in
private lemma integrate_part (B : Finset ι) (k l i : ι) (u : E) :
    let f := fun x => (A.eta k x * A.eta l x) *
      (A.eta i x * ⟪A.part B x, u⟫) * A.height x ^ n
    Integrable f γ ∧ (∫ x, f x ∂γ) =
      ⟪∑ r ∈ B, (A.w r * A.fourth n k l i r) • A.v r, u⟫ := by
  let g := fun r x => (A.w r * ⟪A.v r,u⟫) *
    (A.eta k x * A.eta l x * (A.eta i x * A.eta r x) * A.height x ^ n)
  have hg (r : ι) (_ : r ∈ B) : Integrable (g r) γ :=
    (A.fourth_integrable n k l i r).const_mul _
  have he (x : E) : (A.eta k x * A.eta l x) *
      (A.eta i x * ⟪A.part B x, u⟫) * A.height x ^ n = ∑ r ∈ B, g r x := by
    simp only [part, sum_inner, real_inner_smul_left, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by unfold g; ring
  dsimp only
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hg, ?_⟩
  rw [integral_finsetSum _ hg, sum_inner]
  refine sum_congr rfl fun r _ => ?_
  unfold g fourth
  rw [integral_const_mul, real_inner_smul_left]
  ring

/-- All off-diagonal fourth moments within a flat. Together with
`fourth_outside` and `contraction_pair` this specifies the whole matrix. -/
theorem fourth_flat (hB : B ∈ A.flats) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (hk : k ∈ B) (hl : l ∈ B) (hkl : k ≠ l) :
    A.weight B * A.fourth n k l i j =
      ⟪A.contraction n k l i, A.dual i j⟫ + ⟪A.contraction n k l j, A.dual j i⟫ := by
  obtain ⟨hi', he⟩ := A.integrate_part n B k l i (A.dual i j)
  obtain ⟨hj', he'⟩ := A.integrate_part n B k l j (A.dual j i)
  rw [A.contraction_flat n hB hk hl hkl, A.contraction_flat n hB hk hl hkl,
    ← he, ← he', ← integral_add hi' hj', fourth, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [A.ae_regular] with x hx
  linear_combination A.eta k x * A.eta l x * A.height x ^ n * A.partial_fraction hB hi hj hij hx

end TruthMines.ReciprocalIsotropy.Arrangement
