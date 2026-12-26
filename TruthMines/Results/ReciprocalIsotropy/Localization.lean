module

public import TruthMines.Results.ReciprocalIsotropy.Variation
public import TruthMines.Results.ReciprocalIsotropy.Bracket
public import TruthMines.Results.ReciprocalIsotropy.CyclicSum

/-!
# Fourth moments live on two-dimensional spans

The contraction for an independent triple lies in its span by the
independent-quadruple theorem and is orthogonal to that span by variation.
To pass from this vector identity to individual entries, weight the
moments by a three-dimensional alternating bracket. Expansion of the
fourth vector and cyclic summation then give a zero sum of squares.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Submodule Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable (A : Arrangement ι E) (n : ℕ)

omit [BorelSpace E] in
lemma fourth_rotate (i j k l : ι) : A.fourth n i j k l = A.fourth n j k i l := by
  rw [A.fourth_swap n i j, A.fourth_flip n j i k]

omit [BorelSpace E] in
lemma contraction_rotate (i j k : ι) :
    A.contraction n i j k = A.contraction n j k i := by
  unfold contraction
  simp_rw [A.fourth_rotate n i j k]

variable [Nonempty ι] {i j k l : ι}

lemma contraction_triple (h : A.Triple i j k) : A.contraction n i j k = 0 := by
  have hm : A.contraction n i j k ∈ A.space i j k := by
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : A.v l ∈ A.space i j k
    · exact Submodule.smul_mem _ _ hl
    · rw [A.fourth_independent n h hl, mul_zero, zero_smul]
      exact zero_mem _
  have hi : ⟪A.v i, A.contraction n i j k⟫ = 0 := by
    rw [A.contraction_rotate, A.contraction_off n h.rotate.ne]
  have hj : ⟪A.v j, A.contraction n i j k⟫ = 0 := by
    rw [← A.contraction_rotate n k i j, A.contraction_off n h.rotate.rotate.ne]
  have hk := A.contraction_off n h.ne k
  obtain ⟨a, b, c, he⟩ := mem_span_triple.mp hm
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  calc
    _ = ⟪a • A.v i + b • A.v j + c • A.v k, A.contraction n i j k⟫ := by rw [he]
    _ = 0 := by simp [inner_add_left, real_inner_smul_left, hi, hj, hk]

variable (u v w : E)

omit [Nonempty ι] in
private lemma minor_relation (hm : A.v l ∈ A.space i j k) :
    A.minor u v w i j k * A.fourth n i j k l =
      A.minor u v w l j k * A.fourth n l j k l +
      A.minor u v w l k i * A.fourth n l k i l +
      A.minor u v w l i j * A.fourth n l i j l := by
  let F a b c x := A.eta a x * A.eta b x * (A.eta c x * A.eta l x) * A.height x ^ n
  let G a b c x := A.minor u v w a b c * F a b c x
  have hi (a b c : ι) : Integrable (G a b c) γ :=
    (A.fourth_integrable n a b c l).const_mul _
  have he : (∫ x, G i j k x ∂γ) = ∫ x, G l j k x + G l k i x + G l i j x ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [A.ae_regular] with x hx
    have H := congrArg (fun y : E => ⟪y, x⟫) (bracket_expansion u v w hm)
    simp only [inner_add_left, real_inner_smul_left] at H
    have hn := norm_ne_zero_iff.mpr (A.field_ne hx)
    simp only [G, F, eta, minor]
    field_simp [hx i, hx j, hx k, hx l]
    linear_combination A.height x ^ n * H
  have hi' : Integrable (fun x => G l j k x + G l k i x) γ := (hi l j k).add (hi l k i)
  rw [integral_add hi' (hi l i j), integral_add (hi l j k) (hi l k i)] at he
  simpa only [G, F, integral_const_mul, fourth] using he

private lemma minor_orthogonal (h : A.minor u v w l j k ≠ 0) :
    (∑ i, A.w i * (A.minor u v w i j k * A.fourth n i j k l)) = 0 := by
  have ht := A.triple_of_minor u v w h
  have H := congrArg (fun x => bracket u v w x (A.v j) (A.v k))
    (A.contraction_triple n ht)
  dsimp only [contraction] at H
  rw [bracket_sum, show bracket u v w 0 (A.v j) (A.v k) = 0 by simp [bracket]] at H
  refine Eq.trans (sum_congr rfl fun i _ => ?_) H
  change _ = A.w i * A.fourth n l j k i * A.minor u v w i j k
  rw [A.fourth_rotate n l j k, A.fourth_end n j k l i, ← A.fourth_rotate n i j k]
  ring

/-- A fourth moment vanishes as soon as the first three normals are
independent, including when the fourth projection repeats or lies inside
the span of the other three. -/
theorem fourth_triple (h : A.Triple i j k) (l : ι) : A.fourth n i j k l = 0 := by
  obtain ⟨u, v, w, hd⟩ := h.exists_minor
  let D a b c := A.minor u v w a b c * A.fourth n a b c l
  have H : ∀ a b c, D a b c = 0 := by
    refine cyclic_vanishing A.pos l D ?_ ?_ ?_
    · intro a b c
      exact congrArg₂ (· * ·) (A.minor_rotate u v w a b c) (A.fourth_rotate n a b c l)
    · intro a b c hne
      have ht := A.triple_of_minor u v w (left_ne_zero_of_mul hne)
      have hm : A.v l ∈ A.space a b c := by
        by_contra hl
        exact right_ne_zero_of_mul hne (A.fourth_independent n ht hl)
      exact A.minor_relation n u v w hm
    · intro b c hne
      exact A.minor_orthogonal n u v w (left_ne_zero_of_mul hne)
  exact (mul_eq_zero.mp (H i j k)).resolve_left hd

end TruthMines.ReciprocalIsotropy.Arrangement
