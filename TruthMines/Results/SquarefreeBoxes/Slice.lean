module

public import TruthMines.Results.SquarefreeBoxes.Weighted

/-!
# A single coordinate, without making a change of variables

When the content has a repeated prime the entire fibre will contribute
zero to the count of squarefree values. On every other fibre outside
one fixed hypersurface, the first moment is uniform in the base.
-/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {τ : Type} [Fintype τ]

def slice (t : τ → ℕ) (N : ℕ) : Finset (Option τ → ℕ) :=
  (range N).image (liftTuple t)

lemma slice_sub {t : τ → ℕ} {N : ℕ} (ht : t ∈ cube τ N) : slice t N ⊆ cube (Option τ) N := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_cube]
  rintro (_|j)
  · exact mem_range.mp hi
  · exact mem_cube.mp ht j

lemma slice_actual (F : MvPolynomial (Option τ) ℤ) (t : τ → ℕ) (N m : ℕ) :
    (#(onSet F (slice t N) m) : ℝ) =
      TruthMines.Core.NumberTheory.PowerFree.actual (fibre (optionEquivLeft ℤ τ F) t) 2 N m := by
  have hi : Function.Injective (liftTuple t) := fun _ _ h => congrFun h none
  rw [onSet, slice, filter_image, card_image_of_injective _ hi, ← sum_boole]
  unfold TruthMines.Core.NumberTheory.PowerFree.actual
  refine sum_congr rfl fun n _ => ?_
  simp only [output_fibre, TruthMines.Core.NumberTheory.PowerFree.hit, TruthMines.Core.NumberTheory.PowerFree.value, Int.natAbs_ne_zero,
    ← Int.natCast_dvd, Nat.cast_pow]

lemma slice_tail {t : τ → ℕ} {N : ℕ} {F : MvPolynomial (Option τ) ℤ} {C ε : ℝ}
    (hn : 0 < N)
    (h : ∀ Z : ℝ, 0 < Z → Z ≤ N → ∀ u : Finset ℕ,
      (∀ i ∈ u, i < N ∧ Large (fibre (optionEquivLeft ℤ τ F) t) Z i) →
      Z * #u ≤ C * (N : ℝ)^(1+ε)) :
    SetTail F (slice t N) N 1 C ε := by
  intro Z hZ hZN u hu
  let j := fun x : Option τ → ℕ => x none
  have hl (x) (hx : x ∈ u) : j x < N ∧ liftTuple t (j x) = x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu x hx).1
    exact ⟨mem_range.mp hi,rfl⟩
  have hi : Set.InjOn j u := fun x hx y hy he =>
    (hl x hx).2.symm.trans ((congrArg (liftTuple t) he).trans (hl y hy).2)
  have hpow : (N : ℝ)^(1+ε) = (N : ℝ) * (N : ℝ)^ε := by
    rw [rpow_add (by positivity : (0 : ℝ) < N), rpow_one]
  rw [pow_one, mul_assoc, ← hpow, ← card_image_of_injOn hi]
  apply h Z hZ hZN
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine ⟨(hl x hx).1,?_⟩
  unfold Large
  rw [← output_fibre, (hl x hx).2]
  exact (hu x hx).2

omit [Fintype τ] in
lemma axis_certificate {F : MvPolynomial (Option τ) ℤ}
    (hF : Squarefree (map (Int.castRingHom ℚ) F)) :
    Certificate (optionEquivLeft ℤ τ F) := by
  apply certificate_integral
  have he : (optionEquivLeft ℤ τ F).map (map (Int.castRingHom ℚ)) =
      optionEquivLeft ℚ τ (map (Int.castRingHom ℚ) F) := by
    clear hF
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.map_mul, hp]
      cases i <;> simp
  rw [he]
  exact transport_squarefree (optionEquivLeft ℚ τ).toMulEquiv hF

theorem axis_moment {F : MvPolynomial (Option τ) ℤ}
    (hF : Squarefree (map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : MvPolynomial τ ℚ) (A : ℝ), q ≠ 0 ∧ 0 < A ∧
    ∀ N : ℕ, 0 < N → ∀ t ∈ cube τ N, aeval (point t) q ≠ 0 →
    let f := fibre (optionEquivLeft ℤ τ F) t
    Squarefree f.content → ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
      ∑ m ∈ s, min (m : ℝ) (N : ℝ) * TruthMines.Core.NumberTheory.PowerFree.actual f 2 N m ≤
        A * (N : ℝ)^(1+ε) := by
  let p := optionEquivLeft ℤ τ F
  have he' := half_pos (half_pos he)
  obtain ⟨G,hG,hg⟩ := certificate_resultant (axis_certificate hF)
  obtain ⟨q,K,H₀,hq,hK,h⟩ := reduced_tail hG hg p.natDegree he'
  have hc : 0 < K + 1 + |H₀| := by positivity
  obtain ⟨B,hB,hb⟩ := weighted_restriction F 1 hc he
  refine ⟨q,B,hq,hB,?_⟩
  intro N hn t ht hqt f hf s hs
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hred : Reduction f p.natDegree := reduce_primitive hf Polynomial.natDegree_map_le
  have ht' : SetTail F (slice t N) N 1 (K + 1 + |H₀|) (ε/2/2) :=
    slice_tail hn (interval_tail hK he' hn fun hh =>
      h N hN hh t (fun i => Nat.cast_le.mpr (mem_cube.mp ht i).le) hqt hred)
  simpa only [slice_actual, pow_one, mul_assoc, rpow_add (by positivity : (0 : ℝ) < N),
    rpow_one]
    using hb N hn (slice t N) (slice_sub ht) ht' s hs

end SquarefreeBoxes
