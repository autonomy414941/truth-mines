module

public import TruthMines.Results.SquarefreeBoxes.Evaluation

/-! # Divisibility for polynomials of bounded degree in an ultraproduct -/

@[expose] public section

open Polynomial Filter Finset SquarefreeBoxes TruthMines.Core.NumberTheory.Vojta.Geometry
noncomputable section
namespace UniformSquarefree

variable {κ : Type} {u : Ultrafilter κ}

abbrev atIndex (i : κ) : (κ → ℚ) →+* ℚ := Pi.evalRingHom _ i

lemma transfer_zero {p : Polynomial (κ → ℚ)} (hp : p.map (up u) = 0) :
    ∀ᶠ i in u, p.map (atIndex i) = 0 := by
  have he (j : ℕ) : ∀ᶠ i in u, p.coeff j i = 0 := by
    have hh := congrArg (fun q : Polynomial (Limit u) => q.coeff j) hp
    simp only [coeff_map,coeff_zero] at hh
    exact Ultrafield.mk_eq_zero.mp hh
  filter_upwards [(eventually_all_finset p.support).mpr (fun j _ => he j)] with i hi
  ext j
  rw [coeff_map,coeff_zero]
  by_cases h : j ∈ p.support
  · exact hi j h
  · rw [notMem_support_iff.mp h,map_zero]

lemma transfer_dvd {p q : Polynomial (κ → ℚ)} (h : p.map (up u) ∣ q.map (up u)) :
    ∀ᶠ i in u, p.map (atIndex i) ∣ q.map (atIndex i) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s,rfl⟩ := Polynomial.map_surjective (up u) Ultrafield.mk_surjective r
  have hp : (q - p * s).map (up u) = 0 := by rw [Polynomial.map_sub,Polynomial.map_mul,hr,sub_self]
  filter_upwards [transfer_zero hp] with i hi
  rw [Polynomial.map_sub,Polynomial.map_mul,sub_eq_zero] at hi
  exact ⟨_,hi⟩

def sequence (d : ℕ) (f : κ → ℤ[X]) : Polynomial (κ → ℚ) :=
  ∑ j ∈ range (d+1), C (fun i => ((f i).coeff j : ℚ)) * X ^ j

lemma at_sequence {d : ℕ} {f : κ → ℤ[X]} (i : κ) (hi : (f i).natDegree ≤ d) :
    (sequence d f).map (atIndex i) = (f i).map (Int.castRingHom ℚ) := by
  unfold sequence
  rw [Polynomial.map_sum]
  have hs : ∑ j ∈ range (d+1), C ((f i).coeff j) * X^j = f i :=
    as_sum_range_C_mul_X_pow' (f i) (Nat.lt_succ_iff.mpr hi) |>.symm
  conv => rhs; rw [← hs, Polynomial.map_sum]
  simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  rfl

end UniformSquarefree
