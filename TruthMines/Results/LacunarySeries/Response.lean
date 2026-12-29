module

public import TruthMines.Results.LacunarySeries.Substitution

/-!
# Taylor coefficients at moving directions

A multiset records labels with multiplicity. The constant term and the
directions of the labels present in the multiset suffice to recover its
coefficient. The vanishing test for an extra label is linear even when
that label has appeared before.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open MvPolynomial
open scoped Classical

variable {ι R L : Type} [Fintype ι] [CommRing R] [Field L] [CharZero L]
  {φ : R →+* L} {y : ι → L} {v : ℝ → ι → L} {p : MvPolynomial ι R}
  {B : Multiset ℝ} {E : Set ℝ}

omit [Fintype ι] [CharZero L] in
theorem choose_directions (y : ι → L) (v : ℝ → ι → L) (B : Multiset ℝ) :
    ∃ Y, Directions y v B Y := by
  refine ⟨fun i => C (y i) + ∑ r ∈ B.toFinset, C (v r i) * X r, ?_, ?_⟩
  · intro i
    simp
  · intro r hr i
    simp only [map_add, pderiv_C, map_sum, pderiv_mul, zero_mul, zero_add]
    rw [Finset.sum_eq_single_of_mem r (Multiset.mem_toFinset.mpr hr)]
    · simp
    · intro a _ ha
      rw [pderiv_X_of_ne ha, mul_zero]

/-- Taylor coefficient in the directions specified by a multiset of labels. -/
def response (φ : R →+* L) (y : ι → L) (v : ℝ → ι → L) (p : MvPolynomial ι R)
    (B : Multiset ℝ) : L :=
  (substLabels φ (choose_directions y v B).choose p).coeff B.toFinsupp

theorem Directions.response_eq {Y : ι → MvPolynomial ℝ L} (h : Directions y v B Y)
    (φ : R →+* L) (p : MvPolynomial ι R) :
    response φ y v p B = (substLabels φ Y p).coeff B.toFinsupp :=
  (choose_directions y v B).choose_spec.congr_any h φ p

theorem response_zero (φ : R →+* L) (y : ι → L) (v : ℝ → ι → L) (p : MvPolynomial ι R) :
    response φ y v p 0 = eval₂Hom φ y p := by
  obtain ⟨Y,hY⟩ := choose_directions y v 0
  rw [hY.response_eq, Multiset.toFinsupp_zero, hY.zero]

theorem response_cons (φ : R →+* L) (y : ι → L) (v : ℝ → ι → L) (p : MvPolynomial ι R)
    (r : ℝ) (B : Multiset ℝ) :
    response φ y v p (r ::ₘ B) = 0 ↔
      ∑ i, v r i * response φ y v (pderiv i p) B = 0 := by
  obtain ⟨Y,hY⟩ := choose_directions y v (r ::ₘ B)
  have hB := hY.subset (D := B) (fun _ hx => Multiset.mem_cons_of_mem hx)
  have hn : (B.count r + 1 : L) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (B.count r)
  rw [hY.response_eq, ← mul_left_inj' hn, zero_mul, hY.peel_count]
  simp_rw [hB.response_eq]

theorem response_singleton (φ : R →+* L) (y : ι → L) (v : ℝ → ι → L) (p : MvPolynomial ι R)
    (r : ℝ) :
    response φ y v p {r} = 0 ↔ ∑ i, v r i * eval₂Hom φ y (pderiv i p) = 0 := by
  simpa [response_zero] using response_cons φ y v p r 0

/-- If the entire directional derivative vanishes, every coefficient
involving the corresponding label vanishes. -/
theorem response_of_kernel {r : ℝ} (hr : r ∈ B)
    (h : ∀ m, ∑ i, v r i * φ ((pderiv i p).coeff m) = 0) :
    response φ y v p B = 0 := by
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hr
  apply (response_cons _ _ _ _ _ _).mpr
  obtain ⟨Y,hY⟩ := choose_directions y v B
  have he : ∑ i, C (v r i) * MvPolynomial.map φ (pderiv i p) = 0 := by
    ext m
    simpa [coeff_sum, coeff_C_mul, coeff_map] using h m
  have hs : (eval₂Hom C Y).comp (MvPolynomial.map φ) = substLabels φ Y := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  have he' := congrArg (eval₂Hom C Y) he
  rw [map_sum, map_zero] at he'
  have hs' (q : MvPolynomial ι R) : eval₂Hom C Y (MvPolynomial.map φ q) = substLabels φ Y q :=
    DFunLike.congr_fun hs q
  simp only [map_mul, eval₂Hom_C, hs'] at he'
  simpa [coeff_sum, coeff_C_mul, hY.response_eq] using
    congrArg (fun q : MvPolynomial ℝ L => q.coeff B.toFinsupp) he'

end TruthMines.LacunarySeries
