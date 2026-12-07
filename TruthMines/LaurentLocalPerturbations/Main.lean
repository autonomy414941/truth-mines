import TruthMines.LaurentLocalPerturbations.RingSpectrum
import TruthMines.LaurentLocalPerturbations.InfiniteSpectrum

/-!
# A Counterexample to the First Equality in BEL Conjecture 7.4

Böttcher, Embree and Lindner (BEL) conjectured in their Conjecture 7.4 that, if a bounded
component `G` of `ℂ \ a(𝕋)` lies in the spectrum of the locally perturbed Laurent operator
`A = a(S) + K`, then

  `lim_n B_G(E_n) = lim_n B_G(σ(T_n(a))) = Λ(a) ∩ closure G`,

where `E_n = σ(C_n(a) + P_n K P_n)` are the spectra of the perturbed periodic sections,
`B_G(X) = (X ∩ G) ∪ ∂G`, and limits are Hausdorff limits.

For `a(z) = z + z⁻¹ / 4` and the defect `K = isolatingDefect` that isolates one site and gives it the
diagonal value `9 / 8`:

* the component `G` of `ℂ \ a(𝕋)` containing `0` is the open ellipse interior, and `G ⊆ σ(A)`;
* `B_G(E_n) → [-1, 1] ∪ {9 / 8} ∪ ∂G` and `B_G(σ(T_n(a))) → [-1, 1] ∪ ∂G`;
* `σ(T_n(a)) → [-1, 1]`, so `Λ(a) = [-1, 1]`.

The two Hausdorff limits exist and differ at the interior point `9 / 8 ∈ G`, so the first equality
of Conjecture 7.4 fails.
-/

set_option autoImplicit false

open Set Filter Topology Real

namespace TruthMines.LaurentLocalPerturbations

/-- The real segment `[-1, 1]` as a subset of `ℂ`. -/
def realSegment : Set ℂ :=
  (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1

theorem realSegment_subset_ellipseInterior : realSegment ⊆ ellipseInterior := by
  rintro _ ⟨x, hx, rfl⟩
  exact ofReal_mem_ellipseInterior hx

theorem nine_eighths_not_mem_realSegment : (9 / 8 : ℂ) ∉ realSegment := by
  rintro ⟨x, hx, hx'⟩
  have h : (x : ℂ) = 9 / 8 := hx'
  have hx98 : x = 9 / 8 := Complex.ofReal_injective (by rw [h]; norm_num)
  linarith [hx.2]

/-! ## Boundary-adjoined spectra -/

theorem boundaryAdjoined_toeplitz (j : ℕ) :
    boundaryAdjoined ellipseInterior (spectrum ℂ (toeplitzSection ellipseSymbol j)) =
      ↑(toeplitzEigenvalues j) ∪ frontier ellipseInterior := by
  rw [boundaryAdjoined, spectrum_toeplitzSection,
    Set.inter_eq_left.2 ((toeplitzEigenvalues_subset j).trans realSegment_subset_ellipseInterior)]

theorem boundaryAdjoined_ring (m : ℕ) :
    boundaryAdjoined ellipseInterior
        (spectrum ℂ (ringSection ellipseSymbol isolatingDefect (m + 4))) =
      (↑(toeplitzEigenvalues (m + 3)) ∪ {9 / 8}) ∪ frontier ellipseInterior := by
  rw [boundaryAdjoined, spectrum_ringSection, spectrum_toeplitzSection, Set.inter_eq_left.2]
  exact union_subset ((toeplitzEigenvalues_subset _).trans realSegment_subset_ellipseInterior)
    (singleton_subset_iff.2 nine_eighths_mem_ellipseInterior)

/-- Adjoining a fixed compact set `F` preserves the approximation hypotheses of
`hausdorffTendsto_of_approx`. -/
theorem approx_union {E S F : Set ℂ} (hE : IsCompact E) (hEne : E.Nonempty) (hF : IsCompact F)
    (hES : E ⊆ S) {δ : ℝ} (hδ : 0 ≤ δ) (hdense : ∀ x ∈ S, ∃ y ∈ E, dist x y ≤ δ) :
    IsCompact (E ∪ F) ∧ (E ∪ F).Nonempty ∧ E ∪ F ⊆ S ∪ F ∧
      ∀ x ∈ S ∪ F, ∃ y ∈ E ∪ F, dist x y ≤ δ := by
  refine ⟨hE.union hF, hEne.mono subset_union_left, union_subset_union_left _ hES, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨y, hy, hxy⟩ := hdense x hx
    exact ⟨y, Or.inl hy, hxy⟩
  · exact ⟨x, Or.inr hx, by rw [dist_self]; exact hδ⟩

theorem isCompact_toeplitzEigenvalues (j : ℕ) : IsCompact (↑(toeplitzEigenvalues j) : Set ℂ) :=
  (toeplitzEigenvalues j).finite_toSet.isCompact

/-- `B_G(σ(T_n(a))) → [-1, 1] ∪ ∂G`. -/
theorem hausdorffTendsto_boundaryAdjoined_toeplitz :
    HausdorffTendsto
      (fun n => boundaryAdjoined ellipseInterior (spectrum ℂ (toeplitzSection ellipseSymbol n)))
      (realSegment ∪ frontier ellipseInterior) := by
  refine hausdorffTendsto_of_approx
    (isCompact_unitInterval_complex.union isCompact_frontier_ellipseInterior)
    (unitInterval_complex_nonempty.mono subset_union_left) _ tendsto_pi_div_succ ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [boundaryAdjoined_toeplitz]
  exact approx_union (isCompact_toeplitzEigenvalues j) (toeplitzEigenvalues_nonempty hj)
    isCompact_frontier_ellipseInterior (toeplitzEigenvalues_subset j) (by positivity)
    fun x hx => exists_mem_toeplitzEigenvalues_near hj hx

/-- `B_G(E_n) → [-1, 1] ∪ {9 / 8} ∪ ∂G`. -/
theorem hausdorffTendsto_boundaryAdjoined_ring :
    HausdorffTendsto
      (fun n => boundaryAdjoined ellipseInterior
        (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n)))
      ((realSegment ∪ {9 / 8}) ∪ frontier ellipseInterior) := by
  refine hausdorffTendsto_of_approx
    ((isCompact_unitInterval_complex.union isCompact_singleton).union
      isCompact_frontier_ellipseInterior)
    ((unitInterval_complex_nonempty.mono subset_union_left).mono subset_union_left)
    (fun n : ℕ => π / (n : ℝ)) (tendsto_const_div_atTop_nhds_zero_nat π) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [boundaryAdjoined_ring]
  have hδ : π / (((m + 4 : ℕ) : ℝ)) = π / (((m + 3 : ℕ) : ℝ) + 1) := by
    push_cast; ring_nf
  refine approx_union ((isCompact_toeplitzEigenvalues _).union isCompact_singleton)
    ((toeplitzEigenvalues_nonempty (by omega)).mono subset_union_left)
    isCompact_frontier_ellipseInterior (union_subset_union_left _ (toeplitzEigenvalues_subset _))
    (by positivity) ?_
  rintro x (hx | hx)
  · obtain ⟨y, hy, hxy⟩ := exists_mem_toeplitzEigenvalues_near (j := m + 3) (by omega) hx
    exact ⟨y, Or.inl hy, by rw [hδ]; exact hxy⟩
  · exact ⟨x, Or.inr hx, by rw [dist_self]; positivity⟩

/-- The two boundary-adjoined limits differ: `9 / 8` lies in the first and not in the second. -/
theorem boundaryAdjoined_limits_ne :
    (realSegment ∪ {9 / 8}) ∪ frontier ellipseInterior ≠
      realSegment ∪ frontier ellipseInterior := by
  intro h
  have hmem : (9 / 8 : ℂ) ∈ (realSegment ∪ {9 / 8}) ∪ frontier ellipseInterior :=
    Or.inl (Or.inr rfl)
  rw [h] at hmem
  rcases hmem with hmem | hmem
  · exact nine_eighths_not_mem_realSegment hmem
  · exact not_mem_frontier_of_mem_ellipseInterior nine_eighths_mem_ellipseInterior hmem

/-! ## The counterexample -/

/-- **Counterexample to the first equality of BEL Conjecture 7.4.** For `a(z) = z + z⁻¹ / 4` and
the defect `isolatingDefect`, the component `G` of `ℂ \ a(𝕋)` containing `0` lies in the spectrum
of `A = a(S) + K`; the Toeplitz sections have limit set `Λ(a) = [-1, 1]`; and the boundary-adjoined
spectra of the perturbed periodic sections and of the Toeplitz sections converge in the Hausdorff
metric to `[-1, 1] ∪ {9 / 8} ∪ ∂G` and `[-1, 1] ∪ ∂G` respectively. In particular, no set is a
common Hausdorff limit of both sequences. -/
theorem bel74_firstEquality_counterexample :
    connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0 ⊆
        spectrum ℂ (laurentOp ellipseSymbol + defectOp isolatingDefect) ∧
      HausdorffTendsto (fun n => spectrum ℂ (toeplitzSection ellipseSymbol n)) realSegment ∧
      HausdorffTendsto
        (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
          (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n)))
        ((realSegment ∪ {9 / 8}) ∪ frontier (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)) ∧
      HausdorffTendsto
        (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
          (spectrum ℂ (toeplitzSection ellipseSymbol n)))
        (realSegment ∪ frontier (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)) ∧
      ¬ ∃ L : Set ℂ,
        HausdorffTendsto
          (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
            (spectrum ℂ (ringSection ellipseSymbol isolatingDefect n))) L ∧
        HausdorffTendsto
          (fun n => boundaryAdjoined (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0)
            (spectrum ℂ (toeplitzSection ellipseSymbol n))) L := by
  rw [connectedComponentIn_ellipse]
  refine ⟨ellipseInterior_subset_spectrum, hausdorffTendsto_spectrum_toeplitzSection,
    hausdorffTendsto_boundaryAdjoined_ring, hausdorffTendsto_boundaryAdjoined_toeplitz, ?_⟩
  rintro ⟨L, hE, hT⟩
  exact boundaryAdjoined_limits_ne
    ((hausdorffTendsto_boundaryAdjoined_ring.unique hE).trans
      (hausdorffTendsto_boundaryAdjoined_toeplitz.unique hT).symm)

end TruthMines.LaurentLocalPerturbations
