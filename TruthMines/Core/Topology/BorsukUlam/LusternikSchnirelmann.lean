/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TruthMines.Core.Topology.BorsukUlam.BorsukUlam
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The Lusternik–Schnirelmann Covering Theorem

Proves both the closed-cover and open-cover versions of the Lusternik–Schnirelmann theorem in
arbitrary finite dimension directly from the Borsuk–Ulam theorem (`borsuk_ulam_innerProductSpace`):

* `lusternik_schnirelmann_closed`: If `S^n` (more generally `Metric.sphere (0 : E) r` for any
  `r > 0` and `(n + 1)`-dimensional real inner product space `E`) is covered by `n + 1` closed
  subsets `A 0, …, A n`, then some `A i` contains a pair of antipodal points `{x, -x}`
  (Matoušek 2003, Theorem 2.1.1 (LS-c)).
* `lusternik_schnirelmann_open`: The same conclusion holds for any cover of `Metric.sphere (0 : E) r`
  by `n + 1` open subsets (Matoušek 2003, Theorem 2.1.1 (LS-o)).
* `lusternik_schnirelmann_closed_ambient` and `lusternik_schnirelmann_open_ambient`: Ambient
  versions for closed or open subsets of `E` covering `Metric.sphere (0 : E) r`.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem: Lectures on Topological Methods in Combinatorics
  and Geometry*, Springer Universitext (2003), Section 2.1, Theorem 2.1.1.
* L. Lusternik and L. Schnirelmann, *Méthodes topologiques dans les problèmes variationnels*,
  Hermann, Paris (1934).
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace TruthMines.Core.Topology.BorsukUlam

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lusternik–Schnirelmann Theorem (Closed Cover)** (Matoušek 2003, Theorem 2.1.1 (LS-c)).
If `Metric.sphere (0 : E) r` (`r > 0`, `Module.finrank ℝ E = n + 1`) is covered by `n + 1`
closed subsets `A 0, …, A n`, then at least one `A i` contains an antipodal pair `{x, -x}`. -/
theorem lusternik_schnirelmann_closed {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hdim : Module.finrank ℝ E = n + 1)
    {A : Fin (n + 1) → Set (Metric.sphere (0 : E) r)}
    (hclosed : ∀ i, IsClosed (A i))
    (hcov : ⋃ i, A i = Set.univ) :
    ∃ (i : Fin (n + 1)) (x : Metric.sphere (0 : E) r), x ∈ A i ∧ -x ∈ A i := by
  classical
  let d : Fin n → Metric.sphere (0 : E) r → ℝ := fun j x =>
    if (A j.castSucc).Nonempty then Metric.infDist x (A j.castSucc) else 1
  have hd_cont : ∀ j : Fin n, Continuous (d j) := by
    intro j
    by_cases hne : (A j.castSucc).Nonempty
    · simpa [d, hne] using Metric.continuous_infDist_pt (A j.castSucc)
    · simpa [d, hne] using continuous_const
  have hd_zero_iff : ∀ (j : Fin n) (x : Metric.sphere (0 : E) r),
      d j x = 0 ↔ x ∈ A j.castSucc := by
    intro j x
    by_cases hne : (A j.castSucc).Nonempty
    · simp only [d, hne, ↓reduceIte]
      exact ((hclosed j.castSucc).mem_iff_infDist_zero hne).symm
    · have hemp : A j.castSucc = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [d, hemp]
  let f : Metric.sphere (0 : E) r → (Fin n → ℝ) := fun x j => d j x
  have hf_cont : Continuous f := continuous_pi hd_cont
  have hfinrank : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ E := by
    rw [Module.finrank_fin_fun, hdim]
    exact Nat.lt_succ_self n
  obtain ⟨x, hx⟩ := borsuk_ulam_innerProductSpace hr hfinrank hf_cont
  have hdx : ∀ j : Fin n, d j (-x) = d j x := fun j => congrFun hx j
  by_cases hex : ∃ j : Fin n, x ∈ A j.castSucc
  · rcases hex with ⟨j, hj⟩
    refine ⟨j.castSucc, x, hj, ?_⟩
    have h0 : d j (-x) = 0 := (hdx j).trans ((hd_zero_iff j x).mpr hj)
    exact (hd_zero_iff j (-x)).mp h0
  · push Not at hex
    have hx_last : x ∈ A (Fin.last n) := by
      have hmem : x ∈ ⋃ i, A i := by rw [hcov]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact hi
      | cast j => exact (hex j hi).elim
    have hnx_last : -x ∈ A (Fin.last n) := by
      have hmem : -x ∈ ⋃ i, A i := by rw [hcov]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact hi
      | cast j =>
        have h0 : d j x = 0 := (hdx j).symm.trans ((hd_zero_iff j (-x)).mpr hi)
        exact (hex j ((hd_zero_iff j x).mp h0)).elim
    exact ⟨Fin.last n, x, hx_last, hnx_last⟩

/-- **Lusternik–Schnirelmann Theorem (Open Cover)** (Matoušek 2003, Theorem 2.1.1 (LS-o)).
If `Metric.sphere (0 : E) r` (`r > 0`, `Module.finrank ℝ E = n + 1`) is covered by `n + 1`
open subsets `U 0, …, U n`, then at least one `U i` contains an antipodal pair `{x, -x}`. -/
theorem lusternik_schnirelmann_open {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hdim : Module.finrank ℝ E = n + 1)
    {U : Fin (n + 1) → Set (Metric.sphere (0 : E) r)}
    (hopen : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) :
    ∃ (i : Fin (n + 1)) (x : Metric.sphere (0 : E) r), x ∈ U i ∧ -x ∈ U i := by
  classical
  -- Shrink the open cover to a closed cover `A i = ⋂ k, {x | φ k x ≤ φ i x}` using distance to `(U i)ᶜ`.
  let φ : Fin (n + 1) → Metric.sphere (0 : E) r → ℝ := fun i x =>
    if (U i)ᶜ.Nonempty then Metric.infDist x (U i)ᶜ else 1
  have hφ_cont : ∀ i, Continuous (φ i) := by
    intro i
    by_cases hne : (U i)ᶜ.Nonempty
    · simpa [φ, hne] using Metric.continuous_infDist_pt (U i)ᶜ
    · simpa [φ, hne] using continuous_const
  have hφ_pos_iff : ∀ (i : Fin (n + 1)) (x : Metric.sphere (0 : E) r), 0 < φ i x ↔ x ∈ U i := by
    intro i x
    by_cases hne : (U i)ᶜ.Nonempty
    · simp only [φ, hne, ↓reduceIte]
      have hcl : IsClosed (U i)ᶜ := (hopen i).isClosed_compl
      simpa using (hcl.notMem_iff_infDist_pos hne).symm
    · have hemp : (U i)ᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have huniv : U i = Set.univ := Set.compl_empty_iff.mp hemp
      simp [φ, huniv]
  let A : Fin (n + 1) → Set (Metric.sphere (0 : E) r) := fun i =>
    ⋂ k : Fin (n + 1), {x | φ k x ≤ φ i x}
  have hA_closed : ∀ i, IsClosed (A i) := fun i =>
    isClosed_iInter fun k => isClosed_le (hφ_cont k) (hφ_cont i)
  have hA_cov : ⋃ i, A i = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_iInter, Set.mem_ofPred_eq]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => φ k x)
    refine ⟨i, fun k => ?_⟩
    rw [← hi]
    exact Finset.le_sup' (fun j => φ j x) (Finset.mem_univ k)
  have hA_sub : ∀ i, A i ⊆ U i := by
    intro i x hx
    have hmem : x ∈ ⋃ k, U k := by rw [hcov]; trivial
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    have hpos_k : 0 < φ k x := (hφ_pos_iff k x).mpr hk
    have hle : φ k x ≤ φ i x := Set.mem_iInter.mp hx k
    exact (hφ_pos_iff i x).mp (lt_of_lt_of_le hpos_k hle)
  obtain ⟨i, x, hx, hnx⟩ := lusternik_schnirelmann_closed hr hdim hA_closed hA_cov
  exact ⟨i, x, hA_sub i hx, hA_sub i hnx⟩

/-- **Lusternik–Schnirelmann Theorem (Ambient Closed Cover)**.
If `n + 1` closed subsets `A 0, …, A n` of `E` cover `Metric.sphere (0 : E) r` (`r > 0`,
`Module.finrank ℝ E = n + 1`), then some `A i` contains an antipodal pair `{x, -x}` on the sphere. -/
theorem lusternik_schnirelmann_closed_ambient {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hdim : Module.finrank ℝ E = n + 1)
    {A : Fin (n + 1) → Set E}
    (hclosed : ∀ i, IsClosed (A i))
    (hcov : Metric.sphere (0 : E) r ⊆ ⋃ i, A i) :
    ∃ (i : Fin (n + 1)) (x : E), x ∈ Metric.sphere (0 : E) r ∧ x ∈ A i ∧ -x ∈ A i := by
  let A' : Fin (n + 1) → Set (Metric.sphere (0 : E) r) :=
    fun i => ((↑) : Metric.sphere (0 : E) r → E) ⁻¹' A i
  have hclosed' : ∀ i, IsClosed (A' i) := fun i => (hclosed i).preimage continuous_subtype_val
  have hcov' : ⋃ i, A' i = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A', Set.mem_preimage]
    exact Set.mem_iUnion.mp (hcov x.2)
  obtain ⟨i, x, hx, hnx⟩ := lusternik_schnirelmann_closed hr hdim hclosed' hcov'
  exact ⟨i, x.1, x.2, hx, hnx⟩

/-- **Lusternik–Schnirelmann Theorem (Ambient Open Cover)**.
If `n + 1` open subsets `U 0, …, U n` of `E` cover `Metric.sphere (0 : E) r` (`r > 0`,
`Module.finrank ℝ E = n + 1`), then some `U i` contains an antipodal pair `{x, -x}` on the sphere. -/
theorem lusternik_schnirelmann_open_ambient {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hdim : Module.finrank ℝ E = n + 1)
    {U : Fin (n + 1) → Set E}
    (hopen : ∀ i, IsOpen (U i))
    (hcov : Metric.sphere (0 : E) r ⊆ ⋃ i, U i) :
    ∃ (i : Fin (n + 1)) (x : E), x ∈ Metric.sphere (0 : E) r ∧ x ∈ U i ∧ -x ∈ U i := by
  let U' : Fin (n + 1) → Set (Metric.sphere (0 : E) r) :=
    fun i => ((↑) : Metric.sphere (0 : E) r → E) ⁻¹' U i
  have hopen' : ∀ i, IsOpen (U' i) := fun i => (hopen i).preimage continuous_subtype_val
  have hcov' : ⋃ i, U' i = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U', Set.mem_preimage]
    exact Set.mem_iUnion.mp (hcov x.2)
  obtain ⟨i, x, hx, hnx⟩ := lusternik_schnirelmann_open hr hdim hopen' hcov'
  exact ⟨i, x.1, x.2, hx, hnx⟩

end TruthMines.Core.Topology.BorsukUlam
