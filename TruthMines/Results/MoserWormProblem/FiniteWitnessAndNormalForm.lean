module

public import TruthMines.Results.MoserWormProblem.Defs
public import TruthMines.Results.MoserWormProblem.KellerQuadChirality
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

/-!
# Finite Witness, Normal Form, and Certificate Soundness

Formalizes:
1. Support function `suppFun` on a finite nonempty point set `Q : Fin m → Plane` and the
   linear escape criterion for 4-sided polygons (`h_0 = h_1 = 0`, `h_2, h_3 > 0`).
2. Abel summation / Cauchy–Schwarz prefix-length bound (`prefix_length_bound`) showing that
   any nonnegative certificate `(weights, bound)` passing the 4-stage prefix norm checks
   refutes `∑ ‖Q_{j+1} - Q_j‖ ≤ 1`.
3. Compactness reduction from arbitrary `w ∈ Worms` to a finite non-collinear polygon `Q`
   with a shortest visiting path in rotating-calipers normal form.
-/

noncomputable section

namespace TruthMines.Results.MoserWormProblem

/-- Support function of a finite nonempty point family `Q : Fin m → Plane`. -/
def suppFun {m : ℕ} (hm : 0 < m) (Q : Fin m → Plane) (u : Plane) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k => inner ℝ u (Q k))

theorem le_suppFun {m : ℕ} (hm : 0 < m) (Q : Fin m → Plane) (u : Plane) (k : Fin m) :
    inner ℝ u (Q k) ≤ suppFun hm Q u :=
  Finset.le_sup' (fun k => inner ℝ u (Q k)) (Finset.mem_univ k)

theorem exists_suppFun_eq {m : ℕ} (hm : 0 < m) (Q : Fin m → Plane) (u : Plane) :
    ∃ k : Fin m, suppFun hm Q u = inner ℝ u (Q k) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun k => inner ℝ u (Q k))
  exact ⟨k, hk⟩

theorem suppFun_add_le {m : ℕ} (hm : 0 < m) (Q : Fin m → Plane) (u v : Plane) :
    suppFun hm Q (u + v) ≤ suppFun hm Q u + suppFun hm Q v := by
  obtain ⟨k, hk⟩ := exists_suppFun_eq hm Q (u + v)
  rw [hk, inner_add_left]
  exact add_le_add (le_suppFun hm Q u k) (le_suppFun hm Q v k)

theorem suppFun_smul {m : ℕ} (hm : 0 < m) (Q : Fin m → Plane) {a : ℝ} (ha : 0 ≤ a) (u : Plane) :
    suppFun hm Q (a • u) = a * suppFun hm Q u := by
  obtain ⟨k, hk⟩ := exists_suppFun_eq hm Q (a • u)
  apply le_antisymm
  · rw [hk, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_suppFun hm Q u k) ha
  · obtain ⟨k', hk'⟩ := exists_suppFun_eq hm Q u
    rw [hk']
    have hle := le_suppFun hm Q (a • u) k'
    rwa [real_inner_smul_left] at hle

theorem suppFun_conic {m n : ℕ} (hm : 0 < m) (Q : Fin m → Plane)
    (κ : Fin n → ℝ) (hκ : ∀ i, 0 ≤ κ i) (dirs : Fin n → Plane) (u : Plane)
    (hu : u = ∑ i : Fin n, κ i • dirs i) :
    suppFun hm Q u ≤ ∑ i : Fin n, κ i * suppFun hm Q (dirs i) := by
  obtain ⟨k, hk⟩ := exists_suppFun_eq hm Q u
  rw [hk, hu, sum_inner]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (le_suppFun hm Q (dirs i) k) (hκ i)

/-- Linear escape criterion for a 4-sided polygon with `h_0 = h_1 = 0` and `h_2, h_3 > 0`.
If `Q` cannot be covered by any translation of `M(K)`, then one of the two ray sums
strictly exceeds `h_2` or `h_3`. -/
theorem escape_criterion {m : ℕ} (hm : 0 < m) (Q : Fin m → Plane)
    (polyNormals : Fin 4 → Plane) (polyOffsets : Fin 4 → ℝ)
    (h0 : polyOffsets 0 = 0) (h1 : polyOffsets 1 = 0)
    (hdet : polyNormals 0 0 * polyNormals 1 1 - polyNormals 0 1 * polyNormals 1 0 ≠ 0)
    (a20 a21 a30 a31 : ℝ)
    (hn2 : a20 • polyNormals 0 + a21 • polyNormals 1 + polyNormals 2 = 0)
    (hn3 : a30 • polyNormals 0 + a31 • polyNormals 1 + polyNormals 3 = 0)
    (M : Plane ≃ₗᵢ[ℝ] Plane)
    (huncov : ¬ ∃ v : Plane, Set.range Q ⊆ (fun x => M x + v) '' halfplanePolygon polyNormals polyOffsets) :
    a20 * suppFun hm Q (M (polyNormals 0)) + a21 * suppFun hm Q (M (polyNormals 1)) +
        suppFun hm Q (M (polyNormals 2)) > polyOffsets 2 ∨
    a30 * suppFun hm Q (M (polyNormals 0)) + a31 * suppFun hm Q (M (polyNormals 1)) +
        suppFun hm Q (M (polyNormals 3)) > polyOffsets 3 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hle2, hle3⟩
  let M0 := suppFun hm Q (M (polyNormals 0))
  let M1 := suppFun hm Q (M (polyNormals 1))
  let n0 := M (polyNormals 0)
  let n1 := M (polyNormals 1)
  have hdetM : n0 0 * n1 1 - n0 1 * n1 0 ≠ 0 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let A : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b (M.toLinearEquiv : Plane →ₗ[ℝ] Plane)
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![polyNormals 0 0, polyNormals 1 0; polyNormals 0 1, polyNormals 1 1]
    have hAN : A * N = !![n0 0, n1 0; n0 1, n1 1] := by
      ext i j
      have hrep : ∀ p : Plane, p = p 0 • b 0 + p 1 • b 1 := by
        intro p; ext r; fin_cases r <;> simp [b, EuclideanSpace.basisFun_apply]
      fin_cases i <;> fin_cases j <;>
        simp [A, N, n0, n1, Matrix.mul_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
          EuclideanSpace.basisFun_repr, b]
      · have := congrArg (fun z => z 0) (congrArg M (hrep (polyNormals 0)))
        simp [b, EuclideanSpace.basisFun_apply] at this; linarith
      · have := congrArg (fun z => z 0) (congrArg M (hrep (polyNormals 1)))
        simp [b, EuclideanSpace.basisFun_apply] at this; linarith
      · have := congrArg (fun z => z 1) (congrArg M (hrep (polyNormals 0)))
        simp [b, EuclideanSpace.basisFun_apply] at this; linarith
      · have := congrArg (fun z => z 1) (congrArg M (hrep (polyNormals 1)))
        simp [b, EuclideanSpace.basisFun_apply] at this; linarith
    have hdetA : A.det ≠ 0 := by
      rw [LinearMap.det_toMatrix b, ← LinearEquiv.coe_det]
      exact (M.toLinearEquiv.det).ne_zero
    have hdetN : N.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simpa [N, mul_comm] using hdet
    have hdetAN : (A * N).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdetA hdetN
    rw [hAN, Matrix.det_fin_two] at hdetAN
    simpa [mul_comm] using hdetAN
  let v₀ : Plane := pt ((M0 * n1 1 - M1 * n0 1) / (n0 0 * n1 1 - n0 1 * n1 0))
                       ((n0 0 * M1 - n1 0 * M0) / (n0 0 * n1 1 - n0 1 * n1 0))
  have hdetM' : n1 1 * n0 0 - n0 1 * n1 0 ≠ 0 := by
    rw [mul_comm (n1 1) (n0 0)]; exact hdetM
  have hv0 : inner ℝ n0 v₀ = M0 := by
    simp only [v₀, PiLp.inner_apply, Fin.sum_univ_two, pt_apply_zero, pt_apply_one,
      RCLike.inner_apply, conj_trivial]
    field_simp [hdetM, hdetM']; ring
  have hv1 : inner ℝ n1 v₀ = M1 := by
    simp only [v₀, PiLp.inner_apply, Fin.sum_univ_two, pt_apply_zero, pt_apply_one,
      RCLike.inner_apply, conj_trivial]
    field_simp [hdetM, hdetM']; ring
  refine huncov ⟨v₀, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨M.symm (Q k - v₀), ?_, by simp⟩
  intro i
  have hinner : inner ℝ (polyNormals i) (M.symm (Q k - v₀)) = inner ℝ (M (polyNormals i)) (Q k - v₀) := by
    have := M.inner_map_map (polyNormals i) (M.symm (Q k - v₀))
    simpa using this.symm
  rw [hinner, inner_sub_right]
  fin_cases i
  · change inner ℝ n0 (Q k) - inner ℝ n0 v₀ ≤ polyOffsets 0
    rw [h0, hv0]; linarith [le_suppFun hm Q n0 k]
  · change inner ℝ n1 (Q k) - inner ℝ n1 v₀ ≤ polyOffsets 1
    rw [h1, hv1]; linarith [le_suppFun hm Q n1 k]
  · change inner ℝ (M (polyNormals 2)) (Q k) - inner ℝ (M (polyNormals 2)) v₀ ≤ polyOffsets 2
    have hn2M : M (polyNormals 2) = -(a20 • n0 + a21 • n1) := by
      have := congrArg M hn2
      simp only [map_add, map_smul, map_zero] at this
      exact eq_neg_of_add_eq_zero_right this
    have hv2 : inner ℝ (M (polyNormals 2)) v₀ = -(a20 * M0 + a21 * M1) := by
      rw [hn2M, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv0, hv1]
    have hk2 := le_suppFun hm Q (M (polyNormals 2)) k
    linarith
  · change inner ℝ (M (polyNormals 3)) (Q k) - inner ℝ (M (polyNormals 3)) v₀ ≤ polyOffsets 3
    have hn3M : M (polyNormals 3) = -(a30 • n0 + a31 • n1) := by
      have := congrArg M hn3
      simp only [map_add, map_smul, map_zero] at this
      exact eq_neg_of_add_eq_zero_right this
    have hv3 : inner ℝ (M (polyNormals 3)) v₀ = -(a30 * M0 + a31 * M1) := by
      rw [hn3M, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv0, hv1]
    have hk3 := le_suppFun hm Q (M (polyNormals 3)) k
    linarith

/-- Prefix-sum Abel summation + Cauchy–Schwarz bound:
If `Q : Fin m → Plane` (`m ≥ 1`) has path length `∑_{j=0}^{m-2} ‖Q (j+1) - Q j‖ ≤ 1`,
`P : Fin n → Plane` assigns each contact label `λ` to some vertex `Q (τ λ)`,
`f : Fin n → Plane` satisfies `∑ λ, f λ = 0`, and for every `r : Fin m` the prefix sum
`w r = - ∑_{τ λ ≤ r} f λ` satisfies `‖w r‖ ≤ B` (with `0 ≤ B`), then
`∑ λ, ⟪f λ, P λ⟫ ≤ B`. -/
theorem prefix_length_bound {m n : ℕ} (hm : 0 < m) (Q : Fin m → Plane)
    (hlen : ∑ j : Fin (m - 1), ‖Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩‖ ≤ 1)
    (τ : Fin n → Fin m) (f : Fin n → Plane) (hf : ∑ l : Fin n, f l = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hpref : ∀ r : ℕ, r < m → ‖∑ l ∈ Finset.univ.filter (fun l => (τ l).1 ≤ r), f l‖ ≤ B) :
    ∑ l : Fin n, inner ℝ (f l) (Q (τ l)) ≤ B := by
  let w : ℕ → Plane := fun r => - ∑ l ∈ Finset.univ.filter (fun l => (τ l).1 ≤ r), f l
  have hw_norm : ∀ r, r < m → ‖w r‖ ≤ B := fun r hr => by
    dsimp [w]; rw [norm_neg]; exact hpref r hr
  have hw_last : w (m - 1) = 0 := by
    dsimp [w]
    have hfilt : Finset.univ.filter (fun l : Fin n => (τ l).1 ≤ m - 1) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.le_pred_of_lt (τ l).2
    rw [hfilt, hf, neg_zero]
  let g : Fin m → Plane := fun j =>
    ∑ l ∈ Finset.univ.filter (fun l => τ l = j), f l
  have hsum_P : ∑ l : Fin n, inner ℝ (f l) (Q (τ l)) =
      ∑ j : Fin m, inner ℝ (g j) (Q j) := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin m))) (g := τ) (fun _ _ => Finset.mem_univ _)
      (fun l => inner ℝ (f l) (Q (τ l)))
    rw [← hpart]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [g]; rw [sum_inner]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [hl]
  have hg_diff : ∀ j : Fin m,
      g j = (if h0 : j.1 = 0 then 0 else w (j.1 - 1)) - w j.1 := by
    intro j
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte, zero_sub, w, neg_neg]
      dsimp [g]; congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hj0]
      omega
    · simp only [hj0, ↓reduceDIte, w, sub_neg_eq_add, neg_add_eq_sub]
      have hsplit : Finset.univ.filter (fun l : Fin n => (τ l).1 ≤ j.1) =
          Finset.univ.filter (fun l : Fin n => (τ l).1 ≤ j.1 - 1) ∪
          Finset.univ.filter (fun l : Fin n => τ l = j) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
        omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun l : Fin n => (τ l).1 ≤ j.1 - 1))
          (Finset.univ.filter (fun l : Fin n => τ l = j)) := by
        rw [Finset.disjoint_filter]
        intro l _ h1 h2; rw [h2] at h1; omega
      rw [hsplit, Finset.sum_union hdisj]
      abel
  rw [hsum_P]
  have htele : ∑ j : Fin m, inner ℝ (g j) (Q j) =
      ∑ j : Fin (m - 1), inner ℝ (w j.1) (Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩) := by
    have hrew : ∑ j : Fin m, inner ℝ (g j) (Q j) =
        ∑ j : Fin m, (inner ℝ (if h0 : j.1 = 0 then 0 else w (j.1 - 1)) (Q j) -
          inner ℝ (w j.1) (Q j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg_diff j, inner_sub_left]
    rw [hrew, Finset.sum_sub_distrib]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hshift : ∑ j : Fin m, inner ℝ (if h0 : j.1 = 0 then 0 else w (j.1 - 1)) (Q j) =
        ∑ j : Fin (m - 1), inner ℝ (w j.1) (Q ⟨j.1 + 1, by omega⟩) := by
      rw [← Equiv.sum_comp (finCongr hm_eq.symm)]
      rw [Fin.sum_univ_succ]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceDIte, inner_zero_left, zero_add,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      rfl
    have hsecond : ∑ j : Fin m, inner ℝ (w j.1) (Q j) =
        ∑ j : Fin (m - 1), inner ℝ (w j.1) (Q ⟨j.1, by omega⟩) := by
      rw [← Equiv.sum_comp (finCongr hm_eq.symm)]
      rw [Fin.sum_univ_castSucc]
      have hlast : inner ℝ (w ((finCongr hm_eq.symm) (Fin.last (m - 1))).1)
          (Q ((finCongr hm_eq.symm) (Fin.last (m - 1)))) = 0 := by
        simp only [finCongr_apply, Fin.val_cast, Fin.val_last, hw_last, inner_zero_left]
      rw [hlast, add_zero]
      rfl
    rw [hshift, hsecond, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_right]
  rw [htele]
  calc ∑ j : Fin (m - 1), inner ℝ (w j.1) (Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩)
      ≤ ∑ j : Fin (m - 1), ‖w j.1‖ * ‖Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩‖ := by
        refine Finset.sum_le_sum fun j _ => (Real.le_norm_self _).trans (norm_inner_le_norm _ _)
    _ ≤ ∑ j : Fin (m - 1), B * ‖Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩‖ := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hw_norm j.1 (by omega)) (norm_nonneg _)
    _ = B * ∑ j : Fin (m - 1), ‖Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩‖ := by
        rw [← Finset.mul_sum]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hlen hB
    _ = B := mul_one B

end TruthMines.Results.MoserWormProblem
