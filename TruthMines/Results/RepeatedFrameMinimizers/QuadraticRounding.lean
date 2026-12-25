module

public import TruthMines.Results.RepeatedFrameMinimizers.IntegerBalancing
public import TruthMines.Results.RepeatedFrameMinimizers.FrameOperator

/-!
# Quadratic Rounding Inequality for the `2`-Frame Potential

This module proves the deterministic rounding inequality (Eq. (1) of
`experiments/repeated-frame-minimizers/README.md`) over any `[RCLike 𝕜]` (`𝕜 = ℝ` or `ℂ`):

For every `d ≥ 2`, `N ≥ 8 d²`, and every unit configuration `X : Fin N → EuclideanSpace 𝕜 (Fin d)`,
`B(d, N) - F_2(X) ≤ 8192 d⁴ M(X) / N`,
where `M(X) = overlapDefect X = ∑_{a,b} s_{ab} (1 - s_{ab})`.

Proof structure:
1. Reduce to `F_2(X) < B(d, N)` and `M(X) ≤ N / (32768 d³)` (the large-`M` case follows from
   `B - F_2 ≤ Δ ≤ d / 4`).
2. `exists_unique_anchor_clustering`: split into good (`rowM a ≤ η := ζ² / 2`, `ζ := 1 / (64 d)`)
   and bad indices (`|bad| ≤ N / (4 d)`), select a maximum-cardinality pairwise-low subset
   `A ⊆ good`, prove `|A| = d`, and assign every point (including bad ones) to its unique high
   anchor via `sum_sqOverlap_anchors_ge` and `sqrt_one_sub_sqOverlap_triangle`.
3. Extract `d` clusters `C_i` with `n_i ≥ N / (2 d)` and `M_i` overlap defect per cluster.
4. Bound each cluster's top eigenvalue residual `T_i = n_i - λ_i ≤ 4 d M_i / N` and total
   transverse mass `T = ∑_i T_i ≤ 4 d M / N < 1`.
5. Round `S` to `A = ∑_i n_i P_{v_i}` (`D = A - S`, `trace D = 0`, `re trace(S₀ D) ≤ √d T`,
   `frobSq D ≤ 4 T²`, `re trace(A²) ≥ ∑_i n_i² ≥ B`) to obtain
   `B - F_2 ≤ 2 √d T + 4 T² ≤ 8192 d⁴ M / N`.
-/

open scoped BigOperators RealInnerProductSpace Matrix

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

/-! ### Elementary numerical, orthogonal, and cluster-spectral helpers -/

lemma low_or_high_of_mul_sub_le {s ζ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : s * (1 - s) ≤ ζ ^ 2 / 2) :
    s ≤ ζ ^ 2 ∨ 1 - ζ ^ 2 ≤ s := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  rcases le_total s (1 / 2 : ℝ) with hhalf | hhalf
  · have : 1 / 2 ≤ 1 - s := by linarith
    nlinarith
  · have : ζ ^ 2 < 1 - s := by linarith
    nlinarith

lemma exists_unit_orthogonal_of_finrank_lt {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}
    (hmd : m < d) (f : Fin m → EuclideanSpace 𝕜 (Fin d)) :
    ∃ u : EuclideanSpace 𝕜 (Fin d), ‖u‖ = 1 ∧ ∀ j : Fin m, @inner 𝕜 _ _ (f j) u = 0 := by
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) := Submodule.span 𝕜 (Set.range f)
  have hK_le : Module.finrank 𝕜 K ≤ m := by
    have h1 := finrank_span_le_card (R := 𝕜) (Set.range f)
    have h2 : Fintype.card (Set.range f) ≤ Fintype.card (Fin m) :=
      Fintype.card_range_le f
    rw [Fintype.card_fin] at h2
    rw [Set.toFinset_card] at h1
    exact h1.trans h2
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at hsum
  have horth_pos : 0 < Module.finrank 𝕜 Kᗮ := by omega
  have hnontriv : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos horth_pos
  obtain ⟨⟨u₀, hu₀K⟩, hu₀_ne⟩ := exists_ne (0 : Kᗮ)
  have hu₀_ne0 : u₀ ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne0
  let u : EuclideanSpace 𝕜 (Fin d) := ((‖u₀‖⁻¹ : ℝ) : 𝕜) • u₀
  refine ⟨u, ?_, ?_⟩
  · simp only [u, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnorm_pos)]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  · intro j
    have hfj : f j ∈ K := Submodule.subset_span ⟨j, rfl⟩
    have horth0 : @inner 𝕜 _ _ (f j) u₀ = 0 := hu₀K (f j) hfj
    simp only [u, inner_smul_right, horth0, mul_zero]

/-- Trace and Frobenius bounds for the per-cluster rounding difference `D_i = n_i P_{v_i} - S_i`. -/
lemma cluster_rounding_diff_bounds {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : 0 < d)
    {S_i S₀ : Matrix (Fin d) (Fin d) 𝕜} (hSi : S_i.IsHermitian)
    (hpsd : ∀ v : EuclideanSpace 𝕜 (Fin d), 0 ≤ RCLike.re (quadForm S_i v))
    {M₀ : ℝ}
    (hS₀_bound : ∀ v : EuclideanSpace 𝕜 (Fin d), ‖v‖ = 1 → |RCLike.re (quadForm S₀ v)| ≤ M₀)
    {n : ℝ} (htrace : RCLike.re S_i.trace = n) :
    ∃ (v : EuclideanSpace 𝕜 (Fin d)) (lam : ℝ),
      ‖v‖ = 1 ∧
      0 ≤ n - lam ∧
      frobSq S_i ≤ lam * n ∧
      ((n : 𝕜) • projMatrix v - S_i).trace = 0 ∧
      RCLike.re ((S₀ * ((n : 𝕜) • projMatrix v - S_i)).trace) ≤ 2 * (n - lam) * M₀ ∧
      Real.sqrt (frobSq ((n : 𝕜) • projMatrix v - S_i)) ≤ 2 * (n - lam) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ hSi.eigenvalues hne
  set lam : ℝ := hSi.eigenvalues j₀
  set v : EuclideanSpace 𝕜 (Fin d) := hSi.eigenvectorBasis j₀
  have hv_norm : ‖v‖ = 1 := hSi.eigenvectorBasis.orthonormal.1 j₀
  have heig_nn : ∀ j : Fin d, 0 ≤ hSi.eigenvalues j :=
    hermitian_eigenvalues_nonneg_of_psd hSi hpsd
  have hsum_eig : ∑ j : Fin d, hSi.eigenvalues j = n := by
    have ht := congrArg RCLike.re hSi.trace_eq_sum_eigenvalues
    rw [htrace, map_sum] at ht
    simpa [RCLike.ofReal_re] using ht.symm
  have hT_eq : n - lam = ∑ j ∈ Finset.univ.erase j₀, hSi.eigenvalues j := by
    have hsplit := Finset.add_sum_erase Finset.univ hSi.eigenvalues (Finset.mem_univ j₀)
    linarith
  have hT_nn : 0 ≤ n - lam := by
    rw [hT_eq]
    exact Finset.sum_nonneg fun j _ ↦ heig_nn j
  have hfrob_le : frobSq S_i ≤ lam * n := by
    rw [hermitian_frobSq_eq_sum_eigenvalues_sq hSi, ← hsum_eig, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle := hj₀_max j (Finset.mem_univ j)
    have hnn := heig_nn j
    nlinarith
  set D_i : Matrix (Fin d) (Fin d) 𝕜 := (n : 𝕜) • projMatrix v - S_i
  have hDi_eq : D_i = ((n - lam : ℝ) : 𝕜) • projMatrix (hSi.eigenvectorBasis j₀) -
      ∑ j ∈ Finset.univ.erase j₀, ((hSi.eigenvalues j : ℝ) : 𝕜) •
        projMatrix (hSi.eigenvectorBasis j) := by
    dsimp only [D_i]
    conv_lhs => rw [hermitian_eq_sum_projMatrix hSi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RCLike.ofReal_sub, v, lam]
    ring
  have hDi_trace : D_i.trace = 0 := by
    dsimp only [D_i]
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_projMatrix, hv_norm, one_pow, RCLike.ofReal_one,
      smul_eq_mul, mul_one, hSi.trace_eq_sum_eigenvalues]
    have hcast : (n : 𝕜) = ∑ j : Fin d, ((hSi.eigenvalues j : ℝ) : 𝕜) := by
      rw [← hsum_eig, RCLike.ofReal_sum]
    rw [hcast, sub_self]
  have hS₀Di : RCLike.re ((S₀ * D_i).trace) ≤ 2 * (n - lam) * M₀ := by
    rw [hDi_eq, mul_sub, Matrix.trace_sub, map_sub, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_projMatrix, Finset.mul_sum, Matrix.trace_sum, map_sum]
    have hterm0 : RCLike.re (((n - lam : ℝ) : 𝕜) * quadForm S₀ (hSi.eigenvectorBasis j₀)) ≤
        (n - lam) * M₀ := by
      rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      have hb := (abs_le.mp (hS₀_bound (hSi.eigenvectorBasis j₀)
        (hSi.eigenvectorBasis.orthonormal.1 j₀))).2
      exact mul_le_mul_of_nonneg_left hb hT_nn
    have hterm_rest : -(∑ j ∈ Finset.univ.erase j₀,
        RCLike.re ((S₀ * ((hSi.eigenvalues j : 𝕜) • projMatrix (hSi.eigenvectorBasis j))).trace)) ≤
        (n - lam) * M₀ := by
      rw [← Finset.sum_neg_distrib, hT_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_projMatrix, smul_eq_mul, RCLike.mul_re,
        RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      have hb := (abs_le.mp (hS₀_bound (hSi.eigenvectorBasis j)
        (hSi.eigenvectorBasis.orthonormal.1 j))).1
      have hnn := heig_nn j
      nlinarith
    simp only [smul_eq_mul] at hterm0 ⊢
    linarith
  have hDi_frob : Real.sqrt (frobSq D_i) ≤ 2 * (n - lam) := by
    have hDi_H : D_i.IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ hSi
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, projMatrix, Matrix.of_apply,
        smul_eq_mul, star_mul', RCLike.star_def, RCLike.conj_ofReal, starRingEnd_self_apply]
      ring
    let coef : Fin d → ℝ := fun j ↦ if j = j₀ then n - lam else -(hSi.eigenvalues j)
    have hDi_sum : D_i = ∑ j : Fin d, ((coef j : ℝ) : 𝕜) • projMatrix (hSi.eigenvectorBasis j) := by
      rw [hDi_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have h0 : coef j₀ = n - lam := by simp [coef]
      rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne' : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [coef, hne']
    have hfrob_eq : frobSq D_i = ∑ j : Fin d, (coef j) ^ 2 := by
      rw [frobSq_hermitian_eq_trace_sq hDi_H]
      conv_lhs => rw [hDi_sum]
      rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
      have hterm : ∀ k : Fin d,
          RCLike.re ((((coef j : 𝕜) • projMatrix (hSi.eigenvectorBasis j)) *
            ((coef k : 𝕜) • projMatrix (hSi.eigenvectorBasis k))).trace) =
          if j = k then (coef j) ^ 2 else 0 := by
        intro k
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          trace_projMatrix_mul]
        simp only [smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        unfold sqOverlap
        by_cases hjk : j = k
        · subst hjk
          rw [orthonormal_iff_ite.mp hSi.eigenvectorBasis.orthonormal]
          simp [sq]
        · rw [orthonormal_iff_ite.mp hSi.eigenvectorBasis.orthonormal]
          simp [hjk]
      simp_rw [hterm]
      simp
    have hsum_sq_le : ∑ j : Fin d, (coef j) ^ 2 ≤ (2 * (n - lam)) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have h0 : (coef j₀) ^ 2 = (n - lam) ^ 2 := by simp [coef]
      rw [h0]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (coef j) ^ 2 ≤ (n - lam) ^ 2 := by
        have h1 : ∑ j ∈ Finset.univ.erase j₀, (coef j) ^ 2 =
            ∑ j ∈ Finset.univ.erase j₀, (hSi.eigenvalues j) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne' : j ≠ j₀ := Finset.ne_of_mem_erase hj
          simp [coef, hne']
        rw [h1, hT_eq]
        have hle_sum : ∀ j ∈ Finset.univ.erase j₀,
            (hSi.eigenvalues j) ^ 2 ≤
              hSi.eigenvalues j * (∑ k ∈ Finset.univ.erase j₀, hSi.eigenvalues k) := by
          intro j hj
          have hle : hSi.eigenvalues j ≤ ∑ k ∈ Finset.univ.erase j₀, hSi.eigenvalues k :=
            Finset.single_le_sum (fun k _ ↦ heig_nn k) hj
          nlinarith [heig_nn j]
        calc
          ∑ j ∈ Finset.univ.erase j₀, (hSi.eigenvalues j) ^ 2
            ≤ ∑ j ∈ Finset.univ.erase j₀,
                hSi.eigenvalues j * (∑ k ∈ Finset.univ.erase j₀, hSi.eigenvalues k) :=
              Finset.sum_le_sum hle_sum
          _ = (∑ j ∈ Finset.univ.erase j₀, hSi.eigenvalues j) ^ 2 := by
              rw [← Finset.sum_mul, sq]
      nlinarith
    rw [hfrob_eq, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * (n - lam))]
    exact Real.sqrt_le_sqrt hsum_sq_le
  exact ⟨v, lam, hv_norm, hT_nn, hfrob_le, hDi_trace, hS₀Di, hDi_frob⟩

/-! ### Finding `d` pairwise-low good anchors and unique high-anchor clustering -/

/-- Under the small-defect and spectral-lower-bound hypotheses, there exist `d` pairwise-low
anchors `anc : Fin d → Fin N` such that every point `b : Fin N` is high (`≥ 1 - ζ²`) to a unique
anchor `clusterOf b` and low (`≤ ζ²`) to all other anchors. -/
lemma exists_unique_anchor_clustering {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (hd : 2 ≤ d) (hN : 8 * d ^ 2 ≤ N)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X)
    (hM_small : overlapDefect X ≤ (N : ℝ) / (32768 * (d : ℝ) ^ 3))
    (hS_lower : ∀ v : EuclideanSpace 𝕜 (Fin d), ‖v‖ = 1 →
      3 * (N : ℝ) / (4 * (d : ℝ)) ≤ RCLike.re (quadForm (frameOp X) v)) :
    let ζ : ℝ := 1 / (64 * (d : ℝ))
    ∃ (anc : Fin d → Fin N) (clusterOf : Fin N → Fin d),
      (∀ b : Fin N, 1 - ζ ^ 2 ≤ sqOverlap (X (anc (clusterOf b))) (X b)) ∧
      (∀ b : Fin N, ∀ i : Fin d, clusterOf b ≠ i → sqOverlap (X (anc i)) (X b) ≤ ζ ^ 2) := by
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hNR : 8 * (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  set ζ : ℝ := 1 / (64 * (d : ℝ))
  set η : ℝ := ζ ^ 2 / 2
  have hζ_pos : 0 < ζ := by positivity
  have hζ_sq : ζ ^ 2 = 1 / (4096 * (d : ℝ) ^ 2) := by
    dsimp only [ζ]; field_simp [hd_pos.ne']; ring
  -- Good / bad index split
  let rowM : Fin N → ℝ := fun i ↦ ∑ j : Fin N, sqOverlap (X i) (X j) * (1 - sqOverlap (X i) (X j))
  have hrowM_nn : ∀ i : Fin N, 0 ≤ rowM i := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sqOverlap_nonneg _ _) (sub_nonneg.mpr (sqOverlap_le_one (hX i) (hX j)))
  let good : Finset (Fin N) := Finset.univ.filter fun i ↦ rowM i ≤ η
  let bad : Finset (Fin N) := Finset.univ.filter fun i ↦ η < rowM i
  have hgood_bad_disj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro i hg hb
    linarith [(Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp hb).2]
  have hgood_bad_union : good ∪ bad = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good, bad]
    exact le_or_gt (rowM i) η
  have hbad_card : (bad.card : ℝ) ≤ (N : ℝ) / (4 * (d : ℝ)) := by
    have h1 : (bad.card : ℝ) * η ≤ ∑ i ∈ bad, rowM i := by
      have hle : ∑ _i ∈ bad, η ≤ ∑ i ∈ bad, rowM i :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have h2 : ∑ i ∈ bad, rowM i ≤ overlapDefect X :=
      Finset.sum_le_univ_sum_of_nonneg hrowM_nn
    have h3 : (bad.card : ℝ) * η ≤ (N : ℝ) / (32768 * (d : ℝ) ^ 3) := (h1.trans h2).trans hM_small
    have hη_eq : η = 1 / (8192 * (d : ℝ) ^ 2) := by
      dsimp only [η]; rw [hζ_sq]; ring
    rw [hη_eq] at h3
    have h4 : (bad.card : ℝ) / (8192 * (d : ℝ) ^ 2) ≤ (N : ℝ) / (32768 * (d : ℝ) ^ 3) := by
      rwa [mul_one_div] at h3
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h4
    rw [le_div_iff₀ (by positivity)]
    have hmul_eq : (bad.card : ℝ) * (4 * (d : ℝ)) * (8192 * (d : ℝ) ^ 2) =
        (bad.card : ℝ) * (32768 * (d : ℝ) ^ 3) := by ring
    have hpos_d2 : (0 : ℝ) < 8192 * (d : ℝ) ^ 2 := by positivity
    nlinarith only [h4, hmul_eq, hpos_d2]
  have hSgood_lower : ∀ v : EuclideanSpace 𝕜 (Fin d), ‖v‖ = 1 →
      (N : ℝ) / (2 * (d : ℝ)) ≤ ∑ i ∈ good, sqOverlap (X i) v := by
    intro v hv
    have htot : ∑ i ∈ good, sqOverlap (X i) v + ∑ i ∈ bad, sqOverlap (X i) v =
        RCLike.re (quadForm (frameOp X) v) := by
      rw [← Finset.sum_union hgood_bad_disj, hgood_bad_union, quadForm_frameOp_re]
    have hbad_sum : ∑ i ∈ bad, sqOverlap (X i) v ≤ (bad.card : ℝ) := by
      calc
        ∑ i ∈ bad, sqOverlap (X i) v ≤ ∑ _i ∈ bad, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ sqOverlap_le_one (hX i) hv
        _ = (bad.card : ℝ) := by simp
    have hSl := hS_lower v hv
    have halg : 3 * (N : ℝ) / (4 * (d : ℝ)) - (N : ℝ) / (4 * (d : ℝ)) =
        (N : ℝ) / (2 * (d : ℝ)) := by ring
    linarith
  have hgood_dichotomy : ∀ a ∈ good, ∀ b : Fin N,
      sqOverlap (X a) (X b) ≤ ζ ^ 2 ∨ 1 - ζ ^ 2 ≤ sqOverlap (X a) (X b) := by
    intro a ha b
    have hterm : sqOverlap (X a) (X b) * (1 - sqOverlap (X a) (X b)) ≤ rowM a :=
      Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (sqOverlap_nonneg _ _) (sub_nonneg.mpr (sqOverlap_le_one (hX a) (hX j))))
        (Finset.mem_univ b)
    exact low_or_high_of_mul_sub_le (sqOverlap_nonneg _ _) (sqOverlap_le_one (hX a) (hX b))
      (hterm.trans (Finset.mem_filter.mp ha).2)
  -- Maximum-cardinality pairwise-low anchor set A ⊆ good
  let validSets : Finset (Finset (Fin N)) :=
    good.powerset.filter fun A ↦ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → sqOverlap (X a) (X b) ≤ ζ ^ 2
  have hvalid_ne : validSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro a ha; exact absurd ha (Finset.notMem_empty a)
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image validSets Finset.card hvalid_ne
  have hA_sub : A ⊆ good := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).1
  have hA_low : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → sqOverlap (X a) (X b) ≤ ζ ^ 2 :=
    (Finset.mem_filter.mp hA_mem).2
  have hA_le : A.card ≤ d := by
    by_contra hgt
    have hge : d + 1 ≤ A.card := Nat.lt_of_not_ge hgt
    let eqvA : Fin A.card ≃ A := (A.equivFin).symm
    let subA : Fin (d + 1) → EuclideanSpace 𝕜 (Fin d) :=
      fun j ↦ X (eqvA ⟨j.1, lt_of_lt_of_le j.2 hge⟩).1
    have hsmall : (((d + 1) - 1 : ℕ) : ℝ) * ζ < 1 := by
      simp only [Nat.add_sub_cancel, ζ]
      field_simp [hd_pos.ne']
      norm_num
    have hli : LinearIndependent 𝕜 subA := by
      refine linearIndependent_of_pairwise_low (fun j ↦ hX _) hζ_pos.le hsmall ?_
      intro i j hij
      have hne_idx : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin A.card) ≠
          ⟨j.1, lt_of_lt_of_le j.2 hge⟩ := fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hne_val : (eqvA ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1 ≠
          (eqvA ⟨j.1, lt_of_lt_of_le j.2 hge⟩).1 :=
        fun h ↦ hne_idx (eqvA.injective (Subtype.ext h))
      exact hA_low _ (eqvA _).2 _ (eqvA _).2 hne_val
    have hcard_le := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard_le
    omega
  have hA_cover : ∀ g ∈ good, ∃ a ∈ A, 1 - ζ ^ 2 ≤ sqOverlap (X a) (X g) := by
    intro g hg
    by_cases hgA : g ∈ A
    · refine ⟨g, hgA, ?_⟩
      rw [sqOverlap_self (hX g)]
      nlinarith
    · by_contra hno
      push Not at hno
      have hall_low : ∀ a ∈ A, sqOverlap (X a) (X g) ≤ ζ ^ 2 := by
        intro a ha
        rcases hgood_dichotomy a (hA_sub ha) g with hlo | hhi
        · exact hlo
        · exact absurd hhi (not_le.mpr (hno a ha))
      have hins_valid : insert g A ∈ validSets := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset hg hA_sub, ?_⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxA <;>
          rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact absurd rfl hxy
        · rw [sqOverlap_comm]; exact hall_low y hyA
        · exact hall_low x hxA
        · exact hA_low x hxA y hyA hxy
      have hle := hA_max (insert g A) hins_valid
      rw [Finset.card_insert_of_notMem hgA] at hle
      omega
  have hA_ge : d ≤ A.card := by
    by_contra hlt
    have hlt' : A.card < d := Nat.lt_of_not_ge hlt
    let eqvA : Fin A.card ≃ A := (A.equivFin).symm
    obtain ⟨u, hu_norm, hu_orth⟩ :=
      exists_unit_orthogonal_of_finrank_lt hlt' (fun j : Fin A.card ↦ X (eqvA j).1)
    have hgood_small : ∀ g ∈ good, sqOverlap (X g) u ≤ ζ ^ 2 := by
      intro g hg
      obtain ⟨a, haA, hhigh⟩ := hA_cover g hg
      let j : Fin A.card := eqvA.symm ⟨a, haA⟩
      have haj : (eqvA j).1 = a := congrArg Subtype.val (eqvA.apply_symm_apply ⟨a, haA⟩)
      have ha_orth : @inner 𝕜 _ _ (X a) u = 0 := by rw [← haj]; exact hu_orth j
      let w : EuclideanSpace 𝕜 (Fin d) := X g - (@inner 𝕜 _ _ (X a) (X g)) • X a
      have hw_sq : ‖w‖ ^ 2 ≤ ζ ^ 2 := by
        have h := norm_sub_proj_sq (hX a) (hX g)
        linarith
      have hinner_eq : @inner 𝕜 _ _ (X g) u = @inner 𝕜 _ _ w u := by
        dsimp only [w]
        rw [inner_sub_left, inner_smul_left, ha_orth, mul_zero, sub_zero]
      have hcs : ‖@inner 𝕜 _ _ w u‖ ≤ ‖w‖ * ‖u‖ := norm_inner_le_norm w u
      rw [hu_norm, mul_one] at hcs
      unfold sqOverlap
      rw [hinner_eq]
      nlinarith [norm_nonneg (@inner 𝕜 _ _ w u), norm_nonneg w]
    have hsum_le : ∑ g ∈ good, sqOverlap (X g) u ≤ (N : ℝ) * ζ ^ 2 := by
      calc
        ∑ g ∈ good, sqOverlap (X g) u ≤ ∑ _g ∈ good, ζ ^ 2 := Finset.sum_le_sum hgood_small
        _ = (good.card : ℝ) * ζ ^ 2 := by simp
        _ ≤ (N : ℝ) * ζ ^ 2 := by
          have hcard : (good.card : ℝ) ≤ (N : ℝ) := by
            have h1 : good.card ≤ Fintype.card (Fin N) := Finset.card_le_univ good
            rw [Fintype.card_fin] at h1
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg ζ)
    have hcontra : (N : ℝ) / (2 * (d : ℝ)) ≤ (N : ℝ) / (4096 * (d : ℝ) ^ 2) := by
      have h := (hSgood_lower u hu_norm).trans hsum_le
      rw [hζ_sq, mul_one_div] at h
      exact h
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontra
    have hstrict : (N : ℝ) * (2 * (d : ℝ)) < (N : ℝ) * (4096 * (d : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left (by nlinarith only [hdR]) hN_pos
    linarith
  have hA_card : A.card = d := le_antisymm hA_le hA_ge
  let eqvD : Fin d ≃ A := (A.equivFinOfCardEq hA_card).symm
  let anc : Fin d → Fin N := fun i ↦ (eqvD i).1
  have hanc_good : ∀ i : Fin d, anc i ∈ good := fun i ↦ hA_sub (eqvD i).2
  have hanc_low : ∀ i j : Fin d, i ≠ j → sqOverlap (X (anc i)) (X (anc j)) ≤ ζ ^ 2 := by
    intro i j hij
    have hne : anc i ≠ anc j := fun h ↦ hij (eqvD.injective (Subtype.ext h))
    exact hA_low (anc i) (eqvD i).2 (anc j) (eqvD j).2 hne
  have hhigh_exists : ∀ b : Fin N, ∃ i : Fin d, 1 - ζ ^ 2 ≤ sqOverlap (X (anc i)) (X b) := by
    intro b
    have hsmall : ((d - 1 : ℕ) : ℝ) * ζ < 1 := by
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd0, Nat.cast_one]
      rw [hsub]
      dsimp only [ζ]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    have hsum_ge := sum_sqOverlap_anchors_ge hd0 (fun i ↦ hX (anc i)) hζ_pos.le hsmall hanc_low (hX b)
    by_contra hno
    push Not at hno
    have hall_low : ∀ i : Fin d, sqOverlap (X b) (X (anc i)) ≤ ζ ^ 2 := by
      intro i
      rw [sqOverlap_comm]
      rcases hgood_dichotomy (anc i) (hanc_good i) b with hlo | hhi
      · exact hlo
      · exact absurd hhi (not_le.mpr (hno i))
    have hsum_le : ∑ i : Fin d, sqOverlap (X b) (X (anc i)) ≤ (d : ℝ) * ζ ^ 2 := by
      calc
        ∑ i : Fin d, sqOverlap (X b) (X (anc i)) ≤ ∑ _i : Fin d, ζ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hall_low i
        _ = (d : ℝ) * ζ ^ 2 := by simp
    have hcontra : 1 - ((d - 1 : ℕ) : ℝ) * ζ ≤ (d : ℝ) * ζ ^ 2 := hsum_ge.trans hsum_le
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd0, Nat.cast_one]
    rw [hsub] at hcontra
    have hmul : (1 - ((d : ℝ) - 1) * ζ) * (4096 * (d : ℝ) ^ 2) ≤
        ((d : ℝ) * ζ ^ 2) * (4096 * (d : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcontra (by positivity)
    have hsimp1 : (1 - ((d : ℝ) - 1) * ζ) * (4096 * (d : ℝ) ^ 2) =
        4096 * (d : ℝ) ^ 2 - 64 * (d : ℝ) * ((d : ℝ) - 1) := by
      dsimp only [ζ]; field_simp [hd_pos.ne']; ring
    have hsimp2 : ((d : ℝ) * ζ ^ 2) * (4096 * (d : ℝ) ^ 2) = (d : ℝ) := by
      dsimp only [ζ]; field_simp [hd_pos.ne']; ring
    rw [hsimp1, hsimp2] at hmul
    nlinarith
  have hhigh_unique : ∀ b : Fin N, ∀ i j : Fin d,
      1 - ζ ^ 2 ≤ sqOverlap (X (anc i)) (X b) →
      1 - ζ ^ 2 ≤ sqOverlap (X (anc j)) (X b) → i = j := by
    intro b i j hi hj
    by_contra hij
    have htri := sqrt_one_sub_sqOverlap_triangle (hX (anc i)) (hX b) (hX (anc j))
    have h1 : Real.sqrt (1 - sqOverlap (X (anc i)) (X b)) ≤ ζ := by
      rw [← Real.sqrt_sq hζ_pos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (1 - sqOverlap (X b) (X (anc j))) ≤ ζ := by
      rw [sqOverlap_comm, ← Real.sqrt_sq hζ_pos.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (1 - ζ ^ 2) ≤ Real.sqrt (1 - sqOverlap (X (anc i)) (X (anc j))) :=
      Real.sqrt_le_sqrt (by linarith [hanc_low i j hij])
    have h4 : Real.sqrt (1 - ζ ^ 2) ≤ 2 * ζ := by linarith
    have hζ_le1 : ζ ^ 2 ≤ 1 := by
      rw [hζ_sq, div_le_one (by positivity)]; nlinarith
    have hsq : 1 - ζ ^ 2 ≤ (2 * ζ) ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - ζ ^ 2)]) h4
      rwa [Real.sq_sqrt (by linarith)] at this
    have h5 : 1 ≤ 5 * ζ ^ 2 := by linarith
    rw [hζ_sq] at h5
    have h6 : 4096 * (d : ℝ) ^ 2 ≤ 5 := by
      have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 4096 * (d : ℝ) ^ 2)
      field_simp [hd_pos.ne'] at this
      linarith
    nlinarith
  let clusterOf : Fin N → Fin d := fun b ↦ Classical.choose (hhigh_exists b)
  refine ⟨anc, clusterOf, fun b ↦ Classical.choose_spec (hhigh_exists b), fun b i hne ↦ ?_⟩
  rcases hgood_dichotomy (anc i) (hanc_good i) b with hlo | hhi
  · exact hlo
  · exact absurd (hhigh_unique b (clusterOf b) i (Classical.choose_spec (hhigh_exists b)) hhi) hne

/-! ### Main deterministic quadratic rounding inequality -/

/-- **Quadratic rounding inequality (Eq. (1))**: for every `d ≥ 2`, `N ≥ 8 d²`, and every unit
configuration `X` in `𝔽^d` (`𝕜 = ℝ` or `ℂ`),
`B(d, N) - F_2(X) ≤ 8192 d⁴ M(X) / N`. -/
theorem quadratic_rounding_bound {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    (hd : 2 ≤ d) (hN : 8 * d ^ 2 ≤ N)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    balancedEnergy d N - framePotential 2 X ≤
      8192 * (d : ℝ) ^ 4 * overlapDefect X / (N : ℝ) := by
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hNR : 8 * (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hM_nn : 0 ≤ overlapDefect X := overlapDefect_nonneg hX
  -- Trivial case 1: F_2(X) ≥ B(d, N)
  by_cases hF2_ge : balancedEnergy d N ≤ framePotential 2 X
  · have hrhs_nn : 0 ≤ 8192 * (d : ℝ) ^ 4 * overlapDefect X / (N : ℝ) := by positivity
    linarith
  have hF2_le : framePotential 2 X ≤ balancedEnergy d N := le_of_not_ge hF2_ge
  have hΔ_le : residueGap d N ≤ (d : ℝ) / 4 := residueGap_le_div_four hd0
  have hB_eq : balancedEnergy d N = (N : ℝ) ^ 2 / (d : ℝ) + residueGap d N :=
    balancedEnergy_eq_div_add_residueGap hd0
  have hW : (N : ℝ) ^ 2 / (d : ℝ) ≤ framePotential 2 X := welch_bound hd0 hX
  -- Trivial case 2: M > N / (32768 d³)
  by_cases hM_large : (N : ℝ) / (32768 * (d : ℝ) ^ 3) < overlapDefect X
  · have hstep1 : balancedEnergy d N - framePotential 2 X ≤ (d : ℝ) / 4 := by linarith
    have hstep2 : (d : ℝ) / 4 ≤ 8192 * (d : ℝ) ^ 4 * overlapDefect X / (N : ℝ) := by
      have hden_pos : (0 : ℝ) < 32768 * (d : ℝ) ^ 3 := by positivity
      have hmul : (N : ℝ) < overlapDefect X * (32768 * (d : ℝ) ^ 3) := (div_lt_iff₀ hden_pos).mp hM_large
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hN_pos]
      nlinarith
    exact hstep1.trans hstep2
  -- Main small-defect regime
  have hM_small : overlapDefect X ≤ (N : ℝ) / (32768 * (d : ℝ) ^ 3) := le_of_not_gt hM_large
  set ζ : ℝ := 1 / (64 * (d : ℝ))
  have hζ_pos : 0 < ζ := by positivity
  have hζ_sq : ζ ^ 2 = 1 / (4096 * (d : ℝ) ^ 2) := by
    dsimp only [ζ]; field_simp [hd_pos.ne']; ring
  -- Centered frame operator S₀ = S - (N/d) I
  set S₀ : Matrix (Fin d) (Fin d) 𝕜 :=
    frameOp X - ((N : 𝕜) / (d : 𝕜)) • (1 : Matrix (Fin d) (Fin d) 𝕜)
  have hS₀_H : S₀.IsHermitian := by
    refine (frameOp_isHermitian X).sub ?_
    have hc : ((N : 𝕜) / (d : 𝕜)) = (((N : ℝ) / (d : ℝ) : ℝ) : 𝕜) := by simp [map_div₀]
    rw [hc]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, RCLike.star_def, RCLike.conj_ofReal]
    · have hba : b ≠ a := Ne.symm hab
      simp [Matrix.conjTranspose_apply, hab, hba]
  have hS₀_frob_le : frobSq S₀ ≤ (d : ℝ) / 4 := by
    rw [frobSq_centered_frameOp hd0 hX]
    linarith
  have hS₀_quad : ∀ v : EuclideanSpace 𝕜 (Fin d), ‖v‖ = 1 →
      |RCLike.re (quadForm S₀ v)| ≤ Real.sqrt (d : ℝ) / 2 := by
    intro v hv
    have h1 := hermitian_abs_quadForm_le_sqrt_frobSq hS₀_H hv
    have h2 : Real.sqrt (frobSq S₀) ≤ Real.sqrt ((d : ℝ) / 4) := Real.sqrt_le_sqrt hS₀_frob_le
    have h3 : Real.sqrt ((d : ℝ) / 4) = Real.sqrt (d : ℝ) / 2 := by
      rw [Real.sqrt_div hd_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqrt_d_le : Real.sqrt (d : ℝ) / 2 ≤ (N : ℝ) / (4 * (d : ℝ)) := by
    have hsq : (Real.sqrt (d : ℝ) / 2) ^ 2 ≤ ((N : ℝ) / (4 * (d : ℝ))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hd_pos.le, div_pow]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2) (by positivity)]
      have hN2 : 64 * (d : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hrhs_nn : 0 ≤ (N : ℝ) / (4 * (d : ℝ)) := by positivity
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hS_lower : ∀ v : EuclideanSpace 𝕜 (Fin d), ‖v‖ = 1 →
      3 * (N : ℝ) / (4 * (d : ℝ)) ≤ RCLike.re (quadForm (frameOp X) v) := by
    intro v hv
    have hq : RCLike.re (quadForm S₀ v) =
        RCLike.re (quadForm (frameOp X) v) - (N : ℝ) / (d : ℝ) := by
      dsimp only [S₀]
      rw [quadForm_sub, quadForm_smul, quadForm_one, hv, one_pow, RCLike.ofReal_one, mul_one,
        map_sub]
      have hre : RCLike.re ((N : 𝕜) / (d : 𝕜)) = (N : ℝ) / (d : ℝ) := by
        have hc : ((N : 𝕜) / (d : 𝕜)) = (((N : ℝ) / (d : ℝ) : ℝ) : 𝕜) := by simp [map_div₀]
        rw [hc, RCLike.ofReal_re]
      rw [hre]
    have habs := (abs_le.mp (hS₀_quad v hv)).1
    have halg : (N : ℝ) / (d : ℝ) - (N : ℝ) / (4 * (d : ℝ)) = 3 * (N : ℝ) / (4 * (d : ℝ)) := by ring
    linarith
  -- Extract d anchors and unique high-anchor clustering
  obtain ⟨anc, clusterOf, hcluster_high, hcluster_low⟩ :=
    exists_unique_anchor_clustering hd hN hX hM_small hS_lower
  let C : Fin d → Finset (Fin N) := fun i ↦ Finset.univ.filter fun b ↦ clusterOf b = i
  let n : Fin d → ℕ := fun i ↦ (C i).card
  have hn_sum : ∑ i : Fin d, n i = N := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := clusterOf) (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin d)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [C, n, Fintype.card_fin] using this.symm
  have hframeOp_split : ∑ i : Fin d, frameOpOn (C i) X = frameOp X := by
    unfold frameOpOn frameOp
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  -- Lower bound on each cluster size: n_i ≥ N / (2 d)
  have hn_ge : ∀ i : Fin d, (N : ℝ) / (2 * (d : ℝ)) ≤ (n i : ℝ) := by
    intro i
    have hSl := hS_lower (X (anc i)) (hX (anc i))
    rw [quadForm_frameOp_re] at hSl
    have hsplit : ∑ b : Fin N, sqOverlap (X b) (X (anc i)) =
        ∑ b ∈ C i, sqOverlap (X b) (X (anc i)) +
        ∑ b ∈ (Finset.univ.filter fun b ↦ clusterOf b ≠ i), sqOverlap (X b) (X (anc i)) := by
      simpa [C] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun b : Fin N ↦ clusterOf b = i) (fun b ↦ sqOverlap (X b) (X (anc i)))).symm
    have h1 : ∑ b ∈ C i, sqOverlap (X b) (X (anc i)) ≤ (n i : ℝ) := by
      calc
        ∑ b ∈ C i, sqOverlap (X b) (X (anc i)) ≤ ∑ _b ∈ C i, (1 : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ sqOverlap_le_one (hX b) (hX (anc i))
        _ = (n i : ℝ) := by simp [n]
    have h2 : ∑ b ∈ (Finset.univ.filter fun b ↦ clusterOf b ≠ i),
        sqOverlap (X b) (X (anc i)) ≤ (N : ℝ) * ζ ^ 2 := by
      calc
        ∑ b ∈ (Finset.univ.filter fun b ↦ clusterOf b ≠ i), sqOverlap (X b) (X (anc i))
          ≤ ∑ _b ∈ (Finset.univ.filter fun b ↦ clusterOf b ≠ i), ζ ^ 2 :=
            Finset.sum_le_sum fun b hb ↦ by
              rw [sqOverlap_comm]; exact hcluster_low b i (Finset.mem_filter.mp hb).2
        _ ≤ (N : ℝ) * ζ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : ((Finset.univ.filter fun b : Fin N ↦ clusterOf b ≠ i).card : ℝ) ≤ (N : ℝ) := by
              have hc := Finset.card_le_univ (Finset.univ.filter fun b : Fin N ↦ clusterOf b ≠ i)
              rw [Fintype.card_fin] at hc
              exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg ζ)
    have hζ_le : (N : ℝ) * ζ ^ 2 ≤ (N : ℝ) / (4 * (d : ℝ)) := by
      rw [hζ_sq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hdR]) hN_pos.le
    have halg : 3 * (N : ℝ) / (4 * (d : ℝ)) - (N : ℝ) / (4 * (d : ℝ)) =
        (N : ℝ) / (2 * (d : ℝ)) := by ring
    linarith
  -- Same-cluster overlap lower bound: s(x, y) ≥ 1 - 4 ζ² ≥ 1/2
  have hcluster_s_ge : ∀ i : Fin d, ∀ x ∈ C i, ∀ y ∈ C i, (1 / 2 : ℝ) ≤ sqOverlap (X x) (X y) := by
    intro i x hx y hy
    have hcx : clusterOf x = i := (Finset.mem_filter.mp hx).2
    have hcy : clusterOf y = i := (Finset.mem_filter.mp hy).2
    have htri := sqrt_one_sub_sqOverlap_triangle (hX x) (hX (anc i)) (hX y)
    have h1 : Real.sqrt (1 - sqOverlap (X x) (X (anc i))) ≤ ζ := by
      rw [sqOverlap_comm, ← hcx, ← Real.sqrt_sq hζ_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hcluster_high x])
    have h2 : Real.sqrt (1 - sqOverlap (X (anc i)) (X y)) ≤ ζ := by
      rw [← hcy, ← Real.sqrt_sq hζ_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hcluster_high y])
    have h3 : Real.sqrt (1 - sqOverlap (X x) (X y)) ≤ 2 * ζ := by linarith
    have hsq : 1 - sqOverlap (X x) (X y) ≤ (2 * ζ) ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - sqOverlap (X x) (X y))]) h3
      rwa [Real.sq_sqrt (sub_nonneg.mpr (sqOverlap_le_one (hX x) (hX y)))] at this
    have h4ζ : (2 * ζ) ^ 2 ≤ 1 / 2 := by
      have hrew : (2 * ζ) ^ 2 = 4 * ζ ^ 2 := by ring
      rw [hrew, hζ_sq]
      have hrew2 : 4 * (1 / (4096 * (d : ℝ) ^ 2)) = 1 / (1024 * (d : ℝ) ^ 2) := by ring
      rw [hrew2, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  -- Per-cluster spectral rounding data
  have hcluster_data : ∀ i : Fin d, ∃ (v : EuclideanSpace 𝕜 (Fin d)) (lam : ℝ),
      ‖v‖ = 1 ∧
      0 ≤ (n i : ℝ) - lam ∧
      frobSq (frameOpOn (C i) X) ≤ lam * (n i : ℝ) ∧
      (((n i : ℝ) : 𝕜) • projMatrix v - frameOpOn (C i) X).trace = 0 ∧
      RCLike.re ((S₀ * (((n i : ℝ) : 𝕜) • projMatrix v - frameOpOn (C i) X)).trace) ≤
        2 * ((n i : ℝ) - lam) * (Real.sqrt (d : ℝ) / 2) ∧
      Real.sqrt (frobSq (((n i : ℝ) : 𝕜) • projMatrix v - frameOpOn (C i) X)) ≤
        2 * ((n i : ℝ) - lam) := by
    intro i
    refine cluster_rounding_diff_bounds hd0 (frameOpOn_isHermitian (C i) X) ?_
      hS₀_quad ?_
    · intro v
      rw [quadForm_frameOpOn_re]
      exact Finset.sum_nonneg fun b _ ↦ sqOverlap_nonneg _ _
    · rw [trace_frameOpOn (C i) hX]
      simp [n]
  let v : Fin d → EuclideanSpace 𝕜 (Fin d) := fun i ↦ Classical.choose (hcluster_data i)
  let lam : Fin d → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hcluster_data i))
  have hv_spec : ∀ i : Fin d,
      ‖v i‖ = 1 ∧
      0 ≤ (n i : ℝ) - lam i ∧
      frobSq (frameOpOn (C i) X) ≤ lam i * (n i : ℝ) ∧
      (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X).trace = 0 ∧
      RCLike.re ((S₀ * (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X)).trace) ≤
        2 * ((n i : ℝ) - lam i) * (Real.sqrt (d : ℝ) / 2) ∧
      Real.sqrt (frobSq (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X)) ≤
        2 * ((n i : ℝ) - lam i) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hcluster_data i))
  -- Bound total transverse mass T = ∑ i, (n_i - λ_i) ≤ 4 d M / N
  let M_cl : Fin d → ℝ := fun i ↦
    ∑ x ∈ C i, ∑ y ∈ C i, sqOverlap (X x) (X y) * (1 - sqOverlap (X x) (X y))
  have hM_cl_sum : ∑ i : Fin d, M_cl i ≤ overlapDefect X := by
    have hsplit : overlapDefect X = ∑ i : Fin d, ∑ x ∈ C i,
        ∑ y : Fin N, sqOverlap (X x) (X y) * (1 - sqOverlap (X x) (X y)) := by
      unfold overlapDefect
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun y ↦
      mul_nonneg (sqOverlap_nonneg _ _) (sub_nonneg.mpr (sqOverlap_le_one (hX x) (hX y)))
  have hT_i_le : ∀ i : Fin d, (n i : ℝ) - lam i ≤ 4 * (d : ℝ) * M_cl i / (N : ℝ) := by
    intro i
    have hfrob_eq : frobSq (frameOpOn (C i) X) = ∑ x ∈ C i, ∑ y ∈ C i, sqOverlap (X x) (X y) := by
      rw [frobSq_hermitian_eq_trace_sq (frameOpOn_isHermitian (C i) X), trace_frameOpOn_sq_re]
    have hni_sq : (n i : ℝ) ^ 2 = ∑ _x ∈ C i, ∑ _y ∈ C i, (1 : ℝ) := by
      simp [n, sq]
    have h1 : (n i : ℝ) * ((n i : ℝ) - lam i) ≤ ∑ x ∈ C i, ∑ y ∈ C i, (1 - sqOverlap (X x) (X y)) := by
      have hsub : ∑ x ∈ C i, ∑ y ∈ C i, (1 - sqOverlap (X x) (X y)) =
          (n i : ℝ) ^ 2 - frobSq (frameOpOn (C i) X) := by
        simp_rw [Finset.sum_sub_distrib]
        rw [← hni_sq, ← hfrob_eq]
      rw [hsub]
      linarith [(hv_spec i).2.2.1]
    have h2 : ∑ x ∈ C i, ∑ y ∈ C i, (1 - sqOverlap (X x) (X y)) ≤ 2 * M_cl i := by
      dsimp only [M_cl]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hs := hcluster_s_ge i x hx y hy
      have hs1 := sqOverlap_le_one (hX x) (hX y)
      nlinarith
    have h4 : (N : ℝ) / (2 * (d : ℝ)) * ((n i : ℝ) - lam i) ≤ 2 * M_cl i :=
      (mul_le_mul_of_nonneg_right (hn_ge i) (hv_spec i).2.1).trans (h1.trans h2)
    rw [le_div_iff₀ hN_pos]
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
    have hl : (N : ℝ) / (2 * (d : ℝ)) * ((n i : ℝ) - lam i) * (2 * (d : ℝ)) =
        ((n i : ℝ) - lam i) * (N : ℝ) := by field_simp [hd_pos.ne']
    linarith
  set T : ℝ := ∑ i : Fin d, ((n i : ℝ) - lam i)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ (hv_spec i).2.1
  have hT_le : T ≤ 4 * (d : ℝ) * overlapDefect X / (N : ℝ) := by
    calc
      T ≤ ∑ i : Fin d, 4 * (d : ℝ) * M_cl i / (N : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hT_i_le i
      _ = 4 * (d : ℝ) * (∑ i : Fin d, M_cl i) / (N : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ 4 * (d : ℝ) * overlapDefect X / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_cl_sum (by positivity)) hN_pos.le
  have hT_le_one : T ≤ 1 := by
    have h1 : 4 * (d : ℝ) * overlapDefect X / (N : ℝ) ≤
        4 * (d : ℝ) * ((N : ℝ) / (32768 * (d : ℝ) ^ 3)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_small (by positivity)) hN_pos.le
    have h2 : 4 * (d : ℝ) * ((N : ℝ) / (32768 * (d : ℝ) ^ 3)) / (N : ℝ) =
        1 / (8192 * (d : ℝ) ^ 2) := by
      field_simp [hN_pos.ne', hd_pos.ne']; ring
    have h3 : 1 / (8192 * (d : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith [hT_le.trans h1]
  -- Rounded operator A = ∑ i, n_i P_{v_i} and difference D = A - S
  set A_mat : Matrix (Fin d) (Fin d) 𝕜 := ∑ i : Fin d, ((n i : ℝ) : 𝕜) • projMatrix (v i)
  set D_mat : Matrix (Fin d) (Fin d) 𝕜 := A_mat - frameOp X
  have hD_split : D_mat = ∑ i : Fin d, (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X) := by
    dsimp only [D_mat, A_mat]
    rw [← hframeOp_split, ← Finset.sum_sub_distrib]
  have hD_H : D_mat.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ (frameOp_isHermitian X)
    dsimp only [A_mat]
    have hsum_H : ∀ (s : Finset (Fin d)),
        (∑ i ∈ s, ((n i : ℝ) : 𝕜) • projMatrix (v i)).IsHermitian := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Matrix.isHermitian_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine Matrix.IsHermitian.add ?_ ih
        ext r c
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, projMatrix, Matrix.of_apply,
          smul_eq_mul, star_mul', RCLike.star_def, RCLike.conj_ofReal, starRingEnd_self_apply]
        ring
    exact hsum_H Finset.univ
  have hD_trace : D_mat.trace = 0 := by
    rw [hD_split, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun i _ ↦ (hv_spec i).2.2.2.1
  have hS₀D_le : RCLike.re ((S₀ * D_mat).trace) ≤ Real.sqrt (d : ℝ) * T := by
    rw [hD_split, Finset.mul_sum, Matrix.trace_sum, map_sum]
    calc
      ∑ i : Fin d, RCLike.re ((S₀ * (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X)).trace)
        ≤ ∑ i : Fin d, 2 * ((n i : ℝ) - lam i) * (Real.sqrt (d : ℝ) / 2) :=
          Finset.sum_le_sum fun i _ ↦ (hv_spec i).2.2.2.2.1
      _ = Real.sqrt (d : ℝ) * T := by
          dsimp only [T]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hDfrob_le : frobSq D_mat ≤ 4 * T ^ 2 := by
    have htri := sqrt_frobSq_sum_le Finset.univ
      (fun i : Fin d ↦ ((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X)
    rw [← hD_split] at htri
    have hsum : ∑ i : Fin d,
        Real.sqrt (frobSq (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X)) ≤ 2 * T := by
      calc
        ∑ i : Fin d, Real.sqrt (frobSq (((n i : ℝ) : 𝕜) • projMatrix (v i) - frameOpOn (C i) X))
          ≤ ∑ i : Fin d, 2 * ((n i : ℝ) - lam i) :=
            Finset.sum_le_sum fun i _ ↦ (hv_spec i).2.2.2.2.2
        _ = 2 * T := by rw [Finset.mul_sum]
    have hle : Real.sqrt (frobSq D_mat) ≤ 2 * T := htri.trans hsum
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (frobSq D_mat)]) hle
    rw [Real.sq_sqrt (frobSq_nonneg D_mat)] at hsq
    linarith
  -- Lower bound on tr(A²) ≥ ∑ n_i² ≥ B(d, N)
  have hA_sq_ge : balancedEnergy d N ≤ RCLike.re ((A_mat * A_mat).trace) := by
    have htr : RCLike.re ((A_mat * A_mat).trace) =
        ∑ i : Fin d, ∑ j : Fin d, (n i : ℝ) * (n j : ℝ) * sqOverlap (v i) (v j) := by
      dsimp only [A_mat]
      rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        trace_projMatrix_mul]
      simp only [smul_eq_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, ← mul_assoc]
    rw [htr]
    have hdiag : ∑ i : Fin d, (n i : ℝ) ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, (n i : ℝ) * (n j : ℝ) * sqOverlap (v i) (v j) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin d ↦ (n i : ℝ) * (n j : ℝ) * sqOverlap (v i) (v j))
        (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sqOverlap_nonneg _ _))
        (Finset.mem_univ i)
      rw [sqOverlap_self (hv_spec i).1, mul_one, ← sq] at hsingle
      exact hsingle
    have hbal : balancedEnergy d N ≤ ∑ i : Fin d, (n i : ℝ) ^ 2 := by
      unfold balancedEnergy
      exact_mod_cast sum_sq_ge_balancedEnergyNat hd0 n hn_sum
    exact hbal.trans hdiag
  -- Centered trace expansion: tr(A²) - tr(S²) = 2 tr(S₀ D) + ‖D‖_F²
  have hexp_trace :
      RCLike.re ((A_mat * A_mat).trace) - framePotential 2 X =
      2 * RCLike.re ((S₀ * D_mat).trace) + frobSq D_mat := by
    have hA_eq : A_mat = frameOp X + D_mat := by dsimp only [D_mat]; abel
    have hmul : A_mat * A_mat = frameOp X * frameOp X + frameOp X * D_mat +
        D_mat * frameOp X + D_mat * D_mat := by
      conv_lhs => rw [hA_eq]
      rw [add_mul, mul_add, mul_add]; abel
    have hcomm : (D_mat * frameOp X).trace = (frameOp X * D_mat).trace :=
      Matrix.trace_mul_comm D_mat (frameOp X)
    have hSD_eq : (frameOp X * D_mat).trace = (S₀ * D_mat).trace := by
      have hS_eq : frameOp X = S₀ + ((N : 𝕜) / (d : 𝕜)) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
        dsimp only [S₀]; abel
      conv_lhs => rw [hS_eq]
      rw [add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        hD_trace, smul_zero, add_zero]
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcomm, hSD_eq]
    simp only [map_add, trace_frameOp_sq_re X, ← frobSq_hermitian_eq_trace_sq hD_H]
    ring
  -- Final assembly
  have h1 : balancedEnergy d N - framePotential 2 X ≤ 2 * Real.sqrt (d : ℝ) * T + 4 * T ^ 2 := by
    linarith only [hA_sq_ge, hexp_trace, hS₀D_le, hDfrob_le]
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    calc
      Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hdR])
      _ = (d : ℝ) := Real.sqrt_sq hd_pos.le
  have hT2_le_T : T ^ 2 ≤ T := by nlinarith only [hT_nn, hT_le_one]
  have h2 : 2 * Real.sqrt (d : ℝ) * T + 4 * T ^ 2 ≤ (2 * (d : ℝ) + 4) * T := by
    nlinarith only [hsqrt_le_d, hT_nn, hT2_le_T]
  have h3 : (2 * (d : ℝ) + 4) * T ≤ (2 * (d : ℝ) + 4) * (4 * (d : ℝ) * overlapDefect X / (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hT_le (by positivity)
  have hcoeff : (2 * (d : ℝ) + 4) * (4 * (d : ℝ)) ≤ 8192 * (d : ℝ) ^ 4 := by
    have hd2 : 4 ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
    nlinarith only [hdR, hd2]
  have h4 : (2 * (d : ℝ) + 4) * (4 * (d : ℝ) * overlapDefect X / (N : ℝ)) ≤
      8192 * (d : ℝ) ^ 4 * overlapDefect X / (N : ℝ) := by
    have hrew : (2 * (d : ℝ) + 4) * (4 * (d : ℝ) * overlapDefect X / (N : ℝ)) =
        ((2 * (d : ℝ) + 4) * (4 * (d : ℝ))) * overlapDefect X / (N : ℝ) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hM_nn) hN_pos.le
  exact (h1.trans h2).trans (h3.trans h4)

end TruthMines.Results.RepeatedFrameMinimizers
