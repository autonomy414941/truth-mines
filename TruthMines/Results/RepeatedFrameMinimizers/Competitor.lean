module

public import TruthMines.Results.RepeatedFrameMinimizers.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Regular Simplex + Orthonormal Basis Tight Competitor (Second Part of the Main Theorem)

This module proves `simplex_tight_frame_competitor : SimplexTightFrameCompetitorStatement` and its
polymorphic `[RCLike 𝕜]` corollary `simplex_tight_frame_competitor_over`
(second part of `experiments/repeated-frame-minimizers/README.md`):

For `d ≥ 2`, `0 < r < d`, `r ≤ k`, `N = k d + r`, `0 < p < 2`, and
`(2 - p) N ≤ (d - r) / (4 d (d + 1))`, there exists a real unit configuration
`X : Fin N → EuclideanSpace ℝ (Fin d)` (and hence via `embedRealConfig` also a complex one)
satisfying `F_p(X) ≤ B(d, N) - Δ(d, N) / 2`.

Proof outline:
1. Construct a regular unit simplex `w : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` by centering and
   normalizing the coordinate vectors in the zero-sum hyperplane `H ⊂ ℝ^{d+1}` and transporting via
   `stdOrthonormalBasis ℝ H`; it satisfies `∑ a, sqOverlap (w a) v = ((d + 1) / d) ‖v‖²`.
2. Combine `k - r` copies of the standard orthonormal basis of `ℝ^d` and `r` copies of `w` into a
   tight `N`-vector configuration `X` with `F_2(X) = N² / d = B - Δ`.
3. Prove the elementary inequality `t ^ p - t ^ 2 ≤ 2 - p` for `t ∈ [0, 1]` and `p ∈ [1, 2]`
   directly from `Real.add_one_le_exp` and `Real.log_le_sub_one_of_pos`.
4. Pairs of two basis vectors contribute `0` to `F_p(X) - F_2(X)`, and at most `2 r (d + 1) N`
   ordered pairs involve a simplex vector, yielding `F_p(X) - F_2(X) ≤ 2 r (d + 1) N (2 - p) ≤ Δ / 2`.
-/

open scoped BigOperators RealInnerProductSpace

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

/-! ### Elementary upper bound `t^p - t^2 ≤ 2 - p` for `t ∈ [0, 1]` and `p ∈ [1, 2]` -/

lemma rpow_sub_sq_le_two_sub {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    t ^ p - t ^ (2 : ℕ) ≤ 2 - p := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [Real.zero_rpow hp_pos.ne', zero_pow (by norm_num : 2 ≠ 0), sub_self]
    linarith
  · set δ : ℝ := 2 - p
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
    have h2_eq : t ^ (2 : ℕ) = t ^ p * t ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht_pos]
      congr 1
      dsimp only [δ]
      norm_num
    have h1_sub : 1 - t ^ δ ≤ δ * (t⁻¹ - 1) := by
      rw [Real.rpow_def_of_pos ht_pos]
      have hexp : Real.log t * δ + 1 ≤ Real.exp (Real.log t * δ) := by
        simpa [add_comm] using Real.add_one_le_exp (Real.log t * δ)
      have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hlog
      have hmul : δ * (-Real.log t) ≤ δ * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog hδ0
      have hmul_eq : δ * (-Real.log t) = -(Real.log t * δ) := by ring
      linarith
    have htp_le : t ^ p ≤ t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hp1
    have h1_sub_nn : 0 ≤ 1 - t ^ δ := by
      have hle1 : t ^ δ ≤ 1 := Real.rpow_le_one ht_pos.le ht1 hδ0
      linarith
    have hinv_ge : 0 ≤ t⁻¹ - 1 := by
      have : 1 ≤ t⁻¹ := one_le_inv₀ ht_pos |>.mpr ht1
      linarith
    have hprod : t ^ p * (1 - t ^ δ) ≤ t * (δ * (t⁻¹ - 1)) :=
      mul_le_mul htp_le h1_sub h1_sub_nn ht_pos.le
    have hsimp : t * (δ * (t⁻¹ - 1)) = δ * (1 - t) := by
      field_simp [ht_pos.ne']
    have hfin : δ * (1 - t) ≤ δ := by nlinarith
    calc
      t ^ p - t ^ (2 : ℕ) = t ^ p * (1 - t ^ δ) := by rw [h2_eq]; ring
      _ ≤ t * (δ * (t⁻¹ - 1)) := hprod
      _ = δ * (1 - t) := hsimp
      _ ≤ δ := hfin

/-! ### Regular unit simplex in `EuclideanSpace ℝ (Fin d)` -/

/-- Existence of a regular unit simplex of `d + 1` vectors in `ℝ^d` forming a tight frame with
frame constant `(d + 1) / d`. -/
lemma exists_regular_unit_simplex {d : ℕ} (hd : 0 < d) :
    ∃ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ a : Fin (d + 1), ‖w a‖ = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        ∑ a : Fin (d + 1), sqOverlap (w a) v = (((d : ℝ) + 1) / (d : ℝ)) * ‖v‖ ^ 2) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1R : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let E₁ := EuclideanSpace ℝ (Fin (d + 1))
  let ones : E₁ := WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : E₁ ↦ x.ofLp ⟨0, Nat.succ_pos d⟩) h
    simp [ones] at h0
  let L : Submodule ℝ E₁ := Submodule.span ℝ ({ones} : Set E₁)
  let H : Submodule ℝ E₁ := Lᗮ
  have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton hones_ne
  have hH_dim : Module.finrank ℝ H = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [hL_dim, finrank_euclideanSpace_fin] at hsum
    dsimp only [H]
    omega
  let bH : OrthonormalBasis (Fin d) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hH_dim)
  let Φ : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := bH.repr
  set c : ℝ := Real.sqrt (((d : ℝ) + 1) / (d : ℝ))
  have hc_sq : c ^ 2 = ((d : ℝ) + 1) / (d : ℝ) := Real.sq_sqrt (by positivity)
  let u : Fin (d + 1) → E₁ := fun a ↦
    WithLp.toLp 2 (fun j : Fin (d + 1) ↦ c * ((if j = a then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1)))
  have hu_sum_zero : ∀ a : Fin (d + 1), ∑ j : Fin (d + 1), (u a).ofLp j = 0 := by
    intro a
    simp only [u, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hd1R.ne']
    ring
  have hu_mem : ∀ a : Fin (d + 1), u a ∈ H := by
    intro a
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨t, rfl⟩
    rw [inner_smul_left]
    have h0 : @inner ℝ _ _ ones (u a) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simpa [ones] using hu_sum_zero a
    rw [h0, mul_zero]
  have hu_norm : ∀ a : Fin (d + 1), ‖u a‖ = 1 := by
    intro a
    have hsq : ‖u a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [u, Pi.star_apply, star_trivial]
      have hterm : ∀ j : Fin (d + 1),
          (c * ((if j = a then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1))) *
            (c * ((if j = a then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1))) =
          c ^ 2 * ((if j = a then (1 : ℝ) else 0) -
            2 / ((d : ℝ) + 1) * (if j = a then (1 : ℝ) else 0) +
            1 / ((d : ℝ) + 1) ^ 2) := by
        intro j
        by_cases hja : j = a
        · simp only [hja, ↓reduceIte]; field_simp [hd1R.ne']; ring
        · simp only [hja, ↓reduceIte]; field_simp [hd1R.ne']; ring
      simp_rw [hterm]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      rw [hc_sq]
      field_simp [hdR.ne', hd1R.ne']
      ring
    nlinarith [norm_nonneg (u a)]
  have hH_sum_zero : ∀ y : H, ∑ j : Fin (d + 1), y.1.ofLp j = 0 := by
    intro y
    have h0 := y.2 ones (Submodule.subset_span (Set.mem_singleton ones))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
    simpa [ones] using h0
  have hu_inner : ∀ (a : Fin (d + 1)) (y : H), @inner ℝ _ _ (u a) y.1 = c * y.1.ofLp a := by
    intro a y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [u, Pi.star_apply, star_trivial]
    have hterm : ∀ j : Fin (d + 1),
        y.1.ofLp j * (c * ((if j = a then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1))) =
        (if j = a then c * y.1.ofLp a else 0) - (c / ((d : ℝ) + 1)) * y.1.ofLp j := by
      intro j
      by_cases hja : j = a
      · subst hja; simp only [↓reduceIte]; ring
      · simp only [hja, ↓reduceIte]; ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hH_sum_zero y, mul_zero, sub_zero]
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun a ↦ Φ ⟨u a, hu_mem a⟩
  refine ⟨w, ?_, ?_⟩
  · intro a
    dsimp only [w]
    rw [LinearIsometryEquiv.norm_map]
    exact hu_norm a
  · intro v
    let y : H := Φ.symm v
    have hvy : Φ y = v := Φ.apply_symm_apply v
    have hnorm_y : ‖y.1‖ = ‖v‖ := by
      calc
        ‖y.1‖ = ‖y‖ := rfl
        _ = ‖Φ y‖ := (LinearIsometryEquiv.norm_map Φ y).symm
        _ = ‖v‖ := by rw [hvy]
    have hterm : ∀ a : Fin (d + 1), sqOverlap (w a) v = c ^ 2 * (y.1.ofLp a) ^ 2 := by
      intro a
      unfold sqOverlap
      rw [← hvy]
      dsimp only [w]
      rw [LinearIsometryEquiv.inner_map_map]
      change ‖@inner ℝ _ _ (u a) y.1‖ ^ 2 = c ^ 2 * (y.1.ofLp a) ^ 2
      rw [hu_inner a y, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hc_sq]
    have hnorm_sq : ∑ a : Fin (d + 1), (y.1.ofLp a) ^ 2 = ‖y.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [sq]
    rw [hnorm_sq, hnorm_y]

/-! ### Proof of the second part of the main theorem -/

/-- **Simplex–basis tight-frame competitor**: for `d ≥ 2`, `0 < r < d`, `r ≤ k`, `N = k d + r`,
`0 < p < 2`, and `(2 - p) N ≤ (d - r) / (4 d (d + 1))`, there exists a real unit configuration `X`
in `ℝ^d` with `F_p(X) ≤ B(d, N) - Δ(d, N) / 2`. -/
theorem simplex_tight_frame_competitor : SimplexTightFrameCompetitorStatement := by
  intro d k r hd hr0 hrd hrk p hp0 hp2
  dsimp only
  intro hδN
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set N : ℕ := k * d + r
  have hN_pos_nat : 0 < N := by dsimp only [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN_split : (k - r) * d + r * (d + 1) = N := by
    dsimp only [N]
    zify [hrk]
    ring
  set A_size : ℕ := (k - r) * d
  obtain ⟨w, hw_norm, hw_tight⟩ := exists_regular_unit_simplex hd0
  let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.basisFun (Fin d) ℝ
  -- Configuration X: first (k - r) d vectors are (k - r) copies of e, remaining r (d + 1) are r copies of w
  let X : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦
    if i.1 < A_size then e ⟨i.1 % d, Nat.mod_lt _ hd0⟩
    else w ⟨(i.1 - A_size) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  have hX_unit : IsUnitConfig X := by
    intro i
    dsimp only [X]
    split_ifs
    · exact e.orthonormal.1 _
    · exact hw_norm _
  -- Split indices into basis block A and simplex block C
  let A_idx : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < A_size
  let C_idx : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ¬ (i.1 < A_size)
  have hAC_disj : Disjoint A_idx C_idx := by
    rw [Finset.disjoint_left]
    intro i hA hC
    exact (Finset.mem_filter.mp hC).2 (Finset.mem_filter.mp hA).2
  have hAC_union : A_idx ∪ C_idx = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A_idx, C_idx]
    exact em (i.1 < A_size)
  have hA_card : A_idx.card = A_size := by
    have hbij : A_idx.card = (Finset.univ : Finset (Fin A_size)).card := by
      refine Finset.card_bij
        (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin A_size))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
      intro q _
      refine ⟨⟨q.1, lt_of_lt_of_le q.2 (by omega)⟩, ?_, Fin.ext rfl⟩
      simp [A_idx, q.2]
    simpa [Fintype.card_fin] using hbij
  have hC_card : C_idx.card = r * (d + 1) := by
    have htot := Finset.card_union_of_disjoint hAC_disj
    rw [hAC_union, Finset.card_univ, Fintype.card_fin, hA_card] at htot
    omega
  -- Tightness of X: ∑ i, sqOverlap (X i) v = (N / d) ‖v‖²
  have hA_tight : ∀ v : EuclideanSpace ℝ (Fin d),
      ∑ i ∈ A_idx, sqOverlap (X i) v = ((k - r : ℕ) : ℝ) * ‖v‖ ^ 2 := by
    intro v
    have hfib : ∑ i ∈ A_idx, sqOverlap (X i) v =
        ∑ m : Fin d, ∑ i ∈ A_idx.filter (fun i : Fin N ↦ i.1 % d = m.1), sqOverlap (X i) v := by
      have := Finset.sum_fiberwise_of_maps_to
        (s := A_idx) (t := (Finset.univ : Finset (Fin d)))
        (g := fun i : Fin N ↦ (⟨i.1 % d, Nat.mod_lt _ hd0⟩ : Fin d))
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ sqOverlap (X i) v)
      rw [← this]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [Fin.ext_iff]
    rw [hfib]
    have hcard_m : ∀ m : Fin d, (A_idx.filter fun i : Fin N ↦ i.1 % d = m.1).card = k - r := by
      intro m
      have hbij : (A_idx.filter fun i : Fin N ↦ i.1 % d = m.1).card =
          (Finset.univ : Finset (Fin (k - r))).card := by
        refine Finset.card_bij
          (fun i hi ↦ (⟨i.1 / d, by
            have hiA : i.1 < A_size := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            exact (Nat.div_lt_iff_lt_mul hd0).mpr hiA⟩ : Fin (k - r)))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ heq
          have hm₁ : i₁.1 % d = m.1 := (Finset.mem_filter.mp hi₁).2
          have hm₂ : i₂.1 % d = m.1 := (Finset.mem_filter.mp hi₂).2
          have hdiv : i₁.1 / d = i₂.1 / d := by simpa using congrArg Fin.val heq
          apply Fin.ext
          have h1 := Nat.div_add_mod i₁.1 d
          have h2 := Nat.div_add_mod i₂.1 d
          rw [hdiv, hm₁] at h1
          rw [hm₂] at h2
          omega
        · intro q _
          have hltA : q.1 * d + m.1 < A_size := by
            dsimp only [A_size]
            have hq1 : q.1 + 1 ≤ k - r := q.2
            have hmul : (q.1 + 1) * d ≤ (k - r) * d := Nat.mul_le_mul_right d hq1
            have hm : m.1 < d := m.2
            nlinarith
          refine ⟨⟨q.1 * d + m.1, lt_of_lt_of_le hltA (by omega)⟩, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, hltA⟩, ?_⟩
            dsimp only
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]
          · apply Fin.ext
            dsimp only
            rw [Nat.mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt m.2, add_zero]
      simpa [Fintype.card_fin] using hbij
    have hinner : ∀ m : Fin d,
        ∑ i ∈ A_idx.filter (fun i : Fin N ↦ i.1 % d = m.1), sqOverlap (X i) v =
        ((k - r : ℕ) : ℝ) * sqOverlap (e m) v := by
      intro m
      have hcongr : ∀ i ∈ A_idx.filter (fun i : Fin N ↦ i.1 % d = m.1),
          sqOverlap (X i) v = sqOverlap (e m) v := by
        intro i hi
        have hiA : i.1 < A_size := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hm : i.1 % d = m.1 := (Finset.mem_filter.mp hi).2
        have hfin : (⟨i.1 % d, Nat.mod_lt _ hd0⟩ : Fin d) = m := Fin.ext hm
        simp only [X, hiA, ↓reduceIte, hfin]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_m m, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hparseval : ∑ m : Fin d, sqOverlap (e m) v = ‖v‖ ^ 2 := by
      simpa [sqOverlap] using e.sum_sq_norm_inner_right v
    rw [hparseval]
  have hC_tight : ∀ v : EuclideanSpace ℝ (Fin d),
      ∑ i ∈ C_idx, sqOverlap (X i) v = (r : ℝ) * ((((d : ℝ) + 1) / (d : ℝ)) * ‖v‖ ^ 2) := by
    intro v
    have hfib : ∑ i ∈ C_idx, sqOverlap (X i) v =
        ∑ a : Fin (d + 1),
          ∑ i ∈ C_idx.filter (fun i : Fin N ↦ (i.1 - A_size) % (d + 1) = a.1), sqOverlap (X i) v := by
      have := Finset.sum_fiberwise_of_maps_to
        (s := C_idx) (t := (Finset.univ : Finset (Fin (d + 1))))
        (g := fun i : Fin N ↦ (⟨(i.1 - A_size) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ sqOverlap (X i) v)
      rw [← this]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [Fin.ext_iff]
    rw [hfib]
    have hcard_a : ∀ a : Fin (d + 1),
        (C_idx.filter fun i : Fin N ↦ (i.1 - A_size) % (d + 1) = a.1).card = r := by
      intro a
      have hbij : (C_idx.filter fun i : Fin N ↦ (i.1 - A_size) % (d + 1) = a.1).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij
          (fun i hi ↦ (⟨(i.1 - A_size) / (d + 1), by
            have hiC : ¬ (i.1 < A_size) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hlt : i.1 - A_size < r * (d + 1) := by omega
            exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mpr hlt⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ heq
          have hi₁C : A_size ≤ i₁.1 := Nat.le_of_not_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
          have hi₂C : A_size ≤ i₂.1 := Nat.le_of_not_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
          have hm₁ : (i₁.1 - A_size) % (d + 1) = a.1 := (Finset.mem_filter.mp hi₁).2
          have hm₂ : (i₂.1 - A_size) % (d + 1) = a.1 := (Finset.mem_filter.mp hi₂).2
          have hdiv : (i₁.1 - A_size) / (d + 1) = (i₂.1 - A_size) / (d + 1) := by
            simpa using congrArg Fin.val heq
          apply Fin.ext
          have h1 := Nat.div_add_mod (i₁.1 - A_size) (d + 1)
          have h2 := Nat.div_add_mod (i₂.1 - A_size) (d + 1)
          rw [hdiv, hm₁] at h1
          rw [hm₂] at h2
          omega
        · intro q _
          have hltC : q.1 * (d + 1) + a.1 < r * (d + 1) := by
            have hq1 : q.1 + 1 ≤ r := q.2
            have hmul : (q.1 + 1) * (d + 1) ≤ r * (d + 1) := Nat.mul_le_mul_right (d + 1) hq1
            have ha : a.1 < d + 1 := a.2
            nlinarith
          refine ⟨⟨A_size + (q.1 * (d + 1) + a.1), by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
            dsimp only
            rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
          · apply Fin.ext
            dsimp only
            rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos d),
              Nat.div_eq_of_lt a.2, add_zero]
      simpa [Fintype.card_fin] using hbij
    have hinner : ∀ a : Fin (d + 1),
        ∑ i ∈ C_idx.filter (fun i : Fin N ↦ (i.1 - A_size) % (d + 1) = a.1), sqOverlap (X i) v =
        (r : ℝ) * sqOverlap (w a) v := by
      intro a
      have hcongr : ∀ i ∈ C_idx.filter (fun i : Fin N ↦ (i.1 - A_size) % (d + 1) = a.1),
          sqOverlap (X i) v = sqOverlap (w a) v := by
        intro i hi
        have hiC : ¬ (i.1 < A_size) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have ha : (i.1 - A_size) % (d + 1) = a.1 := (Finset.mem_filter.mp hi).2
        have hfin : (⟨(i.1 - A_size) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d + 1)) = a :=
          Fin.ext ha
        simp only [X, hiC, ↓reduceIte, hfin]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_a a, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [hw_tight v]
  have hX_tight : ∀ v : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin N, sqOverlap (X i) v = ((N : ℝ) / (d : ℝ)) * ‖v‖ ^ 2 := by
    intro v
    rw [← hAC_union, Finset.sum_union hAC_disj, hA_tight v, hC_tight v]
    have hN_cast : ((N : ℝ)) = ((k - r : ℕ) : ℝ) * (d : ℝ) + (r : ℝ) * ((d : ℝ) + 1) := by
      exact_mod_cast hN_split.symm
    rw [hN_cast]
    field_simp [hd_pos.ne']
  -- F_2(X) = N² / d = B - Δ
  have hF2_eq : framePotential 2 X = (N : ℝ) ^ 2 / (d : ℝ) := by
    rw [framePotential_two_eq_sum_sqOverlap, Finset.sum_comm]
    have hinner : ∀ j : Fin N, ∑ i : Fin N, sqOverlap (X i) (X j) = (N : ℝ) / (d : ℝ) := by
      intro j
      rw [hX_tight (X j), hX_unit j, one_pow, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Check 1 ≤ p (since δ = 2 - p ≤ (d - r) / (4 d (d + 1) N) ≤ 1)
  have hδ_le_one : 2 - p ≤ 1 := by
    have h1 : (2 - p) * (N : ℝ) ≤ (d : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) := by
      have hsub : ((d - r : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d r
      exact hδN.trans (div_le_div_of_nonneg_right hsub (by positivity))
    have h2 : (d : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
    nlinarith
  have hp1 : 1 ≤ p := by linarith
  -- Compare F_p(X) - F_2(X) pair by pair
  have hpair_zero : ∀ i ∈ A_idx, ∀ j ∈ A_idx,
      ‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ) = 0 := by
    intro i hi j hj
    have hiA : i.1 < A_size := (Finset.mem_filter.mp hi).2
    have hjA : j.1 < A_size := (Finset.mem_filter.mp hj).2
    simp only [X, hiA, hjA, ↓reduceIte]
    by_cases hij : (⟨i.1 % d, Nat.mod_lt _ hd0⟩ : Fin d) = ⟨j.1 % d, Nat.mod_lt _ hd0⟩
    · rw [hij, orthonormal_iff_ite.mp e.orthonormal]
      simp [Real.one_rpow]
    · rw [orthonormal_iff_ite.mp e.orthonormal]
      simp [hij, Real.zero_rpow hp0.ne']
  have hpair_le : ∀ i j : Fin N,
      ‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ) ≤ 2 - p := fun i j ↦
    rpow_sub_sq_le_two_sub (norm_nonneg _) (norm_inner_le_one (hX_unit i) (hX_unit j)) hp1 hp2.le
  have hdiff_le : framePotential p X - framePotential 2 X ≤
      2 * (r : ℝ) * ((d : ℝ) + 1) * (N : ℝ) * (2 - p) := by
    rw [framePotential, framePotential_two_eq_sum_sqOverlap]
    unfold sqOverlap
    have hsub_eq :
        (∑ i : Fin N, ∑ j : Fin N, ‖@inner ℝ _ _ (X i) (X j)‖ ^ p) -
        (∑ i : Fin N, ∑ j : Fin N, ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ)) =
        ∑ i : Fin N, ∑ j : Fin N,
          (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ)) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub_eq]
    -- Split outer sum into A_idx and C_idx, and inner sum on A_idx into A_idx and C_idx
    have hsplit :
        (∑ i : Fin N, ∑ j : Fin N,
          (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))) =
        (∑ i ∈ A_idx, ∑ j ∈ C_idx,
          (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))) +
        (∑ i ∈ C_idx, ∑ j : Fin N,
          (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))) := by
      have houter : (∑ i ∈ (Finset.univ : Finset (Fin N)),
          ∑ j : Fin N, (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))) =
          (∑ i ∈ A_idx, ∑ j : Fin N, (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))) +
          (∑ i ∈ C_idx, ∑ j : Fin N, (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))) := by
        rw [← Finset.sum_union hAC_disj, hAC_union]
      rw [houter]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hAC_union, Finset.sum_union hAC_disj,
        Finset.sum_eq_zero (fun j hj ↦ hpair_zero i hi j hj), zero_add]
    rw [hsplit]
    have hpartA :
        ∑ i ∈ A_idx, ∑ j ∈ C_idx,
          (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ)) ≤
        (A_idx.card : ℝ) * (C_idx.card : ℝ) * (2 - p) := by
      calc
        ∑ i ∈ A_idx, ∑ j ∈ C_idx,
            (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))
          ≤ ∑ _i ∈ A_idx, ∑ _j ∈ C_idx, (2 - p) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
        _ = (A_idx.card : ℝ) * (C_idx.card : ℝ) * (2 - p) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hpartC :
        ∑ i ∈ C_idx, ∑ j : Fin N,
          (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ)) ≤
        (C_idx.card : ℝ) * (N : ℝ) * (2 - p) := by
      calc
        ∑ i ∈ C_idx, ∑ j : Fin N,
            (‖@inner ℝ _ _ (X i) (X j)‖ ^ p - ‖@inner ℝ _ _ (X i) (X j)‖ ^ (2 : ℕ))
          ≤ ∑ _i ∈ C_idx, ∑ _j : Fin N, (2 - p) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
        _ = (C_idx.card : ℝ) * (N : ℝ) * (2 - p) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hA_le_N : (A_idx.card : ℝ) ≤ (N : ℝ) := by
      rw [hA_card]
      exact_mod_cast (by omega : A_size ≤ N)
    have hC_cast : (C_idx.card : ℝ) = (r : ℝ) * ((d : ℝ) + 1) := by
      rw [hC_card]; push_cast; ring
    have hcomb : (A_idx.card : ℝ) * (C_idx.card : ℝ) * (2 - p) +
        (C_idx.card : ℝ) * (N : ℝ) * (2 - p) ≤
        2 * (r : ℝ) * ((d : ℝ) + 1) * (N : ℝ) * (2 - p) := by
      rw [hC_cast]
      have hterm : (A_idx.card : ℝ) * ((r : ℝ) * ((d : ℝ) + 1)) * (2 - p) ≤
          (N : ℝ) * ((r : ℝ) * ((d : ℝ) + 1)) * (2 - p) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA_le_N (by positivity)) (by linarith)
      linarith
    linarith
  -- Conclude F_p(X) ≤ B - Δ / 2
  have hmod : N % d = r := by
    dsimp only [N]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrd]
  have hΔ_eq : residueGap d N = (r : ℝ) * ((d - r : ℕ) : ℝ) / (d : ℝ) := by
    unfold residueGap
    rw [hmod]
    push_cast
    rfl
  have hstep : 2 * (r : ℝ) * ((d : ℝ) + 1) * (N : ℝ) * (2 - p) ≤ residueGap d N / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hδN (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) * ((d : ℝ) + 1))
    have hl : 2 * (r : ℝ) * ((d : ℝ) + 1) * ((2 - p) * (N : ℝ)) =
        2 * (r : ℝ) * ((d : ℝ) + 1) * (N : ℝ) * (2 - p) := by ring
    have hr_rhs : 2 * (r : ℝ) * ((d : ℝ) + 1) * (((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1))) =
        residueGap d N / 2 := by
      rw [hΔ_eq]
      field_simp [hd_pos.ne', (by linarith : (d : ℝ) + 1 ≠ 0)]
      ring
    linarith
  have hB_eq : balancedEnergy d N = (N : ℝ) ^ 2 / (d : ℝ) + residueGap d N :=
    balancedEnergy_eq_div_add_residueGap hd0
  exact ⟨X, hX_unit, by linarith⟩

/-- Polymorphic `[RCLike 𝕜]` corollary of `simplex_tight_frame_competitor`, obtained by embedding
the real simplex–basis competitor isometrically into `EuclideanSpace 𝕜 (Fin d)` via
`embedRealConfig`. -/
theorem simplex_tight_frame_competitor_over (𝕜 : Type*) [RCLike 𝕜] :
    SimplexTightFrameCompetitorOverStatement 𝕜 := by
  intro d k r hd hr0 hrd hrk p hp0 hp2
  dsimp only
  intro hδN
  obtain ⟨X, hX_unit, hX_le⟩ := simplex_tight_frame_competitor hd hr0 hrd hrk hp0 hp2 hδN
  exact ⟨embedRealConfig 𝕜 X, isUnitConfig_embedRealConfig hX_unit,
    by rwa [framePotential_embedRealConfig]⟩

end TruthMines.Results.RepeatedFrameMinimizers
