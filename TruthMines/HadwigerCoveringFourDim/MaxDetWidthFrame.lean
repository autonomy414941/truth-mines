module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TruthMines.HadwigerCoveringFourDim.SkeletonFacetFilling

/-!
# Extreme Maximum-Determinant Width Frames in Four Dimensions

For any compact convex body `K₀ ⊆ ℝ^4` with nonempty interior:

1. **Compactness of the difference-body polar (`diffPolar_isCompact`)**:
   `DiffPolar K₀ = {u ∈ ℝ^4 | ∀ x ∈ K₀, ∀ y ∈ K₀, |u · (x - y)| ≤ 1}` is compact, convex, and
   contains four linearly independent vectors with strictly positive determinant.
2. **Existence of an extreme maximum-determinant frame (`exists_extreme_maxDet_frame`)**:
   Maximizing `|det(u_0, u_1, u_2, u_3)|` over `(DiffPolar K₀)^4` and then sequentially
   maximizing `∑_k u_{r, k}^2` on each optimal cofactor slice produces a maximum-determinant
   frame whose four rows are midpoint-extreme points of `DiffPolar K₀` (via the parallelogram
   identity, with no external Krein–Milman dependency).
3. **Affine normalization with four unit chords and non-exceptional lower facets
   (`exists_normalized_maxDet_body`)**:
   An invertible affine equivalence `T : ℝ^4 ≃ᵃ[ℝ] ℝ^4` maps `K₀` onto `K = T '' K₀ ⊆ [0, 1]^4`
   such that:
   - `K` contains four axis-parallel unit chords `[a_k, a_k + e_k] ⊆ K` (proved via elementary
     quadratic closest-point separation on `K - K`),
   - every 4-tuple in `DiffPolar K` satisfies `|det| ≤ 1`,
   - every standard basis vector `e_k` is midpoint-extreme in `DiffPolar K`,
   - no opposite pair of facets `{x_k = 0}` and `{x_k = 1}` is simultaneously exceptional
     (`not_both_opposite_facets_exceptional`), and after reflecting coordinates where needed,
     all four lower facets `{x_k = 0}` are non-exceptional!
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set Metric
open scoped BigOperators Matrix

/-- The polar `(K - K)^o` of the difference body `K - K`. -/
def DiffPolar (K : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {u | ∀ x ∈ K, ∀ y ∈ K, |∑ k : Fin 4, u k * (x k - y k)| ≤ 1}

theorem stdBasis_mem_diffPolar_of_unitCube {K : Set (Fin 4 → ℝ)}
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) (i : Fin 4) :
    stdBasis i ∈ DiffPolar K := by
  intro x hx y hy
  have hterm : (∑ k : Fin 4, stdBasis i k * (x k - y k)) = x i - y i := by
    dsimp [stdBasis]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hterm, abs_le]
  have hxi := hcube x hx i
  have hyi := hcube y hy i
  exact ⟨by linarith, by linarith⟩

theorem diffPolar_isClosed (K : Set (Fin 4 → ℝ)) : IsClosed (DiffPolar K) := by
  have hEq : DiffPolar K =
      ⋂ x : Fin 4 → ℝ, ⋂ (_ : x ∈ K), ⋂ y : Fin 4 → ℝ, ⋂ (_ : y ∈ K),
        {u : Fin 4 → ℝ | |∑ k : Fin 4, u k * (x k - y k)| ≤ 1} := by
    ext u; simp [DiffPolar]
  rw [hEq]
  refine isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  refine isClosed_le (Continuous.abs ?_) continuous_const
  exact continuous_finsetSum Finset.univ fun k _ =>
    (continuous_apply k).mul continuous_const

theorem diffPolar_isCompact {K : Set (Fin 4 → ℝ)} (hint : (interior K).Nonempty) :
    IsCompact (DiffPolar K) := by
  obtain ⟨o, ho⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ho)
  have hK_ho : o ∈ K := interior_subset ho
  have hbnd : Bornology.IsBounded (DiffPolar K) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 / ε, fun u hu => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    let p : Fin 4 → ℝ := o + (ε / 2) • stdBasis i
    have hpK : p ∈ K := by
      apply interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro k
      simp only [p, stdBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq,
        add_sub_cancel_left]
      split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε, hε]
    have hdot := hu p hpK o hK_ho
    have hval : (∑ k : Fin 4, u k * (p k - o k)) = u i * (ε / 2) := by
      have hsub : ∀ k : Fin 4, u k * (p k - o k) = if k = i then u k * (ε / 2) else 0 := by
        intro k; simp only [p, stdBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      simp_rw [hsub]
      simp [Finset.sum_ite_eq']
    rw [hval, abs_mul, abs_of_pos (half_pos hε)] at hdot
    rw [Real.norm_eq_abs, le_div_iff₀ hε]
    linarith
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨diffPolar_isClosed K, hbnd⟩

theorem exists_pos_det_in_diffPolar {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hne : K.Nonempty) :
    ∃ u : Fin 4 → (Fin 4 → ℝ), (∀ r, u r ∈ DiffPolar K) ∧ 0 < |(Matrix.of u).det| := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  obtain ⟨x0, hx0⟩ := hne
  have hR0 : 0 ≤ R := (norm_nonneg x0).trans (hR x0 hx0)
  let δ : ℝ := 1 / (2 * R + 1)
  have hδ_pos : 0 < δ := div_pos one_pos (by linarith)
  let u : Fin 4 → (Fin 4 → ℝ) := fun r => δ • stdBasis r
  refine ⟨u, fun r x hx y hy => ?_, ?_⟩
  · have hval : (∑ k : Fin 4, u r k * (x k - y k)) = δ * (x r - y r) := by
      have hsub : ∀ k : Fin 4, u r k * (x k - y k) = if k = r then δ * (x k - y k) else 0 := by
        intro k; simp only [u, stdBasis, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      simp_rw [hsub]
      simp [Finset.sum_ite_eq']
    have hxr : |x r| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm x r).trans (hR x hx)
    have hyr : |y r| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm y r).trans (hR y hy)
    have hdiff : |x r - y r| ≤ 2 * R := by
      calc |x r - y r| ≤ |x r| + |y r| := abs_sub _ _
        _ ≤ R + R := add_le_add hxr hyr
        _ = 2 * R := by ring
    rw [hval, abs_mul, abs_of_pos hδ_pos]
    dsimp [δ]
    rw [one_div_mul_eq_div, div_le_one (by linarith)]
    linarith
  · have hdiag : Matrix.of u = Matrix.diagonal (fun _ : Fin 4 => δ) := by
      ext r k
      simp only [Matrix.of_apply, u, stdBasis, Pi.smul_apply, smul_eq_mul, Matrix.diagonal]
      by_cases h : k = r
      · subst h; simp
      · have hne' : r ≠ k := Ne.symm h
        simp [h, hne']
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four, abs_of_pos (by positivity)]
    positivity

/-- Replacing a single row `r` of a maximum-determinant frame in `(DiffPolar K)^4` by a Euclidean
norm-squared maximizer on the optimal cofactor slice keeps `|det| = D` and makes row `r`
midpoint-extreme in `DiffPolar K`, without altering any other row `j ≠ r`. -/
private theorem sharpen_maxDet_row {K : Set (Fin 4 → ℝ)} (hL : IsCompact (DiffPolar K))
    {u : Fin 4 → (Fin 4 → ℝ)} (hu : ∀ i, u i ∈ DiffPolar K)
    {D : ℝ} (hD_pos : 0 < D) (hdet_u : |(Matrix.of u).det| = D)
    (hmax : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ i, w i ∈ DiffPolar K) → |(Matrix.of w).det| ≤ D)
    (r : Fin 4) :
    ∃ v ∈ DiffPolar K,
      |(Matrix.of (Function.update u r v)).det| = D ∧
      ∀ a ∈ DiffPolar K, ∀ b ∈ DiffPolar K, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = v → a = v := by
  let ℓ : (Fin 4 → ℝ) → ℝ := fun w => ((Matrix.of u).updateRow r w).det
  have hℓ_cont : Continuous ℓ := by
    have hupd_cont : Continuous (fun w : Fin 4 → ℝ => (Matrix.of u).updateRow r w) := by
      refine continuous_matrix fun i j => ?_
      by_cases hir : i = r
      · subst hir
        simpa [Matrix.updateRow_self] using continuous_apply j
      · simpa [Matrix.updateRow_ne hir] using continuous_const
    exact hupd_cont.matrix_det
  have hℓ_ur : ℓ (u r) = (Matrix.of u).det := by
    dsimp [ℓ]
    have : (Matrix.of u).updateRow r (u r) = Matrix.of u := by
      ext i j; by_cases h : i = r
      · subst h; simp
      · simp [h]
    rw [this]
  have hupd_eq : ∀ w : Fin 4 → ℝ, Matrix.of (Function.update u r w) = (Matrix.of u).updateRow r w := by
    intro w; ext i j
    by_cases h : i = r
    · subst h; simp
    · simp [h]
  let σ : ℝ := if 0 ≤ ℓ (u r) then 1 else -1
  have hσ_abs : σ * ℓ (u r) = D := by
    dsimp [σ]
    split_ifs with h0
    · rw [one_mul, hℓ_ur, ← hdet_u, abs_of_nonneg (hℓ_ur ▸ h0)]
    · push Not at h0
      have hneg : (Matrix.of u).det < 0 := hℓ_ur ▸ h0
      rw [neg_one_mul, hℓ_ur, ← hdet_u, abs_of_neg hneg]
  have hσ_le : ∀ w ∈ DiffPolar K, σ * ℓ w ≤ D := by
    intro w hw
    have hw_all : ∀ i, Function.update u r w i ∈ DiffPolar K := by
      intro i; by_cases h : i = r
      · subst h; simp [hw]
      · simp [h, hu]
    have habs_le : |ℓ w| ≤ D := by
      dsimp [ℓ]; rw [← hupd_eq w]; exact hmax _ hw_all
    have h1 : σ * ℓ w ≤ |σ * ℓ w| := le_abs_self _
    have h2 : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [abs_mul, h2, one_mul] at h1
    exact h1.trans habs_le
  let F : Set (Fin 4 → ℝ) := DiffPolar K ∩ {w | σ * ℓ w = D}
  have hF_comp : IsCompact F :=
    hL.inter_right (isClosed_eq (continuous_const.mul hℓ_cont) continuous_const)
  have hF_ne : F.Nonempty := ⟨u r, hu r, hσ_abs⟩
  let g : (Fin 4 → ℝ) → ℝ := fun w => ∑ k : Fin 4, w k ^ 2
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).pow 2
  obtain ⟨v, hvF, hv_max⟩ := hF_comp.exists_isMaxOn hF_ne hg_cont.continuousOn
  refine ⟨v, hvF.1, ?_, fun a ha b hb hab => ?_⟩
  · rw [hupd_eq v]
    have hσv : σ * ℓ v = D := hvF.2
    have h1 : |σ * ℓ v| = |D| := congrArg abs hσv
    have h2 : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [abs_mul, h2, one_mul, abs_of_pos hD_pos] at h1
    exact h1
  · have hℓ_mid : ℓ v = (1 / 2 : ℝ) * ℓ a + (1 / 2 : ℝ) * ℓ b := by
      dsimp [ℓ]
      rw [← hab, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
    have hσa_le : σ * ℓ a ≤ D := hσ_le a ha
    have hσb_le : σ * ℓ b ≤ D := hσ_le b hb
    have hσv_eq : σ * ℓ v = D := hvF.2
    have hmid_D : (1 / 2 : ℝ) * (σ * ℓ a) + (1 / 2 : ℝ) * (σ * ℓ b) = D := by
      linarith [show σ * ℓ v = (1 / 2 : ℝ) * (σ * ℓ a) + (1 / 2 : ℝ) * (σ * ℓ b) by
        rw [hℓ_mid]; ring]
    have haF : a ∈ F := ⟨ha, by change σ * ℓ a = D; linarith⟩
    have hbF : b ∈ F := ⟨hb, by change σ * ℓ b = D; linarith⟩
    have hga : g a ≤ g v := isMaxOn_iff.mp hv_max a haF
    have hgb : g b ≤ g v := isMaxOn_iff.mp hv_max b hbF
    have hgv_mid : g v = (1 / 2 : ℝ) * g a + (1 / 2 : ℝ) * g b -
        (1 / 4 : ℝ) * ∑ k : Fin 4, (a k - b k) ^ 2 := by
      have hv_ab : ∀ k, v k = (1 / 2 : ℝ) * a k + (1 / 2 : ℝ) * b k := fun k => by
        have := congrFun hab k; simpa using this.symm
      dsimp [g]
      simp only [Fin.sum_univ_four, hv_ab]
      ring
    have hdiff_zero : (∑ k : Fin 4, (a k - b k) ^ 2) ≤ 0 := by linarith
    have hab_eq : ∀ k : Fin 4, a k = b k := by
      have h4 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 ≤ 0 := by
        simpa [Fin.sum_univ_four] using hdiff_zero
      intro k
      have hk_sq : (a k - b k) ^ 2 ≤ 0 := by
        fin_cases k <;> dsimp <;>
          linarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1),
            sq_nonneg (a 2 - b 2), sq_nonneg (a 3 - b 3)]
      have hk0 : (a k - b k) ^ 2 = 0 := le_antisymm hk_sq (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hk0]
    ext k
    have hv_k := congrFun hab k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hab_eq k] at hv_k
    linarith [hab_eq k]

/-- Existence of an **extreme maximum-determinant width frame** in `(DiffPolar K)^4`:
`|(Matrix.of u).det| = D > 0` maximizes `|det|` over `(DiffPolar K)^4` and every row `u r` is
midpoint-extreme in `DiffPolar K`. -/
theorem exists_extreme_maxDet_frame {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (u : Fin 4 → (Fin 4 → ℝ)) (D : ℝ),
      0 < D ∧ (∀ r, u r ∈ DiffPolar K) ∧ |(Matrix.of u).det| = D ∧
      (∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ D) ∧
      (∀ r : Fin 4, ∀ a ∈ DiffPolar K, ∀ b ∈ DiffPolar K,
        (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = u r → a = u r) := by
  have hK_ne : K.Nonempty := hint.mono interior_subset
  have hL : IsCompact (DiffPolar K) := diffPolar_isCompact hint
  obtain ⟨uInit, huInit, hdetInit_pos⟩ := exists_pos_det_in_diffPolar hcomp hK_ne
  let P : Set (Fin 4 → (Fin 4 → ℝ)) := Set.pi Set.univ fun _ => DiffPolar K
  have hP_comp : IsCompact P := isCompact_univ_pi fun _ => hL
  have hP_ne : P.Nonempty := ⟨uInit, fun r _ => huInit r⟩
  let f : (Fin 4 → (Fin 4 → ℝ)) → ℝ := fun w => |(Matrix.of w).det|
  have hf_cont : Continuous f := by
    have hmat : Continuous (fun w : Fin 4 → (Fin 4 → ℝ) => Matrix.of w) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact hmat.matrix_det.abs
  obtain ⟨u0, hu0P, hu0_max⟩ := hP_comp.exists_isMaxOn hP_ne hf_cont.continuousOn
  let D : ℝ := |(Matrix.of u0).det|
  have hmax : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ D :=
    fun w hw => isMaxOn_iff.mp hu0_max w fun r _ => hw r
  have hD_pos : 0 < D := lt_of_lt_of_le hdetInit_pos (hmax uInit huInit)
  have hu0 : ∀ r, u0 r ∈ DiffPolar K := fun r => hu0P r trivial
  -- Sequentially sharpen rows 0, 1, 2, 3!
  obtain ⟨v0, hv0, hd0, hex0⟩ := sharpen_maxDet_row hL hu0 hD_pos rfl hmax 0
  let u1 := Function.update u0 0 v0
  have hu1 : ∀ r, u1 r ∈ DiffPolar K := fun r => by
    by_cases h : r = 0
    · subst h; simp [u1, hv0]
    · simp [u1, h, hu0]
  obtain ⟨v1, hv1, hd1, hex1⟩ := sharpen_maxDet_row hL hu1 hD_pos hd0 hmax 1
  let u2 := Function.update u1 1 v1
  have hu2 : ∀ r, u2 r ∈ DiffPolar K := fun r => by
    by_cases h : r = 1
    · subst h; simp [u2, hv1]
    · simp [u2, h, hu1]
  obtain ⟨v2, hv2, hd2, hex2⟩ := sharpen_maxDet_row hL hu2 hD_pos hd1 hmax 2
  let u3 := Function.update u2 2 v2
  have hu3 : ∀ r, u3 r ∈ DiffPolar K := fun r => by
    by_cases h : r = 2
    · subst h; simp [u3, hv2]
    · simp [u3, h, hu2]
  obtain ⟨v3, hv3, hd3, hex3⟩ := sharpen_maxDet_row hL hu3 hD_pos hd2 hmax 3
  let u4 := Function.update u3 3 v3
  have hu4 : ∀ r, u4 r ∈ DiffPolar K := fun r => by
    by_cases h : r = 3
    · subst h; simp [u4, hv3]
    · simp [u4, h, hu3]
  refine ⟨u4, D, hD_pos, hu4, hd3, hmax, fun r => ?_⟩
  fin_cases r <;> dsimp
  · have hrow : u4 0 = v0 := by simp [u4, u3, u2, u1]
    rw [hrow]; exact hex0
  · have hrow : u4 1 = v1 := by simp [u4, u3, u2]
    rw [hrow]; exact hex1
  · have hrow : u4 2 = v2 := by simp [u4, u3]
    rw [hrow]; exact hex2
  · have hrow : u4 3 = v3 := by simp [u4]
    rw [hrow]; exact hex3
/-- Elementary closest-point separation on `K - K`: if `K ⊆ [0, 1]^4` is compact, convex, and
nonempty, and every polar vector `w ∈ DiffPolar K` satisfies `|w i| ≤ 1`, then `K` contains a
unit chord `[a, a + stdBasis i] ⊆ K` parallel to axis `i`. -/
theorem exists_unit_chord_of_polar_coord_le_one {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (i : Fin 4) (hcoord : ∀ w ∈ DiffPolar K, |w i| ≤ 1) :
    ∃ a ∈ K, a + stdBasis i ∈ K := by
  let D : Set (Fin 4 → ℝ) := (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 - p.2) '' (K ×ˢ K)
  have hD_comp : IsCompact D :=
    (hcomp.prod hcomp).image (continuous_fst.sub continuous_snd)
  obtain ⟨x0, hx0⟩ := hne
  have h0D : (0 : Fin 4 → ℝ) ∈ D := ⟨(x0, x0), ⟨hx0, hx0⟩, sub_self x0⟩
  have hD_symm : ∀ z ∈ D, -z ∈ D := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(y, x), ⟨hy, hx⟩, by simp⟩
  have hD_conv : Convex ℝ D := by
    rintro z1 ⟨⟨x1, y1⟩, ⟨hx1, hy1⟩, rfl⟩ z2 ⟨⟨x2, y2⟩, ⟨hx2, hy2⟩, rfl⟩ c1 c2 hc1 hc2 hsum
    refine ⟨(c1 • x1 + c2 • x2, c1 • y1 + c2 • y2),
      ⟨hconv hx1 hx2 hc1 hc2 hsum, hconv hy1 hy2 hc1 hc2 hsum⟩, ?_⟩
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  suffices hei : stdBasis i ∈ D by
    rcases hei with ⟨⟨c, a⟩, ⟨hc, ha⟩, hca⟩
    refine ⟨a, ha, ?_⟩
    have hEq : a + stdBasis i = c := by
      ext k; have hk := congrFun hca k; dsimp at hk ⊢; linarith
    rwa [hEq]
  by_contra hnot
  let distSq : (Fin 4 → ℝ) → ℝ := fun z => ∑ k : Fin 4, (z k - stdBasis i k) ^ 2
  have hdist_cont : Continuous distSq :=
    continuous_finsetSum Finset.univ fun k _ =>
      ((continuous_apply k).sub continuous_const).pow 2
  obtain ⟨zStar, hzStarD, hzStar_min⟩ :=
    hD_comp.exists_isMinOn ⟨0, h0D⟩ hdist_cont.continuousOn
  let v : Fin 4 → ℝ := stdBasis i - zStar
  let δSq : ℝ := ∑ k : Fin 4, v k ^ 2
  have hδSq_eq : δSq = distSq zStar := by
    dsimp [δSq, distSq, v]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hδSq_pos : 0 < δSq := by
    by_contra hle
    have h0 : δSq ≤ 0 := not_lt.mp hle
    have hnonneg : 0 ≤ δSq := Finset.sum_nonneg fun k _ => sq_nonneg (v k)
    have hzero : δSq = 0 := le_antisymm h0 hnonneg
    have hv_zero : ∀ k : Fin 4, v k = 0 := by
      have h4 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
        simpa [δSq, Fin.sum_univ_four] using hzero
      intro k
      have hk : v k ^ 2 ≤ 0 := by
        fin_cases k <;> dsimp <;>
          linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      exact sq_eq_zero_iff.mp (le_antisymm hk (sq_nonneg _))
    apply hnot
    have heq : stdBasis i = zStar := by
      ext k; have hk := hv_zero k; dsimp [v] at hk; linarith
    rwa [heq]
  -- Variational inequality at the closest point `zStar`: `∀ z ∈ D, v · (z - zStar) ≤ 0`.
  have hvar : ∀ z ∈ D, (∑ k : Fin 4, v k * (z k - zStar k)) ≤ 0 := by
    intro z hzD
    by_contra hpos_not
    have hpos : 0 < ∑ k : Fin 4, v k * (z k - zStar k) := not_le.mp hpos_not
    let A : ℝ := ∑ k : Fin 4, v k * (z k - zStar k)
    let B : ℝ := ∑ k : Fin 4, (z k - zStar k) ^ 2
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ => sq_nonneg _
    let t : ℝ := min 1 (A / (B + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hpos (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_bound : t * (B + 1) ≤ A :=
      (le_div_iff₀ (by linarith)).mp (min_le_right 1 (A / (B + 1)))
    let zt : Fin 4 → ℝ := (1 - t) • zStar + t • z
    have hzt_mem : zt ∈ D := hD_conv hzStarD hzD (sub_nonneg.mpr ht_le1) (le_of_lt ht_pos)
      (sub_add_cancel 1 t)
    have hmin_le : distSq zStar ≤ distSq zt := isMinOn_iff.mp hzStar_min zt hzt_mem
    have hquad : distSq zt - distSq zStar = -2 * t * A + t ^ 2 * B := by
      dsimp [distSq, zt, A, B, v]
      simp only [Fin.sum_univ_four]
      ring
    have hneg : -2 * t * A + t ^ 2 * B < 0 := by
      have htB : t * B < A := by
        calc t * B < t * (B + 1) := by nlinarith
          _ ≤ A := ht_bound
      nlinarith
    linarith
  let sStar : ℝ := ∑ k : Fin 4, v k * zStar k
  have hsStar_ge0 : 0 ≤ sStar := by
    have h0 := hvar 0 h0D
    have : (∑ k : Fin 4, v k * ((0 : Fin 4 → ℝ) k - zStar k)) = -sStar := by
      dsimp [sStar]; simp only [Fin.sum_univ_four]; ring
    linarith
  have hvi_eq : v i = sStar + δSq := by
    have hsum : (∑ k : Fin 4, v k * stdBasis i k) = v i := by
      have hsub : ∀ k : Fin 4, v k * stdBasis i k = if k = i then v k else 0 := by
        intro k; dsimp [stdBasis]; split_ifs <;> ring
      simp_rw [hsub]; simp [Finset.sum_ite_eq']
    have hsplit : sStar + δSq = ∑ k : Fin 4, v k * stdBasis i k := by
      dsimp [sStar, δSq, v]; simp only [Fin.sum_univ_four]; ring
    linarith
  let M : ℝ := sStar + δSq / 2
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let w : Fin 4 → ℝ := fun k => v k / M
  have hw_polar : w ∈ DiffPolar K := by
    intro x hx y hy
    have hzD : x - y ∈ D := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    have hnzD : -(x - y) ∈ D := hD_symm (x - y) hzD
    have h1 := hvar (x - y) hzD
    have h2 := hvar (-(x - y)) hnzD
    have hupper : (∑ k : Fin 4, v k * (x k - y k)) ≤ sStar := by
      have : (∑ k : Fin 4, v k * ((x - y) k - zStar k)) =
          (∑ k : Fin 4, v k * (x k - y k)) - sStar := by
        dsimp [sStar]; simp only [Fin.sum_univ_four]; ring
      linarith
    have hlower : -sStar ≤ (∑ k : Fin 4, v k * (x k - y k)) := by
      have : (∑ k : Fin 4, v k * ((-(x - y)) k - zStar k)) =
          -(∑ k : Fin 4, v k * (x k - y k)) - sStar := by
        dsimp [sStar]; simp only [Fin.sum_univ_four]; ring
      linarith
    have hdiv : (∑ k : Fin 4, w k * (x k - y k)) =
        (∑ k : Fin 4, v k * (x k - y k)) / M := by
      dsimp [w]; simp only [Fin.sum_univ_four]; ring
    rw [hdiv, abs_div, abs_of_pos hM_pos, div_le_one hM_pos, abs_le]
    exact ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
  have hwi_le1 : |w i| ≤ 1 := hcoord w hw_polar
  have hwi_gt1 : 1 < w i := by
    dsimp [w, M]
    rw [one_lt_div hM_pos, hvi_eq]
    dsimp [M]; linarith
  linarith [le_of_max_le_left hwi_le1]

/-- **Opposite-Facet Non-Exceptionality Theorem (`Lemma 2.1`)**:
If `K ⊆ [0, 1]^4` and `stdBasis i` is midpoint-extreme in `DiffPolar K`, then the lower facet
`{x_i = 0}` and upper facet `{x_i = 1}` cannot BOTH be exceptional for `K`. -/
theorem not_both_opposite_facets_exceptional {K : Set (Fin 4 → ℝ)}
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {i : Fin 4}
    (hext : ∀ w1 ∈ DiffPolar K, ∀ w2 ∈ DiffPolar K,
      (1 / 2 : ℝ) • w1 + (1 / 2 : ℝ) • w2 = stdBasis i → w1 = stdBasis i) :
    ¬ (IsExceptionalFacet K (fun _ => 1) i 0 ∧ IsExceptionalFacet K (fun _ => 1) i 1) := by
  rintro ⟨⟨a, haK, hai, _, _, ε0, hε0, hcone0⟩, ⟨b, hbK, hbi, _, _, ε1, hε1, hcone1⟩⟩
  let j : Fin 4 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  let d : ℝ := b j - a j
  let v : Fin 4 → ℝ := stdBasis j - d • stdBasis i
  have hv_ortho : (∑ k : Fin 4, v k * (b k - a k)) = 0 := by
    have h1 : ∀ k : Fin 4, v k * (b k - a k) =
        (if k = j then b k - a k else 0) - (if k = i then d * (b k - a k) else 0) := by
      intro k; simp only [v, stdBasis, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq', d, hbi, hai]
  let εMin : ℝ := min ε0 ε1
  have hεMin_pos : 0 < εMin := lt_min hε0 hε1
  let η : ℝ := εMin / (2 * (1 + |d|))
  have hden_pos : 0 < 2 * (1 + |d|) := by positivity
  have hη_pos : 0 < η := div_pos hεMin_pos hden_pos
  have hv_dot_bound : ∀ z : Fin 4 → ℝ, |∑ k : Fin 4, (η * v k) * z k| ≤ εMin * ‖z‖ := by
    intro z
    have hval : (∑ k : Fin 4, (η * v k) * z k) = η * (z j - d * z i) := by
      have h1 : ∀ k : Fin 4, (η * v k) * z k =
          (if k = j then η * z k else 0) - (if k = i then η * d * z k else 0) := by
        intro k; simp only [v, stdBasis, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq']; ring
    have hzj : |z j| ≤ ‖z‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm z j
    have hzi : |z i| ≤ ‖z‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm z i
    have hsub : |z j - d * z i| ≤ (1 + |d|) * ‖z‖ := by
      calc |z j - d * z i| ≤ |z j| + |d * z i| := abs_sub _ _
        _ = |z j| + |d| * |z i| := by rw [abs_mul]
        _ ≤ ‖z‖ + |d| * ‖z‖ := add_le_add hzj (mul_le_mul_of_nonneg_left hzi (abs_nonneg d))
        _ = (1 + |d|) * ‖z‖ := by ring
    rw [hval, abs_mul, abs_of_pos hη_pos]
    calc η * |z j - d * z i| ≤ η * ((1 + |d|) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hsub (le_of_lt hη_pos)
      _ = (εMin / 2) * ‖z‖ := by
          dsimp [η]
          have h1d : 1 + |d| ≠ 0 := ne_of_gt (by positivity)
          field_simp [h1d]
      _ ≤ εMin * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  have hpm_polar : ∀ σ : ℝ, |σ| = 1 → stdBasis i + (σ * η) • v ∈ DiffPolar K := by
    intro σ hσ x hx y hy
    have hup : ∀ p ∈ K, ∀ q ∈ K,
        (∑ k : Fin 4, (stdBasis i + (σ * η) • v) k * (p k - q k)) ≤ 1 := by
      intro p hp q hq
      have hbp : εMin * ‖p - b‖ ≤ 1 - p i := by
        have hc1 := hcone1 p hp
        have hle1 := (hcube p hp i).2
        have habs : |p i - b i| = 1 - p i := by rw [hbi, abs_of_nonpos (by linarith)]; ring
        rw [habs] at hc1
        exact (mul_le_mul_of_nonneg_right (min_le_right ε0 ε1) (norm_nonneg _)).trans hc1
      have hqa : εMin * ‖q - a‖ ≤ q i := by
        have hc0 := hcone0 q hq
        have hge0 := (hcube q hq i).1
        have habs : |q i - a i| = q i := by rw [hai, sub_zero, abs_of_nonneg hge0]
        rw [habs] at hc0
        exact (mul_le_mul_of_nonneg_right (min_le_left ε0 ε1) (norm_nonneg _)).trans hc0
      have hv_bp : |∑ k : Fin 4, (σ * η * v k) * (b k - p k)| ≤ 1 - p i := by
        have h1 : |∑ k : Fin 4, (σ * η * v k) * (b k - p k)| =
            |σ| * |∑ k : Fin 4, (η * v k) * (b k - p k)| := by
          rw [← abs_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hσ, one_mul]
        exact (hv_dot_bound (b - p)).trans (norm_sub_rev b p ▸ hbp)
      have hv_qa : |∑ k : Fin 4, (σ * η * v k) * (q k - a k)| ≤ q i := by
        have h1 : |∑ k : Fin 4, (σ * η * v k) * (q k - a k)| =
            |σ| * |∑ k : Fin 4, (η * v k) * (q k - a k)| := by
          rw [← abs_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hσ, one_mul]
        exact (hv_dot_bound (q - a)).trans hqa
      have hei_pq : (∑ k : Fin 4, stdBasis i k * (p k - q k)) = p i - q i := by
        dsimp [stdBasis]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hv_decomp : (∑ k : Fin 4, (σ * η * v k) * (p k - q k)) =
          (σ * η) * (∑ k : Fin 4, v k * (b k - a k)) -
          (∑ k : Fin 4, (σ * η * v k) * (b k - p k)) -
          (∑ k : Fin 4, (σ * η * v k) * (q k - a k)) := by
        simp only [Fin.sum_univ_four]; ring
      have hsplit : (∑ k : Fin 4, (stdBasis i + (σ * η) • v) k * (p k - q k)) =
          (∑ k : Fin 4, stdBasis i k * (p k - q k)) +
          (∑ k : Fin 4, (σ * η * v k) * (p k - q k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsplit, hei_pq, hv_decomp, hv_ortho, mul_zero, zero_sub]
      linarith [(abs_le.mp hv_bp).1, (abs_le.mp hv_qa).1]
    rw [abs_le]
    refine ⟨?_, hup x hx y hy⟩
    have hswap := hup y hy x hx
    have hneg : (∑ k : Fin 4, (stdBasis i + (σ * η) • v) k * (y k - x k)) =
        -(∑ k : Fin 4, (stdBasis i + (σ * η) • v) k * (x k - y k)) := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  let wPlus : Fin 4 → ℝ := stdBasis i + ((1 : ℝ) * η) • v
  let wMinus : Fin 4 → ℝ := stdBasis i + ((-1 : ℝ) * η) • v
  have hwP : wPlus ∈ DiffPolar K := hpm_polar 1 (by norm_num)
  have hwM : wMinus ∈ DiffPolar K := hpm_polar (-1) (by norm_num)
  have hmid : (1 / 2 : ℝ) • wPlus + (1 / 2 : ℝ) • wMinus = stdBasis i := by
    ext k; simp only [wPlus, wMinus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq := hext wPlus hwP wMinus hwM hmid
  have hjk := congrFun heq j
  simp only [wPlus, v, stdBasis, hji, ↓reduceIte, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hjk
  linarith

/-- Determinant of the `4 × 4` identity matrix `Matrix.of stdBasis` with row `r` replaced by `v`
equals `v r`. -/
private theorem det_update_stdBasis (r : Fin 4) (v : Fin 4 → ℝ) :
    (Matrix.of (Function.update stdBasis r v)).det = v r := by
  fin_cases r <;>
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.submatrix_apply, stdBasis, Fin.succAbove]

/-- Coordinatewise reflection `(R flip x) k = if flip k then 1 - x k else x k` as an invertible
affine equivalence on `ℝ^4`. -/
noncomputable def coordReflectEquiv (flip : Fin 4 → Bool) :
    (Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ) :=
  let L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v k => if flip k then -v k else v k
      map_add' := fun x y => by ext k; dsimp; split_ifs <;> ring
      map_smul' := fun c x => by ext k; dsimp; split_ifs <;> ring
      invFun := fun v k => if flip k then -v k else v k
      left_inv := fun x => by ext k; dsimp; split_ifs <;> ring
      right_inv := fun x => by ext k; dsimp; split_ifs <;> ring }
  let off : Fin 4 → ℝ := fun k => if flip k then 1 else 0
  L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ off)

theorem coordReflectEquiv_apply (flip : Fin 4 → Bool) (x : Fin 4 → ℝ) (k : Fin 4) :
    coordReflectEquiv flip x k = if flip k then 1 - x k else x k := by
  simp only [coordReflectEquiv, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
    vadd_eq_add, Pi.add_apply]
  change (if flip k then -x k else x k) + (if flip k then (1 : ℝ) else 0) =
    if flip k then 1 - x k else x k
  split_ifs <;> ring

theorem coordReflectEquiv_involutive (flip : Fin 4 → Bool) (x : Fin 4 → ℝ) :
    coordReflectEquiv flip (coordReflectEquiv flip x) = x := by
  ext k
  simp only [coordReflectEquiv_apply]
  split_ifs <;> ring

theorem coordReflectEquiv_norm_sub (flip : Fin 4 → Bool) (x y : Fin 4 → ℝ) :
    ‖coordReflectEquiv flip x - coordReflectEquiv flip y‖ = ‖x - y‖ := by
  have hcomp : ∀ k : Fin 4,
      ‖(coordReflectEquiv flip x - coordReflectEquiv flip y) k‖₊ = ‖(x - y) k‖₊ := by
    intro k
    apply NNReal.eq
    change ‖(coordReflectEquiv flip x - coordReflectEquiv flip y) k‖ = ‖(x - y) k‖
    simp only [Pi.sub_apply, coordReflectEquiv_apply, Real.norm_eq_abs]
    split_ifs
    · have : 1 - x k - (1 - y k) = -(x k - y k) := by ring
      rw [this, abs_neg]
    · rfl
  simp only [Pi.norm_def, hcomp]

/-- **Extreme Maximum-Determinant Width-Frame Normalization Theorem**:
Every compact convex body `K₀ ⊆ ℝ^4` with nonempty interior is mapped by an invertible affine
equivalence `T : ℝ^4 ≃ᵃ[ℝ] ℝ^4` onto `K = T '' K₀ ⊆ [0, 1]^4` such that:
1. `K` is compact, convex, with nonempty interior and `K ⊆ [0, 1]^4`,
2. `K` contains four axis-parallel unit chords `[a_k, a_k + e_k] ⊆ K`,
3. every 4-tuple of vectors in `DiffPolar K` has `|det| ≤ 1`, and
4. all four lower facets `{x_k = 0}` (`k : Fin 4`) are non-exceptional (`≤ 4` exceptional facets
   in total, all among the upper facets `{x_k = 1}`). -/
theorem exists_normalized_maxDet_body {K0 : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K0) (hconv : Convex ℝ K0) (hint : (interior K0).Nonempty) :
    ∃ (T : (Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ)),
      let K := T '' K0
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) ∧
      (∃ a : Fin 4 → (Fin 4 → ℝ), ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K) ∧
      (∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1) ∧
      (∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0) := by
  classical
  have hK0_ne : K0.Nonempty := hint.mono interior_subset
  obtain ⟨u, D, hD_pos, hu, hdet_u, hmax, hext_u⟩ := exists_extreme_maxDet_frame hcomp hint
  let dotU (r : Fin 4) (x : Fin 4 → ℝ) : ℝ := ∑ k : Fin 4, u r k * x k
  have hdot_cont : ∀ r, Continuous (dotU r) := fun r =>
    continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)
  have hex_min : ∀ r : Fin 4, ∃ p ∈ K0, ∀ x ∈ K0, dotU r p ≤ dotU r x := fun r => by
    obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hK0_ne (hdot_cont r).continuousOn
    exact ⟨p, hp, fun x hx => isMinOn_iff.mp hmin x hx⟩
  have hex_max : ∀ r : Fin 4, ∃ p ∈ K0, ∀ x ∈ K0, dotU r x ≤ dotU r p := fun r => by
    obtain ⟨p, hp, hmx⟩ := hcomp.exists_isMaxOn hK0_ne (hdot_cont r).continuousOn
    exact ⟨p, hp, fun x hx => isMaxOn_iff.mp hmx x hx⟩
  choose pMin hpMinK hmin_le using hex_min
  choose pMax hpMaxK hle_max using hex_max
  let m : Fin 4 → ℝ := fun r => dotU r (pMin r)
  let M : Fin 4 → ℝ := fun r => dotU r (pMax r)
  -- Each width `M r - m r` equals `1`.
  have hwidth_eq1 : ∀ r : Fin 4, M r - m r = 1 := by
    intro r
    have hle1 : M r - m r ≤ 1 := by
      have h1 := hu r (pMax r) (hpMaxK r) (pMin r) (hpMinK r)
      have hsub : (∑ k : Fin 4, u r k * (pMax r k - pMin r k)) = M r - m r := by
        dsimp [M, m, dotU]; simp only [Fin.sum_univ_four]; ring
      rw [hsub] at h1
      exact (abs_le.mp h1).2
    -- Strictly positive width since `u r ≠ 0` and `(interior K0).Nonempty`.
    have hur_ne0 : ∃ k0 : Fin 4, u r k0 ≠ 0 := by
      by_contra hall; push Not at hall
      have hdet0 : (Matrix.of u).det = 0 := Matrix.det_eq_zero_of_row_eq_zero r fun k => hall k
      rw [hdet0, abs_zero] at hdet_u
      linarith
    obtain ⟨k0, hk0⟩ := hur_ne0
    obtain ⟨o, ho⟩ := hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ho)
    have hoK : o ∈ K0 := interior_subset ho
    let oShift : Fin 4 → ℝ := o + (ε / 2) • stdBasis k0
    have hoShiftK : oShift ∈ K0 := by
      apply interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro k
      simp only [oShift, stdBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq,
        add_sub_cancel_left]
      split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε, hε]
    have hdiff_ne : dotU r oShift - dotU r o ≠ 0 := by
      have hval : dotU r oShift - dotU r o = u r k0 * (ε / 2) := by
        dsimp [dotU, oShift, stdBasis]
        simp only [Fin.sum_univ_four]
        fin_cases k0 <;> simp <;> ring
      rw [hval]
      exact mul_ne_zero hk0 (ne_of_gt (half_pos hε))
    have hw_pos : 0 < M r - m r := by
      have hmin1 := hmin_le r o hoK
      have hmin2 := hmin_le r oShift hoShiftK
      have hmax1 := hle_max r o hoK
      have hmax2 := hle_max r oShift hoShiftK
      by_contra hnot
      have heq0 : M r - m r ≤ 0 := not_lt.mp hnot
      have : dotU r oShift = dotU r o := by dsimp [M, m] at heq0; linarith
      exact hdiff_ne (sub_eq_zero.mpr this)
    by_contra hne1
    have hlt1 : M r - m r < 1 := lt_of_le_of_ne hle1 hne1
    let lam : ℝ := 1 / (M r - m r)
    have hlam_gt1 : 1 < lam := (one_lt_div hw_pos).mpr hlt1
    have hlam_pos : 0 < lam := lt_trans one_pos hlam_gt1
    have hlam_polar : lam • u r ∈ DiffPolar K0 := by
      intro x hx y hy
      have h1 : dotU r x - dotU r y ≤ M r - m r := by
        dsimp [M, m]; linarith [hle_max r x hx, hmin_le r y hy]
      have h2 : -(M r - m r) ≤ dotU r x - dotU r y := by
        dsimp [M, m]; linarith [hle_max r y hy, hmin_le r x hx]
      have hval : (∑ k : Fin 4, (lam • u r) k * (x k - y k)) =
          lam * (dotU r x - dotU r y) := by
        dsimp [dotU]; simp only [Fin.sum_univ_four]; ring
      rw [hval, abs_mul, abs_of_pos hlam_pos]
      dsimp [lam]
      rw [one_div_mul_eq_div, div_le_one hw_pos, abs_le]
      exact ⟨h2, h1⟩
    let uScaled := Function.update u r (lam • u r)
    have huScaled : ∀ i, uScaled i ∈ DiffPolar K0 := by
      intro i; by_cases h : i = r
      · subst h; simp [uScaled, hlam_polar]
      · simp [uScaled, h, hu]
    have hdet_scaled : |(Matrix.of uScaled).det| = lam * D := by
      have hupd : Matrix.of uScaled = (Matrix.of u).updateRow r (lam • u r) := by
        ext i j; by_cases h : i = r
        · subst h; simp [uScaled]
        · simp [uScaled, h]
      have hsame : (Matrix.of u).updateRow r (u r) = Matrix.of u := by
        ext i j; by_cases h : i = r
        · subst h; simp
        · simp [h]
      rw [hupd, Matrix.det_updateRow_smul, hsame, abs_mul, abs_of_pos hlam_pos, hdet_u]
    have hle_D := hmax uScaled huScaled
    rw [hdet_scaled] at hle_D
    nlinarith
  -- Construct the invertible affine transformation `T1(x) = A * x - m`.
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of u
  have hAdet_ne : A.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_u; linarith
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let LA : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := A.mulVec
      map_add' := A.mulVec_add
      map_smul' := A.mulVec_smul
      invFun := A⁻¹.mulVec
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
      right_inv := fun x => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec] }
  let T1 : (Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ) :=
    LA.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (-m))
  have hT1_apply : ∀ x r, T1 x r = dotU r x - m r := by
    intro x r
    simp only [T1, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply, vadd_eq_add,
      Pi.add_apply, Pi.neg_apply]
    change (A.mulVec x) r + -m r = dotU r x - m r
    simp only [A, dotU, Matrix.mulVec, dotProduct, Matrix.of_apply]
    ring
  let K1 : Set (Fin 4 → ℝ) := T1 '' K0
  have hcomp1 : IsCompact K1 := hcomp.image T1.toContinuousAffineEquiv.continuous
  have hconv1 : Convex ℝ K1 := hconv.affine_image T1.toAffineMap
  have hcube1 : ∀ y ∈ K1, ∀ r : Fin 4, 0 ≤ y r ∧ y r ≤ 1 := by
    rintro y ⟨x, hx, rfl⟩ r
    rw [hT1_apply]
    have h1 := hmin_le r x hx
    have h2 := hle_max r x hx
    have hw := hwidth_eq1 r
    dsimp [m, M] at hw ⊢
    exact ⟨by linarith, by linarith⟩
  -- Pullback equivalence between `DiffPolar K1` and `DiffPolar K0` via `Aᵀ.mulVec`.
  have hpolar1_iff : ∀ w : Fin 4 → ℝ, w ∈ DiffPolar K1 ↔ A.transpose.mulVec w ∈ DiffPolar K0 := by
    intro w
    have hdot_eq : ∀ x y : Fin 4 → ℝ,
        (∑ k : Fin 4, (A.transpose.mulVec w) k * (x k - y k)) =
        (∑ r : Fin 4, w r * (T1 x r - T1 y r)) := by
      intro x y
      simp only [hT1_apply, dotU, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_four]
      ring
    constructor
    · intro hw1 x hx y hy
      rw [hdot_eq]
      exact hw1 (T1 x) ⟨x, hx, rfl⟩ (T1 y) ⟨y, hy, rfl⟩
    · rintro hw0 _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← hdot_eq]
      exact hw0 x hx y hy
  have hmaxDet1 : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K1) →
      |(Matrix.of w).det| ≤ 1 := by
    intro w hw
    let w0 : Fin 4 → (Fin 4 → ℝ) := fun r => A.transpose.mulVec (w r)
    have hw0 : ∀ r, w0 r ∈ DiffPolar K0 := fun r => (hpolar1_iff (w r)).mp (hw r)
    have hmat : Matrix.of w0 = (Matrix.of w) * A := by
      ext r k
      simp [w0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    have hle := hmax w0 hw0
    rw [hmat, Matrix.det_mul, abs_mul] at hle
    have hAdet_abs : |A.det| = D := hdet_u
    rw [hAdet_abs] at hle
    exact le_of_mul_le_mul_right (by linarith) hD_pos
  -- Every coordinate `|v r| ≤ 1` on `DiffPolar K1`, giving 4 full unit chords in `K1`!
  have hK1_ne : K1.Nonempty := hK0_ne.image T1
  have hchords1 : ∃ a1 : Fin 4 → (Fin 4 → ℝ), ∀ r : Fin 4,
      a1 r ∈ K1 ∧ a1 r + stdBasis r ∈ K1 := by
    have hex : ∀ r : Fin 4, ∃ a ∈ K1, a + stdBasis r ∈ K1 := by
      intro r
      refine exists_unit_chord_of_polar_coord_le_one hcomp1 hconv1 hK1_ne r fun v hv => ?_
      let w : Fin 4 → (Fin 4 → ℝ) := Function.update stdBasis r v
      have hw : ∀ s, w s ∈ DiffPolar K1 := by
        intro s
        by_cases h : s = r
        · subst h; simpa [w] using hv
        · simpa [w, h] using stdBasis_mem_diffPolar_of_unitCube hcube1 s
      have hdet_le := hmaxDet1 w hw
      rwa [det_update_stdBasis r v] at hdet_le
    choose a1 ha10 ha11 using hex
    exact ⟨a1, fun r => ⟨ha10 r, ha11 r⟩⟩
  obtain ⟨a1, ha1⟩ := hchords1
  -- Every `stdBasis r` is midpoint-extreme in `DiffPolar K1`.
  have hext1 : ∀ r : Fin 4, ∀ w1 ∈ DiffPolar K1, ∀ w2 ∈ DiffPolar K1,
      (1 / 2 : ℝ) • w1 + (1 / 2 : ℝ) • w2 = stdBasis r → w1 = stdBasis r := by
    intro r w1 hw1 w2 hw2 hmid
    have hAt_basis : A.transpose.mulVec (stdBasis r) = u r := by
      ext k
      simp [A, stdBasis, Matrix.mulVec, dotProduct]
    have hmid0 : (1 / 2 : ℝ) • A.transpose.mulVec w1 +
        (1 / 2 : ℝ) • A.transpose.mulVec w2 = u r := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hmid, hAt_basis]
    have heq0 := hext_u r _ ((hpolar1_iff w1).mp hw1) _ ((hpolar1_iff w2).mp hw2) hmid0
    rw [← hAt_basis] at heq0
    -- `Aᵀ.mulVec` is injective since `(A⁻¹)ᵀ * Aᵀ = (A * A⁻¹)ᵀ = 1`.
    have hinj : ∀ p q : Fin 4 → ℝ, A.transpose.mulVec p = A.transpose.mulVec q → p = q := by
      intro p q hpq
      have hinv : A⁻¹.transpose * A.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hA_unit, Matrix.transpose_one]
      have := congrArg (A⁻¹.transpose.mulVec) hpq
      simpa [Matrix.mulVec_mulVec, hinv] using this
    exact hinj w1 (stdBasis r) heq0
  have hnot_both1 : ∀ r : Fin 4,
      ¬ (IsExceptionalFacet K1 (fun _ => 1) r 0 ∧ IsExceptionalFacet K1 (fun _ => 1) r 1) :=
    fun r => not_both_opposite_facets_exceptional hcube1 (hext1 r)
  -- Reflect each coordinate `r` whose lower facet `{x_r = 0}` is exceptional on `K1`!
  let flip : Fin 4 → Bool := fun r => decide (IsExceptionalFacet K1 (fun _ => 1) r 0)
  let R := coordReflectEquiv flip
  let T := T1.trans R
  have hK_eq : T '' K0 = R '' K1 := Set.image_comp R T1 K0
  refine ⟨T, ?_⟩
  dsimp only
  refine ⟨hcomp.image T.toContinuousAffineEquiv.continuous,
    hconv.affine_image T.toAffineMap, ?_, ?_, ?_, ?_, ?_⟩
  · have hH : (T : (Fin 4 → ℝ) → (Fin 4 → ℝ)) '' interior K0 = interior (T '' K0) :=
      T.toContinuousAffineEquiv.toHomeomorph.image_interior K0
    rw [← hH]
    exact hint.image T
  · intro x hx k
    rw [hK_eq] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [coordReflectEquiv_apply]
    have hyk := hcube1 y hy k
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  · -- Unit chords after coordinate reflections:
    let a : Fin 4 → (Fin 4 → ℝ) := fun k =>
      if flip k then R (a1 k + stdBasis k) else R (a1 k)
    refine ⟨a, fun k => ?_⟩
    rw [hK_eq]
    dsimp [a]
    by_cases hfk : flip k = true
    · rw [hfk]
      simp only [↓reduceIte]
      refine ⟨⟨a1 k + stdBasis k, (ha1 k).2, rfl⟩, ?_⟩
      have hEq : R (a1 k + stdBasis k) + stdBasis k = R (a1 k) := by
        ext j
        simp only [R, coordReflectEquiv_apply, Pi.add_apply, stdBasis]
        by_cases hjk : j = k
        · subst hjk; simp [hfk]; ring
        · simp [hjk]
      rw [hEq]
      exact ⟨a1 k, (ha1 k).1, rfl⟩
    · have hff : flip k = false := Bool.eq_false_iff.mpr hfk
      rw [hff]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨a1 k, (ha1 k).1, rfl⟩, ?_⟩
      have hEq : R (a1 k) + stdBasis k = R (a1 k + stdBasis k) := by
        ext j
        simp only [R, coordReflectEquiv_apply, Pi.add_apply, stdBasis]
        by_cases hjk : j = k
        · subst hjk; simp [hff]
        · simp [hjk]
      rw [hEq]
      exact ⟨a1 k + stdBasis k, (ha1 k).2, rfl⟩
  · -- `|det| ≤ 1` preserved under sign flips of columns:
    intro w hw
    let sgn : Fin 4 → ℝ := fun k => if flip k then -1 else 1
    let w1 : Fin 4 → (Fin 4 → ℝ) := fun r k => sgn k * w r k
    have hw1 : ∀ r, w1 r ∈ DiffPolar K1 := by
      intro r x hx y hy
      rw [hK_eq] at hw
      have h1 := hw r (R x) ⟨x, hx, rfl⟩ (R y) ⟨y, hy, rfl⟩
      have heq : (∑ k : Fin 4, w r k * (R x k - R y k)) =
          (∑ k : Fin 4, w1 r k * (x k - y k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [w1, sgn, R]
        simp only [coordReflectEquiv_apply]
        split_ifs <;> ring
      rwa [heq] at h1
    have hmat : Matrix.of w1 = (Matrix.of w) * Matrix.diagonal sgn := by
      ext r k; simp [w1, Matrix.mul_diagonal, mul_comm]
    have hdet_sgn : |(Matrix.diagonal sgn).det| = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      have hs : ∀ k : Fin 4, |sgn k| = 1 := fun k => by dsimp [sgn]; split_ifs <;> norm_num
      simp [abs_mul, hs]
    have hle := hmaxDet1 w1 hw1
    rw [hmat, Matrix.det_mul, abs_mul, hdet_sgn, mul_one] at hle
    exact hle
  · -- Every lower facet `{x_k = 0}` is non-exceptional on `T '' K0 = R '' K1`!
    intro k
    rw [hK_eq]
    rintro ⟨c, ⟨c1, hc1K, rfl⟩, hck0, hcrel, huniq, ε, hε, hcone⟩
    by_cases hfk : flip k = true
    · -- `flip k = true` means `IsExceptionalFacet K1 1 k 0` held, so `¬ IsExceptionalFacet K1 1 k 1`!
      have hexc0 : IsExceptionalFacet K1 (fun _ => 1) k 0 := of_decide_eq_true hfk
      have hnot1 : ¬ IsExceptionalFacet K1 (fun _ => 1) k 1 :=
        fun hexc1 => hnot_both1 k ⟨hexc0, hexc1⟩
      apply hnot1
      have hc1k : c1 k = 1 := by
        dsimp [R] at hck0
        rw [coordReflectEquiv_apply, hfk] at hck0
        simp only [↓reduceIte] at hck0
        linarith
      refine ⟨c1, hc1K, hc1k, fun j hjk => ?_, fun y hy hyk => ?_, ε, hε, fun y hy => ?_⟩
      · have hrj := hcrel j hjk
        dsimp [R] at hrj
        rw [coordReflectEquiv_apply] at hrj
        split_ifs at hrj <;> exact ⟨by linarith, by linarith⟩
      · have hRy_k : R y k = 0 := by
          dsimp [R]; rw [coordReflectEquiv_apply, hfk, hyk]; simp
        have hEq := huniq (R y) ⟨y, hy, rfl⟩ hRy_k
        have := congrArg R hEq
        simpa [R, coordReflectEquiv_involutive] using this
      · have hcR := hcone (R y) ⟨y, hy, rfl⟩
        have hnorm : ‖R y - R c1‖ = ‖y - c1‖ := coordReflectEquiv_norm_sub flip y c1
        have habs : |R y k - R c1 k| = |y k - c1 k| := by
          dsimp [R]; simp only [coordReflectEquiv_apply, hfk, ↓reduceIte]
          have : 1 - y k - (1 - c1 k) = -(y k - c1 k) := by ring
          rw [this, abs_neg]
        rwa [hnorm, habs] at hcR
    · -- `flip k = false` means `¬ IsExceptionalFacet K1 1 k 0`!
      have hff : flip k = false := Bool.eq_false_iff.mpr hfk
      have hnot0 : ¬ IsExceptionalFacet K1 (fun _ => 1) k 0 := of_decide_eq_false hff
      apply hnot0
      have hc1k : c1 k = 0 := by
        dsimp [R] at hck0
        simpa [coordReflectEquiv_apply, hff] using hck0
      refine ⟨c1, hc1K, hc1k, fun j hjk => ?_, fun y hy hyk => ?_, ε, hε, fun y hy => ?_⟩
      · have hrj := hcrel j hjk
        dsimp [R] at hrj
        rw [coordReflectEquiv_apply] at hrj
        split_ifs at hrj <;> exact ⟨by linarith, by linarith⟩
      · have hRy_k : R y k = 0 := by
          dsimp [R]; simp [coordReflectEquiv_apply, hff, hyk]
        have hEq := huniq (R y) ⟨y, hy, rfl⟩ hRy_k
        have := congrArg R hEq
        simpa [R, coordReflectEquiv_involutive] using this
      · have hcR := hcone (R y) ⟨y, hy, rfl⟩
        have hnorm : ‖R y - R c1‖ = ‖y - c1‖ := coordReflectEquiv_norm_sub flip y c1
        have habs : |R y k - R c1 k| = |y k - c1 k| := by
          dsimp [R]; simp [coordReflectEquiv_apply, hff]
        rwa [hnorm, habs] at hcR

end TruthMines.HadwigerCoveringFourDim
