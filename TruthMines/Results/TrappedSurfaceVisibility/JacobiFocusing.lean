module

public import TruthMines.Results.TrappedSurfaceVisibility.FirstArrival
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.LinearData
public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.AlignedFrame
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann

/-!
# Screen Ricci Trace, `2 × 2` Jacobi Matrix Focusing ODE, and Absence of Interior Focal Points

This module proves the differential-geometric focusing engine underlying Clause 1 of
`Claim.trappedSurfaceVisibility`:

1. **4D Null Screen Decomposition & Ricci Trace (`null_perp_decomp`, `screen_ricci_trace_eq`):**
   At any point `p` of a four-dimensional Lorentzian manifold `(M, g)`, any nonzero null vector `k`
   and any orthonormal spacelike pair `E₀, E₁ ⊥ k` decompose `(ℝ k)^⊥ = ℝ E₀ ⊕ ℝ E₁ ⊕ ℝ k`,
   expressing `gramDet2` on `(ℝ k)^⊥` as a `2 × 2` screen determinant square and identifying the
   screen tidal trace `g(E₀, R(E₀, k)k) + g(E₁, R(E₁, k)k)` with `ricciTensor(k, k)`.
2. **`2 × 2` Optical Matrix Focusing ODE (`det_antitone_of_pos_on_Icc`, `det_sq_le_one_of_pos_on_Ico`):**
   For any `2 × 2` Jacobi screen matrix `A''(s) = -R(s) A(s)` with symmetric tidal matrix `R(s)` of
   nonnegative trace (`tr R(s) ≥ 0`), symmetric initial second fundamental form `A'(0)`, `A(0) = 1`,
   and `tr A'(0) ≤ 0`, `det A(s)` is positive and antitone wherever `det A ≠ 0`, and satisfies
   `(det A(T))² ≤ 1` whenever `det A ≠ 0` on `[0, T)`.
3. **Mixed Covariant-Derivative Symmetry & Absence of Interior `S`-Focal Points
   (`alongRate_comm_of_torsion_free`, `no_interior_focal_point_to_frontier`):**
   Along any `S`-orthogonal future-null geodesic segment `[0, s₀]` whose endpoint `γ(s₀)` lies
   outside `I^+(S)`, no nontrivial `S`-Jacobi field can become proportional to `γ'(s)` at any
   interior parameter `s ∈ (0, s₀)`.
4. **Leg-1 (`S → N`) and Leg-2 (`N|_{τ₀} → B_end`) `gramDet2` Non-Expansion
   (`ray_focusing_gramDet2_le`, `sheet_focusing_gramDet2_le`).**
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Results.TrappedSurfaceVisibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₂" => 𝓘(ℝ, V₂)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-! ### 1. Four-Dimensional Null Screen Decomposition and Screen Ricci Trace -/

lemma finrank_V4 : Module.finrank ℝ V₄ = 4 := by
  simp [V₄]

/-- Pair-exchange symmetry `g(R(a, b)c, d) = g(R(c, d)a, b)` of the lowered Riemann curvature. -/
theorem curvatureTensor_pair_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (a b c d : TangentSpace I₄ p) :
    g.form p (curvatureTensor D hs ht p a b c) d =
      g.form p (curvatureTensor D hs ht p c d a) b := by
  let F : TangentSpace I₄ p → TangentSpace I₄ p → TangentSpace I₄ p → TangentSpace I₄ p → ℝ :=
    fun x y z w => g.form p (curvatureTensor D hs ht p x y z) w
  have first (x y z w : TangentSpace I₄ p) : F x y z w = -F y x z w := by
    have h : curvatureTensor D hs ht p x y z = -curvatureTensor D hs ht p y x z :=
      curvature_skew D (extend V₄ x) (extend V₄ y) (extend V₄ z) p
    dsimp only [F]; rw [h, map_neg, neg_apply]
  have last (x y z w : TangentSpace I₄ p) : F x y z w = -F x y w z :=
    curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hcompat hs ht p x y z w
  have cycle (x y z w : TangentSpace I₄ p) : F x y z w + F y z x w + F z x y w = 0 := by
    have h := congrArg (fun v => g.form p v w) (curvatureTensor_bianchi D hs ht p x y z)
    simpa only [F, map_add, add_apply, map_zero, zero_apply] using h
  have rev (u v w z : TangentSpace I₄ p) : F v u z w = F u v w z := by
    rw [first v u z w, last u v z w, neg_neg]
  have e₁ := cycle a b c d
  have e₂ := cycle a c d b
  have e₃ := cycle b c d a
  have e₄ := cycle a d b c
  rw [rev a c d b] at e₁
  rw [rev a d b c] at e₂
  rw [last b c d a, last c d b a, last d b c a] at e₃
  rw [rev a b c d] at e₄
  change F a b c d = F c d a b
  linarith only [e₁, e₂, e₃, e₄]

/-- Tidal-operator symmetry `g(R(u, k)k, v) = g(R(v, k)k, u)`. -/
theorem curvatureTensor_tidal_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (u v k : TangentSpace I₄ p) :
    g.form p (curvatureTensor D hs ht p u k k) v =
      g.form p (curvatureTensor D hs ht p v k k) u := by
  rw [curvatureTensor_pair_symm g D hcompat hs ht p u k k v]
  have h1 : curvatureTensor D hs ht p k v u = -curvatureTensor D hs ht p v k u :=
    curvature_skew D (extend V₄ k) (extend V₄ v) (extend V₄ u) p
  have h2 := curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hcompat hs ht p v k u k
  rw [h1, map_neg, neg_apply, h2, neg_neg]

/-- Signed orthonormal basis of `T_p M` aligned with a nonzero null vector `k` (`b 0 + b 1 = a⁻¹ • k`). -/
lemma exists_aligned_null_basis4
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M) {k : TangentSpace I₄ p}
    (hk : k ≠ 0) (hkk : g.form p k k = 0) :
    ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a : ℝ),
      a ≠ 0 ∧
      b 0 + b 1 = a⁻¹ • k ∧
      ∀ i j : Fin 4, g.form p (b i) (b j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
  obtain ⟨t, htt, hpos⟩ := g.index_one p
  let a : ℝ := -(g.form p t k)
  have ha : a ≠ 0 := by
    intro h
    have htk : g.form p t k = 0 := neg_eq_zero.mp h
    exact (hpos k htk hk).ne' hkk
  have htk : g.form p t k = -a := by simp [a]
  have hkt : g.form p k t = -a := (g.symmetric p k t).trans htk
  let u : TangentSpace I₄ p := a⁻¹ • k - t
  have htu : g.form p t u = 0 := by simp [u, htk, htt, smul_eq_mul, ha]
  have huu : g.form p u u = 1 := by simp [u, smul_eq_mul, hkk, htt, hkt, htk, ha]
  obtain ⟨b, hb0, hb1, gram⟩ :=
    ObserverFrame.observer_basis_signed_pair g finrank_V4 htt htu huu
  have axis : b 0 + b 1 = a⁻¹ • k := by rw [hb0, hb1]; dsimp [u]; abel
  exact ⟨b, a, ha, axis, gram⟩

/-- Elementary `2 × 2` orthogonal row-to-column identity. -/
lemma ortho2_cols_of_rows {u₀₂ u₀₃ u₁₂ u₁₃ : ℝ}
    (h00 : u₀₂ * u₀₂ + u₀₃ * u₀₃ = 1)
    (h11 : u₁₂ * u₁₂ + u₁₃ * u₁₃ = 1)
    (h01 : u₀₂ * u₁₂ + u₀₃ * u₁₃ = 0) :
    u₀₂ * u₀₂ + u₁₂ * u₁₂ = 1 ∧
    u₀₃ * u₀₃ + u₁₃ * u₁₃ = 1 ∧
    u₀₂ * u₀₃ + u₁₂ * u₁₃ = 0 := by
  have cross_zero : (u₀₂ * u₀₃ + u₁₂ * u₁₃) ^ 2 + (u₀₂ * u₀₂ + u₁₂ * u₁₂ - 1) ^ 2 = 0 := by
    calc (u₀₂ * u₀₃ + u₁₂ * u₁₃) ^ 2 + (u₀₂ * u₀₂ + u₁₂ * u₁₂ - 1) ^ 2
        = (u₀₂ * u₁₂ + u₀₃ * u₁₃) ^ 2 +
            (u₀₂ * u₀₂ + u₁₂ * u₁₂ - 1) *
              ((u₀₂ * u₀₂ + u₀₃ * u₀₃ - 1) + (u₁₂ * u₁₂ + u₁₃ * u₁₃ - 1)) -
            (u₀₂ * u₀₂ + u₀₃ * u₀₃ - 1) * (u₁₂ * u₁₂ + u₁₃ * u₁₃ - 1) := by ring
      _ = 0 := by rw [h00, h11, h01]; ring
  have h1 : u₀₂ * u₀₂ + u₁₂ * u₁₂ = 1 := by
    have hsq0 : (u₀₂ * u₀₂ + u₁₂ * u₁₂ - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u₀₂ * u₀₃ + u₁₂ * u₁₃)]
    linarith [sq_eq_zero_iff.mp hsq0]
  have h3 : u₀₂ * u₀₃ + u₁₂ * u₁₃ = 0 := by
    have hsq0 : (u₀₂ * u₀₃ + u₁₂ * u₁₃) ^ 2 = 0 := by
      nlinarith [sq_nonneg (u₀₂ * u₀₂ + u₁₂ * u₁₂ - 1)]
    exact sq_eq_zero_iff.mp hsq0
  have h2 : u₀₃ * u₀₃ + u₁₃ * u₁₃ = 1 := by linarith [h00, h11, h1]
  exact ⟨h1, h2, h3⟩

/-- In `4`-dimensional Lorentzian signature, any vector `X ⊥ k` (`k ≠ 0` null) decomposes along
any orthonormal spacelike screen pair `E₀, E₁ ⊥ k` as `X = g(E₀, X) • E₀ + g(E₁, X) • E₁ + μ • k`. -/
theorem null_perp_decomp
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M)
    {k E₀ E₁ : TangentSpace I₄ p}
    (hk : k ≠ 0) (hkk : g.form p k k = 0)
    (hE₀₀ : g.form p E₀ E₀ = 1) (hE₁₁ : g.form p E₁ E₁ = 1) (hE₀₁ : g.form p E₀ E₁ = 0)
    (hE₀k : g.form p E₀ k = 0) (hE₁k : g.form p E₁ k = 0)
    {X : TangentSpace I₄ p} (hXk : g.form p X k = 0) :
    ∃ μ : ℝ, X = g.form p E₀ X • E₀ + g.form p E₁ X • E₁ + μ • k := by
  obtain ⟨b, a, ha, haxis, hgram⟩ := exists_aligned_null_basis4 g p hk hkk
  have h_expand : ∀ v : TangentSpace I₄ p, g.form p v k = 0 →
      v = (b.repr v 0) • (b 0 + b 1) + (b.repr v 2) • b 2 + (b.repr v 3) • b 3 := by
    intro v hvk
    have hsum := (b.sum_repr v).symm
    rw [Fin.sum_univ_four] at hsum
    have hpair : g.form p v (b 0 + b 1) = 0 := by
      rw [haxis]; simp only [map_smul, smul_eq_mul, hvk, mul_zero]
    have hpair_eval : g.form p v (b 0 + b 1) = -(b.repr v 0) + (b.repr v 1) := by
      conv_lhs => rw [hsum]
      simp [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hgram]
    have hc10 : b.repr v 1 = b.repr v 0 := by linarith
    conv_lhs => rw [hsum]
    rw [hc10]
    module
  have h_pair_perp : ∀ v w : TangentSpace I₄ p, g.form p v k = 0 → g.form p w k = 0 →
      g.form p v w = (b.repr v 2) * (b.repr w 2) + (b.repr v 3) * (b.repr w 3) := by
    intro v w hvk hwk
    conv_lhs => rw [h_expand v hvk, h_expand w hwk]
    simp [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hgram]
    ring
  let Z : TangentSpace I₄ p := X - g.form p E₀ X • E₀ - g.form p E₁ X • E₁
  have hZk : g.form p Z k = 0 := by
    dsimp only [Z]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hXk, hE₀k, hE₁k]
    ring
  have hE₁₀ : g.form p E₁ E₀ = 0 := (g.symmetric p E₁ E₀).trans hE₀₁
  have hE₀Z : g.form p E₀ Z = 0 := by
    dsimp only [Z]
    simp only [map_sub, map_smul, smul_eq_mul, hE₀₀, hE₀₁]
    ring
  have hE₁Z : g.form p E₁ Z = 0 := by
    dsimp only [Z]
    simp only [map_sub, map_smul, smul_eq_mul, hE₁₀, hE₁₁]
    ring
  have hortho := ortho2_cols_of_rows
    ((h_pair_perp E₀ E₀ hE₀k hE₀k).symm.trans hE₀₀)
    ((h_pair_perp E₁ E₁ hE₁k hE₁k).symm.trans hE₁₁)
    ((h_pair_perp E₀ E₁ hE₀k hE₁k).symm.trans hE₀₁)
  have hz₀ : b.repr E₀ 2 * b.repr Z 2 + b.repr E₀ 3 * b.repr Z 3 = 0 :=
    (h_pair_perp E₀ Z hE₀k hZk).symm.trans hE₀Z
  have hz₁ : b.repr E₁ 2 * b.repr Z 2 + b.repr E₁ 3 * b.repr Z 3 = 0 :=
    (h_pair_perp E₁ Z hE₁k hZk).symm.trans hE₁Z
  have hZ_norm_sq : (b.repr Z 2) ^ 2 + (b.repr Z 3) ^ 2 = 0 := by
    calc (b.repr Z 2) ^ 2 + (b.repr Z 3) ^ 2
        = (b.repr E₀ 2 * b.repr E₀ 2 + b.repr E₁ 2 * b.repr E₁ 2) * (b.repr Z 2) ^ 2 +
          2 * (b.repr E₀ 2 * b.repr E₀ 3 + b.repr E₁ 2 * b.repr E₁ 3) * (b.repr Z 2 * b.repr Z 3) +
          (b.repr E₀ 3 * b.repr E₀ 3 + b.repr E₁ 3 * b.repr E₁ 3) * (b.repr Z 3) ^ 2 := by
            rw [hortho.1, hortho.2.1, hortho.2.2]; ring
      _ = (b.repr E₀ 2 * b.repr Z 2 + b.repr E₀ 3 * b.repr Z 3) ^ 2 +
          (b.repr E₁ 2 * b.repr Z 2 + b.repr E₁ 3 * b.repr Z 3) ^ 2 := by ring
      _ = 0 := by rw [hz₀, hz₁]; ring
  have hZ2 : b.repr Z 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b.repr Z 3)])
  have hZ3 : b.repr Z 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b.repr Z 2)])
  have hZ_eq : Z = (b.repr Z 0 * a⁻¹) • k := by
    have hex := h_expand Z hZk
    rw [hZ2, hZ3, zero_smul, zero_smul, add_zero, add_zero, haxis, smul_smul] at hex
    exact hex
  refine ⟨b.repr Z 0 * a⁻¹, ?_⟩
  dsimp only [Z] at hZ_eq
  calc X = g.form p E₀ X • E₀ + g.form p E₁ X • E₁ +
        (X - g.form p E₀ X • E₀ - g.form p E₁ X • E₁) := by abel
    _ = g.form p E₀ X • E₀ + g.form p E₁ X • E₁ + (b.repr Z 0 * a⁻¹) • k := by rw [hZ_eq]

/-- `gramDet2` of any two vectors `X₀, X₁ ⊥ k` equals the square of the `2 × 2` screen matrix
determinant `det (g(E_i, X_j))`. -/
theorem gramDet2_eq_screen_det_sq
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M)
    {k E₀ E₁ : TangentSpace I₄ p}
    (hk : k ≠ 0) (hkk : g.form p k k = 0)
    (hE₀₀ : g.form p E₀ E₀ = 1) (hE₁₁ : g.form p E₁ E₁ = 1) (hE₀₁ : g.form p E₀ E₁ = 0)
    (hE₀k : g.form p E₀ k = 0) (hE₁k : g.form p E₁ k = 0)
    {X₀ X₁ : TangentSpace I₄ p} (hX₀k : g.form p X₀ k = 0) (hX₁k : g.form p X₁ k = 0) :
    let E : Fin 2 → TangentSpace I₄ p := ![E₀, E₁]
    let X : Fin 2 → TangentSpace I₄ p := ![X₀, X₁]
    gramDet2 g p X₀ X₁ = (Matrix.of fun i j : Fin 2 => g.form p (E i) (X j)).det ^ 2 := by
  obtain ⟨μ₀, hX₀⟩ := null_perp_decomp g p hk hkk hE₀₀ hE₁₁ hE₀₁ hE₀k hE₁k hX₀k
  obtain ⟨μ₁, hX₁⟩ := null_perp_decomp g p hk hkk hE₀₀ hE₁₁ hE₀₁ hE₀k hE₁k hX₁k
  have hE₁₀ : g.form p E₁ E₀ = 0 := (g.symmetric p E₁ E₀).trans hE₀₁
  have hkE₀ : g.form p k E₀ = 0 := (g.symmetric p k E₀).trans hE₀k
  have hkE₁ : g.form p k E₁ = 0 := (g.symmetric p k E₁).trans hE₁k
  let a₀₀ := g.form p E₀ X₀
  let a₁₀ := g.form p E₁ X₀
  let a₀₁ := g.form p E₀ X₁
  let a₁₁ := g.form p E₁ X₁
  have hp00 : g.form p X₀ X₀ = a₀₀ ^ 2 + a₁₀ ^ 2 := by
    conv_lhs => rw [hX₀]
    simp only [a₀₀, a₁₀, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hE₀₀, hE₁₁, hE₀₁, hE₁₀, hE₀k, hE₁k, hkE₀, hkE₁, hkk]
    ring
  have hp11 : g.form p X₁ X₁ = a₀₁ ^ 2 + a₁₁ ^ 2 := by
    conv_lhs => rw [hX₁]
    simp only [a₀₁, a₁₁, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hE₀₀, hE₁₁, hE₀₁, hE₁₀, hE₀k, hE₁k, hkE₀, hkE₁, hkk]
    ring
  have hp01 : g.form p X₀ X₁ = a₀₀ * a₀₁ + a₁₀ * a₁₁ := by
    conv_lhs => rw [hX₀, hX₁]
    simp only [a₀₀, a₁₀, a₀₁, a₁₁, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hE₀₀, hE₁₁, hE₀₁, hE₁₀, hE₀k, hE₁k, hkE₀, hkE₁, hkk]
    ring
  intro E X
  rw [det_matrix_fin2]
  change gramDet2 g p X₀ X₁ = (a₀₀ * a₁₁ - a₀₁ * a₁₀) ^ 2
  unfold gramDet2
  rw [hp00, hp11, hp01]
  ring

/-- **4D Null Screen Ricci Trace Identity:** for any nonzero null vector `k` and any orthonormal
spacelike pair `E₀, E₁ ⊥ k`, `g(E₀, R(E₀, k)k) + g(E₁, R(E₁, k)k) = Ric(k, k)`. -/
theorem screen_ricci_trace_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M)
    {k E₀ E₁ : TangentSpace I₄ p}
    (hk : k ≠ 0) (hkk : g.form p k k = 0)
    (hE₀₀ : g.form p E₀ E₀ = 1) (hE₁₁ : g.form p E₁ E₁ = 1) (hE₀₁ : g.form p E₀ E₁ = 0)
    (hE₀k : g.form p E₀ k = 0) (hE₁k : g.form p E₁ k = 0) :
    g.form p E₀ (curvatureTensor D hs ht p E₀ k k) +
      g.form p E₁ (curvatureTensor D hs ht p E₁ k k) =
    ricciTensor D hs ht p k k := by
  classical
  obtain ⟨b, a, ha, haxis, hgram⟩ := exists_aligned_null_basis4 g p hk hkk
  let R := curvatureTensor D hs ht p
  let F_op : TangentSpace I₄ p →ₗ[ℝ] TangentSpace I₄ p := ((R.flip k).flip k).toLinearMap
  have hF_apply (x : TangentSpace I₄ p) : F_op x = R x k k := rfl
  have hF_k : F_op k = 0 := by
    change R k k k = 0
    have hsk : R k k k = -R k k k := curvature_skew D (extend V₄ k) (extend V₄ k) (extend V₄ k) p
    have h0 : (2 : ℝ) • R k k k = 0 := by
      calc (2 : ℝ) • R k k k = R k k k + R k k k := two_smul ℝ _
        _ = R k k k + (-R k k k) := by conv_rhs => rw [← hsk]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have hF_null (v : TangentSpace I₄ p) : g.form p k (F_op v) = 0 := by
    rw [hF_apply, g.symmetric p k (R v k k)]
    have hsk := curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hcompat hs ht p v k k k
    linarith
  have hF_sym (u v : TangentSpace I₄ p) : g.form p u (F_op v) = g.form p v (F_op u) := by
    rw [hF_apply, hF_apply, g.symmetric p u (R v k k), g.symmetric p v (R u k k)]
    exact curvatureTensor_tidal_symm g D hcompat hs ht p v u k
  have hF_axis : F_op (b 0 + b 1) = 0 := by
    rw [haxis, map_smul, hF_k, smul_zero]
  have hnull_axis (v : TangentSpace I₄ p) : g.form p (b 0 + b 1) (F_op v) = 0 := by
    rw [haxis, map_smul, smul_apply, smul_eq_mul, hF_null v, mul_zero]
  let M_mat := LinearMap.toMatrix b b F_op
  have coef (i : Fin 4) : (g.form p (b i)).toLinearMap =
      (if i = 0 then -1 else 1 : ℝ) • b.coord i := by
    apply b.ext; intro j
    change g.form p (b i) (b j) = (if i = 0 then -1 else 1 : ℝ) * b.repr (b j) i
    rw [hgram]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  have entries (i j : Fin 4) : g.form p (b i) (F_op (b j)) =
      (if i = 0 then -1 else 1 : ℝ) * M_mat i j := by
    simpa only [M_mat, LinearMap.toMatrix_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, ContinuousLinearMap.coe_coe] using
      DFunLike.congr_fun (coef i) (F_op (b j))
  have col01 : M_mat 1 1 = -M_mat 1 0 := by
    have e := congrArg (b.coord 1) hF_axis
    simp only [map_add, map_zero] at e
    have e' : M_mat 1 0 + M_mat 1 1 = 0 := by
      simpa only [M_mat, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using e
    linarith
  have row01 : M_mat 1 0 = M_mat 0 0 := by
    have e := hnull_axis (b 0)
    simp only [map_add, add_apply, entries] at e
    norm_num at e
    linarith
  have htr_b : ricciTensor D hs ht p k k =
      g.form p (b 2) (F_op (b 2)) + g.form p (b 3) (F_op (b 3)) := by
    change LinearMap.trace ℝ (TangentSpace I₄ p) F_op = _
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    have h2 : g.form p (b 2) (F_op (b 2)) = M_mat 2 2 := by simpa using entries 2 2
    have h3 : g.form p (b 3) (F_op (b 3)) = M_mat 3 3 := by simpa using entries 3 3
    change M_mat 0 0 + M_mat 1 1 + M_mat 2 2 + M_mat 3 3 = _
    rw [h2, h3, col01, row01]
    ring
  have hb2k : g.form p (b 2) k = 0 := by
    have z : g.form p (b 2) (b 0 + b 1) = 0 := by simp [hgram]
    rw [haxis, map_smul, smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero ha)
  have hb3k : g.form p (b 3) k = 0 := by
    have z : g.form p (b 3) (b 0 + b 1) = 0 := by simp [hgram]
    rw [haxis, map_smul, smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero ha)
  have hb22 : g.form p (b 2) (b 2) = 1 := by simp [hgram]
  have hb33 : g.form p (b 3) (b 3) = 1 := by simp [hgram]
  have hb23 : g.form p (b 2) (b 3) = 0 := by simp [hgram]
  obtain ⟨μ₂, hb2_dec⟩ := null_perp_decomp g p hk hkk hE₀₀ hE₁₁ hE₀₁ hE₀k hE₁k hb2k
  obtain ⟨μ₃, hb3_dec⟩ := null_perp_decomp g p hk hkk hE₀₀ hE₁₁ hE₀₁ hE₀k hE₁k hb3k
  let u₂₀ := g.form p E₀ (b 2)
  let u₂₁ := g.form p E₁ (b 2)
  let u₃₀ := g.form p E₀ (b 3)
  let u₃₁ := g.form p E₁ (b 3)
  have hE₁₀ : g.form p E₁ E₀ = 0 := (g.symmetric p E₁ E₀).trans hE₀₁
  have hkE₀ : g.form p k E₀ = 0 := (g.symmetric p k E₀).trans hE₀k
  have hkE₁ : g.form p k E₁ = 0 := (g.symmetric p k E₁).trans hE₁k
  have hr22 : u₂₀ * u₂₀ + u₂₁ * u₂₁ = 1 := by
    have h := hb22
    conv_lhs at h => rw [hb2_dec]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hE₀₀, hE₁₁, hE₀₁, hE₁₀, hE₀k, hE₁k, hkE₀, hkE₁, hkk] at h
    dsimp only [u₂₀, u₂₁]
    linarith
  have hr33 : u₃₀ * u₃₀ + u₃₁ * u₃₁ = 1 := by
    have h := hb33
    conv_lhs at h => rw [hb3_dec]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hE₀₀, hE₁₁, hE₀₁, hE₁₀, hE₀k, hE₁k, hkE₀, hkE₁, hkk] at h
    dsimp only [u₃₀, u₃₁]
    linarith
  have hr23 : u₂₀ * u₃₀ + u₂₁ * u₃₁ = 0 := by
    have h := hb23
    conv_lhs at h => rw [hb2_dec, hb3_dec]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hE₀₀, hE₁₁, hE₀₁, hE₁₀, hE₀k, hE₁k, hkE₀, hkE₁, hkk] at h
    dsimp only [u₂₀, u₂₁, u₃₀, u₃₁]
    linarith
  have hcols := ortho2_cols_of_rows hr22 hr33 hr23
  have hFb2 : g.form p (b 2) (F_op (b 2)) =
      u₂₀ ^ 2 * g.form p E₀ (F_op E₀) + 2 * u₂₀ * u₂₁ * g.form p E₀ (F_op E₁) +
        u₂₁ ^ 2 * g.form p E₁ (F_op E₁) := by
    conv_lhs => rw [hb2_dec]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hF_k, map_zero, hF_null, hF_sym E₁ E₀]
    dsimp only [u₂₀, u₂₁]
    ring
  have hFb3 : g.form p (b 3) (F_op (b 3)) =
      u₃₀ ^ 2 * g.form p E₀ (F_op E₀) + 2 * u₃₀ * u₃₁ * g.form p E₀ (F_op E₁) +
        u₃₁ ^ 2 * g.form p E₁ (F_op E₁) := by
    conv_lhs => rw [hb3_dec]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hF_k, map_zero, hF_null, hF_sym E₁ E₀]
    dsimp only [u₃₀, u₃₁]
    ring
  rw [htr_b, hFb2, hFb3]
  change g.form p E₀ (F_op E₀) + g.form p E₁ (F_op E₁) = _
  calc g.form p E₀ (F_op E₀) + g.form p E₁ (F_op E₁)
      = (u₂₀ * u₂₀ + u₃₀ * u₃₀) * g.form p E₀ (F_op E₀) +
        2 * (u₂₀ * u₂₁ + u₃₀ * u₃₁) * g.form p E₀ (F_op E₁) +
        (u₂₁ * u₂₁ + u₃₁ * u₃₁) * g.form p E₁ (F_op E₁) := by
          rw [hcols.1, hcols.2.1, hcols.2.2]; ring
    _ = _ := by ring


/-! ### 2. `2 × 2` Optical Matrix Focusing ODE Without Matrix Inversion -/

/-- For a `2 × 2` Jacobi screen matrix `A''(s) = -R(s) A(s)` on `[0, b]` (`0 ≤ b`) with symmetric
`R(s)` of nonnegative trace, `A(0) = 1`, symmetric `A'(0)`, and `tr A'(0) ≤ 0`, if `det A(s) > 0`
on `[0, b]`, then `det A` is antitone on `[0, b]` and satisfies `0 < det A(s) ≤ 1`. -/
theorem det_antitone_of_pos_on_Icc
    {A A' R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ} (_hb : 0 ≤ b)
    (hA : ∀ s ∈ Icc (0 : ℝ) b, ∀ i j : Fin 2, HasDerivAt (fun r => A r i j) (A' s i j) s)
    (hA' : ∀ s ∈ Icc (0 : ℝ) b, ∀ i j : Fin 2,
      HasDerivAt (fun r => A' r i j) (-(R s 0 0 * A s 0 j + R s 0 1 * A s 1 j) * (if i = 0 then 1 else 0) -
        (R s 1 0 * A s 0 j + R s 1 1 * A s 1 j) * (if i = 1 then 1 else 0)) s)
    (hR_sym : ∀ s ∈ Icc (0 : ℝ) b, R s 0 1 = R s 1 0)
    (hR_tr : ∀ s ∈ Icc (0 : ℝ) b, 0 ≤ R s 0 0 + R s 1 1)
    (hA0 : A 0 0 0 = 1 ∧ A 0 1 1 = 1 ∧ A 0 0 1 = 0 ∧ A 0 1 0 = 0)
    (hA'0_sym : A' 0 0 1 = A' 0 1 0)
    (hA'0_tr : A' 0 0 0 + A' 0 1 1 ≤ 0)
    (hpos : ∀ s ∈ Icc (0 : ℝ) b, 0 < (A s).det) :
    AntitoneOn (fun s => (A s).det) (Icc (0 : ℝ) b) ∧
      ∀ s ∈ Icc (0 : ℝ) b, (A s).det ≤ 1 := by
  let δ : ℝ → ℝ := fun s => A s 0 0 * A s 1 1 - A s 0 1 * A s 1 0
  let δ' : ℝ → ℝ := fun s =>
    A' s 0 0 * A s 1 1 + A s 0 0 * A' s 1 1 - A' s 0 1 * A s 1 0 - A s 0 1 * A' s 1 0
  let wron : ℝ → ℝ := fun s =>
    (A s 0 0 * A' s 0 1 + A s 1 0 * A' s 1 1) - (A' s 0 0 * A s 0 1 + A' s 1 0 * A s 1 1)
  have hδ_eq : ∀ s : ℝ, (A s).det = δ s := fun s => det_matrix_fin2 (A s)
  have hA''00 : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun r => A' r 0 0) (-(R s 0 0 * A s 0 0 + R s 0 1 * A s 1 0)) s := by
    intro s hs; simpa using hA' s hs 0 0
  have hA''01 : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun r => A' r 0 1) (-(R s 0 0 * A s 0 1 + R s 0 1 * A s 1 1)) s := by
    intro s hs; simpa using hA' s hs 0 1
  have hA''10 : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun r => A' r 1 0) (-(R s 1 0 * A s 0 0 + R s 1 1 * A s 1 0)) s := by
    intro s hs; simpa using hA' s hs 1 0
  have hA''11 : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun r => A' r 1 1) (-(R s 1 0 * A s 0 1 + R s 1 1 * A s 1 1)) s := by
    intro s hs; simpa using hA' s hs 1 1
  have hwron_deriv : ∀ s ∈ Icc (0 : ℝ) b, HasDerivAt wron 0 s := by
    intro s hs
    have hd := (((hA s hs 0 0).mul (hA''01 s hs)).add ((hA s hs 1 0).mul (hA''11 s hs))).sub
      (((hA''00 s hs).mul (hA s hs 0 1)).add ((hA''10 s hs).mul (hA s hs 1 1)))
    convert hd using 1
    rw [hR_sym s hs]
    ring
  have hwron_cont : ContinuousOn wron (Icc (0 : ℝ) b) := fun s hs =>
    (hwron_deriv s hs).continuousAt.continuousWithinAt
  have hwron_zero : ∀ s ∈ Icc (0 : ℝ) b, wron s = 0 := by
    have hwron0 : wron 0 = 0 := by
      dsimp only [wron]
      rw [hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2, hA'0_sym]
      ring
    have hconst : ∀ s ∈ Icc (0 : ℝ) b, wron s = wron 0 := by
      intro s hs
      have hle : wron s ≤ wron 0 :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hwron_cont
          (fun r hr => (hwron_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hwron_deriv r (interior_subset hr)).deriv])
          ⟨le_rfl, _hb⟩ hs hs.1
      have hge : wron 0 ≤ wron s :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hwron_cont
          (fun r hr => (hwron_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by rw [(hwron_deriv r (interior_subset hr)).deriv])
          ⟨le_rfl, _hb⟩ hs hs.1
      exact le_antisymm hle hge
    intro s hs
    rw [hconst s hs, hwron0]
  have hδ_deriv : ∀ s ∈ Icc (0 : ℝ) b, HasDerivAt δ (δ' s) s := by
    intro s hs
    have hd := ((hA s hs 0 0).mul (hA s hs 1 1)).sub ((hA s hs 0 1).mul (hA s hs 1 0))
    convert hd using 1
    dsimp only [δ']
    ring
  let δ'' : ℝ → ℝ := fun s =>
    -(R s 0 0 + R s 1 1) * δ s + 2 * (A' s 0 0 * A' s 1 1 - A' s 0 1 * A' s 1 0)
  have hδ'_deriv : ∀ s ∈ Icc (0 : ℝ) b, HasDerivAt δ' (δ'' s) s := by
    intro s hs
    have hd := ((((hA''00 s hs).mul (hA s hs 1 1)).add ((hA s hs 0 0).mul (hA''11 s hs))).sub
      ((hA''01 s hs).mul (hA s hs 1 0))).sub ((hA s hs 0 1).mul (hA''10 s hs))
    convert hd using 1
    dsimp only [δ'', δ]
    ring
  let q : ℝ → ℝ := fun s => δ' s / Real.sqrt (δ s)
  have hq_deriv : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivAt q ((δ s * δ'' s - (1 / 2 : ℝ) * (δ' s) ^ 2) / (δ s * Real.sqrt (δ s))) s := by
    intro s hs
    have hδs_pos : 0 < δ s := by rw [← hδ_eq s]; exact hpos s hs
    have hsqrt_pos : 0 < Real.sqrt (δ s) := Real.sqrt_pos.mpr hδs_pos
    have hsqrt_d : HasDerivAt (fun r => Real.sqrt (δ r)) (δ' s / (2 * Real.sqrt (δ s))) s :=
      (hδ_deriv s hs).sqrt hδs_pos.ne'
    have hd := (hδ'_deriv s hs).div hsqrt_d hsqrt_pos.ne'
    convert hd using 1
    have hsq : Real.sqrt (δ s) ^ 2 = δ s := Real.sq_sqrt hδs_pos.le
    field_simp [hδs_pos.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hq_nonpos_deriv : ∀ s ∈ Icc (0 : ℝ) b,
      (δ s * δ'' s - (1 / 2 : ℝ) * (δ' s) ^ 2) / (δ s * Real.sqrt (δ s)) ≤ 0 := by
    intro s hs
    have hδs_pos : 0 < δ s := by rw [← hδ_eq s]; exact hpos s hs
    have hdenom_pos : 0 < δ s * Real.sqrt (δ s) :=
      mul_pos hδs_pos (Real.sqrt_pos.mpr hδs_pos)
    apply div_nonpos_of_nonpos_of_nonneg _ hdenom_pos.le
    let C₀₀ := A' s 0 0 * A s 1 1 - A' s 0 1 * A s 1 0
    let C₁₁ := -A' s 1 0 * A s 0 1 + A' s 1 1 * A s 0 0
    let C₀₁ := -A' s 0 0 * A s 0 1 + A' s 0 1 * A s 0 0
    have hwrons : wron s = 0 := hwron_zero s hs
    have hid : δ s * δ'' s - (1 / 2 : ℝ) * (δ' s) ^ 2 =
        -(R s 0 0 + R s 1 1) * (δ s) ^ 2 - (1 / 2 : ℝ) * (C₀₀ - C₁₁) ^ 2 - 2 * C₀₁ ^ 2 +
          2 * C₀₁ * wron s := by
      dsimp only [δ'', δ, δ', C₀₀, C₁₁, C₀₁, wron]
      ring
    rw [hid, hwrons, mul_zero, add_zero]
    have htr := hR_tr s hs
    nlinarith [sq_nonneg (δ s), sq_nonneg (C₀₀ - C₁₁), sq_nonneg C₀₁]
  have hq_anti : AntitoneOn q (Icc (0 : ℝ) b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
      (fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hq_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hq_deriv s (interior_subset hs)).deriv]
        exact hq_nonpos_deriv s (interior_subset hs))
  have hδ0 : δ 0 = 1 := by
    dsimp only [δ]; rw [hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2]; ring
  have hq0 : q 0 ≤ 0 := by
    dsimp only [q, δ']
    rw [hδ0, Real.sqrt_one, div_one, hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2]
    linarith [hA'0_tr]
  have hδ'_nonpos : ∀ s ∈ Icc (0 : ℝ) b, δ' s ≤ 0 := by
    intro s hs
    have hqs : q s ≤ 0 := (hq_anti ⟨le_rfl, _hb⟩ hs hs.1).trans hq0
    have hsqrt_pos : 0 < Real.sqrt (δ s) :=
      Real.sqrt_pos.mpr (by rw [← hδ_eq s]; exact hpos s hs)
    have hmul := mul_nonpos_of_nonpos_of_nonneg hqs hsqrt_pos.le
    dsimp only [q] at hmul
    rwa [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
  have hδ_anti : AntitoneOn δ (Icc (0 : ℝ) b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
      (fun s hs => (hδ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hδ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hδ_deriv s (interior_subset hs)).deriv]
        exact hδ'_nonpos s (interior_subset hs))
  refine ⟨?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ h12
    change (A s₂).det ≤ (A s₁).det
    rw [hδ_eq s₁, hδ_eq s₂]
    exact hδ_anti hs₁ hs₂ h12
  · intro s hs
    rw [hδ_eq s, ← hδ0]
    exact hδ_anti ⟨le_rfl, _hb⟩ hs hs.1

/-- Endpoint focusing bound `(det A(T))² ≤ 1` assuming only `det A(s) ≠ 0` on `[0, T)` (allowing
`det A(T) = 0` at a focal endpoint `T`). -/
theorem det_sq_le_one_of_ne_zero_on_Ico
    {A A' R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2, HasDerivAt (fun r => A r i j) (A' s i j) s)
    (hA' : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2,
      HasDerivAt (fun r => A' r i j) (-(R s 0 0 * A s 0 j + R s 0 1 * A s 1 j) * (if i = 0 then 1 else 0) -
        (R s 1 0 * A s 0 j + R s 1 1 * A s 1 j) * (if i = 1 then 1 else 0)) s)
    (hR_sym : ∀ s ∈ Icc (0 : ℝ) T, R s 0 1 = R s 1 0)
    (hR_tr : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ R s 0 0 + R s 1 1)
    (hA0 : A 0 0 0 = 1 ∧ A 0 1 1 = 1 ∧ A 0 0 1 = 0 ∧ A 0 1 0 = 0)
    (hA'0_sym : A' 0 0 1 = A' 0 1 0)
    (hA'0_tr : A' 0 0 0 + A' 0 1 1 ≤ 0)
    (hne : ∀ s ∈ Ico (0 : ℝ) T, (A s).det ≠ 0) :
    (A T).det ^ 2 ≤ 1 := by
  have hdet0 : (A 0).det = 1 := by
    rw [det_matrix_fin2, hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2]; ring
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [hdet0]; norm_num
  · have hdet_cont : ContinuousOn (fun s => (A s).det) (Icc (0 : ℝ) T) := by
      intro s hs
      have h00 := (hA s hs 0 0).continuousAt.continuousWithinAt (s := Icc 0 T)
      have h11 := (hA s hs 1 1).continuousAt.continuousWithinAt (s := Icc 0 T)
      have h01 := (hA s hs 0 1).continuousAt.continuousWithinAt (s := Icc 0 T)
      have h10 := (hA s hs 1 0).continuousAt.continuousWithinAt (s := Icc 0 T)
      have hsub : ContinuousWithinAt (fun r => A r 0 0 * A r 1 1 - A r 0 1 * A r 1 0) (Icc 0 T) s :=
        (h00.mul h11).sub (h01.mul h10)
      simpa only [det_matrix_fin2] using hsub
    have hpos_Ico : ∀ s ∈ Ico (0 : ℝ) T, 0 < (A s).det := by
      intro s hs
      by_contra hnot_pos
      have hlt0 : (A s).det < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) (hne s hs)
      obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' hs.1
        (hdet_cont.mono (Icc_subset_Icc_right hs.2.le))
        (⟨hlt0.le, by rw [hdet0]; exact zero_le_one⟩ : (0 : ℝ) ∈ Icc ((A s).det) ((A 0).det))
      exact hne c ⟨hc_mem.1, lt_of_le_of_lt hc_mem.2 hs.2⟩ hc_zero
    have h_b : ∀ s ∈ Ioo (0 : ℝ) T, 0 ≤ (A s).det ∧ (A s).det ≤ 1 := by
      intro s hs
      have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hs.2.le
      have hbound := (det_antitone_of_pos_on_Icc hs.1.le
        (fun r hr => hA r (hsub hr))
        (fun r hr => hA' r (hsub hr))
        (fun r hr => hR_sym r (hsub hr))
        (fun r hr => hR_tr r (hsub hr))
        hA0 hA'0_sym hA'0_tr
        (fun r hr => hpos_Ico r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩)).2 s ⟨hs.1.le, le_rfl⟩
      exact ⟨(hpos_Ico s ⟨hs.1.le, hs.2⟩).le, hbound⟩
    have hdet_cat : ContinuousAt (fun s => (A s).det) T := by
      have h00 := (hA T ⟨hT_pos.le, le_rfl⟩ 0 0).continuousAt
      have h11 := (hA T ⟨hT_pos.le, le_rfl⟩ 1 1).continuousAt
      have h01 := (hA T ⟨hT_pos.le, le_rfl⟩ 0 1).continuousAt
      have h10 := (hA T ⟨hT_pos.le, le_rfl⟩ 1 0).continuousAt
      have hsub : ContinuousAt (fun r => A r 0 0 * A r 1 1 - A r 0 1 * A r 1 0) T :=
        (h00.mul h11).sub (h01.mul h10)
      simpa only [det_matrix_fin2] using hsub
    let seq : ℕ → ℝ := fun n => T - T / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (0 : ℝ) T := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      have hdiv_pos : 0 < T / ((n : ℝ) + 2) := div_pos hT_pos (by linarith)
      have hdiv_lt : T / ((n : ℝ) + 2) < T := div_lt_self hT_pos hden
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝 T) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (T / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsub_eq : seq n - T = -(T / ((n : ℝ) + 2)) := by dsimp [seq]; ring
      rw [hsub_eq, abs_neg, abs_of_pos (div_pos hT_pos hden), div_lt_iff₀ hden]
      have hN' : T < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    have hlim : Tendsto (fun n : ℕ => (A (seq n)).det) atTop (𝓝 ((A T).det)) :=
      hdet_cat.tendsto.comp hseq_lim
    have hge0 : 0 ≤ (A T).det :=
      ge_of_tendsto hlim (Eventually.of_forall fun n => (h_b (seq n) (hseq_mem n)).1)
    have hle1 : (A T).det ≤ 1 :=
      le_of_tendsto hlim (Eventually.of_forall fun n => (h_b (seq n) (hseq_mem n)).2)
    nlinarith


/-! ### 3. Torsion-Free Mixed Covariant Derivative Symmetry & Local Null Normal Frames -/

/-- Symmetry Lemma (`D_s ∂_ε α = D_ε ∂_s α`) for any smooth two-parameter map `α : ℝ × ℝ → M` under a
torsion-free connection `D.torsion = 0`. -/
theorem alongRate_comm_of_torsion_free
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (ht : D.torsion = 0)
    {α : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {s₀ ε₀ : ℝ} (hz₀ : (s₀, ε₀) ∈ U)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α U) :
    Jacobi.alongRate D (fun s => α (s, ε₀))
      (fun s => curveVelocity (I := I₄) (fun ε => α (s, ε)) ε₀) s₀ =
    Jacobi.alongRate D (fun ε => α (s₀, ε))
      (fun ε => curveVelocity (I := I₄) (fun s => α (s, ε)) s₀) ε₀ := by
  let p := α (s₀, ε₀)
  let c := chartAt V₄ p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source V₄ p
  let O : Set (ℝ × ℝ) := U ∩ α ⁻¹' c.source
  have hO : IsOpen O := hα.continuousOn.isOpen_inter_preimage hU c.open_source
  have hzO : (s₀, ε₀) ∈ O := ⟨hz₀, hp⟩
  let F : ℝ × ℝ → V₄ := fun z => c (α z)
  have hF_sm : ContDiffOn ℝ ∞ F O := by
    intro z hz
    have h1 := hα.contMDiffAt (hU.mem_nhds hz.1)
    have h2 := contMDiffAt_of_mem_maximalAtlas hc hz.2
    exact (h2.comp z h1).contDiffAt.contDiffWithinAt
  have hF_at : ContDiffAt ℝ ∞ F (s₀, ε₀) := hF_sm.contDiffAt (hO.mem_nhds hzO)
  let γ₁ : ℝ → M := fun s => α (s, ε₀)
  let V₁ : (s : ℝ) → TangentSpace I₄ (γ₁ s) :=
    fun s => curveVelocity (I := I₄) (fun ε => α (s, ε)) ε₀
  let γ₂ : ℝ → M := fun ε => α (s₀, ε)
  let V₂ : (ε : ℝ) → TangentSpace I₄ (γ₂ ε) :=
    fun ε => curveVelocity (I := I₄) (fun s => α (s, ε)) s₀
  have hγ₁_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ₁ s₀ :=
    (hα.contMDiffAt (hU.mem_nhds hz₀)).comp s₀
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hγ₂_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ₂ ε₀ :=
    (hα.contMDiffAt (hU.mem_nhds hz₀)).comp ε₀
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hcf₁_ev : chartField c γ₁ V₁ =ᶠ[𝓝 s₀] fun s => fderiv ℝ F (s, ε₀) ((0 : ℝ), (1 : ℝ)) := by
    have hmem : {s : ℝ | (s, ε₀) ∈ O} ∈ 𝓝 s₀ :=
      (isOpen_iff_mem_nhds.mp (hO.preimage (continuous_id.prodMk continuous_const))) s₀ hzO
    filter_upwards [hmem] with s hs_mem
    have hα_z : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α (s, ε₀) := hα.contMDiffAt (hU.mem_nhds hs_mem.1)
    have hc_z : ContMDiffAt I₄ I₄ ∞ c (α (s, ε₀)) := contMDiffAt_of_mem_maximalAtlas hc hs_mem.2
    have hline : HasDerivAt (fun ε : ℝ => (s, ε)) ((0 : ℝ), (1 : ℝ)) ε₀ :=
      (hasDerivAt_const ε₀ s).prodMk (hasDerivAt_id ε₀)
    have hα_slice : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun ε => α (s, ε)) ε₀ :=
      hα_z.comp ε₀ (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
      (g := (c : M → V₄)) (f := fun ε => α (s, ε)) ε₀
      (hc_z.mdifferentiableAt (by simp)) (hα_slice.mdifferentiableAt (by simp)) (1 : ℝ)
    have hF_z : DifferentiableAt ℝ F (s, ε₀) :=
      (hF_sm.contDiffAt (hO.mem_nhds hs_mem)).differentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun ε => α (s, ε)) ε₀ (1 : ℝ) =
        fderiv ℝ F (s, ε₀) ((0 : ℝ), (1 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      exact (hF_z.hasFDerivAt.comp_hasDerivAt ε₀ hline).deriv
    exact h1.symm.trans h2
  have hcf₂_ev : chartField c γ₂ V₂ =ᶠ[𝓝 ε₀] fun ε => fderiv ℝ F (s₀, ε) ((1 : ℝ), (0 : ℝ)) := by
    have hmem : {ε : ℝ | (s₀, ε) ∈ O} ∈ 𝓝 ε₀ :=
      (isOpen_iff_mem_nhds.mp (hO.preimage (continuous_const.prodMk continuous_id))) ε₀ hzO
    filter_upwards [hmem] with ε hε_mem
    have hα_z : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α (s₀, ε) := hα.contMDiffAt (hU.mem_nhds hε_mem.1)
    have hc_z : ContMDiffAt I₄ I₄ ∞ c (α (s₀, ε)) := contMDiffAt_of_mem_maximalAtlas hc hε_mem.2
    have hline : HasDerivAt (fun s : ℝ => (s, ε)) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ ε)
    have hα_slice : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s => α (s, ε)) s₀ :=
      hα_z.comp s₀ (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
      (g := (c : M → V₄)) (f := fun s => α (s, ε)) s₀
      (hc_z.mdifferentiableAt (by simp)) (hα_slice.mdifferentiableAt (by simp)) (1 : ℝ)
    have hF_z : DifferentiableAt ℝ F (s₀, ε) :=
      (hF_sm.contDiffAt (hO.mem_nhds hε_mem)).differentiableAt (by simp)
    have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun s => α (s, ε)) s₀ (1 : ℝ) =
        fderiv ℝ F (s₀, ε) ((1 : ℝ), (0 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      exact (hF_z.hasFDerivAt.comp_hasDerivAt s₀ hline).deriv
    exact h1.symm.trans h2
  have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F z) (s₀, ε₀) :=
    hF_at.fderiv_right (by simp)
  have hV₁_sm : Jacobi.SmoothAt γ₁ V₁ s₀ := by
    apply Jacobi.smoothAt_of_chartField hγ₁_sm
    have hcd : ContDiffAt ℝ ∞ (fun s => fderiv ℝ F (s, ε₀) ((0 : ℝ), (1 : ℝ))) s₀ :=
      (hF_d1.comp s₀ (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
    exact hcd.congr_of_eventuallyEq hcf₁_ev
  have hV₂_sm : Jacobi.SmoothAt γ₂ V₂ ε₀ := by
    apply Jacobi.smoothAt_of_chartField hγ₂_sm
    have hcd : ContDiffAt ℝ ∞ (fun ε => fderiv ℝ F (s₀, ε) ((1 : ℝ), (0 : ℝ))) ε₀ :=
      (hF_d1.comp ε₀ (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    exact hcd.congr_of_eventuallyEq hcf₂_ev
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (s₀, ε₀) := hF_d1.differentiableAt (by simp)
  have hd₁ : deriv (chartField c γ₁ V₁) s₀ =
      fderiv ℝ (fderiv ℝ F) (s₀, ε₀) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    rw [hcf₁_ev.deriv_eq]
    have hev : HasFDerivAt (fun z => fderiv ℝ F z ((0 : ℝ), (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ V₄ ((0 : ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ F) (s₀, ε₀))) (s₀, ε₀) :=
      (ContinuousLinearMap.apply ℝ V₄ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (s₀, ε₀) hdF.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (s, ε₀)) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ ε₀)
    exact (hev.comp_hasDerivAt s₀ hline).deriv
  have hd₂ : deriv (chartField c γ₂ V₂) ε₀ =
      fderiv ℝ (fderiv ℝ F) (s₀, ε₀) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    rw [hcf₂_ev.deriv_eq]
    have hev : HasFDerivAt (fun z => fderiv ℝ F z ((1 : ℝ), (0 : ℝ)))
        ((ContinuousLinearMap.apply ℝ V₄ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ F) (s₀, ε₀))) (s₀, ε₀) :=
      (ContinuousLinearMap.apply ℝ V₄ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s₀, ε₀) hdF.hasFDerivAt
    have hline : HasDerivAt (fun ε : ℝ => (s₀, ε)) ((0 : ℝ), (1 : ℝ)) ε₀ :=
      (hasDerivAt_const ε₀ s₀).prodMk (hasDerivAt_id ε₀)
    exact (hev.comp_hasDerivAt ε₀ hline).deriv
  have hvel₁ : chartVelocity c γ₁ s₀ = fderiv ℝ F (s₀, ε₀) ((1 : ℝ), (0 : ℝ)) :=
    hcf₂_ev.self_of_nhds
  have hvel₂ : chartVelocity c γ₂ ε₀ = fderiv ℝ F (s₀, ε₀) ((0 : ℝ), (1 : ℝ)) :=
    hcf₁_ev.self_of_nhds
  apply (AtlasChart.deriv_invertible c hc hp).injective
  have hr₁ := Jacobi.alongRate_chart D c hc hp hγ₁_sm hV₁_sm
  have hr₂ := Jacobi.alongRate_chart D c hc hp hγ₂_sm hV₂_sm
  change chartField c γ₁ (Jacobi.alongRate D γ₁ V₁) s₀ =
    chartField c γ₂ (Jacobi.alongRate D γ₂ V₂) ε₀
  rw [hr₁, hr₂, hd₁, hd₂, hcf₁_ev.self_of_nhds, hcf₂_ev.self_of_nhds, hvel₁, hvel₂,
    (hF_at.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))]
  congr 1
  exact AtlasChart.connectionSymbol_symmetric D ht c hc hp
    (fderiv ℝ F (s₀, ε₀) ((0 : ℝ), (1 : ℝ)))
    (fderiv ℝ F (s₀, ε₀) ((1 : ℝ), (0 : ℝ)))

/-- Any smooth ambient vector field `X` on an open set `U_M ⊆ M` has zero `alongRate` along a smooth
curve `γ` at any parameter `t₀` where `γ(t₀) ∈ U_M` and `curveVelocity γ t₀ = 0`. -/
theorem alongRate_ambient_zero_of_vel_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    {U_M : Set M} (hU_M : IsOpen U_M)
    {X : (q : M) → TangentSpace I₄ q}
    (hX : ContMDiffOn I₄ (𝓘(ℝ, V₄)).tangent ∞ (fun q => TotalSpace.mk' V₄ q (X q)) U_M)
    {γ : ℝ → M} {t₀ : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ t₀)
    (hp₀ : γ t₀ ∈ U_M)
    (hvel0 : (curveVelocity (I := I₄) γ t₀ : V₄) = 0) :
    Jacobi.alongRate D γ (fun t => X (γ t)) t₀ = 0 := by
  let p := γ t₀
  let c := chartAt V₄ p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source V₄ p
  have hcv0 : chartVelocity c γ t₀ = 0 := by
    change mvfderiv I₄ c (γ t₀) (curveVelocity (I := I₄) γ t₀) = 0
    have h0 : curveVelocity (I := I₄) γ t₀ = (0 : TangentSpace I₄ (γ t₀)) := hvel0
    rw [h0, map_zero]
  let GX : V₄ → V₄ := fun y =>
    (trivializationAt V₄ (TangentSpace I₄) p (TotalSpace.mk' V₄ (c.symm y) (X (c.symm y)))).2
  have hGX_cd : ContDiffAt ℝ ∞ GX (c p) := by
    have hsymm : ContMDiffAt I₄ I₄ ∞ c.symm (c p) :=
      contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)
    have hX_at : ContMDiffAt I₄ (𝓘(ℝ, V₄)).tangent ∞
        (fun q => TotalSpace.mk' V₄ q (X q)) (c.symm (c p)) := by
      rw [c.left_inv hp]
      exact hX.contMDiffAt (hU_M.mem_nhds hp₀)
    have hcomp := hX_at.comp (c p) hsymm
    have htriv := (Bundle.contMDiffAt_totalSpace.mp hcomp).2.contDiffAt
    dsimp only [Function.comp_apply] at htriv
    rw [c.left_inv hp] at htriv
    exact htriv
  have hcf_ev : chartField c γ (fun t => X (γ t)) =ᶠ[𝓝 t₀] fun t => GX (c (γ t)) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with t ht_src
    dsimp only [GX, chartField]
    rw [c.left_inv ht_src]
    have e := AtlasConnection.mvfderiv_chart_trivialization p (γ t) ht_src
    rw [e]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt V₄ (TangentSpace I₄) p) ht_src (X (γ t)))
  have hpos : HasDerivAt (fun t => c (γ t)) (chartVelocity c γ t₀) t₀ :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hγ
  have hd_cf : deriv (chartField c γ (fun t => X (γ t))) t₀ = 0 := by
    rw [hcf_ev.deriv_eq]
    have hhd := (hGX_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ hpos
    change HasDerivAt (fun t => GX (c (γ t)))
      (fderiv ℝ GX (c p) (chartVelocity c γ t₀)) t₀ at hhd
    rw [hhd.deriv, hcv0, map_zero]
  unfold Jacobi.alongRate
  change AtlasChart.field c
    (deriv (chartField c γ (fun t => X (γ t))) t₀ +
      AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) c D (γ t₀)
        (chartField c γ (fun t => X (γ t)) t₀) (chartVelocity c γ t₀)) (γ t₀) = 0
  rw [hd_cf, hcv0, map_zero, add_zero]
  simp [AtlasChart.field, VectorField.mpullback]

/-- Smoothness of `(Real.sqrt (f x))⁻¹` on an open set where `f > 0`. -/
private lemma contMDiffOn_inv_sqrt
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S]
    {f : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hf : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ f U) (hpos : ∀ x ∈ U, 0 < f x) :
    ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ (fun x => (Real.sqrt (f x))⁻¹) U := by
  intro x hx
  have hfa : ContMDiffAt I₂ 𝓘(ℝ, ℝ) ∞ f x := hf.contMDiffAt (hU.mem_nhds hx)
  have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.sqrt t)⁻¹) (f x) :=
    (contDiffAt_id.sqrt (hpos x hx).ne').inv (Real.sqrt_pos.mpr (hpos x hx)).ne'
  exact (hcd.contMDiffAt.comp x hfa).contMDiffWithinAt

private lemma contMDiffOn_mul_real
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S]
    {f₁ f₂ : S → ℝ} {U : Set S} (hU : IsOpen U)
    (h₁ : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ f₁ U) (h₂ : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ f₂ U) :
    ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ (fun x => f₁ x * f₂ x) U := by
  intro x hx
  have ha₁ := h₁.contMDiffAt (hU.mem_nhds hx)
  have ha₂ := h₂.contMDiffAt (hU.mem_nhds hx)
  have hmul : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  exact (hmul.contDiffAt.contMDiffAt.comp x (ha₁.prodMk_space ha₂)).contMDiffWithinAt

private lemma contMDiffOn_bilin_eval
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S]
    {B : S → V₄ →L[ℝ] V₄ →L[ℝ] ℝ} {u v : S → V₄} {U : Set S}
    (hB : ContMDiffOn I₂ 𝓘(ℝ, V₄ →L[ℝ] V₄ →L[ℝ] ℝ) ∞ B U)
    (hu : ContMDiffOn I₂ I₄ ∞ u U) (hv : ContMDiffOn I₂ I₄ ∞ v U) :
    ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ (fun x => B x (u x) (v x)) U :=
  (hB.clm_apply hu).clm_apply hv

private lemma inv_sqrt_mul_self {y : ℝ} (hy : 0 < y) :
    (Real.sqrt y)⁻¹ * ((Real.sqrt y)⁻¹ * y) = 1 := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  calc (Real.sqrt y)⁻¹ * ((Real.sqrt y)⁻¹ * y)
      = (Real.sqrt y)⁻¹ * ((Real.sqrt y)⁻¹ * (Real.sqrt y * Real.sqrt y)) := by
          rw [Real.mul_self_sqrt hy.le]
    _ = ((Real.sqrt y)⁻¹ * Real.sqrt y) * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hs]; ring

private lemma inv_sqrt_mul_neg_self {y : ℝ} (hy : y < 0) :
    (Real.sqrt (-y))⁻¹ * ((Real.sqrt (-y))⁻¹ * y) = -1 := by
  have hpos : 0 < -y := neg_pos.mpr hy
  have h := inv_sqrt_mul_self hpos
  linarith

/-- Smoothness helper for a tangent section on `S` expressed in a single chart `e_S`. -/
private lemma smooth_tangent_S_of_chartCoord
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {e_S : OpenPartialHomeomorph S V₂} (he_S : e_S ∈ IsManifold.maximalAtlas I₂ ∞ S)
    {U_S : Set S} (hU_S : IsOpen U_S) (hsub : U_S ⊆ e_S.source)
    {V_c : S → V₂} (hVc : ContMDiffOn I₂ I₂ ∞ V_c U_S) :
    ContMDiffOn I₂ (𝓘(ℝ, V₂)).tangent ∞
      (fun x => TotalSpace.mk' V₂ x (AtlasChart.field e_S (V_c x) x)) U_S := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let d := chartAt V₂ x
  have hd : d ∈ IsManifold.maximalAtlas I₂ ∞ S := IsManifold.chart_mem_maximalAtlas x
  have htr : ContDiffAt ℝ ∞ (fun y : V₂ => fderiv ℝ (fun z => d (e_S.symm z)) y) (e_S x) := by
    have hcd : ContDiffAt ℝ ∞ (fun z => d (e_S.symm z)) (e_S x) :=
      ((contMDiffAt_of_mem_maximalAtlas hd (by rw [e_S.left_inv (hsub hx)]; exact mem_chart_source V₂ x)).comp
        (e_S x) (contMDiffAt_symm_of_mem_maximalAtlas he_S (e_S.map_source (hsub hx)))).contDiffAt
    exact hcd.fderiv_right (by simp)
  have heS_at : ContMDiffAt I₂ I₂ ∞ (e_S : S → V₂) x :=
    contMDiffAt_of_mem_maximalAtlas he_S (hsub hx)
  have hVc_at : ContMDiffAt I₂ I₂ ∞ V_c x := hVc.contMDiffAt (hU_S.mem_nhds hx)
  have hsm : ContMDiffAt I₂ I₂ ∞
      (fun z => fderiv ℝ (fun w => d (e_S.symm w)) (e_S z) (V_c z)) x :=
    (htr.contMDiffAt.comp x heS_at).clm_apply hVc_at
  apply hsm.congr_of_eventuallyEq
  filter_upwards [hU_S.mem_nhds hx, d.open_source.mem_nhds (mem_chart_source V₂ x)] with z hzU hzd
  have h1 := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt V₂ (TangentSpace I₂) x) hzd (AtlasChart.field e_S (V_c z) z)
  have h2 := DFunLike.congr_fun (AtlasConnection.mvfderiv_chart_trivialization x z hzd)
    (AtlasChart.field e_S (V_c z) z)
  have h3 : mvfderiv I₂ d z (AtlasChart.field e_S (V_c z) z) =
      fderiv ℝ (fun w => d (e_S.symm w)) (e_S z) (V_c z) := by
    rw [← GeodesicExponential.transition_velocity e_S d he_S (hsub hzU)]
    exact congrArg (fderiv ℝ (fun w => d (e_S.symm w)) (e_S z))
      (AtlasChart.push_field e_S he_S (V_c z) (hsub hzU))
  exact (h1.symm.trans h2.symm).trans h3

/-- Smoothness helper for an ambient tangent section along `ι : S → M` expressed in a chart `e_M`. -/
private lemma smooth_tangent_M_along_of_chartCoord
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {S : Type*} [TopologicalSpace S] [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {ι : S → M} (hι : ContMDiff I₂ I₄ ∞ ι)
    {e_M : OpenPartialHomeomorph M V₄} (he_M : e_M ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {U_S : Set S} (hU_S : IsOpen U_S) (hsub : ∀ x ∈ U_S, ι x ∈ e_M.source)
    {V_c : S → V₄} (hVc : ContMDiffOn I₂ I₄ ∞ V_c U_S) :
    ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun x => TotalSpace.mk' V₄ (ι x) (AtlasChart.field e_M (V_c x) (ι x))) U_S := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hι x, ?_⟩
  let d := chartAt V₄ (ι x)
  have hd : d ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas (ι x)
  have htr : ContDiffAt ℝ ∞ (fun y : V₄ => fderiv ℝ (fun z => d (e_M.symm z)) y) (e_M (ι x)) := by
    have hcd : ContDiffAt ℝ ∞ (fun z => d (e_M.symm z)) (e_M (ι x)) :=
      ((contMDiffAt_of_mem_maximalAtlas hd
          (by rw [e_M.left_inv (hsub x hx)]; exact mem_chart_source V₄ (ι x))).comp
        (e_M (ι x)) (contMDiffAt_symm_of_mem_maximalAtlas he_M (e_M.map_source (hsub x hx)))).contDiffAt
    exact hcd.fderiv_right (by simp)
  have heM_at : ContMDiffAt I₂ I₄ ∞ (fun z => e_M (ι z)) x :=
    (contMDiffAt_of_mem_maximalAtlas he_M (hsub x hx)).comp x (hι x)
  have hVc_at : ContMDiffAt I₂ I₄ ∞ V_c x := hVc.contMDiffAt (hU_S.mem_nhds hx)
  have hsm : ContMDiffAt I₂ I₄ ∞
      (fun z => fderiv ℝ (fun w => d (e_M.symm w)) (e_M (ι z)) (V_c z)) x :=
    (htr.contMDiffAt.comp x heM_at).clm_apply hVc_at
  apply hsm.congr_of_eventuallyEq
  filter_upwards [hU_S.mem_nhds hx,
    (hι x).continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (mem_chart_source V₄ (ι x)))]
    with z hzU hzd
  have h1 := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt V₄ (TangentSpace I₄) (ι x)) hzd (AtlasChart.field e_M (V_c z) (ι z))
  have h2 := DFunLike.congr_fun (AtlasConnection.mvfderiv_chart_trivialization (ι x) (ι z) hzd)
    (AtlasChart.field e_M (V_c z) (ι z))
  have h3 : mvfderiv I₄ d (ι z) (AtlasChart.field e_M (V_c z) (ι z)) =
      fderiv ℝ (fun w => d (e_M.symm w)) (e_M (ι z)) (V_c z) := by
    rw [← GeodesicExponential.transition_velocity e_M d he_M (hsub z hzU)]
    exact congrArg (fderiv ℝ (fun w => d (e_M.symm w)) (e_M (ι z)))
      (AtlasChart.push_field e_M he_M (V_c z) (hsub z hzU))
  exact (h1.symm.trans h2.symm).trans h3

/-- A local smooth orthonormal tangent frame `(u_tan 0, u_tan 1)` and two-sheeted smooth future-null
normal frame `(ν_sheet false, ν_sheet true)` on an open subset `U_S ⊆ S` inside a single chart of `S`. -/
structure LocalNullNormalFrame
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S) where
  U_S : Set S
  isOpen_U : IsOpen U_S
  e_S : OpenPartialHomeomorph S V₂
  mem_atlas_S : e_S ∈ IsManifold.maximalAtlas I₂ ∞ S
  sub_chart_S : U_S ⊆ e_S.source
  u_tan : Fin 2 → (x : S) → TangentSpace I₂ x
  smooth_u : ∀ a : Fin 2,
    ContMDiffOn I₂ (𝓘(ℝ, V₂)).tangent ∞ (fun x => TotalSpace.mk' V₂ x (u_tan a x)) U_S
  orthonormal_u : ∀ x ∈ U_S,
    let e₀ := mfderiv I₂ I₄ W.ι x (u_tan 0 x)
    let e₁ := mfderiv I₂ I₄ W.ι x (u_tan 1 x)
    g.form (W.ι x) e₀ e₀ = 1 ∧ g.form (W.ι x) e₁ e₁ = 1 ∧ g.form (W.ι x) e₀ e₁ = 0
  ν_sheet : Bool → (x : S) → TangentSpace I₄ (W.ι x)
  smooth_ν : ∀ σ : Bool,
    ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞ (fun x => TotalSpace.mk' V₄ (W.ι x) (ν_sheet σ x)) U_S
  is_null_normal : ∀ (σ : Bool), ∀ x ∈ U_S, IsFutureNullNormal g T W.ι x (ν_sheet σ x)
  exhausts : ∀ x ∈ U_S, ∀ ν : TangentSpace I₄ (W.ι x),
    IsFutureNullNormal g T W.ι x ν →
      ∃ (σ : Bool) (a : ℝ), 0 < a ∧ ν = a • ν_sheet σ x

/-- Step 1 of `exists_local_future_null_normal_frame`: construct a smooth induced-orthonormal
tangent frame `(u_tan 0, u_tan 1)` on `U₀ = e_S.source ∩ W.ι ⁻¹' e_M.source` together with its
ambient chart-coordinate pushforwards `(e₀_c, e₁_c)`. -/
private lemma exists_local_orthonormal_surface_frame
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {e_S : OpenPartialHomeomorph S V₂} (he_S : e_S ∈ IsManifold.maximalAtlas I₂ ∞ S)
    {e_M : OpenPartialHomeomorph M V₄} (he_M : e_M ∈ IsManifold.maximalAtlas I₄ ∞ M) :
    let U₀ : Set S := e_S.source ∩ W.ι ⁻¹' e_M.source
    let B_met : S → V₄ →L[ℝ] V₄ →L[ℝ] ℝ :=
      fun x => AtlasChart.metricInChart g.toPseudoRiemannianMetric e_M (e_M (W.ι x))
    ∃ (u_tan : Fin 2 → (x : S) → TangentSpace I₂ x) (e₀_c e₁_c : S → V₄),
      (∀ a : Fin 2, ContMDiffOn I₂ (𝓘(ℝ, V₂)).tangent ∞
        (fun x => TotalSpace.mk' V₂ x (u_tan a x)) U₀) ∧
      ContMDiffOn I₂ I₄ ∞ e₀_c U₀ ∧
      ContMDiffOn I₂ I₄ ∞ e₁_c U₀ ∧
      (∀ x ∈ U₀,
        mfderiv I₂ I₄ W.ι x (u_tan 0 x) = AtlasChart.field e_M (e₀_c x) (W.ι x) ∧
        mfderiv I₂ I₄ W.ι x (u_tan 1 x) = AtlasChart.field e_M (e₁_c x) (W.ι x)) ∧
      (∀ x ∈ U₀,
        B_met x (e₀_c x) (e₀_c x) = 1 ∧
        B_met x (e₁_c x) (e₁_c x) = 1 ∧
        B_met x (e₀_c x) (e₁_c x) = 0) ∧
      (∀ x ∈ U₀, ∀ w : TangentSpace I₂ x, ∃ c₀ c₁ : ℝ,
        mfderiv I₂ I₄ W.ι x w =
          c₀ • AtlasChart.field e_M (e₀_c x) (W.ι x) +
            c₁ • AtlasChart.field e_M (e₁_c x) (W.ι x)) := by
  intro U₀ B_met
  have hU₀_open : IsOpen U₀ := e_S.open_source.inter (e_M.open_source.preimage W.smooth_ι.continuous)
  let V₀ : Set V₂ := e_S.target ∩ e_S.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := e_S.continuousOn_symm.isOpen_inter_preimage e_S.open_target hU₀_open
  let ι_loc : V₂ → V₄ := fun y => e_M (W.ι (e_S.symm y))
  have hι_loc_sm : ContDiffOn ℝ ∞ ι_loc V₀ := by
    intro y hy
    have h1 : ContMDiffAt I₂ I₂ ∞ e_S.symm y := contMDiffAt_symm_of_mem_maximalAtlas he_S hy.1
    have h2 : ContMDiffAt I₂ I₄ ∞ W.ι (e_S.symm y) := W.smooth_ι (e_S.symm y)
    have h3 : ContMDiffAt I₄ I₄ ∞ e_M (W.ι (e_S.symm y)) :=
      contMDiffAt_of_mem_maximalAtlas he_M hy.2.2
    exact (h3.comp y (h2.comp y h1)).contDiffAt.contDiffWithinAt
  have heS_maps : MapsTo e_S U₀ V₀ := fun x hx =>
    ⟨e_S.map_source hx.1, by change e_S.symm (e_S x) ∈ U₀; rw [e_S.left_inv hx.1]; exact hx⟩
  have heS_sm_U₀ : ContMDiffOn I₂ I₂ ∞ (e_S : S → V₂) U₀ := fun x hx =>
    (contMDiffAt_of_mem_maximalAtlas he_S hx.1).contMDiffWithinAt
  have heM_ι_sm : ContMDiffOn I₂ I₄ ∞ (fun x => e_M (W.ι x)) U₀ := fun x hx =>
    ((contMDiffAt_of_mem_maximalAtlas he_M hx.2).comp x (W.smooth_ι x)).contMDiffWithinAt
  have hB_sm : ContMDiffOn I₂ 𝓘(ℝ, V₄ →L[ℝ] V₄ →L[ℝ] ℝ) ∞ B_met U₀ :=
    (AtlasChart.metricInChart_smooth g.toPseudoRiemannianMetric e_M he_M).contMDiffOn.comp
      heM_ι_sm fun x hx => e_M.map_source hx.2
  have hB_pair : ∀ x ∈ U₀, ∀ u v : V₄,
      g.form (W.ι x) (AtlasChart.field e_M u (W.ι x)) (AtlasChart.field e_M v (W.ι x)) =
        B_met x u v := by
    intro x hx u v
    have hpu : mvfderiv I₄ e_M (W.ι x) (AtlasChart.field e_M u (W.ι x)) = u :=
      AtlasChart.push_field e_M he_M u hx.2
    have hpv : mvfderiv I₄ e_M (W.ι x) (AtlasChart.field e_M v (W.ι x)) = v :=
      AtlasChart.push_field e_M he_M v hx.2
    rw [← Jacobi.chart_metric_pair g.toPseudoRiemannianMetric e_M he_M hx.2, hpu, hpv]
  let a_c : Fin 2 → S → V₄ := fun i x => fderiv ℝ ι_loc (e_S x) (axes2 i)
  have ha_c_sm : ∀ i : Fin 2, ContMDiffOn I₂ I₄ ∞ (a_c i) U₀ := by
    intro i
    have hdf : ContDiffOn ℝ ∞ (fun y => fderiv ℝ ι_loc y (axes2 i)) V₀ :=
      (hι_loc_sm.fderiv_of_isOpen hV₀_open (by simp)).clm_apply contDiffOn_const
    exact hdf.contMDiffOn.comp heS_sm_U₀ heS_maps
  have ha_c_push : ∀ (i : Fin 2), ∀ x ∈ U₀,
      AtlasChart.field e_M (a_c i x) (W.ι x) =
        mfderiv I₂ I₄ W.ι x (AtlasChart.field e_S (axes2 i) x) := by
    intro i x hx
    apply (AtlasChart.deriv_invertible e_M he_M hx.2).injective
    rw [AtlasChart.push_field e_M he_M _ hx.2]
    have h1 := mfderiv_comp_apply (I := I₂) (I' := I₄) (I'' := I₄)
      (g := (e_M : M → V₄)) (f := W.ι) x
      ((contMDiffAt_of_mem_maximalAtlas he_M hx.2).mdifferentiableAt (by simp))
      ((W.smooth_ι x).mdifferentiableAt (by simp)) (AtlasChart.field e_S (axes2 i) x)
    have h2 := mfderiv_comp_apply (I := I₂) (I' := I₂) (I'' := I₄)
      (g := (e_M : M → V₄) ∘ W.ι) (f := (e_S.symm : V₂ → S)) (e_S x)
      (by rw [e_S.left_inv hx.1]; exact (((contMDiffAt_of_mem_maximalAtlas he_M hx.2).comp x (W.smooth_ι x)).mdifferentiableAt (by simp)))
      ((contMDiffAt_symm_of_mem_maximalAtlas he_S (e_S.map_source hx.1)).mdifferentiableAt (by simp))
      (axes2 i)
    have h2' : fderiv ℝ ι_loc (e_S x) (axes2 i) =
        mfderiv I₂ I₄ ((e_M : M → V₄) ∘ W.ι) (e_S.symm (e_S x))
          (mfderiv I₂ I₂ (e_S.symm : V₂ → S) (e_S x) (axes2 i)) := by
      rw [← h2, mfderiv_eq_fderiv]; rfl
    have hsymm_push : mfderiv I₂ I₂ (e_S.symm : V₂ → S) (e_S x) (axes2 i) =
        AtlasChart.field e_S (axes2 i) (e_S.symm (e_S x)) := by
      have hx_symm : e_S.symm (e_S x) ∈ e_S.source := by
        rw [e_S.left_inv hx.1]; exact hx.1
      apply (AtlasChart.deriv_invertible e_S he_S hx_symm).injective
      rw [AtlasChart.push_field e_S he_S (axes2 i) hx_symm]
      have hc_inv := mfderiv_comp_apply (I := I₂) (I' := I₂) (I'' := I₂)
        (g := (e_S : S → V₂)) (f := (e_S.symm : V₂ → S)) (e_S x)
        ((contMDiffAt_of_mem_maximalAtlas he_S hx_symm).mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas he_S (e_S.map_source hx.1)).mdifferentiableAt (by simp))
        (axes2 i)
      rw [← hc_inv]
      have hev_id : ((e_S : S → V₂) ∘ (e_S.symm : V₂ → S)) =ᶠ[𝓝 (e_S x)] id := by
        filter_upwards [e_S.open_target.mem_nhds (e_S.map_source hx.1)] with y hy
        exact e_S.right_inv hy
      have hfd : fderiv ℝ ((e_S : S → V₂) ∘ (e_S.symm : V₂ → S)) (e_S x) =
          ContinuousLinearMap.id ℝ V₂ :=
        ((hasFDerivAt_id (e_S x)).congr_of_eventuallyEq hev_id).fderiv
      rw [mfderiv_eq_fderiv]
      exact DFunLike.congr_fun hfd (axes2 i)
    dsimp only [a_c]
    rw [h2', hsymm_push, e_S.left_inv hx.1]
    exact h1
  let n₀ : S → ℝ := fun x => B_met x (a_c 0 x) (a_c 0 x)
  have hn₀_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ n₀ U₀ :=
    contMDiffOn_bilin_eval hB_sm (ha_c_sm 0) (ha_c_sm 0)
  have hn₀_pos : ∀ x ∈ U₀, 0 < n₀ x := by
    intro x hx; dsimp only [n₀]; rw [← hB_pair x hx, ha_c_push 0 x hx]
    apply W.spacelike x; intro h0
    have hp := AtlasChart.push_field e_S he_S (axes2 0) hx.1
    rw [h0, map_zero] at hp
    have h1 : (0 : V₂) 0 = (axes2 0) 0 := congrArg (fun v : V₂ => v 0) hp
    simp [axes2] at h1
  let inv_s₀ : S → ℝ := fun x => (Real.sqrt (n₀ x))⁻¹
  have hinv_s₀_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ inv_s₀ U₀ :=
    contMDiffOn_inv_sqrt hU₀_open hn₀_sm hn₀_pos
  let e₀_M_c : S → V₄ := fun x => inv_s₀ x • a_c 0 x
  have he₀_M_sm : ContMDiffOn I₂ I₄ ∞ e₀_M_c U₀ := hinv_s₀_sm.smul (ha_c_sm 0)
  let α₀₁ : S → ℝ := fun x => B_met x (e₀_M_c x) (a_c 1 x)
  have hα₀₁_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ α₀₁ U₀ :=
    contMDiffOn_bilin_eval hB_sm he₀_M_sm (ha_c_sm 1)
  let w₁_M_c : S → V₄ := fun x => a_c 1 x - α₀₁ x • e₀_M_c x
  have hw₁_M_sm : ContMDiffOn I₂ I₄ ∞ w₁_M_c U₀ := (ha_c_sm 1).sub (hα₀₁_sm.smul he₀_M_sm)
  let n₁ : S → ℝ := fun x => B_met x (w₁_M_c x) (w₁_M_c x)
  have hn₁_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ n₁ U₀ :=
    contMDiffOn_bilin_eval hB_sm hw₁_M_sm hw₁_M_sm
  have hn₁_pos : ∀ x ∈ U₀, 0 < n₁ x := by
    intro x hx; dsimp only [n₁]; rw [← hB_pair x hx]
    have hfield : AtlasChart.field e_M (w₁_M_c x) (W.ι x) =
        mfderiv I₂ I₄ W.ι x (AtlasChart.field e_S (axes2 1 - (α₀₁ x * inv_s₀ x) • axes2 0) x) := by
      apply (AtlasChart.deriv_invertible e_M he_M hx.2).injective
      have hlin : AtlasChart.field e_S (axes2 1 - (α₀₁ x * inv_s₀ x) • axes2 0) x =
          AtlasChart.field e_S (axes2 1) x - (α₀₁ x * inv_s₀ x) • AtlasChart.field e_S (axes2 0) x := by
        apply (AtlasChart.deriv_invertible e_S he_S hx.1).injective
        simp [AtlasChart.push_field e_S he_S _ hx.1]
      rw [hlin, map_sub, map_smul, ← ha_c_push 1 x hx, ← ha_c_push 0 x hx, map_sub, map_smul]
      simp [AtlasChart.push_field e_M he_M _ hx.2, w₁_M_c, e₀_M_c, smul_smul]
    rw [hfield]; apply W.spacelike x; intro h0
    have hp := AtlasChart.push_field e_S he_S (axes2 1 - (α₀₁ x * inv_s₀ x) • axes2 0) hx.1
    rw [h0, map_zero] at hp
    have h1 : (0 : V₂) 1 = (axes2 1 - (α₀₁ x * inv_s₀ x) • axes2 0) 1 :=
      congrArg (fun v : V₂ => v 1) hp
    simp [axes2] at h1
  let inv_s₁ : S → ℝ := fun x => (Real.sqrt (n₁ x))⁻¹
  have hinv_s₁_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ inv_s₁ U₀ :=
    contMDiffOn_inv_sqrt hU₀_open hn₁_sm hn₁_pos
  let e₁_M_c : S → V₄ := fun x => inv_s₁ x • w₁_M_c x
  have he₁_M_sm : ContMDiffOn I₂ I₄ ∞ e₁_M_c U₀ := hinv_s₁_sm.smul hw₁_M_sm
  let u₀_S_c : S → V₂ := fun x => inv_s₀ x • axes2 0
  let u₁_S_c : S → V₂ := fun x => inv_s₁ x • (axes2 1 - (α₀₁ x * inv_s₀ x) • axes2 0)
  let u_t : Fin 2 → (x : S) → TangentSpace I₂ x :=
    ![fun x => AtlasChart.field e_S (u₀_S_c x) x, fun x => AtlasChart.field e_S (u₁_S_c x) x]
  refine ⟨u_t, e₀_M_c, e₁_M_c, ?_, he₀_M_sm, he₁_M_sm, ?_, ?_, ?_⟩
  · intro a; fin_cases a
    · exact smooth_tangent_S_of_chartCoord he_S hU₀_open (fun x hx => hx.1)
        (hinv_s₀_sm.smul contMDiffOn_const)
    · exact smooth_tangent_S_of_chartCoord he_S hU₀_open (fun x hx => hx.1)
        (hinv_s₁_sm.smul (contMDiffOn_const.sub ((contMDiffOn_mul_real hU₀_open hα₀₁_sm hinv_s₀_sm).smul contMDiffOn_const)))
  · intro x hx
    constructor
    · change mfderiv I₂ I₄ W.ι x (AtlasChart.field e_S (u₀_S_c x) x) = _
      have hlin : AtlasChart.field e_S (u₀_S_c x) x =
          inv_s₀ x • AtlasChart.field e_S (axes2 0) x := by
        apply (AtlasChart.deriv_invertible e_S he_S hx.1).injective
        simp [AtlasChart.push_field e_S he_S _ hx.1, u₀_S_c]
      rw [hlin, map_smul, ← ha_c_push 0 x hx]
      apply (AtlasChart.deriv_invertible e_M he_M hx.2).injective
      simp [AtlasChart.push_field e_M he_M _ hx.2, e₀_M_c]
    · change mfderiv I₂ I₄ W.ι x (AtlasChart.field e_S (u₁_S_c x) x) = _
      have hlin : AtlasChart.field e_S (u₁_S_c x) x =
          inv_s₁ x • (AtlasChart.field e_S (axes2 1) x -
            (α₀₁ x * inv_s₀ x) • AtlasChart.field e_S (axes2 0) x) := by
        apply (AtlasChart.deriv_invertible e_S he_S hx.1).injective
        simp [AtlasChart.push_field e_S he_S _ hx.1, u₁_S_c]
      rw [hlin, map_smul, map_sub, map_smul, ← ha_c_push 1 x hx, ← ha_c_push 0 x hx]
      apply (AtlasChart.deriv_invertible e_M he_M hx.2).injective
      simp [AtlasChart.push_field e_M he_M _ hx.2, e₁_M_c, w₁_M_c, e₀_M_c, smul_smul]
  · intro x hx
    have h00 : B_met x (e₀_M_c x) (e₀_M_c x) = 1 := by
      dsimp only [e₀_M_c, inv_s₀]; simp only [map_smul, smul_apply, smul_eq_mul]
      exact inv_sqrt_mul_self (hn₀_pos x hx)
    have h0w : B_met x (e₀_M_c x) (w₁_M_c x) = 0 := by
      dsimp only [w₁_M_c]; simp only [map_sub, map_smul, h00, smul_eq_mul]
      change α₀₁ x - α₀₁ x * 1 = 0; ring
    have h01 : B_met x (e₀_M_c x) (e₁_M_c x) = 0 := by
      dsimp only [e₁_M_c]; simp only [map_smul, h0w, smul_eq_mul, mul_zero]
    have h11 : B_met x (e₁_M_c x) (e₁_M_c x) = 1 := by
      dsimp only [e₁_M_c, inv_s₁]; simp only [map_smul, smul_apply, smul_eq_mul]
      exact inv_sqrt_mul_self (hn₁_pos x hx)
    exact ⟨h00, h11, h01⟩
  · intro x hx w
    let ξ : V₂ := mfderiv I₂ I₂ e_S x w
    have hw_exp : w = ξ 0 • AtlasChart.field e_S (axes2 0) x +
        ξ 1 • AtlasChart.field e_S (axes2 1) x := by
      apply (AtlasChart.deriv_invertible e_S he_S hx.1).injective
      rw [map_add, map_smul, map_smul,
        AtlasChart.push_field e_S he_S _ hx.1, AtlasChart.push_field e_S he_S _ hx.1]
      exact v2_expand_axes2 ξ
    have ha0_eq : mfderiv I₂ I₄ W.ι x (AtlasChart.field e_S (axes2 0) x) =
        Real.sqrt (n₀ x) • AtlasChart.field e_M (e₀_M_c x) (W.ι x) := by
      rw [← ha_c_push 0 x hx]
      apply (AtlasChart.deriv_invertible e_M he_M hx.2).injective
      simp [AtlasChart.push_field e_M he_M _ hx.2, e₀_M_c, inv_s₀, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hn₀_pos x hx)).ne']
    have ha1_eq : mfderiv I₂ I₄ W.ι x (AtlasChart.field e_S (axes2 1) x) =
        Real.sqrt (n₁ x) • AtlasChart.field e_M (e₁_M_c x) (W.ι x) +
          α₀₁ x • AtlasChart.field e_M (e₀_M_c x) (W.ι x) := by
      rw [← ha_c_push 1 x hx]
      apply (AtlasChart.deriv_invertible e_M he_M hx.2).injective
      simp [AtlasChart.push_field e_M he_M _ hx.2, e₁_M_c, w₁_M_c, inv_s₁, smul_sub, smul_smul,
        ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hn₁_pos x hx)).ne']
    refine ⟨ξ 0 * Real.sqrt (n₀ x) + ξ 1 * α₀₁ x, ξ 1 * Real.sqrt (n₁ x), ?_⟩
    rw [hw_exp, map_add, map_smul, map_smul, ha0_eq, ha1_eq]
    module

/-- Around every point `x₀ : S` of a smooth spacelike `2`-surface `W`, there exists a
`LocalNullNormalFrame` containing `x₀`. -/
theorem exists_local_future_null_normal_frame
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S) (x₀ : S) :
    ∃ F : LocalNullNormalFrame W, x₀ ∈ F.U_S := by
  let e_S := chartAt V₂ x₀
  have he_S : e_S ∈ IsManifold.maximalAtlas I₂ ∞ S := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_S : x₀ ∈ e_S.source := mem_chart_source V₂ x₀
  let p₀ := W.ι x₀
  let e_M := chartAt V₄ p₀
  have he_M : e_M ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_M : p₀ ∈ e_M.source := mem_chart_source V₄ p₀
  let U₀ : Set S := e_S.source ∩ W.ι ⁻¹' e_M.source
  have hU₀_open : IsOpen U₀ := e_S.open_source.inter (e_M.open_source.preimage W.smooth_ι.continuous)
  have hx₀_U₀ : x₀ ∈ U₀ := ⟨hx₀_S, hp₀_M⟩
  have heM_ι_sm : ContMDiffOn I₂ I₄ ∞ (fun x => e_M (W.ι x)) U₀ := fun x hx =>
    ((contMDiffAt_of_mem_maximalAtlas he_M hx.2).comp x (W.smooth_ι x)).contMDiffWithinAt
  let B_met : S → V₄ →L[ℝ] V₄ →L[ℝ] ℝ :=
    fun x => AtlasChart.metricInChart g.toPseudoRiemannianMetric e_M (e_M (W.ι x))
  have hB_sm : ContMDiffOn I₂ 𝓘(ℝ, V₄ →L[ℝ] V₄ →L[ℝ] ℝ) ∞ B_met U₀ :=
    (AtlasChart.metricInChart_smooth g.toPseudoRiemannianMetric e_M he_M).contMDiffOn.comp
      heM_ι_sm fun x hx => e_M.map_source hx.2
  have hB_pair : ∀ x ∈ U₀, ∀ u v : V₄,
      g.form (W.ι x) (AtlasChart.field e_M u (W.ι x)) (AtlasChart.field e_M v (W.ι x)) =
        B_met x u v := by
    intro x hx u v
    have hpu : mvfderiv I₄ e_M (W.ι x) (AtlasChart.field e_M u (W.ι x)) = u :=
      AtlasChart.push_field e_M he_M u hx.2
    have hpv : mvfderiv I₄ e_M (W.ι x) (AtlasChart.field e_M v (W.ι x)) = v :=
      AtlasChart.push_field e_M he_M v hx.2
    rw [← Jacobi.chart_metric_pair g.toPseudoRiemannianMetric e_M he_M hx.2, hpu, hpv]
  have hB_sym : ∀ x ∈ U₀, ∀ u v : V₄, B_met x u v = B_met x v u := by
    intro x hx u v
    rw [← hB_pair x hx, g.symmetric, hB_pair x hx]
  obtain ⟨u_tan, e₀_c, e₁_c, hu_sm_U₀, he₀_sm, he₁_sm, hu_push, hortho_U₀, hspan_S⟩ :=
    exists_local_orthonormal_surface_frame W he_S he_M
  change ∀ x ∈ U₀,
    B_met x (e₀_c x) (e₀_c x) = 1 ∧ B_met x (e₁_c x) (e₁_c x) = 1 ∧ B_met x (e₀_c x) (e₁_c x) = 0
    at hortho_U₀
  -- Step 2: Opaque smooth unit future-timelike normal `nt_c` on an open neighborhood `U₁ ⊆ U₀`
  obtain ⟨U₁, hU₁_open, hU₁_sub, hx₀_U₁, nt_c, hnt_sm, hnt_props⟩ :
      ∃ (U₁ : Set S), IsOpen U₁ ∧ U₁ ⊆ U₀ ∧ x₀ ∈ U₁ ∧
        ∃ nt_c : S → V₄,
          ContMDiffOn I₂ I₄ ∞ nt_c U₁ ∧
          ∀ x ∈ U₁,
            B_met x (nt_c x) (nt_c x) = -1 ∧
            B_met x (e₀_c x) (nt_c x) = 0 ∧
            B_met x (e₁_c x) (nt_c x) = 0 ∧
            g.form (W.ι x) (T.field (W.ι x)) (AtlasChart.field e_M (nt_c x) (W.ι x)) < 0 := by
    let t₀_c : V₄ := mvfderiv I₄ e_M p₀ (T.field p₀)
    let T_perp_c : S → V₄ := fun x =>
      t₀_c - B_met x (e₀_c x) t₀_c • e₀_c x - B_met x (e₁_c x) t₀_c • e₁_c x
    have hT_perp_sm : ContMDiffOn I₂ I₄ ∞ T_perp_c U₀ :=
      (contMDiffOn_const.sub ((contMDiffOn_bilin_eval hB_sm he₀_sm contMDiffOn_const).smul he₀_sm)).sub
        ((contMDiffOn_bilin_eval hB_sm he₁_sm contMDiffOn_const).smul he₁_sm)
    have hT_perp_orth : ∀ x ∈ U₀,
        B_met x (e₀_c x) (T_perp_c x) = 0 ∧ B_met x (e₁_c x) (T_perp_c x) = 0 := by
      intro x hx
      obtain ⟨h00, h11, h01⟩ := hortho_U₀ x hx
      have h10 : B_met x (e₁_c x) (e₀_c x) = 0 := (hB_sym x hx _ _).trans h01
      exact ⟨by dsimp only [T_perp_c]; simp only [map_sub, map_smul, h00, h01, smul_eq_mul]; ring,
             by dsimp only [T_perp_c]; simp only [map_sub, map_smul, h10, h11, smul_eq_mul]; ring⟩
    have ht₀_field : AtlasChart.field e_M t₀_c p₀ = T.field p₀ := by
      apply (AtlasChart.deriv_invertible e_M he_M hp₀_M).injective
      exact AtlasChart.push_field e_M he_M t₀_c hp₀_M
    have hT_perp_x₀_neg : B_met x₀ (T_perp_c x₀) (T_perp_c x₀) < 0 ∧
        g.form (W.ι x₀) (T.field (W.ι x₀)) (AtlasChart.field e_M (T_perp_c x₀) (W.ι x₀)) < 0 := by
      have ht0e0 : B_met x₀ t₀_c (e₀_c x₀) = B_met x₀ (e₀_c x₀) t₀_c := hB_sym x₀ hx₀_U₀ _ _
      have ht0e1 : B_met x₀ t₀_c (e₁_c x₀) = B_met x₀ (e₁_c x₀) t₀_c := hB_sym x₀ hx₀_U₀ _ _
      have htt_neg : B_met x₀ t₀_c t₀_c < 0 := by
        rw [← hB_pair x₀ hx₀_U₀]; change g.form p₀ (AtlasChart.field e_M t₀_c p₀) _ < 0
        rw [ht₀_field]; exact T.timelike p₀
      have hpair_t : B_met x₀ t₀_c (T_perp_c x₀) =
          B_met x₀ t₀_c t₀_c - (B_met x₀ (e₀_c x₀) t₀_c) ^ 2 -
            (B_met x₀ (e₁_c x₀) t₀_c) ^ 2 := by
        dsimp only [T_perp_c]
        simp only [map_sub, map_smul, ht0e0, ht0e1, smul_eq_mul]
        ring
      have hneg1 : B_met x₀ t₀_c (T_perp_c x₀) < 0 := by
        rw [hpair_t]
        nlinarith [sq_nonneg (B_met x₀ (e₀_c x₀) t₀_c), sq_nonneg (B_met x₀ (e₁_c x₀) t₀_c)]
      have ⟨ho0, ho1⟩ := hT_perp_orth x₀ hx₀_U₀
      have h0T : B_met x₀ (T_perp_c x₀) (e₀_c x₀) = 0 := (hB_sym x₀ hx₀_U₀ _ _).trans ho0
      have h1T : B_met x₀ (T_perp_c x₀) (e₁_c x₀) = 0 := (hB_sym x₀ hx₀_U₀ _ _).trans ho1
      have hTt : B_met x₀ (T_perp_c x₀) t₀_c = B_met x₀ t₀_c (T_perp_c x₀) := hB_sym x₀ hx₀_U₀ _ _
      have hsq_eq : B_met x₀ (T_perp_c x₀) (T_perp_c x₀) = B_met x₀ t₀_c (T_perp_c x₀) := by
        conv_lhs => arg 2; dsimp only [T_perp_c]
        simp only [map_sub, map_smul, hTt, h0T, h1T, smul_eq_mul, mul_zero, sub_zero]
      refine ⟨by linarith, ?_⟩
      change g.form p₀ (T.field p₀) (AtlasChart.field e_M (T_perp_c x₀) p₀) < 0
      rw [← ht₀_field, hB_pair x₀ hx₀_U₀]
      exact hneg1
    let f_T_norm : S → ℝ := fun x => B_met x (T_perp_c x) (T_perp_c x)
    let f_T_orient : S → ℝ := fun x =>
      g.form (W.ι x) (T.field (W.ι x)) (AtlasChart.field e_M (T_perp_c x) (W.ι x))
    have hf_T_norm_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ f_T_norm U₀ :=
      contMDiffOn_bilin_eval hB_sm hT_perp_sm hT_perp_sm
    have hf_T_orient_cont : ContinuousOn f_T_orient U₀ := by
      have hs_sm := smooth_tangent_M_along_of_chartCoord W.smooth_ι he_M hU₀_open
        (fun x hx => hx.2) hT_perp_sm
      rw [continuousOn_iff_continuous_domRestrict]
      exact g.toPseudoRiemannianMetric.continuous_pair
        (W.smooth_ι.continuous.comp continuous_subtype_val)
        (T.continuous.comp (W.smooth_ι.continuous.comp continuous_subtype_val))
        (continuousOn_iff_continuous_domRestrict.mp hs_sm.continuousOn)
    let U₁ : Set S :=
      (U₀ ∩ f_T_norm ⁻¹' Iio (0 : ℝ)) ∩ (U₀ ∩ f_T_orient ⁻¹' Iio (0 : ℝ))
    have hU₁_open : IsOpen U₁ :=
      (hf_T_norm_sm.continuousOn.isOpen_inter_preimage hU₀_open isOpen_Iio).inter
        (hf_T_orient_cont.isOpen_inter_preimage hU₀_open isOpen_Iio)
    have hU₁_sub : U₁ ⊆ U₀ := fun _ hx => hx.1.1
    have hx₀_U₁ : x₀ ∈ U₁ := ⟨⟨hx₀_U₀, hT_perp_x₀_neg.1⟩, ⟨hx₀_U₀, hT_perp_x₀_neg.2⟩⟩
    let inv_nt : S → ℝ := fun x => (Real.sqrt (-f_T_norm x))⁻¹
    have hinv_nt_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ inv_nt U₁ :=
      contMDiffOn_inv_sqrt hU₁_open (hf_T_norm_sm.neg.mono hU₁_sub)
        (fun x hx => neg_pos.mpr hx.1.2)
    let nt_c : S → V₄ := fun x => inv_nt x • T_perp_c x
    refine ⟨U₁, hU₁_open, hU₁_sub, hx₀_U₁, nt_c, hinv_nt_sm.smul (hT_perp_sm.mono hU₁_sub), ?_⟩
    intro x hx
    have hpos : 0 < -f_T_norm x := neg_pos.mpr hx.1.2
    have hinv_pos : 0 < inv_nt x := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
    obtain ⟨ho0, ho1⟩ := hT_perp_orth x (hU₁_sub hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [nt_c, inv_nt]; simp only [map_smul, smul_apply, smul_eq_mul]
      exact inv_sqrt_mul_neg_self hx.1.2
    · dsimp only [nt_c]; simp only [map_smul, ho0, smul_eq_mul, mul_zero]
    · dsimp only [nt_c]; simp only [map_smul, ho1, smul_eq_mul, mul_zero]
    · have hlin : AtlasChart.field e_M (nt_c x) (W.ι x) =
          inv_nt x • AtlasChart.field e_M (T_perp_c x) (W.ι x) := by
        apply (AtlasChart.deriv_invertible e_M he_M (hU₁_sub hx).2).injective
        simp [AtlasChart.push_field e_M he_M _ (hU₁_sub hx).2, nt_c]
      rw [hlin, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hinv_pos hx.2.2
  -- Step 3: Opaque smooth unit spacelike normal `ns_c` on `U_S ⊆ U₁`
  obtain ⟨U_S, hUS_open, hUS_U₁, hx₀_US, ns_c, hns_sm, hns_props⟩ :
      ∃ (U_S : Set S), IsOpen U_S ∧ U_S ⊆ U₁ ∧ x₀ ∈ U_S ∧
        ∃ ns_c : S → V₄,
          ContMDiffOn I₂ I₄ ∞ ns_c U_S ∧
          ∀ x ∈ U_S,
            B_met x (ns_c x) (ns_c x) = 1 ∧
            B_met x (nt_c x) (ns_c x) = 0 ∧
            B_met x (e₀_c x) (ns_c x) = 0 ∧
            B_met x (e₁_c x) (ns_c x) = 0 := by
    let t_pt : TangentSpace I₄ p₀ := AtlasChart.field e_M (nt_c x₀) p₀
    let u_pt : TangentSpace I₄ p₀ := AtlasChart.field e_M (e₀_c x₀) p₀
    let v_pt : TangentSpace I₄ p₀ := AtlasChart.field e_M (e₁_c x₀) p₀
    have htt_pt : g.form p₀ t_pt t_pt = -1 :=
      (hB_pair x₀ hx₀_U₀ _ _).trans (hnt_props x₀ hx₀_U₁).1
    have htu_pt : g.form p₀ t_pt u_pt = 0 :=
      (hB_pair x₀ hx₀_U₀ _ _).trans ((hB_sym x₀ hx₀_U₀ _ _).trans (hnt_props x₀ hx₀_U₁).2.1)
    have huu_pt : g.form p₀ u_pt u_pt = 1 :=
      (hB_pair x₀ hx₀_U₀ _ _).trans (hortho_U₀ x₀ hx₀_U₀).1
    obtain ⟨b, hb0, hb1, hgram⟩ :=
      ObserverFrame.observer_basis_signed_pair g finrank_V4 htt_pt htu_pt huu_pt
    have hv_t : g.form p₀ (b 0) v_pt = 0 := by
      rw [hb0]; exact (hB_pair x₀ hx₀_U₀ _ _).trans
        ((hB_sym x₀ hx₀_U₀ _ _).trans (hnt_props x₀ hx₀_U₁).2.2.1)
    have hv_u : g.form p₀ (b 1) v_pt = 0 := by
      rw [hb1]; exact (hB_pair x₀ hx₀_U₀ _ _).trans (hortho_U₀ x₀ hx₀_U₀).2.2
    have hv_v : g.form p₀ v_pt v_pt = 1 :=
      (hB_pair x₀ hx₀_U₀ _ _).trans (hortho_U₀ x₀ hx₀_U₀).2.1
    have hv_sum := (b.sum_repr v_pt).symm
    rw [Fin.sum_univ_four] at hv_sum
    have hc0_v : b.repr v_pt 0 = 0 := by
      have h := hv_t; conv_lhs at h => rw [hv_sum]
      simp [map_add, map_smul, smul_eq_mul, hgram] at h; linarith
    have hc1_v : b.repr v_pt 1 = 0 := by
      have h := hv_u; conv_lhs at h => rw [hv_sum]
      simp [map_add, map_smul, smul_eq_mul, hgram] at h; exact h
    have hc23_v : (b.repr v_pt 2) ^ 2 + (b.repr v_pt 3) ^ 2 = 1 := by
      have h := hv_v; conv_lhs at h => rw [hv_sum]
      rw [hc0_v, hc1_v] at h
      simp [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hgram] at h
      nlinarith
    let w_sp₀ : TangentSpace I₄ p₀ := (-b.repr v_pt 3) • b 2 + (b.repr v_pt 2) • b 3
    have hw_sp₀_gram :
        g.form p₀ t_pt w_sp₀ = 0 ∧ g.form p₀ u_pt w_sp₀ = 0 ∧
        g.form p₀ v_pt w_sp₀ = 0 ∧ g.form p₀ w_sp₀ w_sp₀ = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hb0]; dsimp only [w_sp₀]; simp [map_add, map_smul, smul_eq_mul, hgram]
      · rw [← hb1]; dsimp only [w_sp₀]; simp [map_add, map_smul, smul_eq_mul, hgram]
      · conv_lhs => rw [hv_sum]; rw [hc0_v, hc1_v]; dsimp only [w_sp₀]
        simp [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hgram]
      · dsimp only [w_sp₀]; simp [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hgram]
        nlinarith [hc23_v]
    let ξ_sp₀ : V₄ := mvfderiv I₄ e_M p₀ w_sp₀
    have hξ_field : AtlasChart.field e_M ξ_sp₀ p₀ = w_sp₀ := by
      apply (AtlasChart.deriv_invertible e_M he_M hp₀_M).injective
      exact AtlasChart.push_field e_M he_M ξ_sp₀ hp₀_M
    let W_sp_c : S → V₄ := fun x =>
      ξ_sp₀ + B_met x (nt_c x) ξ_sp₀ • nt_c x -
        B_met x (e₀_c x) ξ_sp₀ • e₀_c x - B_met x (e₁_c x) ξ_sp₀ • e₁_c x
    have hB_sm_U₁ := hB_sm.mono hU₁_sub
    have he₀_U₁ := he₀_sm.mono hU₁_sub
    have he₁_U₁ := he₁_sm.mono hU₁_sub
    have hW_sp_sm : ContMDiffOn I₂ I₄ ∞ W_sp_c U₁ :=
      ((contMDiffOn_const.add ((contMDiffOn_bilin_eval hB_sm_U₁ hnt_sm contMDiffOn_const).smul hnt_sm)).sub
        ((contMDiffOn_bilin_eval hB_sm_U₁ he₀_U₁ contMDiffOn_const).smul he₀_U₁)).sub
        ((contMDiffOn_bilin_eval hB_sm_U₁ he₁_U₁ contMDiffOn_const).smul he₁_U₁)
    let f_sp_norm : S → ℝ := fun x => B_met x (W_sp_c x) (W_sp_c x)
    have hf_sp_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ f_sp_norm U₁ :=
      contMDiffOn_bilin_eval hB_sm_U₁ hW_sp_sm hW_sp_sm
    have hf_sp_x₀ : f_sp_norm x₀ = 1 := by
      have h_nt_ξ : B_met x₀ (nt_c x₀) ξ_sp₀ = 0 := by
        rw [← hB_pair x₀ hx₀_U₀]; change g.form p₀ t_pt (AtlasChart.field e_M ξ_sp₀ p₀) = 0
        rw [hξ_field]; exact hw_sp₀_gram.1
      have h_e0_ξ : B_met x₀ (e₀_c x₀) ξ_sp₀ = 0 := by
        rw [← hB_pair x₀ hx₀_U₀]; change g.form p₀ u_pt (AtlasChart.field e_M ξ_sp₀ p₀) = 0
        rw [hξ_field]; exact hw_sp₀_gram.2.1
      have h_e1_ξ : B_met x₀ (e₁_c x₀) ξ_sp₀ = 0 := by
        rw [← hB_pair x₀ hx₀_U₀]; change g.form p₀ v_pt (AtlasChart.field e_M ξ_sp₀ p₀) = 0
        rw [hξ_field]; exact hw_sp₀_gram.2.2.1
      have hW_x₀ : W_sp_c x₀ = ξ_sp₀ := by
        dsimp only [W_sp_c]; rw [h_nt_ξ, h_e0_ξ, h_e1_ξ]
        simp only [zero_smul, add_zero, sub_zero]
      dsimp only [f_sp_norm]; rw [hW_x₀, ← hB_pair x₀ hx₀_U₀]
      change g.form p₀ (AtlasChart.field e_M ξ_sp₀ p₀) (AtlasChart.field e_M ξ_sp₀ p₀) = 1
      rw [hξ_field]; exact hw_sp₀_gram.2.2.2
    let U_S : Set S := U₁ ∩ f_sp_norm ⁻¹' Ioi (0 : ℝ)
    have hUS_open : IsOpen U_S := hf_sp_sm.continuousOn.isOpen_inter_preimage hU₁_open isOpen_Ioi
    have hUS_U₁ : U_S ⊆ U₁ := fun _ hx => hx.1
    have hx₀_US : x₀ ∈ U_S := ⟨hx₀_U₁, by change 0 < f_sp_norm x₀; rw [hf_sp_x₀]; exact zero_lt_one⟩
    let inv_ns : S → ℝ := fun x => (Real.sqrt (f_sp_norm x))⁻¹
    have hinv_ns_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ inv_ns U_S :=
      contMDiffOn_inv_sqrt hUS_open (hf_sp_sm.mono hUS_U₁) (fun _ hx => hx.2)
    let ns_c : S → V₄ := fun x => inv_ns x • W_sp_c x
    refine ⟨U_S, hUS_open, hUS_U₁, hx₀_US, ns_c, hinv_ns_sm.smul (hW_sp_sm.mono hUS_U₁), ?_⟩
    intro x hx
    have hxU₁ := hUS_U₁ hx
    have hxU₀ := hU₁_sub hxU₁
    obtain ⟨h00, h11, h01⟩ := hortho_U₀ x hxU₀
    have h10 : B_met x (e₁_c x) (e₀_c x) = 0 := (hB_sym x hxU₀ _ _).trans h01
    obtain ⟨htt, h0t, h1t, _⟩ := hnt_props x hxU₁
    have ht0 : B_met x (nt_c x) (e₀_c x) = 0 := (hB_sym x hxU₀ _ _).trans h0t
    have ht1 : B_met x (nt_c x) (e₁_c x) = 0 := (hB_sym x hxU₀ _ _).trans h1t
    have hWt : B_met x (nt_c x) (W_sp_c x) = 0 := by
      dsimp only [W_sp_c]; simp only [map_sub, map_add, map_smul, htt, ht0, ht1, smul_eq_mul]; ring
    have hWe0 : B_met x (e₀_c x) (W_sp_c x) = 0 := by
      dsimp only [W_sp_c]; simp only [map_sub, map_add, map_smul, h0t, h00, h01, smul_eq_mul]; ring
    have hWe1 : B_met x (e₁_c x) (W_sp_c x) = 0 := by
      dsimp only [W_sp_c]; simp only [map_sub, map_add, map_smul, h1t, h10, h11, smul_eq_mul]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ns_c, inv_ns]; simp only [map_smul, smul_apply, smul_eq_mul]
      exact inv_sqrt_mul_self hx.2
    · dsimp only [ns_c]; simp only [map_smul, hWt, smul_eq_mul, mul_zero]
    · dsimp only [ns_c]; simp only [map_smul, hWe0, smul_eq_mul, mul_zero]
    · dsimp only [ns_c]; simp only [map_smul, hWe1, smul_eq_mul, mul_zero]
  -- Step 4: Assemble the two smooth future-null normal sheets `ν_sheet`
  have hUS_U₀ : U_S ⊆ U₀ := fun _ hx => hU₁_sub (hUS_U₁ hx)
  let ν_c : Bool → S → V₄ := fun σ x => if σ then nt_c x + ns_c x else nt_c x - ns_c x
  let ν_sheet : Bool → (x : S) → TangentSpace I₄ (W.ι x) := fun σ x =>
    AtlasChart.field e_M (ν_c σ x) (W.ι x)
  have hν_sm : ∀ σ : Bool,
      ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
        (fun x => TotalSpace.mk' V₄ (W.ι x) (ν_sheet σ x)) U_S := by
    intro σ
    apply smooth_tangent_M_along_of_chartCoord W.smooth_ι he_M hUS_open (fun x hx => (hUS_U₀ hx).2)
    cases σ
    · change ContMDiffOn I₂ I₄ ∞ (fun x => nt_c x - ns_c x) U_S
      exact (hnt_sm.mono hUS_U₁).sub hns_sm
    · change ContMDiffOn I₂ I₄ ∞ (fun x => nt_c x + ns_c x) U_S
      exact (hnt_sm.mono hUS_U₁).add hns_sm
  have h_is_nn : ∀ (σ : Bool), ∀ x ∈ U_S, IsFutureNullNormal g T W.ι x (ν_sheet σ x) := by
    intro σ x hx
    have hxU₀ := hUS_U₀ hx
    have hxU₁ := hUS_U₁ hx
    obtain ⟨htt, h0t, h1t, hT_nt⟩ := hnt_props x hxU₁
    obtain ⟨hss, hts, h0s, h1s⟩ := hns_props x hx
    have hst : B_met x (ns_c x) (nt_c x) = 0 := (hB_sym x hxU₀ _ _).trans hts
    have hν_null : g.form (W.ι x) (ν_sheet σ x) (ν_sheet σ x) = 0 := by
      rw [hB_pair x hxU₀]
      cases σ <;>
      · dsimp only [ν_c]
        simp only [↓reduceIte, Bool.false_eq_true, map_add, map_sub, add_apply, sub_apply,
          htt, hss, hts, hst]
        ring
    have hnt_pair : g.form (W.ι x) (AtlasChart.field e_M (nt_c x) (W.ι x)) (ν_sheet σ x) = -1 := by
      rw [hB_pair x hxU₀]
      cases σ <;>
      · dsimp only [ν_c]
        simp only [↓reduceIte, Bool.false_eq_true, map_add, map_sub, htt, hts]
        ring
    have hν_ne : ν_sheet σ x ≠ 0 := by
      intro h0; rw [h0, map_zero] at hnt_pair; norm_num at hnt_pair
    have hν_fc : g.FutureCausalAt (T.field (W.ι x)) (ν_sheet σ x) := by
      refine ⟨hν_null.le, ?_⟩
      let Nt_vec := AtlasChart.field e_M (nt_c x) (W.ι x)
      have hNt_tl : g.form (W.ι x) Nt_vec Nt_vec < 0 := by
        rw [hB_pair x hxU₀, htt]; norm_num
      have hT_fc_Nt : g.FutureCausalAt Nt_vec (T.field (W.ι x)) :=
        ⟨(T.timelike (W.ι x)).le, (g.symmetric (W.ι x) Nt_vec _).trans_le hT_nt.le⟩
      have hν_fc_Nt : g.FutureCausalAt Nt_vec (ν_sheet σ x) :=
        ⟨hν_null.le, by rw [hnt_pair]; norm_num⟩
      exact g.future_pair_nonpos hNt_tl hT_fc_Nt hν_fc_Nt
    have hν_orth : ∀ w : TangentSpace I₂ x,
        g.form (W.ι x) (mfderiv I₂ I₄ W.ι x w) (ν_sheet σ x) = 0 := by
      intro w
      obtain ⟨c₀, c₁, hw_eq⟩ := hspan_S x hxU₀ w
      have he0_ν : g.form (W.ι x) (AtlasChart.field e_M (e₀_c x) (W.ι x)) (ν_sheet σ x) = 0 := by
        rw [hB_pair x hxU₀]
        cases σ <;>
        · dsimp only [ν_c]
          simp only [↓reduceIte, Bool.false_eq_true, map_add, map_sub, h0t, h0s]
          ring
      have he1_ν : g.form (W.ι x) (AtlasChart.field e_M (e₁_c x) (W.ι x)) (ν_sheet σ x) = 0 := by
        rw [hB_pair x hxU₀]
        cases σ <;>
        · dsimp only [ν_c]
          simp only [↓reduceIte, Bool.false_eq_true, map_add, map_sub, h1t, h1s]
          ring
      rw [hw_eq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, he0_ν, he1_ν,
        mul_zero, add_zero]
    exact ⟨hν_ne, hν_fc, hν_null, hν_orth⟩
  have h_exhausts : ∀ x ∈ U_S, ∀ ν : TangentSpace I₄ (W.ι x),
      IsFutureNullNormal g T W.ι x ν →
        ∃ (σ : Bool) (a : ℝ), 0 < a ∧ ν = a • ν_sheet σ x := by
    intro x hx ν ⟨hν_ne, hν_fc, hν_null, hν_orth⟩
    have hxU₀ := hUS_U₀ hx
    have hxU₁ := hUS_U₁ hx
    obtain ⟨h00, h11, h01⟩ := hortho_U₀ x hxU₀
    have h10 : B_met x (e₁_c x) (e₀_c x) = 0 := (hB_sym x hxU₀ _ _).trans h01
    obtain ⟨htt, h0t, h1t, hT_nt⟩ := hnt_props x hxU₁
    obtain ⟨hss, hts, h0s, h1s⟩ := hns_props x hx
    have ht0 : B_met x (nt_c x) (e₀_c x) = 0 := (hB_sym x hxU₀ _ _).trans h0t
    have ht1 : B_met x (nt_c x) (e₁_c x) = 0 := (hB_sym x hxU₀ _ _).trans h1t
    have hst : B_met x (ns_c x) (nt_c x) = 0 := (hB_sym x hxU₀ _ _).trans hts
    have hs0 : B_met x (ns_c x) (e₀_c x) = 0 := (hB_sym x hxU₀ _ _).trans h0s
    have hs1 : B_met x (ns_c x) (e₁_c x) = 0 := (hB_sym x hxU₀ _ _).trans h1s
    let v_c : V₄ := mvfderiv I₄ e_M (W.ι x) ν
    have hv_field : AtlasChart.field e_M v_c (W.ι x) = ν := by
      apply (AtlasChart.deriv_invertible e_M he_M hxU₀.2).injective
      exact AtlasChart.push_field e_M he_M v_c hxU₀.2
    let f_R : V₄ →ₗ[ℝ] V₄ :=
      { toFun := fun c => c 0 • nt_c x + c 1 • ns_c x + c 2 • e₀_c x + c 3 • e₁_c x
        map_add' := fun c₁ c₂ => by simp [add_smul]; abel
        map_smul' := fun r c => by simp [smul_add, mul_smul] }
    have hf_R_gram : ∀ c : V₄,
        B_met x (nt_c x) (f_R c) = -c 0 ∧
        B_met x (ns_c x) (f_R c) = c 1 ∧
        B_met x (e₀_c x) (f_R c) = c 2 ∧
        B_met x (e₁_c x) (f_R c) = c 3 := by
      intro c
      dsimp only [f_R, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [map_add, map_smul, htt, hts, ht0, ht1, smul_eq_mul]; ring
      · simp only [map_add, map_smul, hst, hss, hs0, hs1, smul_eq_mul]; ring
      · simp only [map_add, map_smul, h0t, h0s, h00, h01, smul_eq_mul]; ring
      · simp only [map_add, map_smul, h1t, h1s, h10, h11, smul_eq_mul]; ring
    have hf_R_inj : Function.Injective f_R := by
      intro c₁ c₂ heq
      have hsub : f_R (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      have hg := hf_R_gram (c₁ - c₂)
      simp only [hsub, map_zero] at hg
      ext i; fin_cases i
      · change c₁ 0 = c₂ 0; have : (c₁ - c₂) 0 = c₁ 0 - c₂ 0 := rfl; linarith [hg.1]
      · change c₁ 1 = c₂ 1; have : (c₁ - c₂) 1 = c₁ 1 - c₂ 1 := rfl; linarith [hg.2.1]
      · change c₁ 2 = c₂ 2; have : (c₁ - c₂) 2 = c₁ 2 - c₂ 2 := rfl; linarith [hg.2.2.1]
      · change c₁ 3 = c₂ 3; have : (c₁ - c₂) 3 = c₁ 3 - c₂ 3 := rfl; linarith [hg.2.2.2]
    obtain ⟨c, hc_eq⟩ := (LinearEquiv.ofInjectiveEndo f_R hf_R_inj).surjective v_c
    change f_R c = v_c at hc_eq
    have hc_gram := hf_R_gram c
    rw [hc_eq] at hc_gram
    have hc2 : c 2 = 0 := by
      rw [← hc_gram.2.2.1, ← hB_pair x hxU₀, hv_field, ← (hu_push x hxU₀).1]
      exact hν_orth (u_tan 0 x)
    have hc3 : c 3 = 0 := by
      rw [← hc_gram.2.2.2, ← hB_pair x hxU₀, hv_field, ← (hu_push x hxU₀).2]
      exact hν_orth (u_tan 1 x)
    have hv_decomp : v_c = c 0 • nt_c x + c 1 • ns_c x := by
      rw [← hc_eq]; dsimp only [f_R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero]
    have hc_null : -(c 0) ^ 2 + (c 1) ^ 2 = 0 := by
      have hn : B_met x v_c v_c = 0 := by rw [← hB_pair x hxU₀, hv_field]; exact hν_null
      rw [hv_decomp] at hn
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, htt, hss, hts, hst] at hn
      linarith
    have hc0_pos : 0 < c 0 := by
      let Nt_vec := AtlasChart.field e_M (nt_c x) (W.ι x)
      have hNt_ft : T.FutureTimelikeAt (W.ι x) Nt_vec :=
        ⟨by rw [hB_pair x hxU₀, htt]; norm_num, hT_nt⟩
      have hpair_le : g.form (W.ι x) Nt_vec ν ≤ 0 :=
        g.future_pair_nonpos (T.timelike (W.ι x)) hNt_ft.causal hν_fc
      have hpair_ne : g.form (W.ι x) Nt_vec ν ≠ 0 := fun hz =>
        (ObserverFrame.positive_perpendicular g (by rw [hB_pair x hxU₀, htt]; norm_num)
          hν_ne hz).not_ge hν_null.le
      have hpair_neg : g.form (W.ι x) Nt_vec ν < 0 := lt_of_le_of_ne hpair_le hpair_ne
      rw [← hv_field, hB_pair x hxU₀, hc_gram.1] at hpair_neg
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (c 1) ^ 2 = (c 0) ^ 2 by linarith) with hc1_eq | hc1_neg
    · refine ⟨true, c 0, hc0_pos, ?_⟩
      rw [← hv_field, hv_decomp, hc1_eq]
      apply (AtlasChart.deriv_invertible e_M he_M hxU₀.2).injective
      simp [AtlasChart.push_field e_M he_M _ hxU₀.2, ν_sheet, ν_c, smul_add]
    · refine ⟨false, c 0, hc0_pos, ?_⟩
      rw [← hv_field, hv_decomp, hc1_neg]
      apply (AtlasChart.deriv_invertible e_M he_M hxU₀.2).injective
      simp [AtlasChart.push_field e_M he_M _ hxU₀.2, ν_sheet, ν_c, neg_smul,
        sub_eq_add_neg]
  refine ⟨{
    U_S := U_S
    isOpen_U := hUS_open
    e_S := e_S
    mem_atlas_S := he_S
    sub_chart_S := fun x hx => (hUS_U₀ hx).1
    u_tan := u_tan
    smooth_u := fun a => (hu_sm_U₀ a).mono hUS_U₀
    orthonormal_u := fun x hx => by
      dsimp only
      have hxU₀ := hUS_U₀ hx
      rw [(hu_push x hxU₀).1, (hu_push x hxU₀).2,
        hB_pair x hxU₀, hB_pair x hxU₀, hB_pair x hxU₀]
      exact hortho_U₀ x hxU₀
    ν_sheet := ν_sheet
    smooth_ν := hν_sm
    is_null_normal := h_is_nn
    exhausts := h_exhausts
  }, hx₀_US⟩

/-- Any given `IsFutureNullNormal g T W.ι x₀ ν₀` extends to a smooth `IsFutureNullNormal` section
on an open neighborhood `U_S ⊆ (chartAt V₂ x₀).source` of `x₀` together with a smooth induced
orthonormal tangent frame `(u_tan 0, u_tan 1)`. -/
theorem exists_smooth_null_normal_extension
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _)}
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {x₀ : S} {ν₀ : TangentSpace I₄ (W.ι x₀)}
    (hν₀ : IsFutureNullNormal g T W.ι x₀ ν₀) :
    ∃ (F : LocalNullNormalFrame W) (ν : (x : S) → TangentSpace I₄ (W.ι x)),
      x₀ ∈ F.U_S ∧
      ν x₀ = ν₀ ∧
      ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞ (fun x => TotalSpace.mk' V₄ (W.ι x) (ν x)) F.U_S ∧
      ∀ x ∈ F.U_S, IsFutureNullNormal g T W.ι x (ν x) := by
  obtain ⟨F, hx₀⟩ := exists_local_future_null_normal_frame W x₀
  obtain ⟨σ, a, ha, hν₀_eq⟩ := F.exhausts x₀ hx₀ ν₀ hν₀
  let ν : (x : S) → TangentSpace I₄ (W.ι x) := fun x => a • F.ν_sheet σ x
  refine ⟨F, ν, hx₀, hν₀_eq.symm, ?_, ?_⟩
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    have hsm := (F.smooth_ν σ).contMDiffAt (F.isOpen_U.mem_nhds hx)
    obtain ⟨h1, h2⟩ := Bundle.contMDiffAt_totalSpace.mp hsm
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨h1, ?_⟩
    have h2' : ContMDiffAt I₂ I₄ ∞
        (fun z => a • (trivializationAt V₄ (TangentSpace I₄) (W.ι x)
          (TotalSpace.mk' V₄ (W.ι z) (F.ν_sheet σ z))).2) x :=
      (contMDiffAt_const (I := I₂) (I' := 𝓘(ℝ, ℝ)) (c := a)).smul h2
    apply h2'.congr_of_eventuallyEq
    filter_upwards [(W.smooth_ι x).continuousAt.preimage_mem_nhds
      ((chartAt V₄ (W.ι x)).open_source.mem_nhds (mem_chart_source V₄ (W.ι x)))] with z hz
    dsimp only [ν]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt V₄ (TangentSpace I₄) (W.ι x)) hz,
      ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt V₄ (TangentSpace I₄) (W.ι x)) hz, map_smul]
  · intro x hx
    obtain ⟨hne, hfc, hnull, horth⟩ := F.is_null_normal σ x hx
    refine ⟨smul_ne_zero ha.ne' hne, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [ν, map_smul, smul_apply, smul_eq_mul, hnull, mul_zero, le_rfl]
      · simp only [ν, map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos ha.le hfc.2
    · simp only [ν, map_smul, smul_apply, smul_eq_mul, hnull, mul_zero]
    · intro w
      simp only [ν, map_smul, smul_eq_mul, horth w, mul_zero]


/-! ### 3B. Surface Geodesic Variations & Absence of Interior Focal Points Along Frontier Rays -/

/-- Open domain in `S × ℝ` of the future-null ray map associated with sheet `σ` of `F`. -/
def LocalNullNormalFrame.rayDomain
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool) : Set (S × ℝ) :=
  {p : S × ℝ | p.1 ∈ F.U_S ∧
    p.2 ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ (W.ι p.1) (F.ν_sheet σ p.1))}

/-- Future-null ray map `(x, s) ↦ exp_{W.ι x}(s • F.ν_sheet σ x)`. -/
def LocalNullNormalFrame.rayMap
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool) (p : S × ℝ) : M :=
  maximalGeodesic D hs (TotalSpace.mk' V₄ (W.ι p.1) (F.ν_sheet σ p.1)) p.2

lemma LocalNullNormalFrame.isOpen_and_smoothOn_rayMap
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool) :
    IsOpen (F.rayDomain D hs σ) ∧
      ContMDiffOn (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞
        (F.rayMap D hs σ) (F.rayDomain D hs σ) := by
  let Fl := maximalGeodesicFlow D hs
  let Q : S × ℝ → ℝ × TangentBundle I₄ M :=
    fun p => (p.2, TotalSpace.mk' V₄ (W.ι p.1) (F.ν_sheet σ p.1))
  have hν_prod : ContMDiffOn I₂ 𝓘(ℝ, V₄ × V₄) ∞
      (fun x => TotalSpace.mk' V₄ (W.ι x) (F.ν_sheet σ x)) F.U_S := by
    rw [modelWithCornersSelf_prod]
    exact F.smooth_ν σ
  have hQ_sm : ContMDiffOn (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ))
      (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, V₄ × V₄)) ∞ Q (F.U_S ×ˢ (univ : Set ℝ)) := by
    intro p hp
    have h1 : ContMDiffAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ Prod.snd p :=
      contMDiff_snd.contMDiffAt
    have h2 : ContMDiffAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) 𝓘(ℝ, V₄ × V₄) ∞
        (fun q : S × ℝ => TotalSpace.mk' V₄ (W.ι q.1) (F.ν_sheet σ q.1)) p :=
      (hν_prod.contMDiffAt (F.isOpen_U.mem_nhds hp.1)).comp p contMDiff_fst.contMDiffAt
    exact (h1.prodMk h2).contMDiffWithinAt
  have hdom_eq : F.rayDomain D hs σ = (F.U_S ×ˢ (univ : Set ℝ)) ∩ Q ⁻¹' Fl.domain := by
    ext p
    simp [LocalNullNormalFrame.rayDomain, Q, geodesicTimeDomain, Fl]
  have hopen : IsOpen (F.rayDomain D hs σ) := by
    rw [hdom_eq]
    exact hQ_sm.continuousOn.isOpen_inter_preimage (F.isOpen_U.prod isOpen_univ) Fl.open_domain
  refine ⟨hopen, ?_⟩
  intro p hp
  have hp' : p ∈ (F.U_S ×ˢ (univ : Set ℝ)) ∩ Q ⁻¹' Fl.domain := hdom_eq ▸ hp
  have hQ_at := hQ_sm.contMDiffAt ((F.isOpen_U.prod isOpen_univ).mem_nhds hp'.1)
  have hFl_at := Fl.smooth.contMDiffAt (Fl.open_domain.mem_nhds hp'.2)
  have hcomp_at : ContMDiffAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ ∞ (F.rayMap D hs σ) p :=
    tangent_proj_smooth.contMDiffAt.comp p (hFl_at.comp p hQ_at)
  exact hcomp_at.contMDiffWithinAt

/-- Any pair `u₀, u₁ ∈ V₂` whose pushforwards under a linear map into `T_p M` are `g_p`-orthonormal
spans `V₂`. -/
lemma span_v2_of_orthonormal_map
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M)
    (L : V₂ →L[ℝ] TangentSpace I₄ p) {u₀ u₁ : V₂}
    (h00 : g.form p (L u₀) (L u₀) = 1)
    (h11 : g.form p (L u₁) (L u₁) = 1)
    (h01 : g.form p (L u₀) (L u₁) = 0)
    (w : V₂) :
    ∃ c₀ c₁ : ℝ, w = c₀ • u₀ + c₁ • u₁ := by
  have h10 : g.form p (L u₁) (L u₀) = 0 := (g.symmetric p _ _).trans h01
  let f : V₂ →ₗ[ℝ] V₂ :=
    { toFun := fun c => c 0 • u₀ + c 1 • u₁
      map_add' := fun c₁ c₂ => by simp [add_smul]; abel
      map_smul' := fun r c => by simp [smul_add, mul_smul] }
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hsub : L (f (c₁ - c₂)) = 0 := by
      have : f (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      rw [this, map_zero]
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hsub
    rw [map_add, map_smul, map_smul] at hsub
    have hp₀ : g.form p (L u₀) ((c₁ - c₂) 0 • L u₀ + (c₁ - c₂) 1 • L u₁) = 0 := by
      rw [hsub, map_zero]
    have hp₁ : g.form p (L u₁) ((c₁ - c₂) 0 • L u₀ + (c₁ - c₂) 1 • L u₁) = 0 := by
      rw [hsub, map_zero]
    simp only [map_add, map_smul, h00, h01, h10, h11, smul_eq_mul] at hp₀ hp₁
    ext i; fin_cases i
    · change c₁ 0 = c₂ 0; have : (c₁ - c₂) 0 = c₁ 0 - c₂ 0 := rfl; linarith
    · change c₁ 1 = c₂ 1; have : (c₁ - c₂) 1 = c₁ 1 - c₂ 1 := rfl; linarith
  obtain ⟨c, hc⟩ := (LinearEquiv.ofInjectiveEndo f hf_inj).surjective w
  exact ⟨c 0, c 1, hc.symm⟩

/-- Upgrading a `gramDet2` bound from an orthonormal pair `(u₀, u₁)` to arbitrary tangent pairs
`(w₀, w₁)` by `2 × 2` determinant scaling. -/
lemma gramDet2_le_of_orthonormal_pair
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p₁ p₂ : M)
    (L₁ : V₂ →L[ℝ] TangentSpace I₄ p₁)
    (L₂ : V₂ →L[ℝ] TangentSpace I₄ p₂)
    {u₀ u₁ : V₂}
    (h00 : g.form p₁ (L₁ u₀) (L₁ u₀) = 1)
    (h11 : g.form p₁ (L₁ u₁) (L₁ u₁) = 1)
    (h01 : g.form p₁ (L₁ u₀) (L₁ u₁) = 0)
    (hle : gramDet2 g p₂ (L₂ u₀) (L₂ u₁) ≤ gramDet2 g p₁ (L₁ u₀) (L₁ u₁))
    (w₀ w₁ : V₂) :
    gramDet2 g p₂ (L₂ w₀) (L₂ w₁) ≤ gramDet2 g p₁ (L₁ w₀) (L₁ w₁) := by
  obtain ⟨a₀, a₁, hw₀⟩ := span_v2_of_orthonormal_map g p₁ L₁ h00 h11 h01 w₀
  obtain ⟨b₀, b₁, hw₁⟩ := span_v2_of_orthonormal_map g p₁ L₁ h00 h11 h01 w₁
  rw [hw₀, hw₁, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    gramDet2_linear_comb, gramDet2_linear_comb]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- Smooth coordinate curve in a `2`-manifold chart `e_B` passing through `y₀` at `ε = 0` with
prescribed initial velocity `w`. -/
def surfaceChartCurve
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B]
    (e_B : OpenPartialHomeomorph B V₂) (y₀ : B) (w : TangentSpace I₂ y₀) (ε : ℝ) : B :=
  e_B.symm (e_B y₀ + ε • mvfderiv I₂ e_B y₀ w)

lemma surfaceChartCurve_spec
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    {e_B : OpenPartialHomeomorph B V₂} (he_B : e_B ∈ IsManifold.maximalAtlas I₂ ∞ B)
    {U_B : Set B} (hU_B : IsOpen U_B) {y₀ : B} (hy₀_U : y₀ ∈ U_B) (hy₀_src : y₀ ∈ e_B.source)
    (w : TangentSpace I₂ y₀) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ε ∈ Ioo (-δ) δ, surfaceChartCurve e_B y₀ w ε ∈ U_B ∩ e_B.source) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I₂ ∞ (surfaceChartCurve e_B y₀ w) (Ioo (-δ) δ) ∧
      surfaceChartCurve e_B y₀ w 0 = y₀ ∧
      (curveVelocity (I := I₂) (surfaceChartCurve e_B y₀ w) 0 : V₂) = w := by
  let ξ : V₂ := mvfderiv I₂ e_B y₀ w
  let line : ℝ → V₂ := fun ε => e_B y₀ + ε • ξ
  have hline_sm : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  let V_tgt : Set V₂ := e_B.target ∩ e_B.symm ⁻¹' (U_B ∩ e_B.source)
  have hV_open : IsOpen V_tgt :=
    e_B.continuousOn_symm.isOpen_inter_preimage e_B.open_target (hU_B.inter e_B.open_source)
  have h0_V : line 0 ∈ V_tgt := by
    refine ⟨?_, ?_⟩
    · dsimp [line]; rw [zero_smul, add_zero]; exact e_B.map_source hy₀_src
    · change e_B.symm (e_B y₀ + (0 : ℝ) • ξ) ∈ U_B ∩ e_B.source
      rw [zero_smul, add_zero, e_B.left_inv hy₀_src]
      exact ⟨hy₀_U, hy₀_src⟩
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
    (hline_sm.continuous.continuousAt.preimage_mem_nhds (hV_open.mem_nhds h0_V))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball_sub
  have hc0 : surfaceChartCurve e_B y₀ w 0 = y₀ := by
    unfold surfaceChartCurve
    rw [zero_smul, add_zero, e_B.left_inv hy₀_src]
  refine ⟨δ, hδ_pos, ?_, ?_, hc0, ?_⟩
  · intro ε hε
    exact (hball_sub hε).2
  · intro ε hε
    have hsymm : ContMDiffAt I₂ I₂ ∞ e_B.symm (line ε) :=
      contMDiffAt_symm_of_mem_maximalAtlas he_B (hball_sub hε).1
    have hcomp_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ ((e_B.symm : V₂ → B) ∘ line) ε :=
      hsymm.comp ε hline_sm.contDiffAt.contMDiffAt
    exact hcomp_at.contMDiffWithinAt
  · have hline_d : HasDerivAt line ξ 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add (e_B y₀)
    have hev : (e_B : B → V₂) ∘ surfaceChartCurve e_B y₀ w =ᶠ[𝓝 (0 : ℝ)] line := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨(neg_neg_of_pos hδ_pos : -δ < (0 : ℝ)), hδ_pos⟩] with ε hε
      exact e_B.right_inv (hball_sub hε).1
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ (surfaceChartCurve e_B y₀ w) 0 := by
      have hcomp_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ ((e_B.symm : V₂ → B) ∘ line) 0 :=
        (contMDiffAt_symm_of_mem_maximalAtlas he_B h0_V.1).comp 0 hline_sm.contDiffAt.contMDiffAt
      exact hcomp_at
    have hsrc0 : surfaceChartCurve e_B y₀ w 0 ∈ e_B.source := by rw [hc0]; exact hy₀_src
    have hd_chart := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he_B hsrc0) hγ_at
    have hcv_eq : chartVelocity e_B (surfaceChartCurve e_B y₀ w) 0 = ξ :=
      hd_chart.unique (hline_d.congr_of_eventuallyEq hev)
    change (curveVelocity (I := I₂) (surfaceChartCurve e_B y₀ w) 0 : V₂) = w
    unfold chartVelocity at hcv_eq
    revert hcv_eq
    generalize hpt : surfaceChartCurve e_B y₀ w 0 = z_pt
    rw [hc0] at hpt
    subst z_pt
    intro hcv_eq
    exact congrArg (fun v : TangentSpace I₂ y₀ => (v : V₂))
      ((AtlasChart.deriv_invertible e_B he_B hy₀_src).injective hcv_eq)

/-- Leibniz rule for `Jacobi.alongRate` under multiplication by a smooth scalar function `f`. -/
private lemma alongRate_fn_smul
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    {γ : ℝ → M} {V : (s : ℝ) → TangentSpace I₄ (γ s)} {f : ℝ → ℝ} {t : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ t)
    (hf : ContDiffAt ℝ ∞ f t)
    (hV : Jacobi.SmoothAt γ V t) :
    Jacobi.SmoothAt γ (fun s => f s • V s) t ∧
      Jacobi.alongRate D γ (fun s => f s • V s) t =
        deriv f t • V t + f t • Jacobi.alongRate D γ V t := by
  let c := chartAt V₄ (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source V₄ _
  have hcf_eq : chartField c γ (fun s => f s • V s) = fun s => f s • chartField c γ V s := by
    funext s; simp [chartField]
  have hV_cf : ContDiffAt ℝ ∞ (chartField c γ V) t := Jacobi.chartField_smoothAt c hc hp hV
  have hsm : Jacobi.SmoothAt γ (fun s => f s • V s) t := by
    apply Jacobi.smoothAt_of_chartField hg
    rw [hcf_eq]
    exact hf.smul hV_cf
  refine ⟨hsm, ?_⟩
  apply (AtlasChart.deriv_invertible c hc hp).injective
  have hr₁ := Jacobi.alongRate_chart D c hc hp hg hsm
  have hr₂ := Jacobi.alongRate_chart D c hc hp hg hV
  have hd : HasDerivAt (fun s => f s • chartField c γ V s)
      (deriv f t • chartField c γ V t + f t • deriv (chartField c γ V) t) t := by
    convert (hf.differentiableAt (by simp)).hasDerivAt.smul
      (hV_cf.differentiableAt (by simp)).hasDerivAt using 1
    exact add_comm _ _
  change chartField c γ (Jacobi.alongRate D γ (fun s => f s • V s)) t =
    mvfderiv I₄ c (γ t) (deriv f t • V t + f t • Jacobi.alongRate D γ V t)
  rw [hr₁, map_add, map_smul, map_smul]
  change deriv (chartField c γ (fun s => f s • V s)) t + _ =
    deriv f t • chartField c γ V t + f t • chartField c γ (Jacobi.alongRate D γ V) t
  rw [hcf_eq, hd.deriv, hr₂]
  simp only [map_smul, smul_apply, smul_add]
  abel

/-- Along any affine geodesic `γ`, an affine-linear multiple `(μ + r_lin * (s - s_foc)) • γ'(s)`
of the geodesic velocity is a genuine Jacobi field with covariant derivative `r_lin • γ'(s)`. -/
private lemma tangential_affine_isJacobi
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (ht : D.torsion = 0)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (hgeo : IsGeodesicOn D γ J)
    (μ r_lin s_foc : ℝ) :
    let W_tan : (s : ℝ) → TangentSpace I₄ (γ s) :=
      fun s => (μ + r_lin * (s - s_foc)) • curveVelocity (I := I₄) γ s
    Jacobi.IsJacobiOn D hs ht γ W_tan J ∧
      ∀ s ∈ J, Jacobi.alongRate D γ W_tan s = r_lin • curveVelocity (I := I₄) γ s := by
  intro W_tan
  let A := curveVelocity (I := I₄) γ
  let f : ℝ → ℝ := fun s => μ + r_lin * (s - s_foc)
  have hf_sm : ContDiff ℝ ∞ f :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hf_deriv : ∀ s : ℝ, deriv f s = r_lin := fun s => by
    have hd : HasDerivAt f (0 + r_lin * (1 - 0)) s :=
      (hasDerivAt_const s μ).add (((hasDerivAt_id s).sub (hasDerivAt_const s s_foc)).const_mul r_lin)
    simpa using hd.deriv
  have hA_sm : ∀ s ∈ J, Jacobi.SmoothAt γ A s := fun s hs_mem => by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h := tangentLift_smoothAt (hgeo.1.contMDiffAt (oJ.mem_nhds hs_mem))
    rw [modelWithCornersSelf_prod] at h
    exact h
  have hW_rate : ∀ s ∈ J,
      Jacobi.SmoothAt γ W_tan s ∧ Jacobi.alongRate D γ W_tan s = r_lin • A s := by
    intro s hs_mem
    obtain ⟨hsm, hr⟩ := alongRate_fn_smul D (hgeo.1.contMDiffAt (oJ.mem_nhds hs_mem))
      hf_sm.contDiffAt (hA_sm s hs_mem)
    rw [hf_deriv s, Jacobi.alongRate_geodesic_velocity_zero D hgeo oJ hs_mem, smul_zero, add_zero] at hr
    exact ⟨hsm, hr⟩
  refine ⟨⟨fun s hs_mem => (hW_rate s hs_mem).1.contMDiffWithinAt, ?_⟩,
    fun s hs_mem => (hW_rate s hs_mem).2⟩
  intro s hs_mem
  have hev : ∀ᶠ r in 𝓝 s, (Jacobi.alongRate D γ W_tan r : V₄) = (r_lin • A) r := by
    filter_upwards [oJ.mem_nhds hs_mem] with r hr
    exact congrArg (fun z : TangentSpace I₄ (γ r) => (z : V₄)) (hW_rate r hr).2
  have h2_rate : Jacobi.alongRate D γ (Jacobi.alongRate D γ W_tan) s = 0 := by
    have heq := Jacobi.alongRate_congr_germ D (Filter.EventuallyEq.rfl : γ =ᶠ[𝓝 s] γ) hev
    have hsm_r := Jacobi.alongRate_smul D r_lin (hA_sm s hs_mem)
    rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo oJ hs_mem, smul_zero] at hsm_r
    exact heq.trans hsm_r
  have hR_zero : curvatureTensor D hs ht (γ s) (W_tan s) (A s) (A s) = 0 := by
    dsimp only [W_tan]
    simp only [map_smul, smul_apply]
    change (μ + r_lin * (s - s_foc)) • curvatureTensor D hs ht (γ s) (A s) (A s) (A s) = 0
    have hsk : curvatureTensor D hs ht (γ s) (A s) (A s) (A s) =
        -curvatureTensor D hs ht (γ s) (A s) (A s) (A s) :=
      curvature_skew D (extend V₄ (A s)) (extend V₄ (A s)) (extend V₄ (A s)) (γ s)
    have h2 : (2 : ℝ) • curvatureTensor D hs ht (γ s) (A s) (A s) (A s) = 0 := by
      calc (2 : ℝ) • curvatureTensor D hs ht (γ s) (A s) (A s) (A s)
          = curvatureTensor D hs ht (γ s) (A s) (A s) (A s) +
              curvatureTensor D hs ht (γ s) (A s) (A s) (A s) := two_smul ℝ _
        _ = curvatureTensor D hs ht (γ s) (A s) (A s) (A s) +
              (-curvatureTensor D hs ht (γ s) (A s) (A s) (A s)) := by conv_rhs => rw [← hsk]
        _ = 0 := add_neg_cancel _
    rw [(smul_eq_zero.mp h2).resolve_left (by norm_num), smul_zero]
  unfold Jacobi.jacobiForce
  change Jacobi.alongRate D γ (Jacobi.alongRate D γ W_tan) s +
    curvatureTensor D hs ht (γ s) (W_tan s) (A s) (A s) = 0
  rw [h2_rate, hR_zero, add_zero]

/-- Elementary second-derivative local-minimum test on `(-δ, δ)`. -/
private lemma second_deriv_nonneg_of_local_min
    {f f' : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ)
    (hf0 : f 0 = 0)
    (hmin : ∀ ε ∈ Ioo (-δ) δ, 0 ≤ f ε)
    (hdf : ∀ ε ∈ Ioo (-δ) δ, HasDerivAt f (f' ε) ε)
    (hf'0 : f' 0 = 0)
    (hdf' : HasDerivAt f' L 0) :
    0 ≤ L := by
  by_contra hneg
  rw [not_le] at hneg
  have hlim : Tendsto (slope f' 0) (𝓝[>] 0) (𝓝 L) :=
    hdf'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hev : {ε : ℝ | slope f' 0 ε < 0} ∈ 𝓝[>] (0 : ℝ) :=
    hlim.eventually (isOpen_Iio.mem_nhds hneg)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ₁ : ℝ := min r δ
  have hδ₁_pos : 0 < δ₁ := lt_min hr_pos hδ
  have hf'_neg : ∀ ε ∈ Ioo (0 : ℝ) δ₁, f' ε < 0 := by
    intro ε hε
    have hmem : ε ∈ Metric.ball (0 : ℝ) r ∩ Ioi (0 : ℝ) := by
      refine ⟨?_, hε.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact lt_of_lt_of_le hε.2 (min_le_left r δ)
    have hsl : slope f' 0 ε < 0 := hr_sub hmem
    rw [slope_def_field, hf'0, sub_zero, sub_zero, div_lt_iff₀ hε.1, zero_mul] at hsl
    exact hsl
  let b : ℝ := δ₁ / 2
  have hb_pos : 0 < b := half_pos hδ₁_pos
  have hb_sub : Icc (0 : ℝ) b ⊆ Ioo (-δ) δ := fun ε hε =>
    ⟨by linarith [hε.1, hδ], lt_of_le_of_lt hε.2 (lt_of_lt_of_le (half_lt_self hδ₁_pos) (min_le_right r δ))⟩
  have hanti : StrictAntiOn f (Icc (0 : ℝ) b) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 b)
      (fun ε hε => (hdf ε (hb_sub hε)).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hI : x ∈ Ioo (-δ) δ := hb_sub ⟨hx.1.le, hx.2.le⟩
        rw [(hdf x hI).deriv]
        exact hf'_neg x ⟨hx.1, lt_trans hx.2 (half_lt_self hδ₁_pos)⟩)
  have hlt : f b < f 0 := hanti ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
  rw [hf0] at hlt
  exact hlt.not_ge (hmin b (hb_sub ⟨hb_pos.le, le_rfl⟩))

/-- Zero derivative at `s₀` for a metric pairing `g(U s, V s)` when both `U s₀ = 0` and `V s₀ = 0`,
`U` is chart-continuous at `s₀`, and `V` is smooth along `γ` at `s₀`. -/
private lemma hasDerivAt_zero_of_both_vanish
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    {γ : ℝ → M} {s₀ : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s₀)
    {U V : (s : ℝ) → TangentSpace I₄ (γ s)}
    (hU0 : U s₀ = 0) (hV0 : V s₀ = 0)
    (hU_cont : ContinuousAt (chartField (chartAt V₄ (γ s₀)) γ U) s₀)
    (hV_sm : Jacobi.SmoothAt γ V s₀) :
    HasDerivAt (fun s => g.form (γ s) (U s) (V s)) 0 s₀ := by
  let c := chartAt V₄ (γ s₀)
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ s₀ ∈ c.source := mem_chart_source V₄ _
  let B := AtlasChart.metricInChart g.toPseudoRiemannianMetric c
  let u := chartField c γ U
  let v := chartField c γ V
  have hu0 : u s₀ = 0 := by change mvfderiv I₄ c (γ s₀) (U s₀) = 0; rw [hU0, map_zero]
  have hv0 : v s₀ = 0 := by change mvfderiv I₄ c (γ s₀) (V s₀) = 0; rw [hV0, map_zero]
  have hv_d : HasDerivAt v (deriv v s₀) s₀ :=
    ((Jacobi.chartField_smoothAt c hc hp hV_sm).differentiableAt (by simp)).hasDerivAt
  have hB_cont : ContinuousAt (fun s => B (c (γ s))) s₀ := by
    have hc_at : ContinuousAt (fun s => c (γ s)) s₀ :=
      ((contMDiffAt_of_mem_maximalAtlas hc hp).comp s₀ hg).continuousAt
    have hB_at : ContinuousAt B (c (γ s₀)) :=
      ((AtlasChart.metricInChart_smooth g.toPseudoRiemannianMetric c hc).contDiffAt
        (c.open_target.mem_nhds (c.map_source hp))).continuousAt
    exact ContinuousAt.comp (g := B) (f := fun s => c (γ s)) hB_at hc_at
  have hd_chart : HasDerivAt (fun s => B (c (γ s)) (u s) (v s)) 0 s₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hsl_eq : slope (fun s => B (c (γ s)) (u s) (v s)) s₀ =
        fun s => B (c (γ s)) (u s) (slope v s₀ s) := by
      funext s
      simp only [slope_fun_def, hu0, hv0, map_zero, sub_zero, vsub_eq_sub, map_smul, smul_eq_mul]
    rw [hsl_eq]
    let evalB : (V₄ →L[ℝ] V₄ →L[ℝ] ℝ) × V₄ × V₄ → ℝ := fun p => p.1 p.2.1 p.2.2
    have heval_cont : Continuous evalB :=
      (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
    have hu_lim : Tendsto u (𝓝[≠] s₀) (𝓝 (0 : V₄)) := by
      rw [← hu0]; exact hU_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod_lim : Tendsto (fun s => (B (c (γ s)), u s, slope v s₀ s)) (𝓝[≠] s₀)
        (𝓝 (B (c (γ s₀)), (0 : V₄), deriv v s₀)) :=
      (hB_cont.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (hu_lim.prodMk_nhds hv_d.tendsto_slope)
    have hval0 : evalB (B (c (γ s₀)), (0 : V₄), deriv v s₀) = 0 := by simp [evalB]
    have hlim : Tendsto (evalB ∘ fun s => (B (c (γ s)), u s, slope v s₀ s)) (𝓝[≠] s₀) (𝓝 0) := by
      rw [← hval0]; exact (heval_cont.tendsto _).comp hprod_lim
    exact hlim
  have hev : (fun s => B (c (γ s)) (u s) (v s)) =ᶠ[𝓝 s₀]
      fun s => g.form (γ s) (U s) (V s) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs_src
    exact Jacobi.chart_metric_pair g.toPseudoRiemannianMetric c hc hs_src (U s) (V s)
  exact hd_chart.congr_of_eventuallyEq hev.symm

/-- Fundamental properties of a 1-parameter `S`-orthogonal future-null geodesic variation
`α(s, ε) = maximalGeodesic (W.ι (γ_S ε), ν (γ_S ε)) s` along a smooth curve `γ_S` in `S`. -/
private lemma surface_null_variation_properties
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {U_S : Set S} (_hUS_open : IsOpen U_S) {x₀ : S} (_hx₀_US : x₀ ∈ U_S)
    {ν : (x : S) → TangentSpace I₄ (W.ι x)}
    (hν_sm : ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun x => TotalSpace.mk' V₄ (W.ι x) (ν x)) U_S)
    (hν_nn : ∀ x ∈ U_S, IsFutureNullNormal g T W.ι x (ν x))
    {γ_S : ℝ → S} {δ_ε : ℝ} (hδ_pos : 0 < δ_ε)
    (hγS_maps : ∀ ε ∈ Ioo (-δ_ε) δ_ε, γ_S ε ∈ U_S)
    (hγS_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₂ ∞ γ_S (Ioo (-δ_ε) δ_ε))
    (hγS_0 : γ_S 0 = x₀) :
    let β : ℝ → TangentBundle I₄ M := fun ε => TotalSpace.mk' V₄ (W.ι (γ_S ε)) (ν (γ_S ε))
    let α := Jacobi.phaseVariation D hs β
    let U_var := Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε)
    let u₀ : TangentBundle I₄ M := TotalSpace.mk' V₄ (W.ι x₀) (ν x₀)
    let γ := maximalGeodesic D hs u₀
    let J := Jacobi.variationField α
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V₄ × V₄) ∞ β (Ioo (-δ_ε) δ_ε) ∧
    Jacobi.IsVariation D α U_var ∧
    Jacobi.centerCurve α = γ ∧
    {s : ℝ | (s, 0) ∈ U_var} = geodesicTimeDomain D hs u₀ ∧
    Jacobi.IsJacobiOn D hs ht (Jacobi.centerCurve α) J (geodesicTimeDomain D hs u₀) ∧
    (J 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ (curveVelocity (I := I₂) γ_S 0) ∧
    (Jacobi.alongRate D (Jacobi.centerCurve α) J 0 : V₄) =
      Jacobi.alongRate D (W.ι ∘ γ_S) (fun ε => ν (γ_S ε)) 0 ∧
    (∀ s ∈ geodesicTimeDomain D hs u₀,
      g.form (Jacobi.centerCurve α s) (J s) (curveVelocity (I := I₄) (Jacobi.centerCurve α) s) = 0 ∧
      g.form (Jacobi.centerCurve α s) (Jacobi.alongRate D (Jacobi.centerCurve α) J s)
        (curveVelocity (I := I₄) (Jacobi.centerCurve α) s) = 0) ∧
    (∀ ε ∈ Ioo (-δ_ε) δ_ε, ∀ s ∈ geodesicTimeDomain D hs (β ε),
      g.form (α (s, ε)) (curveVelocity (I := I₄) (fun r => α (r, ε)) s)
        (curveVelocity (I := I₄) (fun r => α (s, r)) ε) = 0) := by
  intro β α U_var u₀ γ J
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ_ε) δ_ε := ⟨by linarith, hδ_pos⟩
  have hβ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V₄ × V₄) ∞ β (Ioo (-δ_ε) δ_ε) := by
    rw [modelWithCornersSelf_prod]
    exact hν_sm.comp hγS_sm hγS_maps
  have hβ_0 : β 0 = u₀ := by dsimp [β, u₀]; rw [hγS_0]
  have hvar : Jacobi.IsVariation D α U_var :=
    Jacobi.phaseVariation_isVariation D hs β isOpen_Ioo hβ_sm
  have hcent := Jacobi.phaseVariation_center D hs u₀ β hβ_0 h0_Ioo
  have hjac : Jacobi.IsJacobiOn D hs ht (Jacobi.centerCurve α) J (geodesicTimeDomain D hs u₀) := by
    have hj := Jacobi.variation_isJacobi D hs ht hvar
    rwa [hcent.2] at hj
  have h00_U : ((0 : ℝ), (0 : ℝ)) ∈ U_var := by
    change 0 ∈ Ioo (-δ_ε) δ_ε ∧ 0 ∈ geodesicTimeDomain D hs (β 0)
    exact ⟨h0_Ioo, geodesicTimeDomain_zero D hs _⟩
  have hα_0_slice : ∀ ε : ℝ, α (0, ε) = W.ι (γ_S ε) := fun ε => by
    change ((maximalGeodesicFlow D hs).flow 0 (β ε)).1 = W.ι (γ_S ε)
    rw [(maximalGeodesicFlow D hs).initial]
  have hα_vel0 : ∀ ε : ℝ,
      (curveVelocity (I := I₄) (fun s => α (s, ε)) 0 : V₄) = ν (γ_S ε) := fun ε =>
    congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄)) (maximalGeodesic_initial D hs (β ε))
  have hJ0 : (J 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ (curveVelocity (I := I₂) γ_S 0) := by
    have hsl := Jacobi.variationField_slice α 0 (hvar.2.1.contMDiffAt (hvar.1.mem_nhds h00_U))
    have heq_fn : (fun ε => α (0, ε)) = W.ι ∘ γ_S := funext hα_0_slice
    dsimp only [J]
    rw [hsl, heq_fn]
    have hγS_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ_S 0 := hγS_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_Ioo)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := W.ι) (f := γ_S) (0 : ℝ)
      ((W.smooth_ι (γ_S 0)).mdifferentiableAt (by simp))
      (hγS_at.mdifferentiableAt (by simp)) (1 : ℝ)
    unfold curveVelocity
    revert hcomp
    generalize hpt : γ_S 0 = z_S
    rw [hγS_0] at hpt
    subst z_S
    intro hcomp
    exact congrArg (fun v => (v : V₄)) hcomp
  have hDJ0 : (Jacobi.alongRate D (Jacobi.centerCurve α) J 0 : V₄) =
      Jacobi.alongRate D (W.ι ∘ γ_S) (fun ε => ν (γ_S ε)) 0 := by
    have hcomm := alongRate_comm_of_torsion_free D ht hvar.1 h00_U hvar.2.1
    have hJ_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        (J s : V₄) = curveVelocity (I := I₄) (fun ε => α (s, ε)) 0 := by
      have ho : IsOpen {s : ℝ | (s, 0) ∈ U_var} :=
        hvar.1.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [ho.mem_nhds h00_U] with s hs_mem
      exact Jacobi.variationField_slice α s (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hs_mem))
    have hL := Jacobi.alongRate_congr_germ D
      (Filter.EventuallyEq.rfl : Jacobi.centerCurve α =ᶠ[𝓝 (0 : ℝ)] fun s => α (s, 0)) hJ_ev
    have hR := Jacobi.alongRate_congr_germ (t := (0 : ℝ)) D
      (Filter.EventuallyEq.of_eq (funext hα_0_slice))
      (Filter.Eventually.of_forall hα_vel0)
    exact hL.trans ((congrArg (fun z => (z : V₄)) hcomm).trans hR)
  -- Gauss's lemma for every slice `ε ∈ Ioo (-δ_ε) δ_ε`
  have hgauss : ∀ ε ∈ Ioo (-δ_ε) δ_ε, ∀ s ∈ geodesicTimeDomain D hs (β ε),
      g.form (α (s, ε)) (curveVelocity (I := I₄) (fun r => α (r, ε)) s)
        (curveVelocity (I := I₄) (fun r => α (s, r)) ε) = 0 := by
    intro ε hε
    let J_ε : Set ℝ := geodesicTimeDomain D hs (β ε)
    have hoJ_ε : IsOpen J_ε := geodesicTimeDomain_open D hs (β ε)
    have hord_ε : J_ε.OrdConnected := geodesicTimeDomain_interval D hs (β ε)
    have h0_Jε : (0 : ℝ) ∈ J_ε := geodesicTimeDomain_zero D hs (β ε)
    let γ_ε : ℝ → M := fun r => α (r, ε)
    have hgeo_ε : IsGeodesicOn D γ_ε J_ε := by
      have hg := hvar.2.2 ε
      have hdom_ε : {r : ℝ | (r, ε) ∈ U_var} = J_ε := by
        ext r; exact and_iff_right hε
      rwa [hdom_ε] at hg
    let Y_ε : (r : ℝ) → TangentSpace I₄ (γ_ε r) :=
      fun r => curveVelocity (I := I₄) (fun u => α (r, u)) ε
    let φ_ε : ℝ → ℝ := fun r =>
      g.form (γ_ε r) (curveVelocity (I := I₄) γ_ε r) (Y_ε r)
    have hφ_deriv : ∀ r ∈ J_ε, HasDerivAt φ_ε 0 r := by
      intro r hr
      have hr_U : (r, ε) ∈ U_var := ⟨hε, hr⟩
      have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_ε r := hgeo_ε.1.contMDiffAt (hoJ_ε.mem_nhds hr)
      have hA_at : Jacobi.SmoothAt γ_ε (curveVelocity (I := I₄) γ_ε) r := by
        unfold Jacobi.SmoothAt Jacobi.fieldLift
        have h := tangentLift_smoothAt hγ_at
        rw [modelWithCornersSelf_prod] at h
        exact h
      have hY_at : Jacobi.SmoothAt γ_ε Y_ε r := by
        let c := chartAt V₄ (γ_ε r)
        have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
        have hp : γ_ε r ∈ c.source := mem_chart_source V₄ _
        apply Jacobi.smoothAt_of_chartField hγ_at
        let F_c : ℝ × ℝ → V₄ := fun z => c (α z)
        let O_c : Set (ℝ × ℝ) := U_var ∩ α ⁻¹' c.source
        have hO_c : IsOpen O_c := hvar.2.1.continuousOn.isOpen_inter_preimage hvar.1 c.open_source
        have hF_sm : ContDiffOn ℝ ∞ F_c O_c := fun z hz =>
          ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
            (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
        have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F_c z) (r, ε) :=
          (hF_sm.contDiffAt (hO_c.mem_nhds ⟨hr_U, hp⟩)).fderiv_right (by simp)
        have hcd : ContDiffAt ℝ ∞ (fun s => fderiv ℝ F_c (s, ε) ((0 : ℝ), (1 : ℝ))) r :=
          (hF_d1.comp r (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
        apply hcd.congr_of_eventuallyEq
        have hmem : {s : ℝ | (s, ε) ∈ O_c} ∈ 𝓝 r :=
          (hO_c.preimage (continuous_id.prodMk continuous_const)).mem_nhds ⟨hr_U, hp⟩
        filter_upwards [hmem] with s hs_O
        have hα_z := hvar.2.1.contMDiffAt (hvar.1.mem_nhds hs_O.1)
        have hc_z := contMDiffAt_of_mem_maximalAtlas hc hs_O.2
        have hline : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) ε :=
          (hasDerivAt_const ε s).prodMk (hasDerivAt_id ε)
        have hα_sl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun u => α (s, u)) ε :=
          hα_z.comp ε (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
          (g := (c : M → V₄)) (f := fun u => α (s, u)) ε
          (hc_z.mdifferentiableAt (by simp)) (hα_sl.mdifferentiableAt (by simp)) (1 : ℝ)
        have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun u => α (s, u)) ε (1 : ℝ) =
            fderiv ℝ F_c (s, ε) ((0 : ℝ), (1 : ℝ)) := by
          rw [mfderiv_eq_fderiv]
          exact (((hF_sm.contDiffAt (hO_c.mem_nhds hs_O)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ε hline).deriv
        exact h1.symm.trans h2
      have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hγ_at hA_at hY_at
      rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo_ε hoJ_ε hr, map_zero, zero_apply, zero_add] at hm
      have hcomm := alongRate_comm_of_torsion_free D ht hvar.1 hr_U hvar.2.1
      change HasDerivAt φ_ε
        (g.form (γ_ε r) (curveVelocity (I := I₄) γ_ε r) (Jacobi.alongRate D γ_ε Y_ε r)) r at hm
      rw [hcomm] at hm
      -- Show `g(∂_r α(r, ε), D_ε (∂_r α)(r, ε)) = 0` because `g(∂_r α(r, u), ∂_r α(r, u)) = 0` for `u` near `ε`
      let η_r : ℝ → M := fun u => α (r, u)
      let V_r : (u : ℝ) → TangentSpace I₄ (η_r u) :=
        fun u => curveVelocity (I := I₄) (fun s => α (s, u)) r
      have hη_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η_r ε :=
        (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hr_U)).comp ε
          (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
      have hVr_at : Jacobi.SmoothAt η_r V_r ε := by
        let c := chartAt V₄ (η_r ε)
        have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
        have hp : η_r ε ∈ c.source := mem_chart_source V₄ _
        apply Jacobi.smoothAt_of_chartField hη_at
        let F_c : ℝ × ℝ → V₄ := fun z => c (α z)
        let O_c : Set (ℝ × ℝ) := U_var ∩ α ⁻¹' c.source
        have hO_c : IsOpen O_c := hvar.2.1.continuousOn.isOpen_inter_preimage hvar.1 c.open_source
        have hF_sm : ContDiffOn ℝ ∞ F_c O_c := fun z hz =>
          ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
            (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
        have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F_c z) (r, ε) :=
          (hF_sm.contDiffAt (hO_c.mem_nhds ⟨hr_U, hp⟩)).fderiv_right (by simp)
        have hcd : ContDiffAt ℝ ∞ (fun u => fderiv ℝ F_c (r, u) ((1 : ℝ), (0 : ℝ))) ε :=
          (hF_d1.comp ε (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
        apply hcd.congr_of_eventuallyEq
        have hmem : {u : ℝ | (r, u) ∈ O_c} ∈ 𝓝 ε :=
          (hO_c.preimage (continuous_const.prodMk continuous_id)).mem_nhds ⟨hr_U, hp⟩
        filter_upwards [hmem] with u hu_O
        have hα_z := hvar.2.1.contMDiffAt (hvar.1.mem_nhds hu_O.1)
        have hc_z := contMDiffAt_of_mem_maximalAtlas hc hu_O.2
        have hline : HasDerivAt (fun s : ℝ => (s, u)) ((1 : ℝ), (0 : ℝ)) r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r u)
        have hα_sl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s => α (s, u)) r :=
          ContMDiffAt.comp (f := fun s : ℝ => (s, u)) r hα_z
            ((contDiffAt_id (x := r)).prodMk contDiffAt_const).contMDiffAt
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
          (g := (c : M → V₄)) (f := fun s => α (s, u)) r
          (hc_z.mdifferentiableAt (by simp)) (hα_sl.mdifferentiableAt (by simp)) (1 : ℝ)
        have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun s => α (s, u)) r (1 : ℝ) =
            fderiv ℝ F_c (r, u) ((1 : ℝ), (0 : ℝ)) := by
          rw [mfderiv_eq_fderiv]
          exact (((hF_sm.contDiffAt (hO_c.mem_nhds hu_O)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hline).deriv
        exact h1.symm.trans h2
      have hm_u := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hη_at hVr_at hVr_at
      have hnull_ev : (fun u => g.form (η_r u) (V_r u) (V_r u)) =ᶠ[𝓝 ε] fun _ => (0 : ℝ) := by
        have hmem : {u : ℝ | (r, u) ∈ U_var} ∈ 𝓝 ε :=
          (hvar.1.preimage (continuous_const.prodMk continuous_id)).mem_nhds hr_U
        filter_upwards [hmem] with u hu
        have hpt := MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat
          (geodesicTimeDomain_open D hs (β u)) (geodesicTimeDomain_interval D hs (β u))
          (maximalGeodesic_spec D hs (β u)).1.1 (geodesicTimeDomain_zero D hs (β u)) hu.2
          (curveVelocity (I := I₄) (maximalGeodesic D hs (β u)) 0)
          (curveVelocity (I := I₄) (maximalGeodesic D hs (β u)) 0)
        have hpar : MGHD.IsParallelOn D (maximalGeodesic D hs (β u))
            (curveVelocity (I := I₄) (maximalGeodesic D hs (β u)))
            (geodesicTimeDomain D hs (β u)) :=
          ⟨fun q hq => by
             apply ContMDiffAt.contMDiffWithinAt
             unfold Jacobi.fieldLift
             have h := tangentLift_smoothAt
               ((maximalGeodesic_spec D hs (β u)).1.1.contMDiffAt
                 ((geodesicTimeDomain_open D hs (β u)).mem_nhds hq))
             rw [modelWithCornersSelf_prod] at h
             exact h,
           fun q hq => Jacobi.alongRate_geodesic_velocity_zero D
             (maximalGeodesic_spec D hs (β u)).1 (geodesicTimeDomain_open D hs (β u)) hq⟩
        have hvel_eq := MGHD.parallelTransport_eq_of_isParallelOn D hs
          (geodesicTimeDomain_open D hs (β u)) (geodesicTimeDomain_interval D hs (β u))
          (maximalGeodesic_spec D hs (β u)).1.1 hpar (geodesicTimeDomain_zero D hs (β u)) hu.2
        rw [hvel_eq] at hpt
        have h0_null : g.form (maximalGeodesic D hs (β u) 0)
            (curveVelocity (I := I₄) (maximalGeodesic D hs (β u)) 0)
            (curveVelocity (I := I₄) (maximalGeodesic D hs (β u)) 0) = 0 := by
          have hv0 := hα_vel0 u
          have hp0 := hα_0_slice u
          change g.form (α (0, u))
            (show TangentSpace I₄ (α (0, u)) from (curveVelocity (I := I₄) (fun s => α (s, u)) 0 : V₄))
            (show TangentSpace I₄ (α (0, u)) from (curveVelocity (I := I₄) (fun s => α (s, u)) 0 : V₄)) = 0
          revert hv0; rw [hp0]; intro hv0
          rw [hv0]
          exact (hν_nn (γ_S u) (hγS_maps u hu.1)).2.2.1
        exact hpt.trans h0_null
      have hd0 : HasDerivAt (fun u => g.form (η_r u) (V_r u) (V_r u)) 0 ε :=
        (hasDerivAt_const ε (0 : ℝ)).congr_of_eventuallyEq hnull_ev
      have hsum0 := hm_u.unique hd0
      rw [g.symmetric (η_r ε) (Jacobi.alongRate D η_r V_r ε) (V_r ε)] at hsum0
      have hpair0 : g.form (γ_ε r) (curveVelocity (I := I₄) γ_ε r)
          (Jacobi.alongRate D η_r V_r ε) = 0 := by
        change g.form (η_r ε) (V_r ε) (Jacobi.alongRate D η_r V_r ε) = 0
        linarith
      rwa [hpair0] at hm
    intro s hs_dom
    have hconst := hoJ_ε.is_const_of_deriv_eq_zero hord_ε.isPreconnected
      (fun r hr => (hφ_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hφ_deriv r hr).deriv) hs_dom h0_Jε
    change φ_ε s = 0
    rw [hconst]
    dsimp only [φ_ε, Y_ε, γ_ε]
    have hv1 := hα_vel0 ε
    have hp1 := hα_0_slice ε
    have heq_fn : (fun u => α (0, u)) = W.ι ∘ γ_S := funext hα_0_slice
    have hv2 : (curveVelocity (I := I₄) (fun u => α (0, u)) ε : V₄) =
        mfderiv I₂ I₄ W.ι (γ_S ε) (mfderiv 𝓘(ℝ, ℝ) I₂ γ_S ε (1 : ℝ)) := by
      rw [heq_fn]
      have hγS_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ_S ε := hγS_sm.contMDiffAt (isOpen_Ioo.mem_nhds hε)
      unfold curveVelocity
      exact mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
        (g := W.ι) (f := γ_S) ε
        ((W.smooth_ι (γ_S ε)).mdifferentiableAt (by simp))
        (hγS_at.mdifferentiableAt (by simp)) (1 : ℝ)
    change g.form (α (0, ε))
      (show TangentSpace I₄ (α (0, ε)) from (curveVelocity (I := I₄) (fun r => α (r, ε)) 0 : V₄))
      (show TangentSpace I₄ (α (0, ε)) from (curveVelocity (I := I₄) (fun u => α (0, u)) ε : V₄)) = 0
    revert hv1 hv2; rw [hp1]; intro hv1 hv2
    rw [hv1, hv2, g.symmetric]
    exact (hν_nn (γ_S ε) (hγS_maps ε hε)).2.2.2 _
  have horth_J : ∀ s ∈ geodesicTimeDomain D hs u₀,
      g.form (Jacobi.centerCurve α s) (J s) (curveVelocity (I := I₄) (Jacobi.centerCurve α) s) = 0 ∧
      g.form (Jacobi.centerCurve α s) (Jacobi.alongRate D (Jacobi.centerCurve α) J s)
        (curveVelocity (I := I₄) (Jacobi.centerCurve α) s) = 0 := by
    intro s hs_dom
    have hs_U : (s, (0 : ℝ)) ∈ U_var := by rw [← hcent.2] at hs_dom; exact hs_dom
    have hJ_sl := Jacobi.variationField_slice α s (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hs_U))
    have hg0 := hgauss 0 h0_Ioo s (by simpa [hβ_0] using hs_dom)
    have h1 : g.form (Jacobi.centerCurve α s) (J s)
        (curveVelocity (I := I₄) (Jacobi.centerCurve α) s) = 0 := by
      rw [g.symmetric]
      have heq_J : J s = curveVelocity (I := I₄) (fun u => α (s, u)) 0 := hJ_sl
      rw [heq_J]
      exact hg0
    refine ⟨h1, ?_⟩
    have hoJ : IsOpen (geodesicTimeDomain D hs u₀) := geodesicTimeDomain_open D hs u₀
    have hgeo_c : IsGeodesicOn D (Jacobi.centerCurve α) (geodesicTimeDomain D hs u₀) := by
      rw [← hcent.2]; exact hvar.2.2 0
    have hγ_at := hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_dom)
    have hJ_at := hjac.1.contMDiffAt (hoJ.mem_nhds hs_dom)
    have hA_at : Jacobi.SmoothAt (Jacobi.centerCurve α)
        (curveVelocity (I := I₄) (Jacobi.centerCurve α)) s := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := tangentLift_smoothAt hγ_at
      rw [modelWithCornersSelf_prod] at h
      exact h
    have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hγ_at hJ_at hA_at
    rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo_c hoJ hs_dom, map_zero, add_zero] at hm
    have hev0 : (fun r => g.form (Jacobi.centerCurve α r) (J r)
        (curveVelocity (I := I₄) (Jacobi.centerCurve α) r)) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [hoJ.mem_nhds hs_dom] with r hr
      have hr_U : (r, (0 : ℝ)) ∈ U_var := by rw [← hcent.2] at hr; exact hr
      have hJr := Jacobi.variationField_slice α r (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hr_U))
      rw [g.symmetric]
      have heq_Jr : J r = curveVelocity (I := I₄) (fun u => α (r, u)) 0 := hJr
      rw [heq_Jr]
      exact hgauss 0 h0_Ioo r (by simpa [hβ_0] using hr)
    exact hm.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev0)
  exact ⟨hβ_sm, hvar, hcent.1, hcent.2, hjac, hJ0, hDJ0, horth_J, hgauss⟩

/-- Along any affine geodesic whose initial velocity at `0 ∈ J` is nonzero and null, the velocity
remains nonzero and null throughout the connected open interval `J`. -/
lemma null_geodesic_velocity_nonzero_and_null
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hgeo : IsGeodesicOn D γ J) (h0 : (0 : ℝ) ∈ J)
    (hk0_ne : curveVelocity (I := I₄) γ 0 ≠ 0)
    (hk0_null : g.form (γ 0) (curveVelocity (I := I₄) γ 0) (curveVelocity (I := I₄) γ 0) = 0) :
    ∀ s ∈ J,
      curveVelocity (I := I₄) γ s ≠ 0 ∧
      g.form (γ s) (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) = 0 := by
  have hpar : MGHD.IsParallelOn D γ (curveVelocity (I := I₄) γ) J :=
    ⟨fun s hs_mem => by
       apply ContMDiffAt.contMDiffWithinAt
       unfold Jacobi.fieldLift
       have h := tangentLift_smoothAt (hgeo.1.contMDiffAt (oJ.mem_nhds hs_mem))
       rw [modelWithCornersSelf_prod] at h
       exact h,
     fun s hs_mem => Jacobi.alongRate_geodesic_velocity_zero D hgeo oJ hs_mem⟩
  intro s hs_mem
  have heq := MGHD.parallelTransport_eq_of_isParallelOn D hs oJ ordJ hgeo.1 hpar h0 hs_mem
  have hpt_met := MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat oJ ordJ hgeo.1
    h0 hs_mem (curveVelocity (I := I₄) γ 0) (curveVelocity (I := I₄) γ 0)
  rw [heq] at hpt_met
  refine ⟨?_, hpt_met.trans hk0_null⟩
  intro hzero
  let eqv := MGHD.parallelTransportEquiv D hs γ oJ ordJ hgeo.1 h0 hs_mem
  have hmap : eqv (curveVelocity (I := I₄) γ 0) = 0 := by
    change MGHD.parallelTransport D hs γ oJ ordJ hgeo.1 h0 (t₁ := s)
      (curveVelocity (I := I₄) γ 0) = 0
    rw [heq, hzero]
  exact hk0_ne ((LinearEquiv.map_eq_zero_iff eqv).mp hmap)

private lemma pos_of_null_perp_not_prop
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (p : M) {k X : TangentSpace I₄ p}
    (hk : k ≠ 0) (hkk : g.form p k k = 0)
    (hXk : g.form p X k = 0) (hnot : ∀ r : ℝ, X ≠ r • k) :
    0 < g.form p X X := by
  obtain ⟨b, a, ha, haxis, hgram⟩ := exists_aligned_null_basis4 g p hk hkk
  have hb22 : g.form p (b 2) (b 2) = 1 := by rw [hgram]; norm_num
  have hb33 : g.form p (b 3) (b 3) = 1 := by rw [hgram]; norm_num
  have hb23 : g.form p (b 2) (b 3) = 0 := by rw [hgram]; norm_num
  have hb2k : g.form p (b 2) k = 0 := by
    have z : g.form p (b 2) (b 0 + b 1) = 0 := by rw [map_add, hgram, hgram]; norm_num
    rw [haxis, map_smul, smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero ha)
  have hb3k : g.form p (b 3) k = 0 := by
    have z : g.form p (b 3) (b 0 + b 1) = 0 := by rw [map_add, hgram, hgram]; norm_num
    rw [haxis, map_smul, smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (inv_ne_zero ha)
  obtain ⟨r₀, hdecomp⟩ := null_perp_decomp g p hk hkk hb22 hb33 hb23 hb2k hb3k hXk
  let c₂ := g.form p (b 2) X
  let c₃ := g.form p (b 3) X
  have hdecomp' : X = c₂ • b 2 + c₃ • b 3 + r₀ • k := hdecomp
  have hkX : g.form p k X = 0 := (g.symmetric p k X).trans hXk
  have hsq : g.form p X X = c₂ ^ 2 + c₃ ^ 2 := by
    calc g.form p X X
        = g.form p (c₂ • b 2 + c₃ • b 3 + r₀ • k) X := by conv_lhs => arg 1; rw [hdecomp']
      _ = c₂ * g.form p (b 2) X + c₃ * g.form p (b 3) X + r₀ * g.form p k X := by
          rw [map_add, map_add, map_smul, map_smul, map_smul,
            add_apply, add_apply, smul_apply, smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
      _ = c₂ ^ 2 + c₃ ^ 2 := by
          change c₂ * c₂ + c₃ * c₃ + r₀ * g.form p k X = c₂ ^ 2 + c₃ ^ 2
          rw [hkX]; ring
  by_contra hnot_pos
  have hle : c₂ ^ 2 + c₃ ^ 2 ≤ 0 := by rw [← hsq]; exact not_lt.mp hnot_pos
  have hc₂ : c₂ = 0 := by nlinarith [sq_nonneg c₂, sq_nonneg c₃]
  have hc₃ : c₃ = 0 := by nlinarith [sq_nonneg c₂, sq_nonneg c₃]
  exact hnot r₀ (by rw [hdecomp', hc₂, hc₃, zero_smul, zero_smul, add_zero, zero_add])

/-- Sub-step A of focal exclusion: if a Jacobi field `J` along a null geodesic starts spacelike
(`g(J 0, J 0) > 0`), satisfies `g(D_s J s_foc, γ' s_foc) = 0`, and hits `J s_foc = μ • γ' s_foc`,
then `D_s J s_foc` is strictly spacelike (`g(D_s J s_foc, D_s J s_foc) > 0`). -/
private lemma no_tangential_covDeriv_at_focal
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {γ : ℝ → M} {J_dom : Set ℝ} (oJ : IsOpen J_dom) (ordJ : J_dom.OrdConnected)
    (hgeo : IsGeodesicOn D γ J_dom) (h0 : (0 : ℝ) ∈ J_dom)
    (hk0_ne : curveVelocity (I := I₄) γ 0 ≠ 0)
    (hk0_null : g.form (γ 0) (curveVelocity (I := I₄) γ 0) (curveVelocity (I := I₄) γ 0) = 0)
    {J : (s : ℝ) → TangentSpace I₄ (γ s)}
    (hjac : Jacobi.IsJacobiOn D hs ht γ J J_dom)
    (hJ0_pos : 0 < g.form (γ 0) (J 0) (J 0))
    {s_foc μ : ℝ} (hs_foc : s_foc ∈ J_dom)
    (hfoc : J s_foc = μ • curveVelocity (I := I₄) γ s_foc)
    (hDJ_orth : g.form (γ s_foc) (Jacobi.alongRate D γ J s_foc)
      (curveVelocity (I := I₄) γ s_foc) = 0) :
    0 < g.form (γ s_foc) (Jacobi.alongRate D γ J s_foc) (Jacobi.alongRate D γ J s_foc) := by
  obtain ⟨hk_ne, hk_null⟩ :=
    null_geodesic_velocity_nonzero_and_null g D hcompat hs oJ ordJ hgeo h0 hk0_ne hk0_null
      s_foc hs_foc
  have hnot_prop : ∀ r_lin : ℝ,
      Jacobi.alongRate D γ J s_foc ≠ r_lin • curveVelocity (I := I₄) γ s_foc := by
    intro r_lin hprop
    obtain ⟨hW_jac, hW_rate⟩ := tangential_affine_isJacobi D hs ht oJ hgeo μ r_lin s_foc
    have hinit_eq : J s_foc = (μ + r_lin * (s_foc - s_foc)) • curveVelocity (I := I₄) γ s_foc ∧
        Jacobi.alongRate D γ J s_foc =
          Jacobi.alongRate D γ (fun s => (μ + r_lin * (s - s_foc)) • curveVelocity (I := I₄) γ s) s_foc := by
      refine ⟨?_, ?_⟩
      · rw [sub_self, mul_zero, add_zero]; exact hfoc
      · rw [hW_rate s_foc hs_foc]; exact hprop
    have huniq := Jacobi.jacobi_unique D hs ht oJ ordJ hgeo hjac hW_jac hs_foc hinit_eq 0 h0
    have hJ0_null : g.form (γ 0) (J 0) (J 0) = 0 := by
      rw [huniq.1]
      simp only [map_smul, smul_apply, smul_eq_mul, hk0_null, mul_zero]
    linarith [hJ0_pos, hJ0_null]
  exact pos_of_null_perp_not_prop g (γ s_foc) hk_ne hk_null hDJ_orth hnot_prop

/-- Sub-step B of focal exclusion: shifting the affine parameter by `α̃(s, ε) := α(s - μ * ε, ε)`
turns a codimension-`2` focal point `J(s_foc) = μ • γ'(s_foc)` into an exact vanishing point
`J̃(s_foc) = 0` while preserving `g(∂_s α̃, ∂_ε α̃) ≡ 0` and `α̃(s, ε) ∈ J^+(S)` near `(s_foc, 0)`. -/
private lemma shifted_variation_second_order
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {U_S : Set S} {ν : (x : S) → TangentSpace I₄ (W.ι x)}
    (hν_nn : ∀ x ∈ U_S, IsFutureNullNormal g T W.ι x (ν x))
    {γ_S : ℝ → S} {δ_ε : ℝ}
    (hγS_maps : ∀ ε ∈ Ioo (-δ_ε) δ_ε, γ_S ε ∈ U_S)
    {β : ℝ → TangentBundle I₄ M} (hβ_def : β = fun ε => TotalSpace.mk' V₄ (W.ι (γ_S ε)) (ν (γ_S ε)))
    (hvar : Jacobi.IsVariation D (Jacobi.phaseVariation D hs β)
      (Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε)))
    (hgauss : ∀ ε ∈ Ioo (-δ_ε) δ_ε, ∀ s ∈ geodesicTimeDomain D hs (β ε),
      g.form (Jacobi.phaseVariation D hs β (s, ε))
        (curveVelocity (I := I₄) (fun r => Jacobi.phaseVariation D hs β (r, ε)) s)
        (curveVelocity (I := I₄) (fun r => Jacobi.phaseVariation D hs β (s, r)) ε) = 0)
    (μ : ℝ) :
    let α := Jacobi.phaseVariation D hs β
    let U_var := Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε)
    let φ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 - μ * z.2, z.2)
    let U_sh : Set (ℝ × ℝ) := φ ⁻¹' U_var
    let α_sh : ℝ × ℝ → M := α ∘ φ
    let γ_c := Jacobi.centerCurve α
    let J := Jacobi.variationField α
    let J_sh : (s : ℝ) → TangentSpace I₄ (γ_c s) :=
      fun s => curveVelocity (I := I₄) (fun ε => α_sh (s, ε)) 0
    IsOpen U_sh ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α_sh U_sh ∧
    (∀ s : ℝ, α_sh (s, 0) = γ_c s) ∧
    (∀ z ∈ U_sh, 0 < z.1 - μ * z.2 → α_sh z ∈ T.causalFuture (Set.range W.ι)) ∧
    (∀ s : ℝ, (s, (0 : ℝ)) ∈ U_var →
      J_sh s = J s - μ • curveVelocity (I := I₄) γ_c s) ∧
    (∀ z ∈ U_sh,
      g.form (α_sh z) (curveVelocity (I := I₄) (fun r => α_sh (r, z.2)) z.1)
        (curveVelocity (I := I₄) (fun u => α_sh (z.1, u)) z.2) = 0) ∧
    (∀ s : ℝ, (s, (0 : ℝ)) ∈ U_var →
      g.form (γ_c s) (curveVelocity (I := I₄) γ_c s)
        (Jacobi.alongRate D (fun u => α_sh (s, u))
          (curveVelocity (I := I₄) (fun u => α_sh (s, u))) 0) =
      -g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s)) := by
  intro α U_var φ U_sh α_sh γ_c J J_sh
  have hφ_sm : ContDiff ℝ ∞ φ :=
    (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).prodMk contDiff_snd
  have hU_sh_open : IsOpen U_sh := hvar.1.preimage hφ_sm.continuous
  have hα_sh_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α_sh U_sh :=
    hvar.2.1.comp hφ_sm.contMDiff.contMDiffOn (fun _ hz => hz)
  have hα_sh_0 : ∀ s : ℝ, α_sh (s, 0) = γ_c s := fun s => by
    change α (s - μ * 0, 0) = α (s, 0)
    rw [mul_zero, sub_zero]
  have hfut : ∀ z ∈ U_sh, 0 < z.1 - μ * z.2 → α_sh z ∈ T.causalFuture (Set.range W.ι) := by
    intro z hz hpos
    have hε : z.2 ∈ Ioo (-δ_ε) δ_ε := hz.1
    have hs_dom : z.1 - μ * z.2 ∈ geodesicTimeDomain D hs (β z.2) := hz.2
    have hnn := hν_nn (γ_S z.2) (hγS_maps z.2 hε)
    have hp0 : maximalGeodesic D hs (β z.2) 0 = W.ι (γ_S z.2) := by
      change ((maximalGeodesicFlow D hs).flow 0 (β z.2)).1 = W.ι (γ_S z.2)
      rw [(maximalGeodesicFlow D hs).initial, hβ_def]
    have hβ_eq : β z.2 = TotalSpace.mk' V₄ (W.ι (γ_S z.2)) (ν (γ_S z.2)) := by rw [hβ_def]
    rw [hβ_eq] at hs_dom hp0
    obtain ⟨c, _, _, _, hc_fc, _, _⟩ :=
      maximalGeodesic_future_null_piece T D hcompat hs hnn.1 hnn.2.1 hnn.2.2.1
        (le_refl 0) hpos hs_dom hp0 (show maximalGeodesic D hs (TotalSpace.mk' V₄ (W.ι (γ_S z.2)) (ν (γ_S z.2))) (z.1 - μ * z.2) = α_sh z by
          change maximalGeodesic D hs _ (z.1 - μ * z.2) = maximalGeodesic D hs (β z.2) (z.1 - μ * z.2)
          rw [hβ_eq])
    exact ⟨W.ι (γ_S z.2), ⟨γ_S z.2, rfl⟩, Relation.ReflTransGen.single ⟨c, hc_fc⟩⟩
  have hvel_s : ∀ z ∈ U_sh,
      (curveVelocity (I := I₄) (fun r => α_sh (r, z.2)) z.1 : V₄) =
        (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2) : V₄) := by
    intro z hz
    have ho_sl : IsOpen {r' : ℝ | (r', z.2) ∈ U_var} :=
      hvar.1.preimage (continuous_id.prodMk continuous_const)
    have hsm_sl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun r' => α (r', z.2)) ((1 : ℝ) * z.1 + (-μ * z.2)) := by
      have harg : (1 : ℝ) * z.1 + (-μ * z.2) = z.1 - μ * z.2 := by ring
      rw [harg]
      exact (hvar.2.2 z.2).1.contMDiffAt (ho_sl.mem_nhds hz)
    have hc := curveVelocity_affine_comp (E := V₄) (γ := fun r' => α (r', z.2))
      (a := 1) (b := -μ * z.2) (t := z.1) (hsm_sl.mdifferentiableAt (by simp))
    have hfn_eq : ((fun r' => α (r', z.2)) ∘ fun r => (1 : ℝ) * r + (-μ * z.2)) =
        fun r => α_sh (r, z.2) := by
      funext r; change α (1 * r + (-μ * z.2), z.2) = α (r - μ * z.2, z.2); ring_nf
    rw [hfn_eq, one_smul] at hc
    have harg : (1 : ℝ) * z.1 + (-μ * z.2) = z.1 - μ * z.2 := by ring
    exact hc.trans (congrArg (fun q => (curveVelocity (I := I₄) (fun r' => α (r', z.2)) q : V₄)) harg)
  have hvel_u : ∀ z ∈ U_sh,
      (curveVelocity (I := I₄) (fun u => α_sh (z.1, u)) z.2 : V₄) =
        (-μ) • (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2) : V₄) +
          (curveVelocity (I := I₄) (fun u' => α (z.1 - μ * z.2, u')) z.2 : V₄) := by
    intro z hz
    let q : ℝ × ℝ := φ z
    have hq_U : q ∈ U_var := hz
    have hα_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α q := hvar.2.1.contMDiffAt (hvar.1.mem_nhds hq_U)
    let c_in : ℝ → ℝ × ℝ := fun u => (z.1 - μ * u, u)
    have hcin_d : HasDerivAt c_in (-μ, (1 : ℝ)) z.2 := by
      have h1 : HasDerivAt (fun u : ℝ => z.1 - μ * u) (0 - μ * 1) z.2 :=
        (hasDerivAt_const z.2 z.1).sub ((hasDerivAt_id z.2).const_mul μ)
      rw [mul_one, zero_sub] at h1
      exact h1.prodMk (hasDerivAt_id z.2)
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I₄)
      (g := α) (f := c_in) z.2
      (hα_at.mdifferentiableAt (by simp))
      (hcin_d.differentiableAt.mdifferentiableAt) (1 : ℝ)
    have hd_cin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) c_in z.2 (1 : ℝ) = (-μ, (1 : ℝ)) := by
      rw [mfderiv_eq_fderiv]; exact hcin_d.deriv
    have hvec_split : ((-μ : ℝ), (1 : ℝ)) = (-μ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have h10 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I₄ α q ((1 : ℝ), (0 : ℝ)) : V₄) =
        (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2) : V₄) := by
      have hl1 : HasDerivAt (fun r' : ℝ => (r', z.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 z.2)
      have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I₄)
        (g := α) (f := fun r' : ℝ => (r', z.2)) q.1
        (hα_at.mdifferentiableAt (by simp))
        (hl1.differentiableAt.mdifferentiableAt) (1 : ℝ)
      have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r' : ℝ => (r', z.2)) q.1 (1 : ℝ) =
          ((1 : ℝ), (0 : ℝ)) := by rw [mfderiv_eq_fderiv]; exact hl1.deriv
      rw [hd1] at hc1
      exact hc1.symm
    have h01 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I₄ α q ((0 : ℝ), (1 : ℝ)) : V₄) =
        (curveVelocity (I := I₄) (fun u' => α (z.1 - μ * z.2, u')) z.2 : V₄) := by
      have hl2 : HasDerivAt (fun u' : ℝ => (q.1, u')) ((0 : ℝ), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 q.1).prodMk (hasDerivAt_id z.2)
      have hc2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I₄)
        (g := α) (f := fun u' : ℝ => (q.1, u')) z.2
        (hα_at.mdifferentiableAt (by simp))
        (hl2.differentiableAt.mdifferentiableAt) (1 : ℝ)
      have hd2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u' : ℝ => (q.1, u')) z.2 (1 : ℝ) =
          ((0 : ℝ), (1 : ℝ)) := by rw [mfderiv_eq_fderiv]; exact hl2.deriv
      rw [hd2] at hc2
      exact hc2.symm
    change (mfderiv 𝓘(ℝ, ℝ) I₄ (α ∘ c_in) z.2 (1 : ℝ) : V₄) =
      (-μ) • (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2) : V₄) +
        (curveVelocity (I := I₄) (fun u' => α (z.1 - μ * z.2, u')) z.2 : V₄)
    rw [hcomp, hd_cin, hvec_split, map_add, map_smul, h10, h01]
  have hJ_sh_eq : ∀ s : ℝ, (s, (0 : ℝ)) ∈ U_var →
      J_sh s = J s - μ • curveVelocity (I := I₄) γ_c s := by
    intro s hs_U
    have hs_sh : (s, (0 : ℝ)) ∈ U_sh := by
      change (s - μ * 0, (0 : ℝ)) ∈ U_var
      simpa using hs_U
    have hv := hvel_u (s, 0) hs_sh
    dsimp only at hv
    have hs0 : s - μ * (0 : ℝ) = s := by ring
    have hsl := Jacobi.variationField_slice α s (hvar.2.1.contMDiffAt (hvar.1.mem_nhds hs_U))
    change (J_sh s : V₄) = (J s : V₄) - μ • (curveVelocity (I := I₄) γ_c s : V₄)
    dsimp only [J_sh]
    rw [hv, hs0, ← hsl]
    change (-μ) • (curveVelocity (I := I₄) γ_c s : V₄) + (J s : V₄) = _
    rw [neg_smul, sub_eq_add_neg, add_comm]
  have hgauss_sh : ∀ z ∈ U_sh,
      g.form (α_sh z) (curveVelocity (I := I₄) (fun r => α_sh (r, z.2)) z.1)
        (curveVelocity (I := I₄) (fun u => α_sh (z.1, u)) z.2) = 0 := by
    intro z hz
    have hvs := hvel_s z hz
    have hvu := hvel_u z hz
    let s' := z.1 - μ * z.2
    have hnull_s' : g.form (α (s', z.2))
        (curveVelocity (I := I₄) (fun r' => α (r', z.2)) s')
        (curveVelocity (I := I₄) (fun r' => α (r', z.2)) s') = 0 := by
      have hnn := hν_nn (γ_S z.2) (hγS_maps z.2 hz.1)
      have h0_null : g.form (maximalGeodesic D hs (β z.2) 0)
          (curveVelocity (I := I₄) (maximalGeodesic D hs (β z.2)) 0)
          (curveVelocity (I := I₄) (maximalGeodesic D hs (β z.2)) 0) = 0 := by
        have hv0 : (curveVelocity (I := I₄) (maximalGeodesic D hs (β z.2)) 0 : V₄) =
            ν (γ_S z.2) := by
          have hi := congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄))
            (maximalGeodesic_initial D hs (β z.2))
          have hβ_snd : ((β z.2).2 : V₄) = ν (γ_S z.2) := by rw [hβ_def]
          exact hi.trans hβ_snd
        have hp0 : maximalGeodesic D hs (β z.2) 0 = W.ι (γ_S z.2) := by
          change ((maximalGeodesicFlow D hs).flow 0 (β z.2)).1 = W.ι (γ_S z.2)
          rw [(maximalGeodesicFlow D hs).initial, hβ_def]
        revert hv0; rw [hp0]; intro hv0
        change g.form (W.ι (γ_S z.2))
          (show TangentSpace I₄ (W.ι (γ_S z.2)) from (curveVelocity (I := I₄) (maximalGeodesic D hs (β z.2)) 0 : V₄))
          (show TangentSpace I₄ (W.ι (γ_S z.2)) from (curveVelocity (I := I₄) (maximalGeodesic D hs (β z.2)) 0 : V₄)) = 0
        rw [hv0]; exact hnn.2.2.1
      exact (null_geodesic_velocity_nonzero_and_null g D hcompat hs
        (geodesicTimeDomain_open D hs (β z.2))
        (geodesicTimeDomain_interval D hs (β z.2))
        (maximalGeodesic_spec D hs (β z.2)).1
        (geodesicTimeDomain_zero D hs (β z.2))
        (by
          intro h0
          have hi := congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄))
            (maximalGeodesic_initial D hs (β z.2))
          have hβ_snd : ((β z.2).2 : V₄) = ν (γ_S z.2) := by rw [hβ_def]
          exact hnn.1 (((congrArg (fun v => (v : V₄)) h0).symm.trans (hi.trans hβ_snd)).symm))
        h0_null s' hz.2).2
    have hg_z := hgauss z.2 hz.1 s' hz.2
    change g.form (α (z.1 - μ * z.2, z.2))
      (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2))
      (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2)) = 0 at hnull_s'
    change g.form (α (z.1 - μ * z.2, z.2))
      (curveVelocity (I := I₄) (fun r' => α (r', z.2)) (z.1 - μ * z.2))
      (curveVelocity (I := I₄) (fun u' => α (z.1 - μ * z.2, u')) z.2) = 0 at hg_z
    change g.form (α (z.1 - μ * z.2, z.2))
      (show TangentSpace I₄ (α (z.1 - μ * z.2, z.2)) from (curveVelocity (I := I₄) (fun r => α_sh (r, z.2)) z.1 : V₄))
      (show TangentSpace I₄ (α (z.1 - μ * z.2, z.2)) from (curveVelocity (I := I₄) (fun u => α_sh (z.1, u)) z.2 : V₄)) = 0
    rw [hvs, hvu, map_add, map_smul, smul_eq_mul, hnull_s', hg_z, mul_zero, add_zero]
  have h2nd_pair : ∀ s : ℝ, (s, (0 : ℝ)) ∈ U_var →
      g.form (γ_c s) (curveVelocity (I := I₄) γ_c s)
        (Jacobi.alongRate D (fun u => α_sh (s, u))
          (curveVelocity (I := I₄) (fun u => α_sh (s, u))) 0) =
      -g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s) := by
    intro s hs_U
    have hs_sh : (s, (0 : ℝ)) ∈ U_sh := by
      change (s - μ * 0, (0 : ℝ)) ∈ U_var; simpa using hs_U
    let η_s : ℝ → M := fun u => α_sh (s, u)
    let K_s : (u : ℝ) → TangentSpace I₄ (η_s u) :=
      fun u => curveVelocity (I := I₄) (fun r => α_sh (r, u)) s
    let V_s : (u : ℝ) → TangentSpace I₄ (η_s u) :=
      curveVelocity (I := I₄) η_s
    have hη_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η_s 0 :=
      (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hs_sh)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hVs_at : Jacobi.SmoothAt η_s V_s 0 := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift V_s
      have h := tangentLift_smoothAt hη_at
      rw [modelWithCornersSelf_prod] at h
      exact h
    have hKs_at : Jacobi.SmoothAt η_s K_s 0 := by
      let c := chartAt V₄ (η_s 0)
      have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
      have hp : η_s 0 ∈ c.source := mem_chart_source V₄ _
      apply Jacobi.smoothAt_of_chartField hη_at
      let F_c : ℝ × ℝ → V₄ := fun z => c (α_sh z)
      let O_c : Set (ℝ × ℝ) := U_sh ∩ α_sh ⁻¹' c.source
      have hO_c : IsOpen O_c := hα_sh_sm.continuousOn.isOpen_inter_preimage hU_sh_open c.open_source
      have hF_sm : ContDiffOn ℝ ∞ F_c O_c := fun z hz =>
        ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
          (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
      have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F_c z) (s, 0) :=
        (hF_sm.contDiffAt (hO_c.mem_nhds ⟨hs_sh, hp⟩)).fderiv_right (by simp)
      have hcd : ContDiffAt ℝ ∞ (fun u => fderiv ℝ F_c (s, u) ((1 : ℝ), (0 : ℝ))) 0 :=
        (hF_d1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
      apply hcd.congr_of_eventuallyEq
      have hmem : {u : ℝ | (s, u) ∈ O_c} ∈ 𝓝 (0 : ℝ) :=
        (hO_c.preimage (continuous_const.prodMk continuous_id)).mem_nhds ⟨hs_sh, hp⟩
      filter_upwards [hmem] with u hu_O
      have hα_z := hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hu_O.1)
      have hc_z := contMDiffAt_of_mem_maximalAtlas hc hu_O.2
      have hline : HasDerivAt (fun r : ℝ => (r, u)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
      have hα_sl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun r => α_sh (r, u)) s :=
        ContMDiffAt.comp (f := fun r : ℝ => (r, u)) s hα_z
          ((contDiffAt_id (x := s)).prodMk contDiffAt_const).contMDiffAt
      have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
        (g := (c : M → V₄)) (f := fun r => α_sh (r, u)) s
        (hc_z.mdifferentiableAt (by simp)) (hα_sl.mdifferentiableAt (by simp)) (1 : ℝ)
      have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun r => α_sh (r, u)) s (1 : ℝ) =
          fderiv ℝ F_c (s, u) ((1 : ℝ), (0 : ℝ)) := by
        rw [mfderiv_eq_fderiv]
        exact (((hF_sm.contDiffAt (hO_c.mem_nhds hu_O)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline).deriv
      exact h1.symm.trans h2
    have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hη_at hKs_at hVs_at
    have hev0 : (fun u => g.form (η_s u) (K_s u) (V_s u)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hmem : {u : ℝ | (s, u) ∈ U_sh} ∈ 𝓝 (0 : ℝ) :=
        (hU_sh_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hs_sh
      filter_upwards [hmem] with u hu
      exact hgauss_sh (s, u) hu
    have hsum0 := hm.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
    have hcomm := alongRate_comm_of_torsion_free D ht hU_sh_open hs_sh hα_sh_sm
    have hγc_eq : (fun r => α_sh (r, 0)) = γ_c := funext hα_sh_0
    have hKs0 : (K_s 0 : V₄) = curveVelocity (I := I₄) γ_c s :=
      congrArg (fun fn : ℝ → M => (curveVelocity (I := I₄) fn s : V₄)) hγc_eq
    have hDKs0 : (Jacobi.alongRate D η_s K_s 0 : V₄) = Jacobi.alongRate D γ_c J_sh s := by
      have hc1 : (Jacobi.alongRate D η_s K_s 0 : V₄) =
          (Jacobi.alongRate D (fun r => α_sh (r, 0))
            (fun r => curveVelocity (I := I₄) (fun u => α_sh (r, u)) 0) s : V₄) :=
        congrArg (fun v => (v : V₄)) hcomm.symm
      have hc2 := Jacobi.alongRate_congr_germ (t := s) D (Filter.EventuallyEq.of_eq hγc_eq)
        (Filter.Eventually.of_forall fun r => (rfl : (curveVelocity (I := I₄) (fun u => α_sh (r, u)) 0 : V₄) = J_sh r))
      exact hc1.trans hc2
    have hη0 : η_s 0 = γ_c s := hα_sh_0 s
    have hVs0 : (V_s 0 : V₄) = J_sh s := rfl
    have hrew : g.form (η_s 0) (Jacobi.alongRate D η_s K_s 0) (V_s 0) +
        g.form (η_s 0) (K_s 0) (Jacobi.alongRate D η_s V_s 0) =
      g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s) +
        g.form (γ_c s) (curveVelocity (I := I₄) γ_c s)
          (Jacobi.alongRate D η_s V_s 0) := by
      change g.form (η_s 0) (show TangentSpace I₄ (η_s 0) from (Jacobi.alongRate D η_s K_s 0 : V₄))
          (show TangentSpace I₄ (η_s 0) from (V_s 0 : V₄)) +
        g.form (η_s 0) (show TangentSpace I₄ (η_s 0) from (K_s 0 : V₄))
          (show TangentSpace I₄ (η_s 0) from (Jacobi.alongRate D η_s V_s 0 : V₄)) = _
      rw [hDKs0, hVs0, hKs0]
      revert hη0
      generalize η_s 0 = p_pt
      intro hη0; subst hη0; rfl
    rw [hrew] at hsum0
    linarith
  exact ⟨hU_sh_open, hα_sh_sm, hα_sh_0, hfut, hJ_sh_eq, hgauss_sh, h2nd_pair⟩

/-- Sub-step C of focal exclusion: around an interior parameter `0 < s_foc < s₀` of a future-null
geodesic `γ_c = maximalGeodesic D hs u₀` with `γ_c s₀ ∉ T.chronologicalFuture S_set`, construct a
reverse Whitehead normal chart `N_plus` centered at `q_plus = γ_c (s_foc + τ) ∉ I^+(S_set)` (`τ > 0`)
and its smooth radial vector field `X_rad`. -/
private lemma whitehead_radial_field_along_null_ray
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S_set : Set M} {p₀ : M} {ν₀ : TangentSpace I₄ p₀}
    (hν_ne : ν₀ ≠ 0) (hν_fc : g.FutureCausalAt (T.field p₀) ν₀) (hν_null : g.form p₀ ν₀ ν₀ = 0)
    {s_foc s₀ : ℝ} (hs_foc_pos : 0 < s_foc) (hs_foc_lt : s_foc < s₀)
    (hs₀_dom : s₀ ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ p₀ ν₀))
    (hq₀_not_chron :
      maximalGeodesic D hs (TotalSpace.mk' V₄ p₀ ν₀) s₀ ∉ T.chronologicalFuture S_set) :
    let u₀ : TangentBundle I₄ M := TotalSpace.mk' V₄ p₀ ν₀
    let γ_c := maximalGeodesic D hs u₀
    ∃ (τ : ℝ), 0 < τ ∧
      (∀ s ∈ Icc (s_foc - τ) (s_foc + τ), s ∈ geodesicTimeDomain D hs u₀) ∧
      ∃ (q_plus : M) (N_plus : NormalChartAt g q_plus),
        q_plus = γ_c (s_foc + τ) ∧
        q_plus ∉ T.chronologicalFuture S_set ∧
        (∀ s ∈ Icc (s_foc - τ) (s_foc + τ), γ_c s ∈ N_plus.exp.target) ∧
        (∀ s ∈ Ioo (s_foc - τ) (s_foc + τ),
          N_plus.exp.symm (γ_c s) =
            (s - (s_foc + τ)) • (curveVelocity (I := I₄) γ_c (s_foc + τ) : V₄)) ∧
        g.form q_plus (curveVelocity (I := I₄) γ_c (s_foc + τ))
          (curveVelocity (I := I₄) γ_c (s_foc + τ)) = 0 ∧
        g.form q_plus (T.field q_plus) (curveVelocity (I := I₄) γ_c (s_foc + τ)) < 0 ∧
        ContMDiffOn I₄ (𝓘(ℝ, V₄)).tangent ∞
          (fun q => TotalSpace.mk' V₄ q
            (AtlasChart.field N_plus.exp.symm (N_plus.exp.symm q) q)) N_plus.exp.target ∧
        (∀ s ∈ Ioo (s_foc - τ) (s_foc + τ),
          AtlasChart.field N_plus.exp.symm (N_plus.exp.symm (γ_c s)) (γ_c s) =
            (s - (s_foc + τ)) • curveVelocity (I := I₄) γ_c s) := by
  intro u₀ γ_c
  let J_dom : Set ℝ := geodesicTimeDomain D hs u₀
  have hoJ : IsOpen J_dom := geodesicTimeDomain_open D hs u₀
  have hordJ : J_dom.OrdConnected := geodesicTimeDomain_interval D hs u₀
  have h0_dom : (0 : ℝ) ∈ J_dom := geodesicTimeDomain_zero D hs u₀
  have hs_foc_dom : s_foc ∈ J_dom :=
    hordJ.out h0_dom hs₀_dom ⟨hs_foc_pos.le, hs_foc_lt.le⟩
  have hgeo_c : IsGeodesicOn D γ_c J_dom := (maximalGeodesic_spec D hs u₀).1
  have hp_c0 : γ_c 0 = p₀ := by
    change ((maximalGeodesicFlow D hs).flow 0 u₀).1 = p₀
    rw [(maximalGeodesicFlow D hs).initial]
  have hk_c0 : (curveVelocity (I := I₄) γ_c 0 : V₄) = ν₀ :=
    congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄)) (maximalGeodesic_initial D hs u₀)
  have hk0_ne : curveVelocity (I := I₄) γ_c 0 ≠ 0 := by
    intro h0
    exact hν_ne ((congrArg (fun v => (v : V₄)) h0).symm.trans hk_c0).symm
  have hk0_null : g.form (γ_c 0) (curveVelocity (I := I₄) γ_c 0)
      (curveVelocity (I := I₄) γ_c 0) = 0 := by
    have hk := hk_c0; revert hk
    change ∀ (_ : (curveVelocity (I := I₄) γ_c 0 : V₄) = ν₀),
      g.form (γ_c 0)
        (show TangentSpace I₄ (γ_c 0) from (curveVelocity (I := I₄) γ_c 0 : V₄))
        (show TangentSpace I₄ (γ_c 0) from (curveVelocity (I := I₄) γ_c 0 : V₄)) = 0
    rw [hp_c0]; intro hk; rw [hk]; exact hν_null
  obtain ⟨chart_W, δ_W, atlas_W, _, _, sub_W, _, hp_foc_W, _, ⟨F_W⟩⟩ :=
    whitehead_convex_normal_neighborhood D hs (γ_c s_foc) isOpen_univ (mem_univ _)
  let R_W : ConvexNormalRegion D :=
    ⟨chart_W, Metric.ball (chart_W (γ_c s_foc)) δ_W, atlas_W, Metric.isOpen_ball, sub_W, F_W⟩
  have hγ_R_nhds : J_dom ∩ γ_c ⁻¹' R_W.region ∈ 𝓝 s_foc :=
    Filter.inter_mem (hoJ.mem_nhds hs_foc_dom)
      ((hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_foc_dom)).continuousAt.preimage_mem_nhds
        (R_W.isOpen_region.mem_nhds hp_foc_W))
  obtain ⟨r_s, hr_s_pos, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hγ_R_nhds
  rw [Real.ball_eq_Ioo] at hr_s_sub
  let τ : ℝ := min (r_s / 2) (min (s_foc / 2) (s₀ - s_foc))
  have hτ_pos : 0 < τ :=
    lt_min (half_pos hr_s_pos) (lt_min (half_pos hs_foc_pos) (sub_pos.mpr hs_foc_lt))
  let s_plus : ℝ := s_foc + τ
  have hs_plus_le : s_plus ≤ s₀ := by
    have : τ ≤ s₀ - s_foc := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [s_plus]; linarith
  have hIcc_R : ∀ s ∈ Icc (s_foc - τ) s_plus, s ∈ J_dom ∧ γ_c s ∈ R_W.region := by
    intro s hs_m
    have hτ_lt : τ < r_s := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_s_pos)
    exact hr_s_sub ⟨by linarith [hs_m.1], by dsimp [s_plus] at hs_m; linarith [hs_m.2]⟩
  let q_plus : M := γ_c s_plus
  have hq_plus_R : q_plus ∈ R_W.region := (hIcc_R s_plus ⟨by dsimp [s_plus]; linarith, le_rfl⟩).2
  have hq_plus_not_chron : q_plus ∉ T.chronologicalFuture S_set := by
    rcases eq_or_lt_of_le hs_plus_le with heq | hlt
    · dsimp [q_plus, γ_c]; rw [heq]; exact hq₀_not_chron
    · rintro ⟨p_S, hp_S, hchr⟩
      obtain ⟨c_tail, _, _, _, hc_fc, _, _⟩ :=
        maximalGeodesic_future_null_piece T D hcompat hs hν_ne hν_fc hν_null
          (by dsimp [s_plus]; linarith : (0 : ℝ) ≤ s_plus) hlt hs₀_dom
          (rfl : maximalGeodesic D hs u₀ s_plus = _) (rfl : maximalGeodesic D hs u₀ s₀ = _)
      exact hq₀_not_chron ⟨p_S, hp_S, hchr.trans_causal (Relation.ReflTransGen.single ⟨c_tail, hc_fc⟩)⟩
  obtain ⟨N_plus_sub, hD_Np, hT_Np, _⟩ := R_W.normalChart_vector hcompat ht ⟨q_plus, hq_plus_R⟩
  let N_plus : NormalChartAt g q_plus := N_plus_sub
  have hs_plus_dom : s_plus ∈ J_dom := (hIcc_R s_plus ⟨by dsimp [s_plus]; linarith, le_rfl⟩).1
  let k_plus : TangentSpace I₄ q_plus := curveVelocity (I := I₄) γ_c s_plus
  have hsymm_γ : ∀ s ∈ Ioo (s_foc - τ) s_plus,
      N_plus.exp.symm (γ_c s) = (s - s_plus) • (k_plus : V₄) := by
    intro s hs_m
    have hs_R : γ_c s ∈ R_W.region := (hIcc_R s ⟨hs_m.1.le, hs_m.2.le⟩).2
    have hs_tgt : γ_c s ∈ N_plus.exp.target := hT_Np.symm ▸ hs_R
    let w_s : V₄ := N_plus.exp.symm (γ_c s)
    have hws_src : w_s ∈ N_plus.exp.source := N_plus.exp.map_target hs_tgt
    have hws_exp : N_plus.exp w_s = γ_c s := N_plus.exp.right_inv hs_tgt
    obtain ⟨a_r, b_r, ha_r, hb_r, γ_r, hgeo_r, hγr_0, hγr_vel0, hγr_1, hγr_rad⟩ :=
      N_plus.radial_geodesic w_s hws_src
    change N_plus_sub.connection = D at hD_Np
    rw [hD_Np] at hgeo_r
    let Δs : ℝ := s_plus - s
    have hΔs_pos : 0 < Δs := sub_pos.mpr hs_m.2
    let δ_g : ℝ := min (r_s - τ) Δs
    have hδ_g_pos : 0 < δ_g := by
      apply lt_min _ hΔs_pos
      have : τ < r_s := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_s_pos)
      linarith
    let η_g : ℝ → M := γ_c ∘ fun u => (-Δs) * u + s_plus
    let a_η : ℝ := -δ_g / Δs
    let b_η : ℝ := 1 + δ_g / Δs
    have ha_η : a_η < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hδ_g_pos) hΔs_pos
    have hb_η : 1 < b_η := lt_add_of_pos_right 1 (div_pos hδ_g_pos hΔs_pos)
    have hgeo_η : IsGeodesicOn D η_g (Ioo a_η b_η) := by
      apply hgeo_c.affine_comp hoJ isOpen_Ioo (-Δs) s_plus
      intro u hu_m
      have h1 : -δ_g < Δs * u := by
        have := (div_lt_iff₀ hΔs_pos).mp hu_m.1; linarith
      have h2 : Δs * u < Δs + δ_g := by
        have hlt : u < (Δs + δ_g) / Δs := by
          convert hu_m.2 using 1; dsimp [b_η]; field_simp
        have := (lt_div_iff₀ hΔs_pos).mp hlt; linarith
      have hδ_le1 : δ_g ≤ r_s - τ := min_le_left _ _
      exact (hr_s_sub ⟨by dsimp [s_plus, Δs] at *; linarith [hs_m.1],
        by dsimp [s_plus, Δs] at *; linarith [hs_m.2]⟩).1
    have hseg := R_W.family.segment (R_W.chart q_plus) (R_W.coordinates_mem hq_plus_R)
      (R_W.chart (γ_c s)) (R_W.coordinates_mem hs_R)
    have hsymm_qp : R_W.chart.symm (R_W.chart q_plus) = q_plus :=
      R_W.chart.left_inv (R_W.chart_mem hq_plus_R)
    have hsymm_gs : R_W.chart.symm (R_W.chart (γ_c s)) = γ_c s :=
      R_W.chart.left_inv (R_W.chart_mem hs_R)
    have hη_in_R : ∀ u ∈ Icc (0 : ℝ) 1, η_g u ∈ R_W.chart.source ∧ R_W.chart (η_g u) ∈ R_W.domain := by
      intro u hu_m
      have hmem : η_g u ∈ R_W.region :=
        (hIcc_R ((-Δs) * u + s_plus)
          ⟨by dsimp [Δs, s_plus] at *; nlinarith [hu_m.1, hu_m.2, hs_m.1],
           by dsimp [Δs, s_plus] at *; nlinarith [hu_m.1, hu_m.2, hΔs_pos]⟩).2
      exact ⟨R_W.chart_mem hmem, R_W.coordinates_mem hmem⟩
    have hγr_in_R : ∀ u ∈ Icc (0 : ℝ) 1, γ_r u ∈ R_W.chart.source ∧ R_W.chart (γ_r u) ∈ R_W.domain := by
      intro u hu_m
      have hmem : γ_r u ∈ R_W.region := by
        rw [hγr_rad u hu_m]
        have h1 : N_plus.exp (u • w_s) ∈ N_plus.exp.target :=
          N_plus.exp.map_source (N_plus.radial_mem hws_src hu_m)
        rwa [hT_Np] at h1
      exact ⟨R_W.chart_mem hmem, R_W.coordinates_mem hmem⟩
    have heq_η_seg := hseg.2.2.2.2.2 a_η b_η ha_η hb_η η_g hgeo_η
      (by dsimp [η_g]; rw [mul_zero, zero_add]; exact hsymm_qp.symm)
      (by dsimp [η_g, Δs]; ring_nf; exact hsymm_gs.symm) hη_in_R
    have heq_γr_seg := hseg.2.2.2.2.2 a_r b_r ha_r hb_r γ_r hgeo_r
      (hγr_0.trans hsymm_qp.symm) ((hγr_1.trans hws_exp).trans hsymm_gs.symm) hγr_in_R
    have heq_η_γr : EqOn η_g γ_r (Icc (0 : ℝ) 1) :=
      fun u hu_m => (heq_η_seg hu_m).trans (heq_γr_seg hu_m).symm
    have hη_sm0 : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η_g 0 :=
      hgeo_η.1.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha_η, zero_lt_one.trans hb_η⟩)
    have hγr_sm0 : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_r 0 :=
      hgeo_r.1.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha_r, zero_lt_one.trans hb_r⟩)
    have hvel0_eq : (curveVelocity (I := I₄) η_g 0 : V₄) = N_plus.exp.symm (γ_c s) := by
      rw [curveVelocity_eq_of_eqOn_Icc zero_lt_one ⟨le_rfl, zero_le_one⟩ hη_sm0 hγr_sm0 heq_η_γr]
      exact hγr_vel0
    have hc_aff := curveVelocity_affine_comp (E := V₄) (γ := γ_c) (a := -Δs) (b := s_plus) (t := 0)
      ((hgeo_c.1.contMDiffAt (hoJ.mem_nhds (by simpa using hs_plus_dom))).mdifferentiableAt (by simp))
    have h0_arg : (-Δs) * (0 : ℝ) + s_plus = s_plus := by ring
    have hc_rhs := congrArg (fun q => (-Δs) • (curveVelocity (I := I₄) γ_c q : V₄)) h0_arg
    have hneg_Δs : -Δs = s - s_plus := by dsimp [Δs]; ring
    change (curveVelocity (I := I₄) (γ_c ∘ fun r => (-Δs) * r + s_plus) 0 : V₄) =
      N_plus.exp.symm (γ_c s) at hvel0_eq
    rw [← hvel0_eq, hc_aff.trans hc_rhs, hneg_Δs]
  let X_rad : (q : M) → TangentSpace I₄ q :=
    fun q => AtlasChart.field N_plus.exp.symm (N_plus.exp.symm q) q
  have hX_rad_sm : ContMDiffOn I₄ (𝓘(ℝ, V₄)).tangent ∞
      (fun q => TotalSpace.mk' V₄ q (X_rad q)) N_plus.exp.target := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id, ?_⟩
    let d := chartAt V₄ q
    have hd : d ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas q
    have hq_src : q ∈ N_plus.exp.symm.source := hq
    have htr : ContDiffAt ℝ ∞ (fun y : V₄ => fderiv ℝ (fun z => d (N_plus.exp z)) y)
        (N_plus.exp.symm q) := by
      have hcd : ContDiffAt ℝ ∞ (fun z => d (N_plus.exp z)) (N_plus.exp.symm q) :=
        ((contMDiffAt_of_mem_maximalAtlas hd
            (show N_plus.exp (N_plus.exp.symm q) ∈ d.source by
              rw [N_plus.exp.right_inv hq]; exact mem_chart_source V₄ q)).comp
          (N_plus.exp.symm q)
          (contMDiffAt_symm_of_mem_maximalAtlas N_plus.atlas
            (N_plus.exp.symm.map_source hq_src))).contDiffAt
      exact hcd.fderiv_right (by simp)
    have he_at : ContMDiffAt I₄ I₄ ∞ (N_plus.exp.symm : M → V₄) q :=
      contMDiffAt_of_mem_maximalAtlas N_plus.atlas hq_src
    have hsm := (htr.contMDiffAt.comp q he_at).clm_apply he_at
    apply hsm.congr_of_eventuallyEq
    filter_upwards [N_plus.exp.open_target.mem_nhds hq,
      d.open_source.mem_nhds (mem_chart_source V₄ q)] with z hzU hzd
    have h1 := Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt V₄ (TangentSpace I₄) q) hzd (X_rad z)
    have h2 := DFunLike.congr_fun (AtlasConnection.mvfderiv_chart_trivialization q z hzd) (X_rad z)
    have h3 : mvfderiv I₄ d z (X_rad z) =
        fderiv ℝ (fun w => d (N_plus.exp w)) (N_plus.exp.symm z) (N_plus.exp.symm z) := by
      rw [← GeodesicExponential.transition_velocity N_plus.exp.symm d N_plus.atlas hzU]
      exact congrArg (fderiv ℝ (fun w => d (N_plus.exp w)) (N_plus.exp.symm z))
        (AtlasChart.push_field N_plus.exp.symm N_plus.atlas (N_plus.exp.symm z) hzU)
    exact (h1.symm.trans h2.symm).trans h3
  have hX_rad_γ : ∀ s ∈ Ioo (s_foc - τ) s_plus,
      X_rad (γ_c s) = (s - s_plus) • curveVelocity (I := I₄) γ_c s := by
    intro s hs_m
    have hs_R : γ_c s ∈ R_W.region := (hIcc_R s ⟨hs_m.1.le, hs_m.2.le⟩).2
    have hs_tgt : γ_c s ∈ N_plus.exp.target := hT_Np.symm ▸ hs_R
    apply (AtlasChart.deriv_invertible N_plus.exp.symm N_plus.atlas hs_tgt).injective
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_c s :=
      hgeo_c.1.contMDiffAt (hoJ.mem_nhds (hIcc_R s ⟨hs_m.1.le, hs_m.2.le⟩).1)
    have hd_lhs : HasDerivAt (fun r => N_plus.exp.symm (γ_c r))
        (mvfderiv I₄ N_plus.exp.symm (γ_c s) (curveVelocity (I := I₄) γ_c s)) s :=
      chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas N_plus.atlas hs_tgt) hγ_at
    let k_v : V₄ := k_plus
    have hd_rhs : HasDerivAt (fun r : ℝ => (r - s_plus) • k_v) k_v s := by
      simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s s_plus)).smul_const k_v
    have hev : (fun r => N_plus.exp.symm (γ_c r)) =ᶠ[𝓝 s]
        fun r : ℝ => (r - s_plus) • k_v := by
      filter_upwards [isOpen_Ioo.mem_nhds hs_m] with r hr
      exact hsymm_γ r hr
    have hk_eq : mvfderiv I₄ N_plus.exp.symm (γ_c s) (curveVelocity (I := I₄) γ_c s) =
        k_v := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
    have hpush_l : mvfderiv I₄ N_plus.exp.symm (γ_c s) (X_rad (γ_c s)) =
        N_plus.exp.symm (γ_c s) :=
      AtlasChart.push_field N_plus.exp.symm N_plus.atlas _ hs_tgt
    have hpush_r : mvfderiv I₄ N_plus.exp.symm (γ_c s)
        ((s - s_plus) • curveVelocity (I := I₄) γ_c s) = (s - s_plus) • k_v := by
      rw [map_smul, hk_eq]
    exact congrArg (fun v : V₄ => (show TangentSpace I₄ (N_plus.exp.symm (γ_c s)) from v))
      ((hpush_l.trans (hsymm_γ s hs_m)).trans hpush_r.symm)
  have hk_plus_props : k_plus ≠ 0 ∧ g.FutureCausalAt (T.field q_plus) k_plus ∧
      g.form q_plus k_plus k_plus = 0 := by
    have hnz_null := null_geodesic_velocity_nonzero_and_null g D hcompat hs
      hoJ hordJ hgeo_c h0_dom hk0_ne hk0_null s_plus hs_plus_dom
    obtain ⟨c_p, _, hfin_p, hcur_p, hc_fc, _, _⟩ :=
      maximalGeodesic_future_null_piece T D hcompat hs hν_ne hν_fc hν_null
        (le_refl 0) (by dsimp [s_plus]; linarith : 0 < s_plus) hs_plus_dom
        (rfl : maximalGeodesic D hs u₀ 0 = _) (rfl : maximalGeodesic D hs u₀ s_plus = q_plus)
    have hfc_fin := (hc_fc c_p.finish ⟨c_p.ordered.le, le_rfl⟩).1
    have hvel_eq : (curveVelocity (I := I₄) c_p.curve c_p.finish : V₄) = (k_plus : V₄) := by
      dsimp only [k_plus, γ_c]; rw [hcur_p, hfin_p]
    have hpos_eq : c_p.curve c_p.finish = q_plus := by
      dsimp only [q_plus, γ_c]; rw [hcur_p, hfin_p]
    have hfc_qp : g.FutureCausalAt (T.field q_plus) k_plus := by
      change g.FutureCausalAt (T.field (c_p.curve c_p.finish))
        (show TangentSpace I₄ (c_p.curve c_p.finish) from
          (curveVelocity (I := I₄) c_p.curve c_p.finish : V₄)) at hfc_fin
      rw [hvel_eq] at hfc_fin
      revert hpos_eq hfc_fin
      generalize c_p.curve c_p.finish = p_pt
      intro hpos_eq; subst hpos_eq
      exact fun h => h
    exact ⟨hnz_null.1, hfc_qp, hnz_null.2⟩
  have hk_plus_T_neg : g.form q_plus (T.field q_plus) k_plus < 0 := by
    refine lt_of_le_of_ne hk_plus_props.2.1.2 fun hz => ?_
    exact (ObserverFrame.positive_perpendicular g (T.timelike q_plus)
      hk_plus_props.1 hz).not_ge hk_plus_props.2.2.le
  exact ⟨τ, hτ_pos, fun s hs_m => (hIcc_R s hs_m).1, q_plus, N_plus, rfl, hq_plus_not_chron,
    fun s hs_m => hT_Np.symm ▸ (hIcc_R s hs_m).2, hsymm_γ, hk_plus_props.2.2, hk_plus_T_neg,
    hX_rad_sm, hX_rad_γ⟩

/-- Sub-step D of focal exclusion: second-variation squared-norm contradiction in the reverse
Whitehead normal chart `(q_plus, N_plus)` around a shifted focal parameter `J_sh s_foc = 0`. -/
private lemma shifted_null_variation_focal_contradiction
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S_set : Set M} {γ_c : ℝ → M} {J_dom : Set ℝ}
    (hoJ : IsOpen J_dom) (hgeo_c : IsGeodesicOn D γ_c J_dom)
    {s_foc τ μ : ℝ} (hs_foc_pos : 0 < s_foc) (hτ_pos : 0 < τ)
    (hIcc_dom : ∀ s ∈ Icc (s_foc - τ) (s_foc + τ), s ∈ J_dom)
    {q_plus : M} (N_plus : NormalChartAt g q_plus)
    (hq_plus_not_chron : q_plus ∉ T.chronologicalFuture S_set)
    (hIcc_tgt : ∀ s ∈ Icc (s_foc - τ) (s_foc + τ), γ_c s ∈ N_plus.exp.target)
    (hsymm_γ : ∀ s ∈ Ioo (s_foc - τ) (s_foc + τ),
      N_plus.exp.symm (γ_c s) =
        (s - (s_foc + τ)) • (curveVelocity (I := I₄) γ_c (s_foc + τ) : V₄))
    (hk_plus_null : g.form q_plus (curveVelocity (I := I₄) γ_c (s_foc + τ))
      (curveVelocity (I := I₄) γ_c (s_foc + τ)) = 0)
    (hk_plus_T_neg : g.form q_plus (T.field q_plus)
      (curveVelocity (I := I₄) γ_c (s_foc + τ)) < 0)
    (hX_rad_sm : ContMDiffOn I₄ (𝓘(ℝ, V₄)).tangent ∞
      (fun q => TotalSpace.mk' V₄ q
        (AtlasChart.field N_plus.exp.symm (N_plus.exp.symm q) q)) N_plus.exp.target)
    (hX_rad_γ : ∀ s ∈ Ioo (s_foc - τ) (s_foc + τ),
      AtlasChart.field N_plus.exp.symm (N_plus.exp.symm (γ_c s)) (γ_c s) =
        (s - (s_foc + τ)) • curveVelocity (I := I₄) γ_c s)
    {U_sh : Set (ℝ × ℝ)} (hU_sh_open : IsOpen U_sh)
    {α_sh : ℝ × ℝ → M} (hα_sh_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α_sh U_sh)
    (hα_sh_0 : ∀ s : ℝ, α_sh (s, 0) = γ_c s)
    (hdom_sh : ∀ s ∈ J_dom, (s, (0 : ℝ)) ∈ U_sh)
    (hfut : ∀ z ∈ U_sh, 0 < z.1 - μ * z.2 → α_sh z ∈ T.causalFuture S_set)
    {J_sh : (s : ℝ) → TangentSpace I₄ (γ_c s)}
    (hJ_sh_def : ∀ s : ℝ, J_sh s = curveVelocity (I := I₄) (fun ε => α_sh (s, ε)) 0)
    (hJ_sh_sm : Jacobi.SmoothOn γ_c J_sh J_dom)
    (hJ_sh_foc : J_sh s_foc = 0)
    (hDJ_sh_pos : 0 < g.form (γ_c s_foc) (Jacobi.alongRate D γ_c J_sh s_foc)
      (Jacobi.alongRate D γ_c J_sh s_foc))
    (horth_sh : ∀ s ∈ J_dom, g.form (γ_c s) (curveVelocity (I := I₄) γ_c s) (J_sh s) = 0)
    (h2nd_sh : ∀ s ∈ J_dom,
      g.form (γ_c s) (curveVelocity (I := I₄) γ_c s)
        (Jacobi.alongRate D (fun u => α_sh (s, u))
          (curveVelocity (I := I₄) (fun u => α_sh (s, u))) 0) =
      -g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s)) :
    False := by
  let s_plus : ℝ := s_foc + τ
  let k_plus : TangentSpace I₄ q_plus := curveVelocity (I := I₄) γ_c s_plus
  let X_rad : (q : M) → TangentSpace I₄ q :=
    fun q => AtlasChart.field N_plus.exp.symm (N_plus.exp.symm q) q
  have hsfoc_Ioo : s_foc ∈ Ioo (s_foc - τ) s_plus :=
    ⟨by linarith, by dsimp [s_plus]; linarith⟩
  have hs_foc_dom : s_foc ∈ J_dom := hIcc_dom s_foc ⟨hsfoc_Ioo.1.le, hsfoc_Ioo.2.le⟩
  have hsfoc0_sh : (s_foc, (0 : ℝ)) ∈ U_sh := hdom_sh s_foc hs_foc_dom
  have hsfoc0_tgt : α_sh (s_foc, 0) ∈ N_plus.exp.target := by
    rw [hα_sh_0]; exact hIcc_tgt s_foc ⟨hsfoc_Ioo.1.le, hsfoc_Ioo.2.le⟩
  let V_coord : ℝ × ℝ → V₄ := fun z => N_plus.exp.symm (α_sh z)
  let O_good : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | z ∈ U_sh ∧ 0 < z.1 - μ * z.2 ∧ α_sh z ∈ N_plus.exp.target ∧
      g.form q_plus (T.field q_plus) (-V_coord z) < 0}
  have hO_nhds : O_good ∈ 𝓝 (s_foc, (0 : ℝ)) := by
    have h1 : U_sh ∈ 𝓝 (s_foc, (0 : ℝ)) := hU_sh_open.mem_nhds hsfoc0_sh
    have h2 : {z : ℝ × ℝ | 0 < z.1 - μ * z.2} ∈ 𝓝 (s_foc, (0 : ℝ)) := by
      have ho : IsOpen {z : ℝ × ℝ | 0 < z.1 - μ * z.2} :=
        isOpen_lt continuous_const (continuous_fst.sub (continuous_const.mul continuous_snd))
      exact ho.mem_nhds (by simp [hs_foc_pos])
    have hα_at : ContinuousAt α_sh (s_foc, 0) :=
      (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hsfoc0_sh)).continuousAt
    have h3 : {z : ℝ × ℝ | α_sh z ∈ N_plus.exp.target} ∈ 𝓝 (s_foc, (0 : ℝ)) :=
      hα_at.preimage_mem_nhds (N_plus.exp.open_target.mem_nhds hsfoc0_tgt)
    have hV_cont : ContinuousAt V_coord (s_foc, 0) :=
      (contMDiffAt_of_mem_maximalAtlas N_plus.atlas hsfoc0_tgt).continuousAt.comp hα_at
    let l_T : V₄ →L[ℝ] ℝ := g.form q_plus (T.field q_plus)
    have hlin_cont : Continuous (fun v : V₄ => g.form q_plus (T.field q_plus) (-v)) :=
      l_T.continuous.comp continuous_neg
    have h4 : {z : ℝ × ℝ | g.form q_plus (T.field q_plus) (-V_coord z) < 0} ∈
        𝓝 (s_foc, (0 : ℝ)) := by
      refine (hlin_cont.continuousAt.comp hV_cont).eventually (isOpen_Iio.mem_nhds ?_)
      change g.form q_plus (T.field q_plus) (-N_plus.exp.symm (α_sh (s_foc, 0))) < 0
      rw [hα_sh_0, hsymm_γ s_foc hsfoc_Ioo]
      have hneg_eq : -((s_foc - s_plus) • (k_plus : V₄)) = τ • (k_plus : V₄) := by
        dsimp [s_plus]; rw [← neg_smul]; congr 1; ring
      rw [hneg_eq, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hτ_pos hk_plus_T_neg
    filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  obtain ⟨r_box, hr_box_pos, hr_box_sub⟩ := Metric.mem_nhds_iff.mp hO_nhds
  let δ_box : ℝ := min (r_box / 2) (τ / 2)
  have hδ_box_pos : 0 < δ_box := lt_min (half_pos hr_box_pos) (half_pos hτ_pos)
  have hbox_O : ∀ s ∈ Ioo (s_foc - δ_box) (s_foc + δ_box), ∀ u ∈ Ioo (-δ_box) δ_box,
      (s, u) ∈ O_good := by
    intro s hs_b u hu_b
    apply hr_box_sub
    have hlt_r : δ_box < r_box := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_box_pos)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq]
      exact lt_trans (abs_sub_lt_iff.mpr ⟨by linarith [hs_b.2], by linarith [hs_b.1]⟩) hlt_r
    · rw [Real.dist_eq, sub_zero]
      exact lt_trans (abs_lt.mpr hu_b) hlt_r
  let F_sq : ℝ → ℝ → ℝ := fun s u => g.form q_plus (V_coord (s, u)) (V_coord (s, u))
  let F_d1 : ℝ → ℝ → ℝ := fun s u =>
    2 * g.form (α_sh (s, u)) (X_rad (α_sh (s, u))) (curveVelocity (I := I₄) (fun r => α_sh (s, r)) u)
  let W₁ : (s : ℝ) → TangentSpace I₄ (γ_c s) :=
    fun s => Jacobi.alongRate D (fun u => α_sh (s, u)) (fun u => X_rad (α_sh (s, u))) 0
  let Ψ : ℝ → ℝ := fun s =>
    2 * g.form (γ_c s) (W₁ s) (J_sh s) +
      2 * (s_plus - s) * g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s)
  have hΨ_nonneg : ∀ s ∈ Ioo (s_foc - δ_box) (s_foc + δ_box), 0 ≤ Ψ s := by
    intro s hs_b
    have hs_Ioo_τ : s ∈ Ioo (s_foc - τ) s_plus := by
      have : δ_box ≤ τ / 2 := min_le_right _ _
      exact ⟨by linarith [hs_b.1, hτ_pos], by dsimp [s_plus]; linarith [hs_b.2, hτ_pos]⟩
    have hF0 : F_sq s 0 = 0 := by
      dsimp only [F_sq, V_coord]
      rw [hα_sh_0, hsymm_γ s hs_Ioo_τ]
      simp only [map_smul, smul_apply, smul_eq_mul, hk_plus_null, mul_zero]
    have hF_min : ∀ u ∈ Ioo (-δ_box) δ_box, 0 ≤ F_sq s u := by
      intro u hu_b
      obtain ⟨hu_sh, hu_pos, hu_tgt, hu_fut⟩ := hbox_O s hs_b u hu_b
      by_contra hneg
      rw [not_le] at hneg
      have hsrc : V_coord (s, u) ∈ N_plus.exp.source := N_plus.exp.map_target hu_tgt
      have hchr := reverse_radial_chronological T N_plus hsrc hneg hu_fut
      rw [N_plus.exp.right_inv hu_tgt] at hchr
      obtain ⟨p_S, hp_S, hcau⟩ := hfut (s, u) hu_sh hu_pos
      exact hq_plus_not_chron ⟨p_S, hp_S, hcau.trans_chronological hchr⟩
    have hF_deriv1 : ∀ u ∈ Ioo (-δ_box) δ_box, HasDerivAt (F_sq s) (F_d1 s u) u := by
      intro u hu_b
      obtain ⟨hu_sh, _, hu_tgt, _⟩ := hbox_O s hs_b u hu_b
      have hα_u_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun r => α_sh (s, r)) u :=
        ContMDiffAt.comp (f := fun r : ℝ => (s, r)) u
          (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hu_sh))
          (contDiffAt_const.prodMk (contDiffAt_id (x := u))).contMDiffAt
      have hV_u_sm : ContDiffAt ℝ ∞ (fun r => V_coord (s, r)) u :=
        (ContMDiffAt.comp (f := fun r : ℝ => α_sh (s, r)) u
          (contMDiffAt_of_mem_maximalAtlas N_plus.atlas hu_tgt) hα_u_sm).contDiffAt
      have hV_d := (hV_u_sm.differentiableAt (by simp)).hasDerivAt
      have hsrc : V_coord (s, u) ∈ N_plus.exp.source := N_plus.exp.map_target hu_tgt
      have hsq := N_plus.square_derivative hV_d hsrc
      have hexp_V : N_plus.exp (V_coord (s, u)) = α_sh (s, u) := N_plus.exp.right_inv hu_tgt
      have hrad_eq : (mfderiv I₄ I₄ (N_plus.exp : V₄ → M) (V_coord (s, u)) (V_coord (s, u)) : V₄) =
          (X_rad (α_sh (s, u)) : V₄) := by
        have hf := AtlasChart.field_eq_inverse_derivative N_plus.exp.symm N_plus.atlas hsrc
          (V_coord (s, u))
        change (AtlasChart.field N_plus.exp.symm (V_coord (s, u)) (N_plus.exp (V_coord (s, u))) : V₄) =
          (mfderiv I₄ I₄ (N_plus.exp : V₄ → M) (V_coord (s, u)) (V_coord (s, u)) : V₄) at hf
        rw [← hf, hexp_V]
      have hvel_eq : (mfderiv I₄ I₄ (N_plus.exp : V₄ → M) (V_coord (s, u))
          (deriv (fun r => V_coord (s, r)) u) : V₄) =
          (curveVelocity (I := I₄) (fun r => α_sh (s, r)) u : V₄) := by
        have hexp_md : MDifferentiableAt I₄ I₄ (N_plus.exp : V₄ → M) (V_coord (s, u)) :=
          (contMDiffAt_symm_of_mem_maximalAtlas N_plus.atlas hsrc).mdifferentiableAt (by simp)
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
          (g := (N_plus.exp : V₄ → M)) (f := fun r => V_coord (s, r)) u
          hexp_md hV_d.differentiableAt.mdifferentiableAt (1 : ℝ)
        have hd1 : mfderiv 𝓘(ℝ, ℝ) I₄ (fun r => V_coord (s, r)) u (1 : ℝ) =
            deriv (fun r => V_coord (s, r)) u := by rw [mfderiv_eq_fderiv]; exact hV_d.deriv
        rw [← hd1, ← hc]
        have hev_id : ((N_plus.exp : V₄ → M) ∘ fun r => V_coord (s, r)) =ᶠ[𝓝 u]
            fun r => α_sh (s, r) := by
          filter_upwards [hα_u_sm.continuousAt.preimage_mem_nhds
            (N_plus.exp.open_target.mem_nhds hu_tgt)] with r hr_t
          exact N_plus.exp.right_inv hr_t
        exact Jacobi.curveVelocity_congr_germ hev_id
      convert hsq using 1
      dsimp only [F_d1]
      congr 1
      change g.form (α_sh (s, u)) (X_rad (α_sh (s, u)))
          (curveVelocity (I := I₄) (fun r => α_sh (s, r)) u) =
        g.form (N_plus.exp (V_coord (s, u)))
          (show TangentSpace I₄ (N_plus.exp (V_coord (s, u))) from
            (mfderiv I₄ I₄ (N_plus.exp : V₄ → M) (V_coord (s, u)) (V_coord (s, u)) : V₄))
          (show TangentSpace I₄ (N_plus.exp (V_coord (s, u))) from
            (mfderiv I₄ I₄ (N_plus.exp : V₄ → M) (V_coord (s, u))
              (deriv (fun r => V_coord (s, r)) u) : V₄))
      rw [hrad_eq, hvel_eq]
      revert hexp_V; generalize N_plus.exp (V_coord (s, u)) = p_pt; intro hexp_V; subst hexp_V; rfl
    have hFd1_0 : F_d1 s 0 = 0 := by
      dsimp only [F_d1]
      have hp0 := hα_sh_0 s
      have hX0 : (X_rad (α_sh (s, 0)) : V₄) =
          ((s - s_plus) • curveVelocity (I := I₄) γ_c s : V₄) := by
        rw [hp0]; dsimp only [X_rad]; exact hX_rad_γ s hs_Ioo_τ
      have hJ0_s : (curveVelocity (I := I₄) (fun r => α_sh (s, r)) 0 : V₄) = (J_sh s : V₄) :=
        congrArg (fun v => (v : V₄)) (hJ_sh_def s).symm
      have hs_dom_s : s ∈ J_dom := hIcc_dom s ⟨hs_Ioo_τ.1.le, hs_Ioo_τ.2.le⟩
      have horth_s : g.form (γ_c s) ((s - s_plus) • curveVelocity (I := I₄) γ_c s) (J_sh s) = 0 := by
        simp only [map_smul, smul_apply, smul_eq_mul, horth_sh s hs_dom_s, mul_zero]
      change 2 * g.form (α_sh (s, 0))
        (show TangentSpace I₄ (α_sh (s, 0)) from (X_rad (α_sh (s, 0)) : V₄))
        (show TangentSpace I₄ (α_sh (s, 0)) from (curveVelocity (I := I₄) (fun r => α_sh (s, r)) 0 : V₄)) = 0
      rw [hX0, hJ0_s]
      revert hp0; generalize α_sh (s, 0) = p_pt; intro hp0; subst hp0
      rw [horth_s, mul_zero]
    have hF_deriv2 : HasDerivAt (F_d1 s) (Ψ s) 0 := by
      have h0_box : (0 : ℝ) ∈ Ioo (-δ_box) δ_box := ⟨neg_neg_of_pos hδ_box_pos, hδ_box_pos⟩
      obtain ⟨hs0_sh, _, hs0_tgt, _⟩ := hbox_O s hs_b 0 h0_box
      let η_s : ℝ → M := fun r => α_sh (s, r)
      have hη_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η_s 0 :=
        ContMDiffAt.comp (f := fun r : ℝ => (s, r)) 0
          (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hs0_sh))
          (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt
      have hX_at : Jacobi.SmoothAt η_s (fun r => X_rad (η_s r)) 0 := by
        unfold Jacobi.SmoothAt Jacobi.fieldLift
        exact ContMDiffAt.comp (f := η_s) 0
          (hX_rad_sm.contMDiffAt (N_plus.exp.open_target.mem_nhds hs0_tgt)) hη_at
      have hV_at : Jacobi.SmoothAt η_s (curveVelocity (I := I₄) η_s) 0 := by
        unfold Jacobi.SmoothAt Jacobi.fieldLift
        have h := tangentLift_smoothAt hη_at
        rw [modelWithCornersSelf_prod] at h
        exact h
      have hm :=
        (Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hη_at hX_at hV_at).const_mul 2
      convert hm using 1
      have hs_dom_s : s ∈ J_dom := hIcc_dom s ⟨hs_Ioo_τ.1.le, hs_Ioo_τ.2.le⟩
      have hp0_sh_s : α_sh (s, 0) = γ_c s := hα_sh_0 s
      have hJ0_s : (curveVelocity (I := I₄) η_s 0 : V₄) = (J_sh s : V₄) :=
        congrArg (fun v => (v : V₄)) (hJ_sh_def s).symm
      have h1 : g.form (η_s 0) (Jacobi.alongRate D η_s (fun r => X_rad (η_s r)) 0)
          (curveVelocity (I := I₄) η_s 0) = g.form (γ_c s) (W₁ s) (J_sh s) := by
        change g.form (η_s 0)
          (show TangentSpace I₄ (η_s 0) from (Jacobi.alongRate D η_s (fun r => X_rad (η_s r)) 0 : V₄))
          (show TangentSpace I₄ (η_s 0) from (curveVelocity (I := I₄) η_s 0 : V₄)) = _
        rw [hJ0_s]
        dsimp only [W₁, η_s]
        revert hp0_sh_s; generalize α_sh (s, 0) = p_pt; intro hp0_sh_s; subst hp0_sh_s; rfl
      have h2 : g.form (η_s 0) (X_rad (η_s 0))
          (Jacobi.alongRate D η_s (curveVelocity (I := I₄) η_s) 0) =
          (s_plus - s) * g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s) := by
        have hX0 : (X_rad (α_sh (s, 0)) : V₄) = ((s - s_plus) • curveVelocity (I := I₄) γ_c s : V₄) := by
          rw [hp0_sh_s]; dsimp only [X_rad]; exact hX_rad_γ s hs_Ioo_τ
        have h2p := h2nd_sh s hs_dom_s
        dsimp only [η_s]
        change g.form (α_sh (s, 0)) (show TangentSpace I₄ (α_sh (s, 0)) from (X_rad (α_sh (s, 0)) : V₄))
          (show TangentSpace I₄ (α_sh (s, 0)) from
            (Jacobi.alongRate D (fun r => α_sh (s, r)) (curveVelocity (I := I₄) (fun r => α_sh (s, r))) 0 : V₄)) = _
        rw [hX0]
        revert hp0_sh_s; generalize α_sh (s, 0) = p_pt; intro hp0_sh_s; subst hp0_sh_s
        rw [map_smul, smul_apply, smul_eq_mul, h2p]
        ring
      dsimp only [Ψ]
      rw [h1, h2]
      ring
    exact second_deriv_nonneg_of_local_min hδ_box_pos hF0 hF_min hF_deriv1 hFd1_0 hF_deriv2
  have hW₁_foc : W₁ s_foc = 0 := by
    have hη_foc : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun u => α_sh (s_foc, u)) 0 :=
      ContMDiffAt.comp (f := fun u : ℝ => (s_foc, u)) 0
        (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hsfoc0_sh))
        (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt
    have hvel0 : (curveVelocity (I := I₄) (fun u => α_sh (s_foc, u)) 0 : V₄) = 0 := by
      rw [← hJ_sh_def s_foc, hJ_sh_foc]
    exact alongRate_ambient_zero_of_vel_zero D N_plus.exp.open_target hX_rad_sm hη_foc hsfoc0_tgt hvel0
  have hW₁_cont : ContinuousAt (chartField (chartAt V₄ (γ_c s_foc)) γ_c W₁) s_foc := by
    let c := chartAt V₄ (γ_c s_foc)
    have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp : γ_c s_foc ∈ c.source := mem_chart_source V₄ _
    have hp0_sh : α_sh (s_foc, 0) ∈ c.source := by rw [hα_sh_0]; exact hp
    let O_c : Set (ℝ × ℝ) := U_sh ∩ α_sh ⁻¹' (c.source ∩ N_plus.exp.target)
    have hO_c : IsOpen O_c :=
      hα_sh_sm.continuousOn.isOpen_inter_preimage hU_sh_open
        (c.open_source.inter N_plus.exp.open_target)
    have h0_Oc : (s_foc, (0 : ℝ)) ∈ O_c := ⟨hsfoc0_sh, hp0_sh, hsfoc0_tgt⟩
    let F_c : ℝ × ℝ → V₄ := fun z => c (α_sh z)
    have hF_sm : ContDiffOn ℝ ∞ F_c O_c := fun z hz =>
      ((contMDiffAt_of_mem_maximalAtlas hc hz.2.1).comp z
        (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
    have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F_c z) (s_foc, 0) :=
      (hF_sm.contDiffAt (hO_c.mem_nhds h0_Oc)).fderiv_right (by simp)
    let V_c : Set V₄ := c.target ∩ c.symm ⁻¹' N_plus.exp.target
    have hVc_open : IsOpen V_c :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target N_plus.exp.open_target
    let GX : V₄ → V₄ := fun y =>
      fderiv ℝ (fun w => c (N_plus.exp w)) (N_plus.exp.symm (c.symm y)) (N_plus.exp.symm (c.symm y))
    have hGX_sm_Vc : ContDiffOn ℝ ∞ GX V_c := by
      intro y hy
      have hsymm_y : ContMDiffAt I₄ I₄ ∞ c.symm y := contMDiffAt_symm_of_mem_maximalAtlas hc hy.1
      have hexp_inv_y : ContMDiffAt I₄ I₄ ∞ (N_plus.exp.symm : M → V₄) (c.symm y) :=
        contMDiffAt_of_mem_maximalAtlas N_plus.atlas hy.2
      have hzy_cd : ContDiffAt ℝ ∞ (fun y' => N_plus.exp.symm (c.symm y')) y :=
        (hexp_inv_y.comp y hsymm_y).contDiffAt
      let z_y := N_plus.exp.symm (c.symm y)
      have htr_cd : ContDiffAt ℝ ∞ (fun z : V₄ => fderiv ℝ (fun w => c (N_plus.exp w)) z) z_y := by
        have hcomp_cd : ContDiffAt ℝ ∞ (fun w => c (N_plus.exp w)) z_y :=
          ((contMDiffAt_of_mem_maximalAtlas hc
              (show N_plus.exp z_y ∈ c.source by
                dsimp [z_y]; rw [N_plus.exp.right_inv hy.2]; exact c.map_target hy.1)).comp z_y
            (contMDiffAt_symm_of_mem_maximalAtlas N_plus.atlas
              (N_plus.exp.map_target hy.2))).contDiffAt
        exact hcomp_cd.fderiv_right (by simp)
      exact ((htr_cd.comp y hzy_cd).clm_apply hzy_cd).contDiffWithinAt
    have hGX_push : ∀ q : M, q ∈ c.source → q ∈ N_plus.exp.target →
        mvfderiv I₄ c q (X_rad q) = GX (c q) := by
      intro q hqc hqt
      dsimp only [GX, X_rad]
      rw [c.left_inv hqc, ← GeodesicExponential.transition_velocity N_plus.exp.symm c N_plus.atlas hqt]
      exact congrArg (fderiv ℝ (fun w => c (N_plus.exp w)) (N_plus.exp.symm q))
        (AtlasChart.push_field N_plus.exp.symm N_plus.atlas (N_plus.exp.symm q) hqt)
    have h0_Vc : c (γ_c s_foc) ∈ V_c :=
      ⟨c.map_source hp, show c.symm (c (γ_c s_foc)) ∈ N_plus.exp.target by
        rw [c.left_inv hp, ← hα_sh_0]; exact hsfoc0_tgt⟩
    have hGX_cd : ContDiffAt ℝ ∞ GX (c (γ_c s_foc)) := hGX_sm_Vc.contDiffAt (hVc_open.mem_nhds h0_Vc)
    let Γ_c : V₄ → V₄ →L[ℝ] V₄ →L[ℝ] V₄ :=
      fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) c D (c.symm y)
    have hΓ_cd : ContDiffAt ℝ ∞ Γ_c (c (γ_c s_foc)) :=
      (GeodesicExponential.chartSymbol_smooth (Module.finBasis ℝ V₄) c hc D hs).contDiffAt
        (c.open_target.mem_nhds (c.map_source hp))
    have hF_s0 : F_c (s_foc, 0) = c (γ_c s_foc) := by dsimp [F_c]; rw [hα_sh_0]
    let expr : ℝ → V₄ := fun s =>
      fderiv ℝ GX (F_c (s, 0)) (fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ))) +
        Γ_c (F_c (s, 0)) (GX (F_c (s, 0))) (fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ)))
    have hexpr_cont : ContinuousAt expr s_foc := by
      have hpair_cd : ContDiffAt ℝ ∞ (fun s : ℝ => (s, (0 : ℝ))) s_foc :=
        (contDiffAt_id (x := s_foc)).prodMk contDiffAt_const
      have hFs_at : ContDiffAt ℝ ∞ (fun s => F_c (s, 0)) s_foc :=
        ContDiffAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) (g := F_c) s_foc
          (hF_sm.contDiffAt (hO_c.mem_nhds h0_Oc)) hpair_cd
      have hvel_at : ContinuousAt (fun s => fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ))) s_foc :=
        ((ContDiffAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) (g := fun z => fderiv ℝ F_c z) s_foc
            hF_d1 hpair_cd).clm_apply contDiffAt_const).continuousAt
      have hGX_d : ContinuousAt (fun s => fderiv ℝ GX (F_c (s, 0))) s_foc := by
        have hd : ContDiffAt ℝ ∞ (fderiv ℝ GX) (F_c (s_foc, 0)) := by
          rw [hF_s0]; exact hGX_cd.fderiv_right (by simp)
        exact ContinuousAt.comp (f := fun s : ℝ => F_c (s, 0)) hd.continuousAt hFs_at.continuousAt
      have hGX_v : ContinuousAt (fun s => GX (F_c (s, 0))) s_foc := by
        have hc_gx : ContinuousAt GX (F_c (s_foc, 0)) := by
          rw [hF_s0]; exact hGX_cd.continuousAt
        exact ContinuousAt.comp (f := fun s : ℝ => F_c (s, 0)) hc_gx hFs_at.continuousAt
      have hΓ_v : ContinuousAt (fun s => Γ_c (F_c (s, 0))) s_foc := by
        have hc_g : ContinuousAt Γ_c (F_c (s_foc, 0)) := by
          rw [hF_s0]; exact hΓ_cd.continuousAt
        exact ContinuousAt.comp (f := fun s : ℝ => F_c (s, 0)) hc_g hFs_at.continuousAt
      exact (hGX_d.clm_apply hvel_at).add ((hΓ_v.clm_apply hGX_v).clm_apply hvel_at)
    apply hexpr_cont.congr
    have hmem : {s : ℝ | (s, (0 : ℝ)) ∈ O_c} ∈ 𝓝 s_foc :=
      (hO_c.preimage (continuous_id.prodMk continuous_const)).mem_nhds h0_Oc
    filter_upwards [hmem] with s hs_O
    let η_s : ℝ → M := fun u => α_sh (s, u)
    have hη_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η_s 0 :=
      ContMDiffAt.comp (f := fun u : ℝ => (s, u)) 0
        (hα_sh_sm.contMDiffAt (hU_sh_open.mem_nhds hs_O.1))
        (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt
    have hX_at : Jacobi.SmoothAt η_s (fun u => X_rad (η_s u)) 0 := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      exact ContMDiffAt.comp (f := η_s) 0
        (hX_rad_sm.contMDiffAt (N_plus.exp.open_target.mem_nhds hs_O.2.2)) hη_at
    have hr := Jacobi.alongRate_chart D c hc hs_O.2.1 hη_at hX_at
    have hcf_ev : chartField c η_s (fun u => X_rad (η_s u)) =ᶠ[𝓝 (0 : ℝ)]
        fun u => GX (F_c (s, u)) := by
      have hm_u : {u : ℝ | (s, u) ∈ O_c} ∈ 𝓝 (0 : ℝ) :=
        (hO_c.preimage (continuous_const.prodMk continuous_id)).mem_nhds hs_O
      filter_upwards [hm_u] with u hu_O
      exact hGX_push (η_s u) hu_O.2.1 hu_O.2.2
    have hline : HasDerivAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    have hFu_d : HasDerivAt (fun u => F_c (s, u)) (fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ))) 0 :=
      (((hF_sm.contDiffAt (hO_c.mem_nhds hs_O)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hline
    have hs_Vc : F_c (s, 0) ∈ V_c :=
      ⟨c.map_source hs_O.2.1, show c.symm (F_c (s, 0)) ∈ N_plus.exp.target by
        dsimp [F_c]; rw [c.left_inv hs_O.2.1]; exact hs_O.2.2⟩
    have hGX_at_s : DifferentiableAt ℝ GX (F_c (s, 0)) :=
      (hGX_sm_Vc.contDiffAt (hVc_open.mem_nhds hs_Vc)).differentiableAt (by simp)
    have hd_cf : deriv (chartField c η_s (fun u => X_rad (η_s u))) 0 =
        fderiv ℝ GX (F_c (s, 0)) (fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ))) := by
      rw [hcf_ev.deriv_eq]
      exact (hGX_at_s.hasFDerivAt.comp_hasDerivAt 0 hFu_d).deriv
    have hcv_s : chartVelocity c η_s 0 = fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ)) := by
      have hc_at := contMDiffAt_of_mem_maximalAtlas hc hs_O.2.1
      have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
        (g := (c : M → V₄)) (f := η_s) 0
        (hc_at.mdifferentiableAt (by simp)) (hη_at.mdifferentiableAt (by simp)) (1 : ℝ)
      have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ η_s) 0 (1 : ℝ) =
          fderiv ℝ F_c (s, 0) ((0 : ℝ), (1 : ℝ)) := by
        rw [mfderiv_eq_fderiv]; exact hFu_d.deriv
      exact h1.symm.trans h2
    have hΓ_pt : AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) c D (η_s 0) =
        Γ_c (F_c (s, 0)) := by
      dsimp only [Γ_c, F_c, η_s]
      rw [c.left_inv hs_O.2.1]
    have hchart_W1 : chartField c γ_c W₁ s =
        chartField c η_s (Jacobi.alongRate D η_s (fun u => X_rad (η_s u))) 0 := by
      dsimp only [chartField, W₁]
      have hp0 : η_s 0 = γ_c s := hα_sh_0 s
      rw [hp0]
    dsimp only [expr]
    symm
    change chartField c γ_c W₁ s = _
    rw [hchart_W1, hr, hd_cf, hcf_ev.self_of_nhds, hcv_s, hΓ_pt]
  have hΨ_foc : Ψ s_foc = 0 := by
    simp [Ψ, hJ_sh_foc]
  let L_pos : ℝ :=
    2 * τ * g.form (γ_c s_foc) (Jacobi.alongRate D γ_c J_sh s_foc)
      (Jacobi.alongRate D γ_c J_sh s_foc)
  have hL_pos : 0 < L_pos := mul_pos (mul_pos zero_lt_two hτ_pos) hDJ_sh_pos
  have hd_Ψ : HasDerivAt Ψ L_pos s_foc := by
    have hγ_foc := hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_foc_dom)
    have hJsh_foc_sm := hJ_sh_sm.contMDiffAt (hoJ.mem_nhds hs_foc_dom)
    have hd1 : HasDerivAt (fun s => 2 * g.form (γ_c s) (W₁ s) (J_sh s)) 0 s_foc := by
      simpa using (hasDerivAt_zero_of_both_vanish g hγ_foc hW₁_foc hJ_sh_foc hW₁_cont
        hJsh_foc_sm).const_mul 2
    have hDJ_sm : Jacobi.SmoothAt γ_c (Jacobi.alongRate D γ_c J_sh) s_foc :=
      (Jacobi.alongRate_smoothOn D hs hoJ hgeo_c.1 hJ_sh_sm).contMDiffAt (hoJ.mem_nhds hs_foc_dom)
    have hm_DJ := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hγ_foc
      hDJ_sm hJsh_foc_sm
    rw [hJ_sh_foc, map_zero, zero_add] at hm_DJ
    have hfac_d : HasDerivAt (fun s : ℝ => 2 * (s_plus - s)) (-2 : ℝ) s_foc := by
      have h1 := (((hasDerivAt_id s_foc).const_mul (-2 : ℝ)).const_add (2 * s_plus)).congr_of_eventuallyEq
        (Eventually.of_forall fun s : ℝ => show 2 * (s_plus - s) = 2 * s_plus + (-2 : ℝ) * s by ring)
      rwa [mul_one] at h1
    have hd2 := hfac_d.mul hm_DJ
    have hd12 := hd1.add hd2
    have hval_L : 0 + ((-2) * g.form (γ_c s_foc) (Jacobi.alongRate D γ_c J_sh s_foc) (J_sh s_foc) +
        2 * (s_plus - s_foc) *
          g.form (γ_c s_foc) (Jacobi.alongRate D γ_c J_sh s_foc)
            (Jacobi.alongRate D γ_c J_sh s_foc)) = L_pos := by
      simp only [L_pos, s_plus, hJ_sh_foc, map_zero]
      ring
    rw [hval_L] at hd12
    exact hd12.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hlim_left : Tendsto (slope Ψ s_foc) (𝓝[<] s_foc) (𝓝 L_pos) :=
    hd_Ψ.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s_foc)
  obtain ⟨r_l, hr_l_pos, hr_l_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hlim_left.eventually (isOpen_Ioi.mem_nhds hL_pos))
  let δ_l : ℝ := min r_l δ_box / 2
  have hδ_l_pos : 0 < δ_l := half_pos (lt_min hr_l_pos hδ_box_pos)
  let s_test : ℝ := s_foc - δ_l
  have hs_test_box : s_test ∈ Ioo (s_foc - δ_box) (s_foc + δ_box) := by
    have : δ_l < δ_box := lt_of_lt_of_le (half_lt_self (lt_min hr_l_pos hδ_box_pos)) (min_le_right _ _)
    exact ⟨by dsimp [s_test]; linarith, by dsimp [s_test]; linarith⟩
  have hs_test_ball : s_test ∈ Metric.ball s_foc r_l ∩ Iio s_foc := by
    have : δ_l < r_l := lt_of_lt_of_le (half_lt_self (lt_min hr_l_pos hδ_box_pos)) (min_le_left _ _)
    refine ⟨?_, show s_test < s_foc by dsimp [s_test]; linarith⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : s_test - s_foc = -δ_l := by dsimp [s_test]; ring
    rw [hdiff, abs_neg, abs_of_pos hδ_l_pos]
    exact this
  have hsl_pos : 0 < slope Ψ s_foc s_test := hr_l_sub hs_test_ball
  rw [slope_def_field, hΨ_foc, sub_zero] at hsl_pos
  have hdenom_neg : s_test - s_foc < 0 := by dsimp [s_test]; linarith
  have hΨ_neg : Ψ s_test < 0 := by
    have hmul := mul_neg_of_pos_of_neg hsl_pos hdenom_neg
    rwa [div_mul_cancel₀ _ hdenom_neg.ne] at hmul
  exact hΨ_neg.not_ge (hΨ_nonneg s_test hs_test_box)

/-- **Absence of interior `S`-focal points along frontier geodesics (`s_foc ∈ (0, s₀)`):**
for any smooth future-null normal section `ν` on an open subset `U_S ⊆ S` (`x₀ ∈ U_S`), any
nonzero tangent vector `w ∈ T_{x₀} S`, and any `0 < s_foc < s₀` with
`s₀ ∈ geodesicTimeDomain D hs (W.ι x₀, ν x₀)` and
`γ(s₀) ∉ T.chronologicalFuture (Set.range W.ι)`, the variational `S`-Jacobi field along `γ`
with initial value `dW.ι_{x₀}(w)` never becomes proportional to `γ'(s_foc)`. -/
theorem no_interior_focal_point_to_frontier
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {U_S : Set S} (hUS_open : IsOpen U_S) {x₀ : S} (hx₀_US : x₀ ∈ U_S)
    {ν : (x : S) → TangentSpace I₄ (W.ι x)}
    (hν_sm : ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun x => TotalSpace.mk' V₄ (W.ι x) (ν x)) U_S)
    (hν_nn : ∀ x ∈ U_S, IsFutureNullNormal g T W.ι x (ν x))
    {γ_S : ℝ → S} {δ_ε : ℝ} (hδ_pos : 0 < δ_ε)
    (hγS_maps : ∀ ε ∈ Ioo (-δ_ε) δ_ε, γ_S ε ∈ U_S)
    (hγS_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₂ ∞ γ_S (Ioo (-δ_ε) δ_ε))
    (hγS_0 : γ_S 0 = x₀)
    (hw_ne : curveVelocity (I := I₂) γ_S 0 ≠ 0)
    {s_foc s₀ : ℝ} (hs_foc_pos : 0 < s_foc) (hs_foc_lt : s_foc < s₀)
    (hs₀_dom : s₀ ∈ geodesicTimeDomain D hs (TotalSpace.mk' V₄ (W.ι x₀) (ν x₀)))
    (hq₀_not_chron :
      maximalGeodesic D hs (TotalSpace.mk' V₄ (W.ι x₀) (ν x₀)) s₀ ∉
        T.chronologicalFuture (Set.range W.ι))
    (μ : ℝ) :
    let β : ℝ → TangentBundle I₄ M := fun ε => TotalSpace.mk' V₄ (W.ι (γ_S ε)) (ν (γ_S ε))
    let α := Jacobi.phaseVariation D hs β
    Jacobi.variationField (E := V₄) α s_foc ≠
      μ • curveVelocity (I := I₄) (Jacobi.centerCurve α) s_foc := by
  intro β α hfoc
  obtain ⟨_, hvar, hcent_eq, hdom_eq, hjac, hJ0, _, horth_J, hgauss⟩ :=
    surface_null_variation_properties D hcompat ht hs W hUS_open hx₀_US hν_sm hν_nn
      hδ_pos hγS_maps hγS_sm hγS_0
  let u₀ : TangentBundle I₄ M := TotalSpace.mk' V₄ (W.ι x₀) (ν x₀)
  let J_dom : Set ℝ := geodesicTimeDomain D hs u₀
  have hoJ : IsOpen J_dom := geodesicTimeDomain_open D hs u₀
  have hordJ : J_dom.OrdConnected := geodesicTimeDomain_interval D hs u₀
  have h0_dom : (0 : ℝ) ∈ J_dom := geodesicTimeDomain_zero D hs u₀
  have hs_foc_dom : s_foc ∈ J_dom :=
    hordJ.out h0_dom hs₀_dom ⟨hs_foc_pos.le, hs_foc_lt.le⟩
  let γ_c := Jacobi.centerCurve α
  let J := Jacobi.variationField (E := V₄) α
  change γ_c = maximalGeodesic D hs u₀ at hcent_eq
  change {s : ℝ | (s, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε)} = J_dom
    at hdom_eq
  change Jacobi.IsJacobiOn D hs ht γ_c J J_dom at hjac
  change ∀ s ∈ J_dom,
    g.form (γ_c s) (J s) (curveVelocity (I := I₄) γ_c s) = 0 ∧
    g.form (γ_c s) (Jacobi.alongRate D γ_c J s) (curveVelocity (I := I₄) γ_c s) = 0 at horth_J
  have hfoc' : J s_foc = μ • curveVelocity (I := I₄) γ_c s_foc := hfoc
  have hgeo_c : IsGeodesicOn D γ_c J_dom := by
    rw [← hdom_eq]; exact hvar.2.2 0
  have hnn₀ := hν_nn x₀ hx₀_US
  have hp_c0 : γ_c 0 = W.ι x₀ := by
    rw [hcent_eq]
    change ((maximalGeodesicFlow D hs).flow 0 u₀).1 = W.ι x₀
    rw [(maximalGeodesicFlow D hs).initial]
  have hk_c0 : (curveVelocity (I := I₄) γ_c 0 : V₄) = ν x₀ := by
    rw [hcent_eq]
    exact congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄)) (maximalGeodesic_initial D hs u₀)
  have hk0_ne : curveVelocity (I := I₄) γ_c 0 ≠ 0 := by
    intro h0
    exact hnn₀.1 ((congrArg (fun v => (v : V₄)) h0).symm.trans hk_c0).symm
  have hk0_null : g.form (γ_c 0) (curveVelocity (I := I₄) γ_c 0)
      (curveVelocity (I := I₄) γ_c 0) = 0 := by
    have hk := hk_c0; revert hk
    change ∀ (_ : (curveVelocity (I := I₄) γ_c 0 : V₄) = ν x₀),
      g.form (γ_c 0)
        (show TangentSpace I₄ (γ_c 0) from (curveVelocity (I := I₄) γ_c 0 : V₄))
        (show TangentSpace I₄ (γ_c 0) from (curveVelocity (I := I₄) γ_c 0 : V₄)) = 0
    rw [hp_c0]; intro hk; rw [hk]; exact hnn₀.2.2.1
  have hJ0_pos : 0 < g.form (γ_c 0) (J 0) (J 0) := by
    have hsp := W.spacelike x₀ _ hw_ne
    have hj : (J 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ (curveVelocity (I := I₂) γ_S 0) := hJ0
    revert hj
    change ∀ (_ : (J 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ (curveVelocity (I := I₂) γ_S 0)),
      0 < g.form (γ_c 0) (show TangentSpace I₄ (γ_c 0) from (J 0 : V₄))
        (show TangentSpace I₄ (γ_c 0) from (J 0 : V₄))
    rw [hp_c0]; intro hj; rw [hj]; exact hsp
  have hDJ_pos : 0 < g.form (γ_c s_foc) (Jacobi.alongRate D γ_c J s_foc)
      (Jacobi.alongRate D γ_c J s_foc) :=
    no_tangential_covDeriv_at_focal g D hcompat ht hs hoJ hordJ hgeo_c h0_dom hk0_ne hk0_null
      hjac hJ0_pos hs_foc_dom hfoc' (horth_J s_foc hs_foc_dom).2
  obtain ⟨hU_sh_open, hα_sh_sm, hα_sh_0, hfut, hJ_sh_eq, _, h2nd_pair⟩ :=
    shifted_variation_second_order D hcompat ht hs W hν_nn hγS_maps (rfl : β = _) hvar hgauss μ
  let φ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 - μ * z.2, z.2)
  let U_sh : Set (ℝ × ℝ) := φ ⁻¹' Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε)
  let α_sh : ℝ × ℝ → M := α ∘ φ
  let J_sh : (s : ℝ) → TangentSpace I₄ (γ_c s) :=
    fun s => curveVelocity (I := I₄) (fun ε => α_sh (s, ε)) 0
  change IsOpen U_sh at hU_sh_open
  change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α_sh U_sh at hα_sh_sm
  change ∀ s : ℝ, α_sh (s, 0) = γ_c s at hα_sh_0
  change ∀ z ∈ U_sh, 0 < z.1 - μ * z.2 → α_sh z ∈ T.causalFuture (Set.range W.ι) at hfut
  change ∀ s : ℝ, (s, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) →
    J_sh s = J s - μ • curveVelocity (I := I₄) γ_c s at hJ_sh_eq
  change ∀ s : ℝ, (s, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) →
    g.form (γ_c s) (curveVelocity (I := I₄) γ_c s)
      (Jacobi.alongRate D (fun u => α_sh (s, u))
        (curveVelocity (I := I₄) (fun u => α_sh (s, u))) 0) =
    -g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s) at h2nd_pair
  have hdom_sh : ∀ s ∈ J_dom, (s, (0 : ℝ)) ∈ U_sh := by
    intro s hs_m
    change (s - μ * 0, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε)
    rw [mul_zero, sub_zero]
    rw [← hdom_eq] at hs_m
    exact hs_m
  have hJ_sh_foc : J_sh s_foc = 0 := by
    have hs_U : (s_foc, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) := by
      rw [← hdom_eq] at hs_foc_dom; exact hs_foc_dom
    rw [hJ_sh_eq s_foc hs_U, hfoc', sub_self]
  have hJ_sh_sm : Jacobi.SmoothOn γ_c J_sh J_dom := by
    have hA_on : Jacobi.SmoothOn γ_c (curveVelocity (I := I₄) γ_c) J_dom := fun s hs_m => by
      apply ContMDiffAt.contMDiffWithinAt
      unfold Jacobi.fieldLift
      have h := tangentLift_smoothAt (hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_m))
      rw [modelWithCornersSelf_prod] at h
      exact h
    have hdiff_sm : Jacobi.SmoothOn γ_c (J + (-μ) • curveVelocity (I := I₄) γ_c) J_dom :=
      fun s hs_m =>
        (Jacobi.smoothAt_add (hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_m))
          (hjac.1.contMDiffAt (hoJ.mem_nhds hs_m))
          (Jacobi.smoothAt_smul (-μ) (hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_m))
            (hA_on.contMDiffAt (hoJ.mem_nhds hs_m)))).contMDiffWithinAt
    refine hdiff_sm.congr fun s hs_m => ?_
    have hs_U : (s, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) := by
      rw [← hdom_eq] at hs_m; exact hs_m
    exact congrArg (TotalSpace.mk' V₄ (γ_c s))
      (by change (J_sh s : V₄) = (J s + (-μ) • curveVelocity (I := I₄) γ_c s : V₄)
          rw [hJ_sh_eq s hs_U, neg_smul, sub_eq_add_neg])
  have hDJ_sh_eq : ∀ s ∈ J_dom, Jacobi.alongRate D γ_c J_sh s = Jacobi.alongRate D γ_c J s := by
    intro s hs_m
    have hev : ∀ᶠ r in 𝓝 s,
        (J_sh r : V₄) = (J + (-μ) • curveVelocity (I := I₄) γ_c) r := by
      filter_upwards [hoJ.mem_nhds hs_m] with r hr
      have hr_U : (r, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) := by
        rw [← hdom_eq] at hr; exact hr
      change (J_sh r : V₄) = (J r + (-μ) • curveVelocity (I := I₄) γ_c r : V₄)
      rw [hJ_sh_eq r hr_U, neg_smul, sub_eq_add_neg]
    have h1 := Jacobi.alongRate_congr_germ D (Filter.EventuallyEq.rfl : γ_c =ᶠ[𝓝 s] γ_c) hev
    have hA_at : Jacobi.SmoothAt γ_c (curveVelocity (I := I₄) γ_c) s := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := tangentLift_smoothAt (hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_m))
      rw [modelWithCornersSelf_prod] at h
      exact h
    have h2 := Jacobi.alongRate_add D (hjac.1.contMDiffAt (hoJ.mem_nhds hs_m))
      (Jacobi.smoothAt_smul (-μ) (hgeo_c.1.contMDiffAt (hoJ.mem_nhds hs_m)) hA_at)
    have h3 := Jacobi.alongRate_smul D (-μ) hA_at
    rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo_c hoJ hs_m, smul_zero] at h3
    rw [h3, add_zero] at h2
    exact h1.trans h2
  have hDJ_sh_pos : 0 < g.form (γ_c s_foc) (Jacobi.alongRate D γ_c J_sh s_foc)
      (Jacobi.alongRate D γ_c J_sh s_foc) := by
    rw [hDJ_sh_eq s_foc hs_foc_dom]; exact hDJ_pos
  have horth_sh : ∀ s ∈ J_dom, g.form (γ_c s) (curveVelocity (I := I₄) γ_c s) (J_sh s) = 0 := by
    intro s hs_m
    have hs_U : (s, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) := by
      rw [← hdom_eq] at hs_m; exact hs_m
    rw [hJ_sh_eq s hs_U]
    obtain ⟨_, hk_null_s⟩ := null_geodesic_velocity_nonzero_and_null g D hcompat hs
      hoJ hordJ hgeo_c h0_dom hk0_ne hk0_null s hs_m
    have hJk : g.form (γ_c s) (curveVelocity (I := I₄) γ_c s) (J s) = 0 :=
      (g.symmetric _ _ _).trans (horth_J s hs_m).1
    simp only [map_sub, map_smul, smul_eq_mul, hJk, hk_null_s, mul_zero, sub_zero]
  have h2nd_sh : ∀ s ∈ J_dom,
      g.form (γ_c s) (curveVelocity (I := I₄) γ_c s)
        (Jacobi.alongRate D (fun u => α_sh (s, u))
          (curveVelocity (I := I₄) (fun u => α_sh (s, u))) 0) =
      -g.form (γ_c s) (Jacobi.alongRate D γ_c J_sh s) (J_sh s) := by
    intro s hs_m
    have hs_U : (s, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs β (Ioo (-δ_ε) δ_ε) := by
      rw [← hdom_eq] at hs_m; exact hs_m
    exact h2nd_pair s hs_U
  obtain ⟨τ, hτ_pos, hIcc_dom, q_plus, N_plus, hqp_eq, hqp_not_chron, hIcc_tgt, hsymm_γ,
      hk_plus_null, hk_plus_T_neg, hX_rad_sm, hX_rad_γ⟩ :=
    whitehead_radial_field_along_null_ray T D hcompat ht hs hnn₀.1 hnn₀.2.1 hnn₀.2.2.1
      hs_foc_pos hs_foc_lt hs₀_dom hq₀_not_chron
  rw [← hcent_eq] at hqp_eq hIcc_tgt hsymm_γ hk_plus_null hk_plus_T_neg hX_rad_γ
  subst hqp_eq
  exact shifted_null_variation_focal_contradiction T D hcompat hs hoJ hgeo_c hs_foc_pos hτ_pos
    hIcc_dom N_plus hqp_not_chron hIcc_tgt hsymm_γ hk_plus_null hk_plus_T_neg hX_rad_sm hX_rad_γ
    hU_sh_open hα_sh_sm hα_sh_0 hdom_sh hfut (fun _ => rfl) hJ_sh_sm hJ_sh_foc hDJ_sh_pos
    horth_sh h2nd_sh


/-! ### 4. Parallel-Screen Jacobi Focusing ODE and Two-Leg `gramDet2` Non-Expansion -/

/-- Linearity in the initial surface velocity `curveVelocity γ 0` of the covariant derivative
`Jacobi.alongRate D (ι ∘ γ) (fun ε => V (γ ε)) 0` for any smooth ambient vector section `V`
along a smooth map `ι : B → M`. -/
private lemma alongRate_pullback_linear
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    {ι : B → M} (hι : ContMDiff I₂ I₄ ∞ ι)
    {U_B : Set B} (hU_B : IsOpen U_B) {y₀ : B} (hy₀ : y₀ ∈ U_B)
    {V : (y : B) → TangentSpace I₄ (ι y)}
    (hV : ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun y => TotalSpace.mk' V₄ (ι y) (V y)) U_B)
    {γ₀ γ₁ γ_w : ℝ → B}
    (hγ₀ : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ₀ 0) (hγ₀_0 : γ₀ 0 = y₀)
    (hγ₁ : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ₁ 0) (hγ₁_0 : γ₁ 0 = y₀)
    (hγw : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ_w 0) (hγw_0 : γ_w 0 = y₀)
    {c₀ c₁ : ℝ}
    (hw_eq : id (α := V₂) (curveVelocity (I := I₂) γ_w 0) =
      c₀ • id (α := V₂) (curveVelocity (I := I₂) γ₀ 0) +
        c₁ • id (α := V₂) (curveVelocity (I := I₂) γ₁ 0)) :
    id (α := V₄) (Jacobi.alongRate D (ι ∘ γ_w) (fun ε => V (γ_w ε)) 0) =
      c₀ • id (α := V₄) (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => V (γ₀ ε)) 0) +
        c₁ • id (α := V₄) (Jacobi.alongRate D (ι ∘ γ₁) (fun ε => V (γ₁ ε)) 0) := by
  let p₀ := ι y₀
  let c := chartAt V₄ p₀
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀ : p₀ ∈ c.source := mem_chart_source V₄ p₀
  let e_B := chartAt V₂ y₀
  have he_B : e_B ∈ IsManifold.maximalAtlas I₂ ∞ B := IsManifold.chart_mem_maximalAtlas y₀
  have hy₀_src : y₀ ∈ e_B.source := mem_chart_source V₂ y₀
  let z₀ : V₂ := e_B y₀
  have hz₀_tgt : z₀ ∈ e_B.target := e_B.map_source hy₀_src
  have hz₀_symm : e_B.symm z₀ = y₀ := e_B.left_inv hy₀_src
  let G_V : B → V₄ := fun y => mvfderiv I₄ c (ι y) (V y)
  have hV_at : ContMDiffAt I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun y => TotalSpace.mk' V₄ (ι y) (V y)) y₀ :=
    hV.contMDiffAt (hU_B.mem_nhds hy₀)
  have hT : ContMDiffAt (𝓘(ℝ, V₄)).tangent (𝓘(ℝ, V₄)).tangent ∞
      (tangentMap I₄ I₄ c) (TotalSpace.mk' V₄ p₀ (V y₀)) :=
    (contMDiffAt_of_mem_maximalAtlas hc hp₀).contMDiffAt_tangentMap (by simp)
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) V₄ I₄).contMDiffAt
    (x := tangentMap I₄ I₄ c (TotalSpace.mk' V₄ p₀ (V y₀)))
  have hGV_at : ContMDiffAt I₂ I₄ ∞ G_V y₀ := h2.comp y₀ (hT.comp y₀ hV_at)
  let G_loc : V₂ → V₄ := fun z => G_V (e_B.symm z)
  let ι_loc : V₂ → V₄ := fun z => c (ι (e_B.symm z))
  have hsymm_at : ContMDiffAt I₂ I₂ ∞ e_B.symm z₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas he_B hz₀_tgt
  have hGloc_cd : ContDiffAt ℝ ∞ G_loc z₀ :=
    ((by rw [hz₀_symm]; exact hGV_at : ContMDiffAt I₂ I₄ ∞ G_V (e_B.symm z₀)).comp z₀
      hsymm_at).contDiffAt
  have hιloc_cd : ContDiffAt ℝ ∞ ι_loc z₀ :=
    (((by rw [hz₀_symm]; exact (contMDiffAt_of_mem_maximalAtlas hc hp₀).comp y₀ (hι y₀) :
        ContMDiffAt I₂ I₄ ∞ ((c : M → V₄) ∘ ι) (e_B.symm z₀))).comp z₀ hsymm_at).contDiffAt
  let Γ₀ := AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) c D p₀
  let L : V₂ →L[ℝ] V₄ :=
    fderiv ℝ G_loc z₀ + (Γ₀ (G_V y₀)).comp (fderiv ℝ ι_loc z₀)
  have h_eval : ∀ (γ : ℝ → B), ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ 0 → γ 0 = y₀ →
      mvfderiv I₄ c p₀
        (show TangentSpace I₄ p₀ from
          (Jacobi.alongRate D (ι ∘ γ) (fun ε => V (γ ε)) 0 : V₄)) =
      L (mvfderiv I₂ e_B y₀
        (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ 0 : V₂))) := by
    intro γ hγ hγ0
    have hιγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (ι ∘ γ) 0 :=
      ContMDiffAt.comp (g := ι) (f := γ) 0 (hι (γ 0)) hγ
    have hVγ_at : Jacobi.SmoothAt (ι ∘ γ) (fun ε => V (γ ε)) 0 := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      exact ContMDiffAt.comp (g := fun y => TotalSpace.mk' V₄ (ι y) (V y)) (f := γ) 0
        (by rw [hγ0]; exact hV_at) hγ
    have hp_γ : (ι ∘ γ) 0 ∈ c.source := by dsimp; rw [hγ0]; exact hp₀
    have hy_γ : γ 0 ∈ e_B.source := by rw [hγ0]; exact hy₀_src
    have hr := Jacobi.alongRate_chart D c hc hp_γ hιγ_at hVγ_at
    let ξ : V₂ := mvfderiv I₂ e_B y₀
      (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ 0 : V₂))
    have hd_eB : HasDerivAt (fun ε => e_B (γ ε)) ξ 0 := by
      have hd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he_B hy_γ) hγ
      change HasDerivAt (fun ε => e_B (γ ε)) (chartVelocity e_B γ 0) 0 at hd
      have hξ_eq : chartVelocity e_B γ 0 = ξ := by
        unfold chartVelocity
        dsimp only [ξ]
        revert hγ0; generalize γ 0 = y_pt; intro hγ0; subst hγ0; rfl
      rwa [hξ_eq] at hd
    have hev_G : chartField c (ι ∘ γ) (fun ε => V (γ ε)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε => G_loc (e_B (γ ε)) := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (e_B.open_source.mem_nhds hy_γ)]
        with ε hε_src
      change G_V (γ ε) = G_V (e_B.symm (e_B (γ ε)))
      rw [e_B.left_inv hε_src]
    have hd_G : deriv (chartField c (ι ∘ γ) (fun ε => V (γ ε))) 0 =
        fderiv ℝ G_loc z₀ ξ := by
      rw [hev_G.deriv_eq]
      have hz_eq : e_B (γ 0) = z₀ := by dsimp [z₀]; rw [hγ0]
      have hG_diff : DifferentiableAt ℝ G_loc (e_B (γ 0)) := by
        rw [hz_eq]; exact hGloc_cd.differentiableAt (by simp)
      have hcomp := (hG_diff.hasFDerivAt.comp_hasDerivAt 0 hd_eB).deriv
      rwa [hz_eq] at hcomp
    have hev_ι : (fun ε => c ((ι ∘ γ) ε)) =ᶠ[𝓝 (0 : ℝ)] (ι_loc ∘ fun ε => e_B (γ ε)) := by
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (e_B.open_source.mem_nhds hy_γ)]
        with ε hε_src
      change c (ι (γ ε)) = c (ι (e_B.symm (e_B (γ ε))))
      rw [e_B.left_inv hε_src]
    have hcv_eq : chartVelocity c (ι ∘ γ) 0 = fderiv ℝ ι_loc z₀ ξ := by
      have hd_c := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp_γ) hιγ_at
      have hz_eq : e_B (γ 0) = z₀ := by dsimp [z₀]; rw [hγ0]
      have hι_diff : DifferentiableAt ℝ ι_loc (e_B (γ 0)) := by
        rw [hz_eq]; exact hιloc_cd.differentiableAt (by simp)
      have hcomp := (hι_diff.hasFDerivAt.comp_hasDerivAt 0 hd_eB).congr_of_eventuallyEq hev_ι
      rw [hz_eq] at hcomp
      exact hd_c.unique hcomp
    have hLHS : mvfderiv I₄ c p₀
        (show TangentSpace I₄ p₀ from
          (Jacobi.alongRate D (ι ∘ γ) (fun ε => V (γ ε)) 0 : V₄)) =
        chartField c (ι ∘ γ) (Jacobi.alongRate D (ι ∘ γ) (fun ε => V (γ ε))) 0 := by
      unfold chartField
      have hp_eq : (ι ∘ γ) 0 = p₀ := by dsimp [p₀]; rw [hγ0]
      revert hp_eq
      generalize hq : (ι ∘ γ) 0 = q_pt
      intro hp_eq; subst hp_eq; rfl
    have hcf0 : chartField c (ι ∘ γ) (fun ε => V (γ ε)) 0 = G_V y₀ := by
      change G_V (γ 0) = G_V y₀; rw [hγ0]
    have hΓ_eq : AtlasChart.connectionSymbol (Module.finBasis ℝ V₄) c D ((ι ∘ γ) 0) = Γ₀ := by
      dsimp [Γ₀, p₀]; rw [hγ0]
    rw [hLHS, hr, hd_G, hcf0, hcv_eq, hΓ_eq]
    rfl
  have hew := h_eval γ_w hγw hγw_0
  have he0 := h_eval γ₀ hγ₀ hγ₀_0
  have he1 := h_eval γ₁ hγ₁ hγ₁_0
  have hlin_ξ : mvfderiv I₂ e_B y₀
      (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ_w 0 : V₂)) =
    c₀ • mvfderiv I₂ e_B y₀ (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ₀ 0 : V₂)) +
      c₁ • mvfderiv I₂ e_B y₀ (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ₁ 0 : V₂)) := by
    have h : (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ_w 0 : V₂)) =
        c₀ • (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ₀ 0 : V₂)) +
          c₁ • (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ₁ 0 : V₂)) := hw_eq
    rw [h, map_add, map_smul, map_smul]
  have hcomb : mvfderiv I₄ c p₀
      (show TangentSpace I₄ p₀ from
        (Jacobi.alongRate D (ι ∘ γ_w) (fun ε => V (γ_w ε)) 0 : V₄)) =
    mvfderiv I₄ c p₀
      (c₀ • (show TangentSpace I₄ p₀ from
          (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => V (γ₀ ε)) 0 : V₄)) +
        c₁ • (show TangentSpace I₄ p₀ from
          (Jacobi.alongRate D (ι ∘ γ₁) (fun ε => V (γ₁ ε)) 0 : V₄))) := by
    rw [hew, hlin_ξ, map_add, map_smul, map_smul, ← he0, ← he1, map_add, map_smul, map_smul]
  exact congrArg (fun v : TangentSpace I₄ p₀ => (v : V₄))
    ((AtlasChart.deriv_invertible c hc hp₀).injective hcomb)

/-- Symmetry and second-fundamental-form pairing identity for any smooth normal section `ν` along
a smooth `2`-surface map `ι : B → M` under a compatible torsion-free connection `D`. -/
private lemma normal_weingarten_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {B : Type*} [TopologicalSpace B] [ChartedSpace V₂ B] [IsManifold I₂ ∞ B]
    {ι : B → M} (hι : ContMDiff I₂ I₄ ∞ ι)
    {e_B : OpenPartialHomeomorph B V₂} (he_B : e_B ∈ IsManifold.maximalAtlas I₂ ∞ B)
    {U_B : Set B} (hU_B : IsOpen U_B) (hsub_B : U_B ⊆ e_B.source)
    {y₀ : B} (hy₀ : y₀ ∈ U_B)
    {ν : (y : B) → TangentSpace I₄ (ι y)}
    (hν_sm : ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun y => TotalSpace.mk' V₄ (ι y) (ν y)) U_B)
    (hν_orth : ∀ y ∈ U_B, ∀ w : TangentSpace I₂ y,
      g.form (ι y) (mfderiv I₂ I₄ ι y w) (ν y) = 0)
    (u₀ u₁ : TangentSpace I₂ y₀) :
    let γ₀ := surfaceChartCurve e_B y₀ u₀
    let γ₁ := surfaceChartCurve e_B y₀ u₁
    g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₀)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₁) (fun ε => ν (γ₁ ε)) 0 : V₄)) =
      g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₁)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 : V₄)) ∧
    g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₀)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 : V₄)) =
      -g.form (ι y₀) (ν y₀)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₀) (curveVelocity (I := I₄) (ι ∘ γ₀)) 0 : V₄)) := by
  intro γ₀ γ₁
  have hy₀_src : y₀ ∈ e_B.source := hsub_B hy₀
  let ξ₀ : V₂ := mvfderiv I₂ e_B y₀ u₀
  let ξ₁ : V₂ := mvfderiv I₂ e_B y₀ u₁
  let L_aff : ℝ × ℝ → V₂ := fun z => e_B y₀ + z.1 • ξ₀ + z.2 • ξ₁
  have hL_sm : ContDiff ℝ ∞ L_aff :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  let V_tgt : Set V₂ := e_B.target ∩ e_B.symm ⁻¹' (U_B ∩ e_B.source)
  have hV_open : IsOpen V_tgt :=
    e_B.continuousOn_symm.isOpen_inter_preimage e_B.open_target (hU_B.inter e_B.open_source)
  have h00_V : L_aff (0, 0) ∈ V_tgt := by
    have hL00 : L_aff (0, 0) = e_B y₀ := by dsimp [L_aff]; simp
    rw [hL00]
    exact ⟨e_B.map_source hy₀_src,
      show e_B.symm (e_B y₀) ∈ U_B ∩ e_B.source by
        rw [e_B.left_inv hy₀_src]; exact ⟨hy₀, hy₀_src⟩⟩
  let O_2 : Set (ℝ × ℝ) := L_aff ⁻¹' V_tgt
  have hO2_open : IsOpen O_2 := hV_open.preimage hL_sm.continuous
  have h00_O2 : ((0 : ℝ), (0 : ℝ)) ∈ O_2 := h00_V
  let Ψ_B : ℝ × ℝ → B := fun z => e_B.symm (L_aff z)
  have hΨ_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₂ ∞ Ψ_B O_2 := fun z hz =>
    ((contMDiffAt_symm_of_mem_maximalAtlas he_B hz.1).comp z
      hL_sm.contDiffAt.contMDiffAt).contMDiffWithinAt
  have hΨ_maps : ∀ z ∈ O_2, Ψ_B z ∈ U_B ∩ e_B.source := fun z hz => hz.2
  have hΨ_00 : Ψ_B (0, 0) = y₀ := by
    dsimp [Ψ_B, L_aff]; simp [e_B.left_inv hy₀_src]
  have hΨ_t0 : ∀ t₀ : ℝ, Ψ_B (t₀, 0) = γ₀ t₀ := fun t₀ => by
    dsimp [Ψ_B, L_aff, γ₀, surfaceChartCurve, ξ₀]; simp
  have hΨ_t1 : ∀ t₁ : ℝ, Ψ_B (0, t₁) = γ₁ t₁ := fun t₁ => by
    dsimp [Ψ_B, L_aff, γ₁, surfaceChartCurve, ξ₁]; simp
  let α_B : ℝ × ℝ → M := ι ∘ Ψ_B
  have hα_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α_B O_2 := hι.comp_contMDiffOn hΨ_sm
  obtain ⟨δ₀, hδ₀, hγ₀_maps, hγ₀_sm, hγ₀_0_raw, hγ₀_vel_raw⟩ :=
    surfaceChartCurve_spec he_B hU_B hy₀ hy₀_src u₀
  obtain ⟨δ₁, hδ₁, hγ₁_maps, hγ₁_sm, hγ₁_0_raw, hγ₁_vel_raw⟩ :=
    surfaceChartCurve_spec he_B hU_B hy₀ hy₀_src u₁
  have hγ₀_0 : γ₀ 0 = y₀ := hγ₀_0_raw
  have hγ₀_vel : curveVelocity (I := I₂) γ₀ 0 = u₀ := hγ₀_vel_raw
  have hγ₁_0 : γ₁ 0 = y₀ := hγ₁_0_raw
  have hγ₁_vel : curveVelocity (I := I₂) γ₁ 0 = u₁ := hγ₁_vel_raw
  -- Velocity of `ι ∘ γ_a` at `0`
  let one_r : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hvel_ι0 : (curveVelocity (I := I₄) (ι ∘ γ₀) 0 : V₄) = mfderiv I₂ I₄ ι y₀ u₀ := by
    have h0_I : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_neg_of_pos hδ₀, hδ₀⟩
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := ι) (f := γ₀) 0
      ((hι (γ₀ 0)).mdifferentiableAt (by simp))
      ((hγ₀_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)).mdifferentiableAt (by simp)) one_r
    have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ₀ 0 one_r =
        (show TangentSpace I₂ (γ₀ 0) from (u₀ : V₂)) := hγ₀_vel
    change (mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ γ₀) 0 one_r : V₄) = _
    rw [hc, hv]
    revert hγ₀_0; generalize γ₀ 0 = z_pt; intro hpt; subst hpt; rfl
  have hvel_ι1 : (curveVelocity (I := I₄) (ι ∘ γ₁) 0 : V₄) = mfderiv I₂ I₄ ι y₀ u₁ := by
    have h0_I : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_neg_of_pos hδ₁, hδ₁⟩
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := ι) (f := γ₁) 0
      ((hι (γ₁ 0)).mdifferentiableAt (by simp))
      ((hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)).mdifferentiableAt (by simp)) one_r
    have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ₁ 0 one_r =
        (show TangentSpace I₂ (γ₁ 0) from (u₁ : V₂)) := hγ₁_vel
    change (mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ γ₁) 0 one_r : V₄) = _
    rw [hc, hv]
    revert hγ₁_0; generalize γ₁ 0 = z_pt; intro hpt; subst hpt; rfl
  -- Part 2 first: 1-parameter differentiation along `ι ∘ γ₀`
  have h_diag : g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₀)
      (show TangentSpace I₄ (ι y₀) from
        (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 : V₄)) =
    -g.form (ι y₀) (ν y₀)
      (show TangentSpace I₄ (ι y₀) from
        (Jacobi.alongRate D (ι ∘ γ₀) (curveVelocity (I := I₄) (ι ∘ γ₀)) 0 : V₄)) := by
    have h0_I : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_neg_of_pos hδ₀, hδ₀⟩
    have hγ₀_at := hγ₀_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)
    have hιγ₀_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (ι ∘ γ₀) 0 := (hι (γ₀ 0)).comp 0 hγ₀_at
    have hV_vel : Jacobi.SmoothAt (ι ∘ γ₀) (curveVelocity (I := I₄) (ι ∘ γ₀)) 0 := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := tangentLift_smoothAt hιγ₀_at
      rw [modelWithCornersSelf_prod] at h; exact h
    have hν_γ₀ : Jacobi.SmoothAt (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      exact ContMDiffAt.comp (g := fun y => TotalSpace.mk' V₄ (ι y) (ν y)) (f := γ₀) 0
        (by rw [hγ₀_0]; exact hν_sm.contMDiffAt (hU_B.mem_nhds hy₀)) hγ₀_at
    have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hιγ₀_at hV_vel hν_γ₀
    have hev0 : (fun ε => g.form ((ι ∘ γ₀) ε) (curveVelocity (I := I₄) (ι ∘ γ₀) ε) (ν (γ₀ ε))) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_I] with ε hε
      have hγ_ε := hγ₀_sm.contMDiffAt (isOpen_Ioo.mem_nhds hε)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
        (g := ι) (f := γ₀) ε
        ((hι (γ₀ ε)).mdifferentiableAt (by simp))
        (hγ_ε.mdifferentiableAt (by simp)) (1 : ℝ)
      unfold curveVelocity
      change g.form (ι (γ₀ ε)) (mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ γ₀) ε (1 : ℝ)) (ν (γ₀ ε)) = 0
      rw [hc]
      exact hν_orth (γ₀ ε) (hγ₀_maps ε hε).1 _
    have hsum0 := hm.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
    have hp0 : (ι ∘ γ₀) 0 = ι y₀ := congrArg ι hγ₀_0
    have hterm1 : g.form ((ι ∘ γ₀) 0)
        (Jacobi.alongRate D (ι ∘ γ₀) (curveVelocity (I := I₄) (ι ∘ γ₀)) 0) (ν (γ₀ 0)) =
      g.form (ι y₀) (ν y₀)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₀) (curveVelocity (I := I₄) (ι ∘ γ₀)) 0 : V₄)) := by
      rw [g.symmetric]
      change g.form ((ι ∘ γ₀) 0) (show TangentSpace I₄ ((ι ∘ γ₀) 0) from id (α := V₄) (ν (γ₀ 0)))
        (show TangentSpace I₄ ((ι ∘ γ₀) 0) from
          (Jacobi.alongRate D (ι ∘ γ₀) (curveVelocity (I := I₄) (ι ∘ γ₀)) 0 : V₄)) = _
      have hν0 : id (α := V₄) (ν (γ₀ 0)) = id (α := V₄) (ν y₀) := by rw [hγ₀_0]
      rw [hν0]
      revert hp0; generalize (ι ∘ γ₀) 0 = q_pt; intro hp0; subst hp0; rfl
    have hterm2 : g.form ((ι ∘ γ₀) 0) (curveVelocity (I := I₄) (ι ∘ γ₀) 0)
        (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0) =
      g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₀)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 : V₄)) := by
      change g.form ((ι ∘ γ₀) 0)
        (show TangentSpace I₄ ((ι ∘ γ₀) 0) from (curveVelocity (I := I₄) (ι ∘ γ₀) 0 : V₄))
        (show TangentSpace I₄ ((ι ∘ γ₀) 0) from
          (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 : V₄)) = _
      rw [hvel_ι0]
      revert hp0; generalize (ι ∘ γ₀) 0 = q_pt; intro hp0; subst hp0; rfl
    rw [hterm1, hterm2] at hsum0
    linarith
  refine ⟨?_, h_diag⟩
  -- Part 1: mixed symmetry via `alongRate_comm_of_torsion_free` on `α_B`
  let η₁ : ℝ → M := fun t₁ => α_B (0, t₁)
  let X₁ : (t₁ : ℝ) → TangentSpace I₄ (η₁ t₁) :=
    fun t₁ => curveVelocity (I := I₄) (fun t₀ => α_B (t₀, t₁)) 0
  let N₁ : (t₁ : ℝ) → TangentSpace I₄ (η₁ t₁) := fun t₁ => ν (Ψ_B (0, t₁))
  let η₀ : ℝ → M := fun t₀ => α_B (t₀, 0)
  let X₀ : (t₀ : ℝ) → TangentSpace I₄ (η₀ t₀) :=
    fun t₀ => curveVelocity (I := I₄) (fun t₁ => α_B (t₀, t₁)) 0
  let N₀ : (t₀ : ℝ) → TangentSpace I₄ (η₀ t₀) := fun t₀ => ν (Ψ_B (t₀, 0))
  have hη₁_eq : η₁ = ι ∘ γ₁ := funext fun t₁ => congrArg ι (hΨ_t1 t₁)
  have hη₀_eq : η₀ = ι ∘ γ₀ := funext fun t₀ => congrArg ι (hΨ_t0 t₀)
  have hη₁_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η₁ 0 :=
    ContMDiffAt.comp (f := fun t₁ : ℝ => ((0 : ℝ), t₁)) 0
      (hα_sm.contMDiffAt (hO2_open.mem_nhds h00_O2))
      (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt
  have hη₀_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ η₀ 0 :=
    ContMDiffAt.comp (f := fun t₀ : ℝ => (t₀, (0 : ℝ))) 0
      (hα_sm.contMDiffAt (hO2_open.mem_nhds h00_O2))
      ((contDiffAt_id (x := (0 : ℝ))).prodMk contDiffAt_const).contMDiffAt
  have hN₁_at : Jacobi.SmoothAt η₁ N₁ 0 := by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    exact ContMDiffAt.comp (g := fun y => TotalSpace.mk' V₄ (ι y) (ν y)) (f := fun t₁ => Ψ_B (0, t₁)) 0
      (by rw [hΨ_00]; exact hν_sm.contMDiffAt (hU_B.mem_nhds hy₀))
      (ContMDiffAt.comp (f := fun t₁ : ℝ => ((0 : ℝ), t₁)) 0
        (hΨ_sm.contMDiffAt (hO2_open.mem_nhds h00_O2))
        (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt)
  have hN₀_at : Jacobi.SmoothAt η₀ N₀ 0 := by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    exact ContMDiffAt.comp (g := fun y => TotalSpace.mk' V₄ (ι y) (ν y)) (f := fun t₀ => Ψ_B (t₀, 0)) 0
      (by rw [hΨ_00]; exact hν_sm.contMDiffAt (hU_B.mem_nhds hy₀))
      (ContMDiffAt.comp (f := fun t₀ : ℝ => (t₀, (0 : ℝ))) 0
        (hΨ_sm.contMDiffAt (hO2_open.mem_nhds h00_O2))
        ((contDiffAt_id (x := (0 : ℝ))).prodMk contDiffAt_const).contMDiffAt)
  have hX₁_at : Jacobi.SmoothAt η₁ X₁ 0 := by
    let c := chartAt V₄ (η₁ 0)
    have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp : η₁ 0 ∈ c.source := mem_chart_source V₄ _
    apply Jacobi.smoothAt_of_chartField hη₁_at
    let O_c : Set (ℝ × ℝ) := O_2 ∩ α_B ⁻¹' c.source
    have hO_c : IsOpen O_c := hα_sm.continuousOn.isOpen_inter_preimage hO2_open c.open_source
    let F_c : ℝ × ℝ → V₄ := fun z => c (α_B z)
    have hF_sm : ContDiffOn ℝ ∞ F_c O_c := fun z hz =>
      ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
        (hα_sm.contMDiffAt (hO2_open.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
    have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F_c z) (0, 0) :=
      (hF_sm.contDiffAt (hO_c.mem_nhds ⟨h00_O2, hp⟩)).fderiv_right (by simp)
    have hcd : ContDiffAt ℝ ∞ (fun t₁ => fderiv ℝ F_c (0, t₁) ((1 : ℝ), (0 : ℝ))) 0 :=
      (ContDiffAt.comp (f := fun t₁ : ℝ => ((0 : ℝ), t₁)) (g := fun z => fderiv ℝ F_c z) 0 hF_d1
        (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ))))).clm_apply contDiffAt_const
    apply hcd.congr_of_eventuallyEq
    have hmem : {t₁ : ℝ | ((0 : ℝ), t₁) ∈ O_c} ∈ 𝓝 (0 : ℝ) :=
      (hO_c.preimage (continuous_const.prodMk continuous_id)).mem_nhds ⟨h00_O2, hp⟩
    filter_upwards [hmem] with t₁ ht₁
    have hline : HasDerivAt (fun t₀ : ℝ => (t₀, t₁)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t₁)
    have hsl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun t₀ => α_B (t₀, t₁)) 0 :=
      ContMDiffAt.comp (f := fun t₀ : ℝ => (t₀, t₁)) 0
        (hα_sm.contMDiffAt (hO2_open.mem_nhds ht₁.1))
        ((contDiffAt_id (x := (0 : ℝ))).prodMk contDiffAt_const).contMDiffAt
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
      (g := (c : M → V₄)) (f := fun t₀ => α_B (t₀, t₁)) 0
      ((contMDiffAt_of_mem_maximalAtlas hc ht₁.2).mdifferentiableAt (by simp))
      (hsl.mdifferentiableAt (by simp)) (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun t₀ => α_B (t₀, t₁)) 0 (1 : ℝ) =
        fderiv ℝ F_c (0, t₁) ((1 : ℝ), (0 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      exact (((hF_sm.contDiffAt (hO_c.mem_nhds ht₁)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline).deriv
    exact h1.symm.trans h2
  have hX₀_at : Jacobi.SmoothAt η₀ X₀ 0 := by
    let c := chartAt V₄ (η₀ 0)
    have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp : η₀ 0 ∈ c.source := mem_chart_source V₄ _
    apply Jacobi.smoothAt_of_chartField hη₀_at
    let O_c : Set (ℝ × ℝ) := O_2 ∩ α_B ⁻¹' c.source
    have hO_c : IsOpen O_c := hα_sm.continuousOn.isOpen_inter_preimage hO2_open c.open_source
    let F_c : ℝ × ℝ → V₄ := fun z => c (α_B z)
    have hF_sm : ContDiffOn ℝ ∞ F_c O_c := fun z hz =>
      ((contMDiffAt_of_mem_maximalAtlas hc hz.2).comp z
        (hα_sm.contMDiffAt (hO2_open.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
    have hF_d1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F_c z) (0, 0) :=
      (hF_sm.contDiffAt (hO_c.mem_nhds ⟨h00_O2, hp⟩)).fderiv_right (by simp)
    have hcd : ContDiffAt ℝ ∞ (fun t₀ => fderiv ℝ F_c (t₀, 0) ((0 : ℝ), (1 : ℝ))) 0 :=
      (ContDiffAt.comp (f := fun t₀ : ℝ => (t₀, (0 : ℝ))) (g := fun z => fderiv ℝ F_c z) 0 hF_d1
        ((contDiffAt_id (x := (0 : ℝ))).prodMk contDiffAt_const)).clm_apply contDiffAt_const
    apply hcd.congr_of_eventuallyEq
    have hmem : {t₀ : ℝ | (t₀, (0 : ℝ)) ∈ O_c} ∈ 𝓝 (0 : ℝ) :=
      (hO_c.preimage (continuous_id.prodMk continuous_const)).mem_nhds ⟨h00_O2, hp⟩
    filter_upwards [hmem] with t₀ ht₀
    have hline : HasDerivAt (fun t₁ : ℝ => (t₀, t₁)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t₀).prodMk (hasDerivAt_id (0 : ℝ))
    have hsl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun t₁ => α_B (t₀, t₁)) 0 :=
      ContMDiffAt.comp (f := fun t₁ : ℝ => (t₀, t₁)) 0
        (hα_sm.contMDiffAt (hO2_open.mem_nhds ht₀.1))
        (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
      (g := (c : M → V₄)) (f := fun t₁ => α_B (t₀, t₁)) 0
      ((contMDiffAt_of_mem_maximalAtlas hc ht₀.2).mdifferentiableAt (by simp))
      (hsl.mdifferentiableAt (by simp)) (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((c : M → V₄) ∘ fun t₁ => α_B (t₀, t₁)) 0 (1 : ℝ) =
        fderiv ℝ F_c (t₀, 0) ((0 : ℝ), (1 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      exact (((hF_sm.contDiffAt (hO_c.mem_nhds ht₀)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hline).deriv
    exact h1.symm.trans h2
  have hm₁ := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hη₁_at hX₁_at hN₁_at
  have hm₀ := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hη₀_at hX₀_at hN₀_at
  have hev₁ : (fun t₁ => g.form (η₁ t₁) (X₁ t₁) (N₁ t₁)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hmem : {t₁ : ℝ | ((0 : ℝ), t₁) ∈ O_2} ∈ 𝓝 (0 : ℝ) :=
      (hO2_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds h00_O2
    filter_upwards [hmem] with t₁ ht₁
    have hsl : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ (fun t₀ => Ψ_B (t₀, t₁)) 0 :=
      ContMDiffAt.comp (f := fun t₀ : ℝ => (t₀, t₁)) 0
        (hΨ_sm.contMDiffAt (hO2_open.mem_nhds ht₁))
        ((contDiffAt_id (x := (0 : ℝ))).prodMk contDiffAt_const).contMDiffAt
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := ι) (f := fun t₀ => Ψ_B (t₀, t₁)) 0
      ((hι (Ψ_B (0, t₁))).mdifferentiableAt (by simp))
      (hsl.mdifferentiableAt (by simp)) (1 : ℝ)
    dsimp only [X₁, N₁, η₁, α_B]
    unfold curveVelocity
    change g.form (ι (Ψ_B (0, t₁)))
      (mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ fun t₀ => Ψ_B (t₀, t₁)) 0 (1 : ℝ)) (ν (Ψ_B (0, t₁))) = 0
    rw [hc]
    exact hν_orth (Ψ_B (0, t₁)) (hΨ_maps (0, t₁) ht₁).1 _
  have hev₀ : (fun t₀ => g.form (η₀ t₀) (X₀ t₀) (N₀ t₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hmem : {t₀ : ℝ | (t₀, (0 : ℝ)) ∈ O_2} ∈ 𝓝 (0 : ℝ) :=
      (hO2_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds h00_O2
    filter_upwards [hmem] with t₀ ht₀
    have hsl : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ (fun t₁ => Ψ_B (t₀, t₁)) 0 :=
      ContMDiffAt.comp (f := fun t₁ : ℝ => (t₀, t₁)) 0
        (hΨ_sm.contMDiffAt (hO2_open.mem_nhds ht₀))
        (contDiffAt_const.prodMk (contDiffAt_id (x := (0 : ℝ)))).contMDiffAt
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := ι) (f := fun t₁ => Ψ_B (t₀, t₁)) 0
      ((hι (Ψ_B (t₀, 0))).mdifferentiableAt (by simp))
      (hsl.mdifferentiableAt (by simp)) (1 : ℝ)
    dsimp only [X₀, N₀, η₀, α_B]
    unfold curveVelocity
    change g.form (ι (Ψ_B (t₀, 0)))
      (mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ fun t₁ => Ψ_B (t₀, t₁)) 0 (1 : ℝ)) (ν (Ψ_B (t₀, 0))) = 0
    rw [hc]
    exact hν_orth (Ψ_B (t₀, 0)) (hΨ_maps (t₀, 0) ht₀).1 _
  have hs₁ := hm₁.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev₁)
  have hs₀ := hm₀.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev₀)
  have hcomm := alongRate_comm_of_torsion_free D ht hO2_open h00_O2 hα_sm
  change Jacobi.alongRate D η₀ X₀ 0 = Jacobi.alongRate D η₁ X₁ 0 at hcomm
  have hDN₁ : (Jacobi.alongRate D η₁ N₁ 0 : V₄) =
      Jacobi.alongRate D (ι ∘ γ₁) (fun ε => ν (γ₁ ε)) 0 :=
    Jacobi.alongRate_congr_germ (t := (0 : ℝ)) D (Filter.EventuallyEq.of_eq hη₁_eq)
      (Filter.Eventually.of_forall fun t₁ => by dsimp only [N₁]; rw [hΨ_t1 t₁])
  have hDN₀ : (Jacobi.alongRate D η₀ N₀ 0 : V₄) =
      Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 :=
    Jacobi.alongRate_congr_germ (t := (0 : ℝ)) D (Filter.EventuallyEq.of_eq hη₀_eq)
      (Filter.Eventually.of_forall fun t₀ => by dsimp only [N₀]; rw [hΨ_t0 t₀])
  have hX₁_0 : (X₁ 0 : V₄) = mfderiv I₂ I₄ ι y₀ u₀ := by
    have heq : (fun t₀ => α_B (t₀, 0)) = ι ∘ γ₀ := funext fun t₀ => congrArg ι (hΨ_t0 t₀)
    dsimp only [X₁]; rw [heq]; exact hvel_ι0
  have hX₀_0 : (X₀ 0 : V₄) = mfderiv I₂ I₄ ι y₀ u₁ := by
    have heq : (fun t₁ => α_B (0, t₁)) = ι ∘ γ₁ := funext fun t₁ => congrArg ι (hΨ_t1 t₁)
    dsimp only [X₀]; rw [heq]; exact hvel_ι1
  have hp_α00 : α_B (0, 0) = ι y₀ := congrArg ι hΨ_00
  have hN₁_0 : (N₁ 0 : V₄) = ν y₀ := by dsimp only [N₁]; rw [hΨ_00]
  have hN₀_0 : (N₀ 0 : V₄) = ν y₀ := by dsimp only [N₀]; rw [hΨ_00]
  have ht₁_1 : g.form (η₁ 0) (Jacobi.alongRate D η₁ X₁ 0) (N₁ 0) =
      g.form (ι y₀) (show TangentSpace I₄ (ι y₀) from (Jacobi.alongRate D η₀ X₀ 0 : V₄)) (ν y₀) := by
    rw [← hcomm]
    change g.form (α_B (0, 0))
      (show TangentSpace I₄ (α_B (0, 0)) from (Jacobi.alongRate D η₀ X₀ 0 : V₄))
      (show TangentSpace I₄ (α_B (0, 0)) from (N₁ 0 : V₄)) = _
    rw [hN₁_0]
    revert hp_α00; generalize α_B (0, 0) = q_pt; intro hp_α00; subst hp_α00; rfl
  have ht₀_1 : g.form (η₀ 0) (Jacobi.alongRate D η₀ X₀ 0) (N₀ 0) =
      g.form (ι y₀) (show TangentSpace I₄ (ι y₀) from (Jacobi.alongRate D η₀ X₀ 0 : V₄)) (ν y₀) := by
    change g.form (α_B (0, 0))
      (show TangentSpace I₄ (α_B (0, 0)) from (Jacobi.alongRate D η₀ X₀ 0 : V₄))
      (show TangentSpace I₄ (α_B (0, 0)) from (N₀ 0 : V₄)) = _
    rw [hN₀_0]
    revert hp_α00; generalize α_B (0, 0) = q_pt; intro hp_α00; subst hp_α00; rfl
  have ht₁_2 : g.form (η₁ 0) (X₁ 0) (Jacobi.alongRate D η₁ N₁ 0) =
      g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₀)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₁) (fun ε => ν (γ₁ ε)) 0 : V₄)) := by
    change g.form (α_B (0, 0)) (show TangentSpace I₄ (α_B (0, 0)) from (X₁ 0 : V₄))
      (show TangentSpace I₄ (α_B (0, 0)) from (Jacobi.alongRate D η₁ N₁ 0 : V₄)) = _
    rw [hX₁_0, hDN₁]
    revert hp_α00; generalize α_B (0, 0) = q_pt; intro hp_α00; subst hp_α00; rfl
  have ht₀_2 : g.form (η₀ 0) (X₀ 0) (Jacobi.alongRate D η₀ N₀ 0) =
      g.form (ι y₀) (mfderiv I₂ I₄ ι y₀ u₁)
        (show TangentSpace I₄ (ι y₀) from
          (Jacobi.alongRate D (ι ∘ γ₀) (fun ε => ν (γ₀ ε)) 0 : V₄)) := by
    change g.form (α_B (0, 0)) (show TangentSpace I₄ (α_B (0, 0)) from (X₀ 0 : V₄))
      (show TangentSpace I₄ (α_B (0, 0)) from (Jacobi.alongRate D η₀ N₀ 0 : V₄)) = _
    rw [hX₀_0, hDN₀]
    revert hp_α00; generalize α_B (0, 0) = q_pt; intro hp_α00; subst hp_α00; rfl
  rw [ht₁_1, ht₁_2] at hs₁
  rw [ht₀_1, ht₀_2] at hs₀
  linarith

/-- **Parallel-Screen `2 × 2` Null-Geodesic Jacobi Focusing Theorem:**
along any affine null geodesic `γ` on an open interval `J_dom ⊇ Icc 0 b` (`0 ≤ b`) in a 4D
Lorentzian manifold satisfying `SatisfiesNullConvergence g D hs ht`, any pair of `γ'`-orthogonal
Jacobi fields `J₀, J₁` with orthonormal initial values at `0`, symmetric initial covariant
derivatives (`g(J₀ 0, D_s J₁ 0) = g(J₁ 0, D_s J₀ 0)`), and nonpositive initial expansion
(`g(J₀ 0, D_s J₀ 0) + g(J₁ 0, D_s J₁ 0) ≤ 0`) satisfies:
1. `gramDet2 g (γ b) (J₀ b) (J₁ b) ≤ 1` whenever no nontrivial linear combination `c₀ • J₀ + c₁ • J₁`
   becomes proportional to `γ'` on `[0, b)` (allowing a focal endpoint at `b`);
2. `gramDet2 g (γ b) (J₀ b) (J₁ b) ≤ gramDet2 g (γ s) (J₀ s) (J₁ s)` for all `s ∈ [0, b]` whenever
   no nontrivial linear combination becomes proportional to `γ'` on `[0, b]`. -/
theorem null_geodesic_screen_jacobi_ode
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hncc : SatisfiesNullConvergence g D hs ht)
    {γ : ℝ → M} {J_dom : Set ℝ} (hoJ : IsOpen J_dom) (hordJ : J_dom.OrdConnected)
    (hgeo : IsGeodesicOn D γ J_dom)
    {b : ℝ} (hb : 0 ≤ b) (hIcc : Icc (0 : ℝ) b ⊆ J_dom)
    (hk0_ne : curveVelocity (I := I₄) γ 0 ≠ 0)
    (hk0_null : g.form (γ 0) (curveVelocity (I := I₄) γ 0) (curveVelocity (I := I₄) γ 0) = 0)
    {J₀ J₁ : (s : ℝ) → TangentSpace I₄ (γ s)}
    (hJ₀ : Jacobi.IsJacobiOn D hs ht γ J₀ J_dom)
    (hJ₁ : Jacobi.IsJacobiOn D hs ht γ J₁ J_dom)
    (hortho0 : g.form (γ 0) (J₀ 0) (J₀ 0) = 1 ∧
      g.form (γ 0) (J₁ 0) (J₁ 0) = 1 ∧
      g.form (γ 0) (J₀ 0) (J₁ 0) = 0)
    (horth_k0 : g.form (γ 0) (J₀ 0) (curveVelocity (I := I₄) γ 0) = 0 ∧
      g.form (γ 0) (J₁ 0) (curveVelocity (I := I₄) γ 0) = 0)
    (horth_Dk0 : g.form (γ 0) (Jacobi.alongRate D γ J₀ 0) (curveVelocity (I := I₄) γ 0) = 0 ∧
      g.form (γ 0) (Jacobi.alongRate D γ J₁ 0) (curveVelocity (I := I₄) γ 0) = 0)
    (hsym0 : g.form (γ 0) (J₀ 0) (Jacobi.alongRate D γ J₁ 0) =
      g.form (γ 0) (J₁ 0) (Jacobi.alongRate D γ J₀ 0))
    (htr0 : g.form (γ 0) (J₀ 0) (Jacobi.alongRate D γ J₀ 0) +
      g.form (γ 0) (J₁ 0) (Jacobi.alongRate D γ J₁ 0) ≤ 0) :
    ((∀ s ∈ Ico (0 : ℝ) b, ∀ c₀ c₁ μ : ℝ,
        c₀ • J₀ s + c₁ • J₁ s = μ • curveVelocity (I := I₄) γ s → c₀ = 0 ∧ c₁ = 0) →
      gramDet2 g (γ b) (J₀ b) (J₁ b) ≤ 1) ∧
    ((∀ s ∈ Icc (0 : ℝ) b, ∀ c₀ c₁ μ : ℝ,
        c₀ • J₀ s + c₁ • J₁ s = μ • curveVelocity (I := I₄) γ s → c₀ = 0 ∧ c₁ = 0) →
      ∀ s ∈ Icc (0 : ℝ) b,
        gramDet2 g (γ b) (J₀ b) (J₁ b) ≤ gramDet2 g (γ s) (J₀ s) (J₁ s)) := by
  have h0_dom : (0 : ℝ) ∈ J_dom := hIcc ⟨le_rfl, hb⟩
  let J_vec : Fin 2 → (s : ℝ) → TangentSpace I₄ (γ s) := ![J₀, J₁]
  have hJ_vec : ∀ j : Fin 2, Jacobi.IsJacobiOn D hs ht γ (J_vec j) J_dom := fun j => by
    fin_cases j <;> assumption
  let E : Fin 2 → (s : ℝ) → TangentSpace I₄ (γ s) := fun i s =>
    MGHD.parallelTransport D hs γ hoJ hordJ hgeo.1 h0_dom (t₁ := s) (J_vec i 0)
  have hE_par : ∀ i : Fin 2, MGHD.IsParallelOn D γ (E i) J_dom := fun i =>
    MGHD.parallelTransport_isParallel D hs γ hoJ hordJ hgeo.1 h0_dom (J_vec i 0)
  have hE0 : E 0 0 = J₀ 0 ∧ E 1 0 = J₁ 0 :=
    ⟨MGHD.parallelTransport_self D hs γ hoJ hordJ hgeo.1 h0_dom (J₀ 0),
     MGHD.parallelTransport_self D hs γ hoJ hordJ hgeo.1 h0_dom (J₁ 0)⟩
  have hk_par : MGHD.IsParallelOn D γ (curveVelocity (I := I₄) γ) J_dom :=
    ⟨fun s hs_m => by
       apply ContMDiffAt.contMDiffWithinAt
       unfold Jacobi.fieldLift
       have h := tangentLift_smoothAt (hgeo.1.contMDiffAt (hoJ.mem_nhds hs_m))
       rw [modelWithCornersSelf_prod] at h; exact h,
     fun s hs_m => Jacobi.alongRate_geodesic_velocity_zero D hgeo hoJ hs_m⟩
  have hk_pt : ∀ s ∈ J_dom,
      MGHD.parallelTransport D hs γ hoJ hordJ hgeo.1 h0_dom (t₁ := s)
        (curveVelocity (I := I₄) γ 0) = curveVelocity (I := I₄) γ s := fun s hs_m =>
    MGHD.parallelTransport_eq_of_isParallelOn D hs hoJ hordJ hgeo.1 hk_par h0_dom hs_m
  have hE_gram : ∀ s ∈ J_dom,
      g.form (γ s) (E 0 s) (E 0 s) = 1 ∧
      g.form (γ s) (E 1 s) (E 1 s) = 1 ∧
      g.form (γ s) (E 0 s) (E 1 s) = 0 ∧
      g.form (γ s) (E 0 s) (curveVelocity (I := I₄) γ s) = 0 ∧
      g.form (γ s) (E 1 s) (curveVelocity (I := I₄) γ s) = 0 := by
    intro s hs_m
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat hoJ hordJ hgeo.1
        h0_dom hs_m (J₀ 0) (J₀ 0)).trans hortho0.1
    · exact (MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat hoJ hordJ hgeo.1
        h0_dom hs_m (J₁ 0) (J₁ 0)).trans hortho0.2.1
    · exact (MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat hoJ hordJ hgeo.1
        h0_dom hs_m (J₀ 0) (J₁ 0)).trans hortho0.2.2
    · rw [← hk_pt s hs_m]
      exact (MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat hoJ hordJ hgeo.1
        h0_dom hs_m (J₀ 0) (curveVelocity (I := I₄) γ 0)).trans horth_k0.1
    · rw [← hk_pt s hs_m]
      exact (MGHD.parallelTransport_preserves_metric (G := g) D hs hcompat hoJ hordJ hgeo.1
        h0_dom hs_m (J₁ 0) (curveVelocity (I := I₄) γ 0)).trans horth_k0.2
  have hJ0_orth_k : ∀ s ∈ J_dom,
      g.form (γ s) (J₀ s) (curveVelocity (I := I₄) γ s) = 0 := by
    intro s hs_m
    have haff := Jacobi.jacobi_tangential_affine g.toPseudoRiemannianMetric D hs ht hcompat
      hgeo hoJ hordJ hJ₀ h0_dom hs_m
    rw [haff, horth_k0.1, horth_Dk0.1, mul_zero, add_zero]
  have hJ1_orth_k : ∀ s ∈ J_dom,
      g.form (γ s) (J₁ s) (curveVelocity (I := I₄) γ s) = 0 := by
    intro s hs_m
    have haff := Jacobi.jacobi_tangential_affine g.toPseudoRiemannianMetric D hs ht hcompat
      hgeo hoJ hordJ hJ₁ h0_dom hs_m
    rw [haff, horth_k0.2, horth_Dk0.2, mul_zero, add_zero]
  have hJ_orth_k : ∀ (j : Fin 2), ∀ s ∈ J_dom,
      g.form (γ s) (J_vec j s) (curveVelocity (I := I₄) γ s) = 0 := fun j => by
    fin_cases j
    · exact hJ0_orth_k
    · exact hJ1_orth_k
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s i j => g.form (γ s) (E i s) (J_vec j s)
  let A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s i j => g.form (γ s) (E i s) (Jacobi.alongRate D γ (J_vec j) s)
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s i k => g.form (γ s) (E i s)
      (curvatureTensor D hs ht (γ s) (E k s)
        (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s))
  have hA_deriv : ∀ s ∈ Icc (0 : ℝ) b, ∀ i j : Fin 2,
      HasDerivAt (fun r => A r i j) (A' s i j) s := by
    intro s hs_I i j
    have hs_m : s ∈ J_dom := hIcc hs_I
    have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat
      (hgeo.1.contMDiffAt (hoJ.mem_nhds hs_m))
      ((hE_par i).1.contMDiffAt (hoJ.mem_nhds hs_m))
      ((hJ_vec j).1.contMDiffAt (hoJ.mem_nhds hs_m))
    rw [(hE_par i).2 s hs_m, map_zero, zero_apply, zero_add] at hm
    exact hm
  have hA'_deriv : ∀ s ∈ Icc (0 : ℝ) b, ∀ i j : Fin 2,
      HasDerivAt (fun r => A' r i j)
        (-(R s 0 0 * A s 0 j + R s 0 1 * A s 1 j) * (if i = 0 then 1 else 0) -
          (R s 1 0 * A s 0 j + R s 1 1 * A s 1 j) * (if i = 1 then 1 else 0)) s := by
    intro s hs_I i j
    have hs_m : s ∈ J_dom := hIcc hs_I
    have hDJ_sm := Jacobi.alongRate_smoothOn D hs hoJ hgeo.1 (hJ_vec j).1
    have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat
      (hgeo.1.contMDiffAt (hoJ.mem_nhds hs_m))
      ((hE_par i).1.contMDiffAt (hoJ.mem_nhds hs_m))
      (hDJ_sm.contMDiffAt (hoJ.mem_nhds hs_m))
    rw [(hE_par i).2 s hs_m, map_zero, zero_apply, zero_add] at hm
    have hforce := (hJ_vec j).2 s hs_m
    unfold Jacobi.jacobiForce at hforce
    have hD2 : Jacobi.alongRate D γ (Jacobi.alongRate D γ (J_vec j)) s =
        -curvatureTensor D hs ht (γ s) (J_vec j s)
          (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) :=
      eq_neg_of_add_eq_zero_left hforce
    obtain ⟨hk_ne_s, hk_null_s⟩ := null_geodesic_velocity_nonzero_and_null g D hcompat hs
      hoJ hordJ hgeo h0_dom hk0_ne hk0_null s hs_m
    obtain ⟨hE00, hE11, hE01, hE0k, hE1k⟩ := hE_gram s hs_m
    obtain ⟨μ_j, hJ_dec⟩ := null_perp_decomp g (γ s) hk_ne_s hk_null_s
      hE00 hE11 hE01 hE0k hE1k (hJ_orth_k j s hs_m)
    have hR_kkk : curvatureTensor D hs ht (γ s) (curveVelocity (I := I₄) γ s)
        (curveVelocity (I := I₄) γ s) (curveVelocity (I := I₄) γ s) = 0 := by
      let k_s := curveVelocity (I := I₄) γ s
      have hsk : curvatureTensor D hs ht (γ s) k_s k_s k_s =
          -curvatureTensor D hs ht (γ s) k_s k_s k_s :=
        curvature_skew D (extend V₄ k_s) (extend V₄ k_s) (extend V₄ k_s) (γ s)
      have h2 : (2 : ℝ) • curvatureTensor D hs ht (γ s) k_s k_s k_s = 0 := by
        calc (2 : ℝ) • curvatureTensor D hs ht (γ s) k_s k_s k_s
            = curvatureTensor D hs ht (γ s) k_s k_s k_s +
              curvatureTensor D hs ht (γ s) k_s k_s k_s := two_smul ℝ _
          _ = curvatureTensor D hs ht (γ s) k_s k_s k_s +
              (-curvatureTensor D hs ht (γ s) k_s k_s k_s) := by
              conv_rhs => rw [← hsk]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hval : g.form (γ s) (E i s) (Jacobi.alongRate D γ (Jacobi.alongRate D γ (J_vec j)) s) =
        -(R s 0 0 * A s 0 j + R s 0 1 * A s 1 j) * (if i = 0 then 1 else 0) -
          (R s 1 0 * A s 0 j + R s 1 1 * A s 1 j) * (if i = 1 then 1 else 0) := by
      rw [hD2]
      conv_lhs => arg 2; arg 1; arg 1; rw [hJ_dec]
      simp only [map_neg, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hR_kkk, map_zero, mul_zero, add_zero]
      fin_cases i
      · dsimp only [R, A, E]; norm_num; ring
      · dsimp only [R, A, E]; norm_num; ring
    rwa [hval] at hm
  have hR_sym : ∀ s ∈ Icc (0 : ℝ) b, R s 0 1 = R s 1 0 := by
    intro s _
    dsimp only [R]
    rw [g.symmetric (γ s) (E 0 s), g.symmetric (γ s) (E 1 s)]
    exact curvatureTensor_tidal_symm g D hcompat hs ht (γ s) (E 1 s) (E 0 s)
      (curveVelocity (I := I₄) γ s)
  have hR_tr : ∀ s ∈ Icc (0 : ℝ) b, 0 ≤ R s 0 0 + R s 1 1 := by
    intro s hs_I
    have hs_m : s ∈ J_dom := hIcc hs_I
    obtain ⟨hk_ne_s, hk_null_s⟩ := null_geodesic_velocity_nonzero_and_null g D hcompat hs
      hoJ hordJ hgeo h0_dom hk0_ne hk0_null s hs_m
    obtain ⟨hE00, hE11, hE01, hE0k, hE1k⟩ := hE_gram s hs_m
    dsimp only [R]
    rw [screen_ricci_trace_eq g D hcompat hs ht (γ s) hk_ne_s hk_null_s hE00 hE11 hE01 hE0k hE1k]
    exact hncc (γ s) (curveVelocity (I := I₄) γ s) hk_null_s
  have hA0 : A 0 0 0 = 1 ∧ A 0 1 1 = 1 ∧ A 0 0 1 = 0 ∧ A 0 1 0 = 0 := by
    dsimp only [A, J_vec]
    rw [hE0.1, hE0.2]
    exact ⟨hortho0.1, hortho0.2.1, hortho0.2.2, (g.symmetric _ _ _).trans hortho0.2.2⟩
  have hA'0_sym : A' 0 0 1 = A' 0 1 0 := by
    dsimp only [A', J_vec]
    rw [hE0.1, hE0.2]
    exact hsym0
  have hA'0_tr : A' 0 0 0 + A' 0 1 1 ≤ 0 := by
    dsimp only [A', J_vec]
    rw [hE0.1, hE0.2]
    exact htr0
  have hgram_det : ∀ s ∈ J_dom, gramDet2 g (γ s) (J₀ s) (J₁ s) = (A s).det ^ 2 := by
    intro s hs_m
    obtain ⟨hk_ne_s, hk_null_s⟩ := null_geodesic_velocity_nonzero_and_null g D hcompat hs
      hoJ hordJ hgeo h0_dom hk0_ne hk0_null s hs_m
    obtain ⟨hE00, hE11, hE01, hE0k, hE1k⟩ := hE_gram s hs_m
    have hJ0k : g.form (γ s) (J₀ s) (curveVelocity (I := I₄) γ s) = 0 := hJ_orth_k 0 s hs_m
    have hJ1k : g.form (γ s) (J₁ s) (curveVelocity (I := I₄) γ s) = 0 := hJ_orth_k 1 s hs_m
    have heq := gramDet2_eq_screen_det_sq g (γ s) hk_ne_s hk_null_s
      hE00 hE11 hE01 hE0k hE1k hJ0k hJ1k
    have hmat_eq : (Matrix.of fun i j : Fin 2 =>
        g.form (γ s) (![E 0 s, E 1 s] i) (![J₀ s, J₁ s] j)) = A s := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simpa only [hmat_eq] using heq
  have hdet_ne_of_nonfocal : ∀ s ∈ J_dom,
      (∀ c₀ c₁ μ : ℝ, c₀ • J₀ s + c₁ • J₁ s = μ • curveVelocity (I := I₄) γ s →
        c₀ = 0 ∧ c₁ = 0) →
      (A s).det ≠ 0 := by
    intro s hs_m hnf hdet0
    rw [det_matrix_fin2] at hdet0
    obtain ⟨hk_ne_s, hk_null_s⟩ := null_geodesic_velocity_nonzero_and_null g D hcompat hs
      hoJ hordJ hgeo h0_dom hk0_ne hk0_null s hs_m
    obtain ⟨hE00, hE11, hE01, hE0k, hE1k⟩ := hE_gram s hs_m
    have hJ0k : g.form (γ s) (J₀ s) (curveVelocity (I := I₄) γ s) = 0 := hJ_orth_k 0 s hs_m
    have hJ1k : g.form (γ s) (J₁ s) (curveVelocity (I := I₄) γ s) = 0 := hJ_orth_k 1 s hs_m
    have hcomb_focal : ∀ c₀ c₁ : ℝ,
        c₀ * A s 0 0 + c₁ * A s 0 1 = 0 →
        c₀ * A s 1 0 + c₁ * A s 1 1 = 0 →
        c₀ = 0 ∧ c₁ = 0 := by
      intro c₀ c₁ h0 h1
      let X := c₀ • J₀ s + c₁ • J₁ s
      have hXk : g.form (γ s) X (curveVelocity (I := I₄) γ s) = 0 := by
        dsimp only [X]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          hJ0k, hJ1k, mul_zero, add_zero]
      obtain ⟨μ, hX_dec⟩ := null_perp_decomp g (γ s) hk_ne_s hk_null_s hE00 hE11 hE01 hE0k hE1k hXk
      have hE0X : g.form (γ s) (E 0 s) X = 0 := by
        dsimp only [X]; simp only [map_add, map_smul, smul_eq_mul]; exact h0
      have hE1X : g.form (γ s) (E 1 s) X = 0 := by
        dsimp only [X]; simp only [map_add, map_smul, smul_eq_mul]; exact h1
      rw [hE0X, hE1X, zero_smul, zero_smul, add_zero, zero_add] at hX_dec
      exact hnf c₀ c₁ μ hX_dec
    by_cases h00 : A s 0 0 = 0
    · by_cases h10 : A s 1 0 = 0
      · exact one_ne_zero (hcomb_focal 1 0 (by simp [h00]) (by simp [h10])).1
      · have h01 : A s 0 1 = 0 := by
          have hprod : A s 0 1 * A s 1 0 = 0 := by
            rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet0
            exact hdet0
          exact (mul_eq_zero.mp hprod).resolve_right h10
        exact h10 (hcomb_focal (-A s 1 1) (A s 1 0) (by simp [h00, h01]) (by ring)).2
    · exact h00 (hcomb_focal (-A s 0 1) (A s 0 0) (by ring)
        (calc (-A s 0 1) * A s 1 0 + A s 0 0 * A s 1 1
            = A s 0 0 * A s 1 1 - A s 0 1 * A s 1 0 := by ring
          _ = 0 := hdet0)).2
  -- Generalize `A, A', R` to opaque variables so matrix ODE unification does not unfold `parallelTransport`
  revert hA_deriv hA'_deriv hR_sym hR_tr hA0 hA'0_sym hA'0_tr hgram_det hdet_ne_of_nonfocal
  generalize A = A_m, A' = A'_m, R = R_m
  intro hA_deriv hA'_deriv hR_sym hR_tr hA0 hA'0_sym hA'0_tr hgram_det hdet_ne_of_nonfocal
  refine ⟨?_, ?_⟩
  · intro hnf_Ico
    rw [hgram_det b (hIcc ⟨hb, le_rfl⟩)]
    exact det_sq_le_one_of_ne_zero_on_Ico hb hA_deriv hA'_deriv hR_sym hR_tr hA0 hA'0_sym hA'0_tr
      fun s hs_Ico => hdet_ne_of_nonfocal s (hIcc ⟨hs_Ico.1, hs_Ico.2.le⟩) (hnf_Ico s hs_Ico)
  · intro hnf_Icc s hs_I
    have hdet0 : (A_m 0).det = 1 := by
      rw [det_matrix_fin2, hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2]; ring
    have hdet_cont : ContinuousOn (fun r => (A_m r).det) (Icc (0 : ℝ) b) := by
      intro r hr
      have h00 := (hA_deriv r hr 0 0).continuousAt.continuousWithinAt (s := Icc 0 b)
      have h11 := (hA_deriv r hr 1 1).continuousAt.continuousWithinAt (s := Icc 0 b)
      have h01 := (hA_deriv r hr 0 1).continuousAt.continuousWithinAt (s := Icc 0 b)
      have h10 := (hA_deriv r hr 1 0).continuousAt.continuousWithinAt (s := Icc 0 b)
      have hsub : ContinuousWithinAt (fun r => A_m r 0 0 * A_m r 1 1 - A_m r 0 1 * A_m r 1 0)
          (Icc 0 b) r :=
        (h00.mul h11).sub (h01.mul h10)
      simpa only [det_matrix_fin2] using hsub
    have hpos_Icc : ∀ r ∈ Icc (0 : ℝ) b, 0 < (A_m r).det := by
      intro r hr
      by_contra hnp
      have hne_r := hdet_ne_of_nonfocal r (hIcc hr) (hnf_Icc r hr)
      have hlt0 : (A_m r).det < 0 := lt_of_le_of_ne (not_lt.mp hnp) hne_r
      obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' hr.1
        (hdet_cont.mono (Icc_subset_Icc_right hr.2))
        (⟨hlt0.le, by rw [hdet0]; exact zero_le_one⟩ : (0 : ℝ) ∈ Icc ((A_m r).det) ((A_m 0).det))
      have hc_Icc : c ∈ Icc (0 : ℝ) b := ⟨hc_mem.1, hc_mem.2.trans hr.2⟩
      exact hdet_ne_of_nonfocal c (hIcc hc_Icc) (hnf_Icc c hc_Icc) hc_zero
    have hanti := (det_antitone_of_pos_on_Icc hb hA_deriv hA'_deriv hR_sym hR_tr hA0 hA'0_sym
      hA'0_tr hpos_Icc).1
    have hle_det : (A_m b).det ≤ (A_m s).det := hanti hs_I ⟨hb, le_rfl⟩ hs_I.2
    have hpos_b : 0 < (A_m b).det := hpos_Icc b ⟨hb, le_rfl⟩
    rw [hgram_det b (hIcc ⟨hb, le_rfl⟩), hgram_det s (hIcc hs_I)]
    nlinarith

/-- **Leg-1 (`S → N`) `gramDet2` Focusing Bound (`ray_focusing_gramDet2_le`):**
for any local null normal frame `F : LocalNullNormalFrame W`, sheet `σ : Bool`, `x₀ ∈ F.U_S`,
and parameter `0 ≤ s₀` with `(x₀, s₀) ∈ F.rayDomain D hs σ` and
`F.rayMap D hs σ (x₀, s₀) ∉ T.chronologicalFuture (Set.range W.ι)`, the differential of the
constant-time future-null ray slice `x ↦ F.rayMap D hs σ (x, s₀)` at `x₀` does not increase
`gramDet2` relative to `W.ι`. -/
theorem ray_focusing_gramDet2_le
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hncc : SatisfiesNullConvergence g D hs ht)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool)
    {x₀ : S} (hx₀ : x₀ ∈ F.U_S) {s₀ : ℝ} (hs₀_nonneg : 0 ≤ s₀)
    (hs₀_dom : (x₀, s₀) ∈ F.rayDomain D hs σ)
    (hq₀_not_chron : F.rayMap D hs σ (x₀, s₀) ∉ T.chronologicalFuture (Set.range W.ι))
    (w₀ w₁ : TangentSpace I₂ x₀) :
    gramDet2 g (F.rayMap D hs σ (x₀, s₀))
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ w₀)
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ w₁) ≤
    gramDet2 g (W.ι x₀)
      (mfderiv I₂ I₄ W.ι x₀ w₀)
      (mfderiv I₂ I₄ W.ι x₀ w₁) := by
  let u₀_S : TangentSpace I₂ x₀ := F.u_tan 0 x₀
  let u₁_S : TangentSpace I₂ x₀ := F.u_tan 1 x₀
  have hortho_S := F.orthonormal_u x₀ hx₀
  obtain ⟨c₀_w, c₁_w, hw₀_exp⟩ := span_v2_of_orthonormal_map g (W.ι x₀)
    (show V₂ →L[ℝ] TangentSpace I₄ (W.ι x₀) from mfderiv I₂ I₄ W.ι x₀)
    hortho_S.1 hortho_S.2.1 hortho_S.2.2 w₀
  obtain ⟨d₀_w, d₁_w, hw₁_exp⟩ := span_v2_of_orthonormal_map g (W.ι x₀)
    (show V₂ →L[ℝ] TangentSpace I₄ (W.ι x₀) from mfderiv I₂ I₄ W.ι x₀)
    hortho_S.1 hortho_S.2.1 hortho_S.2.2 w₁
  have hw₀_S : w₀ = (c₀_w • u₀_S : TangentSpace I₂ x₀) + (c₁_w • u₁_S : TangentSpace I₂ x₀) := hw₀_exp
  have hw₁_S : w₁ = (d₀_w • u₀_S : TangentSpace I₂ x₀) + (d₁_w • u₁_S : TangentSpace I₂ x₀) := hw₁_exp
  have hgram_init : gramDet2 g (W.ι x₀)
      (mfderiv I₂ I₄ W.ι x₀ u₀_S) (mfderiv I₂ I₄ W.ι x₀ u₁_S) = 1 := by
    unfold gramDet2
    rw [hortho_S.1, hortho_S.2.1, hortho_S.2.2]; ring
  suffices hle_u : gramDet2 g (F.rayMap D hs σ (x₀, s₀))
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u₀_S)
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u₁_S) ≤ 1 by
    let L_ray := mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀
    let L_ι := mfderiv I₂ I₄ W.ι x₀
    have hLr0 : L_ray w₀ = c₀_w • L_ray u₀_S + c₁_w • L_ray u₁_S := by
      rw [hw₀_S, L_ray.map_add, L_ray.map_smul c₀_w u₀_S, L_ray.map_smul c₁_w u₁_S]
    have hLr1 : L_ray w₁ = d₀_w • L_ray u₀_S + d₁_w • L_ray u₁_S := by
      rw [hw₁_S, L_ray.map_add, L_ray.map_smul d₀_w u₀_S, L_ray.map_smul d₁_w u₁_S]
    have hLι0 : L_ι w₀ = c₀_w • L_ι u₀_S + c₁_w • L_ι u₁_S := by
      rw [hw₀_S, L_ι.map_add, L_ι.map_smul c₀_w u₀_S, L_ι.map_smul c₁_w u₁_S]
    have hLι1 : L_ι w₁ = d₀_w • L_ι u₀_S + d₁_w • L_ι u₁_S := by
      rw [hw₁_S, L_ι.map_add, L_ι.map_smul d₀_w u₀_S, L_ι.map_smul d₁_w u₁_S]
    change gramDet2 g (F.rayMap D hs σ (x₀, s₀)) (L_ray w₀) (L_ray w₁) ≤
      gramDet2 g (W.ι x₀) (L_ι w₀) (L_ι w₁)
    rw [hLr0, hLr1, hLι0, hLι1, gramDet2_linear_comb, gramDet2_linear_comb]
    have h1 : gramDet2 g (W.ι x₀) (L_ι u₀_S) (L_ι u₁_S) = 1 := hgram_init
    rw [h1]
    exact mul_le_mul_of_nonneg_left hle_u (sq_nonneg _)
  let γ_S₀ := surfaceChartCurve F.e_S x₀ u₀_S
  let γ_S₁ := surfaceChartCurve F.e_S x₀ u₁_S
  obtain ⟨δ₀, hδ₀, hγ₀_maps, hγ₀_sm, hγ₀_0_raw, hγ₀_vel_raw⟩ :=
    surfaceChartCurve_spec F.mem_atlas_S F.isOpen_U hx₀ (F.sub_chart_S hx₀) u₀_S
  obtain ⟨δ₁, hδ₁, hγ₁_maps, hγ₁_sm, hγ₁_0_raw, hγ₁_vel_raw⟩ :=
    surfaceChartCurve_spec F.mem_atlas_S F.isOpen_U hx₀ (F.sub_chart_S hx₀) u₁_S
  have hγ₀_0 : γ_S₀ 0 = x₀ := hγ₀_0_raw
  have hγ₀_vel : curveVelocity (I := I₂) γ_S₀ 0 = u₀_S := hγ₀_vel_raw
  have hγ₁_0 : γ_S₁ 0 = x₀ := hγ₁_0_raw
  have hγ₁_vel : curveVelocity (I := I₂) γ_S₁ 0 = u₁_S := hγ₁_vel_raw
  obtain ⟨_, hvar₀, hcent₀, hdom₀, hjac₀, hJ₀_0, hDJ₀_0, horth₀, _⟩ :=
    surface_null_variation_properties D hcompat ht hs W F.isOpen_U hx₀
      (F.smooth_ν σ) (F.is_null_normal σ) hδ₀ (fun ε hε => (hγ₀_maps ε hε).1) hγ₀_sm hγ₀_0_raw
  obtain ⟨_, hvar₁, hcent₁, hdom₁, hjac₁, hJ₁_0, hDJ₁_0, horth₁, _⟩ :=
    surface_null_variation_properties D hcompat ht hs W F.isOpen_U hx₀
      (F.smooth_ν σ) (F.is_null_normal σ) hδ₁ (fun ε hε => (hγ₁_maps ε hε).1) hγ₁_sm hγ₁_0_raw
  let u_init : TangentBundle I₄ M := TotalSpace.mk' V₄ (W.ι x₀) (F.ν_sheet σ x₀)
  let γ_ray : ℝ → M := maximalGeodesic D hs u_init
  let J_dom : Set ℝ := geodesicTimeDomain D hs u_init
  have hoJ : IsOpen J_dom := geodesicTimeDomain_open D hs u_init
  have hordJ : J_dom.OrdConnected := geodesicTimeDomain_interval D hs u_init
  have h0_dom : (0 : ℝ) ∈ J_dom := geodesicTimeDomain_zero D hs u_init
  have hgeo_ray : IsGeodesicOn D γ_ray J_dom := (maximalGeodesic_spec D hs u_init).1
  have hIcc_dom : Icc (0 : ℝ) s₀ ⊆ J_dom := fun s hs_I => hordJ.out h0_dom hs₀_dom.2 hs_I
  let α₀ := Jacobi.phaseVariation D hs
    (fun ε => TotalSpace.mk' V₄ (W.ι (γ_S₀ ε)) (F.ν_sheet σ (γ_S₀ ε)))
  let α₁ := Jacobi.phaseVariation D hs
    (fun ε => TotalSpace.mk' V₄ (W.ι (γ_S₁ ε)) (F.ν_sheet σ (γ_S₁ ε)))
  let J₀ : (s : ℝ) → TangentSpace I₄ (γ_ray s) :=
    fun s => show TangentSpace I₄ (γ_ray s) from (Jacobi.variationField (E := V₄) α₀ s : V₄)
  let J₁ : (s : ℝ) → TangentSpace I₄ (γ_ray s) :=
    fun s => show TangentSpace I₄ (γ_ray s) from (Jacobi.variationField (E := V₄) α₁ s : V₄)
  have hJ₀_jac : Jacobi.IsJacobiOn D hs ht γ_ray J₀ J_dom :=
    Jacobi.isJacobiOn_congr D hs ht hoJ (fun s _ => congrFun hcent₀ s) (fun _ _ => rfl) hjac₀
  have hJ₁_jac : Jacobi.IsJacobiOn D hs ht γ_ray J₁ J_dom :=
    Jacobi.isJacobiOn_congr D hs ht hoJ (fun s _ => congrFun hcent₁ s) (fun _ _ => rfl) hjac₁
  have hp_ray0 : γ_ray 0 = W.ι x₀ :=
    congrArg (fun q : TangentBundle I₄ M => q.1) (maximalGeodesic_initial D hs u_init)
  have hk_ray0 : (curveVelocity (I := I₄) γ_ray 0 : V₄) = F.ν_sheet σ x₀ :=
    congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄)) (maximalGeodesic_initial D hs u_init)
  have hnn₀ := F.is_null_normal σ x₀ hx₀
  have hk0_ne : curveVelocity (I := I₄) γ_ray 0 ≠ 0 := by
    intro h0
    have : (curveVelocity (I := I₄) γ_ray 0 : V₄) = 0 := congrArg (fun v => (v : V₄)) h0
    rw [hk_ray0] at this
    exact hnn₀.1 this
  have hk0_null : g.form (γ_ray 0) (curveVelocity (I := I₄) γ_ray 0)
      (curveVelocity (I := I₄) γ_ray 0) = 0 := by
    have hk := hk_ray0; revert hk
    change ∀ (_ : (curveVelocity (I := I₄) γ_ray 0 : V₄) = F.ν_sheet σ x₀),
      g.form (γ_ray 0)
        (show TangentSpace I₄ (γ_ray 0) from (curveVelocity (I := I₄) γ_ray 0 : V₄))
        (show TangentSpace I₄ (γ_ray 0) from (curveVelocity (I := I₄) γ_ray 0 : V₄)) = 0
    rw [hp_ray0]; intro hk; rw [hk]; exact hnn₀.2.2.1
  have hJ₀_init_v : (J₀ 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ u₀_S := by
    dsimp only [J₀]; rw [hJ₀_0, show curveVelocity (I := I₂) γ_S₀ 0 = u₀_S from hγ₀_vel]
  have hJ₁_init_v : (J₁ 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ u₁_S := by
    dsimp only [J₁]; rw [hJ₁_0, show curveVelocity (I := I₂) γ_S₁ 0 = u₁_S from hγ₁_vel]
  have hDJ₀_init_v : (Jacobi.alongRate D γ_ray J₀ 0 : V₄) =
      Jacobi.alongRate D (W.ι ∘ γ_S₀) (fun ε => F.ν_sheet σ (γ_S₀ ε)) 0 := by
    have hcg := Jacobi.alongRate_congr_germ (V := Jacobi.variationField α₀) (W := J₀) (t := (0 : ℝ)) D
      (Filter.EventuallyEq.of_eq hcent₀) (Filter.Eventually.of_forall fun _ => rfl)
    exact hcg.symm.trans hDJ₀_0
  have hDJ₁_init_v : (Jacobi.alongRate D γ_ray J₁ 0 : V₄) =
      Jacobi.alongRate D (W.ι ∘ γ_S₁) (fun ε => F.ν_sheet σ (γ_S₁ ε)) 0 := by
    have hcg := Jacobi.alongRate_congr_germ (V := Jacobi.variationField α₁) (W := J₁) (t := (0 : ℝ)) D
      (Filter.EventuallyEq.of_eq hcent₁) (Filter.Eventually.of_forall fun _ => rfl)
    exact hcg.symm.trans hDJ₁_0
  have hortho0 : g.form (γ_ray 0) (J₀ 0) (J₀ 0) = 1 ∧
      g.form (γ_ray 0) (J₁ 0) (J₁ 0) = 1 ∧
      g.form (γ_ray 0) (J₀ 0) (J₁ 0) = 0 := by
    have h0 := hJ₀_init_v; have h1 := hJ₁_init_v
    revert h0 h1
    change ∀ (_ : (J₀ 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ u₀_S)
      (_ : (J₁ 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ u₁_S),
      g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₀ 0 : V₄))
        (show TangentSpace I₄ (γ_ray 0) from (J₀ 0 : V₄)) = 1 ∧
      g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₁ 0 : V₄))
        (show TangentSpace I₄ (γ_ray 0) from (J₁ 0 : V₄)) = 1 ∧
      g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₀ 0 : V₄))
        (show TangentSpace I₄ (γ_ray 0) from (J₁ 0 : V₄)) = 0
    rw [hp_ray0]; intro h0 h1; rw [h0, h1]; exact hortho_S
  have horth_k0 : g.form (γ_ray 0) (J₀ 0) (curveVelocity (I := I₄) γ_ray 0) = 0 ∧
      g.form (γ_ray 0) (J₁ 0) (curveVelocity (I := I₄) γ_ray 0) = 0 := by
    have h0 := (horth₀ 0 h0_dom).1
    have h1 := (horth₁ 0 h0_dom).1
    refine ⟨?_, ?_⟩
    · revert h0; rw [hcent₀]; intro h0; exact h0
    · revert h1; rw [hcent₁]; intro h1; exact h1
  have horth_Dk0 : g.form (γ_ray 0) (Jacobi.alongRate D γ_ray J₀ 0)
        (curveVelocity (I := I₄) γ_ray 0) = 0 ∧
      g.form (γ_ray 0) (Jacobi.alongRate D γ_ray J₁ 0)
        (curveVelocity (I := I₄) γ_ray 0) = 0 := by
    have h0 := (horth₀ 0 h0_dom).2
    have h1 := (horth₁ 0 h0_dom).2
    refine ⟨?_, ?_⟩
    · revert h0; rw [hcent₀]; intro h0; exact h0
    · revert h1; rw [hcent₁]; intro h1; exact h1
  have ⟨hsym_W01, hdiag_W0⟩ := normal_weingarten_symm g D hcompat ht W.smooth_ι
    F.mem_atlas_S F.isOpen_U F.sub_chart_S hx₀ (F.smooth_ν σ)
    (fun x hx => (F.is_null_normal σ x hx).2.2.2) u₀_S u₁_S
  have ⟨_, hdiag_W1⟩ := normal_weingarten_symm g D hcompat ht W.smooth_ι
    F.mem_atlas_S F.isOpen_U F.sub_chart_S hx₀ (F.smooth_ν σ)
    (fun x hx => (F.is_null_normal σ x hx).2.2.2) u₁_S u₀_S
  have hsym0 : g.form (γ_ray 0) (J₀ 0) (Jacobi.alongRate D γ_ray J₁ 0) =
      g.form (γ_ray 0) (J₁ 0) (Jacobi.alongRate D γ_ray J₀ 0) := by
    have hj0 := hJ₀_init_v; have hj1 := hJ₁_init_v
    have hdj0 := hDJ₀_init_v; have hdj1 := hDJ₁_init_v
    revert hj0 hj1 hdj0 hdj1
    change ∀ (_ : (J₀ 0 : V₄) = _) (_ : (J₁ 0 : V₄) = _)
      (_ : (Jacobi.alongRate D γ_ray J₀ 0 : V₄) = _)
      (_ : (Jacobi.alongRate D γ_ray J₁ 0 : V₄) = _),
      g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₀ 0 : V₄))
        (show TangentSpace I₄ (γ_ray 0) from (Jacobi.alongRate D γ_ray J₁ 0 : V₄)) =
      g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₁ 0 : V₄))
        (show TangentSpace I₄ (γ_ray 0) from (Jacobi.alongRate D γ_ray J₀ 0 : V₄))
    rw [hp_ray0]; intro hj0 hj1 hdj0 hdj1; rw [hj0, hj1, hdj0, hdj1]; exact hsym_W01
  have htr0 : g.form (γ_ray 0) (J₀ 0) (Jacobi.alongRate D γ_ray J₀ 0) +
      g.form (γ_ray 0) (J₁ 0) (Jacobi.alongRate D γ_ray J₁ 0) ≤ 0 := by
    have hpair : IsInducedOrthonormalCurvePair g W.ι x₀ γ_S₀ γ_S₁ := by
      have h0_I₀ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_neg_of_pos hδ₀, hδ₀⟩
      have h0_I₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_neg_of_pos hδ₁, hδ₁⟩
      have hγ₀_at := hγ₀_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I₀)
      have hγ₁_at := hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I₁)
      let one_r : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have hv0 : (curveVelocity (I := I₄) (W.ι ∘ γ_S₀) 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ u₀_S := by
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
          (g := W.ι) (f := γ_S₀) 0 ((W.smooth_ι (γ_S₀ 0)).mdifferentiableAt (by simp))
          (hγ₀_at.mdifferentiableAt (by simp)) one_r
        have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ_S₀ 0 one_r =
            (show TangentSpace I₂ (γ_S₀ 0) from (u₀_S : V₂)) := hγ₀_vel
        change (mfderiv 𝓘(ℝ, ℝ) I₄ (W.ι ∘ γ_S₀) 0 one_r : V₄) = _
        rw [hc, hv]
        have h0_pt := hγ₀_0
        revert h0_pt; generalize γ_S₀ 0 = z_pt; intro hpt; subst hpt; rfl
      have hv1 : (curveVelocity (I := I₄) (W.ι ∘ γ_S₁) 0 : V₄) = mfderiv I₂ I₄ W.ι x₀ u₁_S := by
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
          (g := W.ι) (f := γ_S₁) 0 ((W.smooth_ι (γ_S₁ 0)).mdifferentiableAt (by simp))
          (hγ₁_at.mdifferentiableAt (by simp)) one_r
        have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ_S₁ 0 one_r =
            (show TangentSpace I₂ (γ_S₁ 0) from (u₁_S : V₂)) := hγ₁_vel
        change (mfderiv 𝓘(ℝ, ℝ) I₄ (W.ι ∘ γ_S₁) 0 one_r : V₄) = _
        rw [hc, hv]
        have h1_pt := hγ₁_0
        revert h1_pt; generalize γ_S₁ 0 = z_pt; intro hpt; subst hpt; rfl
      refine ⟨hγ₀_at, hγ₁_at, hγ₀_0, hγ₁_0, ?_⟩
      dsimp only
      have hp0_eq : (W.ι ∘ γ_S₀) 0 = W.ι x₀ := congrArg W.ι hγ₀_0
      have hp1_eq : (W.ι ∘ γ_S₁) 0 = W.ι x₀ := congrArg W.ι hγ₁_0
      change g.form (W.ι x₀)
          (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) (W.ι ∘ γ_S₀) 0 : V₄))
          (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) (W.ι ∘ γ_S₀) 0 : V₄)) = 1 ∧
        g.form (W.ι x₀)
          (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) (W.ι ∘ γ_S₁) 0 : V₄))
          (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) (W.ι ∘ γ_S₁) 0 : V₄)) = 1 ∧
        g.form (W.ι x₀)
          (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) (W.ι ∘ γ_S₀) 0 : V₄))
          (show TangentSpace I₄ (W.ι x₀) from (curveVelocity (I := I₄) (W.ι ∘ γ_S₁) 0 : V₄)) = 0
      rw [hv0, hv1]
      exact hortho_S
    have hexp_le := W.nonpos_expansion x₀ (F.ν_sheet σ x₀) hnn₀ γ_S₀ γ_S₁ hpair
    unfold nullExpansionAlongCurves at hexp_le
    have hj0 := hJ₀_init_v; have hj1 := hJ₁_init_v
    have hdj0 := hDJ₀_init_v; have hdj1 := hDJ₁_init_v
    have hsum_eq : g.form (γ_ray 0) (J₀ 0) (Jacobi.alongRate D γ_ray J₀ 0) +
        g.form (γ_ray 0) (J₁ 0) (Jacobi.alongRate D γ_ray J₁ 0) =
      g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ u₀_S)
        (show TangentSpace I₄ (W.ι x₀) from
          (Jacobi.alongRate D (W.ι ∘ γ_S₀) (fun ε => F.ν_sheet σ (γ_S₀ ε)) 0 : V₄)) +
      g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ u₁_S)
        (show TangentSpace I₄ (W.ι x₀) from
          (Jacobi.alongRate D (W.ι ∘ γ_S₁) (fun ε => F.ν_sheet σ (γ_S₁ ε)) 0 : V₄)) := by
      revert hj0 hj1 hdj0 hdj1
      change ∀ (_ : (J₀ 0 : V₄) = _) (_ : (J₁ 0 : V₄) = _)
        (_ : (Jacobi.alongRate D γ_ray J₀ 0 : V₄) = _)
        (_ : (Jacobi.alongRate D γ_ray J₁ 0 : V₄) = _),
        g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₀ 0 : V₄))
          (show TangentSpace I₄ (γ_ray 0) from (Jacobi.alongRate D γ_ray J₀ 0 : V₄)) +
        g.form (γ_ray 0) (show TangentSpace I₄ (γ_ray 0) from (J₁ 0 : V₄))
          (show TangentSpace I₄ (γ_ray 0) from (Jacobi.alongRate D γ_ray J₁ 0 : V₄)) = _
      rw [hp_ray0]; intro hj0 hj1 hdj0 hdj1; rw [hj0, hj1, hdj0, hdj1]
    rw [hsum_eq, hdiag_W0, hdiag_W1]
    linarith [hexp_le]
  -- Identify `J_a s₀` with `mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u_a`
  have ⟨hray_open, hray_sm⟩ := F.isOpen_and_smoothOn_rayMap D hs σ
  have hslice_md : MDifferentiableAt I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ :=
    ((hray_sm.contMDiffAt (hray_open.mem_nhds hs₀_dom)).comp x₀
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  let one_r : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hJ₀_s0 : J₀ s₀ = mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u₀_S := by
    have hs₀_gt : s₀ ∈ geodesicTimeDomain D hs u_init := hs₀_dom.2
    have hs₀_U : (s₀, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs
        (fun ε => TotalSpace.mk' V₄ (W.ι (γ_S₀ ε)) (F.ν_sheet σ (γ_S₀ ε))) (Ioo (-δ₀) δ₀) := by
      rwa [← hdom₀] at hs₀_gt
    have hsl := Jacobi.variationField_slice α₀ s₀ (hvar₀.2.1.contMDiffAt (hvar₀.1.mem_nhds hs₀_U))
    have h0_I : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_neg_of_pos hδ₀, hδ₀⟩
    have hγ₀_md := (hγ₀_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := fun x => F.rayMap D hs σ (x, s₀)) (f := γ_S₀) 0
      (by rw [hγ₀_0]; exact hslice_md) hγ₀_md one_r
    have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ_S₀ 0 one_r =
        (show TangentSpace I₂ (γ_S₀ 0) from (u₀_S : V₂)) := hγ₀_vel
    change (J₀ s₀ : V₄) = _
    dsimp only [J₀]
    rw [hsl]
    change (mfderiv 𝓘(ℝ, ℝ) I₄ ((fun x => F.rayMap D hs σ (x, s₀)) ∘ γ_S₀) 0 one_r : V₄) = _
    rw [hc, hv]
    have h0_pt := hγ₀_0
    revert h0_pt; generalize γ_S₀ 0 = z_pt; intro hpt; subst hpt; rfl
  have hJ₁_s0 : J₁ s₀ = mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u₁_S := by
    have hs₀_gt : s₀ ∈ geodesicTimeDomain D hs u_init := hs₀_dom.2
    have hs₀_U : (s₀, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs
        (fun ε => TotalSpace.mk' V₄ (W.ι (γ_S₁ ε)) (F.ν_sheet σ (γ_S₁ ε))) (Ioo (-δ₁) δ₁) := by
      rwa [← hdom₁] at hs₀_gt
    have hsl := Jacobi.variationField_slice α₁ s₀ (hvar₁.2.1.contMDiffAt (hvar₁.1.mem_nhds hs₀_U))
    have h0_I : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_neg_of_pos hδ₁, hδ₁⟩
    have hγ₁_md := (hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := fun x => F.rayMap D hs σ (x, s₀)) (f := γ_S₁) 0
      (by rw [hγ₁_0]; exact hslice_md) hγ₁_md one_r
    have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ_S₁ 0 one_r =
        (show TangentSpace I₂ (γ_S₁ 0) from (u₁_S : V₂)) := hγ₁_vel
    change (J₁ s₀ : V₄) = _
    dsimp only [J₁]
    rw [hsl]
    change (mfderiv 𝓘(ℝ, ℝ) I₄ ((fun x => F.rayMap D hs σ (x, s₀)) ∘ γ_S₁) 0 one_r : V₄) = _
    rw [hc, hv]
    have h1_pt := hγ₁_0
    revert h1_pt; generalize γ_S₁ 0 = z_pt; intro hpt; subst hpt; rfl
  change gramDet2 g (γ_ray s₀)
    (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u₀_S)
    (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u₁_S) ≤ 1
  rw [← hJ₀_s0, ← hJ₁_s0]
  refine (null_geodesic_screen_jacobi_ode g D hcompat ht hs hncc hoJ hordJ hgeo_ray
    hs₀_nonneg hIcc_dom hk0_ne hk0_null hJ₀_jac hJ₁_jac hortho0 horth_k0 horth_Dk0 hsym0 htr0).1 ?_
  intro s hs_Ico c₀ c₁ μ hfoc
  by_contra hnot_zero
  have hne_c : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
    by_cases hc₀ : c₀ = 0
    · exact Or.inr fun hc₁ => hnot_zero ⟨hc₀, hc₁⟩
    · exact Or.inl hc₀
  have hpos_sq : 0 < c₀ ^ 2 + c₁ ^ 2 := by
    rcases hne_c with hc₀ | hc₁
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc₀) (sq_nonneg c₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg c₀) (sq_pos_of_ne_zero hc₁)
  rcases eq_or_lt_of_le hs_Ico.1 with rfl | hs_pos
  · have hnorm_lhs : g.form (γ_ray 0) (c₀ • J₀ 0 + c₁ • J₁ 0) (c₀ • J₀ 0 + c₁ • J₁ 0) =
        c₀ ^ 2 + c₁ ^ 2 := by
      have h10 : g.form (γ_ray 0) (J₁ 0) (J₀ 0) = 0 := (g.symmetric _ _ _).trans hortho0.2.2
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hortho0.1, hortho0.2.1, hortho0.2.2, h10]
      ring
    have hnorm_rhs : g.form (γ_ray 0) (μ • curveVelocity (I := I₄) γ_ray 0)
        (μ • curveVelocity (I := I₄) γ_ray 0) = 0 := by
      simp only [map_smul, smul_apply, smul_eq_mul, hk0_null, mul_zero]
    rw [hfoc, hnorm_rhs] at hnorm_lhs
    linarith
  · let w : TangentSpace I₂ x₀ :=
      (c₀ • u₀_S : TangentSpace I₂ x₀) + (c₁ • u₁_S : TangentSpace I₂ x₀)
    have hw_map : mfderiv I₂ I₄ W.ι x₀ w =
        c₀ • mfderiv I₂ I₄ W.ι x₀ u₀_S + c₁ • mfderiv I₂ I₄ W.ι x₀ u₁_S := by
      let L_ι := mfderiv I₂ I₄ W.ι x₀
      change L_ι ((c₀ • u₀_S : TangentSpace I₂ x₀) + (c₁ • u₁_S : TangentSpace I₂ x₀)) = _
      rw [L_ι.map_add, L_ι.map_smul c₀ u₀_S, L_ι.map_smul c₁ u₁_S]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hmw : mfderiv I₂ I₄ W.ι x₀ w = 0 := by rw [hw0, map_zero]
      have hnorm : g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ w) (mfderiv I₂ I₄ W.ι x₀ w) =
          c₀ ^ 2 + c₁ ^ 2 := by
        have h00 : g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ u₀_S) (mfderiv I₂ I₄ W.ι x₀ u₀_S) = 1 :=
          hortho_S.1
        have h11 : g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ u₁_S) (mfderiv I₂ I₄ W.ι x₀ u₁_S) = 1 :=
          hortho_S.2.1
        have h01 : g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ u₀_S) (mfderiv I₂ I₄ W.ι x₀ u₁_S) = 0 :=
          hortho_S.2.2
        have h10 : g.form (W.ι x₀) (mfderiv I₂ I₄ W.ι x₀ u₁_S) (mfderiv I₂ I₄ W.ι x₀ u₀_S) = 0 :=
          (g.symmetric _ _ _).trans h01
        rw [hw_map]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h00, h11, h01, h10]
        ring
      rw [hmw, map_zero] at hnorm
      exact hpos_sq.ne hnorm
    let γ_Sw := surfaceChartCurve F.e_S x₀ w
    obtain ⟨δw, hδw, hγw_maps, hγw_sm, hγw_0, hγw_vel⟩ :=
      surfaceChartCurve_spec F.mem_atlas_S F.isOpen_U hx₀ (F.sub_chart_S hx₀) w
    obtain ⟨_, _, hcent_w, _, hjac_w, hJw_0, hDJw_0, _, _⟩ :=
      surface_null_variation_properties D hcompat ht hs W F.isOpen_U hx₀
        (F.smooth_ν σ) (F.is_null_normal σ) hδw (fun ε hε => (hγw_maps ε hε).1) hγw_sm hγw_0
    let αw := Jacobi.phaseVariation D hs
      (fun ε => TotalSpace.mk' V₄ (W.ι (γ_Sw ε)) (F.ν_sheet σ (γ_Sw ε)))
    let Jw : (r : ℝ) → TangentSpace I₄ (γ_ray r) :=
      fun r => show TangentSpace I₄ (γ_ray r) from (Jacobi.variationField (E := V₄) αw r : V₄)
    have hJw_jac : Jacobi.IsJacobiOn D hs ht γ_ray Jw J_dom :=
      Jacobi.isJacobiOn_congr D hs ht hoJ (fun r _ => congrFun hcent_w r) (fun _ _ => rfl) hjac_w
    let J_comb : (r : ℝ) → TangentSpace I₄ (γ_ray r) := c₀ • J₀ + c₁ • J₁
    have hJcomb_jac : Jacobi.IsJacobiOn D hs ht γ_ray J_comb J_dom :=
      Jacobi.IsJacobiOn.add D hs ht hoJ hgeo_ray.1
        (Jacobi.IsJacobiOn.smul D hs ht hoJ hgeo_ray.1 c₀ hJ₀_jac)
        (Jacobi.IsJacobiOn.smul D hs ht hoJ hgeo_ray.1 c₁ hJ₁_jac)
    have hinit_eq1 : Jw 0 = J_comb 0 := by
      change (Jw 0 : V₄) = (c₀ • (J₀ 0 : V₄) + c₁ • (J₁ 0 : V₄))
      dsimp only [Jw]
      rw [hJw_0, show curveVelocity (I := I₂) γ_Sw 0 = w from hγw_vel, hJ₀_init_v, hJ₁_init_v, hw_map]
    have hinit_eq2 : Jacobi.alongRate D γ_ray Jw 0 = Jacobi.alongRate D γ_ray J_comb 0 := by
      have hcg_w := Jacobi.alongRate_congr_germ (V := Jacobi.variationField αw) (W := Jw)
        (t := (0 : ℝ)) D (Filter.EventuallyEq.of_eq hcent_w)
        (Filter.Eventually.of_forall fun _ => rfl)
      have hDJw_init : id (α := V₄) (Jacobi.alongRate D γ_ray Jw 0) =
          id (α := V₄) (Jacobi.alongRate D (W.ι ∘ γ_Sw) (fun ε => F.ν_sheet σ (γ_Sw ε)) 0) :=
        hcg_w.symm.trans hDJw_0
      have h0_I₀ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨neg_neg_of_pos hδ₀, hδ₀⟩
      have h0_I₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_neg_of_pos hδ₁, hδ₁⟩
      have h0_Iw : (0 : ℝ) ∈ Ioo (-δw) δw := ⟨neg_neg_of_pos hδw, hδw⟩
      have hlin := alongRate_pullback_linear D W.smooth_ι F.isOpen_U hx₀ (F.smooth_ν σ)
        (hγ₀_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I₀)) hγ₀_0_raw
        (hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I₁)) hγ₁_0_raw
        (hγw_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_Iw)) hγw_0
        (c₀ := c₀) (c₁ := c₁) (by
          rw [hγw_vel, hγ₀_vel_raw, hγ₁_vel_raw]; rfl)
      have hJ0_at := hJ₀_jac.1.contMDiffAt (hoJ.mem_nhds h0_dom)
      have hJ1_at := hJ₁_jac.1.contMDiffAt (hoJ.mem_nhds h0_dom)
      have hγ0_at := hgeo_ray.1.contMDiffAt (hoJ.mem_nhds h0_dom)
      have hr_comb : Jacobi.alongRate D γ_ray J_comb 0 =
          c₀ • Jacobi.alongRate D γ_ray J₀ 0 + c₁ • Jacobi.alongRate D γ_ray J₁ 0 := by
        dsimp only [J_comb]
        rw [Jacobi.alongRate_add D (Jacobi.smoothAt_smul c₀ hγ0_at hJ0_at)
            (Jacobi.smoothAt_smul c₁ hγ0_at hJ1_at),
          Jacobi.alongRate_smul D c₀ hJ0_at, Jacobi.alongRate_smul D c₁ hJ1_at]
      change id (α := V₄) (Jacobi.alongRate D γ_ray Jw 0) =
        id (α := V₄) (Jacobi.alongRate D γ_ray J_comb 0)
      rw [hDJw_init, hlin, hr_comb]
      change _ = c₀ • id (α := V₄) (Jacobi.alongRate D γ_ray J₀ 0) +
        c₁ • id (α := V₄) (Jacobi.alongRate D γ_ray J₁ 0)
      change _ = c₀ • (Jacobi.alongRate D γ_ray J₀ 0 : V₄) +
        c₁ • (Jacobi.alongRate D γ_ray J₁ 0 : V₄)
      rw [hDJ₀_init_v, hDJ₁_init_v]; rfl
    have hs_dom : s ∈ J_dom := hIcc_dom ⟨hs_pos.le, hs_Ico.2.le⟩
    have huniq := (Jacobi.jacobi_unique D hs ht hoJ hordJ hgeo_ray hJw_jac hJcomb_jac h0_dom
      ⟨hinit_eq1, hinit_eq2⟩ s hs_dom).1
    have hJw_s : Jw s = μ • curveVelocity (I := I₄) γ_ray s := huniq.trans hfoc
    have hno_foc := no_interior_focal_point_to_frontier D hcompat ht hs W F.isOpen_U hx₀
      (F.smooth_ν σ) (F.is_null_normal σ) hδw (fun ε hε => (hγw_maps ε hε).1) hγw_sm hγw_0
      (by intro h0; apply hw_ne
          rw [← hγw_vel, h0])
      hs_pos hs_Ico.2 hs₀_dom.2 hq₀_not_chron μ
    apply hno_foc
    change (Jacobi.variationField (E := V₄) αw s : V₄) =
      (μ • curveVelocity (I := I₄) (Jacobi.centerCurve αw) s : V₄)
    have hvel_eq : (curveVelocity (I := I₄) (Jacobi.centerCurve αw) s : V₄) =
        (curveVelocity (I := I₄) γ_ray s : V₄) := by rw [hcent_w]
    change (Jw s : V₄) = μ • (curveVelocity (I := I₄) (Jacobi.centerCurve αw) s : V₄)
    rw [hvel_eq]
    exact congrArg (fun v => (v : V₄)) hJw_s

/-- Null degeneracy invariance of `gramDet2` along `F.rayMap D hs σ` under a differentiable
hitting-time function `s_hit : S → ℝ` (Gauss's lemma). -/
theorem rayMap_gramDet2_comp_eq
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool)
    {x₀ : S} (hx₀ : x₀ ∈ F.U_S)
    {s_hit : S → ℝ} (hs_md : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) s_hit x₀)
    (hdom : (x₀, s_hit x₀) ∈ F.rayDomain D hs σ)
    (w₀ w₁ : TangentSpace I₂ x₀) :
    gramDet2 g (F.rayMap D hs σ (x₀, s_hit x₀))
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ w₀)
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ w₁) =
    gramDet2 g (F.rayMap D hs σ (x₀, s_hit x₀))
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x₀)) x₀ w₀)
      (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x₀)) x₀ w₁) := by
  let s₀ := s_hit x₀
  have ⟨hray_open, hray_sm⟩ := F.isOpen_and_smoothOn_rayMap D hs σ
  have hR_md : MDifferentiableAt (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ (F.rayMap D hs σ) (x₀, s₀) :=
    (hray_sm.contMDiffAt (hray_open.mem_nhds hdom)).mdifferentiableAt (by simp)
  let K := curveVelocity (I := I₄) (fun s => F.rayMap D hs σ (x₀, s)) s₀
  have hdecomp : ∀ w : TangentSpace I₂ x₀,
      mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ w =
        mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ w +
          (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) s_hit x₀ w)) • K := by
    intro w
    have hid : MDifferentiableAt I₂ I₂ (fun x : S => x) x₀ := mdifferentiableAt_id
    have hc_full := mfderiv_comp_apply (I := I₂) (I' := ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (I'' := I₄)
      (g := F.rayMap D hs σ) (f := fun x : S => (x, s_hit x)) x₀ hR_md (hid.prodMk hs_md) w
    have hd_full : id (α := V₂ × ℝ)
        (mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (fun x : S => (x, s_hit x)) x₀ w) =
        (id (α := V₂) w, id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) s_hit x₀ w)) := by
      have hp := mfderiv_prodMk hid hs_md
      have h_app := congrArg (fun L => L w) hp
      change _ = (mfderiv I₂ I₂ id x₀ w, mfderiv I₂ 𝓘(ℝ, ℝ) s_hit x₀ w) at h_app
      rw [mfderiv_id] at h_app
      exact congrArg (id (α := V₂ × ℝ)) h_app
    have hc_x := mfderiv_comp_apply (I := I₂) (I' := ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (I'' := I₄)
      (g := F.rayMap D hs σ) (f := fun x : S => (x, s₀)) x₀ hR_md
      (hid.prodMk mdifferentiableAt_const) w
    have hd_x : id (α := V₂ × ℝ)
        (mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (fun x : S => (x, s₀)) x₀ w) =
        (id (α := V₂) w, (0 : ℝ)) := by
      have hp := mfderiv_prodMk hid
        (show MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (fun _ : S => s₀) x₀ from mdifferentiableAt_const)
      have h_app := congrArg (fun L => L w) hp
      change _ = (mfderiv I₂ I₂ id x₀ w, mfderiv I₂ 𝓘(ℝ, ℝ) (fun _ : S => s₀) x₀ w) at h_app
      rw [mfderiv_id, mfderiv_const] at h_app
      exact congrArg (id (α := V₂ × ℝ)) h_app
    let one_s : TangentSpace 𝓘(ℝ, ℝ) s₀ := (1 : ℝ)
    have hc_s := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (I'' := I₄)
      (g := F.rayMap D hs σ) (f := fun s : ℝ => (x₀, s)) s₀ hR_md
      (mdifferentiableAt_const.prodMk
        (show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) s₀ from mdifferentiableAt_id))
      one_s
    have hd_s : id (α := V₂ × ℝ)
        (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (fun s : ℝ => (x₀, s)) s₀ one_s) =
        ((0 : V₂), (1 : ℝ)) := by
      have hp := mfderiv_prodMk
        (show MDifferentiableAt 𝓘(ℝ, ℝ) I₂ (fun _ : ℝ => x₀) s₀ from mdifferentiableAt_const)
        (show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) s₀ from mdifferentiableAt_id)
      have h_app := congrArg (fun L => L one_s) hp
      change _ = (mfderiv 𝓘(ℝ, ℝ) I₂ (fun _ : ℝ => x₀) s₀ one_s,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id s₀ one_s) at h_app
      rw [mfderiv_const, mfderiv_id] at h_app
      exact congrArg (id (α := V₂ × ℝ)) h_app
    let A_vec := mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (fun x : S => (x, s_hit x)) x₀ w
    let B_vec := mfderiv I₂ (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (fun x : S => (x, s₀)) x₀ w
    let C_vec := mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) (fun s : ℝ => (x₀, s)) s₀ one_s
    have hsplit : A_vec = B_vec + (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) s_hit x₀ w)) • C_vec := by
      change id (α := V₂ × ℝ) A_vec =
        id (α := V₂ × ℝ) B_vec + (id (α := ℝ) (mfderiv I₂ 𝓘(ℝ, ℝ) s_hit x₀ w)) • id (α := V₂ × ℝ) C_vec
      rw [hd_full, hd_x, hd_s]
      ext <;> simp
    change mfderiv I₂ I₄ (F.rayMap D hs σ ∘ fun x : S => (x, s_hit x)) x₀ w = _
    rw [hc_full]
    change mfderiv (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) I₄ (F.rayMap D hs σ) (x₀, s₀) A_vec = _
    rw [hsplit, map_add, map_smul, ← hc_x, ← hc_s]
    rfl
  -- `g(K, K) = 0` and `g(mfderiv (x ↦ rayMap (x, s₀)) x₀ w, K) = 0`
  let u_init : TangentBundle I₄ M := TotalSpace.mk' V₄ (W.ι x₀) (F.ν_sheet σ x₀)
  have hp_ray0 : maximalGeodesic D hs u_init 0 = W.ι x₀ :=
    congrArg (fun q : TangentBundle I₄ M => q.1) (maximalGeodesic_initial D hs u_init)
  have hk_ray0 : (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0 : V₄) = F.ν_sheet σ x₀ :=
    congrArg (fun q : TangentBundle I₄ M => (q.2 : V₄)) (maximalGeodesic_initial D hs u_init)
  have hnn₀ := F.is_null_normal σ x₀ hx₀
  have hk0_ne : curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0 ≠ 0 := by
    intro h0
    have : (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0 : V₄) = 0 :=
      congrArg (fun v => (v : V₄)) h0
    rw [hk_ray0] at this; exact hnn₀.1 this
  have hk0_null : g.form (maximalGeodesic D hs u_init 0)
      (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0)
      (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0) = 0 := by
    have hk := hk_ray0; revert hk
    change ∀ (_ : (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0 : V₄) = F.ν_sheet σ x₀),
      g.form (maximalGeodesic D hs u_init 0)
        (show TangentSpace I₄ (maximalGeodesic D hs u_init 0) from
          (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0 : V₄))
        (show TangentSpace I₄ (maximalGeodesic D hs u_init 0) from
          (curveVelocity (I := I₄) (maximalGeodesic D hs u_init) 0 : V₄)) = 0
    rw [hp_ray0]; intro hk; rw [hk]; exact hnn₀.2.2.1
  have hKK : g.form (F.rayMap D hs σ (x₀, s₀)) K K = 0 :=
    (null_geodesic_velocity_nonzero_and_null g D hcompat hs
      (geodesicTimeDomain_open D hs u_init) (geodesicTimeDomain_interval D hs u_init)
      (maximalGeodesic_spec D hs u_init).1 (geodesicTimeDomain_zero D hs u_init)
      hk0_ne hk0_null s₀ hdom.2).2
  have horth_K : ∀ w : TangentSpace I₂ x₀,
      g.form (F.rayMap D hs σ (x₀, s₀))
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ w) K = 0 := by
    intro w
    let γ_Sw := surfaceChartCurve F.e_S x₀ w
    obtain ⟨δw, hδw, hγw_maps, hγw_sm, hγw_0_raw, hγw_vel_raw⟩ :=
      surfaceChartCurve_spec F.mem_atlas_S F.isOpen_U hx₀ (F.sub_chart_S hx₀) w
    have hγw_0 : γ_Sw 0 = x₀ := hγw_0_raw
    have hγw_vel : curveVelocity (I := I₂) γ_Sw 0 = w := hγw_vel_raw
    obtain ⟨_, hvar_w, hcent_w, hdom_w, _, _, _, horth_w, _⟩ :=
      surface_null_variation_properties D hcompat ht hs W F.isOpen_U hx₀
        (F.smooth_ν σ) (F.is_null_normal σ) hδw (fun ε hε => (hγw_maps ε hε).1) hγw_sm hγw_0_raw
    let αw := Jacobi.phaseVariation D hs
      (fun ε => TotalSpace.mk' V₄ (W.ι (γ_Sw ε)) (F.ν_sheet σ (γ_Sw ε)))
    have hs₀_gt : s₀ ∈ geodesicTimeDomain D hs ⟨W.ι x₀, F.ν_sheet σ x₀⟩ := hdom.2
    have hs₀_Uw : (s₀, (0 : ℝ)) ∈ Jacobi.phaseVariationDomain D hs
        (fun ε => TotalSpace.mk' V₄ (W.ι (γ_Sw ε)) (F.ν_sheet σ (γ_Sw ε))) (Ioo (-δw) δw) := by
      rwa [← hdom_w] at hs₀_gt
    have hsl := Jacobi.variationField_slice αw s₀ (hvar_w.2.1.contMDiffAt (hvar_w.1.mem_nhds hs₀_Uw))
    have hslice_md : MDifferentiableAt I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ :=
      ((hray_sm.contMDiffAt (hray_open.mem_nhds hdom)).comp x₀
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have h0_I : (0 : ℝ) ∈ Ioo (-δw) δw := ⟨neg_neg_of_pos hδw, hδw⟩
    let one_r : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
      (g := fun x => F.rayMap D hs σ (x, s₀)) (f := γ_Sw) 0
      (by rw [hγw_0]; exact hslice_md)
      ((hγw_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)).mdifferentiableAt (by simp)) one_r
    have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ_Sw 0 one_r =
        (show TangentSpace I₂ (γ_Sw 0) from (w : V₂)) := hγw_vel
    have hJw_s0 : (Jacobi.variationField (E := V₄) αw s₀ : V₄) =
        mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ w := by
      rw [hsl]
      change (mfderiv 𝓘(ℝ, ℝ) I₄ ((fun x => F.rayMap D hs σ (x, s₀)) ∘ γ_Sw) 0 one_r : V₄) = _
      rw [hc, hv]
      have hw_pt := hγw_0
      revert hw_pt; generalize γ_Sw 0 = z_pt; intro hpt; subst hpt; rfl
    have ho := (horth_w s₀ hdom.2).1
    revert ho
    rw [hcent_w]
    intro ho
    change g.form (F.rayMap D hs σ (x₀, s₀))
      (show TangentSpace I₄ (F.rayMap D hs σ (x₀, s₀)) from
        (Jacobi.variationField (E := V₄) αw s₀ : V₄)) K = 0 at ho
    rwa [hJw_s0] at ho
  have hpair_eq : ∀ u v : TangentSpace I₂ x₀,
      g.form (F.rayMap D hs σ (x₀, s₀))
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ u)
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ v) =
      g.form (F.rayMap D hs σ (x₀, s₀))
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u)
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ v) := by
    intro u v
    rw [hdecomp u, hdecomp v]
    have hKu : g.form (F.rayMap D hs σ (x₀, s₀))
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ u) K = 0 := horth_K u
    have hKv : g.form (F.rayMap D hs σ (x₀, s₀)) K
        (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s₀)) x₀ v) = 0 :=
      (g.symmetric _ _ _).trans (horth_K v)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hKK, hKu, hKv, mul_zero, add_zero]
  unfold gramDet2
  change _ = _
  rw [hpair_eq w₀ w₀, hpair_eq w₁ w₁, hpair_eq w₀ w₁]

/-- **Leg-2 (`N → B_end`) `gramDet2` Focusing Bound (`sheet_focusing_gramDet2_le`):**
along any achronal incoming null sheet `N : AchronalIncomingNullSheet g T D S_set B₀` of
nonpositive initial expansion under `SatisfiesNullConvergence g D hs ht`, advancing from any
intermediate parameter `τ₀ ∈ [0, N.τ_end y₀]` to `N.τ_end y₀` along the generator `y₀` does not
increase `gramDet2` on constant-`τ` slices. -/
theorem sheet_focusing_gramDet2_le
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hncc : SatisfiesNullConvergence g D hs ht)
    {S_set : Set M}
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D S_set B₀)
    (y₀ : B₀) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) (N.τ_end y₀))
    (w₀ w₁ : TangentSpace I₂ y₀) :
    gramDet2 g (N.Φ (y₀, N.τ_end y₀))
      (mfderiv I₂ I₄ (fun y => N.Φ (y, N.τ_end y₀)) y₀ w₀)
      (mfderiv I₂ I₄ (fun y => N.Φ (y, N.τ_end y₀)) y₀ w₁) ≤
    gramDet2 g (N.Φ (y₀, τ₀))
      (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ w₀)
      (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ w₁) := by
  let b : ℝ := N.τ_end y₀
  have hb : 0 ≤ b := N.nonneg_τ y₀
  let S_τ : Set ℝ := {τ : ℝ | (y₀, τ) ∈ N.U_sheet}
  have hSτ_open : IsOpen S_τ := N.isOpen_U.preimage (continuous_const.prodMk continuous_id)
  have hIcc_Sτ : Icc (0 : ℝ) b ⊆ S_τ := fun τ hτ => N.domain_sub ⟨hτ.1, hτ.2⟩
  obtain ⟨δ_τ, hδ_τ, hthick_sub⟩ :=
    isCompact_Icc.exists_thickening_subset_open hSτ_open hIcc_Sτ
  let J_int : Set ℝ := Ioo (-δ_τ) (b + δ_τ)
  have hoJ : IsOpen J_int := isOpen_Ioo
  have hordJ : J_int.OrdConnected := ordConnected_Ioo
  have hJ_sub : J_int ⊆ S_τ := by
    intro τ hτ
    apply hthick_sub
    rw [Metric.mem_thickening_iff]
    let c := max (0 : ℝ) (min b τ)
    refine ⟨c, ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq]
    by_cases h1 : τ < 0
    · have hmin : min b τ = τ := min_eq_right (h1.le.trans hb)
      have hc : c = 0 := by dsimp [c]; rw [hmin]; exact max_eq_left h1.le
      rw [hc, sub_zero, abs_of_neg h1]; linarith [hτ.1]
    · rw [not_lt] at h1
      by_cases h2 : τ ≤ b
      · have hmin : min b τ = τ := min_eq_right h2
        have hc : c = τ := by dsimp [c]; rw [hmin]; exact max_eq_right h1
        rw [hc, sub_self, abs_zero]; exact hδ_τ
      · rw [not_le] at h2
        have hmin : min b τ = b := min_eq_left h2.le
        have hc : c = b := by dsimp [c]; rw [hmin]; exact max_eq_right hb
        rw [hc, abs_of_pos (sub_pos.mpr h2)]; linarith [hτ.2]
  have hIcc_J : Icc (0 : ℝ) b ⊆ J_int := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h0_U : (y₀, (0 : ℝ)) ∈ N.U_sheet := hIcc_Sτ ⟨le_rfl, hb⟩
  let γ_N : ℝ → M := fun τ => N.Φ (y₀, τ)
  have hgeo_N : IsGeodesicOn D γ_N J_int :=
    ⟨(N.null_geodesic y₀).1.mono hJ_sub,
     fun c hc t ht hp => (N.null_geodesic y₀).2 c hc t (hJ_sub ht) hp⟩
  have hk0_ne : curveVelocity (I := I₄) γ_N 0 ≠ 0 := (N.future_null_vel (y₀, 0) h0_U).1
  have hk0_null : g.form (γ_N 0) (curveVelocity (I := I₄) γ_N 0)
      (curveVelocity (I := I₄) γ_N 0) = 0 := (N.future_null_vel (y₀, 0) h0_U).2.2
  -- Gram–Schmidt orthonormal pair `(u₀, u₁)` in `TangentSpace I₂ y₀` for `L₀`
  let L₀ : TangentSpace I₂ y₀ →L[ℝ] TangentSpace I₄ (N.Φ (y₀, 0)) :=
    mfderiv I₂ I₄ (fun y => N.Φ (y, 0)) y₀
  let a₀ : TangentSpace I₂ y₀ := axes2 0
  let a₁ : TangentSpace I₂ y₀ := axes2 1
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have hcoord : id (α := V₂) a₀ 0 = 0 := by rw [h0]; rfl
    dsimp only [id, a₀, axes2] at hcoord
    norm_num at hcoord
  have hn₀_pos : 0 < g.form (N.Φ (y₀, 0)) (L₀ a₀) (L₀ a₀) :=
    N.spacelike_cuts (y₀, 0) h0_U a₀ ha₀_ne
  let s₀_inv : ℝ := (Real.sqrt (g.form (N.Φ (y₀, 0)) (L₀ a₀) (L₀ a₀)))⁻¹
  let u₀ : TangentSpace I₂ y₀ := s₀_inv • a₀
  have hu₀₀ : g.form (N.Φ (y₀, 0)) (L₀ u₀) (L₀ u₀) = 1 := by
    dsimp only [u₀, s₀_inv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact inv_sqrt_mul_self hn₀_pos
  let α₀₁ : ℝ := g.form (N.Φ (y₀, 0)) (L₀ u₀) (L₀ a₁)
  let v₁ : TangentSpace I₂ y₀ := a₁ - α₀₁ • u₀
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have hcoord : id (α := V₂) v₁ 1 = 0 := by rw [h0]; rfl
    change (axes2 1 - α₀₁ • (s₀_inv • axes2 0)) 1 = 0 at hcoord
    simp [axes2] at hcoord
  have hn₁_pos : 0 < g.form (N.Φ (y₀, 0)) (L₀ v₁) (L₀ v₁) :=
    N.spacelike_cuts (y₀, 0) h0_U v₁ hv₁_ne
  let s₁_inv : ℝ := (Real.sqrt (g.form (N.Φ (y₀, 0)) (L₀ v₁) (L₀ v₁)))⁻¹
  let u₁ : TangentSpace I₂ y₀ := s₁_inv • v₁
  have hu₁₁ : g.form (N.Φ (y₀, 0)) (L₀ u₁) (L₀ u₁) = 1 := by
    dsimp only [u₁, s₁_inv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact inv_sqrt_mul_self hn₁_pos
  have hu₀₁ : g.form (N.Φ (y₀, 0)) (L₀ u₀) (L₀ u₁) = 0 := by
    have h0v : g.form (N.Φ (y₀, 0)) (L₀ u₀) (L₀ v₁) = 0 := by
      dsimp only [v₁]
      simp only [map_sub, map_smul, hu₀₀, smul_eq_mul]
      dsimp only [α₀₁]; ring
    dsimp only [u₁]
    simp only [map_smul, h0v, smul_eq_mul, mul_zero]
  -- Smooth initial slice `ι₀ : B₀ → M` and initial generator section `K₀` near `y₀`
  let ι₀ : B₀ → M := fun y => N.Φ (y, 0)
  have hι₀_sm : ContMDiff I₂ I₄ ∞ ι₀ := fun y =>
    (N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds
      (N.domain_sub ⟨le_rfl, N.nonneg_τ y⟩))).comp y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  let K₀ : (y : B₀) → TangentSpace I₄ (ι₀ y) :=
    fun y => curveVelocity (I := I₄) (fun τ => N.Φ (y, τ)) 0
  let e_B := chartAt V₂ y₀
  have he_B : e_B ∈ IsManifold.maximalAtlas I₂ ∞ B₀ := IsManifold.chart_mem_maximalAtlas y₀
  have hy₀_B : y₀ ∈ e_B.source := mem_chart_source V₂ y₀
  let e_M := chartAt V₄ (ι₀ y₀)
  have he_M : e_M ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas (ι₀ y₀)
  have hp₀_M : ι₀ y₀ ∈ e_M.source := mem_chart_source V₄ (ι₀ y₀)
  let U_y : Set B₀ := e_B.source ∩ {y : B₀ | (y, (0 : ℝ)) ∈ N.U_sheet} ∩ (ι₀ ⁻¹' e_M.source)
  have hUy_open : IsOpen U_y :=
    (e_B.open_source.inter (N.isOpen_U.preimage (continuous_id.prodMk continuous_const))).inter
      (e_M.open_source.preimage hι₀_sm.continuous)
  have hy₀_Uy : y₀ ∈ U_y := ⟨⟨hy₀_B, h0_U⟩, hp₀_M⟩
  have hK₀_sm : ContMDiffOn I₂ (𝓘(ℝ, V₄)).tangent ∞
      (fun y => TotalSpace.mk' V₄ (ι₀ y) (K₀ y)) U_y := by
    let W_t : Set (V₂ × ℝ) :=
      (e_B.target ×ˢ Set.univ) ∩ (fun q : V₂ × ℝ => (e_B.symm q.1, q.2)) ⁻¹' N.U_sheet
    have hWt_open : IsOpen W_t := by
      have hcs : ContinuousOn (fun q : V₂ × ℝ => (e_B.symm q.1, q.2)) (e_B.target ×ˢ Set.univ) :=
        (e_B.continuousOn_symm.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd
      exact hcs.isOpen_inter_preimage (e_B.open_target.prod isOpen_univ) N.isOpen_U
    have hΦsym_sm : ContMDiffOn 𝓘(ℝ, V₂ × ℝ) I₄ ∞
        (fun q : V₂ × ℝ => N.Φ (e_B.symm q.1, q.2)) W_t := by
      intro q hq
      have hfst_q : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) I₂ ∞ Prod.fst q :=
        contDiff_fst.contDiffAt.contMDiffAt
      have hsnd_q : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd q :=
        contDiff_snd.contDiffAt.contMDiffAt
      have hsym_at : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) ∞
          (fun q' : V₂ × ℝ => (e_B.symm q'.1, q'.2)) q :=
        ((contMDiffAt_symm_of_mem_maximalAtlas he_B hq.1.1).comp q hfst_q).prodMk hsnd_q
      exact ((N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hq.2)).comp q hsym_at).contMDiffWithinAt
    let W_loc : Set (V₂ × ℝ) := W_t ∩ (fun q : V₂ × ℝ => N.Φ (e_B.symm q.1, q.2)) ⁻¹' e_M.source
    have hWloc_open : IsOpen W_loc :=
      hΦsym_sm.continuousOn.isOpen_inter_preimage hWt_open e_M.open_source
    let F_loc : V₂ × ℝ → V₄ := fun q => e_M (N.Φ (e_B.symm q.1, q.2))
    have hFloc_sm : ContDiffOn ℝ ∞ F_loc W_loc := by
      intro q hq
      have h1 := hΦsym_sm.contMDiffAt (hWt_open.mem_nhds hq.1)
      have h2 := contMDiffAt_of_mem_maximalAtlas he_M hq.2
      exact (h2.comp q h1).contDiffAt.contDiffWithinAt
    let V_c : B₀ → V₄ := fun y => fderiv ℝ F_loc (e_B y, 0) ((0 : V₂), (1 : ℝ))
    have hVc_sm : ContMDiffOn I₂ I₄ ∞ V_c U_y := by
      intro y hy
      have hq_W : (e_B y, (0 : ℝ)) ∈ W_loc := by
        refine ⟨⟨⟨e_B.map_source hy.1.1, trivial⟩, ?_⟩, ?_⟩
        · change (e_B.symm (e_B y), (0 : ℝ)) ∈ N.U_sheet
          rw [e_B.left_inv hy.1.1]; exact hy.1.2
        · change N.Φ (e_B.symm (e_B y), 0) ∈ e_M.source
          rw [e_B.left_inv hy.1.1]; exact hy.2
      have hd1 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ F_loc q) (e_B y, 0) :=
        (hFloc_sm.contDiffAt (hWloc_open.mem_nhds hq_W)).fderiv_right (by simp)
      have heB_at : ContMDiffAt I₂ I₂ ∞ e_B y := contMDiffAt_of_mem_maximalAtlas he_B hy.1.1
      have hinl : ContMDiffAt I₂ 𝓘(ℝ, V₂ × ℝ) ∞ (fun v : V₂ => (v, (0 : ℝ))) (e_B y) :=
        (contDiff_id.prodMk contDiff_const).contDiffAt.contMDiffAt
      have harg : ContMDiffAt I₂ 𝓘(ℝ, V₂ × ℝ) ∞ (fun y' : B₀ => (e_B y', (0 : ℝ))) y :=
        hinl.comp y heB_at
      exact ((hd1.contMDiffAt.comp y harg).clm_apply contMDiffAt_const).contMDiffWithinAt
    have hK₀_eq : ∀ y ∈ U_y, K₀ y = AtlasChart.field e_M (V_c y) (ι₀ y) := by
      intro y hy
      apply (AtlasChart.deriv_invertible e_M he_M hy.2).injective
      rw [AtlasChart.push_field e_M he_M (V_c y) hy.2]
      have hq_W : (e_B y, (0 : ℝ)) ∈ W_loc := by
        refine ⟨⟨⟨e_B.map_source hy.1.1, trivial⟩, ?_⟩, ?_⟩
        · change (e_B.symm (e_B y), (0 : ℝ)) ∈ N.U_sheet
          rw [e_B.left_inv hy.1.1]; exact hy.1.2
        · change N.Φ (e_B.symm (e_B y), 0) ∈ e_M.source
          rw [e_B.left_inv hy.1.1]; exact hy.2
      have hΦ_sl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun τ => N.Φ (y, τ)) 0 :=
        (N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hy.1.2)).comp 0
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have heM_at := contMDiffAt_of_mem_maximalAtlas he_M hy.2
      have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
        (g := (e_M : M → V₄)) (f := fun τ => N.Φ (y, τ)) 0
        (heM_at.mdifferentiableAt (by simp)) (hΦ_sl.mdifferentiableAt (by simp)) (1 : ℝ)
      have hline : HasDerivAt (fun τ : ℝ => (e_B y, τ)) ((0 : V₂), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (e_B y)).prodMk (hasDerivAt_id (0 : ℝ))
      have hF_diff : DifferentiableAt ℝ F_loc (e_B y, 0) :=
        (hFloc_sm.contDiffAt (hWloc_open.mem_nhds hq_W)).differentiableAt (by simp)
      have hfn_eq : ((e_M : M → V₄) ∘ fun τ => N.Φ (y, τ)) = fun τ => F_loc (e_B y, τ) := by
        ext τ; dsimp [F_loc]; rw [e_B.left_inv hy.1.1]
      have h2 : mfderiv 𝓘(ℝ, ℝ) I₄ ((e_M : M → V₄) ∘ fun τ => N.Φ (y, τ)) 0 (1 : ℝ) = V_c y := by
        rw [mfderiv_eq_fderiv, hfn_eq]
        exact (hF_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).deriv
      exact h1.symm.trans h2
    exact (smooth_tangent_M_along_of_chartCoord hι₀_sm he_M hUy_open (fun y hy => hy.2)
      hVc_sm).congr fun y hy => by rw [hK₀_eq y hy]
  -- Variation helper for any `u : TangentSpace I₂ y₀`
  let J_slice : TangentSpace I₂ y₀ → (τ : ℝ) → TangentSpace I₄ (γ_N τ) :=
    fun u τ => mfderiv I₂ I₄ (fun y => N.Φ (y, τ)) y₀ u
  have hJ_props : ∀ u : TangentSpace I₂ y₀,
      let γ_u := surfaceChartCurve e_B y₀ u
      Jacobi.IsJacobiOn D hs ht γ_N (J_slice u) J_int ∧
      (Jacobi.alongRate D γ_N (J_slice u) 0 : V₄) =
        Jacobi.alongRate D (ι₀ ∘ γ_u) (fun ε => K₀ (γ_u ε)) 0 ∧
      g.form (γ_N 0) (Jacobi.alongRate D γ_N (J_slice u) 0)
        (curveVelocity (I := I₄) γ_N 0) = 0 := by
    intro u γ_u
    obtain ⟨δ_u, hδ_u, hγu_maps, hγu_sm, hγu_0_raw, hγu_vel_raw⟩ :=
      surfaceChartCurve_spec he_B hUy_open hy₀_Uy hy₀_B u
    have hγu_0 : γ_u 0 = y₀ := hγu_0_raw
    have hγu_vel : curveVelocity (I := I₂) γ_u 0 = u := hγu_vel_raw
    have h0_Iu : (0 : ℝ) ∈ Ioo (-δ_u) δ_u := ⟨neg_neg_of_pos hδ_u, hδ_u⟩
    let W_pre : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (-δ_u) δ_u
    have hWpre_open : IsOpen W_pre := isOpen_univ.prod isOpen_Ioo
    have hsnd_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd W_pre :=
      contDiff_snd.contMDiff.contMDiffOn
    have hfst_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.fst W_pre :=
      contDiff_fst.contMDiff.contMDiffOn
    have hpair_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × ℝ => (γ_u z.2, z.1)) W_pre :=
      (hγu_sm.comp hsnd_sm fun z hz => hz.2).prodMk hfst_sm
    let U_u : Set (ℝ × ℝ) := W_pre ∩ (fun z : ℝ × ℝ => (γ_u z.2, z.1)) ⁻¹' N.U_sheet
    have hUu_open : IsOpen U_u :=
      hpair_sm.continuousOn.isOpen_inter_preimage hWpre_open N.isOpen_U
    let α_u : ℝ × ℝ → M := fun z => N.Φ (γ_u z.2, z.1)
    have hαu_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₄ ∞ α_u U_u :=
      N.smooth_Φ.comp (hpair_sm.mono fun z hz => hz.1) fun z hz => hz.2
    have hvar_u : Jacobi.IsVariation D α_u U_u := by
      refine ⟨hUu_open, hαu_sm, fun ε => ?_⟩
      by_cases hε : ε ∈ Ioo (-δ_u) δ_u
      · have hdom_ε : {τ : ℝ | (τ, ε) ∈ U_u} = {τ : ℝ | (γ_u ε, τ) ∈ N.U_sheet} := by
          ext τ; exact and_iff_right ⟨trivial, hε⟩
        rw [hdom_ε]
        exact N.null_geodesic (γ_u ε)
      · have hdom_ε : {τ : ℝ | (τ, ε) ∈ U_u} = ∅ := by
          ext τ; simp [U_u, W_pre, hε]
        rw [hdom_ε]
        exact ⟨contMDiffOn_empty, fun _ _ _ ht => False.elim ht⟩
    have hjac_raw := Jacobi.variation_isJacobi D hs ht hvar_u
    have hdom_0 : {τ : ℝ | (τ, (0 : ℝ)) ∈ U_u} = S_τ := by
      ext τ
      change (True ∧ (0 : ℝ) ∈ Ioo (-δ_u) δ_u) ∧ (γ_u 0, τ) ∈ N.U_sheet ↔ (y₀, τ) ∈ N.U_sheet
      rw [hγu_0]
      exact and_iff_right ⟨trivial, h0_Iu⟩
    rw [hdom_0] at hjac_raw
    have hcent_u : ∀ τ : ℝ, Jacobi.centerCurve α_u τ = γ_N τ := fun τ => by
      dsimp [Jacobi.centerCurve, α_u, γ_N]; rw [hγu_0]
    have hJ_eq : ∀ τ ∈ S_τ, (Jacobi.variationField (E := V₄) α_u τ : V₄) = J_slice u τ := by
      intro τ hτ
      have hτ0_U : (τ, (0 : ℝ)) ∈ U_u :=
        ⟨⟨trivial, h0_Iu⟩, show (γ_u 0, τ) ∈ N.U_sheet by rw [hγu_0]; exact hτ⟩
      have hsl := Jacobi.variationField_slice α_u τ (hαu_sm.contMDiffAt (hUu_open.mem_nhds hτ0_U))
      have hΦ_τ_md : MDifferentiableAt I₂ I₄ (fun y => N.Φ (y, τ)) y₀ :=
        ((N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hτ)).comp y₀
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
      have hγu_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ_u 0 := hγu_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_Iu)
      let one_r : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
        (g := fun y => N.Φ (y, τ)) (f := γ_u) 0
        (by rw [hγu_0]; exact hΦ_τ_md)
        (hγu_at.mdifferentiableAt (by simp)) one_r
      have hv : mfderiv 𝓘(ℝ, ℝ) I₂ γ_u 0 one_r =
          (show TangentSpace I₂ (γ_u 0) from (u : V₂)) := hγu_vel
      rw [hsl]
      change (mfderiv 𝓘(ℝ, ℝ) I₄ ((fun y => N.Φ (y, τ)) ∘ γ_u) 0 one_r : V₄) = _
      rw [hc, hv]
      have h0_pt := hγu_0
      revert h0_pt; generalize γ_u 0 = y_pt; intro hpt; subst hpt; rfl
    have hjac_Sτ : Jacobi.IsJacobiOn D hs ht γ_N (J_slice u) S_τ :=
      Jacobi.isJacobiOn_congr D hs ht hSτ_open (fun τ _ => hcent_u τ) hJ_eq hjac_raw
    have hjac_J : Jacobi.IsJacobiOn D hs ht γ_N (J_slice u) J_int :=
      ⟨hjac_Sτ.1.mono hJ_sub, fun τ hτ => hjac_Sτ.2 τ (hJ_sub hτ)⟩
    have h00_Uu : ((0 : ℝ), (0 : ℝ)) ∈ U_u :=
      ⟨⟨trivial, h0_Iu⟩, show (γ_u 0, (0 : ℝ)) ∈ N.U_sheet by rw [hγu_0]; exact h0_U⟩
    have hcomm := alongRate_comm_of_torsion_free D ht hUu_open h00_Uu hαu_sm
    have hJ_ev : ∀ᶠ τ in 𝓝 (0 : ℝ),
        (curveVelocity (I := I₄) (fun ε => α_u (τ, ε)) 0 : V₄) = J_slice u τ := by
      filter_upwards [hSτ_open.mem_nhds h0_U] with τ hτ
      have hτ0_U : (τ, (0 : ℝ)) ∈ U_u :=
        ⟨⟨trivial, h0_Iu⟩, show (γ_u 0, τ) ∈ N.U_sheet by rw [hγu_0]; exact hτ⟩
      rw [← Jacobi.variationField_slice α_u τ (hαu_sm.contMDiffAt (hUu_open.mem_nhds hτ0_U))]
      exact hJ_eq τ hτ
    have hL := Jacobi.alongRate_congr_germ (t := (0 : ℝ)) D
      (Filter.EventuallyEq.of_eq (funext hcent_u)) hJ_ev
    have hR := Jacobi.alongRate_congr_germ (t := (0 : ℝ)) D
      (Filter.EventuallyEq.of_eq (funext fun ε => (rfl : α_u (0, ε) = (ι₀ ∘ γ_u) ε)))
      (Filter.Eventually.of_forall fun ε => (rfl : (curveVelocity (I := I₄) (fun τ => α_u (τ, ε)) 0 : V₄) = K₀ (γ_u ε)))
    have hrate_eq : (Jacobi.alongRate D γ_N (J_slice u) 0 : V₄) =
        Jacobi.alongRate D (ι₀ ∘ γ_u) (fun ε => K₀ (γ_u ε)) 0 :=
      hL.symm.trans ((congrArg (fun v => (v : V₄)) hcomm).trans hR)
    -- `g(D_τ (J_slice u) 0, γ_N' 0) = 0` by differentiating `g(J_slice u τ, γ_N' τ) = 0`
    have h0_J : (0 : ℝ) ∈ J_int := hIcc_J ⟨le_rfl, hb⟩
    have hγN_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_N 0 := hgeo_N.1.contMDiffAt (hoJ.mem_nhds h0_J)
    have hJu_at : Jacobi.SmoothAt γ_N (J_slice u) 0 := hjac_J.1.contMDiffAt (hoJ.mem_nhds h0_J)
    have hk_at : Jacobi.SmoothAt γ_N (curveVelocity (I := I₄) γ_N) 0 := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := tangentLift_smoothAt hγN_at
      rw [modelWithCornersSelf_prod] at h; exact h
    have hm := Jacobi.metric_along_deriv g.toPseudoRiemannianMetric D hcompat hγN_at hJu_at hk_at
    rw [Jacobi.alongRate_geodesic_velocity_zero D hgeo_N hoJ h0_J, map_zero, add_zero] at hm
    have hev_orth : (fun τ => g.form (γ_N τ) (J_slice u τ) (curveVelocity (I := I₄) γ_N τ)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => (0 : ℝ) := by
      filter_upwards [hoJ.mem_nhds h0_J] with τ hτ
      exact N.orthogonal_cuts (y₀, τ) (hJ_sub hτ) u
    have horth_D0 : g.form (γ_N 0) (Jacobi.alongRate D γ_N (J_slice u) 0)
        (curveVelocity (I := I₄) γ_N 0) = 0 :=
      hm.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_orth)
    exact ⟨hjac_J, hrate_eq, horth_D0⟩
  obtain ⟨hJ₀_jac, hDJ₀_eq, horth_Dk₀⟩ := hJ_props u₀
  obtain ⟨hJ₁_jac, hDJ₁_eq, horth_Dk₁⟩ := hJ_props u₁
  have ⟨hsym_K, _⟩ := normal_weingarten_symm g D hcompat ht hι₀_sm he_B hUy_open
    (fun y hy => hy.1.1) hy₀_Uy hK₀_sm
    (fun y hy w => N.orthogonal_cuts (y, 0) hy.1.2 w) u₀ u₁
  have hsym0 : g.form (γ_N 0) (J_slice u₀ 0) (Jacobi.alongRate D γ_N (J_slice u₁) 0) =
      g.form (γ_N 0) (J_slice u₁ 0) (Jacobi.alongRate D γ_N (J_slice u₀) 0) := by
    change g.form (ι₀ y₀) (mfderiv I₂ I₄ ι₀ y₀ u₀)
        (show TangentSpace I₄ (ι₀ y₀) from (Jacobi.alongRate D γ_N (J_slice u₁) 0 : V₄)) =
      g.form (ι₀ y₀) (mfderiv I₂ I₄ ι₀ y₀ u₁)
        (show TangentSpace I₄ (ι₀ y₀) from (Jacobi.alongRate D γ_N (J_slice u₀) 0 : V₄))
    rw [hDJ₁_eq, hDJ₀_eq]
    exact hsym_K
  have htr0 : g.form (γ_N 0) (J_slice u₀ 0) (Jacobi.alongRate D γ_N (J_slice u₀) 0) +
      g.form (γ_N 0) (J_slice u₁ 0) (Jacobi.alongRate D γ_N (J_slice u₁) 0) ≤ 0 :=
    N.nonpos_initial_expansion y₀ u₀ u₁ hu₀₀ hu₁₁ hu₀₁
  have hnf_Icc : ∀ τ ∈ Icc (0 : ℝ) b, ∀ c₀ c₁ μ : ℝ,
      c₀ • J_slice u₀ τ + c₁ • J_slice u₁ τ = μ • curveVelocity (I := I₄) γ_N τ →
        c₀ = 0 ∧ c₁ = 0 := by
    intro τ hτ c₀ c₁ μ hfoc
    let u_c : TangentSpace I₂ y₀ :=
      (c₀ • u₀ : TangentSpace I₂ y₀) + (c₁ • u₁ : TangentSpace I₂ y₀)
    have hcomb : J_slice u_c τ = c₀ • J_slice u₀ τ + c₁ • J_slice u₁ τ := by
      let L_τ := mfderiv I₂ I₄ (fun y => N.Φ (y, τ)) y₀
      change L_τ ((c₀ • u₀ : TangentSpace I₂ y₀) + (c₁ • u₁ : TangentSpace I₂ y₀)) = _
      rw [L_τ.map_add, L_τ.map_smul c₀ u₀, L_τ.map_smul c₁ u₁]
    have huc_zero : u_c = 0 := by
      by_contra hne
      have hpos := N.spacelike_cuts (y₀, τ) (hIcc_Sτ hτ) u_c hne
      change 0 < g.form (γ_N τ) (J_slice u_c τ) (J_slice u_c τ) at hpos
      rw [hcomb, hfoc] at hpos
      have horth := N.orthogonal_cuts (y₀, τ) (hIcc_Sτ hτ) u_c
      change g.form (γ_N τ) (J_slice u_c τ) (curveVelocity (I := I₄) γ_N τ) = 0 at horth
      rw [hcomb] at horth
      have hkk : g.form (γ_N τ) (curveVelocity (I := I₄) γ_N τ)
          (curveVelocity (I := I₄) γ_N τ) = 0 :=
        (N.future_null_vel (y₀, τ) (hIcc_Sτ hτ)).2.2
      simp only [map_smul, smul_apply, smul_eq_mul, hkk, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hL0_zero : c₀ • L₀ u₀ + c₁ • L₀ u₁ = 0 := by
      have h0 : L₀ ((c₀ • u₀ : TangentSpace I₂ y₀) + (c₁ • u₁ : TangentSpace I₂ y₀)) = 0 := by
        change L₀ u_c = 0; rw [huc_zero, map_zero]
      rwa [L₀.map_add, L₀.map_smul c₀ u₀, L₀.map_smul c₁ u₁] at h0
    have hp0 : g.form (N.Φ (y₀, 0)) (L₀ u₀) (c₀ • L₀ u₀ + c₁ • L₀ u₁) = 0 := by
      rw [hL0_zero, map_zero]
    have hp1 : g.form (N.Φ (y₀, 0)) (L₀ u₁) (c₀ • L₀ u₀ + c₁ • L₀ u₁) = 0 := by
      rw [hL0_zero, map_zero]
    have hu₁₀ : g.form (N.Φ (y₀, 0)) (L₀ u₁) (L₀ u₀) = 0 := (g.symmetric _ _ _).trans hu₀₁
    simp only [map_add, map_smul, smul_eq_mul, hu₀₀, hu₁₁, hu₀₁, hu₁₀] at hp0 hp1
    exact ⟨by linarith, by linarith⟩
  have hode := (null_geodesic_screen_jacobi_ode g D hcompat ht hs hncc hoJ hordJ hgeo_N
    hb hIcc_J hk0_ne hk0_null hJ₀_jac hJ₁_jac
    ⟨hu₀₀, hu₁₁, hu₀₁⟩
    ⟨N.orthogonal_cuts (y₀, 0) h0_U u₀, N.orthogonal_cuts (y₀, 0) h0_U u₁⟩
    ⟨horth_Dk₀, horth_Dk₁⟩ hsym0 htr0).2 hnf_Icc τ₀ hτ₀
  obtain ⟨c₀, c₁, hw₀_raw⟩ := span_v2_of_orthonormal_map g (N.Φ (y₀, 0))
    (show V₂ →L[ℝ] TangentSpace I₄ (N.Φ (y₀, 0)) from L₀) hu₀₀ hu₁₁ hu₀₁ w₀
  obtain ⟨d₀, d₁, hw₁_raw⟩ := span_v2_of_orthonormal_map g (N.Φ (y₀, 0))
    (show V₂ →L[ℝ] TangentSpace I₄ (N.Φ (y₀, 0)) from L₀) hu₀₀ hu₁₁ hu₀₁ w₁
  have hw₀ : w₀ = (c₀ • u₀ : TangentSpace I₂ y₀) + (c₁ • u₁ : TangentSpace I₂ y₀) := hw₀_raw
  have hw₁ : w₁ = (d₀ • u₀ : TangentSpace I₂ y₀) + (d₁ • u₁ : TangentSpace I₂ y₀) := hw₁_raw
  let Lb := mfderiv I₂ I₄ (fun y => N.Φ (y, N.τ_end y₀)) y₀
  let Lτ := mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀
  have hLb0 : Lb w₀ = c₀ • Lb u₀ + c₁ • Lb u₁ := by
    rw [hw₀, Lb.map_add, Lb.map_smul c₀ u₀, Lb.map_smul c₁ u₁]
  have hLb1 : Lb w₁ = d₀ • Lb u₀ + d₁ • Lb u₁ := by
    rw [hw₁, Lb.map_add, Lb.map_smul d₀ u₀, Lb.map_smul d₁ u₁]
  have hLτ0 : Lτ w₀ = c₀ • Lτ u₀ + c₁ • Lτ u₁ := by
    rw [hw₀, Lτ.map_add, Lτ.map_smul c₀ u₀, Lτ.map_smul c₁ u₁]
  have hLτ1 : Lτ w₁ = d₀ • Lτ u₀ + d₁ • Lτ u₁ := by
    rw [hw₁, Lτ.map_add, Lτ.map_smul d₀ u₀, Lτ.map_smul d₁ u₁]
  change gramDet2 g (N.Φ (y₀, N.τ_end y₀)) (Lb w₀) (Lb w₁) ≤
    gramDet2 g (N.Φ (y₀, τ₀)) (Lτ w₀) (Lτ w₁)
  rw [hLb0, hLb1, hLτ0, hLτ1, gramDet2_linear_comb, gramDet2_linear_comb]
  exact mul_le_mul_of_nonneg_left hode (sq_nonneg _)

/-- **Two-Leg Hitting-Patch `gramDet2` Non-Expansion (`two_leg_hitting_patch_gramDet2_le`):**
whenever a locally smooth hitting triple `(s_hit, y_hit, τ_hit)` from an open patch in `F.U_S ⊆ S`
to `N : AchronalIncomingNullSheet g T D S_set B₀` satisfies
`F.rayMap D hs σ (x, s_hit x) = N.Φ (y_hit x, τ_hit x)` near `x₀` with `0 ≤ s_hit x₀`,
`0 ≤ τ_hit x₀ ≤ N.τ_end (y_hit x₀)`, and `F.rayMap D hs σ (x₀, s_hit x₀) ∉ I^+(S)`, the induced
map `y_hit : S → B₀` from `(S, W.ι)` to `(B₀, N.endCut)` does not increase `gramDet2` at `x₀`. -/
theorem two_leg_hitting_patch_gramDet2_le
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hncc : SatisfiesNullConvergence g D hs ht)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool)
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀)
    {x₀ : S} (hx₀ : x₀ ∈ F.U_S)
    {s_hit : S → ℝ} {y_hit : S → B₀} {τ_hit : S → ℝ}
    (hs_md : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) s_hit x₀)
    (hy_md : MDifferentiableAt I₂ I₂ y_hit x₀)
    (hτ_md : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) τ_hit x₀)
    (hs₀_nonneg : 0 ≤ s_hit x₀)
    (hs₀_dom : (x₀, s_hit x₀) ∈ F.rayDomain D hs σ)
    (hτ₀_mem : τ_hit x₀ ∈ Icc (0 : ℝ) (N.τ_end (y_hit x₀)))
    (hq₀_not_chron : F.rayMap D hs σ (x₀, s_hit x₀) ∉ T.chronologicalFuture (Set.range W.ι))
    (hhit_ev : (fun x => F.rayMap D hs σ (x, s_hit x)) =ᶠ[𝓝 x₀]
      fun x => N.Φ (y_hit x, τ_hit x))
    (w₀ w₁ : TangentSpace I₂ x₀) :
    gramDet2 g (N.endCut (y_hit x₀))
      (mfderiv I₂ I₄ N.endCut (y_hit x₀) (mfderiv I₂ I₂ y_hit x₀ w₀))
      (mfderiv I₂ I₄ N.endCut (y_hit x₀) (mfderiv I₂ I₂ y_hit x₀ w₁)) ≤
    gramDet2 g (W.ι x₀)
      (mfderiv I₂ I₄ W.ι x₀ w₀)
      (mfderiv I₂ I₄ W.ι x₀ w₁) := by
  have hq_U : (y_hit x₀, τ_hit x₀) ∈ N.U_sheet := N.domain_sub hτ₀_mem
  have hp_eq : N.Φ (y_hit x₀, τ_hit x₀) = F.rayMap D hs σ (x₀, s_hit x₀) :=
    hhit_ev.symm.self_of_nhds
  have hcast : ∀ w : TangentSpace I₂ x₀,
      id (α := V₄) (mfderiv I₂ I₄ (fun x => N.Φ (y_hit x, τ_hit x)) x₀ w) =
        id (α := V₄) (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ w) := by
    intro w
    exact congrArg (fun L_map => id (α := V₄) (L_map w))
      (hhit_ev.symm.mfderiv_eq (I := I₂) (I' := I₄))
  calc gramDet2 g (N.endCut (y_hit x₀))
        (mfderiv I₂ I₄ N.endCut (y_hit x₀) (mfderiv I₂ I₂ y_hit x₀ w₀))
        (mfderiv I₂ I₄ N.endCut (y_hit x₀) (mfderiv I₂ I₂ y_hit x₀ w₁))
      = gramDet2 g (N.Φ (y_hit x₀, N.τ_end (y_hit x₀)))
          (mfderiv I₂ I₄ (fun y' => N.Φ (y', N.τ_end (y_hit x₀))) (y_hit x₀)
            (mfderiv I₂ I₂ y_hit x₀ w₀))
          (mfderiv I₂ I₄ (fun y' => N.Φ (y', N.τ_end (y_hit x₀))) (y_hit x₀)
            (mfderiv I₂ I₂ y_hit x₀ w₁)) :=
          N.gramDet2_endCut_eq (y_hit x₀) (mfderiv I₂ I₂ y_hit x₀ w₀) (mfderiv I₂ I₂ y_hit x₀ w₁)
    _ ≤ gramDet2 g (N.Φ (y_hit x₀, τ_hit x₀))
          (mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_hit x₀)) (y_hit x₀)
            (mfderiv I₂ I₂ y_hit x₀ w₀))
          (mfderiv I₂ I₄ (fun y' => N.Φ (y', τ_hit x₀)) (y_hit x₀)
            (mfderiv I₂ I₂ y_hit x₀ w₁)) :=
          sheet_focusing_gramDet2_le D hcompat ht hs hncc N (y_hit x₀) hτ₀_mem
            (mfderiv I₂ I₂ y_hit x₀ w₀) (mfderiv I₂ I₂ y_hit x₀ w₁)
    _ = gramDet2 g (N.Φ (y_hit x₀, τ_hit x₀))
          (mfderiv I₂ I₄ (fun x => N.Φ (y_hit x, τ_hit x)) x₀ w₀)
          (mfderiv I₂ I₄ (fun x => N.Φ (y_hit x, τ_hit x)) x₀ w₁) :=
          (N.gramDet2_sheet_comp hy_md hτ_md hq_U w₀ w₁).symm
    _ = gramDet2 g (F.rayMap D hs σ (x₀, s_hit x₀))
          (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ w₀)
          (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x)) x₀ w₁) :=
          gramDet2_congr g hp_eq (hcast w₀) (hcast w₁)
    _ = gramDet2 g (F.rayMap D hs σ (x₀, s_hit x₀))
          (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x₀)) x₀ w₀)
          (mfderiv I₂ I₄ (fun x => F.rayMap D hs σ (x, s_hit x₀)) x₀ w₁) :=
          rayMap_gramDet2_comp_eq D hcompat ht hs F σ hx₀ hs_md hs₀_dom w₀ w₁
    _ ≤ gramDet2 g (W.ι x₀)
          (mfderiv I₂ I₄ W.ι x₀ w₀)
          (mfderiv I₂ I₄ W.ι x₀ w₁) :=
          ray_focusing_gramDet2_le D hcompat ht hs hncc F σ hx₀ hs₀_nonneg hs₀_dom
            hq₀_not_chron w₀ w₁

end TruthMines.Results.TrappedSurfaceVisibility
