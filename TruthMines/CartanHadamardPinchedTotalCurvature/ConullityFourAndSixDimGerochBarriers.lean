import TruthMines.CartanHadamardPinchedTotalCurvature.NewtonTransformsAndFiveDimPinching

/-!
# Conullity-Four Sharpness, Six-Dimensional Geroch Pinched Positive-Pfaffian SOS Certificates, and Six-Dimensional Algebraic Profile Barriers

This module establishes the barrier and sharpness results completing the
`CartanHadamardPinchedTotalCurvature` program across dimensions $n \ge 5$:

1. **Conullity-four sharpness of Ghomi's positive-nullity theorem**
   (`hyperbolicFourProductTensor`, `hyperbolicFourProduct_nullspace_iff`,
   `conullityFour_fourSlice_pfaffian_exceeds_gaussKronecker`,
   `conullityFour_fiveDim_pointwise_pfaffian_exceeds_gaussKronecker`,
   `conullityFour_allDim_positive_product_comparison`), proving that the product
   algebraic curvature tensor $R_{\mathbb{H}^4(-c^2) \times \mathbb{R}^k}$ ($n = 4 + k$)
   has nonpositive sectional curvature $-c^2 \le K \le 0$ and exact nullspace
   $\{z \mid \pi_4(z) = 0\}$ of dimension $k = n - 4$ (conullity $4$), while its
   4-dimensional hyperbolic-slice Gauss-Pfaffian $(c^2 - \varepsilon^2)^2$ strictly exceeds
   the 4-dimensional Gauss-Kronecker product $\varepsilon^4$ whenever
   $0 < \varepsilon < c / \sqrt{2}$ (demonstrating in dimension $n = 5$, $\mu = 1$, exact
   pointwise sharpness of Ghomi's hypersurface dominance $\mathrm{Pf}_\Gamma \le GK$ under
   $\mu \ge n - 3$ in `arXiv:2605.24638v2`, Theorem 1.1, together with the corresponding
   algebraic positive-factor product comparison).
2. **Kulkarni-Kostant-Kashiwada negative-operator Pfaffian barrier vs. explicit
   $SO(3)$-invariant six-dimensional Geroch pinched negative-curvature positive-Pfaffian
   SOS certificate** (`sixDim_negative_operator_pfaffian_bound`,
   `sixDim_negative_curvature_operator_barrier`,
   `sixDim_geroch_pinched_positive_pfaffian_theorem`,
   `sixDim_plucker_modification_pfaffian_sign_flip`):
   - Every symmetric bivector operator $M$ on $\Lambda^2(\mathbb{R}^6)$ satisfying
     $\langle M \omega, \omega \rangle \le -\lambda \|\omega\|^2$ across all bivectors
     $\omega \in \Lambda^2(\mathbb{R}^6)$ ($\lambda \ge 0$) satisfies
     $\mathrm{Pf}_6(M) \le -\lambda^3 \le 0$.
   - By contrast, on the Grassmannian cone of decomposable bivectors $\omega = u \wedge v$
     cut out by the fifteen Plucker quadrics, our explicit $SO(3)$-invariant rational
     curvature tensor `gerochPinchedSixTensor` $\in \mathcal{R}_6$ satisfies strictly
     pinched negative sectional curvature $-1 \le K_R \le -1/61 < 0$ across all
     two-planes in $\mathbb{R}^6$ (certified by explicit degree-four polynomial
     sum-of-squares identities) while having strictly **positive** six-dimensional
     Gauss-Bonnet Pfaffian $\mathrm{Pf}_6(R) = 471 / 226981 > 0$.
3. **Six-dimensional algebraic curvature-and-measure profile comparison and bounded
   mean-curvature-ratio defect rescue**
   (`sixDim_note_algebraic_profile_ratio_unbounded`,
   `sixDim_bounded_mean_curvature_ratio_pinching_rescue`), proving that free positive
   scalar-and-curvature-tuple profiles `(vol, area, kap)` admit arbitrarily large ratios
   `(area * σ_1(kap)) / (vol + area * σ_3(kap))` (illustrating the algebraic obstruction
   noted in Note 7.3 of Ghomi, `arXiv:2608.12020`, without claiming realization by an
   integrated domain), whereas assuming a linear ratio bound `Mone ≤ Λ * vol` in the
   Note 7.3 defect expression yields nonnegativity for $\lambda \ge 1 - \frac{15}{8 C_6 (1 + \Lambda)}$.
-/

namespace TruthMines.CartanHadamardPinchedTotalCurvature

open scoped BigOperators Matrix

/-! ### Conullity-Four Sharpness of Ghomi's Nullity Theorem (`arXiv:2605.24638v2`) -/

/-- Orthogonal projection `π_4 : ℝ^{4 + k} →ₗ[ℝ] ℝ⁴` onto the first four coordinates. -/
def projFirstFour (k : ℕ) : (Fin (4 + k) → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := x (Fin.castAdd k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Isometric inclusion `ι_4 : ℝ⁴ →ₗ[ℝ] ℝ^{4 + k}` into the first four coordinates. -/
def inclFirstFour (k : ℕ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin (4 + k) → ℝ) where
  toFun u j :=
    if h : j.1 < 4 then u ⟨j.1, h⟩ else 0
  map_add' u v := by
    funext j
    by_cases h : j.1 < 4 <;> simp [h]
  map_smul' c u := by
    funext j
    by_cases h : j.1 < 4 <;> simp [h]

lemma projFirstFour_apply_inclFirstFour (k : ℕ) (u : Fin 4 → ℝ) :
    projFirstFour k (inclFirstFour k u) = u := by
  funext i
  simp [projFirstFour, inclFirstFour, i.2]

lemma projFirstFour_gramAreaSq_le (k : ℕ) (x y : Fin (4 + k) → ℝ) :
    gramAreaSq (projFirstFour k x) (projFirstFour k y) ≤ gramAreaSq x y := by
  have htwo :
      2 * gramAreaSq (projFirstFour k x) (projFirstFour k y) ≤ 2 * gramAreaSq x y := by
    rw [two_mul_gramAreaSq_eq_sum_sq, two_mul_gramAreaSq_eq_sum_sq]
    have h1 :
        ∑ a : Fin (4 + k), ∑ b : Fin (4 + k), (x a * y b - x b * y a) ^ 2 =
          (∑ i : Fin 4, ∑ b : Fin (4 + k),
            (x (Fin.castAdd k i) * y b - x b * y (Fin.castAdd k i)) ^ 2) +
          (∑ r : Fin k, ∑ b : Fin (4 + k),
            (x (Fin.natAdd 4 r) * y b - x b * y (Fin.natAdd 4 r)) ^ 2) :=
      Fin.sum_univ_add _
    rw [h1]
    have hnn_outer :
        0 ≤ ∑ r : Fin k, ∑ b : Fin (4 + k),
          (x (Fin.natAdd 4 r) * y b - x b * y (Fin.natAdd 4 r)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinner :
        ∑ i : Fin 4, ∑ j : Fin 4,
            (projFirstFour k x i * projFirstFour k y j -
              projFirstFour k x j * projFirstFour k y i) ^ 2 ≤
          ∑ i : Fin 4, ∑ b : Fin (4 + k),
            (x (Fin.castAdd k i) * y b - x b * y (Fin.castAdd k i)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fin.sum_univ_add]
      have hnn_in :
          0 ≤ ∑ r : Fin k,
            (x (Fin.castAdd k i) * y (Fin.natAdd 4 r) -
              x (Fin.natAdd 4 r) * y (Fin.castAdd k i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [projFirstFour, LinearMap.coe_mk, AddHom.coe_mk]
      linarith
    linarith
  linarith

/-- Product Cartan-Hadamard algebraic curvature tensor on `ℍ⁴(-c²) × ℝ^k` (`n = 4 + k`),
having conullity `4` and nullity `k = n - 4`. -/
def hyperbolicFourProductTensor (k : ℕ) (c : ℝ) : AlgebraicCurvatureTensor (4 + k) :=
  (constCurvatureTensor 4 (-(c ^ 2))).pullback (projFirstFour k)

/-- Nonpositive pinching `-c² ≤ K ≤ 0` of `ℍ⁴(-c²) × ℝ^k` across all two-planes in `ℝ^{4 + k}`. -/
theorem hyperbolicFourProduct_isPinched (k : ℕ) (c : ℝ) :
    IsPinchedCurvature (hyperbolicFourProductTensor k c) (-(c ^ 2)) 0 := by
  intro x y
  unfold hyperbolicFourProductTensor
  change -(c ^ 2) * gramAreaSq x y ≤
      (constCurvatureTensor 4 (-(c ^ 2))).eval
        (projFirstFour k x) (projFirstFour k y) (projFirstFour k x) (projFirstFour k y) ∧
    (constCurvatureTensor 4 (-(c ^ 2))).eval
        (projFirstFour k x) (projFirstFour k y) (projFirstFour k x) (projFirstFour k y) ≤
      0 * gramAreaSq x y
  rw [constCurvatureTensor_sectional]
  have hle := projFirstFour_gramAreaSq_le k x y
  have hnn := gramAreaSq_nonneg (projFirstFour k x) (projFirstFour k y)
  have hc_nn : 0 ≤ c ^ 2 := sq_nonneg c
  constructor <;> nlinarith

/-- Membership in the curvature nullspace `{z ∈ ℝⁿ | ∀ x y w, R(z, x, y, w) = 0}`. -/
def InCurvatureNullspace {n : ℕ} (R : AlgebraicCurvatureTensor n) (z : Fin n → ℝ) : Prop :=
  ∀ x y w : Fin n → ℝ, R.eval z x y w = 0

/-- Exact nullity characterization of `ℍ⁴(-c²) × ℝ^k` (`c ≠ 0`): `z ∈ ℝ^{4 + k}` lies in the
curvature nullspace if and only if its `ℍ⁴`-projection `projFirstFour k z` vanishes, so the
nullspace has exact dimension `k = n - 4` (conullity `4`). -/
theorem hyperbolicFourProduct_nullspace_iff (k : ℕ) {c : ℝ} (hc : c ≠ 0)
    (z : Fin (4 + k) → ℝ) :
    InCurvatureNullspace (hyperbolicFourProductTensor k c) z ↔ projFirstFour k z = 0 := by
  constructor
  · intro hz
    let u : Fin 4 → ℝ := projFirstFour k z
    by_contra hu_ne
    have hnorm_pos : 0 < euclidNormSq u :=
      lt_of_le_of_ne (euclidNormSq_nonneg u)
        (Ne.symm fun h0 => hu_ne ((euclidNormSq_eq_zero_iff u).mp h0))
    let s : ℝ := Real.sqrt (euclidNormSq u)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = euclidNormSq u := Real.sq_sqrt (le_of_lt hnorm_pos)
    let u_unit : Fin 4 → ℝ := (1 / s) • u
    have hu_unit : euclidNormSq u_unit = 1 := by
      unfold euclidNormSq
      rw [euclidDot_smul_left, euclidDot_comm u, euclidDot_smul_left]
      change (1 / s) * ((1 / s) * euclidNormSq u) = 1
      rw [← hs_sq]; field_simp [hs_ne]
    let v : Fin 4 → ℝ := quatExtendUnitVec u_unit 1
    have hv_unit : euclidNormSq v = 1 := by
      simpa [euclidNormSq] using quatExtendUnitVec_orthonormal u_unit hu_unit 1 1
    have huv_orth : euclidDot u v = 0 := by
      have horth01 : euclidDot u_unit v = 0 := by
        have h := quatExtendUnitVec_orthonormal u_unit hu_unit 0 1
        simpa [quatExtendUnitVec_zero, v] using h
      have hu_eq : u = s • u_unit := by
        dsimp only [u_unit]; rw [smul_smul]; field_simp [hs_ne]; simp
      rw [hu_eq, euclidDot_smul_left, horth01, mul_zero]
    have heval := hz (inclFirstFour k v) z (inclFirstFour k v)
    change (constCurvatureTensor 4 (-(c ^ 2))).eval u
      (projFirstFour k (inclFirstFour k v)) u
      (projFirstFour k (inclFirstFour k v)) = 0 at heval
    rw [projFirstFour_apply_inclFirstFour, constCurvatureTensor_sectional] at heval
    have harea : gramAreaSq u v = euclidNormSq u := by
      unfold gramAreaSq; rw [hv_unit, huv_orth]; ring
    rw [harea] at heval
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    nlinarith
  · intro hz x y w
    unfold hyperbolicFourProductTensor
    change (constCurvatureTensor 4 (-(c ^ 2))).eval
      (projFirstFour k z) (projFirstFour k x) (projFirstFour k y) (projFirstFour k w) = 0
    rw [hz, (constCurvatureTensor 4 (-(c ^ 2))).zero_first]

/-- Every flat-factor basis vector `e_{4 + r}` (`r : Fin k`) lies in the curvature nullspace
of `ℍ⁴(-c²) × ℝ^k`. -/
lemma hyperbolicFourProduct_flat_nullspace (k : ℕ) (c : ℝ) (r : Fin k) :
    InCurvatureNullspace (hyperbolicFourProductTensor k c) (stdBasisVec (Fin.natAdd 4 r)) := by
  intro x y w
  have hz : projFirstFour k (stdBasisVec (Fin.natAdd 4 r)) = 0 := by
    funext i
    simp only [projFirstFour, LinearMap.coe_mk, AddHom.coe_mk, stdBasisVec, Pi.zero_apply]
    have hne : Fin.castAdd k i ≠ Fin.natAdd 4 r := by
      intro heq
      have hval := congr_arg Fin.val heq
      simp at hval
      omega
    simp [hne]
  unfold hyperbolicFourProductTensor
  change (constCurvatureTensor 4 (-(c ^ 2))).eval
    (projFirstFour k (stdBasisVec (Fin.natAdd 4 r))) _ _ _ = 0
  rw [hz, (constCurvatureTensor 4 (-(c ^ 2))).zero_first]

/-- Four-dimensional hyperbolic-slice Gauss-Pfaffian excess across all dimensions `n = 4 + k`:
pulling back `hyperbolicFourProductTensor k c` along `inclFirstFour k : ℝ⁴ →ₗ[ℝ] ℝ^{4 + k}`
and adding the umbilical 4D Kulkarni-Nomizu shape-operator term `diag(ε, ε, ε, ε)` yields
`Pf_4 = (c² - ε²)² > ε⁴ = GK` whenever `0 < c`, `0 < ε`, and `2 ε² < c²`. -/
theorem conullityFour_fourSlice_pfaffian_exceeds_gaussKronecker
    (k : ℕ) {c eps : ℝ} (hc : 0 < c) (_heps_pos : 0 < eps) (heps_lt : 2 * eps ^ 2 < c ^ 2) :
    let R := hyperbolicFourProductTensor k c
    let L := inclFirstFour k
    let kap : Fin 4 → ℝ := fun _ => eps
    fourDimGaussKronecker kap <
      fourDimPfaffian
        (R.pullback L + halfKulkarniNomizu (Matrix.diagonal kap) (Matrix.isSymm_diagonal kap)) := by
  intro R L kap
  have hpull : R.pullback L = constCurvatureTensor 4 (-(c ^ 2)) := by
    ext x y z w
    dsimp only [R, L, hyperbolicFourProductTensor, AlgebraicCurvatureTensor.pullback]
    simp only [projFirstFour_apply_inclFirstFour]
  rw [hpull, fourDimPfaffian_gauss_equation_identity, fourDimPfaffian_constCurvature]
  unfold fourDimGaussKronecker fourDimLinearCurvatureTerm constCurvatureTensor stdBasisVec euclidDot
  dsimp only [kap]
  simp only [Fin.sum_univ_four]
  norm_num
  have hpos : 0 < c ^ 2 * (c ^ 2 - 2 * eps ^ 2) := mul_pos (sq_pos_of_pos hc) (by linarith)
  nlinarith

/-- Sharpness of Ghomi's nullity threshold `μ ≥ n - 3` (`arXiv:2605.24638v2`, Theorem 1.1) in
dimension `n = 5` (`μ = 1 = 5 - 4`, `ℍ⁴(-c²) × ℝ`): on a 4-dimensional hypersurface tangent
hyperplane orthogonal to the flat `ℝ`-factor with umbilical principal curvatures `(ε, ε, ε, ε)`
(`0 < ε < c / √2`), the intrinsic 4D Gauss-Bonnet Pfaffian strictly **exceeds** the
Gauss-Kronecker curvature `GK = ε⁴`, violating Ghomi's pointwise inequality `Pf_Γ ≤ GK`. -/
theorem conullityFour_fiveDim_pointwise_pfaffian_exceeds_gaussKronecker
    {c eps : ℝ} (hc : 0 < c) (heps_pos : 0 < eps) (heps_lt : 2 * eps ^ 2 < c ^ 2) :
    let R := hyperbolicFourProductTensor 1 c
    let L := inclFirstFour 1
    let kap : Fin 4 → ℝ := fun _ => eps
    fourDimGaussKronecker kap <
      fourDimPfaffian
        (R.pullback L + halfKulkarniNomizu (Matrix.diagonal kap) (Matrix.isSymm_diagonal kap)) :=
  conullityFour_fourSlice_pfaffian_exceeds_gaussKronecker 1 hc heps_pos heps_lt

/-- Algebraic positive-product comparison complementing the 4D hyperbolic-slice Pfaffian excess:
for any tuple of positive scalars `transCurv : Fin k → ℝ`, multiplying the strict scalar
inequality `ε⁴ < (c² - ε²)²` (`0 < c`, `2 ε² < c²`) by `∏ r, transCurv r > 0` preserves strict
inequality. (Note: this is purely the algebraic product inequality; for `k ≥ 2` it does not
identify `(c² - ε²)² ∏ r, transCurv r` with the odd/higher-dimensional boundary Chern
transgression density.) -/
theorem conullityFour_allDim_positive_product_comparison
    (k : ℕ) {c eps : ℝ} (hc : 0 < c) (_heps_pos : 0 < eps) (heps_lt : 2 * eps ^ 2 < c ^ 2)
    (transCurv : Fin k → ℝ) (htrans : ∀ r : Fin k, 0 < transCurv r) :
    eps ^ 4 * (∏ r : Fin k, transCurv r) <
      ((c ^ 2 - eps ^ 2) ^ 2) * (∏ r : Fin k, transCurv r) := by
  have hprod_pos : 0 < ∏ r : Fin k, transCurv r :=
    Finset.prod_pos fun r _ => htrans r
  have hdiff : eps ^ 4 < (c ^ 2 - eps ^ 2) ^ 2 := by
    have : (c ^ 2 - eps ^ 2) ^ 2 - eps ^ 4 = c ^ 2 * (c ^ 2 - 2 * eps ^ 2) := by ring
    have hpos : 0 < c ^ 2 * (c ^ 2 - 2 * eps ^ 2) := mul_pos (sq_pos_of_pos hc) (by linarith)
    linarith
  exact mul_lt_mul_of_pos_right hdiff hprod_pos

/-! ### Six-Dimensional Gauss-Bonnet Pfaffian and Negative Bivector-Operator Barrier -/

/-- Lexicographic enumeration of the fifteen coordinate two-planes `(a, b)` (`0 ≤ a < b < 6`)
forming the standard orthonormal basis of `Λ²(ℝ⁶)`. -/
def sixPairs : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5) | 9 => (2, 3)
  | 10 => (2, 4) | 11 => (2, 5) | 12 => (3, 4) | 13 => (3, 5) | _ => (4, 5)

/-- The fifteen signed partitions of `{0, 1, 2, 3, 4, 5}` into three unordered coordinate pairs,
indexed by `(sign, pair_1, pair_2, pair_3)`. -/
def sixMatchingsInt : Fin 15 → ℤ × Fin 15 × Fin 15 × Fin 15
  | 0 => (1, 0, 9, 14)   | 1 => (-1, 0, 10, 13) | 2 => (1, 0, 11, 12)
  | 3 => (-1, 1, 6, 14)  | 4 => (1, 1, 7, 13)   | 5 => (-1, 1, 8, 12)
  | 6 => (1, 2, 5, 14)   | 7 => (-1, 2, 7, 11)  | 8 => (1, 2, 8, 10)
  | 9 => (-1, 3, 5, 13)  | 10 => (1, 3, 6, 11)  | 11 => (-1, 3, 8, 9)
  | 12 => (1, 4, 5, 12)  | 13 => (-1, 4, 6, 10) | _ => (1, 4, 7, 9)

/-- Integer 6D Pfaffian numerator `15 * Pf_6(M)` on `15 × 15` integer matrices. -/
def intPfSixSum (M : Fin 15 → Fin 15 → ℤ) : ℤ :=
  ∑ p : Fin 15, ∑ q : Fin 15,
    let mp := sixMatchingsInt p
    let mq := sixMatchingsInt q
    let i1 := mp.2.1; let i2 := mp.2.2.1; let i3 := mp.2.2.2
    let j1 := mq.2.1; let j2 := mq.2.2.1; let j3 := mq.2.2.2
    mp.1 * mq.1 *
      (M i1 j1 * (M i2 j2 * M i3 j3 + M i2 j3 * M i3 j2) +
       M i1 j2 * (M i2 j1 * M i3 j3 + M i2 j3 * M i3 j1) +
       M i1 j3 * (M i2 j1 * M i3 j2 + M i2 j2 * M i3 j1))

/-- Normalized six-dimensional Gauss-Bonnet operator Pfaffian on `15 × 15` real matrices
representing symmetric operators on `Λ²(ℝ⁶)`, normalized so `Pf_6(c I_{15}) = c³`. -/
noncomputable def sixDimOperatorPfaffian (M : Matrix (Fin 15) (Fin 15) ℝ) : ℝ :=
  (∑ p : Fin 15, ∑ q : Fin 15,
    (sixMatchingsInt p).1 * (sixMatchingsInt q).1 *
      (M (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.1 *
        (M (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.1 *
          M (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.2 +
         M (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.2 *
          M (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.1) +
       M (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.2.1 *
        (M (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.1 *
          M (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.2 +
         M (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.2 *
          M (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.1) +
       M (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.2.2 *
        (M (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.1 *
          M (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.1 +
         M (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.1 *
          M (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.1))) / 15

/-- Matrix of a six-dimensional algebraic curvature tensor `R ∈ ℛ₆` in the fifteen-element
orthonormal bivector basis `sixPairs`. -/
def sixBivectorMatrix (R : AlgebraicCurvatureTensor 6) : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j =>
    R.eval (stdBasisVec (sixPairs i).1) (stdBasisVec (sixPairs i).2)
      (stdBasisVec (sixPairs j).1) (stdBasisVec (sixPairs j).2)

/-- Normalized six-dimensional Gauss-Bonnet Pfaffian `Pf_6(R)` (`Pf_6(R_c) = c³`, so
`Pf_6(R_{-1}) = -1` as in Ghomi, `arXiv:2608.12020`, Note 7.3). -/
noncomputable def sixDimPfaffian (R : AlgebraicCurvatureTensor 6) : ℝ :=
  sixDimOperatorPfaffian (sixBivectorMatrix R)

lemma sixDimOperatorPfaffian_intCast (M : Fin 15 → Fin 15 → ℤ) :
    sixDimOperatorPfaffian (fun i j => (M i j : ℝ)) = (intPfSixSum M : ℝ) / 15 := by
  unfold sixDimOperatorPfaffian intPfSixSum
  dsimp only
  push_cast
  rfl

lemma sixDimOperatorPfaffian_smul (c : ℝ) (M : Matrix (Fin 15) (Fin 15) ℝ) :
    sixDimOperatorPfaffian (c • M) = c ^ 3 * sixDimOperatorPfaffian M := by
  unfold sixDimOperatorPfaffian
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma sixDimOperatorPfaffian_neg (M : Matrix (Fin 15) (Fin 15) ℝ) :
    sixDimOperatorPfaffian (-M) = -sixDimOperatorPfaffian M := by
  have h : -M = (-1 : ℝ) • M := by ext i j; simp
  rw [h, sixDimOperatorPfaffian_smul]
  ring

lemma sixDimOperatorPfaffian_one :
    sixDimOperatorPfaffian (1 : Matrix (Fin 15) (Fin 15) ℝ) = 1 := by
  let Iint : Fin 15 → Fin 15 → ℤ := fun i j => if i = j then 1 else 0
  have heq : (1 : Matrix (Fin 15) (Fin 15) ℝ) = (fun i j => (Iint i j : ℝ)) := by
    ext i j
    dsimp only [Iint]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hint : intPfSixSum Iint = 15 := by
    unfold intPfSixSum
    simp_rw [Fin.sum_univ_def]
    decide
  rw [heq, sixDimOperatorPfaffian_intCast, hint]
  norm_num

/-- Standard basis vector in `Fin 6 → ℤ`. -/
def stdBasisVecSixInt (a : Fin 6) : Fin 6 → ℤ :=
  fun b => if b = a then 1 else 0

lemma stdBasisVec_six_eq_intCast (a b : Fin 6) :
    (stdBasisVec a : Fin 6 → ℝ) b = (stdBasisVecSixInt a b : ℝ) := by
  unfold stdBasisVec stdBasisVecSixInt
  by_cases h : b = a <;> simp [h]

/-- On every six-dimensional space form `R_c`, `Pf_6(R_c) = c³` (in particular
`Pf_6(R_{-1}) = -1`). -/
theorem sixDimPfaffian_constCurvature (c : ℝ) :
    sixDimPfaffian (constCurvatureTensor 6 c) = c ^ 3 := by
  let C1int : Fin 15 → Fin 15 → ℤ := fun i j =>
    (if (sixPairs i).1 = (sixPairs j).1 then 1 else 0) *
      (if (sixPairs i).2 = (sixPairs j).2 then 1 else 0) -
    (if (sixPairs i).1 = (sixPairs j).2 then 1 else 0) *
      (if (sixPairs i).2 = (sixPairs j).1 then 1 else 0)
  have hC1 : ∀ i j : Fin 15, C1int i j = if i = j then 1 else 0 := by decide
  have hmat : sixBivectorMatrix (constCurvatureTensor 6 c) =
      c • (1 : Matrix (Fin 15) (Fin 15) ℝ) := by
    ext i j
    have hdot : ∀ a b : Fin 6,
        euclidDot (stdBasisVec a) (stdBasisVec b) = (if a = b then (1 : ℝ) else 0) := by
      intro a b
      simp [euclidDot, stdBasisVec, eq_comm]
    change c * (euclidDot (stdBasisVec (sixPairs i).1) (stdBasisVec (sixPairs j).1) *
          euclidDot (stdBasisVec (sixPairs i).2) (stdBasisVec (sixPairs j).2) -
        euclidDot (stdBasisVec (sixPairs i).1) (stdBasisVec (sixPairs j).2) *
          euclidDot (stdBasisVec (sixPairs i).2) (stdBasisVec (sixPairs j).1)) =
      c * (if i = j then (1 : ℝ) else 0)
    rw [hdot, hdot, hdot, hdot]
    have hcast :
        ((if (sixPairs i).1 = (sixPairs j).1 then (1 : ℝ) else 0) *
          (if (sixPairs i).2 = (sixPairs j).2 then (1 : ℝ) else 0) -
         (if (sixPairs i).1 = (sixPairs j).2 then (1 : ℝ) else 0) *
          (if (sixPairs i).2 = (sixPairs j).1 then (1 : ℝ) else 0)) =
        (C1int i j : ℝ) := by
      dsimp only [C1int]
      push_cast
      split_ifs <;> rfl
    rw [hcast, hC1 i j]
    by_cases h : i = j <;> simp [h]
  unfold sixDimPfaffian
  rw [hmat, sixDimOperatorPfaffian_smul, sixDimOperatorPfaffian_one, mul_one]

/-- Top exterior triple-wedge pairing `(ω₁ ∧ ω₂ ∧ ω₃) / vol₆` on three bivectors
`ω₁, ω₂, ω₃ ∈ Λ²(ℝ⁶)`. -/
def sixTripleWedge (w₁ w₂ w₃ : Fin 15 → ℝ) : ℝ :=
  ∑ p : Fin 15,
    (sixMatchingsInt p).1 *
      (w₁ (sixMatchingsInt p).2.1 *
        (w₂ (sixMatchingsInt p).2.2.1 * w₃ (sixMatchingsInt p).2.2.2 +
         w₂ (sixMatchingsInt p).2.2.2 * w₃ (sixMatchingsInt p).2.2.1) +
       w₁ (sixMatchingsInt p).2.2.1 *
        (w₂ (sixMatchingsInt p).2.1 * w₃ (sixMatchingsInt p).2.2.2 +
         w₂ (sixMatchingsInt p).2.2.2 * w₃ (sixMatchingsInt p).2.1) +
       w₁ (sixMatchingsInt p).2.2.2 *
        (w₂ (sixMatchingsInt p).2.1 * w₃ (sixMatchingsInt p).2.2.1 +
         w₂ (sixMatchingsInt p).2.2.1 * w₃ (sixMatchingsInt p).2.1))

/-- Spectral triple-wedge factorization of the 6D operator Pfaffian:
for any `15 × 15` matrix `U` and diagonal weights `d : Fin 15 → ℝ`,
`Pf_6(U diag(d) Uᵀ) = (1 / 90) ∑_{k₁, k₂, k₃} d_{k₁} d_{k₂} d_{k₃} (sixTripleWedge U_{·,k₁} U_{·,k₂} U_{·,k₃})²`. -/
lemma sixDimOperatorPfaffian_conj_diagonal
    (U : Matrix (Fin 15) (Fin 15) ℝ) (d : Fin 15 → ℝ) :
    sixDimOperatorPfaffian (U * Matrix.diagonal d * Uᵀ) =
      (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
        d k₁ * d k₂ * d k₃ *
          (sixTripleWedge (fun i => U i k₁) (fun i => U i k₂) (fun i => U i k₃)) ^ 2) / 90 := by
  let N : Fin 15 → Fin 15 → ℝ := fun a b => ∑ k : Fin 15, d k * U a k * U b k
  have hUN : U * Matrix.diagonal d * Uᵀ = N := by
    ext a b
    dsimp only [N]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hUN]
  have htriple_prod : ∀ f₁ f₂ f₃ : Fin 15 → ℝ,
      (∑ k₁ : Fin 15, f₁ k₁) * (∑ k₂ : Fin 15, f₂ k₂) * (∑ k₃ : Fin 15, f₃ k₃) =
        ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, f₁ k₁ * f₂ k₂ * f₃ k₃ := by
    intro f₁ f₂ f₃
    have h12 : (∑ k₁ : Fin 15, f₁ k₁) * (∑ k₂ : Fin 15, f₂ k₂) =
        ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, f₁ k₁ * f₂ k₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
    rw [h12, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.mul_sum]
  let F : Fin 15 → Fin 15 → Fin 15 → Fin 15 → Fin 15 → Fin 15 → ℝ :=
    fun a₁ a₂ a₃ k₁ k₂ k₃ =>
      U a₁ k₁ * (U a₂ k₂ * U a₃ k₃ + U a₂ k₃ * U a₃ k₂) +
        U a₁ k₂ * (U a₂ k₁ * U a₃ k₃ + U a₂ k₃ * U a₃ k₁) +
        U a₁ k₃ * (U a₂ k₁ * U a₃ k₂ + U a₂ k₂ * U a₃ k₁)
  have hterm : ∀ i1 i2 i3 j1 j2 j3 : Fin 15,
      6 * (N i1 j1 * (N i2 j2 * N i3 j3 + N i2 j3 * N i3 j2) +
           N i1 j2 * (N i2 j1 * N i3 j3 + N i2 j3 * N i3 j1) +
           N i1 j3 * (N i2 j1 * N i3 j2 + N i2 j2 * N i3 j1)) =
        ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
          d k₁ * d k₂ * d k₃ * F i1 i2 i3 k₁ k₂ k₃ * F j1 j2 j3 k₁ k₂ k₃ := by
    intro i1 i2 i3 j1 j2 j3
    let G : Fin 15 → Fin 15 → Fin 15 → ℝ := fun k₁ k₂ k₃ =>
      d k₁ * d k₂ * d k₃ * (U i1 k₁ * U i2 k₂ * U i3 k₃) * F j1 j2 j3 k₁ k₂ k₃
    have h1 :
        N i1 j1 * (N i2 j2 * N i3 j3 + N i2 j3 * N i3 j2) +
          N i1 j2 * (N i2 j1 * N i3 j3 + N i2 j3 * N i3 j1) +
          N i1 j3 * (N i2 j1 * N i3 j2 + N i2 j2 * N i3 j1) =
        ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃ := by
      have hp : ∀ b₁ b₂ b₃ : Fin 15,
          N i1 b₁ * (N i2 b₂ * N i3 b₃) =
            ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
              (d k₁ * U i1 k₁ * U b₁ k₁) * (d k₂ * U i2 k₂ * U b₂ k₂) *
                (d k₃ * U i3 k₃ * U b₃ k₃) := by
        intro b₁ b₂ b₃
        rw [← mul_assoc]
        exact htriple_prod _ _ _
      simp only [mul_add, hp]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ =>
        Finset.sum_congr rfl fun k₂ _ =>
          Finset.sum_congr rfl fun k₃ _ => ?_
      dsimp only [G, F]
      ring
    rw [h1]
    have hs_132 :
        (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃) =
          ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₃ k₂ := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
    have hs_213 :
        (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃) =
          ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₂ k₁ k₃ := by
      rw [Finset.sum_comm]
    have hs_231 :
        (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃) =
          ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₂ k₃ k₁ := by
      rw [hs_132, Finset.sum_comm]
    have hs_312 :
        (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃) =
          ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₃ k₁ k₂ := by
      rw [hs_213]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
    have hs_321 :
        (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃) =
          ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₃ k₂ k₁ := by
      rw [hs_231]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
    calc
      6 * (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃)
          = (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₂ k₃) +
            (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₁ k₃ k₂) +
            (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₂ k₁ k₃) +
            (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₂ k₃ k₁) +
            (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₃ k₁ k₂) +
            (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15, G k₃ k₂ k₁) := by
              rw [← hs_132, ← hs_213, ← hs_231, ← hs_312, ← hs_321]
              ring
      _ = ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
            (G k₁ k₂ k₃ + G k₁ k₃ k₂ + G k₂ k₁ k₃ + G k₂ k₃ k₁ + G k₃ k₁ k₂ + G k₃ k₂ k₁) := by
              simp_rw [← Finset.sum_add_distrib]
      _ = ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
            d k₁ * d k₂ * d k₃ * F i1 i2 i3 k₁ k₂ k₃ * F j1 j2 j3 k₁ k₂ k₃ := by
              refine Finset.sum_congr rfl fun k₁ _ =>
                Finset.sum_congr rfl fun k₂ _ =>
                  Finset.sum_congr rfl fun k₃ _ => ?_
              dsimp only [G, F]
              ring
  unfold sixDimOperatorPfaffian
  have hmul90 :
      90 * ((∑ p : Fin 15, ∑ q : Fin 15,
        ((sixMatchingsInt p).1 : ℝ) * ((sixMatchingsInt q).1 : ℝ) *
          (N (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.1 *
            (N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.1 *
              N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.2 +
             N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.2 *
              N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.1) +
           N (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.2.1 *
            (N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.1 *
              N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.2 +
             N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.2 *
              N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.1) +
           N (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.2.2 *
            (N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.1 *
              N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.1 +
             N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.1 *
              N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.1))) / 15) =
      ∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
        d k₁ * d k₂ * d k₃ *
          (sixTripleWedge (fun i => U i k₁) (fun i => U i k₂) (fun i => U i k₃)) ^ 2 := by
    have h6 :
        ∀ S : ℝ, 90 * (S / 15) = 6 * S := fun S => by ring
    rw [h6, Finset.mul_sum]
    have hpush6 :
        (∑ p : Fin 15, 6 * ∑ q : Fin 15,
          ((sixMatchingsInt p).1 : ℝ) * ((sixMatchingsInt q).1 : ℝ) *
            (N (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.1 *
              (N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.1 *
                N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.2 +
               N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.2 *
                N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.1) +
             N (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.2.1 *
              (N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.1 *
                N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.2 +
               N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.2 *
                N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.1) +
             N (sixMatchingsInt p).2.1 (sixMatchingsInt q).2.2.2 *
              (N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.1 *
                N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.2.1 +
               N (sixMatchingsInt p).2.2.1 (sixMatchingsInt q).2.2.1 *
                N (sixMatchingsInt p).2.2.2 (sixMatchingsInt q).2.1))) =
        ∑ p : Fin 15, ∑ q : Fin 15,
          ((sixMatchingsInt p).1 : ℝ) * ((sixMatchingsInt q).1 : ℝ) *
            (∑ k₁ : Fin 15, ∑ k₂ : Fin 15, ∑ k₃ : Fin 15,
              d k₁ * d k₂ * d k₃ *
                F (sixMatchingsInt p).2.1 (sixMatchingsInt p).2.2.1 (sixMatchingsInt p).2.2.2 k₁ k₂ k₃ *
                F (sixMatchingsInt q).2.1 (sixMatchingsInt q).2.2.1 (sixMatchingsInt q).2.2.2 k₁ k₂ k₃) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hterm]
      ring
    rw [hpush6]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext q
      rw [Finset.sum_comm]
      arg 2; ext k₁
      rw [Finset.sum_comm]
      arg 2; ext k₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k₁
      rw [Finset.sum_comm]
      arg 2; ext k₂
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun k₂ _ =>
        Finset.sum_congr rfl fun k₃ _ => ?_
    unfold sixTripleWedge
    rw [sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [F]
    ring
  linarith

/-- Kulkarni-Kostant-Kashiwada 6D negative bivector-operator Pfaffian barrier:
every symmetric `15 × 15` operator `M` on `Λ²(ℝ⁶)` satisfying `⟨M ω, ω⟩ ≤ -λ ‖ω‖²` across
all bivectors `ω ∈ Λ²(ℝ⁶)` (`λ ≥ 0`) satisfies `Pf_6(M) ≤ -λ³ ≤ 0`. -/
theorem sixDim_negative_operator_pfaffian_bound
    (M : Matrix (Fin 15) (Fin 15) ℝ) (hM : M.IsHermitian)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hneg_op : ∀ w : Fin 15 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15, w i * M i j * w j) ≤ -lam * (∑ i : Fin 15, (w i) ^ 2)) :
    sixDimOperatorPfaffian M ≤ -(lam ^ 3) := by
  have hnegM : (-M).IsHermitian := hM.neg
  let U : Matrix (Fin 15) (Fin 15) ℝ := (hnegM.eigenvectorUnitary : Matrix (Fin 15) (Fin 15) ℝ)
  let d : Fin 15 → ℝ := hnegM.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hnegM.eigenvectorUnitary.2)
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hnegM.eigenvectorUnitary.2)
  have hspec : -M = U * Matrix.diagonal d * Uᵀ := by
    have hs := hnegM.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  have hUtMU : Uᵀ * (-M) * U = Matrix.diagonal d := by
    rw [hspec]
    calc
      Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUtU, one_mul, mul_one]
  have hd_lb : ∀ k : Fin 15, lam ≤ d k := by
    intro k
    let wk : Fin 15 → ℝ := fun i => U i k
    have hnorm : ∑ i : Fin 15, (wk i) ^ 2 = 1 := by
      have hkk := congr_fun (congr_fun hUtU k) k
      simpa [wk, sq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hkk
    have hquad : ∑ i : Fin 15, ∑ j : Fin 15, wk i * M i j * wk j = -d k := by
      have hkk := congr_fun (congr_fun hUtMU k) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Matrix.diagonal_apply_eq] at hkk
      have hexp :
          ∑ x : Fin 15, (∑ y : Fin 15, U y k * -M y x) * U x k =
            -(∑ i : Fin 15, ∑ j : Fin 15, wk i * M i j * wk j) := by
        dsimp only [wk]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have htest := hneg_op wk
    rw [hnorm, hquad] at htest
    linarith
  have hmono :
      sixDimOperatorPfaffian (U * Matrix.diagonal (fun _ => lam) * Uᵀ) ≤
        sixDimOperatorPfaffian (U * Matrix.diagonal d * Uᵀ) := by
    rw [sixDimOperatorPfaffian_conj_diagonal, sixDimOperatorPfaffian_conj_diagonal]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine Finset.sum_le_sum fun k₁ _ =>
      Finset.sum_le_sum fun k₂ _ =>
        Finset.sum_le_sum fun k₃ _ => ?_
    have h1 := hd_lb k₁
    have h2 := hd_lb k₂
    have h3 := hd_lb k₃
    have hprod12 : lam * lam ≤ d k₁ * d k₂ :=
      mul_le_mul h1 h2 hlam (le_trans hlam h1)
    have hprod123 : lam * lam * lam ≤ d k₁ * d k₂ * d k₃ :=
      mul_le_mul hprod12 h3 hlam (mul_nonneg (le_trans hlam h1) (le_trans hlam h2))
    exact mul_le_mul_of_nonneg_right hprod123 (sq_nonneg _)
  have hconst_diag :
      U * Matrix.diagonal (fun _ : Fin 15 => lam) * Uᵀ =
        lam • (1 : Matrix (Fin 15) (Fin 15) ℝ) := by
    have hdiag_smul : Matrix.diagonal (fun _ : Fin 15 => lam) =
        lam • (1 : Matrix (Fin 15) (Fin 15) ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hdiag_smul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUUt]
  have hlhs_val :
      sixDimOperatorPfaffian (U * Matrix.diagonal (fun _ => lam) * Uᵀ) = lam ^ 3 := by
    rw [hconst_diag, sixDimOperatorPfaffian_smul, sixDimOperatorPfaffian_one, mul_one]
  have hneg_pf := sixDimOperatorPfaffian_neg M
  rw [hspec] at hneg_pf
  linarith

/-- Corollary for curvature operators: every `R ∈ ℛ₆` whose curvature operator on `Λ²(ℝ⁶)`
satisfies `⟨R̂(ω), ω⟩ ≤ -λ ‖ω‖²` across all bivectors `ω` (`λ ≥ 0`) has `Pf_6(R) ≤ -λ³ ≤ 0`. -/
theorem sixDim_negative_curvature_operator_barrier
    (R : AlgebraicCurvatureTensor 6) {lam : ℝ} (hlam : 0 ≤ lam)
    (hneg_op : ∀ w : Fin 15 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15, w i * sixBivectorMatrix R i j * w j) ≤
        -lam * (∑ i : Fin 15, (w i) ^ 2)) :
    sixDimPfaffian R ≤ -(lam ^ 3) := by
  have hsymm : (sixBivectorMatrix R).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, sixBivectorMatrix]
    exact R.pair_symm _ _ _ _
  exact sixDim_negative_operator_pfaffian_bound (sixBivectorMatrix R) hsymm hlam hneg_op

/-! ### Explicit SO(3)-Invariant Six-Dimensional Geroch Pinched Positive-Pfaffian Certificate -/

/-- Polymorphic 33-term multilinear curvature polynomial on `(Fin 6 → A)` invariant under
`SO(3) × (ℤ/2)²` acting on `ℝ⁶ = ℝ³ ⊗ ℝ²`, with integer parameters
`(α, β, d₁, d₂, c₁, c₂) = (-1, -10, -36, -6, -25, -15)` (`β = c₁ - c₂`). -/
def gerochPoly {A : Type*} [CommRing A] (x y z w : Fin 6 → A) : A :=
  let w01_xy := x 0 * y 1 - x 1 * y 0
  let w23_xy := x 2 * y 3 - x 3 * y 2
  let w45_xy := x 4 * y 5 - x 5 * y 4
  let w01_zw := z 0 * w 1 - z 1 * w 0
  let w23_zw := z 2 * w 3 - z 3 * w 2
  let w45_zw := z 4 * w 5 - z 5 * w 4
  let intra :=
    -(w01_xy * w01_zw + w23_xy * w23_zw + w45_xy * w45_zw) -
      10 * (w01_xy * w23_zw + w23_xy * w01_zw +
            w01_xy * w45_zw + w45_xy * w01_zw +
            w23_xy * w45_zw + w45_xy * w23_zw)
  let b01 :=
    -36 * ((x 0 * y 2 - x 2 * y 0) * (z 0 * w 2 - z 2 * w 0) +
           (x 1 * y 3 - x 3 * y 1) * (z 1 * w 3 - z 3 * w 1)) -
    25 * ((x 0 * y 2 - x 2 * y 0) * (z 1 * w 3 - z 3 * w 1) +
          (x 1 * y 3 - x 3 * y 1) * (z 0 * w 2 - z 2 * w 0)) -
    6 * ((x 0 * y 3 - x 3 * y 0) * (z 0 * w 3 - z 3 * w 0) +
         (x 1 * y 2 - x 2 * y 1) * (z 1 * w 2 - z 2 * w 1)) -
    15 * ((x 0 * y 3 - x 3 * y 0) * (z 1 * w 2 - z 2 * w 1) +
          (x 1 * y 2 - x 2 * y 1) * (z 0 * w 3 - z 3 * w 0))
  let b02 :=
    -36 * ((x 0 * y 4 - x 4 * y 0) * (z 0 * w 4 - z 4 * w 0) +
           (x 1 * y 5 - x 5 * y 1) * (z 1 * w 5 - z 5 * w 1)) -
    25 * ((x 0 * y 4 - x 4 * y 0) * (z 1 * w 5 - z 5 * w 1) +
          (x 1 * y 5 - x 5 * y 1) * (z 0 * w 4 - z 4 * w 0)) -
    6 * ((x 0 * y 5 - x 5 * y 0) * (z 0 * w 5 - z 5 * w 0) +
         (x 1 * y 4 - x 4 * y 1) * (z 1 * w 4 - z 4 * w 1)) -
    15 * ((x 0 * y 5 - x 5 * y 0) * (z 1 * w 4 - z 4 * w 1) +
          (x 1 * y 4 - x 4 * y 1) * (z 0 * w 5 - z 5 * w 0))
  let b12 :=
    -36 * ((x 2 * y 4 - x 4 * y 2) * (z 2 * w 4 - z 4 * w 2) +
           (x 3 * y 5 - x 5 * y 3) * (z 3 * w 5 - z 5 * w 3)) -
    25 * ((x 2 * y 4 - x 4 * y 2) * (z 3 * w 5 - z 5 * w 3) +
          (x 3 * y 5 - x 5 * y 3) * (z 2 * w 4 - z 4 * w 2)) -
    6 * ((x 2 * y 5 - x 5 * y 2) * (z 2 * w 5 - z 5 * w 2) +
         (x 3 * y 4 - x 4 * y 3) * (z 3 * w 4 - z 4 * w 3)) -
    15 * ((x 2 * y 5 - x 5 * y 2) * (z 3 * w 4 - z 4 * w 3) +
          (x 3 * y 4 - x 4 * y 3) * (z 2 * w 5 - z 5 * w 2))
  intra + b01 + b02 + b12

/-- Fast integer entry lookup table for `gerochPoly` on `sixPairs`. -/
def gerochIntEntry (i j : Fin 15) : ℤ :=
  if (i = 0 ∨ i = 9 ∨ i = 14) ∧ (j = 0 ∨ j = 9 ∨ j = 14) then
    if i = j then -1 else -10
  else if (i = 1 ∧ j = 1) ∨ (i = 6 ∧ j = 6) ∨
          (i = 3 ∧ j = 3) ∨ (i = 8 ∧ j = 8) ∨
          (i = 10 ∧ j = 10) ∨ (i = 13 ∧ j = 13) then -36
  else if (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) ∨
          (i = 3 ∧ j = 8) ∨ (i = 8 ∧ j = 3) ∨
          (i = 10 ∧ j = 13) ∨ (i = 13 ∧ j = 10) then -25
  else if (i = 2 ∧ j = 2) ∨ (i = 5 ∧ j = 5) ∨
          (i = 4 ∧ j = 4) ∨ (i = 7 ∧ j = 7) ∨
          (i = 11 ∧ j = 11) ∨ (i = 12 ∧ j = 12) then -6
  else if (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
          (i = 4 ∧ j = 7) ∨ (i = 7 ∧ j = 4) ∨
          (i = 11 ∧ j = 12) ∨ (i = 12 ∧ j = 11) then -15
  else 0

/-- Integer-coefficient 6D Geroch algebraic curvature tensor `R_int ∈ ℛ₆`. -/
def gerochIntSixTensor : AlgebraicCurvatureTensor 6 where
  eval := gerochPoly
  add_first x₁ x₂ y z w := by
    dsimp only [gerochPoly]
    simp only [Pi.add_apply]
    ring
  smul_first c x y z w := by
    dsimp only [gerochPoly]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  skew_left x y z w := by
    dsimp only [gerochPoly]
    ring
  skew_right x y z w := by
    dsimp only [gerochPoly]
    ring
  pair_symm x y z w := by
    dsimp only [gerochPoly]
    ring
  first_bianchi x y z w := by
    dsimp only [gerochPoly]
    ring

/-- Exact 6-square SOS upper sectional-curvature certificate
`-R_int(u, v, u, v) - gramAreaSq u v = 35 ‖a × p + b × q‖² + 5 ‖a × q + b × p‖² ≥ 0`. -/
lemma gerochIntSixTensor_upper_pinched (u v : Fin 6 → ℝ) :
    gerochIntSixTensor.eval u v u v ≤ (-1 : ℝ) * gramAreaSq u v := by
  have hsos :
      -gerochIntSixTensor.eval u v u v - gramAreaSq u v =
        35 * (((u 2 * v 4 - u 4 * v 2) + (u 3 * v 5 - u 5 * v 3)) ^ 2 +
              ((u 4 * v 0 - u 0 * v 4) + (u 5 * v 1 - u 1 * v 5)) ^ 2 +
              ((u 0 * v 2 - u 2 * v 0) + (u 1 * v 3 - u 3 * v 1)) ^ 2) +
        5 * (((u 2 * v 5 - u 4 * v 3) + (u 3 * v 4 - u 5 * v 2)) ^ 2 +
             ((u 4 * v 1 - u 0 * v 5) + (u 5 * v 0 - u 1 * v 4)) ^ 2 +
             ((u 0 * v 3 - u 2 * v 1) + (u 1 * v 2 - u 3 * v 0)) ^ 2) := by
    change -gerochPoly u v u v - gramAreaSq u v = _
    unfold gerochPoly gramAreaSq euclidNormSq euclidDot
    simp only [Fin.sum_univ_six]
    ring
  have hnn :
      0 ≤ 35 * (((u 2 * v 4 - u 4 * v 2) + (u 3 * v 5 - u 5 * v 3)) ^ 2 +
                ((u 4 * v 0 - u 0 * v 4) + (u 5 * v 1 - u 1 * v 5)) ^ 2 +
                ((u 0 * v 2 - u 2 * v 0) + (u 1 * v 3 - u 3 * v 1)) ^ 2) +
          5 * (((u 2 * v 5 - u 4 * v 3) + (u 3 * v 4 - u 5 * v 2)) ^ 2 +
               ((u 4 * v 1 - u 0 * v 5) + (u 5 * v 0 - u 1 * v 4)) ^ 2 +
               ((u 0 * v 3 - u 2 * v 1) + (u 1 * v 2 - u 3 * v 0)) ^ 2) := by
    positivity
  linarith

/-- Exact 13-square integer SOS lower sectional-curvature certificate
`3 (R_int(u, v, u, v) + 61 gramAreaSq u v) ≥ 0`. -/
lemma gerochIntSixTensor_lower_pinched (u v : Fin 6 → ℝ) :
    (-61 : ℝ) * gramAreaSq u v ≤ gerochIntSixTensor.eval u v u v := by
  let t00 := u 0 * v 1 - u 1 * v 0
  let t11 := u 2 * v 3 - u 3 * v 2
  let t22 := u 4 * v 5 - u 5 * v 4
  let s01 := u 0 * v 3 + u 2 * v 1 - u 1 * v 2 - u 3 * v 0
  let s02 := u 0 * v 5 + u 4 * v 1 - u 1 * v 4 - u 5 * v 0
  let s12 := u 2 * v 5 + u 4 * v 3 - u 3 * v 4 - u 5 * v 2
  let upv0 := (u 2 * v 5 - u 4 * v 3) + (u 3 * v 4 - u 5 * v 2)
  let upv1 := (u 4 * v 1 - u 0 * v 5) + (u 5 * v 0 - u 1 * v 4)
  let upv2 := (u 0 * v 3 - u 2 * v 1) + (u 1 * v 2 - u 3 * v 0)
  let xmy0 := (u 2 * v 4 - u 4 * v 2) - (u 3 * v 5 - u 5 * v 3)
  let xmy1 := (u 4 * v 0 - u 0 * v 4) - (u 5 * v 1 - u 1 * v 5)
  let xmy2 := (u 0 * v 2 - u 2 * v 0) - (u 1 * v 3 - u 3 * v 1)
  have hsos :
      3 * (gerochIntSixTensor.eval u v u v + 61 * gramAreaSq u v) =
        70 * ((t00 - t11) ^ 2 + (t11 - t22) ^ 2 + (t22 - t00) ^ 2) +
        105 * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2) +
        40 * (t00 + t11 + t22) ^ 2 +
        60 * (upv0 ^ 2 + upv1 ^ 2 + upv2 ^ 2) +
        75 * (xmy0 ^ 2 + xmy1 ^ 2 + xmy2 ^ 2) := by
    change 3 * (gerochPoly u v u v + 61 * gramAreaSq u v) = _
    dsimp only [t00, t11, t22, s01, s02, s12, upv0, upv1, upv2, xmy0, xmy1, xmy2]
    unfold gerochPoly gramAreaSq euclidNormSq euclidDot
    simp only [Fin.sum_univ_six]
    ring
  have hnn :
      0 ≤ 70 * ((t00 - t11) ^ 2 + (t11 - t22) ^ 2 + (t22 - t00) ^ 2) +
          105 * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2) +
          40 * (t00 + t11 + t22) ^ 2 +
          60 * (upv0 ^ 2 + upv1 ^ 2 + upv2 ^ 2) +
          75 * (xmy0 ^ 2 + xmy1 ^ 2 + xmy2 ^ 2) := by
    positivity
  linarith

theorem gerochIntSixTensor_isPinched :
    IsPinchedCurvature gerochIntSixTensor (-61) (-1) :=
  fun u v => ⟨gerochIntSixTensor_lower_pinched u v, gerochIntSixTensor_upper_pinched u v⟩

/-- Exact attainment of the upper sectional-curvature bound `K = -1` on `span(e_0, e_1)`. -/
lemma gerochIntSixTensor_sectional_attains_neg_one :
    gerochIntSixTensor.eval (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 0) (stdBasisVec 1) = -1 ∧
      gramAreaSq (stdBasisVec (0 : Fin 6)) (stdBasisVec (1 : Fin 6)) = 1 := by
  constructor
  · change gerochPoly (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 0) (stdBasisVec 1) = -1
    unfold gerochPoly stdBasisVec
    norm_num
  · unfold gramAreaSq euclidNormSq euclidDot stdBasisVec
    simp

/-- Exact computation `Pf_6(gerochIntSixTensor) = 471 > 0` via polymorphic `ℤ → ℝ` ring-cast
homomorphism and pure-kernel list reduction over `Fin 15`. -/
theorem gerochIntSixTensor_pfaffian :
    sixDimPfaffian gerochIntSixTensor = 471 := by
  have hMint :
      ∀ i j : Fin 15,
        gerochPoly
          (stdBasisVecSixInt (sixPairs i).1) (stdBasisVecSixInt (sixPairs i).2)
          (stdBasisVecSixInt (sixPairs j).1) (stdBasisVecSixInt (sixPairs j).2) =
        gerochIntEntry i j := by
    decide
  have hmat : sixBivectorMatrix gerochIntSixTensor = fun i j => (gerochIntEntry i j : ℝ) := by
    ext i j
    unfold sixBivectorMatrix
    rw [← hMint i j]
    change gerochPoly
        (stdBasisVec (sixPairs i).1) (stdBasisVec (sixPairs i).2)
        (stdBasisVec (sixPairs j).1) (stdBasisVec (sixPairs j).2) = _
    dsimp only [gerochPoly]
    simp only [stdBasisVec_six_eq_intCast]
    push_cast
    rfl
  have hint : intPfSixSum gerochIntEntry = 15 * 471 := by
    unfold intPfSixSum
    simp_rw [Fin.sum_univ_def]
    decide
  unfold sixDimPfaffian
  rw [hmat, sixDimOperatorPfaffian_intCast, hint]
  norm_num

/-- Normalized 6D Geroch pinched algebraic curvature tensor `(1 / 61) • gerochIntSixTensor`. -/
noncomputable def gerochPinchedSixTensor : AlgebraicCurvatureTensor 6 :=
  (1 / 61 : ℝ) • gerochIntSixTensor

/-- Six-dimensional Geroch pinched negative-curvature positive-Pfaffian theorem:
`gerochPinchedSixTensor ∈ ℛ₆` has strictly pinched negative sectional curvature
`-1 ≤ K_R ≤ -1 / 61 < 0` across all two-planes in `ℝ⁶`, yet has strictly **positive**
six-dimensional Gauss-Bonnet Pfaffian `Pf_6(R) = 471 / 226981 > 0` (opposite to the
hyperbolic space-form sign `Pf_6(R_{-λ}) = -λ³ < 0`). -/
theorem sixDim_geroch_pinched_positive_pfaffian_theorem :
    IsPinchedCurvature gerochPinchedSixTensor (-1) (-(1 / 61 : ℝ)) ∧
      sixDimPfaffian gerochPinchedSixTensor = (471 / 226981 : ℝ) ∧
      0 < sixDimPfaffian gerochPinchedSixTensor := by
  have hpinch : IsPinchedCurvature gerochPinchedSixTensor (-1) (-(1 / 61 : ℝ)) := by
    intro u v
    obtain ⟨hl, hu⟩ := gerochIntSixTensor_isPinched u v
    change (-1 : ℝ) * gramAreaSq u v ≤ (1 / 61 : ℝ) * gerochIntSixTensor.eval u v u v ∧
      (1 / 61 : ℝ) * gerochIntSixTensor.eval u v u v ≤ -(1 / 61 : ℝ) * gramAreaSq u v
    constructor <;> linarith
  have hpf : sixDimPfaffian gerochPinchedSixTensor = (471 / 226981 : ℝ) := by
    have hmat : sixBivectorMatrix gerochPinchedSixTensor =
        (1 / 61 : ℝ) • sixBivectorMatrix gerochIntSixTensor := by
      ext i j
      rfl
    have h1 := gerochIntSixTensor_pfaffian
    unfold sixDimPfaffian at h1 ⊢
    rw [hmat, sixDimOperatorPfaffian_smul, h1]
    norm_num
  refine ⟨hpinch, hpf, ?_⟩
  rw [hpf]
  norm_num

/-- Decomposable bivector coordinates `ω_i = u_{a_i} v_{b_i} - u_{b_i} v_{a_i}` in `Λ²(ℝ⁶)`. -/
def sixWedgeVec (u v : Fin 6 → ℝ) : Fin 15 → ℝ :=
  fun i => u (sixPairs i).1 * v (sixPairs i).2 - u (sixPairs i).2 * v (sixPairs i).1

/-- Two-slot indicator vector `e_a + e_b` in `Fin 15 → ℝ`. -/
def bivectorPairIndicator (a b : Fin 15) : Fin 15 → ℝ :=
  fun i => (if i = a then (1 : ℝ) else 0) + (if i = b then (1 : ℝ) else 0)

lemma bivectorPairIndicator_quad (a b : Fin 15) (w : Fin 15 → ℝ) :
    (∑ i : Fin 15, ∑ j : Fin 15,
      w i * (bivectorPairIndicator a b i * bivectorPairIndicator a b j) * w j) =
      (w a + w b) ^ 2 := by
  have hfac :
      (∑ i : Fin 15, ∑ j : Fin 15,
        w i * (bivectorPairIndicator a b i * bivectorPairIndicator a b j) * w j) =
        (∑ i : Fin 15, bivectorPairIndicator a b i * w i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfac]
  have hlin : ∑ i : Fin 15, bivectorPairIndicator a b i * w i = w a + w b := by
    unfold bivectorPairIndicator
    simp [add_mul, Finset.sum_add_distrib]
  rw [hlin]

/-- Explicit Plucker-modified negative-definite symmetric operator `N ≼ -I_{15}` on `Λ²(ℝ⁶)`. -/
def gerochPluckerModifiedMatrix : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j =>
    (if i = j then (-1 : ℝ) else 0) -
    35 * (bivectorPairIndicator 10 13 i * bivectorPairIndicator 10 13 j +
          bivectorPairIndicator 3 8 i * bivectorPairIndicator 3 8 j +
          bivectorPairIndicator 1 6 i * bivectorPairIndicator 1 6 j) -
    5 * (bivectorPairIndicator 11 12 i * bivectorPairIndicator 11 12 j +
         bivectorPairIndicator 4 7 i * bivectorPairIndicator 4 7 j +
         bivectorPairIndicator 2 5 i * bivectorPairIndicator 2 5 j)

/-- Plucker 4-form Pfaffian sign-flip theorem: `gerochPluckerModifiedMatrix` is symmetric and
strictly negative-definite (`⟨N ω, ω⟩ ≤ -‖ω‖²` across all `ω ∈ Λ²(ℝ⁶)`, forcing
`Pf_6(N) ≤ -1 < 0` by `sixDim_negative_operator_pfaffian_bound`), agrees **identically** with
`gerochIntSixTensor` on every decomposable two-plane `u ∧ v ∈ Gr₂(ℝ⁶)`, yet subtracting the
Plucker 4-form `N - sixBivectorMatrix gerochIntSixTensor` flips the 6D Gauss-Bonnet Pfaffian
from `Pf_6(N) ≤ -1 < 0` to `Pf_6(gerochIntSixTensor) = +471 > 0`. -/
theorem sixDim_plucker_modification_pfaffian_sign_flip :
    gerochPluckerModifiedMatrix.IsHermitian ∧
    (∀ w : Fin 15 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15, w i * gerochPluckerModifiedMatrix i j * w j) ≤
        -(∑ i : Fin 15, (w i) ^ 2)) ∧
    (∀ u v : Fin 6 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15,
        sixWedgeVec u v i * gerochPluckerModifiedMatrix i j * sixWedgeVec u v j) =
        gerochIntSixTensor.eval u v u v) ∧
    sixDimOperatorPfaffian gerochPluckerModifiedMatrix ≤ -1 ∧
    sixDimPfaffian gerochIntSixTensor = 471 := by
  have hsymm : gerochPluckerModifiedMatrix.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, gerochPluckerModifiedMatrix, eq_comm]
    ring
  have hquad_form : ∀ w : Fin 15 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15, w i * gerochPluckerModifiedMatrix i j * w j) =
        -(∑ i : Fin 15, (w i) ^ 2) -
          35 * ((w 10 + w 13) ^ 2 + (w 3 + w 8) ^ 2 + (w 1 + w 6) ^ 2) -
          5 * ((w 11 + w 12) ^ 2 + (w 4 + w 7) ^ 2 + (w 2 + w 5) ^ 2) := by
    intro w
    have hdiag :
        (∑ i : Fin 15, ∑ j : Fin 15, w i * (if i = j then (-1 : ℝ) else 0) * w j) =
          -(∑ i : Fin 15, (w i) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hj : ∀ j : Fin 15,
          w i * (if i = j then (-1 : ℝ) else 0) * w j =
            if i = j then -(w i ^ 2) else 0 := by
        intro j
        by_cases h : i = j
        · subst h; simp [sq]
        · simp [h]
      simp_rw [hj]
      rw [Finset.sum_ite_eq]
      simp
    have hsplit :
        (∑ i : Fin 15, ∑ j : Fin 15, w i * gerochPluckerModifiedMatrix i j * w j) =
          (∑ i : Fin 15, ∑ j : Fin 15, w i * (if i = j then (-1 : ℝ) else 0) * w j) -
          35 * ((∑ i : Fin 15, ∑ j : Fin 15,
                  w i * (bivectorPairIndicator 10 13 i * bivectorPairIndicator 10 13 j) * w j) +
                (∑ i : Fin 15, ∑ j : Fin 15,
                  w i * (bivectorPairIndicator 3 8 i * bivectorPairIndicator 3 8 j) * w j) +
                (∑ i : Fin 15, ∑ j : Fin 15,
                  w i * (bivectorPairIndicator 1 6 i * bivectorPairIndicator 1 6 j) * w j)) -
          5 * ((∑ i : Fin 15, ∑ j : Fin 15,
                  w i * (bivectorPairIndicator 11 12 i * bivectorPairIndicator 11 12 j) * w j) +
               (∑ i : Fin 15, ∑ j : Fin 15,
                  w i * (bivectorPairIndicator 4 7 i * bivectorPairIndicator 4 7 j) * w j) +
               (∑ i : Fin 15, ∑ j : Fin 15,
                  w i * (bivectorPairIndicator 2 5 i * bivectorPairIndicator 2 5 j) * w j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold gerochPluckerModifiedMatrix
      ring
    rw [hsplit, hdiag,
        bivectorPairIndicator_quad 10 13 w,
        bivectorPairIndicator_quad 3 8 w,
        bivectorPairIndicator_quad 1 6 w,
        bivectorPairIndicator_quad 11 12 w,
        bivectorPairIndicator_quad 4 7 w,
        bivectorPairIndicator_quad 2 5 w]
  have hneg_op : ∀ w : Fin 15 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15, w i * gerochPluckerModifiedMatrix i j * w j) ≤
        -(∑ i : Fin 15, (w i) ^ 2) := by
    intro w
    rw [hquad_form w]
    have hnn :
        0 ≤ 35 * ((w 10 + w 13) ^ 2 + (w 3 + w 8) ^ 2 + (w 1 + w 6) ^ 2) +
            5 * ((w 11 + w 12) ^ 2 + (w 4 + w 7) ^ 2 + (w 2 + w 5) ^ 2) := by
      positivity
    linarith
  have hdecomp : ∀ u v : Fin 6 → ℝ,
      (∑ i : Fin 15, ∑ j : Fin 15,
        sixWedgeVec u v i * gerochPluckerModifiedMatrix i j * sixWedgeVec u v j) =
        gerochIntSixTensor.eval u v u v := by
    intro u v
    rw [hquad_form (sixWedgeVec u v)]
    have hw_sq : ∑ i : Fin 15, (sixWedgeVec u v i) ^ 2 = gramAreaSq u v := by
      have hfin15 : ∀ f : Fin 15 → ℝ,
          ∑ i : Fin 15, f i =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
            f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
        intro f
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
          (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + 0)))))))))))))) = _
        ring
      rw [hfin15]
      unfold sixWedgeVec sixPairs gramAreaSq euclidNormSq euclidDot
      simp only [Fin.sum_univ_six]
      ring
    rw [hw_sq]
    change _ = gerochPoly u v u v
    unfold sixWedgeVec sixPairs gerochPoly gramAreaSq euclidNormSq euclidDot
    simp only [Fin.sum_univ_six]
    ring
  have hpf_neg : sixDimOperatorPfaffian gerochPluckerModifiedMatrix ≤ -1 := by
    have h := sixDim_negative_operator_pfaffian_bound gerochPluckerModifiedMatrix hsymm
      (by norm_num : (0 : ℝ) ≤ 1) (by intro w; simpa using hneg_op w)
    norm_num at h
    exact h
  exact ⟨hsymm, hneg_op, hdecomp, hpf_neg, gerochIntSixTensor_pfaffian⟩

/-! ### Six-Dimensional Algebraic Curvature-Profile Ratio Unboundedness and Defect Rescue -/

/-- First elementary symmetric function `σ_1(κ) = ∑_{i=0}^4 κ_i` on five-tuples `Fin 5 → ℝ`. -/
def fiveDimHypersurfaceFirstMean (kap : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, kap i

/-- Third elementary symmetric function `σ_3(κ) = ∑_{i < j < k} κ_i κ_j κ_k` on `Fin 5 → ℝ`. -/
def fiveDimHypersurfaceThirdMean (kap : Fin 5 → ℝ) : ℝ :=
  kap 0 * kap 1 * kap 2 + kap 0 * kap 1 * kap 3 + kap 0 * kap 1 * kap 4 +
    kap 0 * kap 2 * kap 3 + kap 0 * kap 2 * kap 4 + kap 0 * kap 3 * kap 4 +
    kap 1 * kap 2 * kap 3 + kap 1 * kap 2 * kap 4 + kap 1 * kap 3 * kap 4 +
    kap 2 * kap 3 * kap 4

/-- Algebraic scalar-and-curvature-tuple profile comparison motivated by Note 7.3 of Ghomi
(`arXiv:2608.12020`): on free positive profiles `(vol, area, kap)` (`vol > 0`, `area > 0`,
`kap_i > 0`, without a realizing geometric domain coupling `vol`, `area`, and `kap`), the ratio
`(area * σ_1(kap)) / (vol + area * σ_3(kap))` is unbounded above — for every `K : ℝ`, choosing
`vol = area = r` and `kap = (1 / r, r, r, r, r)` with `r = 1 / (12 (|K| + 1))` yields
`area * σ_1(kap) > K * (vol + area * σ_3(kap))`. -/
theorem sixDim_note_algebraic_profile_ratio_unbounded (K : ℝ) :
    ∃ (vol area : ℝ) (kap : Fin 5 → ℝ),
      0 < vol ∧ 0 < area ∧ (∀ i : Fin 5, 0 < kap i) ∧
        K * (vol + area * fiveDimHypersurfaceThirdMean kap) <
          area * fiveDimHypersurfaceFirstMean kap := by
  let r : ℝ := 1 / (12 * (|K| + 1))
  have hr_pos : 0 < r := by
    dsimp only [r]
    have : 0 < 12 * (|K| + 1) := by positivity
    exact div_pos one_pos this
  have hr_le_one : r ≤ 1 := by
    dsimp only [r]
    have : (1 : ℝ) ≤ 12 * (|K| + 1) := by linarith [abs_nonneg K]
    exact div_le_one_of_le₀ this (by positivity)
  let kap : Fin 5 → ℝ := ![1 / r, r, r, r, r]
  refine ⟨r, r, kap, hr_pos, hr_pos, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [kap, hr_pos]
  · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hM1 : r * fiveDimHypersurfaceFirstMean kap = 1 + 4 * r ^ 2 := by
      unfold fiveDimHypersurfaceFirstMean
      simp only [Fin.sum_univ_five]
      norm_num [kap]
      field_simp [hr_ne]
      ring
    have hM3 : r * fiveDimHypersurfaceThirdMean kap = 6 * r ^ 2 + 4 * r ^ 4 := by
      unfold fiveDimHypersurfaceThirdMean
      norm_num [kap]
      field_simp [hr_ne]
      ring
    rw [hM1, hM3]
    have hdenom_ub : r + (6 * r ^ 2 + 4 * r ^ 4) ≤ 11 * r := by
      have hr2 : r ^ 2 ≤ r := by nlinarith
      have hr3 : r ^ 3 ≤ r := by nlinarith
      have hr4 : r ^ 4 ≤ r := by nlinarith
      linarith
    have hK_le : K ≤ |K| + 1 := by linarith [le_abs_self K]
    have hprod_le : K * (r + (6 * r ^ 2 + 4 * r ^ 4)) ≤ (|K| + 1) * (11 * r) := by
      have hpos_lhs : 0 ≤ r + (6 * r ^ 2 + 4 * r ^ 4) := by positivity
      calc
        K * (r + (6 * r ^ 2 + 4 * r ^ 4))
            ≤ (|K| + 1) * (r + (6 * r ^ 2 + 4 * r ^ 4)) :=
              mul_le_mul_of_nonneg_right hK_le hpos_lhs
        _ ≤ (|K| + 1) * (11 * r) :=
              mul_le_mul_of_nonneg_left hdenom_ub (by positivity)
    have hr_val : (|K| + 1) * (11 * r) = (11 / 12 : ℝ) := by
      dsimp only [r]
      have hne : |K| + 1 ≠ 0 := by positivity
      field_simp [hne]
    have hr2_nn : 0 ≤ 4 * r ^ 2 := by positivity
    linarith

/-- Algebraic defect-inequality rescue under an assumed mean-curvature-to-volume ratio bound:
if scalars `vol ≥ 0`, `Mone`, `defect`, `Csix > 0`, `bigLambda ≥ 0`, and `lam ≤ 1` satisfy the
Note 7.3 lower-bound form
`((15 / 8) - Csix * (1 - lam)) * vol - Csix * (1 - lam) * Mone ≤ defect`
together with the direct ratio assumption `Mone ≤ bigLambda * vol`, then every
`lam ≥ 1 - 15 / (8 * Csix * (1 + bigLambda))` implies `0 ≤ defect`. -/
theorem sixDim_bounded_mean_curvature_ratio_pinching_rescue
    {Csix bigLambda vol Mone defect lam : ℝ}
    (hC : 0 < Csix) (hL : 0 ≤ bigLambda) (hvol : 0 ≤ vol)
    (hM1 : Mone ≤ bigLambda * vol)
    (hlam_le : lam ≤ 1)
    (hlam_lb : 1 - 15 / (8 * Csix * (1 + bigLambda)) ≤ lam)
    (hnote : ((15 / 8 : ℝ) - Csix * (1 - lam)) * vol - Csix * (1 - lam) * Mone ≤ defect) :
    0 ≤ defect := by
  have h1m_nn : 0 ≤ 1 - lam := by linarith
  have hden_pos : 0 < 8 * Csix * (1 + bigLambda) := by positivity
  have h1m_ub : 1 - lam ≤ 15 / (8 * Csix * (1 + bigLambda)) := by linarith
  have hmul : (1 - lam) * (8 * Csix * (1 + bigLambda)) ≤ 15 :=
    (le_div_iff₀ hden_pos).mp h1m_ub
  have hM1_term : Csix * (1 - lam) * Mone ≤ Csix * (1 - lam) * (bigLambda * vol) :=
    mul_le_mul_of_nonneg_left hM1 (mul_nonneg (le_of_lt hC) h1m_nn)
  have hvol_coeff : 0 ≤ (15 / 8 : ℝ) - Csix * (1 + bigLambda) * (1 - lam) := by linarith
  have hprod_nn : 0 ≤ ((15 / 8 : ℝ) - Csix * (1 + bigLambda) * (1 - lam)) * vol :=
    mul_nonneg hvol_coeff hvol
  nlinarith

end TruthMines.CartanHadamardPinchedTotalCurvature
