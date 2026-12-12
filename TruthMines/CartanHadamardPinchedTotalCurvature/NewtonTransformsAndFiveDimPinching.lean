import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TruthMines.CartanHadamardPinchedTotalCurvature.AlgebraicCurvatureAndPinchedPfaffian

/-!
# Newton Transforms, Pointwise Pfaffian-Codazzi Coupling, and Improved Five-Dimensional Pinching

This module establishes the second major advance of the
`CartanHadamardPinchedTotalCurvature` formalization:

1. **Constructive all-dimension nonpositive pinched norm bounds**
   (`explicit_nonpos_pinched_entry_bound`, `explicit_nonpos_pinched_frobenius_bound`),
   replacing the non-constructive compactness constant $c_n$ in the proof of
   Theorem 1.1 of M. Ghomi, *Total curvature and isoperimetric inequalities in
   pinched negatively curved manifolds* (`arXiv:2608.12020`, August 2026) with the
   exact dimension-free unit-vector sup-norm bound $|R(x, y, z, w)| \le 2 b^2$.
2. **Quaternion-aligned hyperplane frames and coupled 5D Pfaffian-Codazzi bounds**
   (`fiveDim_coupled_pfaffian_ricci_parametric_bound`,
   `fiveDim_coupled_pfaffian_ricci_bound`): at any point of a hypersurface
   $\Gamma^4 \subset M^5$ in a five-dimensional Riemannian manifold with sectional
   curvature $-1 \le K_R \le -\lambda$ ($0 \le \lambda \le 1$), combining our sharp
   four-dimensional Singer-Thorpe Pfaffian bound on $T_p\Gamma$ with the $2 \times 2$
   mixed normal-tangent curvature discriminant $b_k^2 \le r_k (1 - \lambda - r_k)$ yields
   $$\mathrm{Pf}_4(R|_{T_p\Gamma}) + \frac{\lambda}{6} \|(\mathrm{Ric}_R(\nu))^\top\|
     \le 1 + \frac{\sqrt{5} - 2}{4} \lambda (1 - \lambda),$$
   strictly improving the uncoupled bound $1 + \frac{1}{4}\lambda(1 - \lambda)$ used
   by Ghomi (`arXiv:2608.12020`, Proposition 6.3) for every $0 < \lambda < 1$.
3. **Conditional 5D Gauss-Pfaffian / Hsiung-Minkowski Newton-transform defect reduction
   on integrable hypersurface models and strictly improved 5D total-curvature pinching threshold**
   (`SurfaceIntegral.ofFiniteMeasure`, `fourDimPfaffian_gauss_equation_identity`,
   `fiveDim_total_curvature_defect_theorem`, `fiveDim_total_curvature_pinched_theorem`),
   addressing Ghomi's October 2026 AMS talk open problem (*"Improve $\lambda_4, \lambda_5$?
   Both proofs discard information"*) by lowering the five-dimensional diameter-free
   Willmore-Saleemi **total-curvature** pinching threshold (distinct from the unpinched
   five-dimensional Cartan-Hadamard isoperimetric inequality established by
   Chen-Ghomi-Wang, `arXiv:2609.11005`) from
   $$\lambda_5^{\mathrm{Ghomi}} = \frac{1 + \sqrt{113}}{14} \approx 0.8307247$$
   to
   $$\lambda_5^\star = \frac{\sqrt{5} - 2 + \sqrt{73 + 12\sqrt{5}}}{2(4 + \sqrt{5})}
     < \frac{410023}{500000} = 0.820046 < \frac{1 + \sqrt{113}}{14}.$$
-/

namespace TruthMines.CartanHadamardPinchedTotalCurvature

open scoped BigOperators Matrix

/-! ### Constructive All-Dimension Nonpositive Pinched Curvature Bounds -/

/-- Under `-b² ≤ K_R ≤ 0` (`0 ≤ b`), the negated tensor `-R` satisfies `0 ≤ K_{-R} ≤ b²`,
so constructive Berger-Karcher polarization bounds every entry of `R` on unit vectors by
`2 b²` uniformly across all dimensions `n`, replacing Ghomi's non-constructive compactness
constant `c_n` in the proof of Theorem 1.1 (`arXiv:2608.12020`). -/
theorem explicit_nonpos_pinched_entry_bound {n : ℕ} (R : AlgebraicCurvatureTensor n)
    {upperB : ℝ} (_hB : 0 ≤ upperB) (hR : IsPinchedCurvature R (-(upperB ^ 2)) 0)
    {x y z w : Fin n → ℝ}
    (hx : euclidNormSq x = 1) (hy : euclidNormSq y = 1)
    (hz : euclidNormSq z = 1) (hw : euclidNormSq w = 1) :
    |R.eval x y z w| ≤ 2 * upperB ^ 2 := by
  have hneg : IsPinchedCurvature (-R) 0 (upperB ^ 2) := by
    intro u v
    obtain ⟨hl, hu⟩ := hR u v
    change 0 * gramAreaSq u v ≤ -R.eval u v u v ∧
      -R.eval u v u v ≤ upperB ^ 2 * gramAreaSq u v
    constructor <;> linarith
  have h := berger_nonneg_upper_entry_bound (-R) (sq_nonneg upperB) hneg hx hy hz hw
  have heq : (-R).eval x y z w = -R.eval x y z w := rfl
  rw [heq, abs_neg] at h
  exact h

/-- Explicit dimension-polynomial Frobenius bound `‖R‖_F² ≤ 4 n⁴ b⁴` for every algebraic
curvature tensor with `-b² ≤ K_R ≤ 0`. -/
theorem explicit_nonpos_pinched_frobenius_bound {n : ℕ} (R : AlgebraicCurvatureTensor n)
    {upperB : ℝ} (hB : 0 ≤ upperB) (hR : IsPinchedCurvature R (-(upperB ^ 2)) 0) :
    curvatureFrobeniusSq R ≤ 4 * (n : ℝ) ^ 4 * upperB ^ 4 := by
  unfold curvatureFrobeniusSq
  have hentry :
      ∀ a b c d : Fin n,
        (R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) ^ 2 ≤
          (2 * upperB ^ 2) ^ 2 := by
    intro a b c d
    have habs := explicit_nonpos_pinched_entry_bound R hB hR
      (stdBasisVec_normSq a) (stdBasisVec_normSq b)
      (stdBasisVec_normSq c) (stdBasisVec_normSq d)
    nlinarith [sq_abs (R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)),
      abs_nonneg (R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)),
      sq_nonneg upperB]
  calc
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) ^ 2)
        ≤ ∑ _a : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, ∑ _d : Fin n, (2 * upperB ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hentry a b c d
    _ = 4 * (n : ℝ) ^ 4 * upperB ^ 4 := by
          simp [Finset.sum_const]
          ring

/-! ### Orthonormal Basis Completeness, Trace Invariance, and Hyperplane Pullbacks -/

/-- A linear map `L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` preserving the Euclidean inner product. -/
def IsOrthonormalMap {m n : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  ∀ u v : Fin m → ℝ, euclidDot (L u) (L v) = euclidDot u v

lemma isOrthonormalMap_normSq {m n : ℕ} {L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hL : IsOrthonormalMap L) (u : Fin m → ℝ) :
    euclidNormSq (L u) = euclidNormSq u :=
  hL u u

lemma isOrthonormalMap_gramAreaSq {m n : ℕ} {L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hL : IsOrthonormalMap L) (u v : Fin m → ℝ) :
    gramAreaSq (L u) (L v) = gramAreaSq u v := by
  unfold gramAreaSq
  rw [isOrthonormalMap_normSq hL, isOrthonormalMap_normSq hL, hL u v]

lemma pullback_isPinchedCurvature {m n : ℕ} (R : AlgebraicCurvatureTensor n)
    {L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hL : IsOrthonormalMap L)
    {lowerK upperK : ℝ} (hR : IsPinchedCurvature R lowerK upperK) :
    IsPinchedCurvature (R.pullback L) lowerK upperK := by
  intro u v
  obtain ⟨hl, hu⟩ := hR (L u) (L v)
  rw [isOrthonormalMap_gramAreaSq hL] at hl hu
  exact ⟨hl, hu⟩

/-- Completeness relation `∑_i u_{i,a} u_{i,b} = δ_{a,b}` for any orthonormal family of
`m` vectors in `ℝᵐ`, proved via left/right inverse commutativity of square matrices. -/
lemma orthonormalBasis_completeness {m : ℕ} (u : Fin m → Fin m → ℝ)
    (hu : ∀ i j : Fin m, euclidDot (u i) (u j) = if i = j then 1 else 0)
    (a b : Fin m) :
    ∑ i : Fin m, u i a * u i b = if a = b then 1 else 0 := by
  let U : Matrix (Fin m) (Fin m) ℝ := fun i c => u i c
  have hUUt : U * Uᵀ = 1 := by
    ext i j
    change ∑ c : Fin m, u i c * u j c = if i = j then 1 else 0
    exact hu i j
  have hmem : U ∈ Matrix.unitaryGroup (Fin m) ℝ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hUUt)
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hmem)
  have hab := congr_fun (congr_fun hUtU a) b
  change (∑ i : Fin m, u i a * u i b) = if a = b then 1 else 0 at hab
  exact hab

/-- Basis-invariance of the trace `∑_i B(u_i, u_i)` of any bilinear form `B` on `ℝᵐ`. -/
lemma orthonormalBasis_bilin_trace {m : ℕ}
    (B : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (hadd_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hsmul_left : ∀ c x y, B (c • x) y = c * B x y)
    (hadd_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul_right : ∀ c x y, B x (c • y) = c * B x y)
    (u : Fin m → Fin m → ℝ)
    (hu : ∀ i j : Fin m, euclidDot (u i) (u j) = if i = j then 1 else 0) :
    ∑ i : Fin m, B (u i) (u i) = ∑ a : Fin m, B (stdBasisVec a) (stdBasisVec a) := by
  have hsum_left : ∀ (f : Fin m → Fin m → ℝ) (y : Fin m → ℝ),
      B (∑ a : Fin m, f a) y = ∑ a : Fin m, B (f a) y := by
    intro f y
    classical
    have : ∀ s : Finset (Fin m), B (∑ a ∈ s, f a) y = ∑ a ∈ s, B (f a) y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          have h0 := hsmul_left 0 0 y
          simpa using h0
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, hadd_left, ih, Finset.sum_insert ha]
    exact this Finset.univ
  have hsum_right : ∀ (x : Fin m → ℝ) (f : Fin m → ℝ),
      B x (∑ b : Fin m, f b • stdBasisVec b) = ∑ b : Fin m, f b * B x (stdBasisVec b) := by
    intro x f
    classical
    have : ∀ s : Finset (Fin m),
        B x (∑ b ∈ s, f b • stdBasisVec b) = ∑ b ∈ s, f b * B x (stdBasisVec b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          have h0 := hsmul_right 0 x 0
          simpa using h0
      | @insert b s hb ih =>
          rw [Finset.sum_insert hb, hadd_right, hsmul_right, ih, Finset.sum_insert hb]
    exact this Finset.univ
  have hexpand : ∀ i : Fin m,
      B (u i) (u i) = ∑ a : Fin m, ∑ b : Fin m,
        u i a * u i b * B (stdBasisVec a) (stdBasisVec b) := by
    intro i
    conv_lhs => rw [vec_eq_sum_stdBasisVec (u i)]
    rw [hsum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmul_left, hsum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    ∑ i : Fin m, ∑ b : Fin m, u i a * u i b * B (stdBasisVec a) (stdBasisVec b)
        = ∑ b : Fin m, (∑ i : Fin m, u i a * u i b) * B (stdBasisVec a) (stdBasisVec b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
    _ = ∑ b : Fin m, (if a = b then 1 else 0) * B (stdBasisVec a) (stdBasisVec b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [orthonormalBasis_completeness u hu a b]
    _ = B (stdBasisVec a) (stdBasisVec a) := by simp

/-- Parseval identity `‖w‖² = ∑_i ⟨w, u_i⟩²` in any orthonormal basis `u` of `ℝᵐ`. -/
lemma orthonormalBasis_parseval {m : ℕ} (u : Fin m → Fin m → ℝ)
    (hu : ∀ i j : Fin m, euclidDot (u i) (u j) = if i = j then 1 else 0)
    (w : Fin m → ℝ) :
    euclidNormSq w = ∑ i : Fin m, (euclidDot w (u i)) ^ 2 := by
  have h := orthonormalBasis_bilin_trace
    (fun x y => euclidDot w x * euclidDot w y)
    (fun x₁ x₂ y => by rw [euclidDot_comm w (x₁ + x₂), euclidDot_add_left,
      euclidDot_comm x₁ w, euclidDot_comm x₂ w]; ring)
    (fun c x y => by rw [euclidDot_comm w (c • x), euclidDot_smul_left,
      euclidDot_comm x w]; ring)
    (fun x y₁ y₂ => by rw [euclidDot_comm w (y₁ + y₂), euclidDot_add_left,
      euclidDot_comm y₁ w, euclidDot_comm y₂ w]; ring)
    (fun c x y => by rw [euclidDot_comm w (c • y), euclidDot_smul_left,
      euclidDot_comm y w]; ring)
    u hu
  have hrhs : ∑ a : Fin m, euclidDot w (stdBasisVec a) * euclidDot w (stdBasisVec a) =
      euclidNormSq w := by
    have hdot : ∀ a : Fin m, euclidDot w (stdBasisVec a) = w a := by
      intro a
      simp [euclidDot, stdBasisVec]
    simp_rw [hdot]
    rfl
  simpa [sq, hrhs] using h.symm

/-- Orthonormal basis invariance of `ricciForm R x y`. -/
lemma ricciForm_orthonormal_eq {m : ℕ} (R : AlgebraicCurvatureTensor m)
    (u : Fin m → Fin m → ℝ)
    (hu : ∀ i j : Fin m, euclidDot (u i) (u j) = if i = j then 1 else 0)
    (x y : Fin m → ℝ) :
    ricciForm R x y = ∑ i : Fin m, R.eval x (u i) y (u i) := by
  symm
  exact orthonormalBasis_bilin_trace
    (fun v₁ v₂ => R.eval x v₁ y v₂)
    (fun v₁ v₂ w => R.add_second x v₁ v₂ y w)
    (fun c v w => R.smul_second c x v y w)
    (fun v w₁ w₂ => R.add_fourth x v y w₁ w₂)
    (fun c v w => R.smul_fourth c x v y w)
    u hu

/-- Orthonormal basis invariance of `scalarCurvature R`. -/
lemma scalarCurvature_orthonormal_eq {m : ℕ} (R : AlgebraicCurvatureTensor m)
    (u : Fin m → Fin m → ℝ)
    (hu : ∀ i j : Fin m, euclidDot (u i) (u j) = if i = j then 1 else 0) :
    scalarCurvature R = ∑ i : Fin m, ∑ j : Fin m, R.eval (u i) (u j) (u i) (u j) := by
  have h1 : ∀ i : Fin m, ∑ j : Fin m, R.eval (u i) (u j) (u i) (u j) = ricciForm R (u i) (u i) :=
    fun i => (ricciForm_orthonormal_eq R u hu (u i) (u i)).symm
  simp_rw [h1]
  have h2 := orthonormalBasis_bilin_trace
    (fun x y => ricciForm R x y)
    (fun x₁ x₂ y => by
      unfold ricciForm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => R.add_first x₁ x₂ _ y _)
    (fun c x y => by
      unfold ricciForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => R.smul_first c x _ y _)
    (fun x y₁ y₂ => by
      unfold ricciForm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => R.add_third x _ y₁ y₂ _)
    (fun c x y => by
      unfold ricciForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => R.smul_third c x _ y _)
    u hu
  unfold scalarCurvature ricciForm at h2 ⊢
  exact h2.symm

/-! ### Unit-Normal Hyperplanes in Dimension Five and Quaternion Frame Alignment -/

/-- A unit normal `nu ∈ ℝ⁵` together with an isometric hyperplane embedding
`L : ℝ⁴ →ₗ[ℝ] ℝ⁵` mapping onto `nu⊥`. -/
structure IsUnitNormalHyperplane (nu : Fin 5 → ℝ)
    (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) : Prop where
  unit_normal : euclidNormSq nu = 1
  orthonormal_map : IsOrthonormalMap L
  orth_normal : ∀ w : Fin 4 → ℝ, euclidDot nu (L w) = 0

lemma fiveFrame_orthonormal {nu : Fin 5 → ℝ} {e : Fin 4 → Fin 5 → ℝ}
    (hnu : euclidNormSq nu = 1)
    (horth : ∀ k : Fin 4, euclidDot nu (e k) = 0)
    (he : ∀ j k : Fin 4, euclidDot (e j) (e k) = if j = k then 1 else 0) :
    ∀ p q : Fin 5,
      euclidDot (Fin.cases nu e p) (Fin.cases nu e q) = if p = q then 1 else 0 := by
  intro p q
  refine Fin.cases ?_ (fun j => ?_) p
  · refine Fin.cases ?_ (fun k => ?_) q
    · simpa [euclidNormSq] using hnu
    · have hne : (0 : Fin 5) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [Fin.cases_zero, Fin.cases_succ, horth k, hne]
  · refine Fin.cases ?_ (fun k => ?_) q
    · have hne : j.succ ≠ (0 : Fin 5) := Fin.succ_ne_zero j
      simp [Fin.cases_zero, Fin.cases_succ, euclidDot_comm, horth j, hne]
    · simp only [Fin.cases_succ, he j k, Fin.succ_inj]

/-- Vector representative of `x ↦ Ric_R(nu, x)` in `ℝⁿ`. -/
def ricciVec {n : ℕ} (R : AlgebraicCurvatureTensor n) (nu : Fin n → ℝ) : Fin n → ℝ :=
  fun a => ricciForm R nu (stdBasisVec a)

lemma euclidDot_ricciVec {n : ℕ} (R : AlgebraicCurvatureTensor n) (nu y : Fin n → ℝ) :
    euclidDot (ricciVec R nu) y = ricciForm R nu y := by
  have hy := vec_eq_sum_stdBasisVec y
  conv_rhs => rw [hy]
  unfold ricciForm ricciVec euclidDot
  have hthird : ∀ k : Fin n,
      R.eval nu (stdBasisVec k) (∑ a : Fin n, y a • stdBasisVec a) (stdBasisVec k) =
        ∑ a : Fin n, y a * R.eval nu (stdBasisVec k) (stdBasisVec a) (stdBasisVec k) := by
    intro k
    rw [R.sum_third]
    refine Finset.sum_congr rfl fun a _ => R.smul_third (y a) nu _ _ _
  simp_rw [hthird]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [ricciForm]
  rw [← Finset.mul_sum]
  ring

/-- Tangential projection `(Ric_R(nu))⊤ = Ric_R(nu) - Ric_R(nu, nu) nu` in `ℝ⁵`. -/
def tangentialRicciVec (R : AlgebraicCurvatureTensor 5) (nu : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ricciVec R nu - (ricciForm R nu nu) • nu

/-- Euclidean norm `‖(Ric_R(nu))⊤‖` of the tangential Ricci vector in `ℝ⁵`. -/
noncomputable def tangentialRicciNorm (R : AlgebraicCurvatureTensor 5) (nu : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq (tangentialRicciVec R nu))

lemma tangentialRicciNormSq_eq_sum_frame (R : AlgebraicCurvatureTensor 5)
    {nu : Fin 5 → ℝ} {e : Fin 4 → Fin 5 → ℝ}
    (hnu : euclidNormSq nu = 1)
    (horth : ∀ k : Fin 4, euclidDot nu (e k) = 0)
    (he : ∀ j k : Fin 4, euclidDot (e j) (e k) = if j = k then 1 else 0) :
    euclidNormSq (tangentialRicciVec R nu) =
      ∑ k : Fin 4, (ricciForm R nu (e k)) ^ 2 := by
  have hparse := orthonormalBasis_parseval (Fin.cases nu e)
    (fiveFrame_orthonormal hnu horth he) (tangentialRicciVec R nu)
  rw [hparse, Fin.sum_univ_succ]
  have h0 : euclidDot (tangentialRicciVec R nu) nu = 0 := by
    unfold tangentialRicciVec
    rw [euclidDot_sub_left, euclidDot_smul_left, euclidDot_ricciVec]
    change ricciForm R nu nu - ricciForm R nu nu * euclidNormSq nu = 0
    rw [hnu]
    ring
  have hk : ∀ k : Fin 4, euclidDot (tangentialRicciVec R nu) (e k) = ricciForm R nu (e k) := by
    intro k
    unfold tangentialRicciVec
    rw [euclidDot_sub_left, euclidDot_smul_left, euclidDot_ricciVec, horth k]
    ring
  simp [h0, hk]

/-- Explicit division-free quaternion extension of any unit vector `x ∈ ℝ⁴` to an
orthonormal basis `(u_0, u_1, u_2, u_3)` of `ℝ⁴` with `u_0 = x`. -/
def quatExtendUnitVec (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => ![-(x 1), x 0, -(x 3), x 2]
  | ⟨2, _⟩ => ![-(x 2), x 3, x 0, -(x 1)]
  | ⟨3, _⟩ => ![-(x 3), -(x 2), x 1, x 0]

lemma quatExtendUnitVec_zero (x : Fin 4 → ℝ) :
    quatExtendUnitVec x 0 = x := rfl

lemma quatExtendUnitVec_orthonormal (x : Fin 4 → ℝ) (hx : euclidNormSq x = 1) :
    ∀ i j : Fin 4,
      euclidDot (quatExtendUnitVec x i) (quatExtendUnitVec x j) =
        if i = j then 1 else 0 := by
  have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    simpa [euclidNormSq, euclidDot, Fin.sum_univ_four, sq] using hx
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp only [quatExtendUnitVec, euclidDot, Fin.sum_univ_four]; norm_num; nlinarith [hx'])

/-! ### Two-by-Two Pinched Curvature Discriminant and Coupled 5D Pfaffian-Codazzi Bound -/

/-- Exact algebraic discriminant bound for a `2 × 2` symmetric quadratic form trapped in `[0, L]`:
if `0 ≤ c² a + 2 c s b + s² r ≤ L (c² + s²)` for all `c, s ∈ ℝ`, then `0 ≤ r ≤ L` and
`b² ≤ r (L - r)` (with `a` cancelling identically via
`(L - r)(a r - b²) + r ((L - a)(L - r) - b²) = L (r (L - r) - b²)`). -/
lemma pinched_two_by_two_offdiag_sq_bound {a b r L : ℝ}
    (hq : ∀ c s : ℝ, 0 ≤ c ^ 2 * a + 2 * c * s * b + s ^ 2 * r ∧
      c ^ 2 * a + 2 * c * s * b + s ^ 2 * r ≤ L * (c ^ 2 + s ^ 2)) :
    0 ≤ r ∧ r ≤ L ∧ b ^ 2 ≤ r * (L - r) := by
  have hr0 : 0 ≤ r := by
    have := (hq 0 1).1; linarith
  have hrL : r ≤ L := by
    have := (hq 0 1).2; linarith
  have ha0 : 0 ≤ a := by
    have := (hq 1 0).1; linarith
  have haL : a ≤ L := by
    have := (hq 1 0).2; linarith
  refine ⟨hr0, hrL, ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have htest := (hq b (-(a + 1))).1
    nlinarith [sq_nonneg b]
  · rcases eq_or_lt_of_le hrL with hr_eq_L | hr_lt_L
    · have htest := (hq b (L - a + 1)).2
      rw [hr_eq_L] at htest ⊢
      nlinarith [sq_nonneg b]
    · have hdet1 : 0 ≤ a * r - b ^ 2 := by
        have h1 := (hq r (-b)).1
        have h2 : r * (a * r - b ^ 2) = r ^ 2 * a + 2 * r * (-b) * b + (-b) ^ 2 * r := by ring
        nlinarith
      have hdet2 : 0 ≤ (L - a) * (L - r) - b ^ 2 := by
        have h1 := (hq (L - r) b).2
        have h2 : (L - r) * ((L - a) * (L - r) - b ^ 2) =
            L * ((L - r) ^ 2 + b ^ 2) -
              ((L - r) ^ 2 * a + 2 * (L - r) * b * b + b ^ 2 * r) := by ring
        nlinarith
      have hL_pos : 0 < L := by linarith
      have hcomb : L * (r * (L - r) - b ^ 2) =
          (L - r) * (a * r - b ^ 2) + r * ((L - a) * (L - r) - b ^ 2) := by ring
      have hcomb_nn : 0 ≤ L * (r * (L - r) - b ^ 2) := by
        rw [hcomb]
        nlinarith
      nlinarith

/-- Parametric coupled 5D Pfaffian-Codazzi theorem: for every algebraic curvature tensor
`R ∈ ℛ₅` with `-1 ≤ K_R ≤ -λ` (`0 ≤ λ ≤ 1`) and every unit-normal hyperplane `(nu, L)`,
there exists a coupled tangent scalar parameter `ρ ∈ [0, 1 - λ]` simultaneously controlling
the tangential scalar curvature, the tangential Ricci norm `‖(Ric_R(nu))⊤‖`, and the
combined Gauss-Bonnet / Hsiung-Minkowski integrand `Pf_4(R|_{TΓ}) + (λ/6) ‖(Ric_R(nu))⊤‖`. -/
theorem fiveDim_coupled_pfaffian_ricci_parametric_bound
    (R : AlgebraicCurvatureTensor 5) {lam : ℝ}
    (hlam_nn : 0 ≤ lam) (_hlam_le : lam ≤ 1)
    (hR : IsPinchedCurvature R (-1) (-lam))
    {nu : Fin 5 → ℝ} {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)}
    (hH : IsUnitNormalHyperplane nu L) :
    ∃ rho : ℝ,
      0 ≤ rho ∧ rho ≤ 1 - lam ∧
      rho / 2 ≤ 1 + scalarCurvature (R.pullback L) / 12 ∧
      tangentialRicciNorm R nu ≤ 3 * Real.sqrt (rho * (1 - lam - rho)) ∧
      fourDimPfaffian (R.pullback L) + (lam / 6) * tangentialRicciNorm R nu ≤
        1 - lam * rho - rho ^ 2 / 4 +
          (lam / 2) * Real.sqrt (rho * (1 - lam - rho)) := by
  let g : Fin 4 → ℝ := fun a => ricciForm R nu (L (stdBasisVec a))
  have hRic_L : ∀ w : Fin 4 → ℝ, ricciForm R nu (L w) = euclidDot g w := by
    intro w
    conv_lhs => rw [vec_eq_sum_stdBasisVec w, map_sum]
    unfold ricciForm g euclidDot
    have hstep : ∀ k : Fin 5,
        R.eval nu (stdBasisVec k) (∑ a : Fin 4, L (w a • stdBasisVec a)) (stdBasisVec k) =
          ∑ a : Fin 4, w a *
            R.eval nu (stdBasisVec k) (L (stdBasisVec a)) (stdBasisVec k) := by
      intro k
      rw [R.sum_third]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, R.smul_third]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [ricciForm]
    rw [← Finset.mul_sum]
    ring
  have hL_std_orth : ∀ j k : Fin 4,
      euclidDot (L (stdBasisVec j)) (L (stdBasisVec k)) = if j = k then 1 else 0 := by
    intro j k
    rw [hH.orthonormal_map]
    simp [euclidDot, stdBasisVec, eq_comm]
  have hnorm_g : euclidNormSq (tangentialRicciVec R nu) = euclidNormSq g := by
    rw [tangentialRicciNormSq_eq_sum_frame R hH.unit_normal
      (fun k => hH.orth_normal (stdBasisVec k)) hL_std_orth]
    unfold euclidNormSq euclidDot g
    simp [sq]
  have hex_u0 : ∃ u0 : Fin 4 → ℝ,
      euclidNormSq u0 = 1 ∧ ricciForm R nu (L u0) = tangentialRicciNorm R nu := by
    by_cases hg0 : euclidNormSq g = 0
    · refine ⟨stdBasisVec 0, stdBasisVec_normSq 0, ?_⟩
      have hg_zero : g = 0 := (euclidNormSq_eq_zero_iff g).mp hg0
      rw [hRic_L, hg_zero]
      unfold tangentialRicciNorm
      rw [hnorm_g, hg0, Real.sqrt_zero]
      simp [euclidDot]
    · have hg_pos : 0 < euclidNormSq g :=
        lt_of_le_of_ne (euclidNormSq_nonneg g) (Ne.symm hg0)
      let s : ℝ := Real.sqrt (euclidNormSq g)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hg_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_sq : s ^ 2 = euclidNormSq g := Real.sq_sqrt (le_of_lt hg_pos)
      refine ⟨(1 / s) • g, ?_, ?_⟩
      · unfold euclidNormSq
        rw [euclidDot_smul_left, euclidDot_comm g, euclidDot_smul_left]
        change (1 / s) * ((1 / s) * euclidNormSq g) = 1
        rw [← hs_sq]
        field_simp [hs_ne]
      · rw [hRic_L, euclidDot_comm g, euclidDot_smul_left]
        unfold tangentialRicciNorm
        rw [hnorm_g]
        change (1 / s) * euclidNormSq g = s
        rw [← hs_sq]
        field_simp [hs_ne]
  rcases hex_u0 with ⟨u0, hu0_unit, hu0_ric⟩
  let u : Fin 4 → Fin 4 → ℝ := quatExtendUnitVec u0
  have hu_orth : ∀ i j : Fin 4, euclidDot (u i) (u j) = if i = j then 1 else 0 :=
    quatExtendUnitVec_orthonormal u0 hu0_unit
  let e : Fin 4 → Fin 5 → ℝ := fun i => L (u i)
  have he_orth : ∀ i j : Fin 4, euclidDot (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [e]
    rw [hH.orthonormal_map]
    exact hu_orth i j
  have he_nu : ∀ k : Fin 4, euclidDot nu (e k) = 0 := fun k => hH.orth_normal (u k)
  let S : AlgebraicCurvatureTensor 5 := R - constCurvatureTensor 5 (-1)
  have hS : IsPinchedCurvature S 0 (1 - lam) := sub_constCurvature_neg_one_pinched R hR
  let r : Fin 3 → ℝ := fun k => S.eval (e k.succ) (e 0) (e k.succ) (e 0)
  let b : Fin 3 → ℝ := fun k => R.eval (e k.succ) nu (e k.succ) (e 0)
  have hbk_bound : ∀ k : Fin 3,
      0 ≤ r k ∧ r k ≤ 1 - lam ∧ (b k) ^ 2 ≤ r k * (1 - lam - r k) := by
    intro k
    let a_k : ℝ := S.eval (e k.succ) nu (e k.succ) nu
    have hk_ne : k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero k
    have hek_unit : euclidNormSq (e k.succ) = 1 := by
      simpa [euclidNormSq] using he_orth k.succ k.succ
    have he0_unit : euclidNormSq (e 0) = 1 := by
      simpa [euclidNormSq] using he_orth 0 0
    have hek_e0 : euclidDot (e k.succ) (e 0) = 0 := by
      simpa [hk_ne] using he_orth k.succ 0
    have hek_nu : euclidDot (e k.succ) nu = 0 := by
      rw [euclidDot_comm]; exact he_nu k.succ
    have hnu_e0 : euclidDot nu (e 0) = 0 := he_nu 0
    have hSb : S.eval (e k.succ) nu (e k.succ) (e 0) = b k := by
      change R.eval (e k.succ) nu (e k.succ) (e 0) -
        (-1 * (euclidDot (e k.succ) (e k.succ) * euclidDot nu (e 0) -
          euclidDot (e k.succ) (e 0) * euclidDot nu (e k.succ))) = b k
      rw [hnu_e0, hek_e0]
      ring
    refine pinched_two_by_two_offdiag_sq_bound (a := a_k) (b := b k) (r := r k) (L := 1 - lam) ?_
    intro c s
    let w : Fin 5 → ℝ := c • nu + s • e 0
    have harea : gramAreaSq (e k.succ) w = c ^ 2 + s ^ 2 := by
      unfold gramAreaSq
      have hw_norm : euclidNormSq w = c ^ 2 + s ^ 2 := by
        dsimp only [w]
        have hnu_sq := hH.unit_normal
        unfold euclidNormSq at hnu_sq he0_unit ⊢
        unfold euclidDot at hnu_sq he0_unit hnu_e0 ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five] at hnu_sq he0_unit hnu_e0 ⊢
        linear_combination c ^ 2 * hnu_sq + s ^ 2 * he0_unit + 2 * c * s * hnu_e0
      have hekw : euclidDot (e k.succ) w = 0 := by
        dsimp only [w]
        rw [euclidDot_comm, euclidDot_add_left, euclidDot_smul_left, euclidDot_smul_left,
            hH.orth_normal (u k.succ), euclidDot_comm (e 0), hek_e0]
        ring
      rw [hek_unit, hw_norm, hekw]
      ring
    have hexp : S.eval (e k.succ) w (e k.succ) w =
        c ^ 2 * a_k + 2 * c * s * b k + s ^ 2 * r k := by
      dsimp only [w]
      rw [S.add_second, S.add_fourth, S.add_fourth]
      simp only [S.smul_second, S.smul_fourth]
      have hsym : S.eval (e k.succ) (e 0) (e k.succ) nu = b k := by
        linarith [S.pair_symm (e k.succ) (e 0) (e k.succ) nu,
          S.pair_symm (e k.succ) nu (e k.succ) (e 0), hSb]
      rw [hSb, hsym]
      dsimp only [a_k, r]
      ring
    obtain ⟨hl, hu⟩ := hS (e k.succ) w
    rw [harea, hexp] at hl hu
    exact ⟨by linarith, hu⟩
  have hb_sum : tangentialRicciNorm R nu = b 0 + b 1 + b 2 := by
    have he0_def : e 0 = L u0 := rfl
    rw [← hu0_ric, ← he0_def,
        ricciForm_orthonormal_eq R (Fin.cases nu e)
          (fiveFrame_orthonormal hH.unit_normal he_nu he_orth)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_four]
    simp only [Fin.cases_zero, Fin.cases_succ, R.self_left, R.self_right]
    have hflip : ∀ k : Fin 3, R.eval nu (e k.succ) (e 0) (e k.succ) = b k := by
      intro k
      dsimp only [b]
      linarith [R.skew_left nu (e k.succ) (e 0) (e k.succ),
        R.skew_left (e k.succ) nu (e 0) (e k.succ),
        R.skew_right (e k.succ) nu (e 0) (e k.succ),
        R.skew_right (e k.succ) nu (e k.succ) (e 0)]
    have hf0 : R.eval nu (e 1) (e 0) (e 1) = b 0 := hflip 0
    have hf1 : R.eval nu (e 2) (e 0) (e 2) = b 1 := hflip 1
    have hf2 : R.eval nu (e 3) (e 0) (e 3) = b 2 := hflip 2
    rw [hf0, hf1, hf2]
    ring
  let rho : ℝ := (r 0 + r 1 + r 2) / 3
  have hr0 := hbk_bound 0
  have hr1 := hbk_bound 1
  have hr2 := hbk_bound 2
  have hrho_nn : 0 ≤ rho := by dsimp only [rho]; linarith [hr0.1, hr1.1, hr2.1]
  have hrho_le : rho ≤ 1 - lam := by dsimp only [rho]; linarith [hr0.2.1, hr1.2.1, hr2.2.1]
  have hric_nn : 0 ≤ tangentialRicciNorm R nu := Real.sqrt_nonneg _
  have hric_sq : (tangentialRicciNorm R nu) ^ 2 ≤ 9 * (rho * (1 - lam - rho)) := by
    rw [hb_sum]
    have hcs : (b 0 + b 1 + b 2) ^ 2 ≤ 3 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
      nlinarith [sq_nonneg (b 0 - b 1), sq_nonneg (b 1 - b 2), sq_nonneg (b 2 - b 0)]
    have hconc : 3 * (r 0 * (1 - lam - r 0) + r 1 * (1 - lam - r 1) + r 2 * (1 - lam - r 2)) ≤
        9 * (rho * (1 - lam - rho)) := by
      dsimp only [rho]
      nlinarith [sq_nonneg (r 0 - r 1), sq_nonneg (r 1 - r 2), sq_nonneg (r 2 - r 0)]
    nlinarith [hr0.2.2, hr1.2.2, hr2.2.2]
  have hric_le : tangentialRicciNorm R nu ≤ 3 * Real.sqrt (rho * (1 - lam - rho)) := by
    have hrhs_nn : 0 ≤ 3 * Real.sqrt (rho * (1 - lam - rho)) := by positivity
    have hrhs_sq : (3 * Real.sqrt (rho * (1 - lam - rho))) ^ 2 =
        9 * (rho * (1 - lam - rho)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hrho_nn (by linarith))]
      ring
    nlinarith [hric_sq, hrhs_sq]
  have hscal_lb : rho / 2 ≤ 1 + scalarCurvature (R.pullback L) / 12 := by
    have hsc := scalarCurvature_orthonormal_eq (R.pullback L) u hu_orth
    have hterm_nn : ∀ i j : Fin 4, i ≠ j → 0 ≤ 1 + R.eval (e i) (e j) (e i) (e j) := by
      intro i j hij
      have harea_ij : gramAreaSq (e i) (e j) = 1 := by
        unfold gramAreaSq euclidNormSq
        rw [he_orth i i, he_orth j j, he_orth i j]
        simp [hij]
      have hl := (hR (e i) (e j)).1
      rw [harea_ij] at hl
      linarith
    have hr_eq : ∀ k : Fin 3, r k = 1 + R.eval (e k.succ) (e 0) (e k.succ) (e 0) := by
      intro k
      have hk_ne : k.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero k
      dsimp only [r, S]
      change R.eval (e k.succ) (e 0) (e k.succ) (e 0) -
        (-1 * (euclidDot (e k.succ) (e k.succ) * euclidDot (e 0) (e 0) -
          euclidDot (e k.succ) (e 0) * euclidDot (e 0) (e k.succ))) = _
      rw [he_orth k.succ k.succ, he_orth 0 0, he_orth k.succ 0]
      simp [hk_ne]
      ring
    have hr_sym : ∀ k : Fin 3,
        R.eval (e 0) (e k.succ) (e 0) (e k.succ) =
          R.eval (e k.succ) (e 0) (e k.succ) (e 0) := by
      intro k
      linarith [R.skew_left (e 0) (e k.succ) (e 0) (e k.succ),
        R.skew_left (e k.succ) (e 0) (e 0) (e k.succ),
        R.skew_right (e k.succ) (e 0) (e 0) (e k.succ),
        R.skew_right (e k.succ) (e 0) (e k.succ) (e 0)]
    have hpull_eval : ∀ i j : Fin 4,
        (R.pullback L).eval (u i) (u j) (u i) (u j) = R.eval (e i) (e j) (e i) (e j) :=
      fun _ _ => rfl
    rw [hsc]
    simp only [hpull_eval, Fin.sum_univ_four, R.self_left]
    have h01 : r 0 = 1 + R.eval (e 1) (e 0) (e 1) (e 0) := hr_eq 0
    have h02 : r 1 = 1 + R.eval (e 2) (e 0) (e 2) (e 0) := hr_eq 1
    have h03 : r 2 = 1 + R.eval (e 3) (e 0) (e 3) (e 0) := hr_eq 2
    have hs1 : R.eval (e 0) (e 1) (e 0) (e 1) = R.eval (e 1) (e 0) (e 1) (e 0) := hr_sym 0
    have hs2 : R.eval (e 0) (e 2) (e 0) (e 2) = R.eval (e 2) (e 0) (e 2) (e 0) := hr_sym 1
    have hs3 : R.eval (e 0) (e 3) (e 0) (e 3) = R.eval (e 3) (e 0) (e 3) (e 0) := hr_sym 2
    have hn12 := hterm_nn 1 2 (by decide)
    have hn21 := hterm_nn 2 1 (by decide)
    have hn13 := hterm_nn 1 3 (by decide)
    have hn31 := hterm_nn 3 1 (by decide)
    have hn23 := hterm_nn 2 3 (by decide)
    have hn32 := hterm_nn 3 2 (by decide)
    dsimp only [rho]
    change (r 0 + r 1 + r 2) / 3 / 2 ≤ _
    linarith [h01, h02, h03, hs1, hs2, hs3, hn12, hn21, hn13, hn31, hn23, hn32]
  have hpf := sharp_pinched_fourDim_pfaffian_bound (R.pullback L)
    (pullback_isPinchedCurvature R hH.orthonormal_map hR)
  have hfrobZ_nn : 0 ≤ matThreeFrobSq (mixedHodgeBlock (R.pullback L)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  set sig : ℝ := 1 + scalarCurvature (R.pullback L) / 12
  have hsig_nn : 0 ≤ sig := by linarith
  have hsig_sq : (rho / 2) ^ 2 ≤ sig ^ 2 := by nlinarith
  refine ⟨rho, hrho_nn, hrho_le, hscal_lb, hric_le, ?_⟩
  nlinarith

/-- Closed-form envelope inequality maximizing the parametric coupled Pfaffian-Codazzi bound
over `ρ ∈ [0, L]` via the exact square completion
`((√5 - 2) L + 4 ρ)² - 4 ρ (L - ρ) = (2 √5 ρ - (√5 - 2) L)² ≥ 0`. -/
lemma fiveDim_rho_envelope_inequality {lam L rho : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hrho_nn : 0 ≤ rho) (hrho_le : rho ≤ L) :
    1 - lam * rho - rho ^ 2 / 4 + (lam / 2) * Real.sqrt (rho * (L - rho)) ≤
      1 + ((Real.sqrt 5 - 2) / 4) * lam * L := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_lt_sq5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let A : ℝ := (Real.sqrt 5 - 2) * L + 4 * rho
  have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith
  have hdiff_sq :
      A ^ 2 - 4 * (rho * (L - rho)) =
        (2 * Real.sqrt 5 * rho - (Real.sqrt 5 - 2) * L) ^ 2 := by
    dsimp only [A]
    nlinarith [hsq5]
  have hrad_le : 2 * Real.sqrt (rho * (L - rho)) ≤ A := by
    have hprod_nn : 0 ≤ rho * (L - rho) := mul_nonneg hrho_nn (by linarith)
    have h1 : (2 * Real.sqrt (rho * (L - rho))) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod_nn]
      nlinarith [hdiff_sq, sq_nonneg (2 * Real.sqrt 5 * rho - (Real.sqrt 5 - 2) * L)]
    have h2 : 0 ≤ 2 * Real.sqrt (rho * (L - rho)) := by positivity
    nlinarith
  have hmul : (lam / 4) * (2 * Real.sqrt (rho * (L - rho))) ≤ (lam / 4) * A :=
    mul_le_mul_of_nonneg_left hrad_le (by linarith)
  dsimp only [A] at hmul
  nlinarith [sq_nonneg rho]

/-- Closed-form coupled 5D Pfaffian-Codazzi theorem: at every point of a hypersurface in a
five-dimensional Riemannian manifold with `-1 ≤ K_R ≤ -λ` (`0 ≤ λ ≤ 1`),
`Pf_4(R|_{TΓ}) + (λ/6) ‖(Ric_R(nu))⊤‖ ≤ 1 + ((√5 - 2)/4) λ (1 - λ)`. -/
theorem fiveDim_coupled_pfaffian_ricci_bound
    (R : AlgebraicCurvatureTensor 5) {lam : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 1)
    (hR : IsPinchedCurvature R (-1) (-lam))
    {nu : Fin 5 → ℝ} {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)}
    (hH : IsUnitNormalHyperplane nu L) :
    fourDimPfaffian (R.pullback L) + (lam / 6) * tangentialRicciNorm R nu ≤
      1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam) := by
  obtain ⟨rho, hrho_nn, hrho_le, _, _, hparam⟩ :=
    fiveDim_coupled_pfaffian_ricci_parametric_bound R hlam_nn hlam_le hR hH
  exact le_trans hparam
    (fiveDim_rho_envelope_inequality hlam_nn (by linarith) hrho_nn hrho_le)

/-- Recovery of Ghomi's standalone tangential Ricci bound `‖(Ric_R(nu))⊤‖ ≤ (3/2)(1 - λ)`
(`arXiv:2608.12020`, Lemma 4.3 for `n = 5`) from our parametric coupling theorem. -/
theorem tangentialRicciNorm_ghomi_bound
    (R : AlgebraicCurvatureTensor 5) {lam : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 1)
    (hR : IsPinchedCurvature R (-1) (-lam))
    {nu : Fin 5 → ℝ} {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)}
    (hH : IsUnitNormalHyperplane nu L) :
    tangentialRicciNorm R nu ≤ (3 / 2 : ℝ) * (1 - lam) := by
  obtain ⟨rho, hrho_nn, hrho_le, _, hric, _⟩ :=
    fiveDim_coupled_pfaffian_ricci_parametric_bound R hlam_nn hlam_le hR hH
  have hprod : rho * (1 - lam - rho) ≤ ((1 - lam) / 2) ^ 2 := by
    nlinarith [sq_nonneg (2 * rho - (1 - lam))]
  have hsq : Real.sqrt (rho * (1 - lam - rho)) ≤ (1 - lam) / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (1 - lam) / 2)]
    exact Real.sqrt_le_sqrt hprod
  linarith

/-- Strict pointwise improvement of the coupled bound `1 + ((√5 - 2)/4) λ (1 - λ)` over
Ghomi's uncoupled bound `1 + (1/4) λ (1 - λ)` for every `0 < λ < 1`. -/
theorem fiveDim_coupled_strictly_improves_ghomi {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam) <
      1 + (1 / 4 : ℝ) * lam * (1 - lam) := by
  have hsq5_lt_3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam_pos (by linarith)
  nlinarith

/-! ### Four-Dimensional Gauss-Pfaffian Identity and Five-Dimensional Total Curvature Theorem -/

/-- Gauss-Kronecker curvature `GK(κ) = κ_0 κ_1 κ_2 κ_3` of a 4-hypersurface in principal
curvatures `κ : Fin 4 → ℝ`. -/
def fourDimGaussKronecker (kap : Fin 4 → ℝ) : ℝ :=
  kap 0 * kap 1 * kap 2 * kap 3

/-- First elementary symmetric function `σ_1(κ) = ∑_i κ_i` of principal curvatures on `Γ⁴`. -/
def fourDimFirstMeanCurvature (kap : Fin 4 → ℝ) : ℝ :=
  kap 0 + kap 1 + kap 2 + kap 3

/-- Second elementary symmetric function `σ_2(κ) = ∑_{i < j} κ_i κ_j` on `Γ⁴`. -/
def fourDimSecondMeanCurvature (kap : Fin 4 → ℝ) : ℝ :=
  kap 0 * kap 1 + kap 0 * kap 2 + kap 0 * kap 3 +
    kap 1 * kap 2 + kap 1 * kap 3 + kap 2 * kap 3

/-- Linear ambient-extrinsic transgression curvature term `L = ∑_{i < j} K_{ij} ∏_{ℓ ≠ i,j} κ_ℓ`
from Lemma 3.1 and Proposition 3.2 of Ghomi (`arXiv:2608.12020`) in dimension `n = 5`. -/
def fourDimLinearCurvatureTerm (Rtan : AlgebraicCurvatureTensor 4) (kap : Fin 4 → ℝ) : ℝ :=
  let e : Fin 4 → Fin 4 → ℝ := stdBasisVec
  kap 2 * kap 3 * Rtan.eval (e 0) (e 1) (e 0) (e 1) +
    kap 1 * kap 3 * Rtan.eval (e 0) (e 2) (e 0) (e 2) +
    kap 1 * kap 2 * Rtan.eval (e 0) (e 3) (e 0) (e 3) +
    kap 0 * kap 3 * Rtan.eval (e 1) (e 2) (e 1) (e 2) +
    kap 0 * kap 2 * Rtan.eval (e 1) (e 3) (e 1) (e 3) +
    kap 0 * kap 1 * Rtan.eval (e 2) (e 3) (e 2) (e 3)

/-- Pointwise 4D Gauss-Pfaffian decomposition for the intrinsic curvature tensor
`R^Γ = Rtan + (1/2)(A Ⓦ A)` in a principal curvature basis `A = diag(κ_0, κ_1, κ_2, κ_3)`:
`Pf_4(Rtan + (1/2)(A Ⓦ A)) = GK(κ) + (1/3) L(Rtan, κ) + Pf_4(Rtan)`. -/
theorem fourDimPfaffian_gauss_equation_identity
    (Rtan : AlgebraicCurvatureTensor 4) (kap : Fin 4 → ℝ) :
    fourDimPfaffian
        (Rtan + halfKulkarniNomizu (Matrix.diagonal kap) (Matrix.isSymm_diagonal kap)) =
      fourDimGaussKronecker kap + (1 / 3 : ℝ) * fourDimLinearCurvatureTerm Rtan kap +
        fourDimPfaffian Rtan := by
  have hadd : ∀ x y z w : Fin 4 → ℝ,
      (Rtan + halfKulkarniNomizu (Matrix.diagonal kap) (Matrix.isSymm_diagonal kap)).eval x y z w =
        Rtan.eval x y z w +
          (halfKulkarniNomizu (Matrix.diagonal kap) (Matrix.isSymm_diagonal kap)).eval x y z w :=
    fun _ _ _ _ => rfl
  unfold fourDimPfaffian fourDimGaussKronecker fourDimLinearCurvatureTerm
  simp only [Fin.sum_univ_three, hadd]
  unfold halfKulkarniNomizu stdBasisVec euclidDot Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four, Matrix.diagonal_apply]
  norm_num
  ring

/-- Pointwise upper bound `L(Rtan, κ) ≤ -λ σ_2(κ)` (`arXiv:2608.12020`, eq. (20) for `n = 5`)
whenever `K_{Rtan} ≤ -λ` and the hypersurface is convex (`κ_i ≥ 0`). -/
lemma fourDimLinearCurvatureTerm_le_neg_pinched
    (Rtan : AlgebraicCurvatureTensor 4) (kap : Fin 4 → ℝ)
    {lowerK lam : ℝ} (hR : IsPinchedCurvature Rtan lowerK (-lam))
    (hkap : ∀ i : Fin 4, 0 ≤ kap i) :
    fourDimLinearCurvatureTerm Rtan kap ≤ -lam * fourDimSecondMeanCurvature kap := by
  have hsec : ∀ i j : Fin 4, i ≠ j →
      Rtan.eval (stdBasisVec i) (stdBasisVec j) (stdBasisVec i) (stdBasisVec j) ≤ -lam := by
    intro i j hij
    have harea : gramAreaSq (stdBasisVec i) (stdBasisVec j) = 1 := by
      unfold gramAreaSq euclidNormSq euclidDot stdBasisVec
      simp
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hu := (hR (stdBasisVec i) (stdBasisVec j)).2
    rw [harea] at hu
    linarith
  have h01 := mul_le_mul_of_nonneg_left (hsec 0 1 (by decide)) (mul_nonneg (hkap 2) (hkap 3))
  have h02 := mul_le_mul_of_nonneg_left (hsec 0 2 (by decide)) (mul_nonneg (hkap 1) (hkap 3))
  have h03 := mul_le_mul_of_nonneg_left (hsec 0 3 (by decide)) (mul_nonneg (hkap 1) (hkap 2))
  have h12 := mul_le_mul_of_nonneg_left (hsec 1 2 (by decide)) (mul_nonneg (hkap 0) (hkap 3))
  have h13 := mul_le_mul_of_nonneg_left (hsec 1 3 (by decide)) (mul_nonneg (hkap 0) (hkap 2))
  have h23 := mul_le_mul_of_nonneg_left (hsec 2 3 (by decide)) (mul_nonneg (hkap 0) (hkap 1))
  unfold fourDimLinearCurvatureTerm fourDimSecondMeanCurvature
  dsimp only
  linarith

/-- Domain-restricted positive linear integral operator over `X`, defined on an admissible
vector subspace `dom : (X → ℝ) → Prop` of integrable real-valued functions containing constants.
Instantiated for every finite measure space `(X, μ)` (such as the Riemannian hypersurface volume
measure on a compact smooth hypersurface `Γ⁴` or `S⁴`) via `SurfaceIntegral.ofFiniteMeasure`. -/
structure SurfaceIntegral (X : Type*) where
  dom : (X → ℝ) → Prop
  dom_const : ∀ c : ℝ, dom (fun _ => c)
  dom_add : ∀ {f g : X → ℝ}, dom f → dom g → dom (fun x => f x + g x)
  dom_smul : ∀ (c : ℝ) {f : X → ℝ}, dom f → dom (fun x => c * f x)
  int : (X → ℝ) → ℝ
  int_add : ∀ {f g : X → ℝ}, dom f → dom g → int (fun x => f x + g x) = int f + int g
  int_smul : ∀ (c : ℝ) {f : X → ℝ}, dom f → int (fun x => c * f x) = c * int f
  int_nonneg : ∀ {f : X → ℝ}, dom f → (∀ x : X, 0 ≤ f x) → 0 ≤ int f

/-- Canonical instantiation of `SurfaceIntegral` by Bochner integration restricted to
`MeasureTheory.Integrable · μ` for any finite measure `μ` on `X`. -/
noncomputable def SurfaceIntegral.ofFiniteMeasure {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] :
    SurfaceIntegral X where
  dom f := MeasureTheory.Integrable f μ
  dom_const c := MeasureTheory.integrable_const c
  dom_add hf hg := hf.add hg
  dom_smul c {_} hf := MeasureTheory.Integrable.const_mul hf c
  int f := ∫ x, f x ∂μ
  int_add hf hg := MeasureTheory.integral_add hf hg
  int_smul c {f} _ := MeasureTheory.integral_const_mul c f
  int_nonneg _ hnn := MeasureTheory.integral_nonneg hnn

lemma surfaceIntegral_dom_sub {X : Type*} (I : SurfaceIntegral X) {f g : X → ℝ}
    (hf : I.dom f) (hg : I.dom g) :
    I.dom (fun x => f x - g x) := by
  have h : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by
    funext x; ring
  rw [h]
  exact I.dom_add hf (I.dom_smul (-1 : ℝ) hg)

lemma surfaceIntegral_sub {X : Type*} (I : SurfaceIntegral X) {f g : X → ℝ}
    (hf : I.dom f) (hg : I.dom g) :
    I.int (fun x => f x - g x) = I.int f - I.int g := by
  have h : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by
    funext x; ring
  rw [h, I.int_add hf (I.dom_smul (-1 : ℝ) hg), I.int_smul (-1 : ℝ) hg]
  ring

lemma surfaceIntegral_mono {X : Type*} (I : SurfaceIntegral X) {f g : X → ℝ}
    (hf : I.dom f) (hg : I.dom g) (hfg : ∀ x : X, f x ≤ g x) :
    I.int f ≤ I.int g := by
  have hnn : 0 ≤ I.int (fun x => g x - f x) :=
    I.int_nonneg (surfaceIntegral_dom_sub I hg hf) fun x => sub_nonneg.mpr (hfg x)
  rw [surfaceIntegral_sub I hg hf] at hnn
  linarith

/-- Weighted Cauchy-Schwarz inequality `(∫ u w)² ≤ (∫ u² w)(∫ w)` for any `SurfaceIntegral`
and nonnegative integrable weight `w ≥ 0` with `u w` and `u² w` in `I.dom`. -/
lemma surfaceIntegral_weighted_cauchy_schwarz {X : Type*} (I : SurfaceIntegral X)
    (u w : X → ℝ) (hw : ∀ x : X, 0 ≤ w x)
    (hw_dom : I.dom w)
    (huw_dom : I.dom (fun x => u x * w x))
    (huSqw_dom : I.dom (fun x => (u x) ^ 2 * w x)) :
    (I.int (fun x => u x * w x)) ^ 2 ≤
      I.int (fun x => (u x) ^ 2 * w x) * I.int w := by
  let A : ℝ := I.int (fun x => (u x) ^ 2 * w x)
  let B : ℝ := I.int (fun x => u x * w x)
  let C : ℝ := I.int w
  have hA_nn : 0 ≤ A := I.int_nonneg huSqw_dom fun x => mul_nonneg (sq_nonneg (u x)) (hw x)
  have hC_nn : 0 ≤ C := I.int_nonneg hw_dom hw
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hfn : (fun x => (t * u x + 1) ^ 2 * w x) =
        (fun x => (t ^ 2 * ((u x) ^ 2 * w x) + (2 * t) * (u x * w x)) + w x) := by
      funext x; ring
    have hdom_comb :
        I.dom (fun x => (t ^ 2 * ((u x) ^ 2 * w x) + (2 * t) * (u x * w x)) + w x) :=
      I.dom_add (I.dom_add (I.dom_smul (t ^ 2) huSqw_dom) (I.dom_smul (2 * t) huw_dom)) hw_dom
    have hdom_lhs : I.dom (fun x => (t * u x + 1) ^ 2 * w x) := by
      rw [hfn]; exact hdom_comb
    have hnn := I.int_nonneg hdom_lhs (fun x => mul_nonneg (sq_nonneg _) (hw x))
    rw [hfn,
      I.int_add (I.dom_add (I.dom_smul (t ^ 2) huSqw_dom) (I.dom_smul (2 * t) huw_dom)) hw_dom,
      I.int_add (I.dom_smul (t ^ 2) huSqw_dom) (I.dom_smul (2 * t) huw_dom),
      I.int_smul (t ^ 2) huSqw_dom,
      I.int_smul (2 * t) huw_dom] at hnn
    dsimp only [A, B, C]
    linarith
  change B ^ 2 ≤ A * C
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_cases hB0 : B = 0
    · rw [hB0]; nlinarith
    · exfalso
      have htest := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at htest
      have hsimpl : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hB0]; ring
      nlinarith
  · have htest := hquad (-B / A)
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hmul : 0 ≤ A * ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) :=
      mul_nonneg (le_of_lt hA_pos) htest
    have hsimpl : A * ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_ne]; ring
    linarith

/-- Conditional pointwise-and-integral model of a closed smooth convex hypersurface `Γ⁴ ⊂ M⁵`
in a five-dimensional Riemannian manifold with `-1 ≤ K ≤ -λ` (`0 ≤ λ ≤ 1`), packaging:
- a domain-restricted positive linear integral operator `surf : SurfaceIntegral X`
  (instantiated by `SurfaceIntegral.ofFiniteMeasure` on integrable functions for any finite
  hypersurface volume measure) together with explicit integrability (`surf.dom`) hypotheses
  for each geometric integrand,
- the pointwise ambient algebraic curvature tensor `R(x) ∈ ℛ₅` pinched in `[-1, -λ]`,
- the unit outward normal `nu(x)` and principal-frame isometric hyperplane embedding `L(x)`,
- nonnegative principal curvatures `kap(x) : Fin 4 → ℝ` and radial cosine `u(x) = ⟨∇r, ν⟩ ∈ [0, 1]`,
- and the explicit integral hypotheses corresponding to intrinsic 4D Gauss-Bonnet
  `∫_Γ Pf_4(R^Γ) = |S⁴|` and the first two Hsiung-Minkowski Newton-transform integral
  inequalities (`j = 1, 2` of eq. (15) in Ghomi, `arXiv:2608.12020`, Lemma 4.3). -/
structure FiveDimConvexHypersurfaceModel (X : Type*) (lam : ℝ) where
  surf : SurfaceIntegral X
  unitSphereFourArea : ℝ
  ambientR : X → AlgebraicCurvatureTensor 5
  normalVec : X → Fin 5 → ℝ
  tangentMap : X → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)
  principalCurv : X → Fin 4 → ℝ
  radialCos : X → ℝ
  pinched_ambient : ∀ x : X, IsPinchedCurvature (ambientR x) (-1) (-lam)
  hyperplane_orth : ∀ x : X, IsUnitNormalHyperplane (normalVec x) (tangentMap x)
  convex_curv : ∀ (x : X) (i : Fin 4), 0 ≤ principalCurv x i
  radialCos_nonneg : ∀ x : X, 0 ≤ radialCos x
  radialCos_le_one : ∀ x : X, radialCos x ≤ 1
  dom_radialCos_sq : surf.dom (fun x => (radialCos x) ^ 2)
  dom_firstMean : surf.dom (fun x => fourDimFirstMeanCurvature (principalCurv x))
  dom_radial_firstMean :
    surf.dom (fun x => radialCos x * fourDimFirstMeanCurvature (principalCurv x))
  dom_radialSq_firstMean :
    surf.dom (fun x => (radialCos x) ^ 2 * fourDimFirstMeanCurvature (principalCurv x))
  dom_secondMean : surf.dom (fun x => fourDimSecondMeanCurvature (principalCurv x))
  dom_gaussKronecker : surf.dom (fun x => fourDimGaussKronecker (principalCurv x))
  dom_tangentialRicci :
    surf.dom (fun x => tangentialRicciNorm (ambientR x) (normalVec x))
  dom_ambientPfaffian :
    surf.dom (fun x => fourDimPfaffian ((ambientR x).pullback (tangentMap x)))
  dom_linearCurvature :
    surf.dom (fun x =>
      fourDimLinearCurvatureTerm ((ambientR x).pullback (tangentMap x)) (principalCurv x))
  intrinsic_gauss_bonnet :
    surf.int (fun x =>
      fourDimPfaffian
        ((ambientR x).pullback (tangentMap x) +
          halfKulkarniNomizu (Matrix.diagonal (principalCurv x))
            (Matrix.isSymm_diagonal (principalCurv x)))) = unitSphereFourArea
  hsiung_minkowski_first :
    Real.sqrt lam * (3 * surf.int (fun _ => 1) + surf.int (fun x => (radialCos x) ^ 2)) ≤
      surf.int (fun x => radialCos x * fourDimFirstMeanCurvature (principalCurv x))
  hsiung_minkowski_second :
    Real.sqrt lam *
        (2 * surf.int (fun x => fourDimFirstMeanCurvature (principalCurv x)) +
          surf.int (fun x => (radialCos x) ^ 2 * fourDimFirstMeanCurvature (principalCurv x))) -
      surf.int (fun x => tangentialRicciNorm (ambientR x) (normalVec x)) ≤
      2 * surf.int (fun x => fourDimSecondMeanCurvature (principalCurv x))

/-- Our new five-dimensional diameter-free Willmore-Saleemi total-curvature pinching
threshold `λ_5^⋆ = (√5 - 2 + √(73 + 12 √5)) / (2 (4 + √5)) ≈ 0.8200444`. -/
noncomputable def fiveDimPinchingThresholdStar : ℝ :=
  (Real.sqrt 5 - 2 + Real.sqrt (73 + 12 * Real.sqrt 5)) / (2 * (4 + Real.sqrt 5))

/-- Ghomi's five-dimensional pinching threshold `λ_5 = (1 + √113) / 14 ≈ 0.8307247`
(`arXiv:2608.12020`, Theorem 1.2 and Proposition 6.3). -/
noncomputable def ghomiFiveDimPinchingThreshold : ℝ :=
  (1 + Real.sqrt 113) / 14

/-- Coefficient `((4 + √5) λ² - (√5 - 2) λ - 4) / 4` in our coupled five-dimensional
total-curvature defect bound `𝒢(Γ) - |S⁴| ≥ fiveDimDefectCoeffStar(λ) |Γ|`. -/
noncomputable def fiveDimDefectCoeffStar (lam : ℝ) : ℝ :=
  ((4 + Real.sqrt 5) * lam ^ 2 - (Real.sqrt 5 - 2) * lam - 4) / 4

/-- Certified rational upper bound `λ_5^⋆ < 410023 / 500000 = 0.820046`. -/
theorem fiveDimPinchingThresholdStar_lt_rational :
    fiveDimPinchingThresholdStar < (410023 / 500000 : ℝ) := by
  have hsq5_lo : (22360679 / 10000000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22360679 / 10000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_hi : Real.sqrt 5 < (559017 / 250000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 559017 / 250000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrad_hi : Real.sqrt (73 + 12 * Real.sqrt 5) < (49958187 / 5000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49958187 / 5000000)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    linarith
  unfold fiveDimPinchingThresholdStar
  have hden_pos : 0 < 2 * (4 + Real.sqrt 5) := by positivity
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- Certified rational separation `410023 / 500000 < (1 + √113) / 14 = λ_5^{Ghomi}`. -/
theorem rational_lt_ghomiFiveDimPinchingThreshold :
    (410023 / 500000 : ℝ) < ghomiFiveDimPinchingThreshold := by
  unfold ghomiFiveDimPinchingThreshold
  have h113 : (2620161 / 250000 : ℝ) < Real.sqrt 113 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2620161 / 250000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Strict improvement `λ_5^⋆ < λ_5^{Ghomi}` over Ghomi's August 2026 threshold. -/
theorem fiveDimPinchingThresholdStar_lt_ghomi :
    fiveDimPinchingThresholdStar < ghomiFiveDimPinchingThreshold :=
  lt_trans fiveDimPinchingThresholdStar_lt_rational rational_lt_ghomiFiveDimPinchingThreshold

/-- Nonnegativity of `fiveDimDefectCoeffStar λ` for every `λ ≥ λ_5^⋆` (and positivity for
`λ > λ_5^⋆`). -/
lemma fiveDimDefectCoeffStar_nonneg {lam : ℝ}
    (hlam : fiveDimPinchingThresholdStar ≤ lam) :
    0 ≤ fiveDimDefectCoeffStar lam := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hW_nn : 0 ≤ 73 + 12 * Real.sqrt 5 := by positivity
  have hsqW : Real.sqrt (73 + 12 * Real.sqrt 5) ^ 2 = 73 + 12 * Real.sqrt 5 :=
    Real.sq_sqrt hW_nn
  have hden_pos : 0 < 2 * (4 + Real.sqrt 5) := by positivity
  unfold fiveDimPinchingThresholdStar at hlam
  have hmul : Real.sqrt 5 - 2 + Real.sqrt (73 + 12 * Real.sqrt 5) ≤
      lam * (2 * (4 + Real.sqrt 5)) := (div_le_iff₀ hden_pos).mp hlam
  have hshift : Real.sqrt (73 + 12 * Real.sqrt 5) ≤
      2 * (4 + Real.sqrt 5) * lam - (Real.sqrt 5 - 2) := by linarith
  have hsq_ineq :
      73 + 12 * Real.sqrt 5 ≤ (2 * (4 + Real.sqrt 5) * lam - (Real.sqrt 5 - 2)) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (73 + 12 * Real.sqrt 5) := Real.sqrt_nonneg _
    nlinarith [hsqW]
  have hdisc :
      (2 * (4 + Real.sqrt 5) * lam - (Real.sqrt 5 - 2)) ^ 2 - (73 + 12 * Real.sqrt 5) =
        4 * (4 + Real.sqrt 5) *
          ((4 + Real.sqrt 5) * lam ^ 2 - (Real.sqrt 5 - 2) * lam - 4) := by
    nlinarith [hsq5]
  unfold fiveDimDefectCoeffStar
  have hpos4 : 0 < 4 * (4 + Real.sqrt 5) := by positivity
  nlinarith

lemma fiveDimDefectCoeffStar_pos {lam : ℝ}
    (hlam : fiveDimPinchingThresholdStar < lam) :
    0 < fiveDimDefectCoeffStar lam := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hW_pos : 0 < 73 + 12 * Real.sqrt 5 := by positivity
  have hsqW : Real.sqrt (73 + 12 * Real.sqrt 5) ^ 2 = 73 + 12 * Real.sqrt 5 :=
    Real.sq_sqrt (le_of_lt hW_pos)
  have hden_pos : 0 < 2 * (4 + Real.sqrt 5) := by positivity
  unfold fiveDimPinchingThresholdStar at hlam
  have hmul : Real.sqrt 5 - 2 + Real.sqrt (73 + 12 * Real.sqrt 5) <
      lam * (2 * (4 + Real.sqrt 5)) := (div_lt_iff₀ hden_pos).mp hlam
  have hshift : Real.sqrt (73 + 12 * Real.sqrt 5) <
      2 * (4 + Real.sqrt 5) * lam - (Real.sqrt 5 - 2) := by linarith
  have hsq_ineq :
      73 + 12 * Real.sqrt 5 < (2 * (4 + Real.sqrt 5) * lam - (Real.sqrt 5 - 2)) ^ 2 := by
    have hpos : 0 < Real.sqrt (73 + 12 * Real.sqrt 5) := Real.sqrt_pos.mpr hW_pos
    nlinarith [hsqW]
  have hdisc :
      (2 * (4 + Real.sqrt 5) * lam - (Real.sqrt 5 - 2)) ^ 2 - (73 + 12 * Real.sqrt 5) =
        4 * (4 + Real.sqrt 5) *
          ((4 + Real.sqrt 5) * lam ^ 2 - (Real.sqrt 5 - 2) * lam - 4) := by
    nlinarith [hsq5]
  unfold fiveDimDefectCoeffStar
  have hpos4 : 0 < 4 * (4 + Real.sqrt 5) := by positivity
  nlinarith

/-- Conditional coupled five-dimensional total-curvature defect reduction: for every
`FiveDimConvexHypersurfaceModel X lam` (`0 ≤ λ ≤ 1`), combining our unconditional pointwise
Pfaffian-Codazzi inequality (`fiveDim_coupled_pfaffian_ricci_bound`) and Gauss-Pfaffian
identity (`fourDimPfaffian_gauss_equation_identity`) with the model's explicit Gauss-Bonnet
and Hsiung-Minkowski integral assumptions yields
`𝒢(Γ) - |S⁴| ≥ (((4 + √5) λ² - (√5 - 2) λ - 4) / 4) |Γ|`, strictly strengthening the
defect coefficient `(7 λ² - λ - 4) / 4` of Proposition 6.3 in Ghomi (`arXiv:2608.12020`). -/
theorem fiveDim_total_curvature_defect_theorem {X : Type*} {lam : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 1)
    (M : FiveDimConvexHypersurfaceModel X lam) :
    fiveDimDefectCoeffStar lam * M.surf.int (fun _ => 1) ≤
      M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x)) -
        M.unitSphereFourArea := by
  let I := M.surf
  let area : ℝ := I.int (fun _ => 1)
  let M₁ : ℝ := I.int (fun x => fourDimFirstMeanCurvature (M.principalCurv x))
  let M₂ : ℝ := I.int (fun x => fourDimSecondMeanCurvature (M.principalCurv x))
  let U₁ : ℝ := I.int (fun x => M.radialCos x * fourDimFirstMeanCurvature (M.principalCurv x))
  let W₁ : ℝ := I.int (fun x => (M.radialCos x) ^ 2 * fourDimFirstMeanCurvature (M.principalCurv x))
  let RicInt : ℝ := I.int (fun x => tangentialRicciNorm (M.ambientR x) (M.normalVec x))
  let PfInt : ℝ := I.int (fun x => fourDimPfaffian ((M.ambientR x).pullback (M.tangentMap x)))
  let LinInt : ℝ := I.int (fun x =>
    fourDimLinearCurvatureTerm ((M.ambientR x).pullback (M.tangentMap x)) (M.principalCurv x))
  have harea_nn : 0 ≤ area := I.int_nonneg (I.dom_const 1) fun _ => by norm_num
  have hsig1_nn : ∀ x : X, 0 ≤ fourDimFirstMeanCurvature (M.principalCurv x) := by
    intro x
    unfold fourDimFirstMeanCurvature
    linarith [M.convex_curv x 0, M.convex_curv x 1, M.convex_curv x 2, M.convex_curv x 3]
  have hM1_nn : 0 ≤ M₁ := I.int_nonneg M.dom_firstMean hsig1_nn
  have hU1_le_M1 : U₁ ≤ M₁ := by
    refine surfaceIntegral_mono I M.dom_radial_firstMean M.dom_firstMean fun x => ?_
    have h1 := M.radialCos_le_one x
    have h2 := hsig1_nn x
    nlinarith
  have hu2_nn : 0 ≤ I.int (fun x => (M.radialCos x) ^ 2) :=
    I.int_nonneg M.dom_radialCos_sq fun x => sq_nonneg _
  have ha_nn : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
  have ha_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_nn
  have hU1_lb : 3 * Real.sqrt lam * area ≤ U₁ := by
    have hhm1 := M.hsiung_minkowski_first
    nlinarith
  have hcs : U₁ ^ 2 ≤ W₁ * M₁ :=
    surfaceIntegral_weighted_cauchy_schwarz I M.radialCos
      (fun x => fourDimFirstMeanCurvature (M.principalCurv x)) hsig1_nn
      M.dom_firstMean M.dom_radial_firstMean M.dom_radialSq_firstMean
  have hnewton_prod : 9 * lam * area ≤ Real.sqrt lam * (2 * M₁ + W₁) := by
    rcases eq_or_lt_of_le hM1_nn with hM1_zero | hM1_pos
    · have hU1_zero : U₁ ≤ 0 := by linarith
      have hprod_zero : Real.sqrt lam * area = 0 := by nlinarith
      have hW1_nn : 0 ≤ W₁ :=
        I.int_nonneg M.dom_radialSq_firstMean fun x => mul_nonneg (sq_nonneg _) (hsig1_nn x)
      have hlhs0 : 9 * lam * area = 9 * Real.sqrt lam * (Real.sqrt lam * area) := by
        nlinarith [ha_sq]
      rw [hlhs0, hprod_zero]
      nlinarith
    · have hpoly : 3 * U₁ * M₁ ≤ (2 * M₁ + W₁) * M₁ := by
        have hfac : 0 ≤ (2 * M₁ - U₁) * (M₁ - U₁) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [hcs, hfac]
      have h3U1 : 3 * U₁ ≤ 2 * M₁ + W₁ := by nlinarith
      have h9 : 9 * Real.sqrt lam * area ≤ 2 * M₁ + W₁ := by linarith
      have hmul := mul_le_mul_of_nonneg_left h9 ha_nn
      nlinarith [ha_sq]
  have h2M2 : 9 * lam * area - RicInt ≤ 2 * M₂ := by
    have hhm2 := M.hsiung_minkowski_second
    linarith
  have hgb_decomp :
      M.unitSphereFourArea =
        I.int (fun x => fourDimGaussKronecker (M.principalCurv x)) +
          (1 / 3 : ℝ) * LinInt + PfInt := by
    rw [← M.intrinsic_gauss_bonnet]
    have hpt :
        (fun x =>
          fourDimPfaffian
            ((M.ambientR x).pullback (M.tangentMap x) +
              halfKulkarniNomizu (Matrix.diagonal (M.principalCurv x))
                (Matrix.isSymm_diagonal (M.principalCurv x)))) =
          (fun x =>
            (fourDimGaussKronecker (M.principalCurv x) +
              (1 / 3 : ℝ) *
                fourDimLinearCurvatureTerm
                  ((M.ambientR x).pullback (M.tangentMap x)) (M.principalCurv x)) +
              fourDimPfaffian ((M.ambientR x).pullback (M.tangentMap x))) := by
      funext x
      rw [fourDimPfaffian_gauss_equation_identity]
    rw [hpt,
      I.int_add (I.dom_add M.dom_gaussKronecker (I.dom_smul (1 / 3 : ℝ) M.dom_linearCurvature))
        M.dom_ambientPfaffian,
      I.int_add M.dom_gaussKronecker (I.dom_smul (1 / 3 : ℝ) M.dom_linearCurvature),
      I.int_smul (1 / 3 : ℝ) M.dom_linearCurvature]
  have hLin_ub : LinInt ≤ -lam * M₂ := by
    have h1 : LinInt ≤ I.int (fun x => (-lam) * fourDimSecondMeanCurvature (M.principalCurv x)) := by
      refine surfaceIntegral_mono I M.dom_linearCurvature
        (I.dom_smul (-lam) M.dom_secondMean) fun x => ?_
      exact fourDimLinearCurvatureTerm_le_neg_pinched
        ((M.ambientR x).pullback (M.tangentMap x)) (M.principalCurv x)
        (pullback_isPinchedCurvature (M.ambientR x)
          (M.hyperplane_orth x).orthonormal_map (M.pinched_ambient x))
        (M.convex_curv x)
    rw [I.int_smul (-lam) M.dom_secondMean] at h1
    exact h1
  have hcoupled_int :
      PfInt + (lam / 6) * RicInt ≤
        (1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam)) * area := by
    have hlhs_eq :
        PfInt + (lam / 6) * RicInt =
          I.int (fun x =>
            fourDimPfaffian ((M.ambientR x).pullback (M.tangentMap x)) +
              (lam / 6) * tangentialRicciNorm (M.ambientR x) (M.normalVec x)) := by
      rw [I.int_add M.dom_ambientPfaffian (I.dom_smul (lam / 6) M.dom_tangentialRicci),
        I.int_smul (lam / 6) M.dom_tangentialRicci]
    have hrhs_eq :
        (1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam)) * area =
          I.int (fun _ => 1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam)) := by
      dsimp only [area]
      have := I.int_smul (1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam)) (I.dom_const 1)
      simpa [mul_one] using this.symm
    rw [hlhs_eq, hrhs_eq]
    refine surfaceIntegral_mono I
      (I.dom_add M.dom_ambientPfaffian (I.dom_smul (lam / 6) M.dom_tangentialRicci))
      (I.dom_const (1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam))) fun x => ?_
    exact fiveDim_coupled_pfaffian_ricci_bound (M.ambientR x) hlam_nn hlam_le
      (M.pinched_ambient x) (M.hyperplane_orth x)
  unfold fiveDimDefectCoeffStar
  nlinarith

/-- Diameter-free five-dimensional Willmore-Saleemi total-curvature theorem at our improved
pinching threshold `λ_5^⋆ = (√5 - 2 + √(73 + 12 √5)) / (2 (4 + √5)) < 410023 / 500000`:
whenever `λ_5^⋆ ≤ λ ≤ 1`, every `FiveDimConvexHypersurfaceModel X lam` satisfies
`𝒢(Γ) ≥ |S⁴|`. -/
theorem fiveDim_total_curvature_pinched_theorem {X : Type*} {lam : ℝ}
    (hlam_lb : fiveDimPinchingThresholdStar ≤ lam) (hlam_le : lam ≤ 1)
    (M : FiveDimConvexHypersurfaceModel X lam) :
    M.unitSphereFourArea ≤
      M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x)) := by
  have hstar_pos : 0 ≤ fiveDimPinchingThresholdStar := by
    unfold fiveDimPinchingThresholdStar
    have h2_lt_sq5 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    positivity
  have hdef := fiveDim_total_curvature_defect_theorem (le_trans hstar_pos hlam_lb) hlam_le M
  have hcoeff := fiveDimDefectCoeffStar_nonneg hlam_lb
  have harea := M.surf.int_nonneg (M.surf.dom_const 1) (fun _ => by norm_num)
  nlinarith

/-- Concrete strict separation witness below Ghomi's threshold: at the rational pinching ratio
`λ = 410023 / 500000 < (1 + √113) / 14 = λ_5^{Ghomi}` (where Ghomi's Proposition 6.3 defect
bound `(7 λ² - λ - 4) / 4 < 0` fails), every positive-area
`FiveDimConvexHypersurfaceModel X (410023 / 500000)` satisfies the strict total-curvature
inequality `𝒢(Γ) > |S⁴|`. -/
theorem fiveDim_strict_excess_below_ghomi_threshold {X : Type*}
    (M : FiveDimConvexHypersurfaceModel X (410023 / 500000 : ℝ))
    (harea_pos : 0 < M.surf.int (fun _ => 1)) :
    (410023 / 500000 : ℝ) < ghomiFiveDimPinchingThreshold ∧
      (7 * (410023 / 500000 : ℝ) ^ 2 - (410023 / 500000 : ℝ) - 4) / 4 < 0 ∧
      M.unitSphereFourArea <
        M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x)) := by
  refine ⟨rational_lt_ghomiFiveDimPinchingThreshold, by norm_num, ?_⟩
  have hdef := fiveDim_total_curvature_defect_theorem
    (by norm_num : (0 : ℝ) ≤ 410023 / 500000) (by norm_num : (410023 / 500000 : ℝ) ≤ 1) M
  have hpos := fiveDimDefectCoeffStar_pos fiveDimPinchingThresholdStar_lt_rational
  nlinarith

end TruthMines.CartanHadamardPinchedTotalCurvature
