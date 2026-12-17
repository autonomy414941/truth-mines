module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import TruthMines.VacuumTrappedSurfaces.SobolevEndpoint
public import TruthMines.VacuumTrappedSurfaces.VacuumWitnesses

/-!
# Global `C^∞(ℝ³)` 3D Einstein vacuum `H^{3/2}(ℝ³)` metric blow-up and elliptic degeneration

This module establishes sharpness of the pointwise `L^∞` metric ellipticity hypothesis in
three-dimensional scale-critical `H^{3/2}(ℝ³) × H^{1/2}(ℝ³)` vacuum geometry in un-gauged
Cartesian coordinates:

1. **Exact 3D diffeomorphism pullback flatness (`ricci3_pullbackEuclidMetric3_eq_zero`,
   `satisfiesVacuumConstraints3_pullbackEuclidMetric3`)**:
   For any `C³` map `Ψ : ℝ³ → ℝ³` whose Jacobian matrix `J(x)_{ma} = ∂_a Ψ_m(x)` is symmetric and
   strictly positive-definite at every `x ∈ ℝ³`, `g_Ψ(x) = J(x)ᵀ J(x)` satisfies `Ric(g_Ψ) ≡ 0`
   and `(g_Ψ, 0)` solves the exact nonlinear 3D Einstein vacuum constraint equations on `ℝ³`.
2. **Unified dyadic Gaussian vacuum family (`capacitaryVacuumMetric3`)**:
   Using `Ψ_{N,a}(x) = (1 + a ∑_{j=1}^N exp(-4^j ‖x‖²)) x` together with pairwise `Ḣ¹–Ḣ²`
   Fourier interpolation across dyadic scales, we prove the uniform scale-critical bound
   `‖g_{N,a} - e‖_{H^{3/2}(ℝ³)}² ≤ C_cap (N a² + N³ a⁴)` and deduce two unconditional global
   `C^∞(ℝ³)` vacuum sharpness theorems:
   * `capacitary_vacuum_h32_unbounded_metric`: arbitrarily small `‖g - e‖_{H^{3/2}(ℝ³)} < ε`
     with `g(0)_{00} > M` (unbounded metric blow-up inside the 3D vacuum constraint manifold);
   * `capacitary_vacuum_h32_inverse_degeneration`: arbitrarily small `‖g - e‖_{H^{3/2}(ℝ³)} < ε`
     and uniform metric boundedness `frobNormSq3 (g x) ≤ 20736` with `(g(0)⁻¹)_{00} > M` and
     `g(0)_{00} < M⁻¹` (arbitrarily severe elliptic degeneration inside the 3D vacuum
     constraint manifold).
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Exact 3D diffeomorphism pullback flatness -/

/-- Cartesian Jacobian matrix `J(x)_{ma} = ∂_a (Ψ_m)(x)` of a map `Ψ : ℝ³ → ℝ³`. -/
def jacobianMat3 (Ψ : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun m a => pderiv3 a (fun y => Ψ y m) x)

/-- Pullback `g_Ψ(x) = J(x)ᵀ J(x)` of the flat Euclidean metric `e` on `ℝ³` along `Ψ`. -/
def pullbackEuclidMetric3 (Ψ : Vec3 → Vec3) : Sym2Field3 :=
  fun x => (jacobianMat3 Ψ x)ᵀ * jacobianMat3 Ψ x

lemma pullbackEuclidMetric3_apply (Ψ : Vec3 → Vec3) (x : Vec3) (a b : Fin 3) :
    pullbackEuclidMetric3 Ψ x a b =
      ∑ m : Fin 3, pderiv3 a (fun y => Ψ y m) x * pderiv3 b (fun y => Ψ y m) x := by
  simp [pullbackEuclidMetric3, jacobianMat3, Matrix.mul_apply, Matrix.transpose_apply]

lemma pullbackEuclidMetric3_posDef {Ψ : Vec3 → Vec3} {x : Vec3}
    (hJ_symm : (jacobianMat3 Ψ x).IsSymm) (hJ_pos : (jacobianMat3 Ψ x).PosDef) :
    (pullbackEuclidMetric3 Ψ x).PosDef := by
  have hsymm_eq : (jacobianMat3 Ψ x)ᵀ = jacobianMat3 Ψ x := hJ_symm
  have hg_eq : pullbackEuclidMetric3 Ψ x = jacobianMat3 Ψ x * jacobianMat3 Ψ x := by
    unfold pullbackEuclidMetric3
    rw [hsymm_eq]
  rw [hg_eq, Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (jacobianMat3 Ψ x * jacobianMat3 Ψ x).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply]
    refine sum_congr rfl fun m _ => ?_
    rw [hJ_symm.apply j m, hJ_symm.apply m i, mul_comm]
  refine ⟨hherm, fun v hv => ?_⟩
  let w : Fin 3 → ℝ := (jacobianMat3 Ψ x).mulVec v
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hdet_ne : (jacobianMat3 Ψ x).det ≠ 0 := ne_of_gt hJ_pos.det_pos
    have hv_eq : (jacobianMat3 Ψ x)⁻¹.mulVec w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.one_mulVec]
    rw [hw0, Matrix.mulVec_zero] at hv_eq
    exact hv hv_eq.symm
  have hval : star v ⬝ᵥ (jacobianMat3 Ψ x * jacobianMat3 Ψ x).mulVec v =
      ∑ m : Fin 3, (w m) ^ 2 := by
    dsimp only [w]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three,
      hJ_symm.apply 1 0, hJ_symm.apply 2 0, hJ_symm.apply 2 1]
    ring
  rw [hval]
  have hex : ∃ m : Fin 3, w m ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hw_ne
    ext m; exact h0 m
  obtain ⟨m₀, hm₀⟩ := hex
  exact sum_pos' (fun m _ => sq_nonneg (w m)) ⟨m₀, mem_univ m₀, sq_pos_of_ne_zero hm₀⟩

lemma pullbackEuclidMetric3_inv {Ψ : Vec3 → Vec3} {x : Vec3}
    (hJ_symm : (jacobianMat3 Ψ x).IsSymm) (hJ_pos : (jacobianMat3 Ψ x).PosDef) :
    (pullbackEuclidMetric3 Ψ x)⁻¹ = (jacobianMat3 Ψ x)⁻¹ * (jacobianMat3 Ψ x)⁻¹ := by
  have hdet_ne : (jacobianMat3 Ψ x).det ≠ 0 := ne_of_gt hJ_pos.det_pos
  have hu : IsUnit (jacobianMat3 Ψ x).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hg_eq : pullbackEuclidMetric3 Ψ x = jacobianMat3 Ψ x * jacobianMat3 Ψ x := by
    unfold pullbackEuclidMetric3
    rw [hJ_symm]
  refine Matrix.inv_eq_right_inv ?_
  rw [hg_eq]
  calc
    (jacobianMat3 Ψ x * jacobianMat3 Ψ x) * ((jacobianMat3 Ψ x)⁻¹ * (jacobianMat3 Ψ x)⁻¹)
        = jacobianMat3 Ψ x * (jacobianMat3 Ψ x * (jacobianMat3 Ψ x)⁻¹) * (jacobianMat3 Ψ x)⁻¹ := by
          simp [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.mul_nonsing_inv _ hu]

lemma christoffel3_pullbackEuclidMetric3 {Ψ : Vec3 → Vec3}
    (hΨ : ∀ m : Fin 3, ContDiff ℝ 2 (fun x => Ψ x m))
    (hJ_symm : ∀ x : Vec3, (jacobianMat3 Ψ x).IsSymm)
    (hJ_pos : ∀ x : Vec3, (jacobianMat3 Ψ x).PosDef)
    (x : Vec3) (c a b : Fin 3) :
    christoffel3 (pullbackEuclidMetric3 Ψ) x c a b =
      ∑ m : Fin 3, (jacobianMat3 Ψ x)⁻¹ c m *
        pderiv3 a (pderiv3 b (fun y => Ψ y m)) x := by
  have hdiff_J : ∀ (m p : Fin 3),
      DifferentiableAt ℝ (pderiv3 p (fun y => Ψ y m)) x := by
    intro m p
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y => Ψ y m)) x :=
      ((hΨ m).contDiffAt.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 p)).hasFDerivAt.comp x hfd.hasFDerivAt).differentiableAt
  have hdg : ∀ (k p q : Fin 3),
      pderiv3 k (fun y => pullbackEuclidMetric3 Ψ y p q) x =
        ∑ m : Fin 3,
          (pderiv3 k (pderiv3 p (fun y => Ψ y m)) x * pderiv3 q (fun y => Ψ y m) x +
           pderiv3 p (fun y => Ψ y m) x * pderiv3 k (pderiv3 q (fun y => Ψ y m)) x) := by
    intro k p q
    have heq : (fun y => pullbackEuclidMetric3 Ψ y p q) =
        fun y => ∑ m : Fin 3, pderiv3 p (fun z => Ψ z m) y * pderiv3 q (fun z => Ψ z m) y := by
      ext y; exact pullbackEuclidMetric3_apply Ψ y p q
    rw [heq, pderiv3_sum univ k (fun m _ => (hdiff_J m p).fun_mul (hdiff_J m q))]
    exact sum_congr rfl fun m _ => pderiv3_mul k (hdiff_J m p) (hdiff_J m q)
  have hcomb : ∀ d : Fin 3,
      pderiv3 a (fun y => pullbackEuclidMetric3 Ψ y b d) x +
      pderiv3 b (fun y => pullbackEuclidMetric3 Ψ y a d) x -
      pderiv3 d (fun y => pullbackEuclidMetric3 Ψ y a b) x =
        2 * ∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Ψ y m)) x *
          jacobianMat3 Ψ x m d := by
    intro d
    rw [hdg a b d, hdg b a d, hdg d a b, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have hba := pderiv3_comm b a ((hΨ m).contDiffAt (x := x))
    have hda := pderiv3_comm d a ((hΨ m).contDiffAt (x := x))
    have hdb := pderiv3_comm d b ((hΨ m).contDiffAt (x := x))
    simp only [jacobianMat3, Matrix.of_apply]
    rw [hba, hda, hdb]
    ring
  have hdet_ne : (jacobianMat3 Ψ x).det ≠ 0 := ne_of_gt (hJ_pos x).det_pos
  have hright : (jacobianMat3 Ψ x)⁻¹ * jacobianMat3 Ψ x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hinv_J : ∀ m : Fin 3,
      ∑ d : Fin 3, (pullbackEuclidMetric3 Ψ x)⁻¹ c d * jacobianMat3 Ψ x m d =
        (jacobianMat3 Ψ x)⁻¹ c m := by
    intro m
    rw [pullbackEuclidMetric3_inv (hJ_symm x) (hJ_pos x)]
    have hJm : ∀ d : Fin 3, jacobianMat3 Ψ x m d = jacobianMat3 Ψ x d m :=
      fun d => (hJ_symm x).apply d m
    calc
      (∑ d : Fin 3, ((jacobianMat3 Ψ x)⁻¹ * (jacobianMat3 Ψ x)⁻¹) c d * jacobianMat3 Ψ x m d)
          = ((jacobianMat3 Ψ x)⁻¹ * ((jacobianMat3 Ψ x)⁻¹ * jacobianMat3 Ψ x)) c m := by
            simp_rw [hJm, Matrix.mul_apply, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun k _ => sum_congr rfl fun d _ => by ring
      _ = (jacobianMat3 Ψ x)⁻¹ c m := by
            rw [hright, Matrix.mul_one]
  unfold christoffel3
  simp_rw [hcomb]
  calc
    (1 / 2 : ℝ) * ∑ d : Fin 3, (pullbackEuclidMetric3 Ψ x)⁻¹ c d *
        (2 * ∑ m : Fin 3, pderiv3 a (pderiv3 b (fun y => Ψ y m)) x * jacobianMat3 Ψ x m d)
        = ∑ m : Fin 3, (∑ d : Fin 3, (pullbackEuclidMetric3 Ψ x)⁻¹ c d * jacobianMat3 Ψ x m d) *
            pderiv3 a (pderiv3 b (fun y => Ψ y m)) x := by
          rw [mul_sum]
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun m _ => by
            rw [sum_mul]
            exact sum_congr rfl fun d _ => by ring
    _ = ∑ m : Fin 3, (jacobianMat3 Ψ x)⁻¹ c m *
          pderiv3 a (pderiv3 b (fun y => Ψ y m)) x := by
          refine sum_congr rfl fun m _ => by rw [hinv_J m]

/-- **Exact 3D pullback flatness theorem**: the pullback `pullbackEuclidMetric3 Ψ` of the
Euclidean metric along any `C³` map `Ψ : ℝ³ → ℝ³` with symmetric positive-definite Jacobian
has identically zero Ricci curvature on all of `ℝ³`. -/
theorem ricci3_pullbackEuclidMetric3_eq_zero {Ψ : Vec3 → Vec3}
    (hΨ : ∀ m : Fin 3, ContDiff ℝ 3 (fun x => Ψ x m))
    (hJ_symm : ∀ x : Vec3, (jacobianMat3 Ψ x).IsSymm)
    (hJ_pos : ∀ x : Vec3, (jacobianMat3 Ψ x).PosDef)
    (x : Vec3) (i j : Fin 3) :
    ricci3 (pullbackEuclidMetric3 Ψ) x i j = 0 := by
  have hΨ2 : ∀ m : Fin 3, ContDiff ℝ 2 (fun y => Ψ y m) :=
    fun m => (hΨ m).of_le (by norm_num)
  have hdp_c2 : ∀ (m b : Fin 3), ContDiff ℝ 2 (pderiv3 b (fun y => Ψ y m)) := by
    intro m b
    have h21 : ((2 : ℕ∞ω) + 1) ≤ 3 := by norm_num
    have hfd : ContDiff ℝ 2 (fderiv ℝ (fun y => Ψ y m)) :=
      (hΨ m).fderiv_right (m := 2) h21
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 b)).contDiff.comp hfd
  have hdiff_J : ∀ (p q : Fin 3),
      DifferentiableAt ℝ (fun y => jacobianMat3 Ψ y p q) x := by
    intro p q
    simpa [jacobianMat3] using (hdp_c2 p q).differentiable (by norm_num) x
  have hdd_diff : ∀ (m a b : Fin 3),
      DifferentiableAt ℝ (pderiv3 a (pderiv3 b (fun y => Ψ y m))) x := by
    intro m a b
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hfd : DifferentiableAt ℝ (fderiv ℝ (pderiv3 b (fun y => Ψ y m))) x :=
      ((hdp_c2 m b).contDiffAt.fderiv_right (m := 1) h11).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).hasFDerivAt.comp x hfd.hasFDerivAt).differentiableAt
  have hchris_deriv : ∀ (k c a b : Fin 3),
      pderiv3 k (fun y => christoffel3 (pullbackEuclidMetric3 Ψ) y c a b) x +
        ∑ q : Fin 3, christoffel3 (pullbackEuclidMetric3 Ψ) x c k q *
          christoffel3 (pullbackEuclidMetric3 Ψ) x q a b =
        ∑ m : Fin 3, (jacobianMat3 Ψ x)⁻¹ c m *
          pderiv3 k (pderiv3 a (pderiv3 b (fun y => Ψ y m))) x := by
    intro k c a b
    have hfn_eq : (fun y => christoffel3 (pullbackEuclidMetric3 Ψ) y c a b) =
        fun y => ∑ m : Fin 3, (jacobianMat3 Ψ y)⁻¹ c m *
          pderiv3 a (pderiv3 b (fun z => Ψ z m)) y := by
      ext y; exact christoffel3_pullbackEuclidMetric3 hΨ2 hJ_symm hJ_pos y c a b
    rw [hfn_eq, pderiv3_sum univ k (fun m _ =>
      (differentiableAt_inv_entry3 (hJ_pos x) hdiff_J c m).fun_mul (hdd_diff m a b))]
    have hprod : ∀ m : Fin 3,
        pderiv3 k (fun y => (jacobianMat3 Ψ y)⁻¹ c m * pderiv3 a (pderiv3 b (fun z => Ψ z m)) y) x =
          pderiv3 k (fun y => (jacobianMat3 Ψ y)⁻¹ c m) x *
            pderiv3 a (pderiv3 b (fun z => Ψ z m)) x +
          (jacobianMat3 Ψ x)⁻¹ c m *
            pderiv3 k (pderiv3 a (pderiv3 b (fun z => Ψ z m))) x := fun m =>
      pderiv3_mul k (differentiableAt_inv_entry3 (hJ_pos x) hdiff_J c m) (hdd_diff m a b)
    simp_rw [hprod, sum_add_distrib, pderiv3_inv_entry3 (hJ_pos x) hdiff_J k c]
    have hJ_deriv : ∀ p q : Fin 3,
        pderiv3 k (fun y => jacobianMat3 Ψ y p q) x =
          pderiv3 k (pderiv3 q (fun z => Ψ z p)) x := fun _ _ => rfl
    simp_rw [hJ_deriv, christoffel3_pullbackEuclidMetric3 hΨ2 hJ_symm hJ_pos x c k,
      christoffel3_pullbackEuclidMetric3 hΨ2 hJ_symm hJ_pos x _ a b]
    have hquad_cancel :
        (∑ m : Fin 3,
          (- ∑ p : Fin 3, ∑ q : Fin 3,
            (jacobianMat3 Ψ x)⁻¹ c p * pderiv3 k (pderiv3 q (fun z => Ψ z p)) x *
              (jacobianMat3 Ψ x)⁻¹ q m) *
          pderiv3 a (pderiv3 b (fun z => Ψ z m)) x) +
        (∑ q : Fin 3,
          (∑ p : Fin 3, (jacobianMat3 Ψ x)⁻¹ c p * pderiv3 k (pderiv3 q (fun z => Ψ z p)) x) *
          (∑ m : Fin 3, (jacobianMat3 Ψ x)⁻¹ q m * pderiv3 a (pderiv3 b (fun z => Ψ z m)) x)) = 0 := by
      simp_rw [neg_mul, sum_neg_distrib, sum_mul, mul_sum]
      have hswap :
          (∑ m : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            (jacobianMat3 Ψ x)⁻¹ c p * pderiv3 k (pderiv3 q (fun z => Ψ z p)) x *
              (jacobianMat3 Ψ x)⁻¹ q m * pderiv3 a (pderiv3 b (fun z => Ψ z m)) x) =
          (∑ q : Fin 3, ∑ p : Fin 3, ∑ m : Fin 3,
            (jacobianMat3 Ψ x)⁻¹ c p * pderiv3 k (pderiv3 q (fun z => Ψ z p)) x *
              ((jacobianMat3 Ψ x)⁻¹ q m * pderiv3 a (pderiv3 b (fun z => Ψ z m)) x)) := by
        simp only [Fin.sum_univ_three]
        ring
      linarith
    linarith
  have hthird_comm : ∀ (m c : Fin 3),
      pderiv3 c (pderiv3 i (pderiv3 j (fun z => Ψ z m))) x =
        pderiv3 j (pderiv3 i (pderiv3 c (fun z => Ψ z m))) x := by
    intro m c
    have h1 := pderiv3_comm c i ((hdp_c2 m j).contDiffAt (x := x))
    have h2 : pderiv3 i (pderiv3 c (pderiv3 j (fun z => Ψ z m))) x =
        pderiv3 i (pderiv3 j (pderiv3 c (fun z => Ψ z m))) x := by
      have hfn : pderiv3 c (pderiv3 j (fun z => Ψ z m)) =
          pderiv3 j (pderiv3 c (fun z => Ψ z m)) := by
        ext y; exact pderiv3_comm c j ((hΨ2 m).contDiffAt (x := y))
      rw [hfn]
    have h3 := pderiv3_comm i j ((hdp_c2 m c).contDiffAt (x := x))
    rw [h1, h2, h3]
  unfold ricci3
  have hrearr :
      (∑ c : Fin 3,
        (pderiv3 c (fun y => christoffel3 (pullbackEuclidMetric3 Ψ) y c i j) x -
         pderiv3 j (fun y => christoffel3 (pullbackEuclidMetric3 Ψ) y c i c) x)) +
      (∑ c : Fin 3, ∑ l : Fin 3,
        (christoffel3 (pullbackEuclidMetric3 Ψ) x c c l *
           christoffel3 (pullbackEuclidMetric3 Ψ) x l i j -
         christoffel3 (pullbackEuclidMetric3 Ψ) x c j l *
           christoffel3 (pullbackEuclidMetric3 Ψ) x l i c)) =
      ∑ c : Fin 3,
        ((pderiv3 c (fun y => christoffel3 (pullbackEuclidMetric3 Ψ) y c i j) x +
          ∑ l : Fin 3, christoffel3 (pullbackEuclidMetric3 Ψ) x c c l *
            christoffel3 (pullbackEuclidMetric3 Ψ) x l i j) -
         (pderiv3 j (fun y => christoffel3 (pullbackEuclidMetric3 Ψ) y c i c) x +
          ∑ l : Fin 3, christoffel3 (pullbackEuclidMetric3 Ψ) x c j l *
            christoffel3 (pullbackEuclidMetric3 Ψ) x l i c)) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [hrearr]
  refine sum_eq_zero fun c _ => ?_
  rw [hchris_deriv c c i j, hchris_deriv j c i c, ← sum_sub_distrib]
  refine sum_eq_zero fun m _ => ?_
  rw [hthird_comm m c]
  ring

/-- Any `C³` Euclidean diffeomorphism pullback metric `g_Ψ` with symmetric positive-definite
Jacobian and `k ≡ 0` solves the exact nonlinear 3D Einstein vacuum constraint equations
globally on `ℝ³`. -/
theorem satisfiesVacuumConstraints3_pullbackEuclidMetric3 {Ψ : Vec3 → Vec3}
    (hΨ : ∀ m : Fin 3, ContDiff ℝ 3 (fun x => Ψ x m))
    (hJ_symm : ∀ x : Vec3, (jacobianMat3 Ψ x).IsSymm)
    (hJ_pos : ∀ x : Vec3, (jacobianMat3 Ψ x).PosDef) :
    SatisfiesVacuumConstraints3 (pullbackEuclidMetric3 Ψ) zeroTensor3 Set.univ where
  riemannian x _ := pullbackEuclidMetric3_posDef (hJ_symm x) (hJ_pos x)
  symExtrinsic x _ := by simp [zeroTensor3, Matrix.IsSymm]
  hamiltonian x _ := by
    have hR : scalarCurvature3 (pullbackEuclidMetric3 Ψ) x = 0 := by
      unfold scalarCurvature3
      simp [ricci3_pullbackEuclidMetric3_eq_zero hΨ hJ_symm hJ_pos]
    have htr : covTrace3 (pullbackEuclidMetric3 Ψ) zeroTensor3 x = 0 := by
      unfold covTrace3 zeroTensor3; simp
    have hnm : covNormSq3 (pullbackEuclidMetric3 Ψ) zeroTensor3 x = 0 := by
      unfold covNormSq3 zeroTensor3; simp
    rw [hR, htr, hnm]; ring
  momentum x _ i := by
    have hdiv : covDiv3 (pullbackEuclidMetric3 Ψ) zeroTensor3 x i = 0 := by
      unfold covDiv3 zeroTensor3; simp [pderiv3_const]
    have htr : covTrace3 (pullbackEuclidMetric3 Ψ) zeroTensor3 = fun _ => 0 := by
      ext y; unfold covTrace3 zeroTensor3; simp
    rw [hdiv, htr, pderiv3_const]; ring

/-! ### 2. `L²` Fourier linearity and pairwise `Ḣ¹–Ḣ²` interpolation in `Ḣ^{3/2}(ℝ³)` -/

lemma l2Fourier3_add_ae {f g : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3)) (hg : MemLp g 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (fun x => f x + g x) ξ = l2Fourier3 f ξ + l2Fourier3 g ξ := by
  have hfg : MemLp (fun x => f x + g x) 2 (volume : Measure Vec3) := hf.add hg
  rw [l2Fourier3_eq_of_memLp hfg, l2Fourier3_eq_of_memLp hf, l2Fourier3_eq_of_memLp hg]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hf
  let hgC : MemLp (fun x : Vec3 => (g x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hg
  let hfgC : MemLp (fun x : Vec3 => ((f x + g x : ℝ) : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hfg
  have htoLp_eq : hfgC.toLp (fun x : Vec3 => ((f x + g x : ℝ) : ℂ)) =
      hfC.toLp (fun x : Vec3 => (f x : ℂ)) + hgC.toLp (fun x : Vec3 => (g x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hfgC.coeFn_toLp,
      Lp.coeFn_add (hfC.toLp (fun x : Vec3 => (f x : ℂ))) (hgC.toLp (fun x : Vec3 => (g x : ℂ))),
      hfC.coeFn_toLp, hgC.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, Complex.ofReal_add]
  have hfour_add :
      (𝓕 (hfgC.toLp (fun x : Vec3 => ((f x + g x : ℝ) : ℂ))) : L2Vec3C) =
        (𝓕 (hfC.toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) +
          (𝓕 (hgC.toLp (fun x : Vec3 => (g x : ℂ))) : L2Vec3C) := by
    rw [htoLp_eq, FourierAdd.fourier_add]
  rw [hfour_add]
  filter_upwards [Lp.coeFn_add
    (𝓕 (hfC.toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C)
    (𝓕 (hgC.toLp (fun x : Vec3 => (g x : ℂ))) : L2Vec3C)] with ξ hξ
  rw [hξ, Pi.add_apply]

lemma l2Fourier3_const_mul_ae (c : ℝ) {f : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (fun x => c * f x) ξ = (c : ℂ) * l2Fourier3 f ξ := by
  have hcf : MemLp (fun x => c * f x) 2 (volume : Measure Vec3) := hf.const_mul c
  rw [l2Fourier3_eq_of_memLp hcf, l2Fourier3_eq_of_memLp hf]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hf
  let hcfC : MemLp (fun x : Vec3 => ((c * f x : ℝ) : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hcf
  have htoLp_eq : hcfC.toLp (fun x : Vec3 => ((c * f x : ℝ) : ℂ)) =
      (c : ℂ) • hfC.toLp (fun x : Vec3 => (f x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hcfC.coeFn_toLp,
      Lp.coeFn_smul (c : ℂ) (hfC.toLp (fun x : Vec3 => (f x : ℂ))),
      hfC.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, Complex.ofReal_mul, smul_eq_mul]
  have hfour_smul :
      (𝓕 (hcfC.toLp (fun x : Vec3 => ((c * f x : ℝ) : ℂ))) : L2Vec3C) =
        (c : ℂ) • (𝓕 (hfC.toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) := by
    rw [htoLp_eq, fourier_smul]
  rw [hfour_smul]
  filter_upwards [Lp.coeFn_smul (c : ℂ)
    (𝓕 (hfC.toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C)] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_eq_mul]

lemma l2Fourier3_sum_ae {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (fun x => ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, l2Fourier3 (f i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : l2Fourier3 (fun _ : Vec3 => (0 : ℝ)) =ᵐ[volume] 0 := by
      have hz : MemLp (fun _ : Vec3 => (0 : ℝ)) 2 (volume : Measure Vec3) := MemLp.zero
      rw [l2Fourier3_eq_of_memLp hz]
      let hzC : MemLp (fun _ : Vec3 => ((0 : ℝ) : ℂ)) 2 (volume : Measure Vec3) :=
        Complex.ofRealCLM.comp_memLp' hz
      have hlp0 : hzC.toLp (fun _ : Vec3 => ((0 : ℝ) : ℂ)) = 0 := by
        apply Lp.ext
        filter_upwards [hzC.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)] with x h1 h2
        rw [h1, h2]; simp
      have hf0 : (𝓕 (0 : L2Vec3C) : L2Vec3C) = 0 := (Lp.fourierTransformₗᵢ Vec3 ℂ).map_zero
      rw [hlp0, hf0]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)
    filter_upwards [h0] with ξ hξ
    simpa using hξ
  | @insert a s ha ih =>
    have hfa : MemLp (f a) 2 (volume : Measure Vec3) := hf a (mem_insert_self a s)
    have hfs : MemLp (fun x => ∑ b ∈ s, f b x) 2 (volume : Measure Vec3) :=
      memLp_finsetSum s fun b hb => hf b (mem_insert_of_mem hb)
    have hrew : (fun x : Vec3 => ∑ b ∈ insert a s, f b x) =
        fun x => f a x + ∑ b ∈ s, f b x := by
      ext x; exact sum_insert ha
    rw [hrew]
    filter_upwards [l2Fourier3_add_ae hfa hfs,
      ih (fun b hb => hf b (mem_insert_of_mem hb))] with ξ hadd hsum
    rw [hadd, hsum, sum_insert ha]

/-- Euclidean Laplacian `Δ f (x) = ∑_k ∂_k ∂_k f(x)` on `ℝ³`. -/
def laplacian3 (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, pderiv3 k (pderiv3 k f) x

lemma fourier_h1_h2_identities {f : Vec3 → ℝ}
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_L2 : MemLp f 2 (volume : Measure Vec3))
    (hdf_L2 : ∀ k : Fin 3, MemLp (pderiv3 k f) 2 (volume : Measure Vec3))
    (hddf_L2 : ∀ k : Fin 3, MemLp (pderiv3 k (pderiv3 k f)) 2 (volume : Measure Vec3)) :
    Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) ∧
    Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2) ∧
    (∫ ξ : Vec3, ‖ξ‖ ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ ^ 2 * ∑ k : Fin 3, ∫ x : Vec3, (pderiv3 k f x) ^ 2 ∧
    (∫ ξ : Vec3, ‖ξ‖ ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ x : Vec3, (laplacian3 f x) ^ 2 := by
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  have hdf_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (pderiv3 k f) := by
    intro k
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp
      (hf_c2.fderiv_right (m := 1) h11)
  have hae1 : ∀ k : Fin 3, ∀ᵐ ξ : Vec3 ∂volume,
      ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 := by
    intro k
    filter_upwards [l2Fourier3_pderiv3_ae k hf_c1 hf_L2 (hdf_L2 k)] with ξ hξ
    rw [hξ, norm_mul, mul_pow]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring_nf
    rw [sq_abs]
    ring
  have hnorm_sq_vec3 : ∀ ξ : Vec3, ∑ k : Fin 3, (ξ k) ^ 2 = ‖ξ‖ ^ 2 := by
    intro ξ
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hae_sum1 : ∀ᵐ ξ : Vec3 ∂volume,
      ‖ξ‖ ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 =
        (2 * Real.pi)⁻¹ ^ 2 * ∑ k : Fin 3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 := by
    filter_upwards [hae1 0, hae1 1, hae1 2] with ξ h0 h1 h2
    have hns := hnorm_sq_vec3 ξ
    simp only [Fin.sum_univ_three] at hns ⊢
    rw [h0, h1, h2]
    have hpi_ne : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
    field_simp [hpi_ne]
    nlinarith [hns]
  have hint_sum1 : Integrable
      (fun ξ : Vec3 => (2 * Real.pi)⁻¹ ^ 2 * ∑ k : Fin 3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2) :=
    (integrable_finsetSum univ fun k _ => integrable_norm_sq_l2Fourier3 (pderiv3 k f)).const_mul _
  have hint_xi2 : Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) :=
    hint_sum1.congr (Filter.EventuallyEq.symm hae_sum1)
  have hval_xi2 : (∫ ξ : Vec3, ‖ξ‖ ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ ^ 2 * ∑ k : Fin 3, ∫ x : Vec3, (pderiv3 k f x) ^ 2 := by
    rw [integral_congr_ae hae_sum1, integral_const_mul,
      integral_finsetSum univ (fun k _ => integrable_norm_sq_l2Fourier3 (pderiv3 k f))]
    congr 1
    exact sum_congr rfl fun k _ => integral_norm_sq_l2Fourier3 (hdf_L2 k)
  -- Now Laplacian identity
  have hlap_L2 : MemLp (laplacian3 f) 2 (volume : Measure Vec3) :=
    memLp_finsetSum univ fun k _ => hddf_L2 k
  have hae2 : ∀ k : Fin 3, ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (pderiv3 k (pderiv3 k f)) ξ =
        (-(2 * Real.pi) ^ 2 * (ξ k) ^ 2 : ℝ) * l2Fourier3 f ξ := by
    intro k
    filter_upwards [l2Fourier3_pderiv3_ae k (hdf_c1 k) (hdf_L2 k) (hddf_L2 k),
      l2Fourier3_pderiv3_ae k hf_c1 hf_L2 (hdf_L2 k)] with ξ h2 h1
    rw [h2, h1]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (2 * ↑Real.pi * Complex.I * ↑(ξ k)) * ((2 * ↑Real.pi * Complex.I * ↑(ξ k)) * l2Fourier3 f ξ)
          = (2 * ↑Real.pi * ↑(ξ k)) ^ 2 * (Complex.I * Complex.I) * l2Fourier3 f ξ := by ring
      _ = (-(2 * ↑Real.pi) ^ 2 * ↑(ξ k) ^ 2) * l2Fourier3 f ξ := by rw [hI2]; ring
  have hae_lap : ∀ᵐ ξ : Vec3 ∂volume,
      ‖ξ‖ ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2 =
        (2 * Real.pi)⁻¹ ^ 4 * ‖l2Fourier3 (laplacian3 f) ξ‖ ^ 2 := by
    have hlap_sum := l2Fourier3_sum_ae univ (f := fun k => pderiv3 k (pderiv3 k f))
      (fun k _ => hddf_L2 k)
    filter_upwards [hlap_sum, hae2 0, hae2 1, hae2 2] with ξ hsum h0 h1 h2
    have hns := hnorm_sq_vec3 ξ
    have hl : l2Fourier3 (laplacian3 f) ξ =
        (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) * l2Fourier3 f ξ := by
      change l2Fourier3 (fun x => ∑ k : Fin 3, pderiv3 k (pderiv3 k f) x) ξ = _
      rw [hsum]
      simp only [Fin.sum_univ_three] at hns ⊢
      rw [h0, h1, h2, ← hns]
      push_cast
      ring
    rw [hl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have habs : |-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2| ^ 2 = (2 * Real.pi) ^ 4 * ‖ξ‖ ^ 4 := by
      rw [sq_abs]; ring
    rw [habs]
    have hpi_ne : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
    field_simp [hpi_ne]
  have hint_lap_rhs : Integrable
      (fun ξ : Vec3 => (2 * Real.pi)⁻¹ ^ 4 * ‖l2Fourier3 (laplacian3 f) ξ‖ ^ 2) :=
    (integrable_norm_sq_l2Fourier3 (laplacian3 f)).const_mul _
  have hint_xi4 : Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2) :=
    hint_lap_rhs.congr (Filter.EventuallyEq.symm hae_lap)
  have hval_xi4 : (∫ ξ : Vec3, ‖ξ‖ ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ ^ 4 * ∫ x : Vec3, (laplacian3 f x) ^ 2 := by
    rw [integral_congr_ae hae_lap, integral_const_mul, integral_norm_sq_l2Fourier3 hlap_L2]
  exact ⟨hint_xi2, hint_xi4, hval_xi2, hval_xi4⟩

lemma h32NormSq3_add_le {f g : Vec3 → ℝ} (hf : MemH32_3 f) (hg : MemH32_3 g) :
    MemH32_3 (fun x => f x + g x) ∧
      h32NormSq3 (fun x => f x + g x) ≤ 2 * h32NormSq3 f + 2 * h32NormSq3 g := by
  have hfg_L2 : MemLp (fun x => f x + g x) 2 (volume : Measure Vec3) := hf.1.add hg.1
  have hae := l2Fourier3_add_ae hf.1 hg.1
  let dom : Vec3 → ℝ := fun ξ =>
    2 * ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) +
    2 * ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 g ξ‖ ^ 2)
  have hdom_int : Integrable dom := (hf.2.const_mul 2).add (hg.2.const_mul 2)
  have hpw : ∀ᵐ ξ : Vec3 ∂volume,
      (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 (fun x => f x + g x) ξ‖ ^ 2 ≤ dom ξ := by
    filter_upwards [hae] with ξ hξ
    dsimp only [dom]
    rw [hξ]
    have htri : ‖l2Fourier3 f ξ + l2Fourier3 g ξ‖ ≤ ‖l2Fourier3 f ξ‖ + ‖l2Fourier3 g ξ‖ :=
      norm_add_le _ _
    have hsq : ‖l2Fourier3 f ξ + l2Fourier3 g ξ‖ ^ 2 ≤
        2 * ‖l2Fourier3 f ξ‖ ^ 2 + 2 * ‖l2Fourier3 g ξ‖ ^ 2 := by
      have h1 : ‖l2Fourier3 f ξ + l2Fourier3 g ξ‖ ^ 2 ≤
          (‖l2Fourier3 f ξ‖ + ‖l2Fourier3 g ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖l2Fourier3 f ξ‖ - ‖l2Fourier3 g ξ‖)]
    have hw_pos : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hmeas : AEStronglyMeasurable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) *
        ‖l2Fourier3 (fun x => f x + g x) ξ‖ ^ 2) volume := by
    have hcont : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ)) := by fun_prop
    exact hcont.aestronglyMeasurable.mul
      (integrable_norm_sq_l2Fourier3 (fun x => f x + g x)).aestronglyMeasurable
  have hint : Integrable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) *
        ‖l2Fourier3 (fun x => f x + g x) ξ‖ ^ 2) := by
    refine hdom_int.mono hmeas ?_
    filter_upwards [hpw] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hξ
  refine ⟨⟨hfg_L2, hint⟩, ?_⟩
  unfold h32NormSq3
  calc
    (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) *
        ‖l2Fourier3 (fun x => f x + g x) ξ‖ ^ 2)
        ≤ ∫ ξ : Vec3, dom ξ := integral_mono_ae hint hdom_int hpw
    _ = 2 * (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) +
          2 * (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 g ξ‖ ^ 2) := by
      dsimp only [dom]
      rw [integral_add (hf.2.const_mul 2) (hg.2.const_mul 2),
        integral_const_mul, integral_const_mul]

lemma h32NormSq3_const_mul (c : ℝ) {f : Vec3 → ℝ} (hf : MemH32_3 f) :
    MemH32_3 (fun x => c * f x) ∧
      h32NormSq3 (fun x => c * f x) = c ^ 2 * h32NormSq3 f := by
  have hcf_L2 : MemLp (fun x => c * f x) 2 (volume : Measure Vec3) := hf.1.const_mul c
  have hae : ∀ᵐ ξ : Vec3 ∂volume,
      (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 (fun x => c * f x) ξ‖ ^ 2 =
        c ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) := by
    filter_upwards [l2Fourier3_const_mul_ae c hf.1] with ξ hξ
    rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hint : Integrable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) *
        ‖l2Fourier3 (fun x => c * f x) ξ‖ ^ 2) :=
    (hf.2.const_mul (c ^ 2)).congr (Filter.EventuallyEq.symm hae)
  refine ⟨⟨hcf_L2, hint⟩, ?_⟩
  unfold h32NormSq3
  rw [integral_congr_ae hae, integral_const_mul]

/-- Bundle of `C² ∩ H²(ℝ³)` regularity for a base profile `P : ℝ³ → ℝ`. -/
structure SmoothH2Profile3 (P : Vec3 → ℝ) : Prop where
  contDiff2 : ContDiff ℝ 2 P
  memLp2 : MemLp P 2 (volume : Measure Vec3)
  pderiv_memLp2 : ∀ k : Fin 3, MemLp (pderiv3 k P) 2 (volume : Measure Vec3)
  pderiv2_memLp2 : ∀ k : Fin 3, MemLp (pderiv3 k (pderiv3 k P)) 2 (volume : Measure Vec3)

/-- Combined `L² + Ḣ¹ + Ḣ²` energy of a base profile `P : ℝ³ → ℝ`. -/
def profileEnergy3 (P : Vec3 → ℝ) : ℝ :=
  (∫ y : Vec3, (P y) ^ 2) +
  (2 * Real.pi)⁻¹ ^ 2 * (∑ k : Fin 3, ∫ y : Vec3, (pderiv3 k P y) ^ 2) +
  (2 * Real.pi)⁻¹ ^ 4 * (∫ y : Vec3, (laplacian3 P y) ^ 2)

lemma profileEnergy3_nonneg (P : Vec3 → ℝ) : 0 ≤ profileEnergy3 P := by
  unfold profileEnergy3
  have h1 : 0 ≤ ∫ y : Vec3, (P y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k : Fin 3, ∫ y : Vec3, (pderiv3 k P y) ^ 2 :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ ∫ y : Vec3, (laplacian3 P y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  positivity

lemma pderiv3_comp_smul (k : Fin 3) {P : Vec3 → ℝ} (hP : Differentiable ℝ P)
    (α : ℝ) (x : Vec3) :
    pderiv3 k (fun z => P (α • z)) x = α * pderiv3 k P (α • x) := by
  let L : Vec3 →L[ℝ] Vec3 := α • ContinuousLinearMap.id ℝ Vec3
  change fderiv ℝ (P ∘ L) x (basisVec3 k) = _
  rw [((hP (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  simp [L, pderiv3, smul_eq_mul]

lemma rescaled_profile_h2_bounds {P : Vec3 → ℝ} (hP : SmoothH2Profile3 P)
    {α : ℝ} (hα : 1 ≤ α) :
    let Pα : Vec3 → ℝ := fun x => P (α • x)
    SmoothH2Profile3 Pα ∧
    (∫ x : Vec3, (Pα x) ^ 2) ≤ (α ^ 2)⁻¹ * profileEnergy3 P ∧
    Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 2 * ‖l2Fourier3 Pα ξ‖ ^ 2) ∧
    Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 4 * ‖l2Fourier3 Pα ξ‖ ^ 2) ∧
    (∫ ξ : Vec3, ‖ξ‖ ^ 2 * ‖l2Fourier3 Pα ξ‖ ^ 2) ≤ α⁻¹ * profileEnergy3 P ∧
    (∫ ξ : Vec3, ‖ξ‖ ^ 4 * ‖l2Fourier3 Pα ξ‖ ^ 2) ≤ α * profileEnergy3 P := by
  intro Pα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hfinrank : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  have hPα_c2 : ContDiff ℝ 2 Pα :=
    hP.contDiff2.comp (α • ContinuousLinearMap.id ℝ Vec3).contDiff
  have hP_diff : Differentiable ℝ P := (hP.contDiff2.of_le one_le_two).differentiable one_ne_zero
  have hdP_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (pderiv3 k P) := by
    intro k
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp
      (hP.contDiff2.fderiv_right (m := 1) h11)
  have hdp1 : ∀ k : Fin 3, pderiv3 k Pα = fun x => α * pderiv3 k P (α • x) := by
    intro k; ext x; exact pderiv3_comp_smul k hP_diff α x
  have hdp2 : ∀ k : Fin 3,
      pderiv3 k (pderiv3 k Pα) = fun x => α ^ 2 * pderiv3 k (pderiv3 k P) (α • x) := by
    intro k; ext x
    rw [hdp1 k]
    have hdiff_k : Differentiable ℝ (pderiv3 k P) := (hdP_c1 k).differentiable one_ne_zero
    have hmul : pderiv3 k (fun z => α * pderiv3 k P (α • z)) x =
        α * pderiv3 k (fun z => pderiv3 k P (α • z)) x := by
      have := pderiv3_mul k (differentiableAt_const α)
        ((hdiff_k.comp ((α • ContinuousLinearMap.id ℝ Vec3).differentiable)) x)
      simpa [pderiv3_const, Function.comp_def] using this
    rw [hmul, pderiv3_comp_smul k hdiff_k α x]
    ring
  have hcomp_memLp2 : ∀ {g : Vec3 → ℝ},
      Continuous g → MemLp g 2 (volume : Measure Vec3) →
      MemLp (fun x : Vec3 => g (α • x)) 2 (volume : Measure Vec3) := by
    intro g hg_cont hg_L2
    have hmeas : AEStronglyMeasurable (fun x : Vec3 => g (α • x)) volume :=
      (hg_cont.comp (α • ContinuousLinearMap.id ℝ Vec3).continuous).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    simpa [Real.norm_eq_abs, sq_abs] using
      (integrable_norm_sq_of_memLp2_real hg_L2).comp_smul hα_ne
  have hP_cont : Continuous P := hP.contDiff2.continuous
  have hdP_cont : ∀ k : Fin 3, Continuous (pderiv3 k P) := fun k => (hdP_c1 k).continuous
  have hddP_cont : ∀ k : Fin 3, Continuous (pderiv3 k (pderiv3 k P)) := by
    intro k
    have : Continuous (fderiv ℝ (pderiv3 k P)) := (hdP_c1 k).continuous_fderiv one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp this
  have hPα_L2 : MemLp Pα 2 (volume : Measure Vec3) := hcomp_memLp2 hP_cont hP.memLp2
  have hdPα_L2 : ∀ k : Fin 3, MemLp (pderiv3 k Pα) 2 (volume : Measure Vec3) := by
    intro k
    rw [hdp1 k]
    exact (hcomp_memLp2 (hdP_cont k) (hP.pderiv_memLp2 k)).const_mul α
  have hddPα_L2 : ∀ k : Fin 3, MemLp (pderiv3 k (pderiv3 k Pα)) 2 (volume : Measure Vec3) := by
    intro k
    rw [hdp2 k]
    exact (hcomp_memLp2 (hddP_cont k) (hP.pderiv2_memLp2 k)).const_mul (α ^ 2)
  have hprof : SmoothH2Profile3 Pα := ⟨hPα_c2, hPα_L2, hdPα_L2, hddPα_L2⟩
  obtain ⟨hint2, hint4, hval2, hval4⟩ :=
    fourier_h1_h2_identities hPα_c2 hPα_L2 hdPα_L2 hddPα_L2
  have hscale_sq : ∀ (g : Vec3 → ℝ),
      ∫ x : Vec3, (g (α • x)) ^ 2 = (α ^ 3)⁻¹ * ∫ y : Vec3, (g y) ^ 2 := by
    intro g
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Vec3)
      (fun y : Vec3 => (g y) ^ 2) α (hR := le_of_lt hα_pos)
    simpa [hfinrank, smul_eq_mul] using h
  have h1_nonneg : 0 ≤ ∫ y : Vec3, (P y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2_nonneg : 0 ≤ (2 * Real.pi)⁻¹ ^ 2 * ∑ k : Fin 3, ∫ y : Vec3, (pderiv3 k P y) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have h3_nonneg : 0 ≤ (2 * Real.pi)⁻¹ ^ 4 * ∫ y : Vec3, (laplacian3 P y) ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hl2_le : ∫ x : Vec3, (Pα x) ^ 2 ≤ (α ^ 2)⁻¹ * profileEnergy3 P := by
    dsimp only [Pα]
    rw [hscale_sq P]
    have hinv_le : (α ^ 3)⁻¹ ≤ (α ^ 2)⁻¹ := by
      refine inv_anti₀ (pow_pos hα_pos 2) ?_
      nlinarith
    calc
      (α ^ 3)⁻¹ * ∫ y : Vec3, (P y) ^ 2 ≤ (α ^ 2)⁻¹ * ∫ y : Vec3, (P y) ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le h1_nonneg
      _ ≤ (α ^ 2)⁻¹ * profileEnergy3 P := by
        unfold profileEnergy3
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hxi2_le : (∫ ξ : Vec3, ‖ξ‖ ^ 2 * ‖l2Fourier3 Pα ξ‖ ^ 2) ≤ α⁻¹ * profileEnergy3 P := by
    rw [hval2]
    have hsum_eq : (∑ k : Fin 3, ∫ x : Vec3, (pderiv3 k Pα x) ^ 2) =
        α⁻¹ * ∑ k : Fin 3, ∫ y : Vec3, (pderiv3 k P y) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hdp1 k]
      have hrew : (fun x : Vec3 => (α * pderiv3 k P (α • x)) ^ 2) =
          fun x => α ^ 2 * (pderiv3 k P (α • x)) ^ 2 := by ext x; ring
      rw [hrew, integral_const_mul, hscale_sq (pderiv3 k P)]
      field_simp [hα_ne]
    rw [hsum_eq]
    calc
      (2 * Real.pi)⁻¹ ^ 2 * (α⁻¹ * ∑ k : Fin 3, ∫ y : Vec3, (pderiv3 k P y) ^ 2)
          = α⁻¹ * ((2 * Real.pi)⁻¹ ^ 2 * ∑ k : Fin 3, ∫ y : Vec3, (pderiv3 k P y) ^ 2) := by ring
      _ ≤ α⁻¹ * profileEnergy3 P := by
          unfold profileEnergy3
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hxi4_le : (∫ ξ : Vec3, ‖ξ‖ ^ 4 * ‖l2Fourier3 Pα ξ‖ ^ 2) ≤ α * profileEnergy3 P := by
    rw [hval4]
    have hlap_eq : laplacian3 Pα = fun x => α ^ 2 * laplacian3 P (α • x) := by
      ext x
      unfold laplacian3
      simp_rw [hdp2, mul_sum]
    rw [hlap_eq]
    have hrew : (fun x : Vec3 => (α ^ 2 * laplacian3 P (α • x)) ^ 2) =
        fun x => α ^ 4 * (laplacian3 P (α • x)) ^ 2 := by ext x; ring
    rw [hrew, integral_const_mul, hscale_sq (laplacian3 P)]
    have halg : (2 * Real.pi)⁻¹ ^ 4 * (α ^ 4 * ((α ^ 3)⁻¹ * ∫ y : Vec3, (laplacian3 P y) ^ 2)) =
        α * ((2 * Real.pi)⁻¹ ^ 4 * ∫ y : Vec3, (laplacian3 P y) ^ 2) := by
      field_simp [hα_ne]
    rw [halg]
    unfold profileEnergy3
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨hprof, hl2_le, hint2, hint4, hxi2_le, hxi4_le⟩

/-- Master `H^{3/2}(ℝ³)` bound for a weighted sum `∑_{i ∈ s} w_i P(α_i • x)` of rescalings
of a single smooth `H²(ℝ³)` profile `P` with `α_i ≥ 1` and `|w_i| ≤ 1`. -/
lemma h32NormSq3_weighted_scale_sum_le {ι : Type*} (s : Finset ι)
    {P : Vec3 → ℝ} (hP : SmoothH2Profile3 P)
    (w : ι → ℝ) (α : ι → ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ 1)
    (hα : ∀ i ∈ s, 1 ≤ α i) :
    let F : Vec3 → ℝ := fun x => ∑ i ∈ s, w i * P (α i • x)
    MemH32_3 F ∧
      h32NormSq3 F ≤
        2 * profileEnergy3 P *
          ((∑ i ∈ s, ∑ j ∈ s, (α i)⁻¹ * (α j)⁻¹) +
           (∑ i ∈ s, ∑ j ∈ s, min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)))) := by
  classical
  intro F
  let fi : ι → Vec3 → ℝ := fun i x => w i * P (α i • x)
  have hfi_L2 : ∀ i ∈ s, MemLp (fi i) 2 (volume : Measure Vec3) := by
    intro i hi
    exact (rescaled_profile_h2_bounds hP (hα i hi)).1.memLp2.const_mul (w i)
  have hF_L2 : MemLp F 2 (volume : Measure Vec3) := memLp_finsetSum s hfi_L2
  -- Pairwise L2 bound on ∫ (F x)^2
  have hl2_pair : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x : Vec3 => fi i x * fi j x) ∧
        ∫ x : Vec3, fi i x * fi j x ≤ profileEnergy3 P * ((α i)⁻¹ * (α j)⁻¹) := by
    intro i hi j hj
    have hint : Integrable (fun x : Vec3 => fi i x * fi j x) :=
      (hfi_L2 i hi).integrable_mul (hfi_L2 j hj)
    refine ⟨hint, ?_⟩
    have hαi_pos : 0 < α i := lt_of_lt_of_le zero_lt_one (hα i hi)
    have hαj_pos : 0 < α j := lt_of_lt_of_le zero_lt_one (hα j hj)
    let γ : ℝ := α i / α j
    have hγ_pos : 0 < γ := div_pos hαi_pos hαj_pos
    have hPi_L2 := (rescaled_profile_h2_bounds hP (hα i hi)).1.memLp2
    have hPj_L2 := (rescaled_profile_h2_bounds hP (hα j hj)).1.memLp2
    let dom : Vec3 → ℝ := fun x =>
      (2 * γ)⁻¹ * (P (α j • x)) ^ 2 + (γ / 2) * (P (α i • x)) ^ 2
    have hdom_int : Integrable dom :=
      ((integrable_norm_sq_of_memLp2_real hPj_L2).const_mul _).add
        ((integrable_norm_sq_of_memLp2_real hPi_L2).const_mul _)
    have hpw : ∀ x : Vec3, fi i x * fi j x ≤ dom x := by
      intro x
      dsimp only [fi, dom]
      have hwi : |w i| ≤ 1 := hw i hi
      have hwj : |w j| ≤ 1 := hw j hj
      have habs_w : |w i * w j| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (w i), abs_nonneg (w j)]
      have h1 : w i * P (α i • x) * (w j * P (α j • x)) ≤
          |P (α i • x)| * |P (α j • x)| := by
        calc
          w i * P (α i • x) * (w j * P (α j • x))
              ≤ |w i * P (α i • x) * (w j * P (α j • x))| := le_abs_self _
          _ = |w i * w j| * (|P (α i • x)| * |P (α j • x)|) := by
              rw [show w i * P (α i • x) * (w j * P (α j • x)) =
                (w i * w j) * (P (α i • x) * P (α j • x)) by ring,
                abs_mul (w i * w j), abs_mul (P (α i • x))]
          _ ≤ 1 * (|P (α i • x)| * |P (α j • x)|) :=
              mul_le_mul_of_nonneg_right habs_w (by positivity)
          _ = |P (α i • x)| * |P (α j • x)| := one_mul _
      have hsq : 0 ≤ (|P (α j • x)| - γ * |P (α i • x)|) ^ 2 := sq_nonneg _
      have hamgm : 2 * γ * (|P (α i • x)| * |P (α j • x)|) ≤
          (P (α j • x)) ^ 2 + γ ^ 2 * (P (α i • x)) ^ 2 := by
        have hsq_i : |P (α i • x)| ^ 2 = (P (α i • x)) ^ 2 := sq_abs _
        have hsq_j : |P (α j • x)| ^ 2 = (P (α j • x)) ^ 2 := sq_abs _
        nlinarith
      have h2γ_pos : 0 < 2 * γ := by positivity
      have h2 : |P (α i • x)| * |P (α j • x)| ≤
          (2 * γ)⁻¹ * (P (α j • x)) ^ 2 + (γ / 2) * (P (α i • x)) ^ 2 := by
        rw [← mul_le_mul_iff_right₀ h2γ_pos]
        calc
          (2 * γ) * (|P (α i • x)| * |P (α j • x)|)
              ≤ (P (α j • x)) ^ 2 + γ ^ 2 * (P (α i • x)) ^ 2 := hamgm
          _ = (2 * γ) * ((2 * γ)⁻¹ * (P (α j • x)) ^ 2 + (γ / 2) * (P (α i • x)) ^ 2) := by
              field_simp [ne_of_gt hγ_pos]
      exact h1.trans h2
    calc
      ∫ x : Vec3, fi i x * fi j x ≤ ∫ x : Vec3, dom x := integral_mono hint hdom_int hpw
      _ = (2 * γ)⁻¹ * (∫ x : Vec3, (P (α j • x)) ^ 2) +
            (γ / 2) * (∫ x : Vec3, (P (α i • x)) ^ 2) := by
          dsimp only [dom]
          rw [integral_add ((integrable_norm_sq_of_memLp2_real hPj_L2).const_mul _)
            ((integrable_norm_sq_of_memLp2_real hPi_L2).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (2 * γ)⁻¹ * ((α j ^ 2)⁻¹ * profileEnergy3 P) +
            (γ / 2) * ((α i ^ 2)⁻¹ * profileEnergy3 P) := by
          gcongr
          · exact (rescaled_profile_h2_bounds hP (hα j hj)).2.1
          · exact (rescaled_profile_h2_bounds hP (hα i hi)).2.1
      _ = profileEnergy3 P * ((α i)⁻¹ * (α j)⁻¹) := by
          dsimp only [γ]
          have hαi_ne : α i ≠ 0 := ne_of_gt hαi_pos
          have hαj_ne : α j ≠ 0 := ne_of_gt hαj_pos
          field_simp [hαi_ne, hαj_ne]
          ring
  have hF_l2_le : ∫ x : Vec3, (F x) ^ 2 ≤
      profileEnergy3 P * ∑ i ∈ s, ∑ j ∈ s, (α i)⁻¹ * (α j)⁻¹ := by
    have hexpand : (fun x : Vec3 => (F x) ^ 2) =
        fun x => ∑ i ∈ s, ∑ j ∈ s, fi i x * fi j x := by
      ext x
      dsimp only [F, fi]
      rw [sq, sum_mul]
      exact sum_congr rfl fun i _ => mul_sum s _ _
    rw [hexpand, integral_finsetSum s (fun i hi =>
      integrable_finsetSum s fun j hj => (hl2_pair i hi j hj).1)]
    calc
      (∑ i ∈ s, ∫ x : Vec3, ∑ j ∈ s, fi i x * fi j x)
          = ∑ i ∈ s, ∑ j ∈ s, ∫ x : Vec3, fi i x * fi j x :=
            sum_congr rfl fun i hi =>
              integral_finsetSum s fun j hj => (hl2_pair i hi j hj).1
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, profileEnergy3 P * ((α i)⁻¹ * (α j)⁻¹) :=
            sum_le_sum fun i hi => sum_le_sum fun j hj => (hl2_pair i hi j hj).2
      _ = profileEnergy3 P * ∑ i ∈ s, ∑ j ∈ s, (α i)⁻¹ * (α j)⁻¹ := by
            simp_rw [← mul_sum]
  -- Pairwise Ḣ^{3/2} bound via Ḣ^1–Ḣ^2 AM-GM
  have hpair_h32_ord : ∀ {i j : ι}, i ∈ s → j ∈ s → α i ≤ α j →
      ∃ dom : Vec3 → ℝ, Integrable dom ∧
        (∀ ξ : Vec3,
          ‖ξ‖ ^ 3 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ *
            ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ ≤ dom ξ) ∧
        ∫ ξ : Vec3, dom ξ ≤ profileEnergy3 P * Real.sqrt (α i / α j) := by
    intro i j hi hj hle
    obtain ⟨_, _, hi_int2, hi_int4, _, hi_le4⟩ := rescaled_profile_h2_bounds hP (hα i hi)
    obtain ⟨_, _, hj_int2, _, hj_le2, _⟩ := rescaled_profile_h2_bounds hP (hα j hj)
    have hαi_pos : 0 < α i := lt_of_lt_of_le zero_lt_one (hα i hi)
    have hαj_pos : 0 < α j := lt_of_lt_of_le zero_lt_one (hα j hj)
    let γ : ℝ := Real.sqrt (α i * α j)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (mul_pos hαi_pos hαj_pos)
    let dom : Vec3 → ℝ := fun ξ =>
      (2 * γ)⁻¹ * (‖ξ‖ ^ 4 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ ^ 2) +
        (γ / 2) * (‖ξ‖ ^ 2 * ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ ^ 2)
    have hdom_int : Integrable dom := (hi_int4.const_mul _).add (hj_int2.const_mul _)
    refine ⟨dom, hdom_int, fun ξ => ?_, ?_⟩
    · dsimp only [dom]
      let u : ℝ := ‖ξ‖ ^ 2 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖
      let v : ℝ := ‖ξ‖ * ‖l2Fourier3 (fun x => P (α j • x)) ξ‖
      have hprod : ‖ξ‖ ^ 3 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ *
          ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ = u * v := by
        dsimp only [u, v]; ring
      rw [hprod]
      have hamgm : 2 * γ * (u * v) ≤ u ^ 2 + γ ^ 2 * v ^ 2 := by
        nlinarith [sq_nonneg (u - γ * v)]
      have h2γ_pos : 0 < 2 * γ := by positivity
      rw [← mul_le_mul_iff_right₀ h2γ_pos]
      calc
        (2 * γ) * (u * v) ≤ u ^ 2 + γ ^ 2 * v ^ 2 := hamgm
        _ = (2 * γ) *
            ((2 * γ)⁻¹ * (‖ξ‖ ^ 4 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ ^ 2) +
             (γ / 2) * (‖ξ‖ ^ 2 * ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ ^ 2)) := by
          dsimp only [u, v]
          have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
          field_simp [hγ_ne]
    · dsimp only [dom]
      rw [integral_add (hi_int4.const_mul _) (hj_int2.const_mul _),
        integral_const_mul, integral_const_mul]
      calc
        (2 * γ)⁻¹ * (∫ ξ : Vec3, ‖ξ‖ ^ 4 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ ^ 2) +
            (γ / 2) * (∫ ξ : Vec3, ‖ξ‖ ^ 2 * ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ ^ 2)
            ≤ (2 * γ)⁻¹ * (α i * profileEnergy3 P) +
                (γ / 2) * ((α j)⁻¹ * profileEnergy3 P) := by
              gcongr
        _ = profileEnergy3 P * Real.sqrt (α i / α j) := by
              dsimp only [γ]
              rw [Real.sqrt_mul (le_of_lt hαi_pos), Real.sqrt_div (le_of_lt hαi_pos)]
              have hsi_ne : Real.sqrt (α i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαi_pos)
              have hsj_ne : Real.sqrt (α j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαj_pos)
              have hsi_sq : Real.sqrt (α i) ^ 2 = α i := Real.sq_sqrt (le_of_lt hαi_pos)
              have hsj_sq : Real.sqrt (α j) ^ 2 = α j := Real.sq_sqrt (le_of_lt hαj_pos)
              field_simp [hsi_ne, hsj_ne, ne_of_gt hαj_pos]
              rw [hsi_sq, hsj_sq]
              ring
  have hpair_h32 : ∀ i ∈ s, ∀ j ∈ s,
      ∃ dom : Vec3 → ℝ, Integrable dom ∧
        (∀ ξ : Vec3,
          ‖ξ‖ ^ 3 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ *
            ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ ≤ dom ξ) ∧
        ∫ ξ : Vec3, dom ξ ≤
          profileEnergy3 P * min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)) := by
    intro i hi j hj
    have hαi_pos : 0 < α i := lt_of_lt_of_le zero_lt_one (hα i hi)
    have hαj_pos : 0 < α j := lt_of_lt_of_le zero_lt_one (hα j hj)
    rcases le_total (α i) (α j) with hle | hge
    · obtain ⟨dom, hdom_int, hpw, hint_le⟩ := hpair_h32_ord hi hj hle
      have hmin_eq : min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)) =
          Real.sqrt (α i / α j) := by
        refine min_eq_left (Real.sqrt_le_sqrt ?_)
        have h1 : α i / α j ≤ 1 := (div_le_one hαj_pos).mpr hle
        have h2 : 1 ≤ α j / α i := (one_le_div hαi_pos).mpr hle
        linarith
      rw [hmin_eq]
      exact ⟨dom, hdom_int, hpw, hint_le⟩
    · obtain ⟨dom, hdom_int, hpw, hint_le⟩ := hpair_h32_ord hj hi hge
      have hmin_eq : min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)) =
          Real.sqrt (α j / α i) := by
        refine min_eq_right (Real.sqrt_le_sqrt ?_)
        have h1 : α j / α i ≤ 1 := (div_le_one hαi_pos).mpr hge
        have h2 : 1 ≤ α i / α j := (one_le_div hαj_pos).mpr hge
        linarith
      rw [hmin_eq]
      refine ⟨dom, hdom_int, fun ξ => ?_, hint_le⟩
      have hcomm : ‖ξ‖ ^ 3 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ *
            ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ =
          ‖ξ‖ ^ 3 * ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ *
            ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ := by ring
      rw [hcomm]
      exact hpw ξ
  choose domFn hdom_int hdom_pw hdom_le using hpair_h32
  let totalDom : Vec3 → ℝ := fun ξ => ∑ i ∈ s, ∑ j ∈ s,
    if hi : i ∈ s then if hj : j ∈ s then domFn i hi j hj ξ else 0 else 0
  have htotalDom_int : Integrable totalDom := by
    refine integrable_finsetSum s fun i hi => integrable_finsetSum s fun j hj => ?_
    simp only [hi, hj, ↓reduceDIte]
    exact hdom_int i hi j hj
  have hae_sum_F : ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 F ξ = ∑ i ∈ s, (w i : ℂ) * l2Fourier3 (fun x => P (α i • x)) ξ := by
    have h1 := l2Fourier3_sum_ae s hfi_L2
    have h2 : ∀ᵐ ξ : Vec3 ∂volume, ∀ i ∈ s,
        l2Fourier3 (fi i) ξ = (w i : ℂ) * l2Fourier3 (fun x => P (α i • x)) ξ := by
      rw [eventually_all_finset]
      intro i hi
      exact l2Fourier3_const_mul_ae (w i) (rescaled_profile_h2_bounds hP (hα i hi)).1.memLp2
    filter_upwards [h1, h2] with ξ hs_eq hmul_eq
    rw [hs_eq]
    exact sum_congr rfl fun i hi => hmul_eq i hi
  have hpw_F_h32 : ∀ᵐ ξ : Vec3 ∂volume,
      ‖ξ‖ ^ 3 * ‖l2Fourier3 F ξ‖ ^ 2 ≤ totalDom ξ := by
    filter_upwards [hae_sum_F] with ξ hξ
    rw [hξ]
    have hnorm_sum : ‖∑ i ∈ s, (w i : ℂ) * l2Fourier3 (fun x => P (α i • x)) ξ‖ ≤
        ∑ i ∈ s, ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ := by
      refine (norm_sum_le s _).trans (sum_le_sum fun i hi => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |w i| * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖
            ≤ 1 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ :=
              mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)
        _ = ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ := one_mul _
    have hsq_le : ‖∑ i ∈ s, (w i : ℂ) * l2Fourier3 (fun x => P (α i • x)) ξ‖ ^ 2 ≤
        (∑ i ∈ s, ‖l2Fourier3 (fun x => P (α i • x)) ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    calc
      ‖ξ‖ ^ 3 * ‖∑ i ∈ s, (w i : ℂ) * l2Fourier3 (fun x => P (α i • x)) ξ‖ ^ 2
          ≤ ‖ξ‖ ^ 3 * (∑ i ∈ s, ‖l2Fourier3 (fun x => P (α i • x)) ξ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = ∑ i ∈ s, ∑ j ∈ s,
            ‖ξ‖ ^ 3 * ‖l2Fourier3 (fun x => P (α i • x)) ξ‖ *
              ‖l2Fourier3 (fun x => P (α j • x)) ξ‖ := by
            rw [sq, sum_mul, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun j _ => by ring
      _ ≤ totalDom ξ := by
            dsimp only [totalDom]
            refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
            simp only [hi, hj, ↓reduceDIte]
            exact hdom_pw i hi j hj ξ
  have hmeas_F_h32 : AEStronglyMeasurable
      (fun ξ : Vec3 => ‖ξ‖ ^ 3 * ‖l2Fourier3 F ξ‖ ^ 2) volume :=
    (continuous_norm.pow 3).aestronglyMeasurable.mul
      (integrable_norm_sq_l2Fourier3 F).aestronglyMeasurable
  have hint_F_h32 : Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 3 * ‖l2Fourier3 F ξ‖ ^ 2) := by
    refine htotalDom_int.mono hmeas_F_h32 ?_
    filter_upwards [hpw_F_h32] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (let h := hdom_pw; ?_)]
    · exact hξ
    · refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
      simp only [hi, hj, ↓reduceDIte]
      exact le_trans (by positivity) (hdom_pw i hi j hj ξ)
  have hdot_le : dotH32SeminormSq3 F ≤
      profileEnergy3 P *
        ∑ i ∈ s, ∑ j ∈ s, min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)) := by
    unfold dotH32SeminormSq3
    calc
      (∫ ξ : Vec3, ‖ξ‖ ^ 3 * ‖l2Fourier3 F ξ‖ ^ 2)
          ≤ ∫ ξ : Vec3, totalDom ξ := integral_mono_ae hint_F_h32 htotalDom_int hpw_F_h32
      _ = ∑ i ∈ s, ∑ j ∈ s, ∫ ξ : Vec3,
            (if hi : i ∈ s then if hj : j ∈ s then domFn i hi j hj ξ else 0 else 0) := by
          dsimp only [totalDom]
          rw [integral_finsetSum s (fun i hi =>
            integrable_finsetSum s fun j hj => by
              simp only [hi, hj, ↓reduceDIte]; exact hdom_int i hi j hj)]
          refine sum_congr rfl fun i hi => ?_
          rw [integral_finsetSum s fun j hj => by
            simp only [hi, hj, ↓reduceDIte]; exact hdom_int i hi j hj]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
            profileEnergy3 P * min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)) := by
          refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
          simp only [hi, hj, ↓reduceDIte]
          exact hdom_le i hi j hj
      _ = profileEnergy3 P *
            ∑ i ∈ s, ∑ j ∈ s, min (Real.sqrt (α i / α j)) (Real.sqrt (α j / α i)) := by
          simp_rw [← mul_sum]
  obtain ⟨hmem_H32, hh32_le⟩ := memH32_3_of_memDotH32_3 ⟨hF_L2, hint_F_h32⟩
  refine ⟨hmem_H32, ?_⟩
  linarith

/-! ### 3. Gaussian base profiles and dyadic multi-scale sum bounds -/

/-- Squared Euclidean norm `∑_{p=0}^2 (y_p)²` on `ℝ³`. -/
def gaussSq3 (y : Vec3) : ℝ :=
  ∑ p : Fin 3, (y p) ^ 2

lemma gaussSq3_eq_norm_sq (y : Vec3) : gaussSq3 y = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [gaussSq3, Real.norm_eq_abs, sq_abs]

lemma gaussSq3_nonneg (y : Vec3) : 0 ≤ gaussSq3 y :=
  sum_nonneg fun p _ => sq_nonneg (y p)

lemma sq_le_gaussSq3 (y : Vec3) (p : Fin 3) : (y p) ^ 2 ≤ gaussSq3 y :=
  single_le_sum (fun q _ => sq_nonneg (y q)) (mem_univ p)

lemma abs_le_one_add_gaussSq3 (y : Vec3) (p : Fin 3) : |y p| ≤ 1 + gaussSq3 y := by
  nlinarith [sq_nonneg (|y p| - 1), sq_abs (y p), sq_le_gaussSq3 y p]

lemma abs_mul_le_gaussSq3 (y : Vec3) (p q : Fin 3) : |y p * y q| ≤ gaussSq3 y := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|y p| - |y q|), sq_abs (y p), sq_abs (y q),
    sq_le_gaussSq3 y p, sq_le_gaussSq3 y q]

lemma contDiff_gaussSq3 {n : ℕ∞ω} : ContDiff ℝ n gaussSq3 :=
  ContDiff.sum fun p _ => (contDiff_coord3 p).pow 2

lemma differentiableAt_gaussSq3 (y : Vec3) : DifferentiableAt ℝ gaussSq3 y :=
  (contDiff_gaussSq3 (n := 1)).differentiable one_ne_zero y

lemma pderiv3_gaussSq3 (k : Fin 3) (y : Vec3) : pderiv3 k gaussSq3 y = 2 * y k := by
  have hrew : gaussSq3 = fun z : Vec3 => (z 0) ^ 2 + ((z 1) ^ 2 + (z 2) ^ 2) := by
    ext z; simp [gaussSq3, Fin.sum_univ_three, add_assoc]
  have hd0 : DifferentiableAt ℝ (fun z : Vec3 => (z 0) ^ 2) y := (differentiableAt_coord3 0 y).pow 2
  have hd1 : DifferentiableAt ℝ (fun z : Vec3 => (z 1) ^ 2) y := (differentiableAt_coord3 1 y).pow 2
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 => (z 2) ^ 2) y := (differentiableAt_coord3 2 y).pow 2
  have hd12 : DifferentiableAt ℝ (fun z : Vec3 => (z 1) ^ 2 + (z 2) ^ 2) y := hd1.add hd2
  rw [hrew,
    pderiv3_add k (f := fun z : Vec3 => (z 0) ^ 2)
      (g := fun z : Vec3 => (z 1) ^ 2 + (z 2) ^ 2) hd0 hd12,
    pderiv3_add k (f := fun z : Vec3 => (z 1) ^ 2) (g := fun z : Vec3 => (z 2) ^ 2) hd1 hd2,
    pderiv3_sq k (differentiableAt_coord3 0 y),
    pderiv3_sq k (differentiableAt_coord3 1 y),
    pderiv3_sq k (differentiableAt_coord3 2 y),
    pderiv3_coord3 k 0 y, pderiv3_coord3 k 1 y, pderiv3_coord3 k 2 y]
  fin_cases k <;> simp

lemma memLp2_of_bound_gauss3 {f : Vec3 → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ y : Vec3, |f y| ≤ C * (1 + gaussSq3 y) ^ 4 * Real.exp (- gaussSq3 y)) :
    MemLp f 2 (volume : Measure Vec3) := by
  rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
  have hfin : (Module.finrank ℝ Vec3 : ℝ) < 4 := by norm_num [Vec3]
  have hint_base : Integrable (fun y : Vec3 => (1 + ‖y‖) ^ (- (4 : ℝ)))
      (volume : Measure Vec3) :=
    integrable_one_add_norm hfin
  let M : ℝ := C ^ 2 * (4 * (5 : ℝ) ^ 10)
  refine (hint_base.const_mul M).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_of_nonneg (sq_nonneg ‖f y‖), Real.norm_eq_abs, sq_abs]
  have ht_nn : 0 ≤ gaussSq3 y := gaussSq3_nonneg y
  have hfy_sq : (f y) ^ 2 ≤
      C ^ 2 * ((1 + gaussSq3 y) ^ 8 * Real.exp (- 2 * gaussSq3 y)) := by
    have hb := hbound y
    have h1 : |f y| ^ 2 ≤ (C * (1 + gaussSq3 y) ^ 4 * Real.exp (- gaussSq3 y)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h1
    have hexp_sq : (Real.exp (- gaussSq3 y)) ^ 2 = Real.exp (- 2 * gaussSq3 y) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc
      (f y) ^ 2 ≤ C ^ 2 * ((1 + gaussSq3 y) ^ 8 * (Real.exp (- gaussSq3 y)) ^ 2) := by
        nlinarith
      _ = C ^ 2 * ((1 + gaussSq3 y) ^ 8 * Real.exp (- 2 * gaussSq3 y)) := by
        rw [hexp_sq]
  have hpoly_exp : (1 + gaussSq3 y) ^ 10 * Real.exp (- 2 * gaussSq3 y) ≤ (5 : ℝ) ^ 10 := by
    have hstep1 : 1 + gaussSq3 y ≤ 5 * (gaussSq3 y / 5 + 1) := by linarith
    have hstep2 : gaussSq3 y / 5 + 1 ≤ Real.exp (gaussSq3 y / 5) :=
      Real.add_one_le_exp (gaussSq3 y / 5)
    have hstep3 : (1 + gaussSq3 y) ^ 10 ≤ (5 : ℝ) ^ 10 * (Real.exp (gaussSq3 y / 5)) ^ 10 := by
      calc
        (1 + gaussSq3 y) ^ 10 ≤ (5 * (gaussSq3 y / 5 + 1)) ^ 10 :=
          pow_le_pow_left₀ (by positivity) hstep1 10
        _ = (5 : ℝ) ^ 10 * (gaussSq3 y / 5 + 1) ^ 10 := mul_pow _ _ 10
        _ ≤ (5 : ℝ) ^ 10 * (Real.exp (gaussSq3 y / 5)) ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep2 10) (by positivity)
    have hexp10 : (Real.exp (gaussSq3 y / 5)) ^ 10 * Real.exp (- 2 * gaussSq3 y) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have : (10 : ℕ) * (gaussSq3 y / 5) + (- 2 * gaussSq3 y) = 0 := by push_cast; ring
      rw [this, Real.exp_zero]
    calc
      (1 + gaussSq3 y) ^ 10 * Real.exp (- 2 * gaussSq3 y)
          ≤ ((5 : ℝ) ^ 10 * (Real.exp (gaussSq3 y / 5)) ^ 10) * Real.exp (- 2 * gaussSq3 y) :=
            mul_le_mul_of_nonneg_right hstep3 (by positivity)
      _ = (5 : ℝ) ^ 10 * ((Real.exp (gaussSq3 y / 5)) ^ 10 * Real.exp (- 2 * gaussSq3 y)) := by
            ring
      _ = (5 : ℝ) ^ 10 := by rw [hexp10, mul_one]
  have hnorm_dom : (1 + ‖y‖) ^ 4 ≤ 4 * (1 + gaussSq3 y) ^ 2 := by
    have h1 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
    rw [gaussSq3_eq_norm_sq]
    calc
      (1 + ‖y‖) ^ 4 = ((1 + ‖y‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * (1 + ‖y‖ ^ 2) ^ 2 := by ring
  have hrpow_eq : (1 + ‖y‖) ^ (- (4 : ℝ)) = ((1 + ‖y‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  rw [hrpow_eq]
  have hpos_p4 : 0 < (1 + ‖y‖) ^ 4 := by positivity
  rw [le_mul_inv_iff₀ hpos_p4]
  dsimp only [M]
  calc
    (f y) ^ 2 * (1 + ‖y‖) ^ 4
        ≤ (C ^ 2 * ((1 + gaussSq3 y) ^ 8 * Real.exp (- 2 * gaussSq3 y))) *
            (4 * (1 + gaussSq3 y) ^ 2) :=
          mul_le_mul hfy_sq hnorm_dom (by positivity) (by positivity)
    _ = 4 * C ^ 2 * ((1 + gaussSq3 y) ^ 10 * Real.exp (- 2 * gaussSq3 y)) := by ring
    _ ≤ 4 * C ^ 2 * (5 : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
    _ = C ^ 2 * (4 * (5 : ℝ) ^ 10) := by ring

lemma smoothH2Profile3_poly_mul_gauss {Q : Vec3 → ℝ} (hQ_c2 : ContDiff ℝ 2 Q)
    {C : ℝ} (hC : 0 ≤ C)
    (hQ0 : ∀ y : Vec3, |Q y| ≤ C * (1 + gaussSq3 y) ^ 2)
    (hQ1 : ∀ (k : Fin 3) (y : Vec3), |pderiv3 k Q y| ≤ C * (1 + gaussSq3 y) ^ 2)
    (hQ2 : ∀ (k : Fin 3) (y : Vec3),
      |pderiv3 k (pderiv3 k Q) y| ≤ C * (1 + gaussSq3 y) ^ 2) :
    SmoothH2Profile3 (fun y => Q y * Real.exp (- gaussSq3 y)) := by
  let E : Vec3 → ℝ := fun y => Real.exp (- gaussSq3 y)
  let P : Vec3 → ℝ := fun y => Q y * E y
  have hE_c2 : ContDiff ℝ 2 E := (contDiff_gaussSq3 (n := 2)).neg.exp
  have hP_c2 : ContDiff ℝ 2 P := hQ_c2.mul hE_c2
  have hQ_diff : Differentiable ℝ Q := (hQ_c2.of_le one_le_two).differentiable one_ne_zero
  have hdQ_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (pderiv3 k Q) := by
    intro k
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp
      (hQ_c2.fderiv_right (m := 1) h11)
  have hdQ_diff : ∀ k : Fin 3, Differentiable ℝ (pderiv3 k Q) :=
    fun k => (hdQ_c1 k).differentiable one_ne_zero
  have hE_diff : Differentiable ℝ E := (hE_c2.of_le one_le_two).differentiable one_ne_zero
  have hpE : ∀ (k : Fin 3) (y : Vec3), pderiv3 k E y = - 2 * y k * E y := by
    intro k y
    dsimp only [E]
    have hdneg : DifferentiableAt ℝ (fun z => - gaussSq3 z) y := (differentiableAt_gaussSq3 y).neg
    rw [pderiv3_exp k (f := fun z => - gaussSq3 z) hdneg,
      pderiv3_neg k gaussSq3 y, pderiv3_gaussSq3 k y]
    ring
  have hp1 : ∀ (k : Fin 3) (y : Vec3),
      pderiv3 k P y = (pderiv3 k Q y - 2 * y k * Q y) * E y := by
    intro k y
    dsimp only [P]
    rw [pderiv3_mul k (hQ_diff y) (hE_diff y), hpE k y]
    ring
  have hp2 : ∀ (k : Fin 3) (y : Vec3),
      pderiv3 k (pderiv3 k P) y =
        (pderiv3 k (pderiv3 k Q) y - 4 * y k * pderiv3 k Q y +
          (4 * (y k) ^ 2 - 2) * Q y) * E y := by
    intro k y
    have hrew : pderiv3 k P = fun z => (pderiv3 k Q z - 2 * z k * Q z) * E z := by
      ext z; exact hp1 k z
    let R : Vec3 → ℝ := fun z => pderiv3 k Q z - 2 * z k * Q z
    have h2z_diff : DifferentiableAt ℝ (fun z : Vec3 => 2 * z k) y :=
      (differentiableAt_coord3 k y).const_mul 2
    have h2zQ_diff : DifferentiableAt ℝ (fun z : Vec3 => (2 * z k) * Q z) y :=
      h2z_diff.mul (hQ_diff y)
    have hR_diff : DifferentiableAt ℝ R y := by
      change DifferentiableAt ℝ (fun z => pderiv3 k Q z - (2 * z k) * Q z) y
      exact (hdQ_diff k y).sub h2zQ_diff
    have hpR : pderiv3 k R y =
        pderiv3 k (pderiv3 k Q) y - 2 * Q y - 2 * y k * pderiv3 k Q y := by
      change pderiv3 k (fun z => pderiv3 k Q z - (2 * z k) * Q z) y = _
      rw [pderiv3_sub k (hdQ_diff k y) h2zQ_diff,
        pderiv3_mul k h2z_diff (hQ_diff y),
        pderiv3_const_mul k 2 (differentiableAt_coord3 k y),
        pderiv3_coord3 k k y]
      simp; ring
    change pderiv3 k P y |> fun _ => _
    rw [hrew]
    change pderiv3 k (fun z => R z * E z) y = _
    rw [pderiv3_mul k hR_diff (hE_diff y), hpR, hpE k y]
    dsimp only [R]
    ring
  have hP_L2 : MemLp P 2 (volume : Measure Vec3) := by
    refine memLp2_of_bound_gauss3 hP_c2.continuous hC fun y => ?_
    dsimp only [P, E]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : 1 ≤ (1 + gaussSq3 y) ^ 2 := by
      nlinarith [gaussSq3_nonneg y]
    have h2 : |Q y| ≤ C * (1 + gaussSq3 y) ^ 4 := by
      calc
        |Q y| ≤ C * (1 + gaussSq3 y) ^ 2 := hQ0 y
        _ ≤ C * (1 + gaussSq3 y) ^ 2 * (1 + gaussSq3 y) ^ 2 := by
              nlinarith [mul_nonneg hC (sq_nonneg (1 + gaussSq3 y))]
        _ = C * (1 + gaussSq3 y) ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
  have hdP_cont : ∀ k : Fin 3, Continuous (pderiv3 k P) := by
    intro k
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp
      (hP_c2.fderiv_right (m := 1) h11)).continuous
  have hdP_L2 : ∀ k : Fin 3, MemLp (pderiv3 k P) 2 (volume : Measure Vec3) := by
    intro k
    refine memLp2_of_bound_gauss3 (hdP_cont k) (C := 3 * C) (by positivity) fun y => ?_
    rw [hp1 k y]
    dsimp only [E]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    have ht : 0 ≤ gaussSq3 y := gaussSq3_nonneg y
    have hyk : |y k| ≤ 1 + gaussSq3 y := abs_le_one_add_gaussSq3 y k
    have htri : |pderiv3 k Q y - 2 * y k * Q y| ≤ |pderiv3 k Q y| + 2 * |y k| * |Q y| := by
      calc
        |pderiv3 k Q y - 2 * y k * Q y| ≤ |pderiv3 k Q y| + |2 * y k * Q y| := abs_sub _ _
        _ = |pderiv3 k Q y| + 2 * |y k| * |Q y| := by
              rw [show 2 * y k * Q y = 2 * (y k * Q y) by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have hdom : |pderiv3 k Q y| + 2 * |y k| * |Q y| ≤ 3 * C * (1 + gaussSq3 y) ^ 4 := by
      have hb1 := hQ1 k y
      have hb0 := hQ0 y
      have hprod : |y k| * |Q y| ≤ C * (1 + gaussSq3 y) ^ 3 := by
        calc
          |y k| * |Q y| ≤ (1 + gaussSq3 y) * (C * (1 + gaussSq3 y) ^ 2) :=
            mul_le_mul hyk hb0 (abs_nonneg _) (by positivity)
          _ = C * (1 + gaussSq3 y) ^ 3 := by ring
      have h13 : (1 + gaussSq3 y) ^ 2 ≤ (1 + gaussSq3 y) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h34 : (1 + gaussSq3 y) ^ 3 ≤ (1 + gaussSq3 y) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
    exact htri.trans hdom
  have hddP_cont : ∀ k : Fin 3, Continuous (pderiv3 k (pderiv3 k P)) := by
    intro k
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hc1 : ContDiff ℝ 1 (pderiv3 k P) :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.comp
        (hP_c2.fderiv_right (m := 1) h11)
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp
      (hc1.continuous_fderiv one_ne_zero))
  have hddP_L2 : ∀ k : Fin 3, MemLp (pderiv3 k (pderiv3 k P)) 2 (volume : Measure Vec3) := by
    intro k
    refine memLp2_of_bound_gauss3 (hddP_cont k) (C := 11 * C) (by positivity) fun y => ?_
    rw [hp2 k y]
    dsimp only [E]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
    have ht : 0 ≤ gaussSq3 y := gaussSq3_nonneg y
    have hyk : |y k| ≤ 1 + gaussSq3 y := abs_le_one_add_gaussSq3 y k
    have hyk2 : |4 * (y k) ^ 2 - 2| ≤ 6 * (1 + gaussSq3 y) := by
      have hsqk : (y k) ^ 2 ≤ gaussSq3 y := sq_le_gaussSq3 y k
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (y k)]
    have htri :
        |pderiv3 k (pderiv3 k Q) y - 4 * y k * pderiv3 k Q y + (4 * (y k) ^ 2 - 2) * Q y| ≤
          |pderiv3 k (pderiv3 k Q) y| + 4 * (|y k| * |pderiv3 k Q y|) +
            |4 * (y k) ^ 2 - 2| * |Q y| := by
      calc
        |pderiv3 k (pderiv3 k Q) y - 4 * y k * pderiv3 k Q y + (4 * (y k) ^ 2 - 2) * Q y|
            ≤ |pderiv3 k (pderiv3 k Q) y - 4 * y k * pderiv3 k Q y| +
                |(4 * (y k) ^ 2 - 2) * Q y| := abs_add_le _ _
        _ ≤ |pderiv3 k (pderiv3 k Q) y| + |4 * y k * pderiv3 k Q y| +
                |(4 * (y k) ^ 2 - 2) * Q y| := by gcongr; exact abs_sub _ _
        _ = |pderiv3 k (pderiv3 k Q) y| + 4 * (|y k| * |pderiv3 k Q y|) +
                |4 * (y k) ^ 2 - 2| * |Q y| := by
              rw [abs_mul (4 * (y k) ^ 2 - 2),
                show 4 * y k * pderiv3 k Q y = 4 * (y k * pderiv3 k Q y) by ring,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hprod1 : |y k| * |pderiv3 k Q y| ≤ C * (1 + gaussSq3 y) ^ 3 := by
      calc
        |y k| * |pderiv3 k Q y| ≤ (1 + gaussSq3 y) * (C * (1 + gaussSq3 y) ^ 2) :=
          mul_le_mul hyk (hQ1 k y) (abs_nonneg _) (by positivity)
        _ = C * (1 + gaussSq3 y) ^ 3 := by ring
    have hprod2 : |4 * (y k) ^ 2 - 2| * |Q y| ≤ 6 * C * (1 + gaussSq3 y) ^ 3 := by
      calc
        |4 * (y k) ^ 2 - 2| * |Q y| ≤ (6 * (1 + gaussSq3 y)) * (C * (1 + gaussSq3 y) ^ 2) :=
          mul_le_mul hyk2 (hQ0 y) (abs_nonneg _) (by positivity)
        _ = 6 * C * (1 + gaussSq3 y) ^ 3 := by ring
    have hb2 := hQ2 k y
    have h14 : (1 + gaussSq3 y) ^ 2 ≤ (1 + gaussSq3 y) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h34 : (1 + gaussSq3 y) ^ 3 ≤ (1 + gaussSq3 y) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  exact ⟨hP_c2, hP_L2, hdP_L2, hddP_L2⟩

/-- Zeroth Gaussian base profile `P₀(y) = exp(-‖y‖²)`. -/
def gaussProf0 (y : Vec3) : ℝ :=
  Real.exp (- gaussSq3 y)

/-- Quadratic Gaussian base profile `P_{1,cd}(y) = y_c y_d exp(-‖y‖²)`. -/
def gaussProf1 (c d : Fin 3) (y : Vec3) : ℝ :=
  y c * y d * Real.exp (- gaussSq3 y)

/-- Quartic Gaussian base profile `P_{2,cd}(y) = ‖y‖² y_c y_d exp(-‖y‖²)`. -/
def gaussProf2 (c d : Fin 3) (y : Vec3) : ℝ :=
  gaussSq3 y * y c * y d * Real.exp (- gaussSq3 y)

lemma smoothH2Profile3_gaussProf0 : SmoothH2Profile3 gaussProf0 := by
  have heq : gaussProf0 = fun y => (1 : ℝ) * Real.exp (- gaussSq3 y) := by
    ext y; simp [gaussProf0]
  rw [heq]
  refine smoothH2Profile3_poly_mul_gauss contDiff_const (C := 1) zero_le_one
    (fun y => ?_) (fun k y => ?_) (fun k y => ?_)
  · simp only [abs_one, one_mul]; nlinarith [gaussSq3_nonneg y]
  · rw [pderiv3_const, abs_zero]; positivity
  · have hc0 : pderiv3 k (fun _ : Vec3 => (1 : ℝ)) = fun _ => 0 := by
      ext z; exact pderiv3_const k 1 z
    rw [hc0, pderiv3_const, abs_zero]; positivity

lemma smoothH2Profile3_gaussProf1 (c d : Fin 3) : SmoothH2Profile3 (gaussProf1 c d) := by
  refine smoothH2Profile3_poly_mul_gauss ((contDiff_coord3 c).mul (contDiff_coord3 d))
    (C := 2) (by positivity) (fun y => ?_) (fun k y => ?_) (fun k y => ?_)
  · have h1 := abs_mul_le_gaussSq3 y c d
    have h2 : gaussSq3 y ≤ 2 * (1 + gaussSq3 y) ^ 2 := by nlinarith [gaussSq3_nonneg y]
    exact h1.trans h2
  · have hp : pderiv3 k (fun z : Vec3 => z c * z d) y =
        (if k = c then 1 else 0) * y d + y c * (if k = d then 1 else 0) := by
      rw [pderiv3_mul k (differentiableAt_coord3 c y) (differentiableAt_coord3 d y),
        pderiv3_coord3 k c y, pderiv3_coord3 k d y]
    rw [hp]
    have hc_le := abs_le_one_add_gaussSq3 y c
    have hd_le := abs_le_one_add_gaussSq3 y d
    split_ifs <;> simp only [one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add, abs_zero]
    · calc
        |y d + y c| ≤ |y d| + |y c| := abs_add_le _ _
        _ ≤ 2 * (1 + gaussSq3 y) ^ 2 := by nlinarith [gaussSq3_nonneg y]
    · nlinarith [gaussSq3_nonneg y, abs_nonneg (y d)]
    · nlinarith [gaussSq3_nonneg y, abs_nonneg (y c)]
    · positivity
  · have hp1 : pderiv3 k (fun z : Vec3 => z c * z d) =
        fun z => (if k = c then 1 else 0) * z d + (if k = d then 1 else 0) * z c := by
      ext z
      rw [pderiv3_mul k (differentiableAt_coord3 c z) (differentiableAt_coord3 d z),
        pderiv3_coord3 k c z, pderiv3_coord3 k d z]
      ring
    rw [hp1,
      pderiv3_add k (f := fun z : Vec3 => (if k = c then 1 else 0) * z d)
        (g := fun z : Vec3 => (if k = d then 1 else 0) * z c)
        ((differentiableAt_coord3 d y).const_mul _)
        ((differentiableAt_coord3 c y).const_mul _),
      pderiv3_const_mul k _ (differentiableAt_coord3 d y),
      pderiv3_const_mul k _ (differentiableAt_coord3 c y),
      pderiv3_coord3 k d y, pderiv3_coord3 k c y]
    have hlhs :
        |(if k = c then (1 : ℝ) else 0) * (if k = d then 1 else 0) +
         (if k = d then 1 else 0) * (if k = c then 1 else 0)| ≤ 2 := by
      split_ifs <;> norm_num
    nlinarith [hlhs, gaussSq3_nonneg y]

lemma smoothH2Profile3_gaussProf2 (c d : Fin 3) : SmoothH2Profile3 (gaussProf2 c d) := by
  let Q : Vec3 → ℝ := fun y => gaussSq3 y * (y c * y d)
  have heq : gaussProf2 c d = fun y => Q y * Real.exp (- gaussSq3 y) := by
    ext y; simp [gaussProf2, Q, mul_assoc]
  rw [heq]
  have hQ_c2 : ContDiff ℝ 2 Q :=
    contDiff_gaussSq3.mul ((contDiff_coord3 c).mul (contDiff_coord3 d))
  have hpQ1 : ∀ (k : Fin 3) (y : Vec3),
      pderiv3 k Q y =
        2 * y k * (y c * y d) +
          gaussSq3 y * ((if k = c then 1 else 0) * y d + (if k = d then 1 else 0) * y c) := by
    intro k y
    dsimp only [Q]
    have hcd_diff : DifferentiableAt ℝ (fun z : Vec3 => z c * z d) y :=
      (differentiableAt_coord3 c y).mul (differentiableAt_coord3 d y)
    rw [pderiv3_mul k (f := gaussSq3) (g := fun z : Vec3 => z c * z d)
        (differentiableAt_gaussSq3 y) hcd_diff,
      pderiv3_gaussSq3 k y,
      pderiv3_mul k (differentiableAt_coord3 c y) (differentiableAt_coord3 d y),
      pderiv3_coord3 k c y, pderiv3_coord3 k d y]
    ring
  refine smoothH2Profile3_poly_mul_gauss hQ_c2 (C := 10) (by positivity)
    (fun y => ?_) (fun k y => ?_) (fun k y => ?_)
  · dsimp only [Q]
    rw [abs_mul, abs_of_nonneg (gaussSq3_nonneg y)]
    have h1 := abs_mul_le_gaussSq3 y c d
    have h2 : gaussSq3 y * |y c * y d| ≤ (gaussSq3 y) ^ 2 := by
      nlinarith [gaussSq3_nonneg y]
    have h3 : (gaussSq3 y) ^ 2 ≤ 10 * (1 + gaussSq3 y) ^ 2 := by
      nlinarith [gaussSq3_nonneg y]
    exact h2.trans h3
  · rw [hpQ1 k y]
    have ht := gaussSq3_nonneg y
    have hyk := abs_le_one_add_gaussSq3 y k
    have hyc := abs_le_one_add_gaussSq3 y c
    have hyd := abs_le_one_add_gaussSq3 y d
    have hcd := abs_mul_le_gaussSq3 y c d
    have hterm1 : |2 * y k * (y c * y d)| ≤ 2 * (1 + gaussSq3 y) ^ 2 := by
      rw [show 2 * y k * (y c * y d) = 2 * (y k * (y c * y d)) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |y k| * |y c * y d| ≤ (1 + gaussSq3 y) * gaussSq3 y :=
        mul_le_mul hyk hcd (abs_nonneg _) (by positivity)
      nlinarith
    have hterm2 : |gaussSq3 y * ((if k = c then 1 else 0) * y d +
        (if k = d then 1 else 0) * y c)| ≤ 2 * (1 + gaussSq3 y) ^ 2 := by
      rw [abs_mul, abs_of_nonneg ht]
      have hlin : |(if k = c then 1 else 0) * y d + (if k = d then 1 else 0) * y c| ≤
          2 * (1 + gaussSq3 y) := by
        split_ifs <;> simp only [one_mul, zero_mul, add_zero, zero_add, abs_zero]
        · calc
            |y d + y c| ≤ |y d| + |y c| := abs_add_le _ _
            _ ≤ 2 * (1 + gaussSq3 y) := by linarith
        · linarith
        · linarith
        · positivity
      have : gaussSq3 y *
          |(if k = c then 1 else 0) * y d + (if k = d then 1 else 0) * y c| ≤
          gaussSq3 y * (2 * (1 + gaussSq3 y)) :=
        mul_le_mul_of_nonneg_left hlin ht
      nlinarith
    calc
      |2 * y k * (y c * y d) +
          gaussSq3 y * ((if k = c then 1 else 0) * y d + (if k = d then 1 else 0) * y c)|
          ≤ |2 * y k * (y c * y d)| +
              |gaussSq3 y * ((if k = c then 1 else 0) * y d +
                (if k = d then 1 else 0) * y c)| := abs_add_le _ _
      _ ≤ 10 * (1 + gaussSq3 y) ^ 2 := by nlinarith
  · have hp1_eq : pderiv3 k Q = fun z =>
        (2 * z k) * (z c * z d) +
          gaussSq3 z * ((if k = c then 1 else 0) * z d + (if k = d then 1 else 0) * z c) := by
      ext z; exact hpQ1 k z
    rw [hp1_eq]
    let A1 : Vec3 → ℝ := fun z => (2 * z k) * (z c * z d)
    let L1 : Vec3 → ℝ := fun z =>
      (if k = c then 1 else 0) * z d + (if k = d then 1 else 0) * z c
    have hL1_diff : ∀ z : Vec3, DifferentiableAt ℝ L1 z := fun z =>
      ((differentiableAt_coord3 d z).const_mul _).add
        ((differentiableAt_coord3 c z).const_mul _)
    have hA1_diff : DifferentiableAt ℝ A1 y :=
      ((differentiableAt_coord3 k y).const_mul 2).mul
        ((differentiableAt_coord3 c y).mul (differentiableAt_coord3 d y))
    have hB1_diff : DifferentiableAt ℝ (fun z => gaussSq3 z * L1 z) y :=
      (differentiableAt_gaussSq3 y).mul (hL1_diff y)
    change |pderiv3 k (fun z => A1 z + gaussSq3 z * L1 z) y| ≤ _
    rw [pderiv3_add k (f := A1) (g := fun z => gaussSq3 z * L1 z) hA1_diff hB1_diff]
    have hpA1 : pderiv3 k A1 y =
        2 * (y c * y d) + 2 * y k * L1 y := by
      dsimp only [A1, L1]
      have h2k_diff : DifferentiableAt ℝ (fun z : Vec3 => 2 * z k) y :=
        (differentiableAt_coord3 k y).const_mul 2
      have hcd_diff : DifferentiableAt ℝ (fun z : Vec3 => z c * z d) y :=
        (differentiableAt_coord3 c y).mul (differentiableAt_coord3 d y)
      rw [pderiv3_mul k (f := fun z : Vec3 => 2 * z k) (g := fun z : Vec3 => z c * z d)
          h2k_diff hcd_diff,
        pderiv3_const_mul k 2 (differentiableAt_coord3 k y), pderiv3_coord3 k k y,
        pderiv3_mul k (differentiableAt_coord3 c y) (differentiableAt_coord3 d y),
        pderiv3_coord3 k c y, pderiv3_coord3 k d y]
      simp
    have hpB1 : pderiv3 k (fun z => gaussSq3 z * L1 z) y =
        2 * y k * L1 y +
          gaussSq3 y *
            ((if k = c then 1 else 0) * (if k = d then 1 else 0) +
             (if k = d then 1 else 0) * (if k = c then 1 else 0)) := by
      rw [pderiv3_mul k (f := gaussSq3) (g := L1) (differentiableAt_gaussSq3 y) (hL1_diff y),
        pderiv3_gaussSq3 k y]
      dsimp only [L1]
      rw [pderiv3_add k (f := fun z : Vec3 => (if k = c then 1 else 0) * z d)
          (g := fun z : Vec3 => (if k = d then 1 else 0) * z c)
          ((differentiableAt_coord3 d y).const_mul _)
          ((differentiableAt_coord3 c y).const_mul _),
        pderiv3_const_mul k _ (differentiableAt_coord3 d y),
        pderiv3_const_mul k _ (differentiableAt_coord3 c y),
        pderiv3_coord3 k d y, pderiv3_coord3 k c y]
    rw [hpA1, hpB1]
    have ht := gaussSq3_nonneg y
    have hyk := abs_le_one_add_gaussSq3 y k
    have hyc := abs_le_one_add_gaussSq3 y c
    have hyd := abs_le_one_add_gaussSq3 y d
    have hcd := abs_mul_le_gaussSq3 y c d
    have hL1_le : |L1 y| ≤ 2 * (1 + gaussSq3 y) := by
      dsimp only [L1]
      split_ifs <;> simp only [one_mul, zero_mul, add_zero, zero_add, abs_zero]
      · calc
          |y d + y c| ≤ |y d| + |y c| := abs_add_le _ _
          _ ≤ 2 * (1 + gaussSq3 y) := by linarith
      · linarith
      · linarith
      · positivity
    have hkl_le : |y k * L1 y| ≤ 2 * (1 + gaussSq3 y) ^ 2 := by
      rw [abs_mul]
      calc
        |y k| * |L1 y| ≤ (1 + gaussSq3 y) * (2 * (1 + gaussSq3 y)) :=
          mul_le_mul hyk hL1_le (abs_nonneg _) (by positivity)
        _ = 2 * (1 + gaussSq3 y) ^ 2 := by ring
    have hc_const :
        |(if k = c then (1 : ℝ) else 0) * (if k = d then 1 else 0) +
         (if k = d then 1 else 0) * (if k = c then 1 else 0)| ≤ 2 := by
      split_ifs <;> norm_num
    have hg_const :
        |gaussSq3 y *
          ((if k = c then (1 : ℝ) else 0) * (if k = d then 1 else 0) +
           (if k = d then 1 else 0) * (if k = c then 1 else 0))| ≤ 2 * gaussSq3 y := by
      rw [abs_mul, abs_of_nonneg ht]
      nlinarith
    have hrew_sum :
        (2 * (y c * y d) + 2 * y k * L1 y) +
          (2 * y k * L1 y +
            gaussSq3 y *
              ((if k = c then 1 else 0) * (if k = d then 1 else 0) +
               (if k = d then 1 else 0) * (if k = c then 1 else 0))) =
        2 * (y c * y d) + 4 * (y k * L1 y) +
          gaussSq3 y *
            ((if k = c then 1 else 0) * (if k = d then 1 else 0) +
             (if k = d then 1 else 0) * (if k = c then 1 else 0)) := by ring
    rw [hrew_sum]
    calc
      |2 * (y c * y d) + 4 * (y k * L1 y) +
          gaussSq3 y *
            ((if k = c then 1 else 0) * (if k = d then 1 else 0) +
             (if k = d then 1 else 0) * (if k = c then 1 else 0))|
          ≤ |2 * (y c * y d) + 4 * (y k * L1 y)| + 2 * gaussSq3 y := by
            refine (abs_add_le _ _).trans ?_
            linarith [hg_const]
      _ ≤ |2 * (y c * y d)| + |4 * (y k * L1 y)| + 2 * gaussSq3 y := by
            gcongr; exact abs_add_le _ _
      _ = 2 * |y c * y d| + 4 * |y k * L1 y| + 2 * gaussSq3 y := by
            rw [abs_mul (2 : ℝ), abs_mul (4 : ℝ),
              abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 10 * (1 + gaussSq3 y) ^ 2 := by nlinarith

/-- Linear dyadic scale `α₁(j) = 2^{j+1}`. -/
def dyadicScale1 (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (j + 1)

/-- Product dyadic scale `α₂(j, k) = √(4^{j+1} + 4^{k+1})`. -/
def dyadicScale2 (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((4 : ℝ) ^ (p.1 + 1) + (4 : ℝ) ^ (p.2 + 1))

lemma one_le_dyadicScale1 (j : ℕ) : 1 ≤ dyadicScale1 j := by
  unfold dyadicScale1
  exact one_le_pow₀ (by norm_num)

lemma dyadicScale1_pos (j : ℕ) : 0 < dyadicScale1 j :=
  lt_of_lt_of_le zero_lt_one (one_le_dyadicScale1 j)

lemma dyadicScale1_sq (j : ℕ) : (dyadicScale1 j) ^ 2 = (4 : ℝ) ^ (j + 1) := by
  unfold dyadicScale1
  rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]
  norm_num

lemma dyadicScale2_sq (p : ℕ × ℕ) :
    (dyadicScale2 p) ^ 2 = (4 : ℝ) ^ (p.1 + 1) + (4 : ℝ) ^ (p.2 + 1) :=
  Real.sq_sqrt (by positivity)

lemma dyadicScale2_bounds (p : ℕ × ℕ) :
    (2 : ℝ) ^ (max p.1 p.2 + 1) ≤ dyadicScale2 p ∧
      dyadicScale2 p ≤ 2 * (2 : ℝ) ^ (max p.1 p.2 + 1) := by
  have hsq2 : ∀ m : ℕ, ((2 : ℝ) ^ (m + 1)) ^ 2 = (4 : ℝ) ^ (m + 1) := dyadicScale1_sq
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [hsq2]
    rcases max_choice p.1 p.2 with h | h <;> rw [h]
    · linarith [pow_pos (by norm_num : (0 : ℝ) < 4) (p.2 + 1)]
    · linarith [pow_pos (by norm_num : (0 : ℝ) < 4) (p.1 + 1)]
  · unfold dyadicScale2
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (4 : ℝ) ^ (p.1 + 1) ≤ (4 : ℝ) ^ (max p.1 p.2 + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (le_max_left _ _) 1)
    have h2 : (4 : ℝ) ^ (p.2 + 1) ≤ (4 : ℝ) ^ (max p.1 p.2 + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (le_max_right _ _) 1)
    have h3 : (2 * (2 : ℝ) ^ (max p.1 p.2 + 1)) ^ 2 = 4 * (4 : ℝ) ^ (max p.1 p.2 + 1) := by
      rw [mul_pow, hsq2]; norm_num
    rw [h3]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 4) (max p.1 p.2 + 1)]

lemma one_le_dyadicScale2 (p : ℕ × ℕ) : 1 ≤ dyadicScale2 p :=
  le_trans (one_le_dyadicScale1 (max p.1 p.2)) (dyadicScale2_bounds p).1

lemma dyadicScale2_pos (p : ℕ × ℕ) : 0 < dyadicScale2 p :=
  lt_of_lt_of_le zero_lt_one (one_le_dyadicScale2 p)

/-- Geometric off-diagonal kernel `(3/4)^{|a - b|}` on `ℕ × ℕ`. -/
def geomDist3 (a b : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ (max a b - min a b)

lemma geomDist3_nonneg (a b : ℕ) : 0 ≤ geomDist3 a b := by
  unfold geomDist3; positivity

lemma sum_sub_three_fourths_le_three (n : ℕ) :
    ∑ j ∈ range n, (3 / 4 : ℝ) ^ (n - j) ≤ 3 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hrew : ∑ j ∈ range m, (3 / 4 : ℝ) ^ (m + 1 - j) =
        (3 / 4 : ℝ) * ∑ j ∈ range m, (3 / 4 : ℝ) ^ (m - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
      rw [Nat.succ_sub hjm, pow_succ']
    rw [hrew, Nat.add_sub_cancel_left, pow_one]
    linarith

lemma sum_range_geomDist3_le (N : ℕ) :
    ∑ a ∈ range N, ∑ b ∈ range N, geomDist3 a b ≤ 7 * (N : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hinner : ∑ a ∈ range m, ∑ b ∈ range (m + 1), geomDist3 a b =
        (∑ a ∈ range m, ∑ b ∈ range m, geomDist3 a b) +
          ∑ a ∈ range m, (3 / 4 : ℝ) ^ (m - a) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [Finset.sum_range_succ]
      congr 1
      have ham : a ≤ m := le_of_lt (Finset.mem_range.mp ha)
      simp [geomDist3, max_eq_right ham, min_eq_left ham]
    have hlast : ∑ b ∈ range (m + 1), geomDist3 m b =
        (∑ b ∈ range m, (3 / 4 : ℝ) ^ (m - b)) + 1 := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine sum_congr rfl fun b hb => ?_
        have hbm : b ≤ m := le_of_lt (Finset.mem_range.mp hb)
        simp [geomDist3, max_eq_left hbm, min_eq_right hbm]
      · simp [geomDist3]
    rw [hinner, hlast, Nat.cast_succ]
    linarith [ih, sum_sub_three_fourths_le_three m]

lemma sum_range_three_fourths_pow_le_three (N : ℕ) :
    ∑ j ∈ range N, (3 / 4 : ℝ) ^ (j + 1) ≤ 3 := by
  have hrew : ∑ j ∈ range N, (3 / 4 : ℝ) ^ (j + 1) =
      3 * ∑ j ∈ range N, ((3 / 4 : ℝ) ^ j - (3 / 4 : ℝ) ^ (j + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring
  rw [hrew, Finset.sum_range_sub' (fun j => (3 / 4 : ℝ) ^ j) N, pow_zero]
  have hnn : 0 ≤ (3 / 4 : ℝ) ^ N := by positivity
  linarith

lemma dyadicScale1_sums_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ range N, ∑ j ∈ range N, (dyadicScale1 i)⁻¹ * (dyadicScale1 j)⁻¹) +
      (∑ i ∈ range N, ∑ j ∈ range N,
        min (Real.sqrt (dyadicScale1 i / dyadicScale1 j))
            (Real.sqrt (dyadicScale1 j / dyadicScale1 i))) ≤
      16 * (N : ℝ) := by
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hinv_sum : ∑ i ∈ range N, (dyadicScale1 i)⁻¹ ≤ 3 := by
    refine le_trans (sum_le_sum fun i _ => ?_) (sum_range_three_fourths_pow_le_three N)
    unfold dyadicScale1
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) (i + 1)
  have hinv_nn : 0 ≤ ∑ i ∈ range N, (dyadicScale1 i)⁻¹ :=
    sum_nonneg fun i _ => inv_nonneg.mpr (le_of_lt (dyadicScale1_pos i))
  have hl2 : ∑ i ∈ range N, ∑ j ∈ range N, (dyadicScale1 i)⁻¹ * (dyadicScale1 j)⁻¹ ≤ 9 := by
    have hfac : (∑ i ∈ range N, ∑ j ∈ range N, (dyadicScale1 i)⁻¹ * (dyadicScale1 j)⁻¹) =
        (∑ i ∈ range N, (dyadicScale1 i)⁻¹) ^ 2 := by
      rw [sq, sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum (range N) _ _).symm
    rw [hfac]
    nlinarith
  have hh32 : (∑ i ∈ range N, ∑ j ∈ range N,
      min (Real.sqrt (dyadicScale1 i / dyadicScale1 j))
          (Real.sqrt (dyadicScale1 j / dyadicScale1 i))) ≤ 7 * (N : ℝ) := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (sum_range_geomDist3_le N)
    have hord : ∀ a b : ℕ, a ≤ b →
        Real.sqrt (dyadicScale1 a / dyadicScale1 b) ≤ (3 / 4 : ℝ) ^ (b - a) := by
      intro a b hab
      rw [Real.sqrt_le_left (by positivity)]
      unfold dyadicScale1
      have hsplit : (2 : ℝ) ^ (b + 1) = (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (b - a) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, ← div_div,
        div_self (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) (a + 1))),
        one_div, ← inv_pow, ← pow_mul, mul_comm _ 2, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (b - a)
    rcases le_total i j with hij | hji
    · refine le_trans (min_le_left _ _) ?_
      simpa [geomDist3, max_eq_right hij, min_eq_left hij] using hord i j hij
    · refine le_trans (min_le_right _ _) ?_
      simpa [geomDist3, max_eq_left hji, min_eq_right hji] using hord j i hji
  nlinarith

lemma dyadicScale2_sums_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
        (dyadicScale2 p)⁻¹ * (dyadicScale2 q)⁻¹) +
      (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
        min (Real.sqrt (dyadicScale2 p / dyadicScale2 q))
            (Real.sqrt (dyadicScale2 q / dyadicScale2 p))) ≤
      137 * (N : ℝ) ^ 3 := by
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN3_one : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN_one
  have hinv_pw : ∀ p : ℕ × ℕ,
      (dyadicScale2 p)⁻¹ ≤ (3 / 4 : ℝ) ^ (p.1 + 1) * (3 / 4 : ℝ) ^ (p.2 + 1) := by
    intro p
    have hpos2 : 0 < dyadicScale2 p := dyadicScale2_pos p
    have hpos43 : 0 < (4 / 3 : ℝ) ^ (p.1 + 1) * (4 / 3 : ℝ) ^ (p.2 + 1) := by positivity
    have hle_sq : ((4 / 3 : ℝ) ^ (p.1 + 1) * (4 / 3 : ℝ) ^ (p.2 + 1)) ^ 2 ≤
        (dyadicScale2 p) ^ 2 := by
      have h43_sq : ∀ m : ℕ, ((4 / 3 : ℝ) ^ m) ^ 2 = ((4 / 3 : ℝ) ^ 2) ^ m :=
        fun m => by rw [← pow_mul, mul_comm, pow_mul]
      rw [dyadicScale2_sq, mul_pow, h43_sq (p.1 + 1), h43_sq (p.2 + 1)]
      have h16_9 : ((4 / 3 : ℝ) ^ 2) ≤ 2 := by norm_num
      have hp1 : ((4 / 3 : ℝ) ^ 2) ^ (p.1 + 1) ≤ (2 : ℝ) ^ (p.1 + 1) :=
        pow_le_pow_left₀ (by norm_num) h16_9 _
      have hp2 : ((4 / 3 : ℝ) ^ 2) ^ (p.2 + 1) ≤ (2 : ℝ) ^ (p.2 + 1) :=
        pow_le_pow_left₀ (by norm_num) h16_9 _
      have hprod : ((4 / 3 : ℝ) ^ 2) ^ (p.1 + 1) * ((4 / 3 : ℝ) ^ 2) ^ (p.2 + 1) ≤
          (2 : ℝ) ^ (p.1 + 1) * (2 : ℝ) ^ (p.2 + 1) :=
        mul_le_mul hp1 hp2 (by positivity) (by positivity)
      have hamgm : (2 : ℝ) ^ (p.1 + 1) * (2 : ℝ) ^ (p.2 + 1) ≤
          (4 : ℝ) ^ (p.1 + 1) + (4 : ℝ) ^ (p.2 + 1) := by
        have hsq1 : ((2 : ℝ) ^ (p.1 + 1)) ^ 2 = (4 : ℝ) ^ (p.1 + 1) := dyadicScale1_sq p.1
        have hsq2 : ((2 : ℝ) ^ (p.2 + 1)) ^ 2 = (4 : ℝ) ^ (p.2 + 1) := dyadicScale1_sq p.2
        nlinarith [sq_nonneg ((2 : ℝ) ^ (p.1 + 1) - (2 : ℝ) ^ (p.2 + 1)),
          pow_pos (by norm_num : (0 : ℝ) < 2) (p.1 + 1),
          pow_pos (by norm_num : (0 : ℝ) < 2) (p.2 + 1)]
      exact hprod.trans hamgm
    have hle_base : (4 / 3 : ℝ) ^ (p.1 + 1) * (4 / 3 : ℝ) ^ (p.2 + 1) ≤ dyadicScale2 p := by
      nlinarith
    calc
      (dyadicScale2 p)⁻¹
          ≤ ((4 / 3 : ℝ) ^ (p.1 + 1) * (4 / 3 : ℝ) ^ (p.2 + 1))⁻¹ :=
            inv_anti₀ hpos43 hle_base
      _ = (3 / 4 : ℝ) ^ (p.1 + 1) * (3 / 4 : ℝ) ^ (p.2 + 1) := by
            rw [mul_inv, ← inv_pow, ← inv_pow]
            norm_num
  have hinv_sum : ∑ p ∈ range N ×ˢ range N, (dyadicScale2 p)⁻¹ ≤ 9 := by
    calc
      (∑ p ∈ range N ×ˢ range N, (dyadicScale2 p)⁻¹)
          ≤ ∑ p ∈ range N ×ˢ range N,
              (3 / 4 : ℝ) ^ (p.1 + 1) * (3 / 4 : ℝ) ^ (p.2 + 1) :=
            sum_le_sum fun p _ => hinv_pw p
      _ = (∑ i ∈ range N, (3 / 4 : ℝ) ^ (i + 1)) *
            (∑ j ∈ range N, (3 / 4 : ℝ) ^ (j + 1)) := by
            rw [Finset.sum_product, sum_mul]
            refine sum_congr rfl fun i _ => ?_
            dsimp only
            exact (mul_sum (range N) _ _).symm
      _ ≤ 3 * 3 := by
            have hs := sum_range_three_fourths_pow_le_three N
            have hnn : 0 ≤ ∑ i ∈ range N, (3 / 4 : ℝ) ^ (i + 1) :=
              sum_nonneg fun i _ => by positivity
            exact mul_le_mul hs hs hnn (by norm_num)
      _ = 9 := by norm_num
  have hinv_nn : 0 ≤ ∑ p ∈ range N ×ˢ range N, (dyadicScale2 p)⁻¹ :=
    sum_nonneg fun p _ => inv_nonneg.mpr (le_of_lt (dyadicScale2_pos p))
  have hl2 : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
      (dyadicScale2 p)⁻¹ * (dyadicScale2 q)⁻¹) ≤ 81 := by
    have hfac : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
        (dyadicScale2 p)⁻¹ * (dyadicScale2 q)⁻¹) =
        (∑ p ∈ range N ×ˢ range N, (dyadicScale2 p)⁻¹) ^ 2 := by
      rw [sq, sum_mul]
      exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
    rw [hfac]
    nlinarith
  have hmin_pw : ∀ p q : ℕ × ℕ,
      min (Real.sqrt (dyadicScale2 p / dyadicScale2 q))
          (Real.sqrt (dyadicScale2 q / dyadicScale2 p)) ≤
        2 * (geomDist3 p.1 q.1 + geomDist3 p.1 q.2 +
             geomDist3 p.2 q.1 + geomDist3 p.2 q.2) := by
    intro p q
    have hord : ∀ u v : ℕ × ℕ, max u.1 u.2 ≤ max v.1 v.2 →
        Real.sqrt (dyadicScale2 u / dyadicScale2 v) ≤
          2 * (3 / 4 : ℝ) ^ (max v.1 v.2 - max u.1 u.2) := by
      intro u v huv
      rw [Real.sqrt_le_left (by positivity)]
      have hu_ub := (dyadicScale2_bounds u).2
      have hv_lb := (dyadicScale2 v |> fun _ => (dyadicScale2_bounds v).1)
      have hv_pos : 0 < (2 : ℝ) ^ (max v.1 v.2 + 1) := by positivity
      have hdiv : dyadicScale2 u / dyadicScale2 v ≤
          (2 * (2 : ℝ) ^ (max u.1 u.2 + 1)) / (2 : ℝ) ^ (max v.1 v.2 + 1) := by
        calc
          dyadicScale2 u / dyadicScale2 v
              ≤ (2 * (2 : ℝ) ^ (max u.1 u.2 + 1)) / dyadicScale2 v :=
                div_le_div_of_nonneg_right hu_ub (le_of_lt (dyadicScale2_pos v))
          _ ≤ (2 * (2 : ℝ) ^ (max u.1 u.2 + 1)) / (2 : ℝ) ^ (max v.1 v.2 + 1) :=
                div_le_div_of_nonneg_left (by positivity) hv_pos hv_lb
      have hsplit : (2 : ℝ) ^ (max v.1 v.2 + 1) =
          (2 : ℝ) ^ (max u.1 u.2 + 1) * (2 : ℝ) ^ (max v.1 v.2 - max u.1 u.2) := by
        rw [← pow_add]; congr 1; omega
      have hrat : (2 * (2 : ℝ) ^ (max u.1 u.2 + 1)) / (2 : ℝ) ^ (max v.1 v.2 + 1) =
          2 * ((1 / 2 : ℝ) ^ (max v.1 v.2 - max u.1 u.2)) := by
        rw [hsplit, ← div_div,
          mul_div_cancel_right₀ 2
            (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) (max u.1 u.2 + 1))),
          div_eq_mul_inv, ← inv_pow]
        norm_num
      have hpow : (1 / 2 : ℝ) ^ (max v.1 v.2 - max u.1 u.2) ≤
          ((3 / 4 : ℝ) ^ (max v.1 v.2 - max u.1 u.2)) ^ 2 := by
        rw [← pow_mul, mul_comm _ 2, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [mul_pow]
      nlinarith [hdiv, hrat, hpow,
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (max v.1 v.2 - max u.1 u.2)]
    have hmax_le : min (Real.sqrt (dyadicScale2 p / dyadicScale2 q))
        (Real.sqrt (dyadicScale2 q / dyadicScale2 p)) ≤
        2 * geomDist3 (max p.1 p.2) (max q.1 q.2) := by
      rcases le_total (max p.1 p.2) (max q.1 q.2) with hpq | hqp
      · refine le_trans (min_le_left _ _) ?_
        simpa [geomDist3, max_eq_right hpq, min_eq_left hpq] using hord p q hpq
      · refine le_trans (min_le_right _ _) ?_
        simpa [geomDist3, max_eq_left hqp, min_eq_right hqp] using hord q p hqp
    have h4 : geomDist3 (max p.1 p.2) (max q.1 q.2) ≤
        geomDist3 p.1 q.1 + geomDist3 p.1 q.2 +
          geomDist3 p.2 q.1 + geomDist3 p.2 q.2 := by
      have h11 := geomDist3_nonneg p.1 q.1
      have h12 := geomDist3_nonneg p.1 q.2
      have h21 := geomDist3_nonneg p.2 q.1
      have h22 := geomDist3_nonneg p.2 q.2
      rcases max_choice p.1 p.2 with hp | hp <;>
        rcases max_choice q.1 q.2 with hq | hq <;>
        rw [hp, hq] <;> linarith
    linarith
  have hquad_sum : ∀ (f : ℕ × ℕ → ℕ) (g : ℕ × ℕ → ℕ),
      (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 (f p) (g q)) =
        (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 (f p) (g q)) := fun _ _ => rfl
  have hproj11 : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.1 q.1) =
      (N : ℝ) ^ 2 * ∑ a ∈ range N, ∑ b ∈ range N, geomDist3 a b := by
    simp only [Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [← mul_sum]
    ring
  have hproj12 : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.1 q.2) =
      (N : ℝ) ^ 2 * ∑ a ∈ range N, ∑ b ∈ range N, geomDist3 a b := by
    simp only [Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [← mul_sum]
    ring
  have hproj21 : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.2 q.1) =
      (N : ℝ) ^ 2 * ∑ a ∈ range N, ∑ b ∈ range N, geomDist3 a b := by
    simp only [Finset.sum_product]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [← mul_sum]
    ring
  have hproj22 : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.2 q.2) =
      (N : ℝ) ^ 2 * ∑ a ∈ range N, ∑ b ∈ range N, geomDist3 a b := by
    simp only [Finset.sum_product]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [← mul_sum]
    ring
  have hh32 : (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
      min (Real.sqrt (dyadicScale2 p / dyadicScale2 q))
          (Real.sqrt (dyadicScale2 q / dyadicScale2 p))) ≤ 56 * (N : ℝ) ^ 3 := by
    calc
      (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
          min (Real.sqrt (dyadicScale2 p / dyadicScale2 q))
              (Real.sqrt (dyadicScale2 q / dyadicScale2 p)))
          ≤ ∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N,
              2 * (geomDist3 p.1 q.1 + geomDist3 p.1 q.2 +
                   geomDist3 p.2 q.1 + geomDist3 p.2 q.2) :=
            sum_le_sum fun p _ => sum_le_sum fun q _ => hmin_pw p q
      _ = 2 * ((∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.1 q.1) +
               (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.1 q.2) +
               (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.2 q.1) +
               (∑ p ∈ range N ×ˢ range N, ∑ q ∈ range N ×ˢ range N, geomDist3 p.2 q.2)) := by
            simp_rw [← mul_sum, sum_add_distrib]
      _ = 8 * (N : ℝ) ^ 2 * ∑ a ∈ range N, ∑ b ∈ range N, geomDist3 a b := by
            rw [hproj11, hproj12, hproj21, hproj22]; ring
      _ ≤ 8 * (N : ℝ) ^ 2 * (7 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_range_geomDist3_le N) (by positivity)
      _ = 56 * (N : ℝ) ^ 3 := by ring
  nlinarith

/-! ### 4. Dyadic Gaussian vacuum pullback family and `H^{3/2}(ℝ³)` sharpness theorems -/

/-- Dyadic Gaussian amplitude sum `A_N(x) = ∑_{j=0}^{N-1} exp(-4^{j+1} ‖x‖²)`. -/
def dyadicGaussSumA (N : ℕ) (x : Vec3) : ℝ :=
  ∑ j ∈ range N, Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)

/-- Weighted dyadic Gaussian derivative sum `B_N(x) = ∑_{j=0}^{N-1} 4^{j+1} exp(-4^{j+1} ‖x‖²)`. -/
def dyadicGaussSumB (N : ℕ) (x : Vec3) : ℝ :=
  ∑ j ∈ range N, (4 : ℝ) ^ (j + 1) * Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)

/-- Radial dyadic Gaussian diffeomorphism `Ψ_{N,a}(x) = (1 + a A_N(x)) • x` on `ℝ³`. -/
def capacitaryDisp3 (N : ℕ) (a : ℝ) (x : Vec3) : Vec3 :=
  (1 + a * dyadicGaussSumA N x) • x

/-- Global `C^∞(ℝ³)` 3D Einstein vacuum pullback metric `g_{N,a} = (DΨ_{N,a})ᵀ (DΨ_{N,a})`. -/
def capacitaryVacuumMetric3 (N : ℕ) (a : ℝ) : Sym2Field3 :=
  pullbackEuclidMetric3 (capacitaryDisp3 N a)

lemma contDiff_dyadicGaussSumA {n : ℕ∞ω} (N : ℕ) : ContDiff ℝ n (dyadicGaussSumA N) :=
  ContDiff.sum fun _j _ => (contDiff_const.mul contDiff_gaussSq3).exp

lemma contDiff_dyadicGaussSumB {n : ℕ∞ω} (N : ℕ) : ContDiff ℝ n (dyadicGaussSumB N) :=
  ContDiff.sum fun _j _ => contDiff_const.mul ((contDiff_const.mul contDiff_gaussSq3).exp)

lemma contDiff_capacitaryDisp3_coord {n : ℕ∞ω} (N : ℕ) (a : ℝ) (m : Fin 3) :
    ContDiff ℝ n (fun x : Vec3 => capacitaryDisp3 N a x m) := by
  have heq : (fun x : Vec3 => capacitaryDisp3 N a x m) =
      fun x : Vec3 => (1 + a * dyadicGaussSumA N x) * x m := by
    ext x; simp [capacitaryDisp3]
  rw [heq]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_dyadicGaussSumA N))).mul
    (contDiff_coord3 m)

lemma dyadicGaussSumA_bounds (N : ℕ) (x : Vec3) :
    0 ≤ dyadicGaussSumA N x ∧ dyadicGaussSumA N x ≤ (N : ℝ) := by
  constructor
  · exact sum_nonneg fun j _ => le_of_lt (Real.exp_pos _)
  · calc
      dyadicGaussSumA N x ≤ ∑ _j ∈ range N, (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [Real.exp_le_one_iff]
        have ht : 0 ≤ gaussSq3 x := gaussSq3_nonneg x
        have h4 : 0 ≤ (4 : ℝ) ^ (j + 1) := by positivity
        nlinarith
      _ = (N : ℝ) := by simp

lemma dyadicGaussSumB_nonneg (N : ℕ) (x : Vec3) : 0 ≤ dyadicGaussSumB N x :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))

lemma gaussSq3_mul_dyadicGaussSumB_le (N : ℕ) (x : Vec3) :
    gaussSq3 x * dyadicGaussSumB N x ≤ 4 / 3 := by
  unfold dyadicGaussSumB
  rw [mul_sum]
  have ht : 0 ≤ gaussSq3 x := gaussSq3_nonneg x
  have hterm : ∀ j : ℕ,
      gaussSq3 x * ((4 : ℝ) ^ (j + 1) * Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) ≤
        (4 / 3 : ℝ) * (Real.exp (- (4 : ℝ) ^ j * gaussSq3 x) -
          Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) := by
    intro j
    let u : ℝ := (4 : ℝ) ^ j * gaussSq3 x
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have h4u : (4 : ℝ) ^ (j + 1) * gaussSq3 x = 4 * u := by
      dsimp only [u]; rw [pow_succ']; ring
    have hexp_le : (3 * u + 1) * Real.exp (- 4 * u) ≤ Real.exp (- u) := by
      calc
        (3 * u + 1) * Real.exp (- 4 * u)
            ≤ Real.exp (3 * u) * Real.exp (- 4 * u) :=
              mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3 * u))
                (le_of_lt (Real.exp_pos _))
        _ = Real.exp (- u) := by
              rw [← Real.exp_add]; congr 1; ring
    have hrew_lhs : gaussSq3 x * ((4 : ℝ) ^ (j + 1) *
        Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) =
        (4 * u) * Real.exp (- 4 * u) := by
      have harg : - (4 : ℝ) ^ (j + 1) * gaussSq3 x = - 4 * u := by
        calc
          - (4 : ℝ) ^ (j + 1) * gaussSq3 x = - ((4 : ℝ) ^ (j + 1) * gaussSq3 x) := by ring
          _ = - 4 * u := by rw [h4u]; ring
      rw [harg]
      calc
        gaussSq3 x * ((4 : ℝ) ^ (j + 1) * Real.exp (- 4 * u))
            = ((4 : ℝ) ^ (j + 1) * gaussSq3 x) * Real.exp (- 4 * u) := by ring
        _ = (4 * u) * Real.exp (- 4 * u) := by rw [h4u]
    rw [hrew_lhs]
    have hrew_rhs : Real.exp (- (4 : ℝ) ^ j * gaussSq3 x) -
        Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x) =
        Real.exp (- u) - Real.exp (- 4 * u) := by
      have h1 : - (4 : ℝ) ^ j * gaussSq3 x = - u := by dsimp only [u]; ring
      have h2 : - (4 : ℝ) ^ (j + 1) * gaussSq3 x = - 4 * u := by
        calc
          - (4 : ℝ) ^ (j + 1) * gaussSq3 x = - ((4 : ℝ) ^ (j + 1) * gaussSq3 x) := by ring
          _ = - 4 * u := by rw [h4u]; ring
      rw [h1, h2]
    rw [hrew_rhs]
    linarith
  calc
    (∑ j ∈ range N, gaussSq3 x *
        ((4 : ℝ) ^ (j + 1) * Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)))
        ≤ ∑ j ∈ range N, (4 / 3 : ℝ) *
            (Real.exp (- (4 : ℝ) ^ j * gaussSq3 x) -
              Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) :=
          sum_le_sum fun j _ => hterm j
    _ = (4 / 3 : ℝ) * (Real.exp (- (4 : ℝ) ^ 0 * gaussSq3 x) -
          Real.exp (- (4 : ℝ) ^ N * gaussSq3 x)) := by
          rw [← mul_sum,
            Finset.sum_range_sub' (fun j => Real.exp (- (4 : ℝ) ^ j * gaussSq3 x)) N]
    _ ≤ (4 / 3 : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have he0 : Real.exp (- (4 : ℝ) ^ 0 * gaussSq3 x) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : - (4 : ℝ) ^ 0 * gaussSq3 x = - gaussSq3 x := by norm_num
            rw [this]; linarith
          have heN : 0 ≤ Real.exp (- (4 : ℝ) ^ N * gaussSq3 x) := le_of_lt (Real.exp_pos _)
          linarith
    _ = 4 / 3 := mul_one _

lemma pderiv3_dyadicGaussSumA (N : ℕ) (c : Fin 3) (x : Vec3) :
    pderiv3 c (dyadicGaussSumA N) x = - 2 * x c * dyadicGaussSumB N x := by
  induction N with
  | zero =>
    have h0 : dyadicGaussSumA 0 = fun _ => 0 := by ext z; simp [dyadicGaussSumA]
    rw [h0, pderiv3_const]
    simp [dyadicGaussSumB]
  | succ m ih =>
    have hsplitA : dyadicGaussSumA (m + 1) = fun z =>
        dyadicGaussSumA m z + Real.exp (- (4 : ℝ) ^ (m + 1) * gaussSq3 z) := by
      ext z; simp [dyadicGaussSumA, Finset.sum_range_succ]
    have hdA : DifferentiableAt ℝ (dyadicGaussSumA m) x :=
      (contDiff_dyadicGaussSumA (n := 1) m).differentiable one_ne_zero x
    have hdarg : DifferentiableAt ℝ (fun z => (- (4 : ℝ) ^ (m + 1)) * gaussSq3 z) x :=
      (differentiableAt_gaussSq3 x).const_mul _
    have hdterm : DifferentiableAt ℝ
        (fun z => Real.exp (- (4 : ℝ) ^ (m + 1) * gaussSq3 z)) x := by
      simpa [neg_mul] using hdarg.exp
    rw [hsplitA, pderiv3_add c hdA hdterm, ih]
    have hpterm : pderiv3 c (fun z => Real.exp (- (4 : ℝ) ^ (m + 1) * gaussSq3 z)) x =
        - 2 * x c * ((4 : ℝ) ^ (m + 1) * Real.exp (- (4 : ℝ) ^ (m + 1) * gaussSq3 x)) := by
      have hrew : (fun z => Real.exp (- (4 : ℝ) ^ (m + 1) * gaussSq3 z)) =
          fun z => Real.exp ((- (4 : ℝ) ^ (m + 1)) * gaussSq3 z) := by
        ext z; ring_nf
      rw [hrew, pderiv3_exp c hdarg, pderiv3_const_mul c _ (differentiableAt_gaussSq3 x),
        pderiv3_gaussSq3 c x]
      ring
    rw [hpterm]
    unfold dyadicGaussSumB
    rw [Finset.sum_range_succ]
    ring

lemma jacobianMat3_capacitaryDisp3 (N : ℕ) (a : ℝ) (x : Vec3) (m c : Fin 3) :
    jacobianMat3 (capacitaryDisp3 N a) x m c =
      (1 + a * dyadicGaussSumA N x) * (if m = c then 1 else 0) -
        2 * a * dyadicGaussSumB N x * x m * x c := by
  unfold jacobianMat3
  simp only [Matrix.of_apply]
  have hrew : (fun y : Vec3 => capacitaryDisp3 N a y m) =
      fun y : Vec3 => (1 + a * dyadicGaussSumA N y) * y m := by
    ext y; simp [capacitaryDisp3]
  have hdA : DifferentiableAt ℝ (dyadicGaussSumA N) x :=
    (contDiff_dyadicGaussSumA (n := 1) N).differentiable one_ne_zero x
  have hdf : DifferentiableAt ℝ (fun y : Vec3 => 1 + a * dyadicGaussSumA N y) x :=
    (differentiableAt_const (1 : ℝ)).add (hdA.const_mul a)
  rw [hrew, pderiv3_mul c hdf (differentiableAt_coord3 m x),
    pderiv3_add c (f := fun _ => (1 : ℝ)) (g := fun y => a * dyadicGaussSumA N y)
      (differentiableAt_const 1) (hdA.const_mul a),
    pderiv3_const, pderiv3_const_mul c a hdA,
    pderiv3_dyadicGaussSumA N c x, pderiv3_coord3 c m x]
  by_cases hmc : m = c
  · subst hmc; simp; ring
  · have hcm : c ≠ m := Ne.symm hmc
    simp [hmc, hcm]; ring

lemma jacobianMat3_capacitaryDisp3_isSymm (N : ℕ) (a : ℝ) (x : Vec3) :
    (jacobianMat3 (capacitaryDisp3 N a) x).IsSymm := by
  ext m c
  simp only [Matrix.transpose_apply, jacobianMat3_capacitaryDisp3]
  by_cases h : m = c
  · subst h; ring
  · have h' : c ≠ m := fun hcm => h hcm.symm
    simp [h, h']; ring

lemma jacobianMat3_capacitaryDisp3_posDef_of_lower {N : ℕ} {a μ : ℝ} (hμ : 0 < μ)
    (hlower : ∀ x : Vec3,
      μ ≤ (1 + a * dyadicGaussSumA N x) -
        max 0 (2 * a * dyadicGaussSumB N x * gaussSq3 x)) (x : Vec3) :
    (jacobianMat3 (capacitaryDisp3 N a) x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (jacobianMat3 (capacitaryDisp3 N a) x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact jacobianMat3_capacitaryDisp3_isSymm N a x
  refine ⟨hherm, fun v hv => ?_⟩
  have hquad : star v ⬝ᵥ (jacobianMat3 (capacitaryDisp3 N a) x).mulVec v =
      (1 + a * dyadicGaussSumA N x) * (∑ m : Fin 3, (v m) ^ 2) -
        2 * a * dyadicGaussSumB N x * (∑ m : Fin 3, x m * v m) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, jacobianMat3_capacitaryDisp3,
      Fin.sum_univ_three]
    simp; ring
  rw [hquad]
  have hcs : (∑ m : Fin 3, x m * v m) ^ 2 ≤ gaussSq3 x * (∑ m : Fin 3, (v m) ^ 2) := by
    unfold gaussSq3
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0),
      sq_nonneg (x 0 * v 2 - x 2 * v 0),
      sq_nonneg (x 1 * v 2 - x 2 * v 1)]
  have hv_pos : 0 < ∑ m : Fin 3, (v m) ^ 2 := by
    have hex : ∃ m : Fin 3, v m ≠ 0 := by
      by_contra h0; push Not at h0; apply hv; ext m; exact h0 m
    obtain ⟨m₀, hm₀⟩ := hex
    exact sum_pos' (fun m _ => sq_nonneg (v m)) ⟨m₀, mem_univ m₀, sq_pos_of_ne_zero hm₀⟩
  have hterm_le : 2 * a * dyadicGaussSumB N x * (∑ m : Fin 3, x m * v m) ^ 2 ≤
      max 0 (2 * a * dyadicGaussSumB N x * gaussSq3 x) * (∑ m : Fin 3, (v m) ^ 2) := by
    by_cases ha_nn : 0 ≤ 2 * a * dyadicGaussSumB N x
    · calc
        2 * a * dyadicGaussSumB N x * (∑ m : Fin 3, x m * v m) ^ 2
            ≤ 2 * a * dyadicGaussSumB N x * (gaussSq3 x * ∑ m : Fin 3, (v m) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs ha_nn
        _ = (2 * a * dyadicGaussSumB N x * gaussSq3 x) * ∑ m : Fin 3, (v m) ^ 2 := by ring
        _ ≤ max 0 (2 * a * dyadicGaussSumB N x * gaussSq3 x) * ∑ m : Fin 3, (v m) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hv_pos)
    · push Not at ha_nn
      have hneg : 2 * a * dyadicGaussSumB N x * (∑ m : Fin 3, x m * v m) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha_nn) (sq_nonneg _)
      have hnn_rhs : 0 ≤ max 0 (2 * a * dyadicGaussSumB N x * gaussSq3 x) *
          ∑ m : Fin 3, (v m) ^ 2 :=
        mul_nonneg (le_max_left _ _) (le_of_lt hv_pos)
      linarith
  have hhl := hlower x
  nlinarith [mul_pos hμ hv_pos]

/-- Combined base-profile energy for the five dyadic Gaussian perturbation pieces. -/
def capacitaryMaxEnergy3 : ℝ :=
  profileEnergy3 gaussProf0 +
    ∑ c : Fin 3, ∑ d : Fin 3,
      (profileEnergy3 (gaussProf1 c d) + profileEnergy3 (gaussProf2 c d))

/-- Universal constant `C_cap > 0` in the scale-critical `H^{3/2}(ℝ³)` bound for `g_{N,a} - e`. -/
def capacitaryConst3 : ℝ :=
  200000 * (1 + capacitaryMaxEnergy3)

lemma capacitaryMaxEnergy3_nonneg : 0 ≤ capacitaryMaxEnergy3 := by
  unfold capacitaryMaxEnergy3
  refine add_nonneg (profileEnergy3_nonneg _) ?_
  exact sum_nonneg fun c _ => sum_nonneg fun d _ =>
    add_nonneg (profileEnergy3_nonneg _) (profileEnergy3_nonneg _)

lemma capacitaryConst3_pos : 0 < capacitaryConst3 := by
  unfold capacitaryConst3
  have := capacitaryMaxEnergy3_nonneg
  positivity

lemma capacitaryVacuumMetric3_sub_euclid_h32 {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (c d : Fin 3) :
    MemH32_3 (fun x => (capacitaryVacuumMetric3 N a x - euclidMetric3 x) c d) ∧
      h32NormSq3 (fun x => (capacitaryVacuumMetric3 N a x - euclidMetric3 x) c d) ≤
        capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) := by
  let δcd : ℝ := if c = d then 1 else 0
  let F1 : Vec3 → ℝ := fun x => ∑ j ∈ range N, (1 : ℝ) * gaussProf0 (dyadicScale1 j • x)
  let F2 : Vec3 → ℝ := fun x =>
    ∑ p ∈ range N ×ˢ range N, (1 : ℝ) * gaussProf0 (dyadicScale2 p • x)
  let F3 : Vec3 → ℝ := fun x =>
    ∑ j ∈ range N, (1 : ℝ) * gaussProf1 c d (dyadicScale1 j • x)
  let w4 : ℕ × ℕ → ℝ := fun p =>
    (4 : ℝ) ^ (p.2 + 1) / ((4 : ℝ) ^ (p.1 + 1) + (4 : ℝ) ^ (p.2 + 1))
  let F4 : Vec3 → ℝ := fun x =>
    ∑ p ∈ range N ×ˢ range N, w4 p * gaussProf1 c d (dyadicScale2 p • x)
  let w5 : ℕ × ℕ → ℝ := fun p =>
    ((4 : ℝ) ^ (p.1 + 1) * (4 : ℝ) ^ (p.2 + 1)) /
      ((4 : ℝ) ^ (p.1 + 1) + (4 : ℝ) ^ (p.2 + 1)) ^ 2
  let F5 : Vec3 → ℝ := fun x =>
    ∑ p ∈ range N ×ˢ range N, w5 p * gaussProf2 c d (dyadicScale2 p • x)
  have hw4 : ∀ p ∈ range N ×ˢ range N, |w4 p| ≤ 1 := by
    intro p _
    dsimp only [w4]
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 4) (p.1 + 1)]
  have hw5 : ∀ p ∈ range N ×ˢ range N, |w5 p| ≤ 1 := by
    intro p _
    dsimp only [w5]
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg ((4 : ℝ) ^ (p.1 + 1)), sq_nonneg ((4 : ℝ) ^ (p.2 + 1))]
  have hdecomp : (fun x => (capacitaryVacuumMetric3 N a x - euclidMetric3 x) c d) =
      fun x => (2 * a * δcd) * F1 x +
        ((a ^ 2 * δcd) * F2 x +
          ((- 4 * a) * F3 x +
            ((- 4 * a ^ 2) * F4 x + (4 * a ^ 2) * F5 x))) := by
    ext x
    have hgs : ∀ α : ℝ, gaussSq3 (α • x) = α ^ 2 * gaussSq3 x := by
      intro α
      unfold gaussSq3
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp [PiLp.smul_apply]; ring
    have hF1_eq : F1 x = dyadicGaussSumA N x := by
      dsimp only [F1, dyadicGaussSumA, gaussProf0]
      refine sum_congr rfl fun j _ => ?_
      rw [one_mul, hgs (dyadicScale1 j), dyadicScale1_sq j, neg_mul]
    have hF2_eq : F2 x = (dyadicGaussSumA N x) ^ 2 := by
      dsimp only [F2, dyadicGaussSumA, gaussProf0]
      rw [sq, sum_mul, Finset.sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [one_mul, hgs (dyadicScale2 (i, j)), dyadicScale2_sq (i, j), ← Real.exp_add]
      congr 1; ring
    have hF3_eq : F3 x = dyadicGaussSumB N x * x c * x d := by
      dsimp only [F3, dyadicGaussSumB, gaussProf1]
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [one_mul, hgs (dyadicScale1 j)]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hsqj := dyadicScale1_sq j
      have hexpj : - (dyadicScale1 j ^ 2 * gaussSq3 x) = - (4 : ℝ) ^ (j + 1) * gaussSq3 x := by
        rw [hsqj]; ring
      rw [hexpj]
      linear_combination (x c * x d * Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) * hsqj
    have hF4_eq : F4 x = dyadicGaussSumA N x * dyadicGaussSumB N x * x c * x d := by
      dsimp only [F4, w4, dyadicGaussSumA, dyadicGaussSumB, gaussProf1]
      rw [Finset.sum_product, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [hgs (dyadicScale2 (i, j))]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hsq2 := dyadicScale2_sq (i, j)
      have hden_ne : (4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      have hexp2 : - (dyadicScale2 (i, j) ^ 2 * gaussSq3 x) =
          (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) + (- (4 : ℝ) ^ (j + 1) * gaussSq3 x) := by
        rw [hsq2]; ring
      rw [hexp2, Real.exp_add]
      have hrat : (4 : ℝ) ^ (j + 1) / ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) *
          (dyadicScale2 (i, j) * x c * (dyadicScale2 (i, j) * x d)) =
          (4 : ℝ) ^ (j + 1) * x c * x d := by
        calc
          (4 : ℝ) ^ (j + 1) / ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) *
              (dyadicScale2 (i, j) * x c * (dyadicScale2 (i, j) * x d))
              = (4 : ℝ) ^ (j + 1) / ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) *
                  (dyadicScale2 (i, j) ^ 2) * x c * x d := by ring
          _ = (4 : ℝ) ^ (j + 1) * x c * x d := by
                rw [hsq2, div_mul_cancel₀ _ hden_ne]
      calc
        (4 : ℝ) ^ (j + 1) / ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) *
            (dyadicScale2 (i, j) * x c * (dyadicScale2 (i, j) * x d) *
              (Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
               Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)))
            = ((4 : ℝ) ^ (j + 1) / ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) *
                (dyadicScale2 (i, j) * x c * (dyadicScale2 (i, j) * x d))) *
                (Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
                 Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) := by ring
        _ = (4 : ℝ) ^ (j + 1) * x c * x d *
              (Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
               Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) := by rw [hrat]
        _ = Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
              ((4 : ℝ) ^ (j + 1) * Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) *
              x c * x d := by ring
    have hF5_eq : F5 x = (dyadicGaussSumB N x) ^ 2 * gaussSq3 x * x c * x d := by
      dsimp only [F5, w5, dyadicGaussSumB, gaussProf2]
      rw [Finset.sum_product, sq, sum_mul, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, sum_mul, sum_mul, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [hgs (dyadicScale2 (i, j))]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hsq2 := dyadicScale2_sq (i, j)
      have hden_ne : ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) ^ 2 ≠ 0 := by positivity
      have hexp2 : - (dyadicScale2 (i, j) ^ 2 * gaussSq3 x) =
          (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) + (- (4 : ℝ) ^ (j + 1) * gaussSq3 x) := by
        rw [hsq2]; ring
      rw [hexp2, Real.exp_add]
      have hrat : ((4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1)) /
          ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) ^ 2 *
          (dyadicScale2 (i, j) ^ 2 * gaussSq3 x * (dyadicScale2 (i, j) * x c) *
            (dyadicScale2 (i, j) * x d)) =
          (4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1) * gaussSq3 x * x c * x d := by
        calc
          ((4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1)) /
              ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) ^ 2 *
              (dyadicScale2 (i, j) ^ 2 * gaussSq3 x * (dyadicScale2 (i, j) * x c) *
                (dyadicScale2 (i, j) * x d))
              = ((4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1)) /
                  ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) ^ 2 *
                  ((dyadicScale2 (i, j) ^ 2) ^ 2) * gaussSq3 x * x c * x d := by ring
          _ = (4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1) * gaussSq3 x * x c * x d := by
                rw [hsq2, div_mul_cancel₀ _ hden_ne]
      calc
        ((4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1)) /
            ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) ^ 2 *
            (dyadicScale2 (i, j) ^ 2 * gaussSq3 x * (dyadicScale2 (i, j) * x c) *
              (dyadicScale2 (i, j) * x d) *
              (Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
               Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)))
            = (((4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1)) /
                ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (j + 1)) ^ 2 *
                (dyadicScale2 (i, j) ^ 2 * gaussSq3 x * (dyadicScale2 (i, j) * x c) *
                  (dyadicScale2 (i, j) * x d))) *
              (Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
               Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) := by ring
        _ = ((4 : ℝ) ^ (i + 1) * (4 : ℝ) ^ (j + 1) * gaussSq3 x * x c * x d) *
              (Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
               Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) := by rw [hrat]
        _ = (4 : ℝ) ^ (i + 1) * Real.exp (- (4 : ℝ) ^ (i + 1) * gaussSq3 x) *
              ((4 : ℝ) ^ (j + 1) * Real.exp (- (4 : ℝ) ^ (j + 1) * gaussSq3 x)) *
              gaussSq3 x * x c * x d := by ring
    rw [hF1_eq, hF2_eq, hF3_eq, hF4_eq, hF5_eq]
    unfold capacitaryVacuumMetric3 euclidMetric3
    simp only [Matrix.sub_apply, Matrix.one_apply, pullbackEuclidMetric3, Matrix.mul_apply,
      Matrix.transpose_apply, jacobianMat3_capacitaryDisp3, gaussSq3, Fin.sum_univ_three, δcd]
    fin_cases c <;> fin_cases d <;> simp <;> ring
  rw [hdecomp]
  have hw1 : ∀ j ∈ range N, |(1 : ℝ)| ≤ 1 := fun _ _ => by norm_num
  have hw2 : ∀ p ∈ range N ×ˢ range N, |(1 : ℝ)| ≤ 1 := fun _ _ => by norm_num
  obtain ⟨hm1, hb1⟩ := h32NormSq3_weighted_scale_sum_le (range N) smoothH2Profile3_gaussProf0
    (fun _ => 1) dyadicScale1 hw1 (fun j _ => one_le_dyadicScale1 j)
  obtain ⟨hm2, hb2⟩ := h32NormSq3_weighted_scale_sum_le (range N ×ˢ range N)
    smoothH2Profile3_gaussProf0 (fun _ => 1) dyadicScale2 hw2 (fun p _ => one_le_dyadicScale2 p)
  obtain ⟨hm3, hb3⟩ := h32NormSq3_weighted_scale_sum_le (range N) (smoothH2Profile3_gaussProf1 c d)
    (fun _ => 1) dyadicScale1 hw1 (fun j _ => one_le_dyadicScale1 j)
  obtain ⟨hm4, hb4⟩ := h32NormSq3_weighted_scale_sum_le (range N ×ˢ range N)
    (smoothH2Profile3_gaussProf1 c d) w4 dyadicScale2 hw4 (fun p _ => one_le_dyadicScale2 p)
  obtain ⟨hm5, hb5⟩ := h32NormSq3_weighted_scale_sum_le (range N ×ˢ range N)
    (smoothH2Profile3_gaussProf2 c d) w5 dyadicScale2 hw5 (fun p _ => one_le_dyadicScale2 p)
  obtain ⟨hmT1, hbT1⟩ := h32NormSq3_const_mul (2 * a * δcd) hm1
  obtain ⟨hmT2, hbT2⟩ := h32NormSq3_const_mul (a ^ 2 * δcd) hm2
  obtain ⟨hmT3, hbT3⟩ := h32NormSq3_const_mul (- 4 * a) hm3
  obtain ⟨hmT4, hbT4⟩ := h32NormSq3_const_mul (- 4 * a ^ 2) hm4
  obtain ⟨hmT5, hbT5⟩ := h32NormSq3_const_mul (4 * a ^ 2) hm5
  obtain ⟨hm45, hb45⟩ := h32NormSq3_add_le hmT4 hmT5
  obtain ⟨hm345, hb345⟩ := h32NormSq3_add_le hmT3 hm45
  obtain ⟨hm2345, hb2345⟩ := h32NormSq3_add_le hmT2 hm345
  obtain ⟨hm_all, hb_all⟩ := h32NormSq3_add_le hmT1 hm2345
  refine ⟨hm_all, ?_⟩
  have hE0 : profileEnergy3 gaussProf0 ≤ capacitaryMaxEnergy3 := by
    unfold capacitaryMaxEnergy3
    have : 0 ≤ ∑ p : Fin 3, ∑ q : Fin 3,
        (profileEnergy3 (gaussProf1 p q) + profileEnergy3 (gaussProf2 p q)) :=
      sum_nonneg fun p _ => sum_nonneg fun q _ =>
        add_nonneg (profileEnergy3_nonneg _) (profileEnergy3_nonneg _)
    linarith
  have hE12 : profileEnergy3 (gaussProf1 c d) + profileEnergy3 (gaussProf2 c d) ≤
      capacitaryMaxEnergy3 := by
    unfold capacitaryMaxEnergy3
    have hsub : profileEnergy3 (gaussProf1 c d) + profileEnergy3 (gaussProf2 c d) ≤
        ∑ p : Fin 3, ∑ q : Fin 3,
          (profileEnergy3 (gaussProf1 p q) + profileEnergy3 (gaussProf2 p q)) := by
      refine le_trans (single_le_sum (f := fun q =>
          profileEnergy3 (gaussProf1 c q) + profileEnergy3 (gaussProf2 c q))
        (fun q _ => add_nonneg (profileEnergy3_nonneg _) (profileEnergy3_nonneg _))
        (mem_univ d)) ?_
      exact single_le_sum (f := fun p => ∑ q : Fin 3,
          (profileEnergy3 (gaussProf1 p q) + profileEnergy3 (gaussProf2 p q)))
        (fun p _ => sum_nonneg fun q _ =>
          add_nonneg (profileEnergy3_nonneg _) (profileEnergy3_nonneg _))
        (mem_univ c)
    linarith [profileEnergy3_nonneg gaussProf0]
  have hE1 : profileEnergy3 (gaussProf1 c d) ≤ capacitaryMaxEnergy3 := by
    linarith [profileEnergy3_nonneg (gaussProf2 c d)]
  have hE2 : profileEnergy3 (gaussProf2 c d) ≤ capacitaryMaxEnergy3 := by
    linarith [profileEnergy3_nonneg (gaussProf1 c d)]
  have hs1 := dyadicScale1_sums_le hN
  have hs2 := dyadicScale2_sums_le hN
  have hδ_sq : δcd ^ 2 ≤ 1 := by
    dsimp only [δcd]; split_ifs <;> norm_num
  have hF1_le : h32NormSq3 F1 ≤ 32 * capacitaryMaxEnergy3 * (N : ℝ) := by
    calc
      h32NormSq3 F1 ≤ 2 * profileEnergy3 gaussProf0 * (16 * (N : ℝ)) :=
        hb1.trans (mul_le_mul_of_nonneg_left hs1
          (mul_nonneg zero_le_two (profileEnergy3_nonneg _)))
      _ ≤ 2 * capacitaryMaxEnergy3 * (16 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0 zero_le_two) (by positivity)
      _ = 32 * capacitaryMaxEnergy3 * (N : ℝ) := by ring
  have hF3_le : h32NormSq3 F3 ≤ 32 * capacitaryMaxEnergy3 * (N : ℝ) := by
    calc
      h32NormSq3 F3 ≤ 2 * profileEnergy3 (gaussProf1 c d) * (16 * (N : ℝ)) :=
        hb3.trans (mul_le_mul_of_nonneg_left hs1
          (mul_nonneg zero_le_two (profileEnergy3_nonneg _)))
      _ ≤ 2 * capacitaryMaxEnergy3 * (16 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 zero_le_two) (by positivity)
      _ = 32 * capacitaryMaxEnergy3 * (N : ℝ) := by ring
  have hF2_le : h32NormSq3 F2 ≤ 274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3 := by
    calc
      h32NormSq3 F2 ≤ 2 * profileEnergy3 gaussProf0 * (137 * (N : ℝ) ^ 3) :=
        hb2.trans (mul_le_mul_of_nonneg_left hs2
          (mul_nonneg zero_le_two (profileEnergy3_nonneg _)))
      _ ≤ 2 * capacitaryMaxEnergy3 * (137 * (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0 zero_le_two) (by positivity)
      _ = 274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3 := by ring
  have hF4_le : h32NormSq3 F4 ≤ 274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3 := by
    calc
      h32NormSq3 F4 ≤ 2 * profileEnergy3 (gaussProf1 c d) * (137 * (N : ℝ) ^ 3) :=
        hb4.trans (mul_le_mul_of_nonneg_left hs2
          (mul_nonneg zero_le_two (profileEnergy3_nonneg _)))
      _ ≤ 2 * capacitaryMaxEnergy3 * (137 * (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 zero_le_two) (by positivity)
      _ = 274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3 := by ring
  have hF5_le : h32NormSq3 F5 ≤ 274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3 := by
    calc
      h32NormSq3 F5 ≤ 2 * profileEnergy3 (gaussProf2 c d) * (137 * (N : ℝ) ^ 3) :=
        hb5.trans (mul_le_mul_of_nonneg_left hs2
          (mul_nonneg zero_le_two (profileEnergy3_nonneg _)))
      _ ≤ 2 * capacitaryMaxEnergy3 * (137 * (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 zero_le_two) (by positivity)
      _ = 274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3 := by ring
  have hT1_le : h32NormSq3 (fun x => (2 * a * δcd) * F1 x) ≤
      128 * capacitaryMaxEnergy3 * ((N : ℝ) * a ^ 2) := by
    rw [hbT1]
    have hcoeff : (2 * a * δcd) ^ 2 ≤ 4 * a ^ 2 := by
      calc
        (2 * a * δcd) ^ 2 = (4 * a ^ 2) * δcd ^ 2 := by ring
        _ ≤ (4 * a ^ 2) * 1 := mul_le_mul_of_nonneg_left hδ_sq (by positivity)
        _ = 4 * a ^ 2 := mul_one _
    have hF1_nn : 0 ≤ h32NormSq3 F1 :=
      integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)
    calc
      (2 * a * δcd) ^ 2 * h32NormSq3 F1
          ≤ (4 * a ^ 2) * (32 * capacitaryMaxEnergy3 * (N : ℝ)) :=
            mul_le_mul hcoeff hF1_le hF1_nn (by positivity)
      _ = 128 * capacitaryMaxEnergy3 * ((N : ℝ) * a ^ 2) := by ring
  have hT2_le : h32NormSq3 (fun x => (a ^ 2 * δcd) * F2 x) ≤
      274 * capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) := by
    rw [hbT2]
    have hcoeff : (a ^ 2 * δcd) ^ 2 ≤ a ^ 4 := by
      calc
        (a ^ 2 * δcd) ^ 2 = a ^ 4 * δcd ^ 2 := by ring
        _ ≤ a ^ 4 * 1 := mul_le_mul_of_nonneg_left hδ_sq (by positivity)
        _ = a ^ 4 := mul_one _
    have hF2_nn : 0 ≤ h32NormSq3 F2 :=
      integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)
    calc
      (a ^ 2 * δcd) ^ 2 * h32NormSq3 F2
          ≤ a ^ 4 * (274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3) :=
            mul_le_mul hcoeff hF2_le hF2_nn (by positivity)
      _ = 274 * capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) := by ring
  have hT3_le : h32NormSq3 (fun x => (- 4 * a) * F3 x) ≤
      512 * capacitaryMaxEnergy3 * ((N : ℝ) * a ^ 2) := by
    rw [hbT3]
    calc
      (- 4 * a) ^ 2 * h32NormSq3 F3
          ≤ (16 * a ^ 2) * (32 * capacitaryMaxEnergy3 * (N : ℝ)) := by
            have : (- 4 * a) ^ 2 = 16 * a ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hF3_le (by positivity)
      _ = 512 * capacitaryMaxEnergy3 * ((N : ℝ) * a ^ 2) := by ring
  have hT4_le : h32NormSq3 (fun x => (- 4 * a ^ 2) * F4 x) ≤
      4384 * capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) := by
    rw [hbT4]
    calc
      (- 4 * a ^ 2) ^ 2 * h32NormSq3 F4
          ≤ (16 * a ^ 4) * (274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3) := by
            have : (- 4 * a ^ 2) ^ 2 = 16 * a ^ 4 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hF4_le (by positivity)
      _ = 4384 * capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) := by ring
  have hT5_le : h32NormSq3 (fun x => (4 * a ^ 2) * F5 x) ≤
      4384 * capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) := by
    rw [hbT5]
    calc
      (4 * a ^ 2) ^ 2 * h32NormSq3 F5
          ≤ (16 * a ^ 4) * (274 * capacitaryMaxEnergy3 * (N : ℝ) ^ 3) := by
            have : (4 * a ^ 2) ^ 2 = 16 * a ^ 4 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hF5_le (by positivity)
      _ = 4384 * capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) := by ring
  unfold capacitaryConst3
  have hNa2_nn : 0 ≤ (N : ℝ) * a ^ 2 := by positivity
  have hN3a4_nn : 0 ≤ (N : ℝ) ^ 3 * a ^ 4 := by positivity
  have hE_nn := capacitaryMaxEnergy3_nonneg
  have hX_le : capacitaryMaxEnergy3 * ((N : ℝ) * a ^ 2) ≤
      (1 + capacitaryMaxEnergy3) * ((N : ℝ) * a ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hNa2_nn
  have hY_le : capacitaryMaxEnergy3 * ((N : ℝ) ^ 3 * a ^ 4) ≤
      (1 + capacitaryMaxEnergy3) * ((N : ℝ) ^ 3 * a ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hN3a4_nn
  have h1E_nn : 0 ≤ 1 + capacitaryMaxEnergy3 := by linarith
  have hRHS1 : 0 ≤ (1 + capacitaryMaxEnergy3) * ((N : ℝ) * a ^ 2) :=
    mul_nonneg h1E_nn hNa2_nn
  have hRHS2 : 0 ≤ (1 + capacitaryMaxEnergy3) * ((N : ℝ) ^ 3 * a ^ 4) :=
    mul_nonneg h1E_nn hN3a4_nn
  linarith [hb_all, hb2345, hb345, hb45, hT1_le, hT2_le, hT3_le, hT4_le, hT5_le,
    hX_le, hY_le, hRHS1, hRHS2]

lemma capacitaryVacuumMetric3_at_origin (N : ℕ) (a : ℝ) :
    capacitaryVacuumMetric3 N a 0 =
      ((1 + (N : ℝ) * a) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hg0 : gaussSq3 0 = 0 := by simp [gaussSq3]
  have hA0 : dyadicGaussSumA N 0 = (N : ℝ) := by
    simp [dyadicGaussSumA, hg0]
  have hJ0 : jacobianMat3 (capacitaryDisp3 N a) 0 =
      (1 + (N : ℝ) * a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext m c
    rw [jacobianMat3_capacitaryDisp3, hA0]
    simp [Matrix.one_apply, mul_comm a (N : ℝ)]
  unfold capacitaryVacuumMetric3 pullbackEuclidMetric3
  rw [hJ0, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← sq]

/-- **Global `C^∞(ℝ³)` 3D Einstein vacuum `H^{3/2}(ℝ³)` metric blow-up theorem.**
For every `ε > 0` and every `M : ℝ`, there exists a smooth (`C^∞(ℝ³)`) globally positive-definite
Riemannian metric `g` on `ℝ³` such that `(g, 0)` solves the exact nonlinear 3D Einstein vacuum
constraint equations globally on `ℝ³`, `‖g - e‖_{H^{3/2}(ℝ³)}² < ε²`, and yet `g(0)_{00} > M`.
Consequently, in un-gauged Cartesian coordinates on `ℝ³`, `H^{3/2}(ℝ³)` smallness of a 3D vacuum
initial data set does not control `‖g‖_{L^∞}`. -/
theorem capacitary_vacuum_h32_unbounded_metric {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ g : Sym2Field3,
      (∀ c d : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω) (fun x => g x c d)) ∧
      (∀ x : Vec3, (g x).PosDef) ∧
      SatisfiesVacuumConstraints3 g zeroTensor3 Set.univ ∧
      (∀ c d : Fin 3, MemH32_3 (fun x => (g x - euclidMetric3 x) c d)) ∧
      (∑ c : Fin 3, ∑ d : Fin 3,
        h32NormSq3 (fun x => (g x - euclidMetric3 x) c d) < ε ^ 2) ∧
      M < g 0 0 0 := by
  have hC_pos : 0 < capacitaryConst3 := capacitaryConst3_pos
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 6 (max (|M| + 1) (18 * capacitaryConst3 / ε ^ 2)))
  have hm_ge6 : 6 ≤ m₀ := by
    have : (6 : ℝ) < (m₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm₀
    exact_mod_cast le_of_lt this
  have hm_pos : 0 < (m₀ : ℝ) := by positivity
  have hm_ne : (m₀ : ℝ) ≠ 0 := ne_of_gt hm_pos
  let N : ℕ := m₀ ^ 8
  have hN_ge1 : 1 ≤ N := Nat.one_le_pow 8 m₀ (by omega)
  let a : ℝ := ((m₀ : ℝ) ^ 7)⁻¹
  have ha_nn : 0 ≤ a := by positivity
  have ha_le : a ≤ 3 / 16 := by
    dsimp only [a]
    have hm6 : (6 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm_ge6
    have hp7 : (6 : ℝ) ^ 7 ≤ (m₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hm6 7
    refine le_trans (inv_anti₀ (by positivity) hp7) ?_
    norm_num
  let g : Sym2Field3 := capacitaryVacuumMetric3 N a
  have hJ_pos : ∀ x : Vec3, (jacobianMat3 (capacitaryDisp3 N a) x).PosDef := by
    refine jacobianMat3_capacitaryDisp3_posDef_of_lower (μ := 1 / 2) (by norm_num) (fun x => ?_)
    have hA_nn := (dyadicGaussSumA_bounds N x).1
    have hB_nn := dyadicGaussSumB_nonneg N x
    have ht_nn := gaussSq3_nonneg x
    have hBt_le := gaussSq3_mul_dyadicGaussSumB_le N x
    have h2aBt_nn : 0 ≤ 2 * a * dyadicGaussSumB N x * gaussSq3 x := by positivity
    rw [max_eq_right h2aBt_nn]
    have h2aBt_le : 2 * a * dyadicGaussSumB N x * gaussSq3 x ≤ 1 / 2 := by
      calc
        2 * a * dyadicGaussSumB N x * gaussSq3 x
            = (2 * a) * (gaussSq3 x * dyadicGaussSumB N x) := by ring
        _ ≤ (2 * (3 / 16 : ℝ)) * (4 / 3 : ℝ) :=
              mul_le_mul (by linarith) hBt_le (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    nlinarith
  refine ⟨g, fun c d => ?_, fun x => pullbackEuclidMetric3_posDef
      (jacobianMat3_capacitaryDisp3_isSymm N a x) (hJ_pos x),
    satisfiesVacuumConstraints3_pullbackEuclidMetric3
      (fun m => contDiff_capacitaryDisp3_coord N a m)
      (jacobianMat3_capacitaryDisp3_isSymm N a) hJ_pos,
    fun c d => (capacitaryVacuumMetric3_sub_euclid_h32 hN_ge1 a c d).1,
    ?_, ?_⟩
  · have hrew : (fun x => g x c d) = fun x =>
        ∑ m : Fin 3, jacobianMat3 (capacitaryDisp3 N a) x m c *
          jacobianMat3 (capacitaryDisp3 N a) x m d := by
      ext x; exact pullbackEuclidMetric3_apply _ x c d
    rw [hrew]
    refine ContDiff.sum fun m _ => ?_
    have hjc : ∀ q : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω)
        (fun x => jacobianMat3 (capacitaryDisp3 N a) x m q) := by
      intro q
      have hj_eq : (fun x => jacobianMat3 (capacitaryDisp3 N a) x m q) = fun x =>
          (1 + a * dyadicGaussSumA N x) * (if m = q then 1 else 0) -
            2 * a * dyadicGaussSumB N x * x m * x q := by
        ext x; exact jacobianMat3_capacitaryDisp3 N a x m q
      rw [hj_eq]
      exact ((contDiff_const.add (contDiff_const.mul (contDiff_dyadicGaussSumA N))).mul
        contDiff_const).sub
        ((((contDiff_const.mul (contDiff_dyadicGaussSumB N)).mul (contDiff_coord3 m)).mul
          (contDiff_coord3 q)))
    exact (hjc c).mul (hjc d)
  · have hsum_le : (∑ c : Fin 3, ∑ d : Fin 3,
        h32NormSq3 (fun x => (g x - euclidMetric3 x) c d)) ≤
        9 * capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) := by
      calc
        (∑ c : Fin 3, ∑ d : Fin 3,
            h32NormSq3 (fun x => (g x - euclidMetric3 x) c d))
            ≤ ∑ _c : Fin 3, ∑ _d : Fin 3,
                capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) :=
              sum_le_sum fun c _ => sum_le_sum fun d _ =>
                (capacitaryVacuumMetric3_sub_euclid_h32 hN_ge1 a c d).2
        _ = 9 * capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) := by
              simp; ring
    have hN_cast : (N : ℝ) = (m₀ : ℝ) ^ 8 := by dsimp only [N]; norm_cast
    have hsmall_alg : (N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4 =
        ((m₀ : ℝ) ^ 6)⁻¹ + ((m₀ : ℝ) ^ 4)⁻¹ := by
      rw [hN_cast]; dsimp only [a]
      field_simp [hm_ne]
    have hm_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by
      have hm6 : (6 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm_ge6
      linarith
    have hinv6 : ((m₀ : ℝ) ^ 6)⁻¹ ≤ (m₀ : ℝ)⁻¹ :=
      inv_anti₀ hm_pos (by exact le_self_pow₀ hm_ge1 (by omega))
    have hinv4 : ((m₀ : ℝ) ^ 4)⁻¹ ≤ (m₀ : ℝ)⁻¹ :=
      inv_anti₀ hm_pos (by exact le_self_pow₀ hm_ge1 (by omega))
    have hm_gt_eps : 18 * capacitaryConst3 / ε ^ 2 < (m₀ : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
    have h18_lt : 18 * capacitaryConst3 * (m₀ : ℝ)⁻¹ < ε ^ 2 := by
      have h1 : 18 * capacitaryConst3 < (m₀ : ℝ) * ε ^ 2 := by
        rwa [div_lt_iff₀ (sq_pos_of_pos hε)] at hm_gt_eps
      rw [← mul_lt_mul_iff_left₀ hm_pos]
      calc
        (18 * capacitaryConst3 * (m₀ : ℝ)⁻¹) * (m₀ : ℝ)
            = 18 * capacitaryConst3 := by field_simp [hm_ne]
        _ < (m₀ : ℝ) * ε ^ 2 := h1
        _ = ε ^ 2 * (m₀ : ℝ) := mul_comm _ _
    rw [hsmall_alg] at hsum_le
    have hsum_le2 : 9 * capacitaryConst3 * (((m₀ : ℝ) ^ 6)⁻¹ + ((m₀ : ℝ) ^ 4)⁻¹) ≤
        18 * capacitaryConst3 * (m₀ : ℝ)⁻¹ := by
      have : ((m₀ : ℝ) ^ 6)⁻¹ + ((m₀ : ℝ) ^ 4)⁻¹ ≤ 2 * (m₀ : ℝ)⁻¹ := by linarith
      calc
        9 * capacitaryConst3 * (((m₀ : ℝ) ^ 6)⁻¹ + ((m₀ : ℝ) ^ 4)⁻¹)
            ≤ 9 * capacitaryConst3 * (2 * (m₀ : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left this (by positivity)
        _ = 18 * capacitaryConst3 * (m₀ : ℝ)⁻¹ := by ring
    linarith [hsum_le, hsum_le2, h18_lt]
  · dsimp only [g]
    rw [capacitaryVacuumMetric3_at_origin]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hN_cast : (N : ℝ) = (m₀ : ℝ) ^ 8 := by dsimp only [N]; norm_cast
    have hNa : (N : ℝ) * a = (m₀ : ℝ) := by
      rw [hN_cast]; dsimp only [a]; field_simp [hm_ne]
    rw [hNa]
    have hm_gt_M : |M| + 1 < (m₀ : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
    have hM_le_abs : M ≤ |M| := le_abs_self M
    nlinarith [abs_nonneg M]

/-- **Global `C^∞(ℝ³)` 3D Einstein vacuum `H^{3/2}(ℝ³)` elliptic inverse-degeneration theorem.**
For every `ε > 0` and every `M > 0`, there exists a smooth (`C^∞(ℝ³)`) globally positive-definite
Riemannian metric `g` on `ℝ³` with uniform pointwise bound `frobNormSq3 (g x) ≤ 20736` such that
`(g, 0)` solves the exact nonlinear 3D Einstein vacuum constraint equations globally on `ℝ³`,
`‖g - e‖_{H^{3/2}(ℝ³)}² < ε²`, and yet `g(0)_{00} < M⁻¹` and `(g(0)⁻¹)_{00} > M`. Consequently,
even under a uniform global `L^∞` upper bound on `g` and exact 3D vacuum constraints,
`H^{3/2}(ℝ³)` smallness of `g - e` cannot prevent arbitrarily severe degeneration of `g⁻¹`. -/
theorem capacitary_vacuum_h32_inverse_degeneration {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ g : Sym2Field3,
      (∀ c d : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω) (fun x => g x c d)) ∧
      (∀ x : Vec3, (g x).PosDef) ∧
      (∀ x : Vec3, frobNormSq3 (g x) ≤ 20736) ∧
      SatisfiesVacuumConstraints3 g zeroTensor3 Set.univ ∧
      (∀ c d : Fin 3, MemH32_3 (fun x => (g x - euclidMetric3 x) c d)) ∧
      (∑ c : Fin 3, ∑ d : Fin 3,
        h32NormSq3 (fun x => (g x - euclidMetric3 x) c d) < ε ^ 2) ∧
      g 0 0 0 < M⁻¹ ∧
      M < (g 0)⁻¹ 0 0 := by
  let lam : ℝ := (2 + M)⁻¹
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_lt1 : lam < 1 := by
    dsimp only [lam]
    rw [inv_lt_one_iff₀]
    right; linarith
  have hC_pos : 0 < capacitaryConst3 := capacitaryConst3_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (18 * capacitaryConst3 / ε ^ 2))
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast le_of_lt this
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  let a : ℝ := - (1 - lam) / (N : ℝ)
  have ha_nonpos : a ≤ 0 := by
    dsimp only [a]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hN_pos)
  have ha_ge_neg1 : -1 ≤ a := by
    dsimp only [a]
    rw [le_div_iff₀ hN_pos]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
    nlinarith
  let g : Sym2Field3 := capacitaryVacuumMetric3 N a
  have hJ_pos : ∀ x : Vec3, (jacobianMat3 (capacitaryDisp3 N a) x).PosDef := by
    refine jacobianMat3_capacitaryDisp3_posDef_of_lower hlam_pos fun x => ?_
    obtain ⟨hA_nn, hA_leN⟩ := dyadicGaussSumA_bounds N x
    have hB_nn := dyadicGaussSumB_nonneg N x
    have ht_nn := gaussSq3_nonneg x
    have h2aBt_np : 2 * a * dyadicGaussSumB N x * gaussSq3 x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hB_nn) ht_nn
    rw [max_eq_left h2aBt_np, sub_zero]
    have haA : (N : ℝ) * a ≤ a * dyadicGaussSumA N x := by nlinarith
    have hNa : (N : ℝ) * a = - (1 - lam) := by
      dsimp only [a]; field_simp [hN_ne]
    linarith
  refine ⟨g, fun c d => ?_, fun x => pullbackEuclidMetric3_posDef
      (jacobianMat3_capacitaryDisp3_isSymm N a x) (hJ_pos x),
    fun x => ?_,
    satisfiesVacuumConstraints3_pullbackEuclidMetric3
      (fun m => contDiff_capacitaryDisp3_coord N a m)
      (jacobianMat3_capacitaryDisp3_isSymm N a) hJ_pos,
    fun c d => (capacitaryVacuumMetric3_sub_euclid_h32 hN_ge1 a c d).1,
    ?_, ?_, ?_⟩
  · have hrew : (fun x => g x c d) = fun x =>
        ∑ m : Fin 3, jacobianMat3 (capacitaryDisp3 N a) x m c *
          jacobianMat3 (capacitaryDisp3 N a) x m d := by
      ext x; exact pullbackEuclidMetric3_apply _ x c d
    rw [hrew]
    refine ContDiff.sum fun m _ => ?_
    have hjc : ∀ q : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω)
        (fun x => jacobianMat3 (capacitaryDisp3 N a) x m q) := by
      intro q
      have hj_eq : (fun x => jacobianMat3 (capacitaryDisp3 N a) x m q) = fun x =>
          (1 + a * dyadicGaussSumA N x) * (if m = q then 1 else 0) -
            2 * a * dyadicGaussSumB N x * x m * x q := by
        ext x; exact jacobianMat3_capacitaryDisp3 N a x m q
      rw [hj_eq]
      exact ((contDiff_const.add (contDiff_const.mul (contDiff_dyadicGaussSumA N))).mul
        contDiff_const).sub
        ((((contDiff_const.mul (contDiff_dyadicGaussSumB N)).mul (contDiff_coord3 m)).mul
          (contDiff_coord3 q)))
    exact (hjc c).mul (hjc d)
  · have hJ_le : ∀ m c : Fin 3, |jacobianMat3 (capacitaryDisp3 N a) x m c| ≤ 4 := by
      intro m c
      rw [jacobianMat3_capacitaryDisp3]
      obtain ⟨hA_nn, hA_leN⟩ := dyadicGaussSumA_bounds N x
      have hB_nn := dyadicGaussSumB_nonneg N x
      have hBt_le := gaussSq3_mul_dyadicGaussSumB_le N x
      have hxc_le := abs_mul_le_gaussSq3 x m c
      have hNa : (N : ℝ) * a = - (1 - lam) := by
        dsimp only [a]; field_simp [hN_ne]
      have h1aA_pos : 0 < 1 + a * dyadicGaussSumA N x := by nlinarith
      have h1aA_le1 : 1 + a * dyadicGaussSumA N x ≤ 1 := by nlinarith
      have hpart1 : |(1 + a * dyadicGaussSumA N x) * (if m = c then 1 else 0)| ≤ 1 := by
        split_ifs <;> simp [abs_of_pos h1aA_pos, h1aA_le1]
      have hpart2 : |2 * a * dyadicGaussSumB N x * x m * x c| ≤ 3 := by
        have habs_a : |a| ≤ 1 := abs_le.mpr ⟨ha_ge_neg1, le_trans ha_nonpos zero_le_one⟩
        have hrew2 : 2 * a * dyadicGaussSumB N x * x m * x c =
            (2 * a) * (dyadicGaussSumB N x * (x m * x c)) := by ring
        rw [hrew2, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hB_nn]
        have hBmc : dyadicGaussSumB N x * |x m * x c| ≤ 4 / 3 := by
          calc
            dyadicGaussSumB N x * |x m * x c|
                ≤ dyadicGaussSumB N x * gaussSq3 x :=
                  mul_le_mul_of_nonneg_left hxc_le hB_nn
            _ = gaussSq3 x * dyadicGaussSumB N x := mul_comm _ _
            _ ≤ 4 / 3 := hBt_le
        have haBmc : |a| * (dyadicGaussSumB N x * |x m * x c|) ≤ 4 / 3 := by
          calc
            |a| * (dyadicGaussSumB N x * |x m * x c|) ≤ 1 * (4 / 3 : ℝ) :=
              mul_le_mul habs_a hBmc (by positivity) zero_le_one
            _ = 4 / 3 := one_mul _
        linarith
      calc
        |(1 + a * dyadicGaussSumA N x) * (if m = c then 1 else 0) -
            2 * a * dyadicGaussSumB N x * x m * x c|
            ≤ |(1 + a * dyadicGaussSumA N x) * (if m = c then 1 else 0)| +
                |2 * a * dyadicGaussSumB N x * x m * x c| := abs_sub _ _
        _ ≤ 4 := by linarith
    have hg_entry : ∀ c d : Fin 3, |g x c d| ≤ 48 := by
      intro c d
      dsimp only [g, capacitaryVacuumMetric3]
      rw [pullbackEuclidMetric3_apply]
      calc
        |∑ m : Fin 3, pderiv3 c (fun y => capacitaryDisp3 N a y m) x *
            pderiv3 d (fun y => capacitaryDisp3 N a y m) x|
            ≤ ∑ m : Fin 3, |jacobianMat3 (capacitaryDisp3 N a) x m c *
                jacobianMat3 (capacitaryDisp3 N a) x m d| := by
              simpa [jacobianMat3] using
                (Finset.abs_sum_le_sum_abs
                  (fun m : Fin 3 => pderiv3 c (fun y => capacitaryDisp3 N a y m) x *
                    pderiv3 d (fun y => capacitaryDisp3 N a y m) x) univ)
        _ ≤ ∑ _m : Fin 3, ((4 : ℝ) * 4) := by
              refine sum_le_sum fun m _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hJ_le m c) (hJ_le m d) (abs_nonneg _) (by norm_num)
        _ = 48 := by simp; norm_num
    unfold frobNormSq3
    calc
      (∑ c : Fin 3, ∑ d : Fin 3, (g x c d) ^ 2)
          ≤ ∑ _c : Fin 3, ∑ _d : Fin 3, (48 : ℝ) ^ 2 := by
            refine sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_entry c d) 2
      _ = 20736 := by simp; norm_num
  · have hsum_le : (∑ c : Fin 3, ∑ d : Fin 3,
        h32NormSq3 (fun x => (g x - euclidMetric3 x) c d)) ≤
        9 * capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) := by
      calc
        (∑ c : Fin 3, ∑ d : Fin 3,
            h32NormSq3 (fun x => (g x - euclidMetric3 x) c d))
            ≤ ∑ _c : Fin 3, ∑ _d : Fin 3,
                capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) :=
              sum_le_sum fun c _ => sum_le_sum fun d _ =>
                (capacitaryVacuumMetric3_sub_euclid_h32 hN_ge1 a c d).2
        _ = 9 * capacitaryConst3 * ((N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4) := by
              simp; ring
    have halg : (N : ℝ) * a ^ 2 + (N : ℝ) ^ 3 * a ^ 4 =
        ((1 - lam) ^ 2 + (1 - lam) ^ 4) * (N : ℝ)⁻¹ := by
      dsimp only [a]; field_simp [hN_ne]
    have h1lam : (1 - lam) ^ 2 + (1 - lam) ^ 4 ≤ 2 := by
      have h01 : 0 < 1 - lam ∧ 1 - lam < 1 := ⟨by linarith, by linarith⟩
      have hs2 : (1 - lam) ^ 2 ≤ 1 := by nlinarith
      have hs4 : (1 - lam) ^ 4 ≤ 1 := by nlinarith
      linarith
    have hN_eps : 18 * capacitaryConst3 / ε ^ 2 < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hN_gt
    have h18_lt : 18 * capacitaryConst3 * (N : ℝ)⁻¹ < ε ^ 2 := by
      have h1 : 18 * capacitaryConst3 < (N : ℝ) * ε ^ 2 := by
        rwa [div_lt_iff₀ (sq_pos_of_pos hε)] at hN_eps
      rw [← mul_lt_mul_iff_left₀ hN_pos]
      calc
        (18 * capacitaryConst3 * (N : ℝ)⁻¹) * (N : ℝ)
            = 18 * capacitaryConst3 := by field_simp [hN_ne]
        _ < (N : ℝ) * ε ^ 2 := h1
        _ = ε ^ 2 * (N : ℝ) := mul_comm _ _
    rw [halg] at hsum_le
    have hprod_le : 9 * capacitaryConst3 * (((1 - lam) ^ 2 + (1 - lam) ^ 4) * (N : ℝ)⁻¹) ≤
        18 * capacitaryConst3 * (N : ℝ)⁻¹ := by
      calc
        9 * capacitaryConst3 * (((1 - lam) ^ 2 + (1 - lam) ^ 4) * (N : ℝ)⁻¹)
            ≤ 9 * capacitaryConst3 * (2 * (N : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1lam (inv_nonneg.mpr (le_of_lt hN_pos)))
                (by positivity)
        _ = 18 * capacitaryConst3 * (N : ℝ)⁻¹ := by ring
    linarith [hsum_le, hprod_le, h18_lt]
  · dsimp only [g]
    rw [capacitaryVacuumMetric3_at_origin]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hNa : 1 + (N : ℝ) * a = lam := by
      dsimp only [a]; field_simp [hN_ne]; ring
    rw [hNa]
    dsimp only [lam]
    rw [inv_pow]
    exact inv_strictAnti₀ hM (by nlinarith)
  · have hg0 : g 0 = (lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      dsimp only [g]
      rw [capacitaryVacuumMetric3_at_origin]
      have hNa : 1 + (N : ℝ) * a = lam := by
        dsimp only [a]; field_simp [hN_ne]; ring
      rw [hNa]
    have hginv0 : (g 0)⁻¹ = ((lam ^ 2)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hg0, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hlam_pos)), one_smul]
    rw [hginv0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    dsimp only [lam]
    rw [inv_pow, inv_inv]
    nlinarith

end TruthMines.VacuumTrappedSurfaces
