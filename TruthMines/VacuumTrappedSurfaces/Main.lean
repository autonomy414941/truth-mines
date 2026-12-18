module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.MetricSpace.Bounded
public import TruthMines.VacuumTrappedSurfaces.SobolevEndpoint

/-!
# Conditional scale-critical 3D Einstein vacuum trapped-surface exclusion without symmetry

This module proves conditional scale-critical trapped-surface exclusion theorems without symmetry
assumptions for three-dimensional Einstein vacuum initial data sets `(g, k)`, motivated by the
low-regularity `H^{3/2} × H^{1/2}` vacuum trapped-surface question discussed by Jonathan Luk and
Georgios Moschidis in *On the non-existence of trapped surfaces under low-regularity bounds*,
*Pure and Applied Mathematics Quarterly* **20** (2024), no. 4, 1511–1531 (`arXiv:2204.09855v3`,
Section 1, pp. 1–3):

* `no_trapped_surface_vacuum_w13_l3`: conditional on pointwise `L^∞` metric proximity
  `∀ x ∈ Ω, frobNormSq3 (g x - euclidMetric3 x) ≤ ε₀(Λ)²` in Cartesian coordinates and quantitative
  scale-invariant `C²` collar regularity `UniformC2DomainSurface3 S Ω Λ` (`Λ ≥ 1`), there exists an
  explicit threshold `ε₀(Λ) = vacuumW13Threshold3 Λ > 0` such that no compact `C²` closed
  `2`-surface `S ⊆ Ω` of arbitrary genus (with no convexity or star-shapedness assumption) can be
  trapped in any `C² × C¹` solution `(g, k)` of the 3D Einstein vacuum constraint equations on `Ω`
  with `‖∇g‖_{L³(Ω)}³ ≤ ε₀(Λ)³` and `‖k‖_{L³(Ω)}³ ≤ ε₀(Λ)³`.
* `no_trapped_surface_vacuum_gradL2DotH12_l2DotH12`: global conditional exclusion on `ℝ³` under
  pointwise `L^∞` metric proximity, `UniformC2DomainSurface3 S Set.univ Λ`, and small homogeneous
  `Ḣ^{1/2}(ℝ³)` seminorms for `∂_m g_{ab} ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)` and
  `k_{ab} ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)` (requiring no `L²(ℝ³)` membership on `g - e` itself, hence
  admitting `O(|x|⁻¹)` asymptotically flat decay).
* `no_trapped_surface_vacuum_l2DotH32_l2DotH12` and `no_trapped_surface_vacuum_h32_h12`: global
  conditional exclusions on `ℝ³` under pointwise `L^∞` metric proximity and
  `UniformC2DomainSurface3 S Set.univ Λ` for `L²(ℝ³)` data with small homogeneous
  `Ḣ^{3/2}(ℝ³) × Ḣ^{1/2}(ℝ³)` seminorms and for inhomogeneous `H^{3/2}(ℝ³) × H^{1/2}(ℝ³)` data.
* `no_trapped_roundSphere_vacuum_gradL2DotH12_l2DotH12`,
  `no_trapped_roundSphere_vacuum_l2DotH32_l2DotH12`, and
  `no_trapped_roundSphere_vacuum_h32_h12`: all-centers, all-radii (`x₀ ∈ ℝ³`, `R > 0`) round
  `2`-sphere exclusions conditional on pointwise `L^∞` metric proximity, with a single universal
  threshold `vacuumH32Threshold3 roundSphereShapeConst3 > 0` independent of `(x₀, R)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Quantitative `3 × 3` matrix inverse & projector perturbation bounds -/

lemma entry_abs_le_of_frobNormSq3_le {M : Matrix (Fin 3) (Fin 3) ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hf : frobNormSq3 M ≤ η ^ 2) (i j : Fin 3) :
    |M i j| ≤ η := by
  have h1 : (M i j) ^ 2 ≤ ∑ b : Fin 3, (M i b) ^ 2 :=
    single_le_sum (fun b _ => sq_nonneg (M i b)) (mem_univ j)
  have h2 : ∑ b : Fin 3, (M i b) ^ 2 ≤ frobNormSq3 M :=
    single_le_sum (f := fun a => ∑ b : Fin 3, (M a b) ^ 2)
      (fun a _ => sum_nonneg fun b _ => sq_nonneg (M a b)) (mem_univ i)
  have hsq : |M i j| ^ 2 ≤ η ^ 2 := by
    rw [sq_abs]
    exact (h1.trans h2).trans hf
  nlinarith [abs_nonneg (M i j)]

lemma matrix_near_one_inv_bounds3 {M : Matrix (Fin 3) (Fin 3) ℝ} {η : ℝ}
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 200)
    (hM : ∀ i j : Fin 3, |(M - 1) i j| ≤ η) :
    1 / 2 ≤ M.det ∧
      |M.det - 1| ≤ 8 * η ∧
      (∀ i j : Fin 3, |(M⁻¹ - 1) i j| ≤ 24 * η) ∧
      (∀ i j : Fin 3, |M⁻¹ i j| ≤ 2) ∧
      (∀ v : Fin 3 → ℝ,
        (1 / 2 : ℝ) * (∑ p : Fin 3, (v p) ^ 2) ≤
          ∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * v a * v b) := by
  have hη_le10 : η ≤ 1 / 10 := by linarith
  let e : Fin 3 → Fin 3 → ℝ := fun i j => (M - 1) i j
  have hMe : ∀ i j : Fin 3, M i j = (if i = j then 1 else 0) + e i j := by
    intro i j
    dsimp only [e]
    simp [Matrix.one_apply]
  have he : ∀ i j : Fin 3, |e i j| ≤ η := hM
  have he10 : ∀ i j : Fin 3, |e i j| ≤ 1 / 10 := fun i j => (he i j).trans hη_le10
  have hdet_sub : |M.det - 1| ≤ 8 * η := by
    rw [Matrix.det_fin_three]
    simp only [hMe]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, zero_add]
    have hpoly :
        (1 + e 0 0) * (1 + e 1 1) * (1 + e 2 2) - (1 + e 0 0) * e 1 2 * e 2 1 -
          e 0 1 * e 1 0 * (1 + e 2 2) + e 0 1 * e 1 2 * e 2 0 +
          e 0 2 * e 1 0 * e 2 1 - e 0 2 * (1 + e 1 1) * e 2 0 - 1 =
        (e 0 0 + e 1 1 + e 2 2) +
          (e 0 0 * e 1 1 + e 0 0 * e 2 2 + e 1 1 * e 2 2 -
            e 1 2 * e 2 1 - e 0 1 * e 1 0 - e 0 2 * e 2 0) +
          (e 0 0 * (e 1 1 * e 2 2) - e 0 0 * (e 1 2 * e 2 1) -
            e 0 1 * (e 1 0 * e 2 2) + e 0 1 * (e 1 2 * e 2 0) +
            e 0 2 * (e 1 0 * e 2 1) - e 0 2 * (e 1 1 * e 2 0)) := by ring
    rw [hpoly]
    have hpair : ∀ a b c d : Fin 3, |e a b * e c d| ≤ (1 / 10 : ℝ) * η := by
      intro a b c d
      rw [abs_mul]
      exact mul_le_mul (he10 a b) (he c d) (abs_nonneg _) (by norm_num)
    have htriple : ∀ a b c d p q : Fin 3,
        |e a b * (e c d * e p q)| ≤ (1 / 100 : ℝ) * η := by
      intro a b c d p q
      rw [abs_mul]
      calc
        |e a b| * |e c d * e p q| ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) * η) :=
          mul_le_mul (he10 a b) (hpair c d p q) (abs_nonneg _) (by norm_num)
        _ = (1 / 100 : ℝ) * η := by ring
    have hlin : |e 0 0 + e 1 1 + e 2 2| ≤ 3 * η := by
      calc
        |e 0 0 + e 1 1 + e 2 2| ≤ |e 0 0 + e 1 1| + |e 2 2| := abs_add_le _ _
        _ ≤ |e 0 0| + |e 1 1| + |e 2 2| := by gcongr; exact abs_add_le _ _
        _ ≤ 3 * η := by linarith [he 0 0, he 1 1, he 2 2]
    have hq_bound :
        |e 0 0 * e 1 1 + e 0 0 * e 2 2 + e 1 1 * e 2 2 -
          e 1 2 * e 2 1 - e 0 1 * e 1 0 - e 0 2 * e 2 0| ≤ (6 / 10 : ℝ) * η := by
      have h0011 := hpair 0 0 1 1
      have h0022 := hpair 0 0 2 2
      have h1122 := hpair 1 1 2 2
      have h1221 := hpair 1 2 2 1
      have h0110 := hpair 0 1 1 0
      have h0220 := hpair 0 2 2 0
      rw [abs_le] at h0011 h0022 h1122 h1221 h0110 h0220 ⊢
      constructor <;> linarith
    have hc_bound :
        |e 0 0 * (e 1 1 * e 2 2) - e 0 0 * (e 1 2 * e 2 1) -
          e 0 1 * (e 1 0 * e 2 2) + e 0 1 * (e 1 2 * e 2 0) +
          e 0 2 * (e 1 0 * e 2 1) - e 0 2 * (e 1 1 * e 2 0)| ≤ (6 / 100 : ℝ) * η := by
      have t1 := htriple 0 0 1 1 2 2
      have t2 := htriple 0 0 1 2 2 1
      have t3 := htriple 0 1 1 0 2 2
      have t4 := htriple 0 1 1 2 2 0
      have t5 := htriple 0 2 1 0 2 1
      have t6 := htriple 0 2 1 1 2 0
      rw [abs_le] at t1 t2 t3 t4 t5 t6 ⊢
      constructor <;> linarith
    rw [abs_le] at hlin hq_bound hc_bound ⊢
    constructor <;> linarith
  have hdet_ge : 1 / 2 ≤ M.det := by
    have h1 := (abs_le.mp hdet_sub).1
    linarith
  have hdet_pos : 0 < M.det := by linarith
  have hdet_ne : M.det ≠ 0 := ne_of_gt hdet_pos
  have hadj_sub : ∀ i j : Fin 3, |M.adjugate i j - (if i = j then 1 else 0)| ≤ 4 * η := by
    intro i j
    have hpair : ∀ a b c d : Fin 3, |e a b * e c d| ≤ (1 / 10 : ℝ) * η := by
      intro a b c d
      rw [abs_mul]
      exact mul_le_mul (he10 a b) (he c d) (abs_nonneg _) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    have hp1 := hpair 1 1 2 2; have hp2 := hpair 1 2 2 1
    have hp3 := hpair 0 1 2 2; have hp4 := hpair 0 2 2 1
    have hp5 := hpair 0 1 1 2; have hp6 := hpair 0 2 1 1
    have hp7 := hpair 1 0 2 2; have hp8 := hpair 1 2 2 0
    have hp9 := hpair 0 0 2 2; have hp10 := hpair 0 2 2 0
    have hp11 := hpair 0 0 1 2; have hp12 := hpair 0 2 1 0
    have hp13 := hpair 1 0 2 1; have hp14 := hpair 1 1 2 0
    have hp15 := hpair 0 0 2 1; have hp16 := hpair 0 1 2 0
    have hp17 := hpair 0 0 1 1; have hp18 := hpair 0 1 1 0
    have l00 := he 0 0; have l01 := he 0 1; have l02 := he 0 2
    have l10 := he 1 0; have l11 := he 1 1; have l12 := he 1 2
    have l20 := he 2 0; have l21 := he 2 1; have l22 := he 2 2
    rw [abs_le] at hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hp14 hp15 hp16 hp17 hp18
    rw [abs_le] at l00 l01 l02 l10 l11 l12 l20 l21 l22
    fin_cases i <;> fin_cases j <;>
      (simp [hMe]; ring_nf; rw [abs_le]; constructor <;> linarith)
  have hinv_sub : ∀ i j : Fin 3, |(M⁻¹ - 1) i j| ≤ 24 * η := by
    intro i j
    have hformula : (M⁻¹ - 1) i j =
        (M.adjugate i j - M.det * (if i = j then 1 else 0)) / M.det := by
      rw [Matrix.sub_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv, Matrix.one_apply]
      field_simp [hdet_ne]
    rw [hformula, abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
    have hsplit : M.adjugate i j - M.det * (if i = j then 1 else 0) =
        (M.adjugate i j - (if i = j then 1 else 0)) -
          (M.det - 1) * (if i = j then 1 else 0) := by ring
    rw [hsplit]
    have h1 := hadj_sub i j
    have h2 : |(M.det - 1) * (if i = j then 1 else 0)| ≤ 8 * η := by
      split_ifs <;> simp [hdet_sub, hη_nn]
    have h3 : |(M.adjugate i j - (if i = j then 1 else 0)) -
        (M.det - 1) * (if i = j then 1 else 0)| ≤ 12 * η := by
      calc
        |(M.adjugate i j - (if i = j then 1 else 0)) -
            (M.det - 1) * (if i = j then 1 else 0)|
            ≤ |M.adjugate i j - (if i = j then 1 else 0)| +
                |(M.det - 1) * (if i = j then 1 else 0)| := abs_sub _ _
        _ ≤ 12 * η := by linarith
    nlinarith
  have hinv_abs : ∀ i j : Fin 3, |M⁻¹ i j| ≤ 2 := by
    intro i j
    have h1 := hinv_sub i j
    have h2 : M⁻¹ i j = (M⁻¹ - 1) i j + (if i = j then 1 else 0) := by
      simp [Matrix.one_apply]
    rw [h2]
    have h3 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    calc
      |(M⁻¹ - 1) i j + (if i = j then 1 else 0)|
          ≤ |(M⁻¹ - 1) i j| + |(if i = j then (1 : ℝ) else 0)| := abs_add_le _ _
      _ ≤ 24 * η + 1 := add_le_add h1 h3
      _ ≤ 2 := by linarith
  have hquad_lb : ∀ v : Fin 3 → ℝ,
      (1 / 2 : ℝ) * (∑ p : Fin 3, (v p) ^ 2) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * v a * v b := by
    intro v
    have hsplit : (∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * v a * v b) =
        (∑ p : Fin 3, (v p) ^ 2) +
          ∑ a : Fin 3, ∑ b : Fin 3, (M⁻¹ - 1) a b * v a * v b := by
      have hrew : ∀ a b : Fin 3, M⁻¹ a b = (if a = b then 1 else 0) + (M⁻¹ - 1) a b := by
        intro a b; simp [Matrix.one_apply]
      simp only [hrew, Fin.sum_univ_three]
      simp; ring
    rw [hsplit]
    have herr : ∀ a b : Fin 3,
        - ((3 / 50 : ℝ) * ((v a) ^ 2 + (v b) ^ 2)) ≤ (M⁻¹ - 1) a b * v a * v b := by
      intro a b
      have hb : |(M⁻¹ - 1) a b| ≤ 3 / 25 := by linarith [hinv_sub a b]
      have hvab : 2 * |v a * v b| ≤ (v a) ^ 2 + (v b) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
      have hprod : |(M⁻¹ - 1) a b * v a * v b| ≤ (3 / 50 : ℝ) * ((v a) ^ 2 + (v b) ^ 2) := by
        rw [mul_assoc, abs_mul]
        calc
          |(M⁻¹ - 1) a b| * |v a * v b|
              ≤ (3 / 25 : ℝ) * ((1 / 2 : ℝ) * ((v a) ^ 2 + (v b) ^ 2)) :=
                mul_le_mul hb (by linarith) (abs_nonneg _) (by norm_num)
          _ = (3 / 50 : ℝ) * ((v a) ^ 2 + (v b) ^ 2) := by ring
      exact (abs_le.mp hprod).1
    have h00 := herr 0 0; have h01 := herr 0 1; have h02 := herr 0 2
    have h10 := herr 1 0; have h11 := herr 1 1; have h12 := herr 1 2
    have h20 := herr 2 0; have h21 := herr 2 1; have h22 := herr 2 2
    simp only [Fin.sum_univ_three]
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact ⟨hdet_ge, hdet_sub, hinv_sub, hinv_abs, hquad_lb⟩

lemma tangentialProj3_sub_euclid_le (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) {η : ℝ}
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 200)
    (hg_sub : ∀ i j : Fin 3, |(g x - euclidMetric3 x) i j| ≤ η)
    (hn_nz : ∑ p : Fin 3, (pderiv3 p F x) ^ 2 ≠ 0) (a b : Fin 3) :
    let rF : ℝ := Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)
    let n : Fin 3 → ℝ := fun p => pderiv3 p F x / rF
    |tangentialProj3 g F x a b - ((if a = b then 1 else 0) - n a * n b)| ≤ 900 * η := by
  intro rF n
  have hg_sub1 : ∀ i j : Fin 3, |(g x - 1) i j| ≤ η := hg_sub
  obtain ⟨_, _, hinv_sub, _, hquad_lb⟩ := matrix_near_one_inv_bounds3 hη_nn hη_le hg_sub1
  have hrF_pos : 0 < rF := Real.sqrt_pos.mpr (lt_of_le_of_ne
    (sum_nonneg fun p _ => sq_nonneg _) (Ne.symm hn_nz))
  have hrF_ne : rF ≠ 0 := ne_of_gt hrF_pos
  have hn_unit : ∑ p : Fin 3, (n p) ^ 2 = 1 := by
    dsimp only [n, rF]
    simp_rw [div_pow, ← sum_div]
    rw [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _), div_self hn_nz]
  have hn_abs : ∀ p : Fin 3, |n p| ≤ 1 := by
    intro p
    have hsq : |n p| ^ 2 ≤ 1 := by
      rw [sq_abs, ← hn_unit]
      exact single_le_sum (fun q _ => sq_nonneg (n q)) (mem_univ p)
    nlinarith [abs_nonneg (n p)]
  let s2 : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, (g x)⁻¹ p q * n p * n q
  have hs2_ge : 1 / 2 ≤ s2 := by
    have := hquad_lb n
    rw [hn_unit] at this
    linarith
  have hs2_pos : 0 < s2 := by linarith
  have hs2_sub : |s2 - 1| ≤ 216 * η := by
    have hrew : s2 - 1 = ∑ p : Fin 3, ∑ q : Fin 3, ((g x)⁻¹ - 1) p q * n p * n q := by
      have h1 : ∀ p q : Fin 3, (g x)⁻¹ p q = (if p = q then 1 else 0) + ((g x)⁻¹ - 1) p q := by
        intro p q; simp [Matrix.one_apply]
      rw [← hn_unit]
      dsimp only [s2]
      simp only [h1, Fin.sum_univ_three]
      simp; ring
    rw [hrew]
    calc
      |∑ p : Fin 3, ∑ q : Fin 3, ((g x)⁻¹ - 1) p q * n p * n q|
          ≤ ∑ p : Fin 3, ∑ q : Fin 3, |((g x)⁻¹ - 1) p q * n p * n q| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _p : Fin 3, ∑ _q : Fin 3, (24 * η) := by
            refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
            rw [abs_mul, abs_mul]
            have hnp : |((g x)⁻¹ - 1) p q| * |n p| ≤ 24 * η := by
              calc
                |((g x)⁻¹ - 1) p q| * |n p| ≤ (24 * η) * 1 :=
                  mul_le_mul (hinv_sub p q) (hn_abs p) (abs_nonneg _) (by positivity)
                _ = 24 * η := mul_one _
            calc
              |((g x)⁻¹ - 1) p q| * |n p| * |n q| ≤ (24 * η) * 1 :=
                mul_le_mul hnp (hn_abs q) (abs_nonneg _) (by positivity)
              _ = 24 * η := mul_one _
      _ = 216 * η := by simp; ring
  have hgn_eq : gradNorm3 g F x = rF * Real.sqrt s2 := by
    unfold gradNorm3
    have hpull : (∑ p : Fin 3, ∑ q : Fin 3, (g x)⁻¹ p q * pderiv3 p F x * pderiv3 q F x) =
        rF ^ 2 * s2 := by
      dsimp only [s2, n]
      simp_rw [mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      field_simp [hrF_ne]
    rw [hpull, Real.sqrt_mul (sq_nonneg rF), Real.sqrt_sq (le_of_lt hrF_pos)]
  let V : Fin 3 → ℝ := fun c => ∑ e : Fin 3, (g x)⁻¹ c e * n e
  have hV_sub : ∀ c : Fin 3, |V c - n c| ≤ 72 * η := by
    intro c
    have hrew : V c - n c = ∑ e : Fin 3, ((g x)⁻¹ - 1) c e * n e := by
      dsimp only [V]
      have h1 : ∀ e : Fin 3, (g x)⁻¹ c e = (if c = e then 1 else 0) + ((g x)⁻¹ - 1) c e := by
        intro e; simp [Matrix.one_apply]
      simp only [h1, Fin.sum_univ_three]
      fin_cases c <;> (simp; ring)
    rw [hrew]
    calc
      |∑ e : Fin 3, ((g x)⁻¹ - 1) c e * n e|
          ≤ ∑ e : Fin 3, |((g x)⁻¹ - 1) c e * n e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin 3, (24 * η) := by
            refine sum_le_sum fun e _ => ?_
            rw [abs_mul]
            calc
              |((g x)⁻¹ - 1) c e| * |n e| ≤ (24 * η) * 1 :=
                mul_le_mul (hinv_sub c e) (hn_abs e) (abs_nonneg _) (by positivity)
              _ = 24 * η := mul_one _
      _ = 72 * η := by simp; ring
  have hV_abs : ∀ c : Fin 3, |V c| ≤ 2 := by
    intro c
    have h1 := hV_sub c
    have h2 := hn_abs c
    have : |V c| ≤ |V c - n c| + |n c| := by
      simpa using abs_add_le (V c - n c) (n c)
    linarith
  have hunit_eq : ∀ c : Fin 3, unitNormal3 g F x c = V c / Real.sqrt s2 := by
    intro c
    unfold unitNormal3
    rw [hgn_eq]
    have hnum : (∑ e : Fin 3, (g x)⁻¹ c e * pderiv3 e F x) = rF * V c := by
      dsimp only [V, n]
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      field_simp [hrF_ne]
    rw [hnum]
    field_simp [hrF_ne, ne_of_gt (Real.sqrt_pos.mpr hs2_pos)]
  have hproj_diff :
      tangentialProj3 g F x a b - ((if a = b then 1 else 0) - n a * n b) =
        ((g x)⁻¹ - 1) a b - (V a * V b / s2 - n a * n b) := by
    unfold tangentialProj3
    rw [hunit_eq a, hunit_eq b]
    have hsq_s2 : Real.sqrt s2 * Real.sqrt s2 = s2 := Real.mul_self_sqrt (le_of_lt hs2_pos)
    have hprod : (V a / Real.sqrt s2) * (V b / Real.sqrt s2) = (V a * V b) / s2 := by
      rw [div_mul_div_comm, hsq_s2]
    rw [hprod]
    simp [Matrix.one_apply]
    ring
  rw [hproj_diff]
  have hVV_diff : |V a * V b / s2 - n a * n b| ≤ 864 * η := by
    have hfrac : V a * V b / s2 - n a * n b =
        ((V a - n a) * V b + n a * (V b - n b) - (n a * n b) * (s2 - 1)) / s2 := by
      field_simp [ne_of_gt hs2_pos]; ring
    rw [hfrac, abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos]
    have ht1 : |(V a - n a) * V b| ≤ 144 * η := by
      rw [abs_mul]
      calc
        |V a - n a| * |V b| ≤ (72 * η) * 2 :=
          mul_le_mul (hV_sub a) (hV_abs b) (abs_nonneg _) (by positivity)
        _ = 144 * η := by ring
    have ht2 : |n a * (V b - n b)| ≤ 72 * η := by
      rw [abs_mul]
      calc
        |n a| * |V b - n b| ≤ 1 * (72 * η) :=
          mul_le_mul (hn_abs a) (hV_sub b) (abs_nonneg _) zero_le_one
        _ = 72 * η := one_mul _
    have ht3 : |(n a * n b) * (s2 - 1)| ≤ 216 * η := by
      rw [abs_mul, abs_mul]
      have hnanb : |n a| * |n b| ≤ 1 := by
        calc
          |n a| * |n b| ≤ 1 * 1 := mul_le_mul (hn_abs a) (hn_abs b) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      calc
        |n a| * |n b| * |s2 - 1| ≤ 1 * (216 * η) :=
          mul_le_mul hnanb hs2_sub (abs_nonneg _) zero_le_one
        _ = 216 * η := one_mul _
    have hnum_le :
        |(V a - n a) * V b + n a * (V b - n b) - (n a * n b) * (s2 - 1)| ≤ 432 * η := by
      rw [abs_le] at ht1 ht2 ht3 ⊢
      constructor <;> linarith
    calc
      |(V a - n a) * V b + n a * (V b - n b) - (n a * n b) * (s2 - 1)|
          ≤ 432 * η := hnum_le
      _ = (864 * η) * (1 / 2 : ℝ) := by ring
      _ ≤ (864 * η) * s2 := mul_le_mul_of_nonneg_left hs2_ge (by positivity)
  calc
    |((g x)⁻¹ - 1) a b - (V a * V b / s2 - n a * n b)|
        ≤ |((g x)⁻¹ - 1) a b| + |V a * V b / s2 - n a * n b| := abs_sub _ _
    _ ≤ 24 * η + 864 * η := add_le_add (hinv_sub a b) hVV_diff
    _ ≤ 900 * η := by linarith

/-! ### 2. Scale-invariant arbitrary-genus `C²` domain-bounding surfaces & round `2`-spheres -/

/-- Scale-invariant dimensionless `C²` collar and enclosed-volume bound for a compact embedded
`2`-surface `S = {F = 0}` of arbitrary genus inside an open domain `Ω ⊆ ℝ³`.
All four dimensionless ratios (`(vol {F ≤ 0} / D₀³)⁻¹`, `C₁ / c₀`, `(c₀ D₀) / δ₀`,
`(D₀ C₂) / c₀`) are invariant under spatial rescalings `x ↦ λ x`, `F_λ(x) = λ F(x / λ)`, and
impose no convexity, star-shapedness, or topological genus restriction on `S`. -/
def UniformC2DomainSurface3 (S : ClosedSurface3) (Ω : Set Vec3) (Λ : ℝ) : Prop :=
  1 ≤ Λ ∧
  ∃ (x₀ : Vec3) (D₀ δ₀ c₀ C₁ C₂ : ℝ),
    0 < D₀ ∧ 0 < δ₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ({x : Vec3 | S.definingFn x ≤ δ₀} ⊆ Ω) ∧
    (∀ x : Vec3, S.definingFn x ≤ δ₀ → ‖x - x₀‖ ≤ D₀) ∧
    (Λ⁻¹ * D₀ ^ 3 ≤ (volume {x : Vec3 | S.definingFn x ≤ 0}).toReal) ∧
    (∀ x : Vec3, -δ₀ ≤ S.definingFn x → S.definingFn x ≤ δ₀ →
      c₀ ≤ Real.sqrt (∑ p : Fin 3, (pderiv3 p S.definingFn x) ^ 2) ∧
      Real.sqrt (∑ p : Fin 3, (pderiv3 p S.definingFn x) ^ 2) ≤ C₁ ∧
      ∀ a b : Fin 3, |pderiv3 a (pderiv3 b S.definingFn) x| ≤ C₂) ∧
    C₁ / c₀ ≤ Λ ∧
    (c₀ * D₀) / δ₀ ≤ Λ ∧
    (D₀ * C₂) / c₀ ≤ Λ

/-- Signed radial quadratic defining function `F_{x₀,R}(x) = (‖x - x₀‖² - R²) / (2 R)` for the
round `2`-sphere of center `x₀ ∈ ℝ³` and radius `R > 0`. -/
def roundSphereDefiningFn3 (x₀ : Vec3) (R : ℝ) (x : Vec3) : ℝ :=
  (gaussSq3 (x - x₀) - R ^ 2) / (2 * R)

lemma contDiff_roundSphereDefiningFn3 {n : ℕ∞ω} (x₀ : Vec3) (R : ℝ) :
    ContDiff ℝ n (roundSphereDefiningFn3 x₀ R) := by
  have hsub : ContDiff ℝ n (fun x : Vec3 => gaussSq3 (x - x₀) - R ^ 2) :=
    (contDiff_gaussSq3.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hrew : roundSphereDefiningFn3 x₀ R =
      fun x : Vec3 => (gaussSq3 (x - x₀) - R ^ 2) * (2 * R)⁻¹ := by
    ext x; simp [roundSphereDefiningFn3, div_eq_mul_inv]
  rw [hrew]
  exact hsub.mul contDiff_const

lemma pderiv3_roundSphereDefiningFn3 (x₀ : Vec3) {R : ℝ} (hR : 0 < R)
    (i : Fin 3) (x : Vec3) :
    pderiv3 i (roundSphereDefiningFn3 x₀ R) x = (x i - x₀ i) / R := by
  have hrew : roundSphereDefiningFn3 x₀ R =
      fun y : Vec3 => (2 * R)⁻¹ *
        (((y 0 - x₀ 0) ^ 2 + ((y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2)) - R ^ 2) := by
    ext y
    simp [roundSphereDefiningFn3, gaussSq3, Fin.sum_univ_three, div_eq_mul_inv, add_assoc]
    ring
  have hd_lin : ∀ p : Fin 3, DifferentiableAt ℝ (fun y : Vec3 => y p - x₀ p) x :=
    fun p => (differentiableAt_coord3 p x).sub (differentiableAt_const (x₀ p))
  have hp_lin : ∀ p : Fin 3,
      pderiv3 i (fun y : Vec3 => y p - x₀ p) x = if i = p then 1 else 0 := by
    intro p
    rw [pderiv3_sub i (differentiableAt_coord3 p x) (differentiableAt_const (x₀ p)),
      pderiv3_coord3 i p x, pderiv3_const, sub_zero]
  have hd0 : DifferentiableAt ℝ (fun y : Vec3 => (y 0 - x₀ 0) ^ 2) x := (hd_lin 0).pow 2
  have hd1 : DifferentiableAt ℝ (fun y : Vec3 => (y 1 - x₀ 1) ^ 2) x := (hd_lin 1).pow 2
  have hd2 : DifferentiableAt ℝ (fun y : Vec3 => (y 2 - x₀ 2) ^ 2) x := (hd_lin 2).pow 2
  have hd12 : DifferentiableAt ℝ
      (fun y : Vec3 => (y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2) x := hd1.add hd2
  have hd012 : DifferentiableAt ℝ
      (fun y : Vec3 => (y 0 - x₀ 0) ^ 2 + ((y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2)) x :=
    hd0.add hd12
  have hd_inner : DifferentiableAt ℝ
      (fun y : Vec3 =>
        ((y 0 - x₀ 0) ^ 2 + ((y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2)) - R ^ 2) x :=
    hd012.sub (differentiableAt_const (R ^ 2))
  rw [hrew,
    pderiv3_const_mul i (2 * R)⁻¹
      (f := fun y : Vec3 =>
        ((y 0 - x₀ 0) ^ 2 + ((y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2)) - R ^ 2) hd_inner,
    pderiv3_sub i
      (f := fun y : Vec3 => (y 0 - x₀ 0) ^ 2 + ((y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2))
      (g := fun _ => R ^ 2) hd012 (differentiableAt_const (R ^ 2)),
    pderiv3_const, sub_zero,
    pderiv3_add i (f := fun y : Vec3 => (y 0 - x₀ 0) ^ 2)
      (g := fun y : Vec3 => (y 1 - x₀ 1) ^ 2 + (y 2 - x₀ 2) ^ 2) hd0 hd12,
    pderiv3_add i (f := fun y : Vec3 => (y 1 - x₀ 1) ^ 2)
      (g := fun y : Vec3 => (y 2 - x₀ 2) ^ 2) hd1 hd2,
    pderiv3_sq i (hd_lin 0), pderiv3_sq i (hd_lin 1), pderiv3_sq i (hd_lin 2),
    hp_lin 0, hp_lin 1, hp_lin 2]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  fin_cases i <;> (simp; field_simp [hR_ne])

lemma snd_pderiv3_roundSphereDefiningFn3 (x₀ : Vec3) {R : ℝ} (hR : 0 < R)
    (a b : Fin 3) (x : Vec3) :
    pderiv3 a (pderiv3 b (roundSphereDefiningFn3 x₀ R)) x = if a = b then R⁻¹ else 0 := by
  have h1 : pderiv3 b (roundSphereDefiningFn3 x₀ R) =
      fun y : Vec3 => R⁻¹ * (y b - x₀ b) := by
    ext y; rw [pderiv3_roundSphereDefiningFn3 x₀ hR b y, div_eq_inv_mul]
  have hd_sub : DifferentiableAt ℝ (fun y : Vec3 => y b - x₀ b) x :=
    (differentiableAt_coord3 b x).sub (differentiableAt_const (x₀ b))
  rw [h1,
    pderiv3_const_mul a R⁻¹ (f := fun y : Vec3 => y b - x₀ b) hd_sub,
    pderiv3_sub a (f := fun y : Vec3 => y b) (g := fun _ => x₀ b)
      (differentiableAt_coord3 b x) (differentiableAt_const (x₀ b)),
    pderiv3_coord3 a b x, pderiv3_const, sub_zero]
  split_ifs <;> ring

/-- Embedded round `2`-sphere `S(x₀, R) = {x ∈ ℝ³ | ‖x - x₀‖ = R}` of center `x₀ ∈ ℝ³` and
radius `R > 0`. -/
def roundSphere3 (x₀ : Vec3) (R : ℝ) (hR : 0 < R) : ClosedSurface3 where
  definingFn := roundSphereDefiningFn3 x₀ R
  contDiff_definingFn := contDiff_roundSphereDefiningFn3 x₀ R
  compact_carrier := by
    have hset : {x : Vec3 | roundSphereDefiningFn3 x₀ R x = 0} = Metric.sphere x₀ R := by
      ext x
      simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_eq_norm, roundSphereDefiningFn3,
        gaussSq3_eq_norm_sq]
      have h2R_ne : 2 * R ≠ 0 := by positivity
      rw [div_eq_zero_iff]
      simp only [h2R_ne, or_false, sub_eq_zero]
      constructor
      · intro hsq
        have h1 : ‖x - x₀‖ = |R| := by
          have := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
        rwa [abs_of_pos hR] at h1
      · intro hn; rw [hn]
    rw [hset]
    exact isCompact_sphere x₀ R
  nonempty_carrier := by
    refine ⟨x₀ + R • basisVec3 0, ?_⟩
    simp only [Set.mem_ofPred_eq, roundSphereDefiningFn3, add_sub_cancel_left]
    have hb : gaussSq3 (R • basisVec3 0) = R ^ 2 := by
      simp [gaussSq3, basisVec3, EuclideanSpace.single]
    rw [hb, sub_self, zero_div]
  regular_carrier := by
    intro x hx
    simp_rw [pderiv3_roundSphereDefiningFn3 x₀ hR _ x, div_pow, ← sum_div]
    have hgs : gaussSq3 (x - x₀) = R ^ 2 := by
      unfold roundSphereDefiningFn3 at hx
      have h2R_ne : 2 * R ≠ 0 := by positivity
      rw [div_eq_zero_iff] at hx
      rcases hx with hsub | hbad
      · linarith
      · exact absurd hbad h2R_ne
    change gaussSq3 (x - x₀) / R ^ 2 ≠ 0
    rw [hgs, div_self (ne_of_gt (sq_pos_of_pos hR))]
    exact one_ne_zero

/-- Universal dimensionless shape constant `Λ_sphere ≥ 4` satisfied simultaneously by all round
`2`-spheres `roundSphere3 x₀ R` (`x₀ ∈ ℝ³`, `R > 0`). -/
def roundSphereShapeConst3 : ℝ :=
  max 4 (8 / (volume (Metric.ball (0 : Vec3) 1)).toReal)

lemma unitBallVol3_pos : 0 < (volume (Metric.ball (0 : Vec3) 1)).toReal :=
  ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one))
    (ne_of_lt measure_ball_lt_top)

/-- Every round `2`-sphere `roundSphere3 x₀ R` (`x₀ ∈ ℝ³`, `R > 0`) satisfies
`UniformC2DomainSurface3` on `ℝ³` with the single universal constant `roundSphereShapeConst3`
independent of center `x₀` and radius `R`. -/
theorem uniformC2DomainSurface3_roundSphere3 (x₀ : Vec3) {R : ℝ} (hR : 0 < R) :
    UniformC2DomainSurface3 (roundSphere3 x₀ R hR) Set.univ roundSphereShapeConst3 := by
  have hB1_pos : 0 < (volume (Metric.ball (0 : Vec3) 1)).toReal := unitBallVol3_pos
  have hΛ_ge4 : 4 ≤ roundSphereShapeConst3 := le_max_left _ _
  refine ⟨by linarith, x₀, 2 * R, (3 / 8 : ℝ) * R, (1 / 2 : ℝ), (3 / 2 : ℝ), R⁻¹,
    by positivity, by positivity, by norm_num, by norm_num, by positivity,
    subset_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change roundSphereDefiningFn3 x₀ R x ≤ (3 / 8 : ℝ) * R at hx
    unfold roundSphereDefiningFn3 at hx
    rw [gaussSq3_eq_norm_sq, div_le_iff₀ (by positivity)] at hx
    have hsq : ‖x - x₀‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (x - x₀)]
  · have hsub_ball : Metric.ball x₀ R ⊆
        {x : Vec3 | (roundSphere3 x₀ R hR).definingFn x ≤ 0} := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      change roundSphereDefiningFn3 x₀ R x ≤ 0
      unfold roundSphereDefiningFn3
      rw [gaussSq3_eq_norm_sq]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      nlinarith [norm_nonneg (x - x₀)]
    have hsup_ball : {x : Vec3 | (roundSphere3 x₀ R hR).definingFn x ≤ 0} ⊆
        Metric.ball x₀ (2 * R) := by
      intro x hx
      change roundSphereDefiningFn3 x₀ R x ≤ 0 at hx
      unfold roundSphereDefiningFn3 at hx
      rw [gaussSq3_eq_norm_sq, div_le_iff₀ (by positivity)] at hx
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖x - x₀‖ ^ 2 < (2 * R) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (x - x₀)]
    have hfin_sub : volume {x : Vec3 | (roundSphere3 x₀ R hR).definingFn x ≤ 0} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hsup_ball) measure_ball_lt_top)
    have hvol_ball : (volume (Metric.ball x₀ R)).toReal =
        (volume (Metric.ball (0 : Vec3) 1)).toReal * R ^ 3 := by
      have hfinrank : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
      rw [Measure.addHaar_ball volume x₀ (le_of_lt hR), hfinrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
    have htoReal_le : (volume (Metric.ball x₀ R)).toReal ≤
        (volume {x : Vec3 | (roundSphere3 x₀ R hR).definingFn x ≤ 0}).toReal :=
      ENNReal.toReal_mono hfin_sub (measure_mono hsub_ball)
    have hΛ_ge_vol : 8 / (volume (Metric.ball (0 : Vec3) 1)).toReal ≤ roundSphereShapeConst3 :=
      le_max_right _ _
    have hΛ_pos : 0 < roundSphereShapeConst3 := by linarith
    have hinv_le : roundSphereShapeConst3⁻¹ ≤
        (volume (Metric.ball (0 : Vec3) 1)).toReal / 8 := by
      have h1 := inv_anti₀ (by positivity) hΛ_ge_vol
      simpa [inv_div] using h1
    calc
      roundSphereShapeConst3⁻¹ * (2 * R) ^ 3
          ≤ ((volume (Metric.ball (0 : Vec3) 1)).toReal / 8) * (2 * R) ^ 3 :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (volume (Metric.ball (0 : Vec3) 1)).toReal * R ^ 3 := by ring
      _ = (volume (Metric.ball x₀ R)).toReal := hvol_ball.symm
      _ ≤ (volume {x : Vec3 | (roundSphere3 x₀ R hR).definingFn x ≤ 0}).toReal := htoReal_le
  · intro x hlo hhi
    change - ((3 / 8 : ℝ) * R) ≤ roundSphereDefiningFn3 x₀ R x at hlo
    change roundSphereDefiningFn3 x₀ R x ≤ (3 / 8 : ℝ) * R at hhi
    unfold roundSphereDefiningFn3 at hlo hhi
    rw [le_div_iff₀ (by positivity)] at hlo
    rw [div_le_iff₀ (by positivity)] at hhi
    have hgrad_sq : (∑ p : Fin 3, (pderiv3 p (roundSphere3 x₀ R hR).definingFn x) ^ 2) =
        gaussSq3 (x - x₀) / R ^ 2 := by
      change (∑ p : Fin 3, (pderiv3 p (roundSphereDefiningFn3 x₀ R) x) ^ 2) = _
      simp_rw [pderiv3_roundSphereDefiningFn3 x₀ hR _ x, div_pow, ← sum_div]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hgrad_sq]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith
    · rw [hgrad_sq, Real.sqrt_le_left (by norm_num), div_le_iff₀ (sq_pos_of_pos hR)]
      nlinarith
    · intro a b
      change |pderiv3 a (pderiv3 b (roundSphereDefiningFn3 x₀ R)) x| ≤ R⁻¹
      rw [snd_pderiv3_roundSphereDefiningFn3 x₀ hR a b x]
      split_ifs
      · rw [abs_of_pos (by positivity)]
      · rw [abs_zero]; positivity
  · linarith
  · have hR_ne : R ≠ 0 := ne_of_gt hR
    have : ((1 / 2 : ℝ) * (2 * R)) / ((3 / 8 : ℝ) * R) = 8 / 3 := by field_simp [hR_ne]
    rw [this]; linarith
  · have hR_ne : R ≠ 0 := ne_of_gt hR
    have : ((2 * R) * R⁻¹) / (1 / 2 : ℝ) = 4 := by field_simp [hR_ne]; norm_num
    rw [this]; exact hΛ_ge4

/-! ### 3. Quintic shell cutoffs and chart-free Euclidean area & Minkowski shell identities -/

/-- `C¹(ℝ)` unit-integral polynomial bump `η₁(u) = 30 u² (1 - u)²` on `[0, 1]`, `0` outside. -/
def quinticBump1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 30 * u ^ 2 * (1 - u) ^ 2

/-- Derivative `η₁'(u) = 60 u (1 - u) (1 - 2 u)` on `[0, 1]`, `0` outside. -/
def quinticBump1Deriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 60 * u * (1 - u) * (1 - 2 * u)

/-- `C²(ℝ)` monotone quintic cutoff `θ₁(u) = 1` on `(-∞, 0]`, `1 - u³(10 - 15u + 6u²)` on
`(0, 1)`, and `0` on `[1, ∞)`, satisfying `θ₁' = -η₁`. -/
def quinticStep1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else 1 - u ^ 3 * (10 - 15 * u + 6 * u ^ 2)

lemma quinticBump1_nonneg (u : ℝ) : 0 ≤ quinticBump1 u := by
  unfold quinticBump1
  split_ifs <;> positivity

lemma quinticStep1_bounds (u : ℝ) : 0 ≤ quinticStep1 u ∧ quinticStep1 u ≤ 1 := by
  unfold quinticStep1
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hlo : 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by
      refine mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    have hhi : 0 ≤ u ^ 3 * (6 * (u - 5 / 4) ^ 2 + 5 / 8) := by
      refine mul_nonneg (pow_nonneg (le_of_lt h0) 3) (by positivity)
    have hid1 : 1 - u ^ 3 * (10 - 15 * u + 6 * u ^ 2) =
        (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
    have hid2 : u ^ 3 * (10 - 15 * u + 6 * u ^ 2) =
        u ^ 3 * (6 * (u - 5 / 4) ^ 2 + 5 / 8) := by ring
    constructor <;> linarith

lemma continuous_quinticBump1 : Continuous quinticBump1 := by
  have h1 : Continuous (fun u : ℝ => if 1 ≤ u then (0 : ℝ) else 30 * u ^ 2 * (1 - u) ^ 2) := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id ?_
    intro u hu; subst hu; norm_num
  unfold quinticBump1
  refine Continuous.if_le continuous_const h1 continuous_id continuous_const ?_
  intro u hu; subst hu; norm_num

lemma continuous_quinticBump1Deriv : Continuous quinticBump1Deriv := by
  have h1 : Continuous
      (fun u : ℝ => if 1 ≤ u then (0 : ℝ) else 60 * u * (1 - u) * (1 - 2 * u)) := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id ?_
    intro u hu; subst hu; norm_num
  unfold quinticBump1Deriv
  refine Continuous.if_le continuous_const h1 continuous_id continuous_const ?_
  intro u hu; subst hu; norm_num

lemma hasDerivAt_piecewise01 {f f' p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hp : ∀ u : ℝ, HasDerivAt p (p' u) u)
    (hf_neg : ∀ u ≤ 0, f u = c₀)
    (hf_mid : ∀ u, 0 ≤ u → u ≤ 1 → f u = p u)
    (hf_pos : ∀ u, 1 ≤ u → f u = c₁)
    (hf'_neg : ∀ u ≤ 0, f' u = 0)
    (hf'_mid : ∀ u, 0 < u → u < 1 → f' u = p' u)
    (hf'_pos : ∀ u, 1 ≤ u → f' u = 0)
    (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) :
    ∀ u : ℝ, HasDerivAt f (f' u) u := by
  intro u
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · rw [hf'_neg u (le_of_lt hu_neg)]
    refine (hasDerivAt_const u c₀).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu_neg] with v hv
    exact hf_neg v (le_of_lt hv)
  · rw [hf'_neg 0 le_rfl]
    have hL : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) c₀).hasDerivWithinAt.congr
        (fun v hv => hf_neg v hv) (hf_neg 0 le_rfl)
    have hR : HasDerivWithinAt f 0 (Ici 0) 0 := by
      have hp0 : HasDerivWithinAt p 0 (Ici 0) 0 := by
        simpa [hp'0] using (hp 0).hasDerivWithinAt
      refine hp0.congr_of_eventuallyEq ?_ (hf_mid 0 le_rfl zero_le_one)
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with v hv
      exact hf_mid v hv.1 hv.2
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hL.union hR
  · rcases lt_trichotomy u 1 with hu_lt1 | rfl | hu_gt1
    · rw [hf'_mid u hu_pos hu_lt1]
      refine (hp u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu_pos hu_lt1] with v hv
      exact hf_mid v (le_of_lt hv.1) (le_of_lt hv.2)
    · rw [hf'_pos 1 le_rfl]
      have hL : HasDerivWithinAt f 0 (Iic 1) 1 := by
        have hp1 : HasDerivWithinAt p 0 (Iic 1) 1 := by
          simpa [hp'1] using (hp 1).hasDerivWithinAt
        refine hp1.congr_of_eventuallyEq ?_ (hf_mid 1 zero_le_one le_rfl)
        filter_upwards [Icc_mem_nhdsLE zero_lt_one] with v hv
        exact hf_mid v hv.1 hv.2
      have hR : HasDerivWithinAt f 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) c₁).hasDerivWithinAt.congr
          (fun v hv => hf_pos v hv) (hf_pos 1 le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hL.union hR
    · rw [hf'_pos u (le_of_lt hu_gt1)]
      refine (hasDerivAt_const u c₁).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu_gt1] with v hv
      exact hf_pos v (le_of_lt hv)

lemma hasDerivAt_quinticStep1 (u : ℝ) :
    HasDerivAt quinticStep1 (- quinticBump1 u) u := by
  refine hasDerivAt_piecewise01
    (f := quinticStep1) (f' := fun v : ℝ => - quinticBump1 v)
    (p := fun v : ℝ => 1 - v ^ 3 * (10 - 15 * v + 6 * v ^ 2))
    (p' := fun v : ℝ => - (30 * v ^ 2 * (1 - v) ^ 2))
    (c₀ := 1) (c₁ := 0)
    (fun v => ?_)
    (fun v hv => by simp [quinticStep1, hv])
    (fun v hv0 hv1 => by
      unfold quinticStep1
      split_ifs with h0 h1
      · have : v = 0 := le_antisymm h0 hv0; subst this; norm_num
      · have : v = 1 := le_antisymm hv1 h1; subst this; norm_num
      · rfl)
    (fun v hv1 => by
      unfold quinticStep1
      have hnot0 : ¬ v ≤ 0 := by linarith
      simp [hnot0, hv1])
    (fun v hv => by simp [quinticBump1, hv])
    (fun v hv0 hv1 => by
      unfold quinticBump1
      have hn0 : ¬ v ≤ 0 := not_le.mpr hv0
      have hn1 : ¬ 1 ≤ v := not_le.mpr hv1
      simp [hn0, hn1])
    (fun v hv1 => by
      unfold quinticBump1
      have hn0 : ¬ v ≤ 0 := by linarith
      simp [hn0, hv1])
    (by norm_num) (by norm_num) u
  have hrew : (fun w : ℝ => 1 - w ^ 3 * (10 - 15 * w + 6 * w ^ 2)) =
      fun w : ℝ => 1 - 10 * w ^ 3 + 15 * w ^ 4 - 6 * w ^ 5 := by ext w; ring
  rw [hrew]
  have hd : HasDerivAt (fun w : ℝ => 1 - 10 * w ^ 3 + 15 * w ^ 4 - 6 * w ^ 5)
      (0 - 10 * (3 * v ^ (3 - 1) * 1) + 15 * (4 * v ^ (4 - 1) * 1) -
        6 * (5 * v ^ (5 - 1) * 1)) v :=
    (((hasDerivAt_const v (1 : ℝ)).sub (((hasDerivAt_id v).pow 3).const_mul 10)).add
      (((hasDerivAt_id v).pow 4).const_mul 15)).sub
      (((hasDerivAt_id v).pow 5).const_mul 6)
  convert hd using 1
  ring

lemma hasDerivAt_quinticBump1 (u : ℝ) :
    HasDerivAt quinticBump1 (quinticBump1Deriv u) u := by
  refine hasDerivAt_piecewise01
    (f := quinticBump1) (f' := quinticBump1Deriv)
    (p := fun v : ℝ => 30 * v ^ 2 * (1 - v) ^ 2)
    (p' := fun v : ℝ => 60 * v * (1 - v) * (1 - 2 * v))
    (c₀ := 0) (c₁ := 0)
    (fun v => ?_)
    (fun v hv => by simp [quinticBump1, hv])
    (fun v hv0 hv1 => by
      unfold quinticBump1
      split_ifs with h0 h1
      · have : v = 0 := le_antisymm h0 hv0; subst this; norm_num
      · have : v = 1 := le_antisymm hv1 h1; subst this; norm_num
      · rfl)
    (fun v hv1 => by
      unfold quinticBump1
      have hnot0 : ¬ v ≤ 0 := by linarith
      simp [hnot0, hv1])
    (fun v hv => by simp [quinticBump1Deriv, hv])
    (fun v hv0 hv1 => by
      unfold quinticBump1Deriv
      have hn0 : ¬ v ≤ 0 := not_le.mpr hv0
      have hn1 : ¬ 1 ≤ v := not_le.mpr hv1
      simp [hn0, hn1])
    (fun v hv1 => by
      unfold quinticBump1Deriv
      have hn0 : ¬ v ≤ 0 := by linarith
      simp [hn0, hv1])
    (by norm_num) (by norm_num) u
  have hrew : (fun w : ℝ => 30 * w ^ 2 * (1 - w) ^ 2) =
      fun w : ℝ => 30 * w ^ 2 - 60 * w ^ 3 + 30 * w ^ 4 := by ext w; ring
  rw [hrew]
  have hd : HasDerivAt (fun w : ℝ => 30 * w ^ 2 - 60 * w ^ 3 + 30 * w ^ 4)
      (30 * (2 * v ^ (2 - 1) * 1) - 60 * (3 * v ^ (3 - 1) * 1) +
        30 * (4 * v ^ (4 - 1) * 1)) v :=
    ((((hasDerivAt_id v).pow 2).const_mul 30).sub
      (((hasDerivAt_id v).pow 3).const_mul 60)).add
      (((hasDerivAt_id v).pow 4).const_mul 30)
  convert hd using 1
  ring

lemma continuous_quinticStep1 : Continuous quinticStep1 :=
  (show Differentiable ℝ quinticStep1 from
    fun u => (hasDerivAt_quinticStep1 u).differentiableAt).continuous

lemma shell_area_lower_bound3 {F : Vec3 → ℝ} (hF_c2 : ContDiff ℝ 2 F)
    {x₀ : Vec3} {D₀ δ₀ δ : ℝ} (hD₀ : 0 < D₀) (hδ : 0 < δ) (hδ_le : δ ≤ δ₀)
    (hbound : ∀ x : Vec3, F x ≤ δ₀ → ‖x - x₀‖ ≤ D₀) :
    let η : Vec3 → ℝ := fun x => δ⁻¹ * quinticBump1 (F x / δ)
    let rF : Vec3 → ℝ := fun x => Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)
    3 * (volume {x : Vec3 | F x ≤ 0}).toReal ≤
      D₀ * ∫ x : Vec3, η x * rF x := by
  intro η rF
  let θ : Vec3 → ℝ := fun x => quinticStep1 (F x / δ)
  have hF_diff : Differentiable ℝ F := (hF_c2.of_le one_le_two).differentiable one_ne_zero
  have hF_cont : Continuous F := hF_c2.continuous
  have hdF_cont : ∀ p : Fin 3, Continuous (pderiv3 p F) := by
    intro p
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 p)).contDiff.comp
      (hF_c2.fderiv_right (m := 1) h11)).continuous
  have hrF_cont : Continuous rF := by
    dsimp only [rF]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ => (hdF_cont p).pow 2)
  have hθ_cont : Continuous θ :=
    continuous_quinticStep1.comp (hF_cont.div_const δ)
  have hη_cont : Continuous η :=
    continuous_const.mul (continuous_quinticBump1.comp (hF_cont.div_const δ))
  have hθ_supp : Function.support θ ⊆ Metric.closedBall x₀ D₀ := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine hbound x ?_
    by_contra hgt
    push Not at hgt
    have h1 : 1 ≤ F x / δ := (one_le_div hδ).mpr (le_trans hδ_le (le_of_lt hgt))
    have h0 : θ x = 0 := by
      dsimp only [θ, quinticStep1]
      have hn0 : ¬ F x / δ ≤ 0 := by linarith
      simp [hn0, h1]
    exact hx h0
  have hθ_cpt : HasCompactSupport θ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ D₀) hθ_supp
  have hη_supp : Function.support η ⊆ Metric.closedBall x₀ D₀ := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine hbound x ?_
    by_contra hgt
    push Not at hgt
    have h1 : 1 ≤ F x / δ := (one_le_div hδ).mpr (le_trans hδ_le (le_of_lt hgt))
    have h0 : η x = 0 := by
      dsimp only [η, quinticBump1]
      have hn0 : ¬ F x / δ ≤ 0 := by linarith
      simp [hn0, h1]
    exact hx h0
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ D₀) hη_supp
  have hθ_fderiv : ∀ (p : Fin 3) (x : Vec3),
      fderiv ℝ θ x (basisVec3 p) = - η x * pderiv3 p F x := by
    intro p x
    have h1 : HasFDerivAt (fun y : Vec3 => F y / δ)
        (δ⁻¹ • fderiv ℝ F x) x := by
      simpa [div_eq_inv_mul] using ((hF_diff x).hasFDerivAt.const_mul δ⁻¹)
    have h2 : HasFDerivAt θ ((- quinticBump1 (F x / δ)) • (δ⁻¹ • fderiv ℝ F x)) x := by
      simpa only [θ, Function.comp_def] using
        (hasDerivAt_quinticStep1 (F x / δ)).comp_hasFDerivAt x h1
    rw [h2.fderiv]
    simp [η, pderiv3, smul_eq_mul]
    ring
  have hibp_p : ∀ p : Fin 3,
      ∫ x : Vec3, θ x = ∫ x : Vec3, η x * (pderiv3 p F x * (x p - x₀ p)) := by
    intro p
    let g : Vec3 → ℝ := fun x => x p - x₀ p
    have hg_cont : Continuous g := (contDiff_coord3 (n := 1) p).continuous.sub continuous_const
    have hg_diff : ∀ x : Vec3, DifferentiableAt ℝ g x :=
      fun x => (differentiableAt_coord3 p x).sub (differentiableAt_const (x₀ p))
    have hg_fderiv : ∀ x : Vec3, fderiv ℝ g x (basisVec3 p) = 1 := by
      intro x
      change pderiv3 p g x = 1
      rw [pderiv3_sub p (differentiableAt_coord3 p x) (differentiableAt_const (x₀ p)),
        pderiv3_coord3 p p x, pderiv3_const]
      simp
    have hθ_diff : ∀ x : Vec3, DifferentiableAt ℝ θ x := fun x => by
      have h1 : DifferentiableAt ℝ (fun y : Vec3 => F y / δ) x := by
        simpa only [div_eq_mul_inv] using (hF_diff x).mul_const δ⁻¹
      simpa only [θ, Function.comp_def] using
        (hasDerivAt_quinticStep1 (F x / δ)).differentiableAt.comp x h1
    have hint_fg : Integrable (fun x : Vec3 => θ x * g x) :=
      (hθ_cont.mul hg_cont).integrable_of_hasCompactSupport (hθ_cpt.mul_right)
    have hint_fg' : Integrable (fun x : Vec3 => θ x * fderiv ℝ g x (basisVec3 p)) := by
      simp_rw [hg_fderiv, mul_one]
      exact hθ_cont.integrable_of_hasCompactSupport hθ_cpt
    have hint_f'g : Integrable (fun x : Vec3 => fderiv ℝ θ x (basisVec3 p) * g x) := by
      simp_rw [hθ_fderiv p]
      exact ((hη_cont.neg.mul (hdF_cont p)).mul hg_cont).integrable_of_hasCompactSupport
        ((hη_cpt.comp_left neg_zero).mul_right.mul_right)
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hint_f'g hint_fg' hint_fg (fun x _ => hθ_diff x) (fun x _ => hg_diff x)
    simp_rw [hg_fderiv, mul_one, hθ_fderiv p] at h
    rw [h, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [g]; ring)
  have hsum_θ : 3 * ∫ x : Vec3, θ x =
      ∫ x : Vec3, η x * (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p)) := by
    have h3 : 3 * ∫ x : Vec3, θ x =
        ∑ p : Fin 3, ∫ x : Vec3, η x * (pderiv3 p F x * (x p - x₀ p)) := by
      calc
        3 * ∫ x : Vec3, θ x = ∑ _p : Fin 3, ∫ x : Vec3, θ x := by simp
        _ = ∑ p : Fin 3, ∫ x : Vec3, η x * (pderiv3 p F x * (x p - x₀ p)) :=
          sum_congr rfl fun p _ => hibp_p p
    rw [h3]
    have hint_term : ∀ p : Fin 3,
        Integrable (fun x : Vec3 => η x * (pderiv3 p F x * (x p - x₀ p))) := fun p =>
      (hη_cont.mul ((hdF_cont p).mul ((contDiff_coord3 (n := 1) p).continuous.sub
        continuous_const))).integrable_of_hasCompactSupport hη_cpt.mul_right
    rw [← integral_finsetSum univ (fun p _ => hint_term p)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← mul_sum]
  have hpw_le : ∀ x : Vec3,
      η x * (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p)) ≤ D₀ * (η x * rF x) := by
    intro x
    by_cases hη0 : η x = 0
    · simp [hη0]
    · have hFx_le : F x ≤ δ₀ := by
        have hmem := hη_supp (Function.mem_support.mpr hη0)
        by_contra hgt
        push Not at hgt
        have h1 : 1 ≤ F x / δ := (one_le_div hδ).mpr (le_trans hδ_le (le_of_lt hgt))
        have h0 : η x = 0 := by
          dsimp only [η, quinticBump1]
          have hn0 : ¬ F x / δ ≤ 0 := by linarith
          simp [hn0, h1]
        exact hη0 h0
      have hx_norm : ‖x - x₀‖ ≤ D₀ := hbound x hFx_le
      have hcs : (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p)) ≤ rF x * D₀ := by
        have hsq : (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p)) ^ 2 ≤
            (∑ p : Fin 3, (pderiv3 p F x) ^ 2) * gaussSq3 (x - x₀) := by
          unfold gaussSq3
          simp only [Fin.sum_univ_three, PiLp.sub_apply]
          nlinarith [sq_nonneg (pderiv3 0 F x * (x 1 - x₀ 1) - pderiv3 1 F x * (x 0 - x₀ 0)),
            sq_nonneg (pderiv3 0 F x * (x 2 - x₀ 2) - pderiv3 2 F x * (x 0 - x₀ 0)),
            sq_nonneg (pderiv3 1 F x * (x 2 - x₀ 2) - pderiv3 2 F x * (x 1 - x₀ 1))]
        have hgs_le : gaussSq3 (x - x₀) ≤ D₀ ^ 2 := by
          rw [gaussSq3_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
        have hrF_sq : (rF x) ^ 2 = ∑ p : Fin 3, (pderiv3 p F x) ^ 2 :=
          Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)
        have hprod_sq : (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p)) ^ 2 ≤ (rF x * D₀) ^ 2 := by
          rw [mul_pow, hrF_sq]
          exact hsq.trans (mul_le_mul_of_nonneg_left hgs_le (sum_nonneg fun p _ => sq_nonneg _))
        have hrF_nn : 0 ≤ rF x := Real.sqrt_nonneg _
        nlinarith [mul_nonneg hrF_nn (le_of_lt hD₀)]
      have hη_nn : 0 ≤ η x :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt hδ)) (quinticBump1_nonneg _)
      calc
        η x * (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p))
            ≤ η x * (rF x * D₀) := mul_le_mul_of_nonneg_left hcs hη_nn
        _ = D₀ * (η x * rF x) := by ring
  have hint_lhs : Integrable (fun x : Vec3 => η x * (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p))) :=
    (hη_cont.mul (continuous_finsetSum _ fun p _ => (hdF_cont p).mul
      ((contDiff_coord3 (n := 1) p).continuous.sub continuous_const))).integrable_of_hasCompactSupport
      hη_cpt.mul_right
  have hint_rhs : Integrable (fun x : Vec3 => η x * rF x) :=
    (hη_cont.mul hrF_cont).integrable_of_hasCompactSupport hη_cpt.mul_right
  have hvol_le_θ : (volume {x : Vec3 | F x ≤ 0}).toReal ≤ ∫ x : Vec3, θ x := by
    let S0 : Set Vec3 := {x : Vec3 | F x ≤ 0}
    have hS0_meas : MeasurableSet S0 :=
      (isClosed_le hF_cont continuous_const).measurableSet
    have hS0_sub : S0 ⊆ Metric.ball x₀ (2 * D₀) := by
      intro x hx
      have h1 : ‖x - x₀‖ ≤ D₀ := hbound x (le_trans hx (by linarith))
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hS0_lt_top : volume S0 < ⊤ :=
      lt_of_le_of_lt (measure_mono hS0_sub) measure_ball_lt_top
    have hint_ind : Integrable (S0.indicator fun _ : Vec3 => (1 : ℝ)) :=
      (integrableOn_const hS0_lt_top.ne).integrable_indicator hS0_meas
    have hval_ind : ∫ x : Vec3, S0.indicator (fun _ => (1 : ℝ)) x = (volume S0).toReal := by
      rw [integral_indicator hS0_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
    rw [← hval_ind]
    refine integral_mono hint_ind (hθ_cont.integrable_of_hasCompactSupport hθ_cpt) fun x => ?_
    by_cases hx : x ∈ S0
    · rw [Set.indicator_of_mem hx]
      have hle0 : F x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (le_of_lt hδ)
      dsimp only [θ, quinticStep1]
      simp [hle0]
    · rw [Set.indicator_of_notMem hx]
      exact (quinticStep1_bounds (F x / δ)).1
  calc
    3 * (volume {x : Vec3 | F x ≤ 0}).toReal
        ≤ 3 * ∫ x : Vec3, θ x := mul_le_mul_of_nonneg_left hvol_le_θ (by norm_num)
    _ = ∫ x : Vec3, η x * (∑ p : Fin 3, pderiv3 p F x * (x p - x₀ p)) := hsum_θ
    _ ≤ ∫ x : Vec3, D₀ * (η x * rF x) := integral_mono hint_lhs (hint_rhs.const_mul D₀) hpw_le
    _ = D₀ * ∫ x : Vec3, η x * rF x := integral_const_mul D₀ _

lemma minkowski_shell_curvature_eq3 {F : Vec3 → ℝ} (hF_c2 : ContDiff ℝ 2 F)
    {x₀ : Vec3} {D₀ δ₀ c₀ δ : ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ_half : δ ≤ δ₀ / 2)
    (hbound : ∀ x : Vec3, F x ≤ δ₀ → ‖x - x₀‖ ≤ D₀)
    (hcollar : ∀ x : Vec3, -δ₀ ≤ F x → F x ≤ δ₀ →
      c₀ ≤ Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)) :
    let η : Vec3 → ℝ := fun x => δ⁻¹ * quinticBump1 (F x / δ)
    let rSafe : Vec3 → ℝ := fun x =>
      Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2))
    let nSafe : Vec3 → Fin 3 → ℝ := fun x a => pderiv3 a F x / rSafe x
    ∫ x : Vec3, η x * (∑ q : Fin 3, (x q - x₀ q) * nSafe x q) *
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((if a = b then 1 else 0) - nSafe x a * nSafe x b) *
            pderiv3 a (pderiv3 b F) x) =
      2 * ∫ x : Vec3, η x * Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2) := by
  intro η rSafe nSafe
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hδ_le : δ ≤ δ₀ := by linarith
  have hF_diff : Differentiable ℝ F := (hF_c2.of_le one_le_two).differentiable one_ne_zero
  have hF_cont : Continuous F := hF_c2.continuous
  have hdF_c1 : ∀ p : Fin 3, ContDiff ℝ 1 (pderiv3 p F) := by
    intro p
    have h11 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 p)).contDiff.comp
      (hF_c2.fderiv_right (m := 1) h11)
  have hdF_diff : ∀ p : Fin 3, Differentiable ℝ (pderiv3 p F) :=
    fun p => (hdF_c1 p).differentiable one_ne_zero
  have hdF_cont : ∀ p : Fin 3, Continuous (pderiv3 p F) := fun p => (hdF_c1 p).continuous
  have hddF_cont : ∀ a b : Fin 3, Continuous (pderiv3 a (pderiv3 b F)) := fun a b =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).continuous.comp
      ((hdF_c1 b).continuous_fderiv one_ne_zero)
  let SF : Vec3 → ℝ := fun x => ∑ p : Fin 3, (pderiv3 p F x) ^ 2
  let rF : Vec3 → ℝ := fun x => Real.sqrt (SF x)
  have hSF_cont : Continuous SF := continuous_finsetSum _ fun p _ => (hdF_cont p).pow 2
  have hrF_cont : Continuous rF := Real.continuous_sqrt.comp hSF_cont
  have hrSafe_cont : Continuous rSafe :=
    Real.continuous_sqrt.comp (continuous_const.max hSF_cont)
  have hrSafe_pos : ∀ x : Vec3, 0 < rSafe x := by
    intro x
    dsimp only [rSafe]
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity : 0 < c₀ ^ 2 / 4) (le_max_left _ _))
  have hrSafe_ne : ∀ x : Vec3, rSafe x ≠ 0 := fun x => ne_of_gt (hrSafe_pos x)
  have hη_cont : Continuous η :=
    continuous_const.mul (continuous_quinticBump1.comp (hF_cont.div_const δ))
  let η' : Vec3 → ℝ := fun x => (δ⁻¹ ^ 2) * quinticBump1Deriv (F x / δ)
  have hη'_cont : Continuous η' :=
    continuous_const.mul (continuous_quinticBump1Deriv.comp (hF_cont.div_const δ))
  have hη_fderiv : ∀ (a : Fin 3) (x : Vec3),
      fderiv ℝ η x (basisVec3 a) = η' x * pderiv3 a F x := by
    intro a x
    have h1 : HasFDerivAt (fun y : Vec3 => F y / δ) (δ⁻¹ • fderiv ℝ F x) x := by
      simpa [div_eq_inv_mul] using ((hF_diff x).hasFDerivAt.const_mul δ⁻¹)
    have h2 : HasFDerivAt (fun y : Vec3 => quinticBump1 (F y / δ))
        (quinticBump1Deriv (F x / δ) • (δ⁻¹ • fderiv ℝ F x)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_quinticBump1 (F x / δ)).comp_hasFDerivAt x h1
    have h3 : HasFDerivAt η
        (δ⁻¹ • (quinticBump1Deriv (F x / δ) • (δ⁻¹ • fderiv ℝ F x))) x :=
      h2.const_mul δ⁻¹
    rw [h3.fderiv]
    simp [η', pderiv3, smul_eq_mul]
    ring
  have hη_diff : ∀ x : Vec3, DifferentiableAt ℝ η x := fun x => by
    have h1 : DifferentiableAt ℝ (fun y : Vec3 => F y / δ) x := by
      simpa only [div_eq_mul_inv] using (hF_diff x).mul_const δ⁻¹
    have h2 : DifferentiableAt ℝ (fun y : Vec3 => quinticBump1 (F y / δ)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_quinticBump1 (F x / δ)).differentiableAt.comp x h1
    exact h2.const_mul δ⁻¹
  let shellSet : Set Vec3 := {x : Vec3 | 0 ≤ F x ∧ F x ≤ δ}
  have hshell_closed : IsClosed shellSet :=
    (isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const)
  have hη_supp_shell : Function.support η ⊆ shellSet := by
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h0 : F x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (le_of_lt hδ)
      exact hx (by simp [η, quinticBump1, h0])
    · by_contra hgt; push Not at hgt
      have h1 : 1 ≤ F x / δ := (one_le_div hδ).mpr (le_of_lt hgt)
      have hn0 : ¬ F x / δ ≤ 0 := by linarith [div_pos (lt_trans hδ hgt) hδ]
      exact hx (by simp [η, quinticBump1, hn0, h1])
  have hη_tsupp_shell : tsupport η ⊆ shellSet :=
    closure_minimal hη_supp_shell hshell_closed
  have hshell_ball : shellSet ⊆ Metric.closedBall x₀ D₀ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hbound x (le_trans hx.2 hδ_le)
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ D₀)
      (hη_supp_shell.trans hshell_ball)
  have hη'_supp_shell : Function.support η' ⊆ shellSet := by
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h0 : F x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (le_of_lt hδ)
      exact hx (by simp [η', quinticBump1Deriv, h0])
    · by_contra hgt; push Not at hgt
      have h1 : 1 ≤ F x / δ := (one_le_div hδ).mpr (le_of_lt hgt)
      have hn0 : ¬ F x / δ ≤ 0 := by linarith [div_pos (lt_trans hδ hgt) hδ]
      exact hx (by simp [η', quinticBump1Deriv, hn0, h1])
  have hη'_cpt : HasCompactSupport η' :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ D₀)
      (hη'_supp_shell.trans hshell_ball)
  let U : Set Vec3 := {x : Vec3 | c₀ ^ 2 / 2 < SF x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hSF_cont
  have hshell_sub_U : shellSet ⊆ U := by
    intro x hx
    have hc : c₀ ≤ rF x := hcollar x (by linarith [hx.1]) (le_trans hx.2 hδ_le)
    have hsq : c₀ ^ 2 ≤ SF x := by
      have := pow_le_pow_left₀ (le_of_lt hc₀) hc 2
      rwa [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)] at this
    change c₀ ^ 2 / 2 < SF x
    nlinarith
  have hrSafe_eq_on_U : ∀ x ∈ U, rSafe x = rF x := by
    intro x hx
    change c₀ ^ 2 / 2 < SF x at hx
    dsimp only [rSafe, rF]
    rw [max_eq_right (by nlinarith)]
  let dotXF : Vec3 → ℝ := fun x => ∑ b : Fin 3, (x b - x₀ b) * pderiv3 b F x
  have hdotXF_cont : Continuous dotXF :=
    continuous_finsetSum _ fun b _ =>
      ((contDiff_coord3 (n := 1) b).continuous.sub continuous_const).mul (hdF_cont b)
  let W : Fin 3 → Vec3 → ℝ := fun a x =>
    rSafe x * (x a - x₀ a) - (dotXF x * pderiv3 a F x) * (rSafe x)⁻¹
  have hW_cont : ∀ a : Fin 3, Continuous (W a) := fun a =>
    (hrSafe_cont.mul ((contDiff_coord3 (n := 1) a).continuous.sub continuous_const)).sub
      ((hdotXF_cont.mul (hdF_cont a)).mul (hrSafe_cont.inv₀ hrSafe_ne))
  let drSafe : Fin 3 → Vec3 → ℝ := fun a x =>
    (∑ p : Fin 3, pderiv3 p F x * pderiv3 a (pderiv3 p F) x) * (rSafe x)⁻¹
  let ddotXF : Fin 3 → Vec3 → ℝ := fun a x =>
    pderiv3 a F x + ∑ b : Fin 3, (x b - x₀ b) * pderiv3 a (pderiv3 b F) x
  let dW_safe : Fin 3 → Vec3 → ℝ := fun a x =>
    (drSafe a x * (x a - x₀ a) + rSafe x) -
      (((ddotXF a x * pderiv3 a F x + dotXF x * pderiv3 a (pderiv3 a F) x) * (rSafe x)⁻¹) -
        (dotXF x * pderiv3 a F x) * (drSafe a x * ((rSafe x) ^ 2)⁻¹))
  have hdW_safe_cont : ∀ a : Fin 3, Continuous (dW_safe a) := by
    intro a
    have hdr_cont : Continuous (drSafe a) :=
      (continuous_finsetSum _ fun p _ => (hdF_cont p).mul (hddF_cont a p)).mul
        (hrSafe_cont.inv₀ hrSafe_ne)
    have hdd_cont : Continuous (ddotXF a) :=
      (hdF_cont a).add (continuous_finsetSum _ fun b _ =>
        ((contDiff_coord3 (n := 1) b).continuous.sub continuous_const).mul (hddF_cont a b))
    have hrsq_ne : ∀ x : Vec3, (rSafe x) ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (hrSafe_ne x)
    exact ((hdr_cont.mul ((contDiff_coord3 (n := 1) a).continuous.sub continuous_const)).add
      hrSafe_cont).sub
      (((hdd_cont.mul (hdF_cont a)).add (hdotXF_cont.mul (hddF_cont a a))).mul
        (hrSafe_cont.inv₀ hrSafe_ne) |>.sub
        ((hdotXF_cont.mul (hdF_cont a)).mul (hdr_cont.mul ((hrSafe_cont.pow 2).inv₀ hrsq_ne))))
  have hW_deriv_on_U : ∀ (a : Fin 3) {x : Vec3}, x ∈ U →
      DifferentiableAt ℝ (W a) x ∧ fderiv ℝ (W a) x (basisVec3 a) = dW_safe a x := by
    intro a x hxU
    have hSF_pos : 0 < SF x := lt_trans (by positivity : 0 < c₀ ^ 2 / 2) hxU
    have hrF_pos : 0 < rF x := Real.sqrt_pos.mpr hSF_pos
    have hrF_ne : rF x ≠ 0 := ne_of_gt hrF_pos
    have hev_r : rSafe =ᶠ[nhds x] rF := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact hrSafe_eq_on_U y hy
    have hSF_diff : DifferentiableAt ℝ SF x :=
      DifferentiableAt.fun_sum fun p _ => (hdF_diff p x).pow 2
    have hp_SF : pderiv3 a SF x =
        2 * ∑ p : Fin 3, pderiv3 p F x * pderiv3 a (pderiv3 p F) x := by
      dsimp only [SF]
      rw [pderiv3_sum univ a (f := fun p y => (pderiv3 p F y) ^ 2)
        (fun p _ => (hdF_diff p x).pow 2), mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [pderiv3_sq a (hdF_diff p x)]
      ring
    have hrF_hasFDeriv : HasFDerivAt rF ((1 / (2 * rF x)) • fderiv ℝ SF x) x :=
      (Real.hasDerivAt_sqrt (ne_of_gt hSF_pos)).comp_hasFDerivAt x hSF_diff.hasFDerivAt
    have hrSafe_hasFDeriv : HasFDerivAt rSafe ((1 / (2 * rF x)) • fderiv ℝ SF x) x :=
      hrF_hasFDeriv.congr_of_eventuallyEq hev_r
    have hrSafe_diff : DifferentiableAt ℝ rSafe x := hrSafe_hasFDeriv.differentiableAt
    have hp_rSafe : pderiv3 a rSafe x = drSafe a x := by
      unfold pderiv3
      rw [hrSafe_hasFDeriv.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      change (1 / (2 * rF x)) * pderiv3 a SF x = drSafe a x
      rw [hp_SF]
      dsimp only [drSafe]
      rw [hrSafe_eq_on_U x hxU]
      field_simp [hrF_ne]
    have hinv_hasFDeriv : HasFDerivAt (fun y : Vec3 => (rSafe y)⁻¹)
        ((- ((rSafe x) ^ 2)⁻¹) • fderiv ℝ rSafe x) x := by
      simpa only [Function.comp_def, neg_smul] using
        (hasDerivAt_inv (hrSafe_ne x)).comp_hasFDerivAt x hrSafe_diff.hasFDerivAt
    have hinv_diff : DifferentiableAt ℝ (fun y : Vec3 => (rSafe y)⁻¹) x :=
      hinv_hasFDeriv.differentiableAt
    have hp_inv : pderiv3 a (fun y : Vec3 => (rSafe y)⁻¹) x =
        - (drSafe a x * ((rSafe x) ^ 2)⁻¹) := by
      unfold pderiv3
      rw [hinv_hasFDeriv.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      change (- ((rSafe x) ^ 2)⁻¹) * pderiv3 a rSafe x = _
      rw [hp_rSafe]
      ring
    have hdot_diff : DifferentiableAt ℝ dotXF x :=
      DifferentiableAt.fun_sum fun b _ =>
        ((differentiableAt_coord3 b x).sub (differentiableAt_const (x₀ b))).mul (hdF_diff b x)
    have hp_dot : pderiv3 a dotXF x = ddotXF a x := by
      dsimp only [dotXF, ddotXF]
      rw [pderiv3_sum univ a (f := fun b y => (y b - x₀ b) * pderiv3 b F y) (fun b _ =>
        ((differentiableAt_coord3 b x).sub (differentiableAt_const (x₀ b))).mul (hdF_diff b x))]
      have hsum : (∑ b : Fin 3, pderiv3 a (fun y => (y b - x₀ b) * pderiv3 b F y) x) =
          (∑ b : Fin 3, (if a = b then 1 else 0) * pderiv3 b F x) +
            ∑ b : Fin 3, (x b - x₀ b) * pderiv3 a (pderiv3 b F) x := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        rw [pderiv3_mul a (f := fun y => y b - x₀ b) (g := pderiv3 b F)
            ((differentiableAt_coord3 b x).sub (differentiableAt_const (x₀ b)))
            (hdF_diff b x),
          pderiv3_sub a (f := fun y => y b) (g := fun _ => x₀ b)
            (differentiableAt_coord3 b x) (differentiableAt_const (x₀ b)),
          pderiv3_coord3 a b x, pderiv3_const, sub_zero]
      rw [hsum]
      simp
    have hlin_diff : DifferentiableAt ℝ (fun y : Vec3 => y a - x₀ a) x :=
      (differentiableAt_coord3 a x).sub (differentiableAt_const (x₀ a))
    have hp_lin : pderiv3 a (fun y : Vec3 => y a - x₀ a) x = 1 := by
      rw [pderiv3_sub a (differentiableAt_coord3 a x) (differentiableAt_const (x₀ a)),
        pderiv3_coord3 a a x, pderiv3_const]
      simp
    have hW1_diff : DifferentiableAt ℝ (fun y : Vec3 => rSafe y * (y a - x₀ a)) x :=
      hrSafe_diff.mul hlin_diff
    have hnum_diff : DifferentiableAt ℝ (fun y : Vec3 => dotXF y * pderiv3 a F y) x :=
      hdot_diff.mul (hdF_diff a x)
    have hW2_diff : DifferentiableAt ℝ
        (fun y : Vec3 => (dotXF y * pderiv3 a F y) * (rSafe y)⁻¹) x :=
      hnum_diff.mul hinv_diff
    have hW_diff : DifferentiableAt ℝ (W a) x := hW1_diff.sub hW2_diff
    refine ⟨hW_diff, ?_⟩
    change pderiv3 a (W a) x = dW_safe a x
    dsimp only [W]
    rw [pderiv3_sub a (f := fun y => rSafe y * (y a - x₀ a))
        (g := fun y => (dotXF y * pderiv3 a F y) * (rSafe y)⁻¹) hW1_diff hW2_diff,
      pderiv3_mul a (f := rSafe) (g := fun y => y a - x₀ a) hrSafe_diff hlin_diff,
      pderiv3_mul a (f := fun y => dotXF y * pderiv3 a F y)
        (g := fun y => (rSafe y)⁻¹) hnum_diff hinv_diff,
      pderiv3_mul a (f := dotXF) (g := pderiv3 a F) hdot_diff (hdF_diff a x),
      hp_rSafe, hp_lin, hp_dot, hp_inv]
    dsimp only [dW_safe]
    ring
  have hibp_a : ∀ a : Fin 3,
      ∫ x : Vec3, η x * dW_safe a x =
        - ∫ x : Vec3, (η' x * pderiv3 a F x) * W a x := by
    intro a
    have hprod_eq : (fun x : Vec3 => η x * fderiv ℝ (W a) x (basisVec3 a)) =
        fun x : Vec3 => η x * dW_safe a x := by
      ext x
      by_cases hη0 : η x = 0
      · simp [hη0]
      · have hxU : x ∈ U := hshell_sub_U (hη_supp_shell (Function.mem_support.mpr hη0))
        rw [(hW_deriv_on_U a hxU).2]
    have hint_fg : Integrable (fun x : Vec3 => η x * W a x) :=
      (hη_cont.mul (hW_cont a)).integrable_of_hasCompactSupport hη_cpt.mul_right
    have hint_fg' : Integrable (fun x : Vec3 => η x * fderiv ℝ (W a) x (basisVec3 a)) := by
      rw [hprod_eq]
      exact (hη_cont.mul (hdW_safe_cont a)).integrable_of_hasCompactSupport hη_cpt.mul_right
    have hint_f'g : Integrable (fun x : Vec3 => fderiv ℝ η x (basisVec3 a) * W a x) := by
      simp_rw [hη_fderiv a]
      exact ((hη'_cont.mul (hdF_cont a)).mul (hW_cont a)).integrable_of_hasCompactSupport
        hη'_cpt.mul_right.mul_right
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hint_f'g hint_fg' hint_fg
      (fun x _ => hη_diff x)
      (fun x hx => (hW_deriv_on_U a (hshell_sub_U (hη_tsupp_shell hx))).1)
    rw [hprod_eq] at h
    simpa only [hη_fderiv a] using h
  have hsum_zero : ∑ a : Fin 3, ∫ x : Vec3, η x * dW_safe a x = 0 := by
    simp_rw [hibp_a]
    have hint_rhs : ∀ a : Fin 3,
        Integrable (fun x : Vec3 => - ((η' x * pderiv3 a F x) * W a x)) := fun a =>
      (((hη'_cont.mul (hdF_cont a)).mul (hW_cont a)).integrable_of_hasCompactSupport
        hη'_cpt.mul_right.mul_right).neg
    have hneg_eq : ∀ a : Fin 3,
        - ∫ x : Vec3, (η' x * pderiv3 a F x) * W a x =
          ∫ x : Vec3, - ((η' x * pderiv3 a F x) * W a x) :=
      fun a => (integral_neg _).symm
    simp_rw [hneg_eq, ← integral_finsetSum univ (fun a _ => hint_rhs a)]
    have hpw0 : ∀ x : Vec3,
        (∑ a : Fin 3, - ((η' x * pderiv3 a F x) * W a x)) = 0 := by
      intro x
      by_cases hη'0 : η' x = 0
      · simp [hη'0]
      · have hxU : x ∈ U := hshell_sub_U (hη'_supp_shell (Function.mem_support.mpr hη'0))
        have hr_eq : rSafe x = rF x := hrSafe_eq_on_U x hxU
        have hr_ne : rSafe x ≠ 0 := hrSafe_ne x
        have hr_sq : (rSafe x) ^ 2 = ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
          rw [hr_eq]
          exact Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)
        have northog : ∑ a : Fin 3, pderiv3 a F x * W a x = 0 := by
          dsimp only [W, dotXF]
          field_simp [hr_ne]
          rw [hr_sq]
          simp only [Fin.sum_univ_three]
          ring
        calc
          (∑ a : Fin 3, - ((η' x * pderiv3 a F x) * W a x))
              = - (η' x * ∑ a : Fin 3, pderiv3 a F x * W a x) := by
                rw [mul_sum, ← sum_neg_distrib]
                exact sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [northog, mul_zero, neg_zero]
    simp_rw [hpw0, integral_zero]
  have hint_dW : ∀ a : Fin 3, Integrable (fun x : Vec3 => η x * dW_safe a x) := fun a =>
    (hη_cont.mul (hdW_safe_cont a)).integrable_of_hasCompactSupport hη_cpt.mul_right
  rw [← integral_finsetSum univ (fun a _ => hint_dW a)] at hsum_zero
  have hdiv_alg : ∀ x : Vec3,
      (∑ a : Fin 3, η x * dW_safe a x) =
        2 * (η x * rF x) -
          η x * (∑ q : Fin 3, (x q - x₀ q) * nSafe x q) *
            (∑ a : Fin 3, ∑ b : Fin 3,
              ((if a = b then 1 else 0) - nSafe x a * nSafe x b) *
                pderiv3 a (pderiv3 b F) x) := by
    intro x
    by_cases hη0 : η x = 0
    · simp [hη0]
    · have hxU : x ∈ U := hshell_sub_U (hη_supp_shell (Function.mem_support.mpr hη0))
      have hr_eq : rSafe x = rF x := hrSafe_eq_on_U x hxU
      have hr_ne : rSafe x ≠ 0 := hrSafe_ne x
      have hr_sq : (rSafe x) ^ 2 = ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
        rw [hr_eq]
        exact Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)
      have h01 := pderiv3_comm 0 1 (hF_c2.contDiffAt (x := x))
      have h02 := pderiv3_comm 0 2 (hF_c2.contDiffAt (x := x))
      have h12 := pderiv3_comm 1 2 (hF_c2.contDiffAt (x := x))
      have h10 : pderiv3 1 (pderiv3 0 F) x = pderiv3 0 (pderiv3 1 F) x := h01.symm
      have h20 : pderiv3 2 (pderiv3 0 F) x = pderiv3 0 (pderiv3 2 F) x := h02.symm
      have h21 : pderiv3 2 (pderiv3 1 F) x = pderiv3 1 (pderiv3 2 F) x := h12.symm
      rw [← hr_eq]
      dsimp only [dW_safe, drSafe, ddotXF, dotXF, nSafe]
      simp only [Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        inv_eq_one_div, h10, h20, h21]
      field_simp [hr_ne]
      ring_nf
      simp only [show rSafe x ^ 4 = (rSafe x ^ 2) ^ 2 by ring, hr_sq, Fin.sum_univ_three]
      ring
  simp_rw [hdiv_alg] at hsum_zero
  have hint1 : Integrable (fun x : Vec3 => 2 * (η x * rF x)) :=
    ((hη_cont.mul hrF_cont).integrable_of_hasCompactSupport hη_cpt.mul_right).const_mul 2
  have hnSafe_cont : ∀ q : Fin 3, Continuous (fun x : Vec3 => nSafe x q) := fun q =>
    (hdF_cont q).div hrSafe_cont hrSafe_ne
  have hint2 : Integrable (fun x : Vec3 =>
      η x * (∑ q : Fin 3, (x q - x₀ q) * nSafe x q) *
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((if a = b then 1 else 0) - nSafe x a * nSafe x b) *
            pderiv3 a (pderiv3 b F) x)) := by
    have hcont_rest : Continuous (fun x : Vec3 =>
        (∑ q : Fin 3, (x q - x₀ q) * nSafe x q) *
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((if a = b then 1 else 0) - nSafe x a * nSafe x b) *
              pderiv3 a (pderiv3 b F) x)) :=
      (continuous_finsetSum _ fun q _ =>
        ((contDiff_coord3 (n := 1) q).continuous.sub continuous_const).mul (hnSafe_cont q)).mul
        (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.sub ((hnSafe_cont a).mul (hnSafe_cont b))).mul (hddF_cont a b))
    have hrew : (fun x : Vec3 =>
        η x * (∑ q : Fin 3, (x q - x₀ q) * nSafe x q) *
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((if a = b then 1 else 0) - nSafe x a * nSafe x b) *
              pderiv3 a (pderiv3 b F) x)) =
        fun x : Vec3 => η x * ((∑ q : Fin 3, (x q - x₀ q) * nSafe x q) *
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((if a = b then 1 else 0) - nSafe x a * nSafe x b) *
              pderiv3 a (pderiv3 b F) x)) := by ext x; ring
    rw [hrew]
    exact (hη_cont.mul hcont_rest).integrable_of_hasCompactSupport hη_cpt.mul_right
  rw [integral_sub hint1 hint2, integral_const_mul] at hsum_zero
  linarith

/-! ### 4. Position-weighted compensated vacuum flux & quantitative `C¹` calculus -/

lemma integrable_of_continuousOn_open_of_support_subset_compact
    {φ : Vec3 → ℝ} {U K : Set Vec3}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hsupp : Function.support φ ⊆ K) (hcont : ContinuousOn φ U) :
    Integrable φ := by
  have hglob : Continuous φ := continuous_iff_continuousAt.mpr fun x => by
    by_cases hxK : x ∈ K
    · exact (hcont x (hKU hxK)).continuousAt (hU.mem_nhds (hKU hxK))
    · have hev : (0 : Vec3 → ℝ) =ᶠ[nhds x] φ := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        symm
        exact Function.notMem_support.mp fun hmem => hy (hsupp hmem)
      exact continuousAt_const.congr hev
  exact hglob.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK hsupp)

lemma pderiv3_inv (i : Fin 3) {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => (f y)⁻¹) x ∧
      pderiv3 i (fun y => (f y)⁻¹) x = - (pderiv3 i f x / (f x) ^ 2) := by
  have hfd : HasFDerivAt (fun y : Vec3 => (f y)⁻¹)
      ((- ((f x) ^ 2)⁻¹) • fderiv ℝ f x) x := by
    simpa only [Function.comp_def, neg_smul] using
      (hasDerivAt_inv hne).comp_hasFDerivAt x hf.hasFDerivAt
  refine ⟨hfd.differentiableAt, ?_⟩
  unfold pderiv3
  rw [hfd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

lemma pderiv3_sqrt (i : Fin 3) {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x) :
    DifferentiableAt ℝ (fun y => Real.sqrt (f y)) x ∧
      pderiv3 i (fun y => Real.sqrt (f y)) x =
        pderiv3 i f x / (2 * Real.sqrt (f x)) := by
  have hfd : HasFDerivAt (fun y : Vec3 => Real.sqrt (f y))
      ((1 / (2 * Real.sqrt (f x))) • fderiv ℝ f x) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp_hasFDerivAt x hf.hasFDerivAt
  refine ⟨hfd.differentiableAt, ?_⟩
  unfold pderiv3
  rw [hfd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- Directional `C¹` regularity on an open set `U ⊆ ℝ³`: `f` is differentiable at every point of `U`
and `∂_i f` is continuous at every point of `U`. -/
def IsC1InDirOn3 (i : Fin 3) (U : Set Vec3) (f : Vec3 → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ f x) ∧ (∀ x ∈ U, ContinuousAt (pderiv3 i f) x)

lemma IsC1InDirOn3.continuousOn {i : Fin 3} {U : Set Vec3} {f : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) : ContinuousOn f U :=
  fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt

lemma IsC1InDirOn3.pderiv3_continuousOn {i : Fin 3} {U : Set Vec3} {f : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) : ContinuousOn (pderiv3 i f) U :=
  fun x hx => (hf.2 x hx).continuousWithinAt

lemma IsC1InDirOn3.const (i : Fin 3) (U : Set Vec3) (c : ℝ) :
    IsC1InDirOn3 i U (fun _ => c) := by
  refine ⟨fun x _ => differentiableAt_const c, fun x _ => ?_⟩
  have h0 : pderiv3 i (fun _ : Vec3 => c) = fun _ => 0 := by ext y; exact pderiv3_const i c y
  rw [h0]
  exact continuousAt_const

lemma IsC1InDirOn3.neg {i : Fin 3} {U : Set Vec3} {f : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) : IsC1InDirOn3 i U (fun y => - f y) := by
  refine ⟨fun x hx => (hf.1 x hx).neg, fun x hx => ?_⟩
  have hneg : pderiv3 i (fun y => - f y) = fun y => - pderiv3 i f y := by
    ext y; exact pderiv3_neg i f y
  rw [hneg]
  exact (hf.2 x hx).neg

lemma IsC1InDirOn3.add {i : Fin 3} {U : Set Vec3} (hU : IsOpen U) {f g : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) (hg : IsC1InDirOn3 i U g) :
    IsC1InDirOn3 i U (fun y => f y + g y) := by
  refine ⟨fun x hx => (hf.1 x hx).add (hg.1 x hx), fun x hx => ?_⟩
  refine ((hf.2 x hx).add (hg.2 x hx)).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (pderiv3_add i (hf.1 y hy) (hg.1 y hy)).symm

lemma IsC1InDirOn3.sub {i : Fin 3} {U : Set Vec3} (hU : IsOpen U) {f g : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) (hg : IsC1InDirOn3 i U g) :
    IsC1InDirOn3 i U (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hU hg.neg

lemma IsC1InDirOn3.const_mul {i : Fin 3} {U : Set Vec3} (hU : IsOpen U) (c : ℝ) {f : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) : IsC1InDirOn3 i U (fun y => c * f y) := by
  refine ⟨fun x hx => (hf.1 x hx).const_mul c, fun x hx => ?_⟩
  have hc_cont : ContinuousAt (fun _ : Vec3 => c) x := continuousAt_const
  refine (hc_cont.mul (hf.2 x hx)).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (pderiv3_const_mul i c (hf.1 y hy)).symm

lemma IsC1InDirOn3.mul {i : Fin 3} {U : Set Vec3} (hU : IsOpen U) {f g : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) (hg : IsC1InDirOn3 i U g) :
    IsC1InDirOn3 i U (fun y => f y * g y) := by
  refine ⟨fun x hx => (hf.1 x hx).mul (hg.1 x hx), fun x hx => ?_⟩
  refine (((hf.2 x hx).mul (hg.1 x hx).continuousAt).add
    ((hf.1 x hx).continuousAt.mul (hg.2 x hx))).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (pderiv3_mul i (hf.1 y hy) (hg.1 y hy)).symm

lemma IsC1InDirOn3.fin3_sum {i : Fin 3} {U : Set Vec3} (hU : IsOpen U)
    {f : Fin 3 → Vec3 → ℝ} (hf : ∀ a : Fin 3, IsC1InDirOn3 i U (f a)) :
    IsC1InDirOn3 i U (fun y => ∑ a : Fin 3, f a y) := by
  have hrew : (fun y : Vec3 => ∑ a : Fin 3, f a y) =
      fun y => (f 0 y + f 1 y) + f 2 y := by
    ext y; simp [Fin.sum_univ_three, add_assoc]
  rw [hrew]
  exact ((hf 0).add hU (hf 1)).add hU (hf 2)

lemma IsC1InDirOn3.inv {i : Fin 3} {U : Set Vec3} (hU : IsOpen U) {f : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) (hne : ∀ x ∈ U, f x ≠ 0) :
    IsC1InDirOn3 i U (fun y => (f y)⁻¹) := by
  refine ⟨fun x hx => (pderiv3_inv i (hf.1 x hx) (hne x hx)).1, fun x hx => ?_⟩
  refine (((hf.2 x hx).div ((hf.1 x hx).continuousAt.pow 2)
    (pow_ne_zero 2 (hne x hx))).neg).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (pderiv3_inv i (hf.1 y hy) (hne y hy)).2.symm

lemma IsC1InDirOn3.sqrt {i : Fin 3} {U : Set Vec3} (hU : IsOpen U) {f : Vec3 → ℝ}
    (hf : IsC1InDirOn3 i U f) (hpos : ∀ x ∈ U, 0 < f x) :
    IsC1InDirOn3 i U (fun y => Real.sqrt (f y)) := by
  refine ⟨fun x hx => (pderiv3_sqrt i (hf.1 x hx) (hpos x hx)).1, fun x hx => ?_⟩
  have hden_ne : 2 * Real.sqrt (f x) ≠ 0 :=
    ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (hpos x hx)))
  refine ((hf.2 x hx).div
    (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (hf.1 x hx).continuousAt))
    hden_ne).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (pderiv3_sqrt i (hf.1 y hy) (hpos y hy)).2.symm

lemma IsC1InDirOn3.of_contDiffAt_one (i : Fin 3) {U : Set Vec3} {f : Vec3 → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    IsC1InDirOn3 i U f := by
  refine ⟨fun x hx => (hf x hx).differentiableAt one_ne_zero, fun x hx => ?_⟩
  let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)
  have h01 : ((0 : ℕ∞ω) + 1) ≤ 1 := by norm_num
  have hfd : ContinuousAt (fderiv ℝ f) x := ((hf x hx).fderiv_right (m := 0) h01).continuousAt
  exact ev.continuous.continuousAt.comp hfd

lemma IsC1InDirOn3.pderiv3_of_contDiffAt_two (i j : Fin 3) {U : Set Vec3} {f : Vec3 → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ 2 f x) :
    IsC1InDirOn3 i U (pderiv3 j f) := by
  refine IsC1InDirOn3.of_contDiffAt_one i fun x hx => ?_
  let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  exact ev.contDiff.contDiffAt.comp x ((hf x hx).fderiv_right (m := 1) h12)

lemma IsC1InDirOn3.compensatedNormalForm {i : Fin 3} {U : Set Vec3} (hU : IsOpen U)
    {G : Vec3 → Fin 3 → Fin 3 → ℝ} {n : Vec3 → Fin 3 → ℝ}
    {D : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hG : ∀ a b : Fin 3, IsC1InDirOn3 i U (fun y => G y a b))
    (hn : ∀ a : Fin 3, IsC1InDirOn3 i U (fun y => n y a))
    (hD : ∀ a b k : Fin 3, IsC1InDirOn3 i U (fun y => D y a b k)) :
    IsC1InDirOn3 i U (fun y => compensatedNormalForm3 (G y) (n y) (D y)) := by
  unfold compensatedNormalForm3
  dsimp only
  have hV : ∀ a : Fin 3, IsC1InDirOn3 i U (fun y => ∑ e : Fin 3, G y a e * n y e) :=
    fun a => IsC1InDirOn3.fin3_sum hU fun e => (hG a e).mul hU (hn e)
  have hs2 : IsC1InDirOn3 i U (fun y => ∑ a : Fin 3, n y a * ∑ e : Fin 3, G y a e * n y e) :=
    IsC1InDirOn3.fin3_sum hU fun a => (hn a).mul hU (hV a)
  have hgam : ∀ c a b : Fin 3, IsC1InDirOn3 i U
      (fun y => (1 / 2 : ℝ) * ∑ d : Fin 3, G y c d * (D y b d a + D y a d b - D y a b d)) :=
    fun c a b => (IsC1InDirOn3.fin3_sum hU fun d =>
      (hG c d).mul hU (((hD b d a).add hU (hD a d b)).sub hU (hD a b d))).const_mul hU (1 / 2 : ℝ)
  have hT1 : IsC1InDirOn3 i U (fun y =>
      - ∑ a : Fin 3, ∑ b : Fin 3,
        ((∑ c : Fin 3, n y c * ∑ e : Fin 3, G y c e * n y e) * G y a b -
          (∑ e : Fin 3, G y a e * n y e) * (∑ e : Fin 3, G y b e * n y e)) *
        (∑ c : Fin 3,
          ((1 / 2 : ℝ) * ∑ d : Fin 3, G y c d * (D y b d a + D y a d b - D y a b d)) * n y c)) :=
    (IsC1InDirOn3.fin3_sum hU fun a => IsC1InDirOn3.fin3_sum hU fun b =>
      ((hs2.mul hU (hG a b)).sub hU ((hV a).mul hU (hV b))).mul hU
        (IsC1InDirOn3.fin3_sum hU fun c => (hgam c a b).mul hU (hn c))).neg
  have hWn : IsC1InDirOn3 i U (fun y =>
      ∑ m : Fin 3,
        ((∑ p : Fin 3, ∑ q : Fin 3, G y p q *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G y m d * (D y q d p + D y p d q - D y p q d))) -
         (∑ p : Fin 3, ∑ q : Fin 3, G y p m *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G y q d * (D y q d p + D y p d q - D y p q d)))) *
        n y m) :=
    IsC1InDirOn3.fin3_sum hU fun m =>
      (((IsC1InDirOn3.fin3_sum hU fun p => IsC1InDirOn3.fin3_sum hU fun q =>
          (hG p q).mul hU (hgam m p q)).sub hU
        (IsC1InDirOn3.fin3_sum hU fun p => IsC1InDirOn3.fin3_sum hU fun q =>
          (hG p m).mul hU (hgam q p q))).mul hU (hn m))
  have hT2 : IsC1InDirOn3 i U (fun y =>
      (1 / 2 : ℝ) * (∑ a : Fin 3, n y a * ∑ e : Fin 3, G y a e * n y e) *
        ∑ m : Fin 3,
          ((∑ p : Fin 3, ∑ q : Fin 3, G y p q *
              ((1 / 2 : ℝ) * ∑ d : Fin 3, G y m d * (D y q d p + D y p d q - D y p q d))) -
           (∑ p : Fin 3, ∑ q : Fin 3, G y p m *
              ((1 / 2 : ℝ) * ∑ d : Fin 3, G y q d * (D y q d p + D y p d q - D y p q d)))) *
          n y m) :=
    (hs2.const_mul hU (1 / 2 : ℝ)).mul hU hWn
  exact hT1.add hU hT2

/-- Quantitative pointwise value and `i`-th partial derivative bound at `x ∈ ℝ³`. -/
def BoundedC1At3 (i : Fin 3) (x : Vec3) (f : Vec3 → ℝ) (M D : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ |f x| ≤ M ∧ |pderiv3 i f x| ≤ D

lemma BoundedC1At3.mono {i : Fin 3} {x : Vec3} {f : Vec3 → ℝ} {M M' D D' : ℝ}
    (hM : M ≤ M') (hD : D ≤ D') (hf : BoundedC1At3 i x f M D) :
    BoundedC1At3 i x f M' D' :=
  ⟨hf.1, hf.2.1.trans hM, hf.2.2.trans hD⟩

lemma BoundedC1At3.const (i : Fin 3) (x : Vec3) (c : ℝ) :
    BoundedC1At3 i x (fun _ => c) |c| 0 :=
  ⟨differentiableAt_const c, le_rfl, by rw [pderiv3_const, abs_zero]⟩

lemma BoundedC1At3.neg {i : Fin 3} {x : Vec3} {f : Vec3 → ℝ} {M D : ℝ}
    (hf : BoundedC1At3 i x f M D) :
    BoundedC1At3 i x (fun y => - f y) M D :=
  ⟨hf.1.neg, by simpa only [abs_neg] using hf.2.1,
    by rw [pderiv3_neg, abs_neg]; exact hf.2.2⟩

lemma BoundedC1At3.add {i : Fin 3} {x : Vec3} {f g : Vec3 → ℝ} {M₁ D₁ M₂ D₂ : ℝ}
    (hf : BoundedC1At3 i x f M₁ D₁) (hg : BoundedC1At3 i x g M₂ D₂) :
    BoundedC1At3 i x (fun y => f y + g y) (M₁ + M₂) (D₁ + D₂) :=
  ⟨hf.1.add hg.1, (abs_add_le _ _).trans (add_le_add hf.2.1 hg.2.1),
    by rw [pderiv3_add i hf.1 hg.1]; exact (abs_add_le _ _).trans (add_le_add hf.2.2 hg.2.2)⟩

lemma BoundedC1At3.sub {i : Fin 3} {x : Vec3} {f g : Vec3 → ℝ} {M₁ D₁ M₂ D₂ : ℝ}
    (hf : BoundedC1At3 i x f M₁ D₁) (hg : BoundedC1At3 i x g M₂ D₂) :
    BoundedC1At3 i x (fun y => f y - g y) (M₁ + M₂) (D₁ + D₂) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma BoundedC1At3.const_mul {i : Fin 3} {x : Vec3} (c : ℝ) {f : Vec3 → ℝ} {M D : ℝ}
    (hf : BoundedC1At3 i x f M D) :
    BoundedC1At3 i x (fun y => c * f y) (|c| * M) (|c| * D) :=
  ⟨hf.1.const_mul c,
    by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf.2.1 (abs_nonneg c),
    by rw [pderiv3_const_mul i c hf.1, abs_mul]
       exact mul_le_mul_of_nonneg_left hf.2.2 (abs_nonneg c)⟩

lemma BoundedC1At3.mul {i : Fin 3} {x : Vec3} {f g : Vec3 → ℝ} {M₁ D₁ M₂ D₂ : ℝ}
    (hf : BoundedC1At3 i x f M₁ D₁) (hg : BoundedC1At3 i x g M₂ D₂) :
    BoundedC1At3 i x (fun y => f y * g y) (M₁ * M₂) (D₁ * M₂ + M₁ * D₂) := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hf.2.1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans hg.2.1
  refine ⟨hf.1.mul hg.1, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hf.2.1 hg.2.1 (abs_nonneg _) hM₁
  · rw [pderiv3_mul i hf.1 hg.1]
    calc
      |pderiv3 i f x * g x + f x * pderiv3 i g x|
          ≤ |pderiv3 i f x * g x| + |f x * pderiv3 i g x| := abs_add_le _ _
      _ = |pderiv3 i f x| * |g x| + |f x| * |pderiv3 i g x| := by rw [abs_mul, abs_mul]
      _ ≤ D₁ * M₂ + M₁ * D₂ :=
          add_le_add (mul_le_mul hf.2.2 hg.2.1 (abs_nonneg _) ((abs_nonneg _).trans hf.2.2))
            (mul_le_mul hf.2.1 hg.2.2 (abs_nonneg _) hM₁)

lemma BoundedC1At3.fin3_sum {i : Fin 3} {x : Vec3} {f : Fin 3 → Vec3 → ℝ} {M D : ℝ}
    (hf : ∀ a : Fin 3, BoundedC1At3 i x (f a) M D) :
    BoundedC1At3 i x (fun y => ∑ a : Fin 3, f a y) (3 * M) (3 * D) := by
  have hrew : (fun y : Vec3 => ∑ a : Fin 3, f a y) =
      fun y => (f 0 y + f 1 y) + f 2 y := by
    ext y; simp [Fin.sum_univ_three, add_assoc]
  rw [hrew]
  exact (((hf 0).add (hf 1)).add (hf 2)).mono (by linarith) (by linarith)

lemma BoundedC1At3.inv {i : Fin 3} {x : Vec3} {f : Vec3 → ℝ} {M D c : ℝ}
    (hc : 0 < c) (hlb : c ≤ f x) (hf : BoundedC1At3 i x f M D) :
    BoundedC1At3 i x (fun y => (f y)⁻¹) c⁻¹ (D / c ^ 2) := by
  have hfx_pos : 0 < f x := lt_of_lt_of_le hc hlb
  obtain ⟨hd, hp⟩ := pderiv3_inv i hf.1 (ne_of_gt hfx_pos)
  refine ⟨hd, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr hfx_pos)]
    exact inv_anti₀ hc hlb
  · rw [hp, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hfx_pos)]
    calc
      |pderiv3 i f x| / (f x) ^ 2 ≤ D / (f x) ^ 2 :=
          div_le_div_of_nonneg_right hf.2.2 (sq_nonneg _)
      _ ≤ D / c ^ 2 :=
          div_le_div_of_nonneg_left ((abs_nonneg _).trans hf.2.2) (sq_pos_of_pos hc)
            (pow_le_pow_left₀ (le_of_lt hc) hlb 2)

lemma BoundedC1At3.sqrt {i : Fin 3} {x : Vec3} {f : Vec3 → ℝ} {M D c : ℝ}
    (hc : 0 < c) (hlb : c ^ 2 ≤ f x) (hf : BoundedC1At3 i x f M D) :
    BoundedC1At3 i x (fun y => Real.sqrt (f y)) (Real.sqrt M) (D / (2 * c)) := by
  have hfx_pos : 0 < f x := lt_of_lt_of_le (sq_pos_of_pos hc) hlb
  obtain ⟨hd, hp⟩ := pderiv3_sqrt i hf.1 hfx_pos
  have hc_sqrt : c ≤ Real.sqrt (f x) := Real.le_sqrt_of_sq_le hlb
  refine ⟨hd, ?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans hf.2.1)
  · rw [hp, abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hfx_pos))]
    calc
      |pderiv3 i f x| / (2 * Real.sqrt (f x)) ≤ D / (2 * Real.sqrt (f x)) :=
          div_le_div_of_nonneg_right hf.2.2 (by positivity)
      _ ≤ D / (2 * c) :=
          div_le_div_of_nonneg_left ((abs_nonneg _).trans hf.2.2) (mul_pos two_pos hc)
            (by linarith)

lemma BoundedC1At3.compensatedNormalForm {i : Fin 3} {x : Vec3}
    {G : Vec3 → Fin 3 → Fin 3 → ℝ} {n : Vec3 → Fin 3 → ℝ}
    {D : Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {DG Dn : ℝ}
    (hDG_nn : 0 ≤ DG) (hDn_nn : 0 ≤ Dn)
    (hG : ∀ a b : Fin 3, BoundedC1At3 i x (fun y => G y a b) 2 DG)
    (hn : ∀ a : Fin 3, BoundedC1At3 i x (fun y => n y a) 1 Dn)
    (hD : ∀ a b k : Fin 3, BoundedC1At3 i x (fun y => D y a b k) 1 Dn) :
    BoundedC1At3 i x
      (fun y => compensatedNormalForm3 (G y) (n y) (D y))
      30000 (1500000 * DG + 110000 * Dn) := by
  unfold compensatedNormalForm3
  dsimp only
  have hV : ∀ a : Fin 3,
      BoundedC1At3 i x (fun y => ∑ e : Fin 3, G y a e * n y e)
        6 (3 * (DG * 1 + 2 * Dn)) :=
    fun a => (BoundedC1At3.fin3_sum fun e => (hG a e).mul (hn e)).mono (by norm_num) le_rfl
  have hs2 :
      BoundedC1At3 i x (fun y => ∑ a : Fin 3, n y a * ∑ e : Fin 3, G y a e * n y e)
        18 (324 * DG + 36 * Dn) :=
    (BoundedC1At3.fin3_sum fun a => (hn a).mul (hV a)).mono (by norm_num) (by linarith)
  have hgam : ∀ c a b : Fin 3,
      BoundedC1At3 i x
        (fun y => (1 / 2 : ℝ) * ∑ d : Fin 3, G y c d * (D y b d a + D y a d b - D y a b d))
        9 (162 * DG + 9 * Dn) := fun c a b =>
    ((BoundedC1At3.fin3_sum fun d =>
      (hG c d).mul (((hD b d a).add (hD a d b)).sub (hD a b d))).const_mul (1 / 2 : ℝ)).mono
      (by norm_num) (by norm_num; linarith)
  have hT1 :
      BoundedC1At3 i x (fun y =>
        - ∑ a : Fin 3, ∑ b : Fin 3,
          ((∑ c : Fin 3, n y c * ∑ e : Fin 3, G y c e * n y e) * G y a b -
            (∑ e : Fin 3, G y a e * n y e) * (∑ e : Fin 3, G y b e * n y e)) *
          (∑ c : Fin 3,
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G y c d * (D y b d a + D y a d b - D y a b d)) * n y c))
        17496 (944784 * DG + 69984 * Dn) :=
    ((BoundedC1At3.fin3_sum fun a => BoundedC1At3.fin3_sum fun b =>
      ((hs2.mul (hG a b)).sub ((hV a).mul (hV b))).mul
        (BoundedC1At3.fin3_sum fun c => (hgam c a b).mul (hn c))).neg).mono
      (by norm_num) (by linarith)
  have hWn :
      BoundedC1At3 i x (fun y =>
        ∑ m : Fin 3,
          ((∑ p : Fin 3, ∑ q : Fin 3, G y p q *
              ((1 / 2 : ℝ) * ∑ d : Fin 3, G y m d * (D y q d p + D y p d q - D y p q d))) -
           (∑ p : Fin 3, ∑ q : Fin 3, G y p m *
              ((1 / 2 : ℝ) * ∑ d : Fin 3, G y q d * (D y q d p + D y p d q - D y p q d)))) *
          n y m)
        972 (34992 * DG + 1944 * Dn) :=
    (BoundedC1At3.fin3_sum fun m =>
      (((BoundedC1At3.fin3_sum fun p => BoundedC1At3.fin3_sum fun q =>
          (hG p q).mul (hgam m p q)).sub
        (BoundedC1At3.fin3_sum fun p => BoundedC1At3.fin3_sum fun q =>
          (hG p m).mul (hgam q p q))).mul (hn m))).mono
      (by norm_num) (by linarith)
  have hT2 :
      BoundedC1At3 i x (fun y =>
        (1 / 2 : ℝ) * (∑ a : Fin 3, n y a * ∑ e : Fin 3, G y a e * n y e) *
          ∑ m : Fin 3,
            ((∑ p : Fin 3, ∑ q : Fin 3, G y p q *
                ((1 / 2 : ℝ) * ∑ d : Fin 3, G y m d * (D y q d p + D y p d q - D y p q d))) -
             (∑ p : Fin 3, ∑ q : Fin 3, G y p m *
                ((1 / 2 : ℝ) * ∑ d : Fin 3, G y q d * (D y q d p + D y p d q - D y p q d)))) *
            n y m)
        8748 (472392 * DG + 34992 * Dn) :=
    ((hs2.const_mul (1 / 2 : ℝ)).mul hWn).mono
      (by norm_num) (by norm_num; linarith)
  exact (hT1.add hT2).mono (by norm_num) (by linarith)

/-- Vector triple-product cross coefficients `(C × n)_k = ∑_m C_m * curlCrossCoeff3 n m k`. -/
def curlCrossCoeff3 (n : Fin 3 → ℝ) (m k : Fin 3) : ℝ :=
  match m, k with
  | 0, 0 => 0
  | 0, 1 => - n 2
  | 0, 2 => n 1
  | 1, 0 => n 2
  | 1, 1 => 0
  | 1, 2 => - n 0
  | 2, 0 => - n 1
  | 2, 1 => n 0
  | 2, 2 => 0

/-- Elementary `(p, q, m)` basis tensor for decomposing `tangentialGrad3` into normal traces
of the divergence-free vector fields `curlGrad3 m`. -/
def curlBasisTensor3 (n : Fin 3 → ℝ) (p q m : Fin 3) (a b k : Fin 3) : ℝ :=
  if a = p ∧ b = q then curlCrossCoeff3 n m k else 0

lemma tangentialGrad3_eq_sum_curlCrossCoeff3 (n : Fin 3 → ℝ) (h : Vec3 → ℝ) (x : Vec3)
    (hn : ∑ r : Fin 3, (n r) ^ 2 = 1) (k : Fin 3) :
    tangentialGrad3 n h x k =
      ∑ m : Fin 3, (∑ r : Fin 3, curlGrad3 m h x r * n r) * curlCrossCoeff3 n m k := by
  simp only [Fin.sum_univ_three] at hn ⊢
  unfold tangentialGrad3 curlGrad3 curlCrossCoeff3
  simp only [Fin.sum_univ_three]
  fin_cases k <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    calc
      pderiv3 _ h x - n _ * (n 0 * pderiv3 0 h x + n 1 * pderiv3 1 h x + n 2 * pderiv3 2 h x)
          = pderiv3 _ h x * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) -
              n _ * (n 0 * pderiv3 0 h x + n 1 * pderiv3 1 h x + n 2 * pderiv3 2 h x) := by
            rw [hn, mul_one]
      _ = _ := by ring

lemma compensatedNormalForm3_zero (G : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) :
    compensatedNormalForm3 G n (fun _ _ _ => 0) = 0 := by
  unfold compensatedNormalForm3
  simp

lemma compensatedNormalForm3_smul (G : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (c : ℝ)
    (D : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    compensatedNormalForm3 G n (fun a b k => c * D a b k) =
      c * compensatedNormalForm3 G n D := by
  unfold compensatedNormalForm3
  dsimp only
  simp only [Fin.sum_univ_three]
  ring

lemma compensatedNormalForm3_sum {ι : Type*} (s : Finset ι)
    (G : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (D : ι → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    compensatedNormalForm3 G n (fun a b k => ∑ i ∈ s, D i a b k) =
      ∑ i ∈ s, compensatedNormalForm3 G n (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [compensatedNormalForm3_zero]
  | @insert i₀ s hi₀ ih =>
    simp_rw [sum_insert hi₀]
    rw [compensatedNormalForm3_add, ih]

lemma compensatedNormalForm3_tangentialGrad3_eq (G : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (H : Fin 3 → Fin 3 → Vec3 → ℝ) (x : Vec3)
    (hn : ∑ r : Fin 3, (n r) ^ 2 = 1) :
    compensatedNormalForm3 G n (fun a b k => tangentialGrad3 n (H a b) x k) =
      ∑ r : Fin 3,
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
          compensatedNormalForm3 G n (curlBasisTensor3 n p q m) *
            curlGrad3 m (H p q) x r) * n r := by
  have hDT : (fun a b k : Fin 3 => tangentialGrad3 n (H a b) x k) =
      fun a b k : Fin 3 =>
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
          (∑ r : Fin 3, curlGrad3 m (H p q) x r * n r) *
            curlBasisTensor3 n p q m a b k := by
    ext a b k
    rw [tangentialGrad3_eq_sum_curlCrossCoeff3 n (H a b) x hn k]
    unfold curlBasisTensor3
    simp only [mul_ite, mul_zero]
    rw [sum_comm]
    simp only [and_comm (a := a = _), ite_and]
    simp
  rw [hDT, compensatedNormalForm3_sum]
  simp_rw [compensatedNormalForm3_sum, compensatedNormalForm3_smul]
  simp only [Fin.sum_univ_three]
  ring

lemma quinticBump1_le_two (u : ℝ) : quinticBump1 u ≤ 2 := by
  unfold quinticBump1
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hu1 : 0 ≤ u * (1 - u) := mul_nonneg (le_of_lt h0) (by linarith)
    have hu2 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hsq : (u * (1 - u)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu1 hu2 2
    nlinarith

lemma lagrange_dot3_abs_le (u v : Fin 3 → ℝ) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hu : ∑ p : Fin 3, (u p) ^ 2 ≤ D₀ ^ 2) (hv : ∑ p : Fin 3, (v p) ^ 2 ≤ 1) :
    |∑ p : Fin 3, u p * v p| ≤ D₀ := by
  have hid : (∑ p : Fin 3, (u p) ^ 2) * (∑ p : Fin 3, (v p) ^ 2) -
      (∑ p : Fin 3, u p * v p) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
        (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    simp only [Fin.sum_univ_three]
    ring
  have hprod : (∑ p : Fin 3, (u p) ^ 2) * (∑ p : Fin 3, (v p) ^ 2) ≤ D₀ ^ 2 * 1 :=
    mul_le_mul hu hv (sum_nonneg fun p _ => sq_nonneg _) (sq_nonneg D₀)
  have hsq : |∑ p : Fin 3, u p * v p| ^ 2 ≤ D₀ ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
      sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  nlinarith [abs_nonneg (∑ p : Fin 3, u p * v p)]

lemma u_le_cube_add3 {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 < τ) :
    u ≤ u ^ 3 / (3 * τ ^ 2) + 2 * τ / 3 := by
  have hden : 0 < 3 * τ ^ 2 := by positivity
  have hdiff : (u ^ 3 / (3 * τ ^ 2) + 2 * τ / 3) - u =
      ((u - τ) ^ 2 * (u + 2 * τ)) / (3 * τ ^ 2) := by
    field_simp [ne_of_gt hτ]
    ring
  have hnn : 0 ≤ ((u - τ) ^ 2 * (u + 2 * τ)) / (3 * τ ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt hden)
  linarith

lemma sq_le_cube_add3 {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 < τ) :
    u ^ 2 ≤ (2 * u ^ 3) / (3 * τ) + τ ^ 2 / 3 := by
  have hden : 0 < 3 * τ := by positivity
  have hdiff : ((2 * u ^ 3) / (3 * τ) + τ ^ 2 / 3) - u ^ 2 =
      ((u - τ) ^ 2 * (2 * u + τ)) / (3 * τ) := by
    field_simp [ne_of_gt hτ]
    ring
  have hnn : 0 ≤ ((u - τ) ^ 2 * (2 * u + τ)) / (3 * τ) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt hden)
  linarith

lemma sum_abs_cube_bound3 {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (Real.sqrt (∑ i ∈ s, (v i) ^ 2)) ^ 3 ≤
      (s.card : ℝ) ^ 2 * ∑ i ∈ s, |v i| ^ 3 := by
  have hsqrt_le : Real.sqrt (∑ i ∈ s, (v i) ^ 2) ≤ ∑ i ∈ s, |v i| := by
    refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun i _ => abs_nonneg _, ?_⟩
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [sum_insert ha]
      have h1 : (|v a| + ∑ i ∈ t, |v i|) ^ 2 =
          (v a) ^ 2 + 2 * |v a| * (∑ i ∈ t, |v i|) + (∑ i ∈ t, |v i|) ^ 2 := by
        rw [add_sq, sq_abs]
      have hcross : 0 ≤ 2 * |v a| * (∑ i ∈ t, |v i|) :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sum_nonneg fun i _ => abs_nonneg _)
      linarith
  have hcube_le : (Real.sqrt (∑ i ∈ s, (v i) ^ 2)) ^ 3 ≤ (∑ i ∈ s, |v i|) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
  refine hcube_le.trans ?_
  have hexp : (∑ i ∈ s, |v i|) ^ 3 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, |v i| * |v j| * |v l| := by
    rw [pow_three, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_sum]
  have hxyz : ∀ i j l : ι,
      |v i| * |v j| * |v l| ≤ (|v i| ^ 3 + |v j| ^ 3 + |v l| ^ 3) / 3 := by
    intro i j l
    have ha : 0 ≤ |v i| := abs_nonneg _
    have hb : 0 ≤ |v j| := abs_nonneg _
    have hc : 0 ≤ |v l| := abs_nonneg _
    have hsos : (|v i| ^ 3 + |v j| ^ 3 + |v l| ^ 3) - 3 * (|v i| * |v j| * |v l|) =
        (1 / 2 : ℝ) * (|v i| + |v j| + |v l|) *
          ((|v i| - |v j|) ^ 2 + (|v j| - |v l|) ^ 2 + (|v l| - |v i|) ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (|v i| + |v j| + |v l|) *
        ((|v i| - |v j|) ^ 2 + (|v j| - |v l|) ^ 2 + (|v l| - |v i|) ^ 2) := by positivity
    linarith
  calc
    (∑ i ∈ s, |v i|) ^ 3
        ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, (|v i| ^ 3 + |v j| ^ 3 + |v l| ^ 3) / 3 := by
          rw [hexp]
          exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => hxyz i j l
    _ = (s.card : ℝ) ^ 2 * ∑ i ∈ s, |v i| ^ 3 := by
          simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
          simp [sum_const, nsmul_eq_mul, ← mul_sum]
          ring

lemma symm_of_posDef3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) (a b : Fin 3) :
    M a b = M b a := by
  have h := hM.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congr_arg (fun A => A a b) h.symm

lemma vacuum_algebraic_pointwise_bounds3 {g k : Sym2Field3} {Ω : Set Vec3} {x : Vec3}
    (hx : x ∈ Ω) (hvac : SatisfiesVacuumConstraints3 g k Ω)
    (hg1 : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x)
    (hginv : ∀ a b : Fin 3, |(g x)⁻¹ a b| ≤ 2) :
    let G : ℝ := Real.sqrt (gradFrobNormSq3 g x)
    let K : ℝ := Real.sqrt (frobNormSq3 (k x))
    (∀ m a b : Fin 3, |pderiv3 m (fun y => g y a b) x| ≤ G) ∧
    (∀ a b : Fin 3, |k x a b| ≤ K) ∧
    (∀ m a b : Fin 3, |pderiv3 m (fun y => (g y)⁻¹ a b) x| ≤ 36 * G) ∧
    (∀ p : Fin 3, |harmonicVec3 g x p| ≤ 324 * G) ∧
    (|scalarCurvature3 g x + harmonicQuadRem3 g x| ≤ 45000 * (G ^ 2 + K ^ 2)) ∧
    (∀ a b m p : Fin 3,
      |curlGrad3 m (fun y => (g y - euclidMetric3 y) a b) x p| ≤ G) ∧
    (∀ i p : Fin 3, |momentumFlux3 g k x i p| ≤ 24 * K) ∧
    (∀ i : Fin 3,
      |(1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3,
          pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d) -
        (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b)| ≤
        648 * (G ^ 2 + K ^ 2)) := by
  intro G K
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hG_sq : G ^ 2 = gradFrobNormSq3 g x :=
    Real.sq_sqrt (by unfold gradFrobNormSq3; positivity)
  have hK_sq : K ^ 2 = frobNormSq3 (k x) :=
    Real.sq_sqrt (by unfold frobNormSq3; positivity)
  have hdg_le : ∀ m a b : Fin 3, |pderiv3 m (fun y => g y a b) x| ≤ G := by
    intro m a b
    have h1 : (pderiv3 m (fun y => g y a b) x) ^ 2 ≤
        ∑ q : Fin 3, (pderiv3 m (fun y => g y a q) x) ^ 2 :=
      single_le_sum (f := fun q => (pderiv3 m (fun y => g y a q) x) ^ 2)
        (fun q _ => sq_nonneg _) (mem_univ b)
    have h2 : (∑ q : Fin 3, (pderiv3 m (fun y => g y a q) x) ^ 2) ≤
        ∑ p : Fin 3, ∑ q : Fin 3, (pderiv3 m (fun y => g y p q) x) ^ 2 :=
      single_le_sum (f := fun p => ∑ q : Fin 3, (pderiv3 m (fun y => g y p q) x) ^ 2)
        (fun p _ => sum_nonneg fun q _ => sq_nonneg _) (mem_univ a)
    have h3 : (∑ p : Fin 3, ∑ q : Fin 3, (pderiv3 m (fun y => g y p q) x) ^ 2) ≤
        gradFrobNormSq3 g x :=
      single_le_sum
        (f := fun r => ∑ p : Fin 3, ∑ q : Fin 3, (pderiv3 r (fun y => g y p q) x) ^ 2)
        (fun r _ => sum_nonneg fun p _ => sum_nonneg fun q _ => sq_nonneg _) (mem_univ m)
    have hsq : |pderiv3 m (fun y => g y a b) x| ^ 2 ≤ G ^ 2 := by
      rw [sq_abs, hG_sq]
      exact (h1.trans h2).trans h3
    nlinarith [abs_nonneg (pderiv3 m (fun y => g y a b) x)]
  have hk_le : ∀ a b : Fin 3, |k x a b| ≤ K :=
    fun a b => entry_abs_le_of_frobNormSq3_le hK_nn (by linarith [hK_sq]) a b
  have hdinv_le : ∀ m a b : Fin 3, |pderiv3 m (fun y => (g y)⁻¹ a b) x| ≤ 36 * G := by
    intro m a b
    rw [pderiv3_inv_entry3 (hvac.riemannian x hx) hg1, abs_neg]
    calc
      |∑ p : Fin 3, ∑ q : Fin 3,
          (g x)⁻¹ a p * pderiv3 m (fun y => g y p q) x * (g x)⁻¹ q b|
          ≤ ∑ p : Fin 3, ∑ q : Fin 3,
              |(g x)⁻¹ a p * pderiv3 m (fun y => g y p q) x * (g x)⁻¹ q b| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _p : Fin 3, ∑ _q : Fin 3, (4 * G) := by
            refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
            rw [abs_mul, abs_mul]
            have h1 : |(g x)⁻¹ a p| * |pderiv3 m (fun y => g y p q) x| ≤ 2 * G :=
              mul_le_mul (hginv a p) (hdg_le m p q) (abs_nonneg _) zero_le_two
            calc
              |(g x)⁻¹ a p| * |pderiv3 m (fun y => g y p q) x| * |(g x)⁻¹ q b|
                  ≤ (2 * G) * 2 := mul_le_mul h1 (hginv q b) (abs_nonneg _) (by positivity)
              _ = 4 * G := by ring
      _ = 36 * G := by simp; ring
  have hchr_le : ∀ c a b : Fin 3, |christoffel3 g x c a b| ≤ 9 * G := by
    intro c a b
    unfold christoffel3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |∑ d : Fin 3, (g x)⁻¹ c d *
        (pderiv3 a (fun y => g y b d) x + pderiv3 b (fun y => g y a d) x -
          pderiv3 d (fun y => g y a b) x)| ≤ 18 * G := by
      calc
        |∑ d : Fin 3, (g x)⁻¹ c d *
            (pderiv3 a (fun y => g y b d) x + pderiv3 b (fun y => g y a d) x -
              pderiv3 d (fun y => g y a b) x)|
            ≤ ∑ d : Fin 3, |(g x)⁻¹ c d *
                (pderiv3 a (fun y => g y b d) x + pderiv3 b (fun y => g y a d) x -
                  pderiv3 d (fun y => g y a b) x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : Fin 3, (6 * G) := by
              refine sum_le_sum fun d _ => ?_
              rw [abs_mul]
              have h3d : |pderiv3 a (fun y => g y b d) x + pderiv3 b (fun y => g y a d) x -
                  pderiv3 d (fun y => g y a b) x| ≤ 3 * G := by
                have ha1 := hdg_le a b d
                have hb1 := hdg_le b a d
                have hd1 := hdg_le d a b
                rw [abs_le] at ha1 hb1 hd1 ⊢
                constructor <;> linarith
              calc
                |(g x)⁻¹ c d| * |pderiv3 a (fun y => g y b d) x +
                    pderiv3 b (fun y => g y a d) x - pderiv3 d (fun y => g y a b) x|
                    ≤ 2 * (3 * G) := mul_le_mul (hginv c d) h3d (abs_nonneg _) zero_le_two
                _ = 6 * G := by ring
        _ = 18 * G := by simp; ring
    linarith
  have hharm_le : ∀ p : Fin 3, |harmonicVec3 g x p| ≤ 324 * G := by
    intro p
    unfold harmonicVec3
    have hS1 : |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * christoffel3 g x p i j| ≤ 162 * G := by
      calc
        |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * christoffel3 g x p i j|
            ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(g x)⁻¹ i j * christoffel3 g x p i j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (18 * G) := by
              refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
              rw [abs_mul]
              calc
                |(g x)⁻¹ i j| * |christoffel3 g x p i j| ≤ 2 * (9 * G) :=
                  mul_le_mul (hginv i j) (hchr_le p i j) (abs_nonneg _) zero_le_two
                _ = 18 * G := by ring
        _ = 162 * G := by simp; ring
    have hS2 : |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i p * christoffel3 g x j i j| ≤ 162 * G := by
      calc
        |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i p * christoffel3 g x j i j|
            ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(g x)⁻¹ i p * christoffel3 g x j i j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (18 * G) := by
              refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
              rw [abs_mul]
              calc
                |(g x)⁻¹ i p| * |christoffel3 g x j i j| ≤ 2 * (9 * G) :=
                  mul_le_mul (hginv i p) (hchr_le j i j) (abs_nonneg _) zero_le_two
                _ = 18 * G := by ring
        _ = 162 * G := by simp; ring
    calc
      |(∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * christoffel3 g x p i j) -
          (∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i p * christoffel3 g x j i j)|
          ≤ |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * christoffel3 g x p i j| +
              |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i p * christoffel3 g x j i j| := abs_sub _ _
      _ ≤ 324 * G := by linarith
  have htr_le : |covTrace3 g k x| ≤ 18 * K := by
    unfold covTrace3
    calc
      |∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * k x i j|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(g x)⁻¹ i j * k x i j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (2 * K) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hginv i j) (hk_le i j) (abs_nonneg _) zero_le_two
      _ = 18 * K := by simp; ring
  have hRQ_le : |scalarCurvature3 g x + harmonicQuadRem3 g x| ≤ 45000 * (G ^ 2 + K ^ 2) := by
    have hR_eq : scalarCurvature3 g x = covNormSq3 g k x - (covTrace3 g k x) ^ 2 := by
      linarith [hvac.hamiltonian x hx]
    have htr_sq : (covTrace3 g k x) ^ 2 ≤ 324 * K ^ 2 := by
      rw [← sq_abs]
      calc
        |covTrace3 g k x| ^ 2 ≤ (18 * K) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) htr_le 2
        _ = 324 * K ^ 2 := by ring
    have hcn_le : |covNormSq3 g k x| ≤ 324 * K ^ 2 := by
      unfold covNormSq3
      calc
        |∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            (g x)⁻¹ i a * (g x)⁻¹ j b * k x i j * k x a b|
            ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                |(g x)⁻¹ i a * (g x)⁻¹ j b * k x i j * k x a b| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
                    (sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)))
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _a : Fin 3, ∑ _b : Fin 3, (4 * K ^ 2) := by
              refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
                sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
              rw [abs_mul, abs_mul, abs_mul]
              have hgg : |(g x)⁻¹ i a| * |(g x)⁻¹ j b| ≤ 4 := by
                calc
                  |(g x)⁻¹ i a| * |(g x)⁻¹ j b| ≤ 2 * 2 :=
                    mul_le_mul (hginv i a) (hginv j b) (abs_nonneg _) zero_le_two
                  _ = 4 := by norm_num
              have hggk : |(g x)⁻¹ i a| * |(g x)⁻¹ j b| * |k x i j| ≤ 4 * K :=
                mul_le_mul hgg (hk_le i j) (abs_nonneg _) (by norm_num)
              calc
                |(g x)⁻¹ i a| * |(g x)⁻¹ j b| * |k x i j| * |k x a b|
                    ≤ (4 * K) * K := mul_le_mul hggk (hk_le a b) (abs_nonneg _) (by positivity)
                _ = 4 * K ^ 2 := by ring
        _ = 324 * K ^ 2 := by simp; ring
    have hR_le : |scalarCurvature3 g x| ≤ 648 * K ^ 2 := by
      rw [hR_eq]
      calc
        |covNormSq3 g k x - (covTrace3 g k x) ^ 2|
            ≤ |covNormSq3 g k x| + |(covTrace3 g k x) ^ 2| := abs_sub _ _
        _ = |covNormSq3 g k x| + (covTrace3 g k x) ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg (covTrace3 g k x))]
        _ ≤ 648 * K ^ 2 := by linarith
    have hQ_le : |harmonicQuadRem3 g x| ≤ 43740 * G ^ 2 := by
      unfold harmonicQuadRem3
      have hQ1 : |∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j -
            pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j)| ≤ 17496 * G ^ 2 := by
        calc
          |∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              (pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j -
                pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j)|
              ≤ ∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                  |pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j -
                    pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum fun m _ => (Finset.abs_sum_le_sum_abs _ _).trans
                    (sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _m : Fin 3, ∑ _i : Fin 3, ∑ _j : Fin 3, (648 * G ^ 2) := by
                refine sum_le_sum fun m _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
                have ha : |pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j| ≤
                    324 * G ^ 2 := by
                  rw [abs_mul]
                  calc
                    |pderiv3 m (fun y => (g y)⁻¹ i j) x| * |christoffel3 g x m i j|
                        ≤ (36 * G) * (9 * G) :=
                          mul_le_mul (hdinv_le m i j) (hchr_le m i j) (abs_nonneg _) (by positivity)
                    _ = 324 * G ^ 2 := by ring
                have hb : |pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j| ≤
                    324 * G ^ 2 := by
                  rw [abs_mul]
                  calc
                    |pderiv3 m (fun y => (g y)⁻¹ i m) x| * |christoffel3 g x j i j|
                        ≤ (36 * G) * (9 * G) :=
                          mul_le_mul (hdinv_le m i m) (hchr_le j i j) (abs_nonneg _) (by positivity)
                    _ = 324 * G ^ 2 := by ring
                calc
                  |pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j -
                      pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j|
                      ≤ |pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j| +
                          |pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j| :=
                        abs_sub _ _
                  _ ≤ 648 * G ^ 2 := by linarith
          _ = 17496 * G ^ 2 := by simp; ring
      have hQ2 : |∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3,
          (g x)⁻¹ i j *
            (christoffel3 g x m m l * christoffel3 g x l i j -
              christoffel3 g x m j l * christoffel3 g x l i m)| ≤ 26244 * G ^ 2 := by
        calc
          |∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3,
              (g x)⁻¹ i j *
                (christoffel3 g x m m l * christoffel3 g x l i j -
                  christoffel3 g x m j l * christoffel3 g x l i m)|
              ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3,
                  |(g x)⁻¹ i j *
                    (christoffel3 g x m m l * christoffel3 g x l i j -
                      christoffel3 g x m j l * christoffel3 g x l i m)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
                    (sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
                      (sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)))
          _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _m : Fin 3, ∑ _l : Fin 3, (324 * G ^ 2) := by
                refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
                  sum_le_sum fun m _ => sum_le_sum fun l _ => ?_
                rw [abs_mul]
                have ha : |christoffel3 g x m m l * christoffel3 g x l i j| ≤ 81 * G ^ 2 := by
                  rw [abs_mul]
                  calc
                    |christoffel3 g x m m l| * |christoffel3 g x l i j|
                        ≤ (9 * G) * (9 * G) :=
                          mul_le_mul (hchr_le m m l) (hchr_le l i j) (abs_nonneg _) (by positivity)
                    _ = 81 * G ^ 2 := by ring
                have hb : |christoffel3 g x m j l * christoffel3 g x l i m| ≤ 81 * G ^ 2 := by
                  rw [abs_mul]
                  calc
                    |christoffel3 g x m j l| * |christoffel3 g x l i m|
                        ≤ (9 * G) * (9 * G) :=
                          mul_le_mul (hchr_le m j l) (hchr_le l i m) (abs_nonneg _) (by positivity)
                    _ = 81 * G ^ 2 := by ring
                have hdiff : |christoffel3 g x m m l * christoffel3 g x l i j -
                    christoffel3 g x m j l * christoffel3 g x l i m| ≤ 162 * G ^ 2 :=
                  (abs_sub _ _).trans (by linarith)
                calc
                  |(g x)⁻¹ i j| * |christoffel3 g x m m l * christoffel3 g x l i j -
                      christoffel3 g x m j l * christoffel3 g x l i m|
                      ≤ 2 * (162 * G ^ 2) :=
                        mul_le_mul (hginv i j) hdiff (abs_nonneg _) zero_le_two
                  _ = 324 * G ^ 2 := by ring
          _ = 26244 * G ^ 2 := by simp; ring
      exact (abs_sub _ _).trans (by linarith)
    calc
      |scalarCurvature3 g x + harmonicQuadRem3 g x|
          ≤ |scalarCurvature3 g x| + |harmonicQuadRem3 g x| := abs_add_le _ _
      _ ≤ 648 * K ^ 2 + 43740 * G ^ 2 := add_le_add hR_le hQ_le
      _ ≤ 45000 * (G ^ 2 + K ^ 2) := by nlinarith [sq_nonneg G, sq_nonneg K]
  have hcurl_le : ∀ a b m p : Fin 3,
      |curlGrad3 m (fun y => (g y - euclidMetric3 y) a b) x p| ≤ G := by
    intro a b m p
    have hpd : ∀ q : Fin 3,
        pderiv3 q (fun y => (g y - euclidMetric3 y) a b) x = pderiv3 q (fun y => g y a b) x := by
      intro q
      change fderiv ℝ (fun y : Vec3 => g y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) x
          (basisVec3 q) = _
      rw [fderiv_sub_const]
      rfl
    fin_cases m <;> fin_cases p <;>
      simp only [curlGrad3, abs_zero, abs_neg, hG_nn, hpd, hdg_le]
  have hmomFlux_le : ∀ i p : Fin 3, |momentumFlux3 g k x i p| ≤ 24 * K := by
    intro i p
    unfold momentumFlux3
    have h1 : |∑ c : Fin 3, (g x)⁻¹ p c * k x i c| ≤ 6 * K := by
      calc
        |∑ c : Fin 3, (g x)⁻¹ p c * k x i c|
            ≤ ∑ c : Fin 3, |(g x)⁻¹ p c * k x i c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin 3, (2 * K) := by
              refine sum_le_sum fun c _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hginv p c) (hk_le i c) (abs_nonneg _) zero_le_two
        _ = 6 * K := by simp; ring
    have h2 : |if i = p then covTrace3 g k x else 0| ≤ 18 * K := by
      split_ifs <;> simp [htr_le, hK_nn]
    exact (abs_sub _ _).trans (by linarith)
  have hmomUp_le : ∀ c d : Fin 3, |momentumUp3 g k x c d| ≤ 144 * K := by
    intro c d
    unfold momentumUp3
    calc
      |∑ p : Fin 3, (g x)⁻¹ c p * momentumFlux3 g k x p d|
          ≤ ∑ p : Fin 3, |(g x)⁻¹ c p * momentumFlux3 g k x p d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin 3, (48 * K) := by
            refine sum_le_sum fun p _ => ?_
            rw [abs_mul]
            calc
              |(g x)⁻¹ c p| * |momentumFlux3 g k x p d| ≤ 2 * (24 * K) :=
                mul_le_mul (hginv c p) (hmomFlux_le p d) (abs_nonneg _) zero_le_two
              _ = 48 * K := by ring
      _ = 144 * K := by simp; ring
  have hmomDiv_le : ∀ i : Fin 3,
      |(1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3,
          pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d) -
        (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b)| ≤
        648 * (G ^ 2 + K ^ 2) := by
    intro i
    have hGK : 2 * (G * K) ≤ G ^ 2 + K ^ 2 := by nlinarith [sq_nonneg (G - K)]
    have hA : |∑ c : Fin 3, ∑ d : Fin 3,
        pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d| ≤ 1296 * (G * K) := by
      calc
        |∑ c : Fin 3, ∑ d : Fin 3,
            pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d|
            ≤ ∑ c : Fin 3, ∑ d : Fin 3,
                |pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _c : Fin 3, ∑ _d : Fin 3, (144 * (G * K)) := by
              refine sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
              rw [abs_mul]
              calc
                |pderiv3 i (fun y => g y c d) x| * |momentumUp3 g k x c d|
                    ≤ G * (144 * K) :=
                      mul_le_mul (hdg_le i c d) (hmomUp_le c d) (abs_nonneg _) hG_nn
                _ = 144 * (G * K) := by ring
        _ = 1296 * (G * K) := by simp; ring
    have hB : |∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b| ≤
        1296 * (G * K) := by
      calc
        |∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b|
            ≤ ∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
                |(g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ _b : Fin 3, ∑ _p : Fin 3, ∑ _q : Fin 3, (48 * (G * K)) := by
              refine sum_le_sum fun b _ => sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul]
              have h1 : |(g x)⁻¹ p q| * |pderiv3 b (fun y => g y p q) x| ≤ 2 * G :=
                mul_le_mul (hginv p q) (hdg_le b p q) (abs_nonneg _) zero_le_two
              calc
                |(g x)⁻¹ p q| * |pderiv3 b (fun y => g y p q) x| * |momentumFlux3 g k x i b|
                    ≤ (2 * G) * (24 * K) :=
                      mul_le_mul h1 (hmomFlux_le i b) (abs_nonneg _) (by positivity)
                _ = 48 * (G * K) := by ring
        _ = 1296 * (G * K) := by simp; ring
    have hsub_le := abs_sub
      ((1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3,
        pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d))
      ((1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsub_le
    linarith
  exact ⟨hdg_le, hk_le, hdinv_le, hharm_le, hRQ_le, hcurl_le, hmomFlux_le, hmomDiv_le⟩

lemma collar_flux_contraction_eq3 (g k : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3)
    (α_val D₀ : ℝ)
    (hpos : (g x).PosDef)
    (hn_nz : ∑ p : Fin 3, (pderiv3 p F x) ^ 2 ≠ 0) :
    let rF : ℝ := Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)
    let n : Fin 3 → ℝ := fun a => pderiv3 a F x / rF
    let s2 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * n a * n b
    let 𝓕x : Fin 3 → ℝ := fun p =>
      - (1 / 2 : ℝ) * (α_val * harmonicVec3 g x p) +
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
        (α_val * s2⁻¹ *
          compensatedNormalForm3 (fun u v => (g x)⁻¹ u v) n (curlBasisTensor3 n a b m)) *
        curlGrad3 m (fun y => (g y - euclidMetric3 y) a b) x p) +
      (∑ i : Fin 3,
        (- D₀ * (Real.sqrt s2)⁻¹ * ∑ e : Fin 3, (g x)⁻¹ i e * n e) *
        momentumFlux3 g k x i p)
    α_val * (∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) =
      rF * Real.sqrt s2 *
        (α_val * meanCurvature3 g F x + D₀ * surfaceTrace3 g k F x) -
      ∑ p : Fin 3, 𝓕x p * pderiv3 p F x := by
  intro rF n s2 𝓕x
  have hrF_pos : 0 < rF := Real.sqrt_pos.mpr (lt_of_le_of_ne
    (sum_nonneg fun p _ => sq_nonneg _) (Ne.symm hn_nz))
  have hrF_ne : rF ≠ 0 := ne_of_gt hrF_pos
  have hn_unit : ∑ p : Fin 3, (n p) ^ 2 = 1 := by
    dsimp only [n, rF]
    simp_rw [div_pow, ← sum_div]
    rw [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _), div_self hn_nz]
  have hs2_pos : 0 < s2 := by
    have hne : n ≠ 0 := by
      intro h0
      have : ∑ p : Fin 3, (n p) ^ 2 = 0 := by simp [h0]
      linarith
    have hdot := hpos.inv.dotProduct_mulVec_pos hne
    convert hdot using 1
    simp [s2, dotProduct, Matrix.mulVec, mul_sum, mul_left_comm, mul_comm]
  have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
  have hsqrt_s2_pos : 0 < Real.sqrt s2 := Real.sqrt_pos.mpr hs2_pos
  have hsqrt_s2_ne : Real.sqrt s2 ≠ 0 := ne_of_gt hsqrt_s2_pos
  have hgn_eq : gradNorm3 g F x = rF * Real.sqrt s2 := by
    unfold gradNorm3
    have hpull : (∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x) =
        rF ^ 2 * s2 := by
      dsimp only [s2, n]
      simp_rw [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      field_simp [hrF_ne]
    rw [hpull, Real.sqrt_mul (sq_nonneg rF), Real.sqrt_sq (le_of_lt hrF_pos)]
  have hgn_pos : 0 < gradNorm3 g F x := by rw [hgn_eq]; positivity
  have hgn_ne : gradNorm3 g F x ≠ 0 := ne_of_gt hgn_pos
  have hH_eq :
      rF * Real.sqrt s2 * meanCurvature3 g F x =
        (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) +
        rF * (- ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
          (∑ c : Fin 3, christoffel3 g x c a b * n c)) := by
    unfold meanCurvature3
    rw [← hgn_eq, mul_inv_cancel_left₀ hgn_ne]
    have hchr_pull :
        (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
          (∑ c : Fin 3, christoffel3 g x c a b * pderiv3 c F x)) =
        rF * (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
          (∑ c : Fin 3, christoffel3 g x c a b * n c)) := by
      dsimp only [n]
      simp_rw [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      field_simp [hrF_ne]
    simp_rw [mul_sub, sum_sub_distrib, hchr_pull]
    ring
  have hcomp := christoffel_normal_compensated_eq g F x hpos hn_nz
  dsimp only at hcomp
  change (- ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
      (∑ c : Fin 3, christoffel3 g x c a b * n c)) =
    - (1 / 2 : ℝ) * (∑ m : Fin 3, harmonicVec3 g x m * n m) +
    s2⁻¹ * compensatedNormalForm3 (fun a b => (g x)⁻¹ a b) n
      (fun a b k => tangentialGrad3 n (fun y => (g y - euclidMetric3 y) a b) x k) at hcomp
  rw [compensatedNormalForm3_tangentialGrad3_eq (fun a b => (g x)⁻¹ a b) n
    (fun a b y => (g y - euclidMetric3 y) a b) x hn_unit] at hcomp
  have hmom := momentumFlux3_normal_contraction g k F x hgn_pos hpos
  rw [hgn_eq] at hmom
  have hmom_norm :
      (∑ p : Fin 3, (∑ i : Fin 3,
        (- D₀ * (Real.sqrt s2)⁻¹ * ∑ e : Fin 3, (g x)⁻¹ i e * n e) *
        momentumFlux3 g k x i p) * pderiv3 p F x) =
      D₀ * rF * Real.sqrt s2 * surfaceTrace3 g k F x := by
    have hL :
        (∑ p : Fin 3, (∑ i : Fin 3,
          (- D₀ * (Real.sqrt s2)⁻¹ * ∑ e : Fin 3, (g x)⁻¹ i e * n e) *
          momentumFlux3 g k x i p) * pderiv3 p F x) =
        (- D₀ * (rF * Real.sqrt s2)⁻¹) *
          (∑ i : Fin 3, ∑ p : Fin 3,
            momentumFlux3 g k x i p * (∑ e : Fin 3, (g x)⁻¹ i e * pderiv3 e F x) *
              pderiv3 p F x) := by
      dsimp only [n]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      field_simp [hrF_ne, hsqrt_s2_ne]
    rw [hL, hmom]
    field_simp [hrF_ne, hsqrt_s2_ne]
  have hdF_n : ∀ p : Fin 3, pderiv3 p F x = rF * n p := by
    intro p; dsimp only [n]; field_simp [hrF_ne]
  have h𝓕12 :
      (∑ p : Fin 3,
        (- (1 / 2 : ℝ) * (α_val * harmonicVec3 g x p) +
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
            (α_val * s2⁻¹ *
              compensatedNormalForm3 (fun u v => (g x)⁻¹ u v) n (curlBasisTensor3 n a b m)) *
            curlGrad3 m (fun y => (g y - euclidMetric3 y) a b) x p) *
        pderiv3 p F x) =
      α_val * (rF * (- ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
        (∑ c : Fin 3, christoffel3 g x c a b * n c))) := by
    rw [hcomp]
    simp_rw [hdF_n]
    simp only [Fin.sum_univ_three]
    ring
  have h𝓕_split :
      (∑ p : Fin 3, 𝓕x p * pderiv3 p F x) =
        (∑ p : Fin 3,
          (- (1 / 2 : ℝ) * (α_val * harmonicVec3 g x p) +
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
              (α_val * s2⁻¹ *
                compensatedNormalForm3 (fun u v => (g x)⁻¹ u v) n (curlBasisTensor3 n a b m)) *
              curlGrad3 m (fun y => (g y - euclidMetric3 y) a b) x p) *
          pderiv3 p F x) +
        (∑ p : Fin 3, (∑ i : Fin 3,
          (- D₀ * (Real.sqrt s2)⁻¹ * ∑ e : Fin 3, (g x)⁻¹ i e * n e) *
          momentumFlux3 g k x i p) * pderiv3 p F x) := by
    dsimp only [𝓕x]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => add_mul _ _ _
  rw [h𝓕_split, h𝓕12, hmom_norm]
  have hmul_α := congr_arg (fun t => α_val * t) hH_eq
  linarith

/-! ### 5. Main scale-critical trapped-surface non-existence and `H^{3/2}` sharpness theorems -/

/-- Explicit positive scale-critical `(L^∞ ∩ Ẇ^{1,3}) × L³` threshold `ε₀(Λ) > 0` for
arbitrary-genus `C²` closed surfaces satisfying `UniformC2DomainSurface3 S Ω Λ`. -/
def vacuumW13Threshold3 (Λ : ℝ) : ℝ :=
  min (1 / 200)
    (min (1 / (8100 * max 1 Λ))
      (1 / (45000000000 * (1 + 6 * (volume (Metric.ball (0 : Vec3) 1)).toReal) *
        (max 1 Λ) ^ 4)))

theorem vacuumW13Threshold3_pos (Λ : ℝ) : 0 < vacuumW13Threshold3 Λ := by
  unfold vacuumW13Threshold3
  have hB1 : 0 < (volume (Metric.ball (0 : Vec3) 1)).toReal := unitBallVol3_pos
  have hΛ : 0 < max 1 Λ := lt_of_lt_of_le zero_lt_one (le_max_left 1 Λ)
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

private lemma continuousAt_fin3_sum {x : Vec3} {f : Fin 3 → Vec3 → ℝ}
    (hf : ∀ a : Fin 3, ContinuousAt (f a) x) :
    ContinuousAt (fun y => ∑ a : Fin 3, f a y) x := by
  have h : (fun y : Vec3 => ∑ a : Fin 3, f a y) = fun y => (f 0 y + f 1 y) + f 2 y := by
    ext y; simp [Fin.sum_univ_three, add_assoc]
  rw [h]
  exact ((hf 0).add (hf 1)).add (hf 2)

private def collarWeight3 (F : Vec3 → ℝ) (δ₀ : ℝ) (x : Vec3) : ℝ :=
  quinticStep1 (- F x / δ₀)

private def regGradSq3 (F : Vec3 → ℝ) (δ₀ c₀ : ℝ) (x : Vec3) : ℝ :=
  (1 - (collarWeight3 F δ₀ x) ^ 2) * c₀ ^ 2 + ∑ p : Fin 3, (pderiv3 p F x) ^ 2

private def regNormal3 (F : Vec3 → ℝ) (δ₀ c₀ : ℝ) (x : Vec3) (a : Fin 3) : ℝ :=
  (collarWeight3 F δ₀ x * pderiv3 a F x) * (Real.sqrt (regGradSq3 F δ₀ c₀ x))⁻¹

private def posWeight3 (F : Vec3 → ℝ) (x₀ : Vec3) (δ₀ c₀ : ℝ) (x : Vec3) : ℝ :=
  ∑ l : Fin 3, (x l - x₀ l) * regNormal3 F δ₀ c₀ x l

private def regS2_3 (g : Sym2Field3) (F : Vec3 → ℝ) (δ₀ c₀ : ℝ) (x : Vec3) : ℝ :=
  (1 - ∑ l : Fin 3, (regNormal3 F δ₀ c₀ x l) ^ 2) +
    ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * regNormal3 F δ₀ c₀ x a * regNormal3 F δ₀ c₀ x b

private def fluxCurlCoeff3 (g : Sym2Field3) (F : Vec3 → ℝ) (x₀ : Vec3) (δ₀ c₀ : ℝ)
    (a b m : Fin 3) (x : Vec3) : ℝ :=
  (posWeight3 F x₀ δ₀ c₀ x * (regS2_3 g F δ₀ c₀ x)⁻¹) *
    compensatedNormalForm3 (fun u v => (g x)⁻¹ u v) (regNormal3 F δ₀ c₀ x)
      (curlBasisTensor3 (regNormal3 F δ₀ c₀ x) a b m)

private def fluxMomCoeff3 (g : Sym2Field3) (F : Vec3 → ℝ) (D₀ δ₀ c₀ : ℝ)
    (i : Fin 3) (x : Vec3) : ℝ :=
  (- D₀ * (Real.sqrt (regS2_3 g F δ₀ c₀ x))⁻¹) *
    ∑ e : Fin 3, (g x)⁻¹ i e * regNormal3 F δ₀ c₀ x e

private def vacuumFlux1_3 (g : Sym2Field3) (F : Vec3 → ℝ) (x₀ : Vec3) (δ₀ c₀ : ℝ)
    (p : Fin 3) (x : Vec3) : ℝ :=
  - (1 / 2 : ℝ) * (posWeight3 F x₀ δ₀ c₀ x * harmonicVec3 g x p)

private def vacuumFlux2_3 (g : Sym2Field3) (F : Vec3 → ℝ) (x₀ : Vec3) (δ₀ c₀ : ℝ)
    (p : Fin 3) (x : Vec3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
    fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m x *
      curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) x p

private def vacuumFlux3_3 (g k : Sym2Field3) (F : Vec3 → ℝ) (D₀ δ₀ c₀ : ℝ)
    (p : Fin 3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, fluxMomCoeff3 g F D₀ δ₀ c₀ i x * momentumFlux3 g k x i p

private def vacuumFlux3 (g k : Sym2Field3) (F : Vec3 → ℝ) (x₀ : Vec3) (D₀ δ₀ c₀ : ℝ)
    (p : Fin 3) (x : Vec3) : ℝ :=
  (vacuumFlux1_3 g F x₀ δ₀ c₀ p x + vacuumFlux2_3 g F x₀ δ₀ c₀ p x) +
    vacuumFlux3_3 g k F D₀ δ₀ c₀ p x

private lemma regNormal3_bounds_and_collar {F : Vec3 → ℝ} {x₀ : Vec3} {D₀ δ₀ c₀ : ℝ}
    (hD₀ : 0 < D₀) (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀)
    (hbound_D₀ : ∀ x : Vec3, F x ≤ δ₀ → ‖x - x₀‖ ≤ D₀)
    (hc₀_lb : ∀ x : Vec3, -δ₀ ≤ F x → F x ≤ δ₀ →
      c₀ ≤ Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)) :
    (∀ x : Vec3, 0 ≤ collarWeight3 F δ₀ x ∧ collarWeight3 F δ₀ x ≤ 1) ∧
    (∀ x : Vec3, F x ≤ δ₀ → c₀ ^ 2 ≤ regGradSq3 F δ₀ c₀ x) ∧
    (∀ x : Vec3, F x ≤ δ₀ → ∑ a : Fin 3, (regNormal3 F δ₀ c₀ x a) ^ 2 ≤ 1) ∧
    (∀ x : Vec3, F x ≤ δ₀ → ∀ a : Fin 3, |regNormal3 F δ₀ c₀ x a| ≤ 1) ∧
    (∀ x : Vec3, F x ≤ δ₀ → |posWeight3 F x₀ δ₀ c₀ x| ≤ D₀) ∧
    (∀ (g : Sym2Field3) (x : Vec3), F x ≤ δ₀ →
      (∀ a : Fin 3, regNormal3 F δ₀ c₀ x a =
        pderiv3 a F x / Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2) → True) →
      0 ≤ F x →
      let rF : ℝ := Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)
      (∀ a : Fin 3, regNormal3 F δ₀ c₀ x a = pderiv3 a F x / rF) ∧
      regS2_3 g F δ₀ c₀ x =
        ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * (pderiv3 a F x / rF) * (pderiv3 b F x / rF)) := by
  have hw_b : ∀ x : Vec3, 0 ≤ collarWeight3 F δ₀ x ∧ collarWeight3 F δ₀ x ≤ 1 :=
    fun x => quinticStep1_bounds (- F x / δ₀)
  have hS_lb : ∀ x : Vec3, F x ≤ δ₀ → c₀ ^ 2 ≤ regGradSq3 F δ₀ c₀ x := by
    intro x hFx
    unfold regGradSq3
    rcases le_or_gt (F x) (-δ₀) with hle | hgt
    · have h1 : 1 ≤ - F x / δ₀ := (one_le_div hδ₀).mpr (by linarith)
      have hw0 : collarWeight3 F δ₀ x = 0 := by
        unfold collarWeight3 quinticStep1
        have hn0 : ¬ (- F x / δ₀) ≤ 0 := by linarith
        simp [hn0, h1]
      rw [hw0]
      have hnn : 0 ≤ ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := sum_nonneg fun p _ => sq_nonneg _
      linarith
    · have hc_rF := hc₀_lb x (le_of_lt hgt) hFx
      have hc_sq : c₀ ^ 2 ≤ ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
        have h1 : c₀ ^ 2 ≤ (Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hc₀) hc_rF 2
        rwa [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)] at h1
      obtain ⟨hw0, hw1⟩ := hw_b x
      have hw2 : (collarWeight3 F δ₀ x) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hw0 hw1 2
      have h1mw : 0 ≤ (1 - (collarWeight3 F δ₀ x) ^ 2) * c₀ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg c₀)
      linarith
  have hN_sq : ∀ x : Vec3, F x ≤ δ₀ → ∑ a : Fin 3, (regNormal3 F δ₀ c₀ x a) ^ 2 ≤ 1 := by
    intro x hFx
    have hSlb := hS_lb x hFx
    have hSpos : 0 < regGradSq3 F δ₀ c₀ x := lt_of_lt_of_le (sq_pos_of_pos hc₀) hSlb
    obtain ⟨hw0, hw1⟩ := hw_b x
    have hw2 : (collarWeight3 F δ₀ x) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hw0 hw1 2
    have hsum_eq : (∑ a : Fin 3, (regNormal3 F δ₀ c₀ x a) ^ 2) =
        ((collarWeight3 F δ₀ x) ^ 2 * ∑ a : Fin 3, (pderiv3 a F x) ^ 2) /
          regGradSq3 F δ₀ c₀ x := by
      unfold regNormal3
      calc
        (∑ a : Fin 3,
            ((collarWeight3 F δ₀ x * pderiv3 a F x) *
              (Real.sqrt (regGradSq3 F δ₀ c₀ x))⁻¹) ^ 2)
            = (∑ a : Fin 3, (collarWeight3 F δ₀ x) ^ 2 * (pderiv3 a F x) ^ 2) *
                ((Real.sqrt (regGradSq3 F δ₀ c₀ x)) ^ 2)⁻¹ := by
              rw [sum_mul]
              exact sum_congr rfl fun a _ => by ring
        _ = ((collarWeight3 F δ₀ x) ^ 2 * ∑ a : Fin 3, (pderiv3 a F x) ^ 2) /
              regGradSq3 F δ₀ c₀ x := by
              rw [← mul_sum, Real.sq_sqrt (le_of_lt hSpos), div_eq_mul_inv]
    rw [hsum_eq, div_le_one hSpos]
    unfold regGradSq3
    have h1 : (collarWeight3 F δ₀ x) ^ 2 * (∑ a : Fin 3, (pderiv3 a F x) ^ 2) ≤
        1 * (∑ a : Fin 3, (pderiv3 a F x) ^ 2) :=
      mul_le_mul_of_nonneg_right hw2 (sum_nonneg fun a _ => sq_nonneg _)
    have h2 : 0 ≤ (1 - (collarWeight3 F δ₀ x) ^ 2) * c₀ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg c₀)
    linarith
  have hN_abs : ∀ x : Vec3, F x ≤ δ₀ → ∀ a : Fin 3, |regNormal3 F δ₀ c₀ x a| ≤ 1 := by
    intro x hFx a
    have hsq : |regNormal3 F δ₀ c₀ x a| ^ 2 ≤ 1 ^ 2 := by
      rw [sq_abs, one_pow]
      exact (single_le_sum (f := fun b => (regNormal3 F δ₀ c₀ x b) ^ 2)
        (fun b _ => sq_nonneg _) (mem_univ a)).trans (hN_sq x hFx)
    exact le_of_sq_le_sq hsq zero_le_one
  have hα_abs : ∀ x : Vec3, F x ≤ δ₀ → |posWeight3 F x₀ δ₀ c₀ x| ≤ D₀ := by
    intro x hFx
    unfold posWeight3
    refine lagrange_dot3_abs_le (fun l => x l - x₀ l) (regNormal3 F δ₀ c₀ x)
      (le_of_lt hD₀) ?_ (hN_sq x hFx)
    rw [show (∑ l : Fin 3, (x l - x₀ l) ^ 2) = ‖x - x₀‖ ^ 2 from gaussSq3_eq_norm_sq (x - x₀)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound_D₀ x hFx) 2
  refine ⟨hw_b, hS_lb, hN_sq, hN_abs, hα_abs, ?_⟩
  intro g x hFx _ h0 rF
  have hneg : - F x / δ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ₀)
  have hw1 : collarWeight3 F δ₀ x = 1 := by simp [collarWeight3, quinticStep1, hneg]
  have hS_eq : regGradSq3 F δ₀ c₀ x = ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
    unfold regGradSq3; rw [hw1]; ring
  have hsqrt_eq : Real.sqrt (regGradSq3 F δ₀ c₀ x) = rF := by
    dsimp only [rF]; rw [hS_eq]
  have hn_eq : ∀ a : Fin 3, regNormal3 F δ₀ c₀ x a = pderiv3 a F x / rF := by
    intro a; unfold regNormal3; rw [hw1, hsqrt_eq]; ring
  refine ⟨hn_eq, ?_⟩
  have hrF_lb := hc₀_lb x (by linarith) hFx
  have hnz : ∑ a : Fin 3, (pderiv3 a F x) ^ 2 ≠ 0 := by
    have h1 : c₀ ^ 2 ≤ (rF) ^ 2 := pow_le_pow_left₀ (le_of_lt hc₀) hrF_lb 2
    rw [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)] at h1
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hc₀) h1)
  have hsum1 : ∑ a : Fin 3, (regNormal3 F δ₀ c₀ x a) ^ 2 = 1 := by
    simp_rw [hn_eq, div_pow, ← sum_div]
    rw [Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _), div_self hnz]
  unfold regS2_3
  rw [hsum1]
  simp_rw [hn_eq]
  ring

private lemma exists_trapped_collar_delta3 {Ω : Set Vec3} {g k : Sym2Field3}
    {S : ClosedSurface3} {x₀ : Vec3} {D₀ δ₀ c₀ : ℝ}
    (hD₀ : 0 < D₀) (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀)
    (hg_c2 : ∀ x ∈ Ω, ∀ a b : Fin 3, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hk_c1 : ∀ x ∈ Ω, ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun y => k y a b) x)
    (hvac : SatisfiesVacuumConstraints3 g k Ω)
    (hsub_Ω : {x : Vec3 | S.definingFn x ≤ δ₀} ⊆ Ω)
    (hbound_D₀ : ∀ x : Vec3, S.definingFn x ≤ δ₀ → ‖x - x₀‖ ≤ D₀)
    (hc₀_lb : ∀ x : Vec3, -δ₀ ≤ S.definingFn x → S.definingFn x ≤ δ₀ →
      c₀ ≤ Real.sqrt (∑ p : Fin 3, (pderiv3 p S.definingFn x) ^ 2))
    (hquad : ∀ x ∈ Ω, ∀ v : Fin 3 → ℝ,
      (1 / 2 : ℝ) * (∑ p : Fin 3, (v p) ^ 2) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * v a * v b)
    (htrap : IsTrappedSurface3 g k S Ω) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ / 2 ∧
      ∀ x : Vec3, 0 ≤ S.definingFn x → S.definingFn x ≤ δ →
        posWeight3 S.definingFn x₀ δ₀ c₀ x * meanCurvature3 g S.definingFn x +
          D₀ * surfaceTrace3 g k S.definingFn x ≤ 0 := by
  let F : Vec3 → ℝ := S.definingFn
  have hF_c2 : ContDiff ℝ 2 F := S.contDiff_definingFn
  have hF_cont : Continuous F := hF_c2.continuous
  have hdF_cont : ∀ q : Fin 3, Continuous (pderiv3 q F) := fun q => by
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 q)).contDiff.comp
      (hF_c2.fderiv_right (m := 1) h12)).continuous
  have hddF_cont : ∀ p q : Fin 3, Continuous (pderiv3 p (pderiv3 q F)) := fun p q =>
    continuous_iff_continuousAt.mpr fun x =>
      (IsC1InDirOn3.pderiv3_of_contDiffAt_two p q
        (U := Set.univ) (fun z _ => hF_c2.contDiffAt)).2 x (mem_univ x)
  obtain ⟨_, hS_lb, _, _, hα_abs, _⟩ :=
    regNormal3_bounds_and_collar hD₀ hδ₀ hc₀ hbound_D₀ hc₀_lb
  let ψ : Vec3 → ℝ := fun x =>
    posWeight3 F x₀ δ₀ c₀ x * meanCurvature3 g F x + D₀ * surfaceTrace3 g k F x
  have htrap_abs := ((isTrappedSurface3_iff_abs_meanCurvature_lt g k S Ω).mp htrap).2
  have hψ_neg_on_S : ∀ x : Vec3, F x = 0 → ψ x < 0 := by
    intro x hx0
    have hlt : |meanCurvature3 g F x| < - surfaceTrace3 g k F x := htrap_abs x hx0
    have hα_x : |posWeight3 F x₀ δ₀ c₀ x| ≤ D₀ :=
      hα_abs x (by change F x ≤ δ₀; rw [hx0]; exact le_of_lt hδ₀)
    have hmul1 : posWeight3 F x₀ δ₀ c₀ x * meanCurvature3 g F x ≤
        D₀ * |meanCurvature3 g F x| := by
      calc
        posWeight3 F x₀ δ₀ c₀ x * meanCurvature3 g F x
            ≤ |posWeight3 F x₀ δ₀ c₀ x * meanCurvature3 g F x| := le_abs_self _
        _ = |posWeight3 F x₀ δ₀ c₀ x| * |meanCurvature3 g F x| := abs_mul _ _
        _ ≤ D₀ * |meanCurvature3 g F x| :=
            mul_le_mul_of_nonneg_right hα_x (abs_nonneg _)
    have hmul2 : D₀ * |meanCurvature3 g F x| < D₀ * (- surfaceTrace3 g k F x) :=
      mul_lt_mul_of_pos_left hlt hD₀
    dsimp only [ψ]
    linarith
  let K_col : Set Vec3 := {x : Vec3 | 0 ≤ F x ∧ F x ≤ δ₀ / 2}
  have hK_col_closed : IsClosed K_col :=
    (isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const)
  have hK_col_cpt : IsCompact K_col :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x₀ D₀) hK_col_closed fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hbound_D₀ x (by linarith [hx.2])
  have hw_cont : Continuous (collarWeight3 F δ₀) :=
    continuous_quinticStep1.comp (hF_cont.neg.div_const δ₀)
  have hS_cont : Continuous (regGradSq3 F δ₀ c₀) :=
    ((continuous_const.sub (hw_cont.pow 2)).mul continuous_const).add
      (continuous_finsetSum _ fun p _ => (hdF_cont p).pow 2)
  have hψ_contAt : ∀ x ∈ K_col, ContinuousAt ψ x := by
    intro x hx
    have hFx_δ₀ : F x ≤ δ₀ := by linarith [hx.2]
    have hxΩ : x ∈ Ω := hsub_Ω hFx_δ₀
    have hg1_x : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x :=
      fun a b => (hg_c2 x hxΩ a b).differentiableAt two_ne_zero
    have hinv_ca : ∀ a b : Fin 3, ContinuousAt (fun y => (g y)⁻¹ a b) x :=
      fun a b => (differentiableAt_inv_entry3 (hvac.riemannian x hxΩ) hg1_x a b).continuousAt
    have hchr_ca : ∀ c a b : Fin 3, ContinuousAt (fun y => christoffel3 g y c a b) x :=
      fun c a b => (differentiableAt_christoffel3 (hvac.riemannian x hxΩ) (hg_c2 x hxΩ)
        c a b).continuousAt
    have hk_ca : ∀ a b : Fin 3, ContinuousAt (fun y => k y a b) x :=
      fun a b => ((hk_c1 x hxΩ a b).differentiableAt one_ne_zero).continuousAt
    have hregN_ca : ∀ a : Fin 3, ContinuousAt (fun y => regNormal3 F δ₀ c₀ y a) x := fun a =>
      ((hw_cont.mul (hdF_cont a)).continuousAt).mul
        ((Real.continuous_sqrt.comp hS_cont).continuousAt.inv₀
          (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hc₀) (hS_lb x hFx_δ₀)))))
    have hα_ca : ContinuousAt (posWeight3 F x₀ δ₀ c₀) x :=
      continuousAt_fin3_sum fun l =>
        (((contDiff_coord3 (n := 1) l).continuous.sub continuous_const).continuousAt).mul
          (hregN_ca l)
    have hgn_ca : ContinuousAt (gradNorm3 g F) x := by
      unfold gradNorm3
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_fin3_sum fun a => continuousAt_fin3_sum fun b =>
          ((hinv_ca a b).mul (hdF_cont a).continuousAt).mul (hdF_cont b).continuousAt)
    have hgn_pos : 0 < gradNorm3 g F x := by
      unfold gradNorm3
      refine Real.sqrt_pos.mpr ?_
      have hq := hquad x hxΩ (fun p => pderiv3 p F x)
      have hrF_lb := hc₀_lb x (by linarith [hx.1]) hFx_δ₀
      have hsq : c₀ ^ 2 ≤ ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
        have h1 := pow_le_pow_left₀ (le_of_lt hc₀) hrF_lb 2
        rwa [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)] at h1
      have hc2_pos : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
      linarith
    have hgn_ne : gradNorm3 g F x ≠ 0 := ne_of_gt hgn_pos
    have hunit_ca : ∀ a : Fin 3, ContinuousAt (fun y => unitNormal3 g F y a) x := fun a =>
      (continuousAt_fin3_sum fun b => (hinv_ca a b).mul (hdF_cont b).continuousAt).div
        hgn_ca hgn_ne
    have hproj_ca : ∀ a b : Fin 3, ContinuousAt (fun y => tangentialProj3 g F y a b) x :=
      fun a b => (hinv_ca a b).sub ((hunit_ca a).mul (hunit_ca b))
    have hH_ca : ContinuousAt (meanCurvature3 g F) x := by
      unfold meanCurvature3
      exact (hgn_ca.inv₀ hgn_ne).mul
        (continuousAt_fin3_sum fun a => continuousAt_fin3_sum fun b =>
          (hproj_ca a b).mul ((hddF_cont a b).continuousAt.sub
            (continuousAt_fin3_sum fun c => (hchr_ca c a b).mul (hdF_cont c).continuousAt)))
    have htr_ca : ContinuousAt (surfaceTrace3 g k F) x := by
      unfold surfaceTrace3
      exact continuousAt_fin3_sum fun a => continuousAt_fin3_sum fun b =>
        (hproj_ca a b).mul (hk_ca a b)
    exact (hα_ca.mul hH_ca).add (continuousAt_const.mul htr_ca)
  let B_bad : Set Vec3 := {x : Vec3 | x ∈ K_col ∧ 0 ≤ ψ x}
  have hB_bad_closed : IsClosed B_bad := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxK : x ∈ K_col
    · have hlt : ψ x < 0 := by
        by_contra hge
        push Not at hge
        exact hx ⟨hxK, hge⟩
      filter_upwards [(hψ_contAt x hxK).eventually (gt_mem_nhds hlt)] with y hy hyB
      exact not_le_of_gt hy hyB.2
    · filter_upwards [hK_col_closed.isOpen_compl.mem_nhds hxK] with y hy hyB
      exact hy hyB.1
  have hB_bad_cpt : IsCompact B_bad :=
    IsCompact.of_isClosed_subset hK_col_cpt hB_bad_closed fun x hx => hx.1
  by_cases hne : B_bad.Nonempty
  · obtain ⟨xm, hxm, hmin⟩ := hB_bad_cpt.exists_isMinOn hne hF_cont.continuousOn
    have hFxm_pos : 0 < F xm := by
      rcases eq_or_lt_of_le hxm.1.1 with h0 | hpos
      · exfalso
        exact not_lt_of_ge hxm.2 (hψ_neg_on_S xm h0.symm)
      · exact hpos
    refine ⟨min (δ₀ / 2) (F xm / 2), lt_min (by positivity) (by positivity),
      min_le_left _ _, fun x hx0 hxδ => ?_⟩
    have hxK : x ∈ K_col := ⟨hx0, hxδ.trans (min_le_left _ _)⟩
    have hFx_lt : F x < F xm := by
      have : F x ≤ F xm / 2 := hxδ.trans (min_le_right _ _)
      linarith
    by_contra hgt
    push Not at hgt
    exact not_le_of_gt hFx_lt (hmin ⟨hxK, le_of_lt hgt⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨δ₀ / 2, by positivity, le_rfl, fun x hx0 hxδ => ?_⟩
    by_contra hgt
    push Not at hgt
    have : x ∈ B_bad := ⟨⟨hx0, hxδ⟩, le_of_lt hgt⟩
    rw [hne] at this
    exact this

private lemma collarWeight3_fderiv {F : Vec3 → ℝ} (hF_diff : Differentiable ℝ F)
    (δ₀ : ℝ) (p : Fin 3) (y : Vec3) :
    DifferentiableAt ℝ (collarWeight3 F δ₀) y ∧
      pderiv3 p (collarWeight3 F δ₀) y =
        δ₀⁻¹ * quinticBump1 (- F y / δ₀) * pderiv3 p F y := by
  have h1 : HasFDerivAt (fun z : Vec3 => - F z / δ₀) ((- δ₀⁻¹) • fderiv ℝ F y) y := by
    have hrew : (fun z : Vec3 => - F z / δ₀) = fun z => (- δ₀⁻¹) * F z := by ext z; ring
    rw [hrew]
    exact (hF_diff y).hasFDerivAt.const_mul (- δ₀⁻¹)
  have h2 : HasFDerivAt (collarWeight3 F δ₀)
      ((- quinticBump1 (- F y / δ₀)) • ((- δ₀⁻¹) • fderiv ℝ F y)) y := by
    unfold collarWeight3
    exact (hasDerivAt_quinticStep1 (- F y / δ₀)).comp_hasFDerivAt y h1
  refine ⟨h2.differentiableAt, ?_⟩
  unfold pderiv3
  rw [h2.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private lemma regNormal3_boundedC1At3 {F : Vec3 → ℝ} (hF_c2 : ContDiff ℝ 2 F)
    {Λ D₀ δ₀ c₀ C₁ C₂ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hD₀ : 0 < D₀) (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hcollar : ∀ x : Vec3, -δ₀ ≤ F x → F x ≤ δ₀ →
      c₀ ≤ Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2) ∧
      Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2) ≤ C₁ ∧
      ∀ a b : Fin 3, |pderiv3 a (pderiv3 b F) x| ≤ C₂)
    (hC₁_le : C₁ ≤ Λ * c₀)
    (hC₂_le : C₂ ≤ (Λ * c₀) / D₀)
    (hC₁δ₀_le : C₁ / δ₀ ≤ Λ ^ 2 / D₀)
    (hS_lb : ∀ x : Vec3, F x ≤ δ₀ → c₀ ^ 2 ≤ regGradSq3 F δ₀ c₀ x)
    (hN_abs : ∀ x : Vec3, F x ≤ δ₀ → ∀ a : Fin 3, |regNormal3 F δ₀ c₀ x a| ≤ 1)
    {x : Vec3} (hFx_δ₀ : F x ≤ δ₀) (p a : Fin 3) :
    BoundedC1At3 p x (fun y => regNormal3 F δ₀ c₀ y a) 1 (8 * Λ ^ 3 / D₀) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hΛ2 : (1 : ℝ) ≤ Λ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hΛ1 2
  have hΛ_le_Λ3 : Λ ≤ Λ ^ 3 := by
    calc
      Λ = Λ * 1 := (mul_one Λ).symm
      _ ≤ Λ * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ2 (le_of_lt hΛ_pos)
      _ = Λ ^ 3 := by ring
  have hF_cont : Continuous F := hF_c2.continuous
  have hF_diff : Differentiable ℝ F := (hF_c2.of_le one_le_two).differentiable one_ne_zero
  have hdF_diff : ∀ q : Fin 3, DifferentiableAt ℝ (pderiv3 q F) x := fun q =>
    (IsC1InDirOn3.pderiv3_of_contDiffAt_two p q
      (U := Set.univ) (fun z _ => hF_c2.contDiffAt)).1 x (mem_univ x)
  rcases lt_or_ge (F x) (-δ₀) with hlt | hge
  · have hopen : IsOpen {y : Vec3 | F y < -δ₀} := isOpen_lt hF_cont continuous_const
    have hev : (fun _ : Vec3 => (0 : ℝ)) =ᶠ[nhds x] (fun y => regNormal3 F δ₀ c₀ y a) := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      change F y < -δ₀ at hy
      have h1 : 1 ≤ - F y / δ₀ := (one_le_div hδ₀).mpr (by linarith)
      have hw0 : collarWeight3 F δ₀ y = 0 := by
        unfold collarWeight3 quinticStep1
        have hn0 : ¬ (- F y / δ₀) ≤ 0 := by linarith
        simp [hn0, h1]
      simp [regNormal3, hw0]
    refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev.symm, ?_, ?_⟩
    · rw [← hev.self_of_nhds, abs_zero]; norm_num
    · have hp0 : pderiv3 p (fun y => regNormal3 F δ₀ c₀ y a) x = 0 := by
        unfold pderiv3; rw [hev.symm.fderiv_eq]; simp
      rw [hp0, abs_zero]; positivity
  · have hcol_x := hcollar x hge hFx_δ₀
    have hdF_abs : ∀ q : Fin 3, |pderiv3 q F x| ≤ C₁ := fun q => by
      have h1 : |pderiv3 q F x| ^ 2 ≤ C₁ ^ 2 := by
        rw [sq_abs]
        have ha : (pderiv3 q F x) ^ 2 ≤ ∑ r : Fin 3, (pderiv3 r F x) ^ 2 :=
          single_le_sum (f := fun r => (pderiv3 r F x) ^ 2) (fun r _ => sq_nonneg _) (mem_univ q)
        have hb : (∑ r : Fin 3, (pderiv3 r F x) ^ 2) ≤ C₁ ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcol_x.2.1 2
          rwa [Real.sq_sqrt (sum_nonneg fun r _ => sq_nonneg _)] at this
        exact ha.trans hb
      exact le_of_sq_le_sq h1 (le_of_lt hC₁)
    have hw_b : BoundedC1At3 p x (collarWeight3 F δ₀) 1 (2 * Λ ^ 2 / D₀) := by
      obtain ⟨hw0, hw1⟩ := quinticStep1_bounds (- F x / δ₀)
      obtain ⟨hwd, hwp⟩ := collarWeight3_fderiv hF_diff δ₀ p x
      refine ⟨hwd, abs_le.mpr ⟨by change -1 ≤ collarWeight3 F δ₀ x; unfold collarWeight3; linarith,
        hw1⟩, ?_⟩
      rw [hwp, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ₀),
        abs_of_nonneg (quinticBump1_nonneg _)]
      have hb2 : quinticBump1 (- F x / δ₀) ≤ 2 := quinticBump1_le_two _
      calc
        δ₀⁻¹ * quinticBump1 (- F x / δ₀) * |pderiv3 p F x|
            ≤ (δ₀⁻¹ * 2) * C₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by positivity))
                (hdF_abs p) (abs_nonneg _) (by positivity)
        _ = 2 * (C₁ / δ₀) := by ring
        _ ≤ 2 * (Λ ^ 2 / D₀) := mul_le_mul_of_nonneg_left hC₁δ₀_le zero_le_two
        _ = 2 * Λ ^ 2 / D₀ := by ring
    have hdF_b : ∀ q : Fin 3,
        BoundedC1At3 p x (pderiv3 q F) (Λ * c₀) (Λ * c₀ / D₀) := fun q =>
      ⟨hdF_diff q, (hdF_abs q).trans hC₁_le, (hcol_x.2.2 p q).trans hC₂_le⟩
    have h1mw2_b : BoundedC1At3 p x (fun y => (1 - (collarWeight3 F δ₀ y) ^ 2) * c₀ ^ 2)
        (Λ ^ 2 * c₀ ^ 2) (4 * Λ ^ 2 * c₀ ^ 2 / D₀) := by
      have hw2_b : BoundedC1At3 p x (fun y => (collarWeight3 F δ₀ y) ^ 2) 1 (4 * Λ ^ 2 / D₀) := by
        have hm := (hw_b.mul hw_b).mono (M' := 1) (D' := 4 * Λ ^ 2 / D₀) (by norm_num)
          (by
            have : (2 * Λ ^ 2 / D₀) * 1 + 1 * (2 * Λ ^ 2 / D₀) = 4 * Λ ^ 2 / D₀ := by ring
            linarith)
        simpa only [sq] using hm
      have hsub_b : BoundedC1At3 p x (fun y => 1 - (collarWeight3 F δ₀ y) ^ 2)
          2 (4 * Λ ^ 2 / D₀) :=
        ((BoundedC1At3.const p x 1).sub hw2_b).mono (by norm_num) (by linarith)
      have hmul_b := (hsub_b.mul (BoundedC1At3.const p x (c₀ ^ 2))).mono
        (M' := 2 * c₀ ^ 2) (D' := 4 * Λ ^ 2 * c₀ ^ 2 / D₀)
        (by rw [abs_of_nonneg (sq_nonneg c₀)])
        (by
          rw [abs_of_nonneg (sq_nonneg c₀)]
          have : (4 * Λ ^ 2 / D₀) * c₀ ^ 2 + 2 * 0 = 4 * Λ ^ 2 * c₀ ^ 2 / D₀ := by ring
          linarith)
      refine ⟨hmul_b.1, ?_, hmul_b.2.2⟩
      obtain ⟨hw0, hw1⟩ := quinticStep1_bounds (- F x / δ₀)
      have hw2 : (collarWeight3 F δ₀ x) ^ 2 ≤ 1 := by
        simpa [collarWeight3] using pow_le_pow_left₀ hw0 hw1 2
      have hw2_nn : 0 ≤ (collarWeight3 F δ₀ x) ^ 2 := sq_nonneg _
      have hnn : 0 ≤ (1 - (collarWeight3 F δ₀ x) ^ 2) * c₀ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg c₀)
      rw [abs_of_nonneg hnn]
      calc
        (1 - (collarWeight3 F δ₀ x) ^ 2) * c₀ ^ 2
            ≤ 1 * c₀ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c₀)
        _ ≤ Λ ^ 2 * c₀ ^ 2 := mul_le_mul_of_nonneg_right hΛ2 (sq_nonneg c₀)
    have hsum_dF2_b : BoundedC1At3 p x (fun y => ∑ q : Fin 3, (pderiv3 q F y) ^ 2)
        (3 * Λ ^ 2 * c₀ ^ 2) (6 * Λ ^ 2 * c₀ ^ 2 / D₀) := by
      have hq_b : ∀ q : Fin 3, BoundedC1At3 p x (fun y => (pderiv3 q F y) ^ 2)
          (Λ ^ 2 * c₀ ^ 2) (2 * Λ ^ 2 * c₀ ^ 2 / D₀) := fun q => by
        have hm := (hdF_b q).mul (hdF_b q)
        have hM_eq : (Λ * c₀) * (Λ * c₀) = Λ ^ 2 * c₀ ^ 2 := by ring
        have hD_eq : (Λ * c₀ / D₀) * (Λ * c₀) + (Λ * c₀) * (Λ * c₀ / D₀) =
            2 * Λ ^ 2 * c₀ ^ 2 / D₀ := by ring
        simpa only [sq] using hm.mono (le_of_eq hM_eq) (le_of_eq hD_eq)
      have hs := BoundedC1At3.fin3_sum hq_b
      exact hs.mono (by linarith) (by
        have : 3 * (2 * Λ ^ 2 * c₀ ^ 2 / D₀) = 6 * Λ ^ 2 * c₀ ^ 2 / D₀ := by ring
        linarith)
    have hS_b : BoundedC1At3 p x (regGradSq3 F δ₀ c₀)
        (4 * Λ ^ 2 * c₀ ^ 2) (10 * Λ ^ 2 * c₀ ^ 2 / D₀) := by
      unfold regGradSq3
      exact (h1mw2_b.add hsum_dF2_b).mono (by linarith) (by
        have : 4 * Λ ^ 2 * c₀ ^ 2 / D₀ + 6 * Λ ^ 2 * c₀ ^ 2 / D₀ =
            10 * Λ ^ 2 * c₀ ^ 2 / D₀ := by ring
        linarith)
    have hsqrt_S_b : BoundedC1At3 p x (fun y => Real.sqrt (regGradSq3 F δ₀ c₀ y))
        (2 * Λ * c₀) (5 * Λ ^ 2 * c₀ / D₀) := by
      have hsq4 : Real.sqrt (4 * Λ ^ 2 * c₀ ^ 2) = 2 * Λ * c₀ := by
        have : 4 * Λ ^ 2 * c₀ ^ 2 = (2 * Λ * c₀) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by positivity)]
      have hD_eq : (10 * Λ ^ 2 * c₀ ^ 2 / D₀) / (2 * c₀) = 5 * Λ ^ 2 * c₀ / D₀ := by
        field_simp [ne_of_gt hc₀, ne_of_gt hD₀]; norm_num
      exact (hS_b.sqrt hc₀ (hS_lb x hFx_δ₀)).mono (le_of_eq hsq4) (le_of_eq hD_eq)
    have hinv_S_b : BoundedC1At3 p x (fun y => (Real.sqrt (regGradSq3 F δ₀ c₀ y))⁻¹)
        c₀⁻¹ (5 * Λ ^ 2 / (c₀ * D₀)) := by
      have hD_eq : (5 * Λ ^ 2 * c₀ / D₀) / c₀ ^ 2 = 5 * Λ ^ 2 / (c₀ * D₀) := by
        field_simp [ne_of_gt hc₀, ne_of_gt hD₀]
      exact (hsqrt_S_b.inv hc₀ (Real.le_sqrt_of_sq_le (hS_lb x hFx_δ₀))).mono
        le_rfl (le_of_eq hD_eq)
    have hnum_b : BoundedC1At3 p x (fun y => collarWeight3 F δ₀ y * pderiv3 a F y)
        (Λ * c₀) (3 * Λ ^ 3 * c₀ / D₀) := by
      refine (hw_b.mul (hdF_b a)).mono (by linarith) ?_
      have h1 : (2 * Λ ^ 2 / D₀) * (Λ * c₀) + 1 * (Λ * c₀ / D₀) =
          (2 * Λ ^ 3 + Λ) * (c₀ / D₀) := by ring
      have h2 : 3 * Λ ^ 3 * c₀ / D₀ = (3 * Λ ^ 3) * (c₀ / D₀) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hprod_b := hnum_b.mul hinv_S_b
    have hD_final : (3 * Λ ^ 3 * c₀ / D₀) * c₀⁻¹ + (Λ * c₀) * (5 * Λ ^ 2 / (c₀ * D₀)) =
        8 * Λ ^ 3 / D₀ := by
      field_simp [ne_of_gt hc₀, ne_of_gt hD₀]; try ring
    exact ⟨hprod_b.1, hN_abs x hFx_δ₀ a, hprod_b.2.2.trans (le_of_eq hD_final)⟩

private lemma vacuumFlux3_c1_and_div_bound {Ω : Set Vec3} {g k : Sym2Field3}
    {F : Vec3 → ℝ} (hF_c2 : ContDiff ℝ 2 F)
    {x₀ : Vec3} {Λ D₀ δ₀ c₀ C₁ C₂ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hD₀ : 0 < D₀) (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hg_c2 : ∀ x ∈ Ω, ∀ a b : Fin 3, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hk_c1 : ∀ x ∈ Ω, ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun y => k y a b) x)
    (hvac : SatisfiesVacuumConstraints3 g k Ω)
    (hsub_Ω : {x : Vec3 | F x ≤ δ₀} ⊆ Ω)
    (hbound_D₀ : ∀ x : Vec3, F x ≤ δ₀ → ‖x - x₀‖ ≤ D₀)
    (hcollar : ∀ x : Vec3, -δ₀ ≤ F x → F x ≤ δ₀ →
      c₀ ≤ Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2) ∧
      Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2) ≤ C₁ ∧
      ∀ a b : Fin 3, |pderiv3 a (pderiv3 b F) x| ≤ C₂)
    (hC₁_le : C₁ ≤ Λ * c₀)
    (hC₂_le : C₂ ≤ (Λ * c₀) / D₀)
    (hC₁δ₀_le : C₁ / δ₀ ≤ Λ ^ 2 / D₀)
    (hginv_bounds : ∀ x ∈ Ω,
      (∀ a b : Fin 3, |(g x)⁻¹ a b| ≤ 2) ∧
      (∀ v : Fin 3 → ℝ, (1 / 2 : ℝ) * (∑ p : Fin 3, (v p) ^ 2) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * v a * v b)) :
    let U₀ : Set Vec3 := {x : Vec3 | F x < (3 / 4 : ℝ) * δ₀}
    (∀ p : Fin 3, IsC1InDirOn3 p U₀ (vacuumFlux3 g k F x₀ D₀ δ₀ c₀ p)) ∧
    (∀ x ∈ U₀,
      |∑ p : Fin 3, pderiv3 p (vacuumFlux3 g k F x₀ D₀ δ₀ c₀ p) x| ≤
        15000000000 * Λ ^ 3 *
            (Real.sqrt (gradFrobNormSq3 g x) + Real.sqrt (frobNormSq3 (k x))) +
          15000000000 * D₀ *
            ((Real.sqrt (gradFrobNormSq3 g x)) ^ 2 + (Real.sqrt (frobNormSq3 (k x))) ^ 2)) := by
  intro U₀
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hΛ3 : (1 : ℝ) ≤ Λ ^ 3 := by simpa using pow_le_pow_left₀ zero_le_one hΛ1 3
  have hF_cont : Continuous F := hF_c2.continuous
  have hF_diff : Differentiable ℝ F := (hF_c2.of_le one_le_two).differentiable one_ne_zero
  have hdF_cont : ∀ q : Fin 3, Continuous (pderiv3 q F) := fun q => by
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 q)).contDiff.comp
      (hF_c2.fderiv_right (m := 1) h12)).continuous
  have hU₀_open : IsOpen U₀ := isOpen_lt hF_cont continuous_const
  have hU₀_δ₀ : ∀ x ∈ U₀, F x ≤ δ₀ := fun x hx => by
    change F x < (3 / 4 : ℝ) * δ₀ at hx; linarith
  have hU₀_Ω : U₀ ⊆ Ω := fun x hx => hsub_Ω (hU₀_δ₀ x hx)
  obtain ⟨_, hS_lb, hN_sq, hN_abs, hα_abs, _⟩ :=
    regNormal3_bounds_and_collar hD₀ hδ₀ hc₀ hbound_D₀ fun x hlo hhi => (hcollar x hlo hhi).1
  have hs2_lb : ∀ x ∈ U₀, 1 / 2 ≤ regS2_3 g F δ₀ c₀ x := by
    intro x hx
    have hFx := hU₀_δ₀ x hx
    have hquad := (hginv_bounds x (hU₀_Ω hx)).2 (regNormal3 F δ₀ c₀ x)
    have hnsq := hN_sq x hFx
    unfold regS2_3
    linarith
  have hw_c1 : ∀ p : Fin 3, IsC1InDirOn3 p U₀ (collarWeight3 F δ₀) := fun p => by
    refine ⟨fun y _ => (collarWeight3_fderiv hF_diff δ₀ p y).1, fun y _ => ?_⟩
    have hp_eq : pderiv3 p (collarWeight3 F δ₀) =
        fun z => δ₀⁻¹ * quinticBump1 (- F z / δ₀) * pderiv3 p F z := by
      ext z; exact (collarWeight3_fderiv hF_diff δ₀ p z).2
    rw [hp_eq]
    exact ((continuous_const.mul (continuous_quinticBump1.comp (hF_cont.neg.div_const δ₀))).mul
      (hdF_cont p)).continuousAt
  have hdF_c1 : ∀ p q : Fin 3, IsC1InDirOn3 p U₀ (pderiv3 q F) := fun p q =>
    IsC1InDirOn3.pderiv3_of_contDiffAt_two p q fun y _ => hF_c2.contDiffAt
  have hS_c1 : ∀ p : Fin 3, IsC1InDirOn3 p U₀ (regGradSq3 F δ₀ c₀) := fun p => by
    unfold regGradSq3
    exact (((IsC1InDirOn3.const p U₀ 1).sub hU₀_open
      (by simpa only [sq] using (hw_c1 p).mul hU₀_open (hw_c1 p))).mul hU₀_open
        (IsC1InDirOn3.const p U₀ (c₀ ^ 2))).add hU₀_open
      (IsC1InDirOn3.fin3_sum hU₀_open fun q =>
        by simpa only [sq] using (hdF_c1 p q).mul hU₀_open (hdF_c1 p q))
  have hS_pos_U₀ : ∀ y ∈ U₀, 0 < regGradSq3 F δ₀ c₀ y := fun y hy =>
    lt_of_lt_of_le (sq_pos_of_pos hc₀) (hS_lb y (hU₀_δ₀ y hy))
  have hregN_c1 : ∀ p a : Fin 3, IsC1InDirOn3 p U₀ (fun y => regNormal3 F δ₀ c₀ y a) :=
    fun p a => by
      unfold regNormal3
      exact ((hw_c1 p).mul hU₀_open (hdF_c1 p a)).mul hU₀_open
        (((hS_c1 p).sqrt hU₀_open hS_pos_U₀).inv hU₀_open fun y hy =>
          ne_of_gt (Real.sqrt_pos.mpr (hS_pos_U₀ y hy)))
  have hlin_c1 : ∀ p l : Fin 3, IsC1InDirOn3 p U₀ (fun y => y l - x₀ l) := fun p l =>
    IsC1InDirOn3.of_contDiffAt_one p fun y _ =>
      ((contDiff_coord3 (n := 1) l).sub contDiff_const).contDiffAt
  have hα_c1 : ∀ p : Fin 3, IsC1InDirOn3 p U₀ (posWeight3 F x₀ δ₀ c₀) := fun p => by
    unfold posWeight3
    exact IsC1InDirOn3.fin3_sum hU₀_open fun l => (hlin_c1 p l).mul hU₀_open (hregN_c1 p l)
  have hdg_c1 : ∀ p q a b : Fin 3, IsC1InDirOn3 p U₀ (pderiv3 q (fun z => g z a b)) :=
    fun p q a b => IsC1InDirOn3.pderiv3_of_contDiffAt_two p q fun y hy => hg_c2 y (hU₀_Ω hy) a b
  have hginv_c1 : ∀ p a b : Fin 3, IsC1InDirOn3 p U₀ (fun y => (g y)⁻¹ a b) := by
    intro p a b
    have hdiff : ∀ (r s : Fin 3), ∀ y ∈ U₀, DifferentiableAt ℝ (fun z => (g z)⁻¹ r s) y :=
      fun r s y hy => differentiableAt_inv_entry3 (hvac.riemannian y (hU₀_Ω hy))
        (fun u v => (hg_c2 y (hU₀_Ω hy) u v).differentiableAt two_ne_zero) r s
    refine ⟨hdiff a b, fun x hx => ?_⟩
    have hca : ContinuousAt (fun y : Vec3 =>
        - ∑ u : Fin 3, ∑ v : Fin 3,
            (g y)⁻¹ a u * pderiv3 p (fun z => g z u v) y * (g y)⁻¹ v b) x :=
      (continuousAt_fin3_sum fun u => continuousAt_fin3_sum fun v =>
        (((hdiff a u x hx).continuousAt).mul ((hdg_c1 p p u v).1 x hx).continuousAt).mul
          (hdiff v b x hx).continuousAt).neg
    refine hca.congr ?_
    filter_upwards [hU₀_open.mem_nhds hx] with y hy
    exact (pderiv3_inv_entry3 (hvac.riemannian y (hU₀_Ω hy))
      (fun u v => (hg_c2 y (hU₀_Ω hy) u v).differentiableAt two_ne_zero) p a b).symm
  have hs2_c1 : ∀ p : Fin 3, IsC1InDirOn3 p U₀ (regS2_3 g F δ₀ c₀) := fun p => by
    unfold regS2_3
    exact ((IsC1InDirOn3.const p U₀ 1).sub hU₀_open
      (IsC1InDirOn3.fin3_sum hU₀_open fun l =>
        by simpa only [sq] using (hregN_c1 p l).mul hU₀_open (hregN_c1 p l))).add hU₀_open
      (IsC1InDirOn3.fin3_sum hU₀_open fun a => IsC1InDirOn3.fin3_sum hU₀_open fun b =>
        ((hginv_c1 p a b).mul hU₀_open (hregN_c1 p a)).mul hU₀_open (hregN_c1 p b))
  have hs2_pos_U₀ : ∀ y ∈ U₀, 0 < regS2_3 g F δ₀ c₀ y := fun y hy =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hs2_lb y hy)
  have hcb_c1 : ∀ (p a b m u v q : Fin 3),
      IsC1InDirOn3 p U₀ (fun y => curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m u v q) := by
    intro p a b m u v q
    by_cases hab : u = a ∧ v = b
    · have hrew : (fun y => curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m u v q) =
          fun y => curlCrossCoeff3 (regNormal3 F δ₀ c₀ y) m q := by
        ext y; simp [curlBasisTensor3, hab]
      rw [hrew]
      fin_cases m <;> fin_cases q <;>
      · unfold curlCrossCoeff3
        first
        | exact IsC1InDirOn3.const p U₀ 0
        | exact hregN_c1 p _
        | exact (hregN_c1 p _).neg
    · have hrew : (fun y => curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m u v q) =
          fun _ => 0 := by
        ext y; simp [curlBasisTensor3, hab]
      rw [hrew]
      exact IsC1InDirOn3.const p U₀ 0
  have hΦ_c1 : ∀ p a b m : Fin 3, IsC1InDirOn3 p U₀ (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) :=
    fun p a b m => by
      unfold fluxCurlCoeff3
      exact ((hα_c1 p).mul hU₀_open
        ((hs2_c1 p).inv hU₀_open fun y hy => ne_of_gt (hs2_pos_U₀ y hy))).mul hU₀_open
        (IsC1InDirOn3.compensatedNormalForm hU₀_open (hginv_c1 p) (hregN_c1 p)
          (hcb_c1 p a b m))
  have hΘ_c1 : ∀ p i : Fin 3, IsC1InDirOn3 p U₀ (fluxMomCoeff3 g F D₀ δ₀ c₀ i) :=
    fun p i => by
      unfold fluxMomCoeff3
      exact ((((hs2_c1 p).sqrt hU₀_open hs2_pos_U₀).inv hU₀_open fun y hy =>
        ne_of_gt (Real.sqrt_pos.mpr (hs2_pos_U₀ y hy))).const_mul hU₀_open (- D₀)).mul hU₀_open
        (IsC1InDirOn3.fin3_sum hU₀_open fun e => (hginv_c1 p i e).mul hU₀_open (hregN_c1 p e))
  have hchr_c1 : ∀ p c a b : Fin 3, IsC1InDirOn3 p U₀ (fun y => christoffel3 g y c a b) :=
    fun p c a b =>
      (IsC1InDirOn3.fin3_sum hU₀_open fun d =>
        (hginv_c1 p c d).mul hU₀_open
          (((hdg_c1 p a b d).add hU₀_open (hdg_c1 p b a d)).sub hU₀_open
            (hdg_c1 p d a b))).const_mul hU₀_open (1 / 2 : ℝ)
  have hharm_c1 : ∀ p q : Fin 3, IsC1InDirOn3 p U₀ (fun y => harmonicVec3 g y q) := fun p q =>
    (IsC1InDirOn3.fin3_sum hU₀_open fun i => IsC1InDirOn3.fin3_sum hU₀_open fun j =>
      (hginv_c1 p i j).mul hU₀_open (hchr_c1 p q i j)).sub hU₀_open
      (IsC1InDirOn3.fin3_sum hU₀_open fun i => IsC1InDirOn3.fin3_sum hU₀_open fun j =>
        (hginv_c1 p i q).mul hU₀_open (hchr_c1 p j i j))
  have hcurl_c1 : ∀ p a b m q : Fin 3,
      IsC1InDirOn3 p U₀ (fun y => curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) y q) := by
    intro p a b m q
    have hpd_eq : ∀ r : Fin 3,
        pderiv3 r (fun z => (g z - euclidMetric3 z) a b) = pderiv3 r (fun z => g z a b) := by
      intro r; ext y
      change fderiv ℝ (fun z : Vec3 => g z a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) y
          (basisVec3 r) = _
      rw [fderiv_sub_const]; rfl
    fin_cases m <;> fin_cases q <;>
    · simp only [curlGrad3, hpd_eq]
      first
      | exact IsC1InDirOn3.const p U₀ 0
      | exact hdg_c1 p _ a b
      | exact (hdg_c1 p _ a b).neg
  have hk_c1_U₀ : ∀ p a b : Fin 3, IsC1InDirOn3 p U₀ (fun y => k y a b) := fun p a b =>
    IsC1InDirOn3.of_contDiffAt_one p fun y hy => hk_c1 y (hU₀_Ω hy) a b
  have htr_c1 : ∀ p : Fin 3, IsC1InDirOn3 p U₀ (covTrace3 g k) := fun p =>
    IsC1InDirOn3.fin3_sum hU₀_open fun i => IsC1InDirOn3.fin3_sum hU₀_open fun j =>
      (hginv_c1 p i j).mul hU₀_open (hk_c1_U₀ p i j)
  have hmom_c1 : ∀ p i q : Fin 3, IsC1InDirOn3 p U₀ (fun y => momentumFlux3 g k y i q) := by
    intro p i q
    by_cases hiq : i = q
    · have hrew : (fun y => momentumFlux3 g k y i q) =
          fun y => (∑ c : Fin 3, (g y)⁻¹ q c * k y q c) - covTrace3 g k y := by
        ext y; simp [momentumFlux3, hiq]
      rw [hrew]
      exact (IsC1InDirOn3.fin3_sum hU₀_open fun c =>
        (hginv_c1 p q c).mul hU₀_open (hk_c1_U₀ p q c)).sub hU₀_open (htr_c1 p)
    · have hrew : (fun y => momentumFlux3 g k y i q) =
          fun y => ∑ c : Fin 3, (g y)⁻¹ q c * k y i c := by
        ext y; simp [momentumFlux3, hiq]
      rw [hrew]
      exact IsC1InDirOn3.fin3_sum hU₀_open fun c =>
        (hginv_c1 p q c).mul hU₀_open (hk_c1_U₀ p i c)
  have h𝓕1_c1 : ∀ p q : Fin 3, IsC1InDirOn3 p U₀ (vacuumFlux1_3 g F x₀ δ₀ c₀ q) := fun p q =>
    ((hα_c1 p).mul hU₀_open (hharm_c1 p q)).const_mul hU₀_open (- (1 / 2 : ℝ))
  have h𝓕2_c1 : ∀ p q : Fin 3, IsC1InDirOn3 p U₀ (vacuumFlux2_3 g F x₀ δ₀ c₀ q) := fun p q =>
    IsC1InDirOn3.fin3_sum hU₀_open fun a => IsC1InDirOn3.fin3_sum hU₀_open fun b =>
      IsC1InDirOn3.fin3_sum hU₀_open fun m =>
        (hΦ_c1 p a b m).mul hU₀_open (hcurl_c1 p a b m q)
  have h𝓕3_c1 : ∀ p q : Fin 3, IsC1InDirOn3 p U₀ (vacuumFlux3_3 g k F D₀ δ₀ c₀ q) := fun p q =>
    IsC1InDirOn3.fin3_sum hU₀_open fun i => (hΘ_c1 p i).mul hU₀_open (hmom_c1 p i q)
  have h𝓕_c1 : ∀ p : Fin 3, IsC1InDirOn3 p U₀ (vacuumFlux3 g k F x₀ D₀ δ₀ c₀ p) := fun p =>
    ((h𝓕1_c1 p p).add hU₀_open (h𝓕2_c1 p p)).add hU₀_open (h𝓕3_c1 p p)
  refine ⟨h𝓕_c1, ?_⟩
  intro x hxU₀
  have hxΩ : x ∈ Ω := hU₀_Ω hxU₀
  have hFx_δ₀ : F x ≤ δ₀ := hU₀_δ₀ x hxU₀
  have hg1_x : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x :=
    fun a b => (hg_c2 x hxΩ a b).differentiableAt two_ne_zero
  have hk1_x : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => k y a b) x :=
    fun a b => (hk_c1 x hxΩ a b).differentiableAt one_ne_zero
  have hginv_x : ∀ a b : Fin 3, |(g x)⁻¹ a b| ≤ 2 := (hginv_bounds x hxΩ).1
  obtain ⟨_, _, hdinv_le, hharm_le, hRQ_le, hcurl_le, hmomFlux_le, hmomDiv_le⟩ :=
    vacuum_algebraic_pointwise_bounds3 hxΩ hvac hg1_x hginv_x
  set Gx : ℝ := Real.sqrt (gradFrobNormSq3 g x)
  set Kx : ℝ := Real.sqrt (frobNormSq3 (k x))
  have hG_nn : 0 ≤ Gx := Real.sqrt_nonneg _
  have hK_nn : 0 ≤ Kx := Real.sqrt_nonneg _
  let B_n : ℝ := 8 * Λ ^ 3 / D₀
  have hBn_nn : 0 ≤ B_n := by dsimp only [B_n]; positivity
  have hD₀_Bn : D₀ * B_n = 8 * Λ ^ 3 := by dsimp only [B_n]; field_simp [ne_of_gt hD₀]
  have hregN_b : ∀ p a : Fin 3,
      BoundedC1At3 p x (fun y => regNormal3 F δ₀ c₀ y a) 1 B_n :=
    fun p a => regNormal3_boundedC1At3 hF_c2 hΛ1 hD₀ hδ₀ hc₀ hC₁ hcollar
      hC₁_le hC₂_le hC₁δ₀_le hS_lb hN_abs hFx_δ₀ p a
  have hα_b : ∀ p : Fin 3, BoundedC1At3 p x (posWeight3 F x₀ δ₀ c₀) D₀ (27 * Λ ^ 3) := by
    intro p
    have hlin_b : ∀ l : Fin 3, BoundedC1At3 p x (fun y => y l - x₀ l) D₀ 1 := fun l => by
      refine ⟨(hlin_c1 p l).1 x hxU₀, ?_, ?_⟩
      · have hsq : |x l - x₀ l| ^ 2 ≤ D₀ ^ 2 := by
          rw [sq_abs]
          have h1 : (x l - x₀ l) ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
            rw [← gaussSq3_eq_norm_sq]; exact sq_le_gaussSq3 (x - x₀) l
          exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hbound_D₀ x hFx_δ₀) 2)
        exact le_of_sq_le_sq hsq (le_of_lt hD₀)
      · rw [pderiv3_sub p (differentiableAt_coord3 l x) (differentiableAt_const (x₀ l)),
          pderiv3_coord3 p l x, pderiv3_const, sub_zero]
        split_ifs <;> norm_num
    unfold posWeight3
    have hsum_b := BoundedC1At3.fin3_sum fun l => (hlin_b l).mul (hregN_b p l)
    refine ⟨hsum_b.1, hα_abs x hFx_δ₀, hsum_b.2.2.trans ?_⟩
    rw [mul_one, hD₀_Bn]
    linarith
  have hginv_b : ∀ p a b : Fin 3, BoundedC1At3 p x (fun y => (g y)⁻¹ a b) 2 (36 * Gx) :=
    fun p a b => ⟨(hginv_c1 p a b).1 x hxU₀, hginv_x a b, hdinv_le p a b⟩
  have hs2_b : ∀ p : Fin 3,
      BoundedC1At3 p x (regS2_3 g F δ₀ c₀) 25 (324 * Gx + 42 * B_n) := by
    intro p
    unfold regS2_3
    have hsq_l : ∀ l : Fin 3, BoundedC1At3 p x
        (fun y => (regNormal3 F δ₀ c₀ y l) ^ 2) 1 (2 * B_n) := fun l => by
      have hm := ((hregN_b p l).mul (hregN_b p l)).mono (M' := 1) (D' := 2 * B_n)
        (by norm_num) (by linarith)
      simpa only [sq] using hm
    have h1_b : BoundedC1At3 p x
        (fun y => 1 - ∑ l : Fin 3, (regNormal3 F δ₀ c₀ y l) ^ 2) 4 (6 * B_n) :=
      ((BoundedC1At3.const p x 1).sub (BoundedC1At3.fin3_sum hsq_l)).mono
        (by norm_num) (by linarith)
    have h2_b : BoundedC1At3 p x
        (fun y => ∑ a : Fin 3, ∑ b : Fin 3,
          (g y)⁻¹ a b * regNormal3 F δ₀ c₀ y a * regNormal3 F δ₀ c₀ y b)
        18 (324 * Gx + 36 * B_n) :=
      (BoundedC1At3.fin3_sum fun a => BoundedC1At3.fin3_sum fun b =>
        (((hginv_b p a b).mul (hregN_b p a)).mul (hregN_b p b)).mono
          (M' := 2) (D' := 36 * Gx + 4 * B_n) (by norm_num) (by linarith)).mono
        (by norm_num) (by linarith)
    exact (h1_b.add h2_b).mono (by norm_num) (by linarith)
  have hs2_inv_b : ∀ p : Fin 3,
      BoundedC1At3 p x (fun y => (regS2_3 g F δ₀ c₀ y)⁻¹) 2 (1296 * Gx + 168 * B_n) :=
    fun p => ((hs2_b p).inv (by norm_num : (0 : ℝ) < 1 / 2) (hs2_lb x hxU₀)).mono
      (by norm_num) (by
        have : (324 * Gx + 42 * B_n) / (1 / 2 : ℝ) ^ 2 = 1296 * Gx + 168 * B_n := by ring
        linarith)
  have hs2_isqrt_b : ∀ p : Fin 3,
      BoundedC1At3 p x (fun y => (Real.sqrt (regS2_3 g F δ₀ c₀ y))⁻¹)
        2 (1296 * Gx + 168 * B_n) := by
    intro p
    have hlb4 : (1 / 2 : ℝ) ^ 2 ≤ regS2_3 g F δ₀ c₀ x := by linarith [hs2_lb x hxU₀]
    have hsq_b := ((hs2_b p).sqrt (by norm_num : (0 : ℝ) < 1 / 2) hlb4).mono
      (M' := 5) (D' := 324 * Gx + 42 * B_n)
      (by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      (by
        have : (324 * Gx + 42 * B_n) / (2 * (1 / 2 : ℝ)) = 324 * Gx + 42 * B_n := by ring
        linarith)
    exact (hsq_b.inv (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.le_sqrt_of_sq_le hlb4)).mono (by norm_num) (by
        have : (324 * Gx + 42 * B_n) / (1 / 2 : ℝ) ^ 2 = 1296 * Gx + 168 * B_n := by ring
        linarith)
  have hΦ_b : ∀ p a b m : Fin 3,
      BoundedC1At3 p x (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) (60000 * D₀)
        (45000000 * Λ ^ 3 + 150000000 * D₀ * Gx) := by
    intro p a b m
    have hcb_b : ∀ u v q : Fin 3,
        BoundedC1At3 p x (fun y => curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m u v q)
          1 B_n := by
      intro u v q
      by_cases hab : u = a ∧ v = b
      · have hrew : (fun y => curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m u v q) =
            fun y => curlCrossCoeff3 (regNormal3 F δ₀ c₀ y) m q := by
          ext y; simp [curlBasisTensor3, hab]
        rw [hrew]
        fin_cases m <;> fin_cases q <;>
        · unfold curlCrossCoeff3
          first
          | exact (BoundedC1At3.const p x 0).mono (by norm_num) hBn_nn
          | exact hregN_b p _
          | exact (hregN_b p _).neg
      · have hrew : (fun y => curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m u v q) =
            fun _ => 0 := by
          ext y; simp [curlBasisTensor3, hab]
        rw [hrew]
        exact (BoundedC1At3.const p x 0).mono (by norm_num) hBn_nn
    have hcnf_b := BoundedC1At3.compensatedNormalForm (by positivity) hBn_nn
      (hginv_b p) (hregN_b p) hcb_b
    have hsinv_cnf_b : BoundedC1At3 p x
        (fun y => (regS2_3 g F δ₀ c₀ y)⁻¹ *
          compensatedNormalForm3 (fun u v => (g y)⁻¹ u v) (regNormal3 F δ₀ c₀ y)
            (curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m))
        60000 (150000000 * Gx + 5300000 * B_n) :=
      ((hs2_inv_b p).mul hcnf_b).mono (by norm_num) (by linarith)
    have hrew_Φ : fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m = fun y =>
        posWeight3 F x₀ δ₀ c₀ y * ((regS2_3 g F δ₀ c₀ y)⁻¹ *
          compensatedNormalForm3 (fun u v => (g y)⁻¹ u v) (regNormal3 F δ₀ c₀ y)
            (curlBasisTensor3 (regNormal3 F δ₀ c₀ y) a b m)) := by
      ext y; unfold fluxCurlCoeff3; ring
    rw [hrew_Φ]
    refine ((hα_b p).mul hsinv_cnf_b).mono (by linarith) ?_
    have hexp_D : (27 * Λ ^ 3) * 60000 + D₀ * (150000000 * Gx + 5300000 * B_n) =
        1620000 * Λ ^ 3 + 150000000 * D₀ * Gx + 5300000 * (D₀ * B_n) := by ring
    rw [hexp_D, hD₀_Bn]
    linarith
  have hΘ_b : ∀ p i : Fin 3,
      BoundedC1At3 p x (fluxMomCoeff3 g F D₀ δ₀ c₀ i) (12 * D₀)
        (8800 * Λ ^ 3 + 8000 * D₀ * Gx) := by
    intro p i
    have hsum_e : BoundedC1At3 p x
        (fun y => ∑ e : Fin 3, (g y)⁻¹ i e * regNormal3 F δ₀ c₀ y e)
        6 (108 * Gx + 6 * B_n) :=
      (BoundedC1At3.fin3_sum fun e => ((hginv_b p i e).mul (hregN_b p e)).mono
        (M' := 2) (D' := 36 * Gx + 2 * B_n) (by norm_num) (by linarith)).mono
        (by norm_num) (by linarith)
    have hprod1 : BoundedC1At3 p x
        (fun y => (Real.sqrt (regS2_3 g F δ₀ c₀ y))⁻¹ *
          ∑ e : Fin 3, (g y)⁻¹ i e * regNormal3 F δ₀ c₀ y e)
        12 (8000 * Gx + 1100 * B_n) :=
      ((hs2_isqrt_b p).mul hsum_e).mono (by norm_num) (by linarith)
    have hrew_Θ : fluxMomCoeff3 g F D₀ δ₀ c₀ i = fun y =>
        (- D₀) * ((Real.sqrt (regS2_3 g F δ₀ c₀ y))⁻¹ *
          ∑ e : Fin 3, (g y)⁻¹ i e * regNormal3 F δ₀ c₀ y e) := by
      ext y; unfold fluxMomCoeff3; ring
    rw [hrew_Θ]
    refine (hprod1.const_mul (- D₀)).mono
      (by rw [abs_neg, abs_of_pos hD₀]; linarith) ?_
    rw [abs_neg, abs_of_pos hD₀]
    have hexp_Θ : D₀ * (8000 * Gx + 1100 * B_n) =
        8000 * D₀ * Gx + 1100 * (D₀ * B_n) := by ring
    rw [hexp_Θ, hD₀_Bn]
    linarith
  have hdiv_split :
      (∑ p : Fin 3, pderiv3 p (vacuumFlux3 g k F x₀ D₀ δ₀ c₀ p) x) =
        (∑ p : Fin 3, pderiv3 p (vacuumFlux1_3 g F x₀ δ₀ c₀ p) x) +
        (∑ p : Fin 3, pderiv3 p (vacuumFlux2_3 g F x₀ δ₀ c₀ p) x) +
        (∑ p : Fin 3, pderiv3 p (vacuumFlux3_3 g k F D₀ δ₀ c₀ p) x) := by
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold vacuumFlux3
    rw [pderiv3_add p (((h𝓕1_c1 p p).add hU₀_open (h𝓕2_c1 p p)).1 x hxU₀)
        ((h𝓕3_c1 p p).1 x hxU₀),
      pderiv3_add p ((h𝓕1_c1 p p).1 x hxU₀) ((h𝓕2_c1 p p).1 x hxU₀)]
  have hdiv1 : |∑ p : Fin 3, pderiv3 p (vacuumFlux1_3 g F x₀ δ₀ c₀ p) x| ≤
      94000 * Λ ^ 3 * Gx + 22500 * D₀ * (Gx ^ 2 + Kx ^ 2) := by
    have hp1 : ∀ p : Fin 3,
        pderiv3 p (vacuumFlux1_3 g F x₀ δ₀ c₀ p) x =
          - (1 / 2 : ℝ) * (pderiv3 p (posWeight3 F x₀ δ₀ c₀) x * harmonicVec3 g x p +
            posWeight3 F x₀ δ₀ c₀ x * pderiv3 p (fun y => harmonicVec3 g y p) x) := by
      intro p
      unfold vacuumFlux1_3
      rw [pderiv3_const_mul p (- (1 / 2 : ℝ))
        (((hα_c1 p).mul hU₀_open (hharm_c1 p p)).1 x hxU₀),
        pderiv3_mul p ((hα_c1 p).1 x hxU₀) ((hharm_c1 p p).1 x hxU₀)]
    simp_rw [hp1, ← mul_sum, sum_add_distrib, ← mul_sum]
    rw [div_harmonicVec3_eq_scalarCurvature_add (hvac.riemannian x hxΩ) (hg_c2 x hxΩ)]
    have hA : |∑ p : Fin 3, pderiv3 p (posWeight3 F x₀ δ₀ c₀) x * harmonicVec3 g x p| ≤
        26244 * Λ ^ 3 * Gx := by
      calc
        |∑ p : Fin 3, pderiv3 p (posWeight3 F x₀ δ₀ c₀) x * harmonicVec3 g x p|
            ≤ ∑ p : Fin 3, |pderiv3 p (posWeight3 F x₀ δ₀ c₀) x * harmonicVec3 g x p| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin 3, (8748 * Λ ^ 3 * Gx) := by
              refine sum_le_sum fun p _ => ?_
              rw [abs_mul]
              calc
                |pderiv3 p (posWeight3 F x₀ δ₀ c₀) x| * |harmonicVec3 g x p|
                    ≤ (27 * Λ ^ 3) * (324 * Gx) :=
                      mul_le_mul (hα_b p).2.2 (hharm_le p) (abs_nonneg _) (by positivity)
                _ = 8748 * Λ ^ 3 * Gx := by ring
        _ = 26244 * Λ ^ 3 * Gx := by simp; ring
    have hB : |posWeight3 F x₀ δ₀ c₀ x * (scalarCurvature3 g x + harmonicQuadRem3 g x)| ≤
        45000 * D₀ * (Gx ^ 2 + Kx ^ 2) := by
      rw [abs_mul]
      calc
        |posWeight3 F x₀ δ₀ c₀ x| * |scalarCurvature3 g x + harmonicQuadRem3 g x|
            ≤ D₀ * (45000 * (Gx ^ 2 + Kx ^ 2)) :=
              mul_le_mul (hα_abs x hFx_δ₀) hRQ_le (abs_nonneg _) (le_of_lt hD₀)
        _ = 45000 * D₀ * (Gx ^ 2 + Kx ^ 2) := by ring
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd := abs_add_le
      (∑ p : Fin 3, pderiv3 p (posWeight3 F x₀ δ₀ c₀) x * harmonicVec3 g x p)
      (posWeight3 F x₀ δ₀ c₀ x * (scalarCurvature3 g x + harmonicQuadRem3 g x))
    have hnn : 0 ≤ Λ ^ 3 * Gx := by positivity
    linarith
  have hdiv2 : |∑ p : Fin 3, pderiv3 p (vacuumFlux2_3 g F x₀ δ₀ c₀ p) x| ≤
      4000000000 * Λ ^ 3 * Gx + 14000000000 * D₀ * Gx ^ 2 := by
    have hp2 : ∀ p : Fin 3,
        pderiv3 p (vacuumFlux2_3 g F x₀ δ₀ c₀ p) x =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
            (pderiv3 p (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) x *
                curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) x p +
              fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m x *
                pderiv3 p (fun y =>
                  curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) y p) x) := by
      intro p
      unfold vacuumFlux2_3
      rw [pderiv3_sum univ p fun a _ =>
        (IsC1InDirOn3.fin3_sum hU₀_open fun b => IsC1InDirOn3.fin3_sum hU₀_open fun m =>
          (hΦ_c1 p a b m).mul hU₀_open (hcurl_c1 p a b m p)).1 x hxU₀]
      refine sum_congr rfl fun a _ => ?_
      rw [pderiv3_sum univ p fun b _ =>
        (IsC1InDirOn3.fin3_sum hU₀_open fun m =>
          (hΦ_c1 p a b m).mul hU₀_open (hcurl_c1 p a b m p)).1 x hxU₀]
      refine sum_congr rfl fun b _ => ?_
      rw [pderiv3_sum univ p fun m _ =>
        ((hΦ_c1 p a b m).mul hU₀_open (hcurl_c1 p a b m p)).1 x hxU₀]
      exact sum_congr rfl fun m _ =>
        pderiv3_mul p ((hΦ_c1 p a b m).1 x hxU₀) ((hcurl_c1 p a b m p).1 x hxU₀)
    have hswap2 :
        (∑ p : Fin 3, pderiv3 p (vacuumFlux2_3 g F x₀ δ₀ c₀ p) x) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
            ∑ p : Fin 3,
              pderiv3 p (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) x *
                curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) x p := by
      simp_rw [hp2]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_add_distrib, ← mul_sum]
      have hge_c2 : ContDiffAt ℝ 2 (fun z => (g z - euclidMetric3 z) a b) x := by
        change ContDiffAt ℝ 2 (fun z => g z a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) x
        exact (hg_c2 x hxΩ a b).sub contDiffAt_const
      rw [curlGrad3_div_eq_zero m hge_c2, mul_zero, add_zero]
    rw [hswap2]
    calc
      |∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ p : Fin 3,
          pderiv3 p (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) x *
            curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) x p|
          ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ p : Fin 3,
              |pderiv3 p (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) x *
                curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) x p| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ∑ _m : Fin 3, ∑ _p : Fin 3,
            (45000000 * Λ ^ 3 * Gx + 150000000 * D₀ * Gx ^ 2) := by
            refine sum_le_sum fun a _ => sum_le_sum fun b _ =>
              sum_le_sum fun m _ => sum_le_sum fun p _ => ?_
            rw [abs_mul]
            calc
              |pderiv3 p (fluxCurlCoeff3 g F x₀ δ₀ c₀ a b m) x| *
                  |curlGrad3 m (fun z => (g z - euclidMetric3 z) a b) x p|
                  ≤ (45000000 * Λ ^ 3 + 150000000 * D₀ * Gx) * Gx :=
                    mul_le_mul (hΦ_b p a b m).2.2 (hcurl_le a b m p)
                      (abs_nonneg _) (by positivity)
              _ = 45000000 * Λ ^ 3 * Gx + 150000000 * D₀ * Gx ^ 2 := by ring
      _ = 3645000000 * Λ ^ 3 * Gx + 12150000000 * D₀ * Gx ^ 2 := by simp; ring
      _ ≤ 4000000000 * Λ ^ 3 * Gx + 14000000000 * D₀ * Gx ^ 2 := by
            have h1 : 0 ≤ Λ ^ 3 * Gx := by positivity
            have h2 : 0 ≤ D₀ * Gx ^ 2 := by positivity
            linarith
  have hdiv3 : |∑ p : Fin 3, pderiv3 p (vacuumFlux3_3 g k F D₀ δ₀ c₀ p) x| ≤
      2000000 * Λ ^ 3 * Kx + 950000 * D₀ * (Gx ^ 2 + Kx ^ 2) := by
    have hp3 : ∀ p : Fin 3,
        pderiv3 p (vacuumFlux3_3 g k F D₀ δ₀ c₀ p) x =
          ∑ i : Fin 3,
            (pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x * momentumFlux3 g k x i p +
              fluxMomCoeff3 g F D₀ δ₀ c₀ i x *
                pderiv3 p (fun y => momentumFlux3 g k y i p) x) := by
      intro p
      unfold vacuumFlux3_3
      rw [pderiv3_sum univ p fun i _ =>
        ((hΘ_c1 p i).mul hU₀_open (hmom_c1 p i p)).1 x hxU₀]
      exact sum_congr rfl fun i _ =>
        pderiv3_mul p ((hΘ_c1 p i).1 x hxU₀) ((hmom_c1 p i p).1 x hxU₀)
    have hswap3 :
        (∑ p : Fin 3, pderiv3 p (vacuumFlux3_3 g k F D₀ δ₀ c₀ p) x) =
          (∑ i : Fin 3, ∑ p : Fin 3,
            pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x * momentumFlux3 g k x i p) +
          (∑ i : Fin 3, fluxMomCoeff3 g F D₀ δ₀ c₀ i x *
            ∑ p : Fin 3, pderiv3 p (fun y => momentumFlux3 g k y i p) x) := by
      simp_rw [hp3]
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_add_distrib, ← mul_sum]
    rw [hswap3]
    have hgsym_ev : ∀ u v : Fin 3, (fun y => g y u v) =ᶠ[nhds x] (fun y => g y v u) := by
      intro u v
      filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
      exact symm_of_posDef3 (hvac.riemannian y (hU₀_Ω hy)) u v
    have hksym_ev : ∀ u v : Fin 3, (fun y => k y u v) =ᶠ[nhds x] (fun y => k y v u) := by
      intro u v
      filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
      have hs := hvac.symExtrinsic y (hU₀_Ω hy)
      simpa [Matrix.IsSymm, Matrix.transpose_apply] using
        congr_arg (fun A => A u v) hs.symm
    have hGK : 2 * (Gx * Kx) ≤ Gx ^ 2 + Kx ^ 2 := by
      have hid : (Gx ^ 2 + Kx ^ 2) - 2 * (Gx * Kx) = (Gx - Kx) ^ 2 := by ring
      linarith [sq_nonneg (Gx - Kx)]
    have h3A : |∑ i : Fin 3, ∑ p : Fin 3,
        pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x * momentumFlux3 g k x i p| ≤
        1900800 * Λ ^ 3 * Kx + 864000 * D₀ * (Gx ^ 2 + Kx ^ 2) := by
      calc
        |∑ i : Fin 3, ∑ p : Fin 3,
            pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x * momentumFlux3 g k x i p|
            ≤ ∑ i : Fin 3, ∑ p : Fin 3,
                |pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x * momentumFlux3 g k x i p| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 3, ∑ _p : Fin 3,
              (211200 * Λ ^ 3 * Kx + 96000 * D₀ * (Gx ^ 2 + Kx ^ 2)) := by
              refine sum_le_sum fun i _ => sum_le_sum fun p _ => ?_
              rw [abs_mul]
              have hm1 : |pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x| *
                  |momentumFlux3 g k x i p| ≤
                  (8800 * Λ ^ 3 + 8000 * D₀ * Gx) * (24 * Kx) :=
                mul_le_mul (hΘ_b p i).2.2 (hmomFlux_le i p) (abs_nonneg _) (by positivity)
              have hm2 : (8800 * Λ ^ 3 + 8000 * D₀ * Gx) * (24 * Kx) ≤
                  211200 * Λ ^ 3 * Kx + 96000 * D₀ * (Gx ^ 2 + Kx ^ 2) := by
                have hid : (8800 * Λ ^ 3 + 8000 * D₀ * Gx) * (24 * Kx) =
                    211200 * Λ ^ 3 * Kx + 96000 * D₀ * (2 * (Gx * Kx)) := by ring
                have hmulD : 96000 * D₀ * (2 * (Gx * Kx)) ≤
                    96000 * D₀ * (Gx ^ 2 + Kx ^ 2) :=
                  mul_le_mul_of_nonneg_left hGK (by positivity)
                linarith
              exact hm1.trans hm2
        _ = 1900800 * Λ ^ 3 * Kx + 864000 * D₀ * (Gx ^ 2 + Kx ^ 2) := by simp; ring
    have h3B : |∑ i : Fin 3, fluxMomCoeff3 g F D₀ δ₀ c₀ i x *
        ∑ p : Fin 3, pderiv3 p (fun y => momentumFlux3 g k y i p) x| ≤
        23328 * D₀ * (Gx ^ 2 + Kx ^ 2) := by
      calc
        |∑ i : Fin 3, fluxMomCoeff3 g F D₀ δ₀ c₀ i x *
            ∑ p : Fin 3, pderiv3 p (fun y => momentumFlux3 g k y i p) x|
            ≤ ∑ i : Fin 3, |fluxMomCoeff3 g F D₀ δ₀ c₀ i x *
                ∑ p : Fin 3, pderiv3 p (fun y => momentumFlux3 g k y i p) x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, (7776 * D₀ * (Gx ^ 2 + Kx ^ 2)) := by
              refine sum_le_sum fun i _ => ?_
              rw [abs_mul, div_momentumFlux3_eq (hvac.riemannian x hxΩ) hgsym_ev hksym_ev
                hg1_x hk1_x i, hvac.momentum x hxΩ i, zero_add]
              calc
                |fluxMomCoeff3 g F D₀ δ₀ c₀ i x| *
                    |(1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3,
                      pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d) -
                    (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
                      (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x *
                        momentumFlux3 g k x i b)|
                    ≤ (12 * D₀) * (648 * (Gx ^ 2 + Kx ^ 2)) :=
                      mul_le_mul (hΘ_b 0 i).2.1 (hmomDiv_le i) (abs_nonneg _) (by positivity)
                _ = 7776 * D₀ * (Gx ^ 2 + Kx ^ 2) := by ring
        _ = 23328 * D₀ * (Gx ^ 2 + Kx ^ 2) := by simp; ring
    have hadd := abs_add_le
      (∑ i : Fin 3, ∑ p : Fin 3,
        pderiv3 p (fluxMomCoeff3 g F D₀ δ₀ c₀ i) x * momentumFlux3 g k x i p)
      (∑ i : Fin 3, fluxMomCoeff3 g F D₀ δ₀ c₀ i x *
        ∑ p : Fin 3, pderiv3 p (fun y => momentumFlux3 g k y i p) x)
    have h1 : 0 ≤ Λ ^ 3 * Kx := by positivity
    have h2 : 0 ≤ D₀ * (Gx ^ 2 + Kx ^ 2) := by positivity
    linarith
  rw [hdiv_split]
  have htri1 := abs_add_le
    ((∑ p : Fin 3, pderiv3 p (vacuumFlux1_3 g F x₀ δ₀ c₀ p) x) +
      (∑ p : Fin 3, pderiv3 p (vacuumFlux2_3 g F x₀ δ₀ c₀ p) x))
    (∑ p : Fin 3, pderiv3 p (vacuumFlux3_3 g k F D₀ δ₀ c₀ p) x)
  have htri2 := abs_add_le
    (∑ p : Fin 3, pderiv3 p (vacuumFlux1_3 g F x₀ δ₀ c₀ p) x)
    (∑ p : Fin 3, pderiv3 p (vacuumFlux2_3 g F x₀ δ₀ c₀ p) x)
  have hnn1 : 0 ≤ Λ ^ 3 * Gx := by positivity
  have hnn2 : 0 ≤ Λ ^ 3 * Kx := by positivity
  have hnn3 : 0 ≤ D₀ * Gx ^ 2 := by positivity
  have hnn4 : 0 ≤ D₀ * Kx ^ 2 := by positivity
  linarith

/-- **Conditional scale-critical 3D Einstein vacuum trapped-surface exclusion in
`(L^∞(Ω) ∩ Ẇ^{1,3}(Ω)) × L³(Ω)` without symmetry assumptions.**

For every dimensionless collar/shape parameter `Λ ≥ 1`, every open domain `Ω ⊆ ℝ³`, and every
`C² × C¹` solution `(g, k)` of the 3D Einstein vacuum constraint equations on `Ω` satisfying
* pointwise `L^∞` metric proximity `∀ x ∈ Ω, frobNormSq3 (g x - euclidMetric3 x) ≤ ε₀(Λ)²` in
  Cartesian coordinates,
* scale-invariant `Ẇ^{1,3}(Ω)` metric-gradient smallness
  `∫ x in Ω, (√(gradFrobNormSq3 g x))³ ≤ ε₀(Λ)³`, and
* scale-invariant `L³(Ω)` extrinsic-curvature smallness
  `∫ x in Ω, (√(frobNormSq3 (k x)))³ ≤ ε₀(Λ)³`
with `ε₀(Λ) = vacuumW13Threshold3 Λ > 0`, no compact `C²` closed `2`-surface `S` of arbitrary
genus satisfying `UniformC2DomainSurface3 S Ω Λ` (with no convexity or star-shapedness
assumption) can be a trapped surface in `(Ω, g, k)`. -/
theorem no_trapped_surface_vacuum_w13_l3 {Λ : ℝ} {Ω : Set Vec3} {g k : Sym2Field3}
    {S : ClosedSurface3}
    (hΩ : IsOpen Ω)
    (hg_c2 : ∀ x ∈ Ω, ∀ a b : Fin 3, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hk_c1 : ∀ x ∈ Ω, ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun y => k y a b) x)
    (hvac : SatisfiesVacuumConstraints3 g k Ω)
    (hS : UniformC2DomainSurface3 S Ω Λ)
    (hlinf : ∀ x ∈ Ω, frobNormSq3 (g x - euclidMetric3 x) ≤ (vacuumW13Threshold3 Λ) ^ 2)
    (hG_int : IntegrableOn (fun x => (Real.sqrt (gradFrobNormSq3 g x)) ^ 3) Ω)
    (hG_le : (∫ x in Ω, (Real.sqrt (gradFrobNormSq3 g x)) ^ 3) ≤ (vacuumW13Threshold3 Λ) ^ 3)
    (hK_int : IntegrableOn (fun x => (Real.sqrt (frobNormSq3 (k x))) ^ 3) Ω)
    (hK_le : (∫ x in Ω, (Real.sqrt (frobNormSq3 (k x))) ^ 3) ≤ (vacuumW13Threshold3 Λ) ^ 3) :
    ¬ IsTrappedSurface3 g k S Ω := by
  intro htrap
  let ε₀ : ℝ := vacuumW13Threshold3 Λ
  let F : Vec3 → ℝ := S.definingFn
  let B₁ : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hB₁_pos : 0 < B₁ := unitBallVol3_pos
  have hε₀_pos : 0 < ε₀ := vacuumW13Threshold3_pos Λ
  obtain ⟨hΛ1, x₀, D₀, δ₀, c₀, C₁, C₂, hD₀, hδ₀, hc₀, hC₁, _,
    hsub_Ω, hbound_D₀, hvol_lb, hcollar, hC₁_c₀, hc₀_δ₀, hC₂_c₀⟩ := hS
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hΛ3 : (1 : ℝ) ≤ Λ ^ 3 := by simpa using pow_le_pow_left₀ zero_le_one hΛ1 3
  have hmaxΛ : max 1 Λ = Λ := max_eq_right hΛ1
  have hε₀_200 : ε₀ ≤ 1 / 200 := min_le_left _ _
  have hε₀_1 : ε₀ ≤ 1 := hε₀_200.trans (by norm_num)
  have hε₀_shell : 8100 * Λ * ε₀ ≤ 1 := by
    have hle : ε₀ ≤ 1 / (8100 * max 1 Λ) := (min_le_right _ _).trans (min_le_left _ _)
    rw [hmaxΛ] at hle
    have hmul := (le_div_iff₀ (by positivity : 0 < 8100 * Λ)).mp hle
    linarith
  have hε₀_bulk : 45000000000 * (1 + 6 * B₁) * Λ ^ 3 * ε₀ ≤ Λ⁻¹ := by
    have hle : ε₀ ≤ 1 / (45000000000 * (1 + 6 * B₁) * (max 1 Λ) ^ 4) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [hmaxΛ] at hle
    have hden : 0 < 45000000000 * (1 + 6 * B₁) * Λ ^ 4 := by positivity
    have hmul : ε₀ * (45000000000 * (1 + 6 * B₁) * Λ ^ 4) ≤ 1 := (le_div_iff₀ hden).mp hle
    have hrew : (45000000000 * (1 + 6 * B₁) * Λ ^ 3 * ε₀) * Λ =
        ε₀ * (45000000000 * (1 + 6 * B₁) * Λ ^ 4) := by ring
    rw [← one_div]
    exact (le_div_iff₀ hΛ_pos).mpr (by linarith)
  have hC₁_le : C₁ ≤ Λ * c₀ := (div_le_iff₀ hc₀).mp hC₁_c₀
  have hc₀D₀_le : c₀ * D₀ ≤ Λ * δ₀ := (div_le_iff₀ hδ₀).mp hc₀_δ₀
  have hC₂D₀_le : C₂ * D₀ ≤ Λ * c₀ := by
    have := (div_le_iff₀ hc₀).mp hC₂_c₀; linarith
  have hC₂_le : C₂ ≤ (Λ * c₀) / D₀ := (le_div_iff₀ hD₀).mpr hC₂D₀_le
  have hC₁δ₀_le : C₁ / δ₀ ≤ Λ ^ 2 / D₀ := by
    rw [div_le_div_iff₀ hδ₀ hD₀]
    calc
      C₁ * D₀ ≤ (Λ * c₀) * D₀ := mul_le_mul_of_nonneg_right hC₁_le (le_of_lt hD₀)
      _ = Λ * (c₀ * D₀) := by ring
      _ ≤ Λ * (Λ * δ₀) := mul_le_mul_of_nonneg_left hc₀D₀_le (le_of_lt hΛ_pos)
      _ = Λ ^ 2 * δ₀ := by ring
  have hginv_bounds : ∀ x ∈ Ω,
      (∀ a b : Fin 3, |(g x)⁻¹ a b| ≤ 2) ∧
      (∀ v : Fin 3 → ℝ, (1 / 2 : ℝ) * (∑ p : Fin 3, (v p) ^ 2) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * v a * v b) := by
    intro x hx
    have hent : ∀ a b : Fin 3, |(g x - 1) a b| ≤ ε₀ := fun a b => by
      simpa [euclidMetric3] using
        entry_abs_le_of_frobNormSq3_le (le_of_lt hε₀_pos) (hlinf x hx) a b
    have hinv := matrix_near_one_inv_bounds3 (le_of_lt hε₀_pos) hε₀_200 hent
    exact ⟨hinv.2.2.2.1, hinv.2.2.2.2⟩
  obtain ⟨_, _, _, _, hα_abs, hcollar_agree⟩ :=
    regNormal3_bounds_and_collar hD₀ hδ₀ hc₀ hbound_D₀ fun x hlo hhi => (hcollar x hlo hhi).1
  obtain ⟨δ, hδ_pos, hδ_le_half, hψ_le_on_δ⟩ :=
    exists_trapped_collar_delta3 hD₀ hδ₀ hc₀ hg_c2 hk_c1 hvac hsub_Ω hbound_D₀
      (fun x hlo hhi => (hcollar x hlo hhi).1) (fun x hx => (hginv_bounds x hx).2) htrap
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_le_half.trans (by linarith)
  have hF_c2 : ContDiff ℝ 2 F := S.contDiff_definingFn
  have hF_cont : Continuous F := hF_c2.continuous
  have hF_diff : Differentiable ℝ F := (hF_c2.of_le one_le_two).differentiable one_ne_zero
  have hdF_cont : ∀ q : Fin 3, Continuous (pderiv3 q F) := fun q => by
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 q)).contDiff.comp
      (hF_c2.fderiv_right (m := 1) h12)).continuous
  have hddF_cont : ∀ p q : Fin 3, Continuous (pderiv3 p (pderiv3 q F)) := fun p q =>
    continuous_iff_continuousAt.mpr fun x =>
      (IsC1InDirOn3.pderiv3_of_contDiffAt_two p q
        (U := Set.univ) (fun z _ => hF_c2.contDiffAt)).2 x (mem_univ x)
  let rF : Vec3 → ℝ := fun x => Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)
  have hrF_cont : Continuous rF :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ => (hdF_cont p).pow 2)
  let U₀ : Set Vec3 := {x : Vec3 | F x < (3 / 4 : ℝ) * δ₀}
  have hU₀_open : IsOpen U₀ := isOpen_lt hF_cont continuous_const
  have hU₀_Ω : U₀ ⊆ Ω := fun x hx => hsub_Ω (by change F x < _ at hx; change F x ≤ δ₀; linarith)
  obtain ⟨h𝓕_c1, hdiv_bound⟩ :=
    vacuumFlux3_c1_and_div_bound hF_c2 hΛ1 hD₀ hδ₀ hc₀ hC₁ hg_c2 hk_c1 hvac
      hsub_Ω hbound_D₀ hcollar hC₁_le hC₂_le hC₁δ₀_le hginv_bounds
  let 𝓕 : Fin 3 → Vec3 → ℝ := vacuumFlux3 g k F x₀ D₀ δ₀ c₀
  let α : Vec3 → ℝ := posWeight3 F x₀ δ₀ c₀
  have hα_c1 : IsC1InDirOn3 0 U₀ α := by
    unfold α posWeight3
    have hw_c1 : IsC1InDirOn3 0 U₀ (collarWeight3 F δ₀) := by
      refine ⟨fun y _ => (collarWeight3_fderiv hF_diff δ₀ 0 y).1, fun y _ => ?_⟩
      have hp_eq : pderiv3 0 (collarWeight3 F δ₀) =
          fun z => δ₀⁻¹ * quinticBump1 (- F z / δ₀) * pderiv3 0 F z := by
        ext z; exact (collarWeight3_fderiv hF_diff δ₀ 0 z).2
      rw [hp_eq]
      exact ((continuous_const.mul (continuous_quinticBump1.comp (hF_cont.neg.div_const δ₀))).mul
        (hdF_cont 0)).continuousAt
    have hdF0 : ∀ q : Fin 3, IsC1InDirOn3 0 U₀ (pderiv3 q F) := fun q =>
      IsC1InDirOn3.pderiv3_of_contDiffAt_two 0 q fun y _ => hF_c2.contDiffAt
    have hS0 : IsC1InDirOn3 0 U₀ (regGradSq3 F δ₀ c₀) := by
      unfold regGradSq3
      exact (((IsC1InDirOn3.const 0 U₀ 1).sub hU₀_open
        (by simpa only [sq] using hw_c1.mul hU₀_open hw_c1)).mul hU₀_open
          (IsC1InDirOn3.const 0 U₀ (c₀ ^ 2))).add hU₀_open
        (IsC1InDirOn3.fin3_sum hU₀_open fun q =>
          by simpa only [sq] using (hdF0 q).mul hU₀_open (hdF0 q))
    have hS_pos : ∀ y ∈ U₀, 0 < regGradSq3 F δ₀ c₀ y := fun y hy =>
      lt_of_lt_of_le (sq_pos_of_pos hc₀)
        ((regNormal3_bounds_and_collar hD₀ hδ₀ hc₀ hbound_D₀
          fun z hlo hhi => (hcollar z hlo hhi).1).2.1 y (by change F y < _ at hy; linarith))
    refine IsC1InDirOn3.fin3_sum hU₀_open fun l => ?_
    have hlin0 : IsC1InDirOn3 0 U₀ (fun y => y l - x₀ l) :=
      IsC1InDirOn3.of_contDiffAt_one 0 fun y _ =>
        ((contDiff_coord3 (n := 1) l).sub contDiff_const).contDiffAt
    unfold regNormal3
    exact hlin0.mul hU₀_open ((hw_c1.mul hU₀_open (hdF0 l)).mul hU₀_open
      ((hS0.sqrt hU₀_open hS_pos).inv hU₀_open fun y hy =>
        ne_of_gt (Real.sqrt_pos.mpr (hS_pos y hy))))
  let θ : Vec3 → ℝ := fun x => quinticStep1 (F x / δ)
  let η : Vec3 → ℝ := fun x => δ⁻¹ * quinticBump1 (F x / δ)
  let K_δ : Set Vec3 := {x : Vec3 | F x ≤ δ}
  have hK_δ_closed : IsClosed K_δ := isClosed_le hF_cont continuous_const
  have hK_δ_cpt : IsCompact K_δ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x₀ D₀) hK_δ_closed fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hbound_D₀ x (le_trans hx hδ_le_δ₀)
  have hK_δ_U₀ : K_δ ⊆ U₀ := fun x hx => by
    change F x < (3 / 4 : ℝ) * δ₀; change F x ≤ δ at hx; linarith
  have hθ_cont : Continuous θ := continuous_quinticStep1.comp (hF_cont.div_const δ)
  have hη_cont : Continuous η :=
    continuous_const.mul (continuous_quinticBump1.comp (hF_cont.div_const δ))
  have hθ_supp_K : Function.support θ ⊆ K_δ := by
    intro x hx
    rw [Function.mem_support] at hx
    change F x ≤ δ
    by_contra hgt; push Not at hgt
    have h1 : 1 ≤ F x / δ := (one_le_div hδ_pos).mpr (le_of_lt hgt)
    have h0 : θ x = 0 := by
      dsimp only [θ, quinticStep1]
      have hn0 : ¬ F x / δ ≤ 0 := by linarith
      simp [hn0, h1]
    exact hx h0
  have hη_supp_shell : Function.support η ⊆ {x : Vec3 | 0 ≤ F x ∧ F x ≤ δ} := by
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h0 : F x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (le_of_lt hδ_pos)
      exact hx (by simp [η, quinticBump1, h0])
    · by_contra hgt; push Not at hgt
      have h1 : 1 ≤ F x / δ := (one_le_div hδ_pos).mpr (le_of_lt hgt)
      have hn0 : ¬ F x / δ ≤ 0 := by linarith
      exact hx (by simp [η, quinticBump1, hn0, h1])
  have hη_supp_K : Function.support η ⊆ K_δ := fun x hx => (hη_supp_shell hx).2
  have hθ_tsupp_K : tsupport θ ⊆ K_δ := closure_minimal hθ_supp_K hK_δ_closed
  have hθ_diff : ∀ x : Vec3, DifferentiableAt ℝ θ x := fun x => by
    have h1 : DifferentiableAt ℝ (fun y : Vec3 => F y / δ) x := by
      simpa only [div_eq_mul_inv] using (hF_diff x).mul_const δ⁻¹
    simpa only [θ, Function.comp_def] using
      (hasDerivAt_quinticStep1 (F x / δ)).differentiableAt.comp x h1
  have hθ_fderiv : ∀ (p : Fin 3) (x : Vec3),
      fderiv ℝ θ x (basisVec3 p) = - η x * pderiv3 p F x := by
    intro p x
    have h1 : HasFDerivAt (fun y : Vec3 => F y / δ) (δ⁻¹ • fderiv ℝ F x) x := by
      simpa [div_eq_inv_mul] using ((hF_diff x).hasFDerivAt.const_mul δ⁻¹)
    have h2 : HasFDerivAt θ ((- quinticBump1 (F x / δ)) • (δ⁻¹ • fderiv ℝ F x)) x := by
      simpa only [θ, Function.comp_def] using
        (hasDerivAt_quinticStep1 (F x / δ)).comp_hasFDerivAt x h1
    rw [h2.fderiv]
    simp [η, pderiv3, smul_eq_mul]
    ring
  have hibp_𝓕 :
      (∫ x : Vec3, η x * (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x)) =
        ∫ x : Vec3, θ x * (∑ p : Fin 3, pderiv3 p (𝓕 p) x) := by
    have hibp_p : ∀ p : Fin 3,
        (∫ x : Vec3, η x * (𝓕 p x * pderiv3 p F x)) =
          ∫ x : Vec3, θ x * pderiv3 p (𝓕 p) x := by
      intro p
      have hint_fg : Integrable (fun x : Vec3 => θ x * 𝓕 p x) :=
        integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
          (Function.support_mul_subset_left θ (𝓕 p) |>.trans hθ_supp_K)
          (hθ_cont.continuousOn.mul (h𝓕_c1 p).continuousOn)
      have hint_fg' : Integrable (fun x : Vec3 => θ x * fderiv ℝ (𝓕 p) x (basisVec3 p)) :=
        integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
          (Function.support_mul_subset_left θ _ |>.trans hθ_supp_K)
          (hθ_cont.continuousOn.mul (h𝓕_c1 p).pderiv3_continuousOn)
      have hint_f'g : Integrable (fun x : Vec3 => fderiv ℝ θ x (basisVec3 p) * 𝓕 p x) := by
        simp_rw [hθ_fderiv p]
        exact integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
          (Function.support_mul_subset_left _ _ |>.trans
            (Function.support_mul_subset_left _ _ |>.trans
              ((Function.support_neg η).symm ▸ hη_supp_K)))
          ((hη_cont.neg.mul (hdF_cont p)).continuousOn.mul (h𝓕_c1 p).continuousOn)
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        hint_f'g hint_fg' hint_fg
        (fun x _ => hθ_diff x)
        (fun x hx => (h𝓕_c1 p).1 x (hK_δ_U₀ (hθ_tsupp_K hx)))
      simp_rw [hθ_fderiv p] at h
      have hneg_l : (∫ x : Vec3, (- η x * pderiv3 p F x) * 𝓕 p x) =
          - ∫ x : Vec3, η x * (𝓕 p x * pderiv3 p F x) := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hneg_l] at h
      have hEq : (∫ x : Vec3, η x * (𝓕 p x * pderiv3 p F x)) =
          ∫ x : Vec3, θ x * fderiv ℝ (𝓕 p) x (basisVec3 p) := by linarith
      exact hEq
    have hint_L : ∀ p : Fin 3, Integrable (fun x : Vec3 => η x * (𝓕 p x * pderiv3 p F x)) :=
      fun p => integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
        (Function.support_mul_subset_left _ _ |>.trans hη_supp_K)
        (hη_cont.continuousOn.mul ((h𝓕_c1 p).continuousOn.mul (hdF_cont p).continuousOn))
    have hint_R : ∀ p : Fin 3, Integrable (fun x : Vec3 => θ x * pderiv3 p (𝓕 p) x) :=
      fun p => integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
        (Function.support_mul_subset_left _ _ |>.trans hθ_supp_K)
        (hθ_cont.continuousOn.mul (h𝓕_c1 p).pderiv3_continuousOn)
    have hL_sum : (∫ x : Vec3, η x * (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x)) =
        ∑ p : Fin 3, ∫ x : Vec3, η x * (𝓕 p x * pderiv3 p F x) := by
      rw [← integral_finsetSum univ (fun p _ => hint_L p)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [mul_sum]
    have hR_sum : (∫ x : Vec3, θ x * (∑ p : Fin 3, pderiv3 p (𝓕 p) x)) =
        ∑ p : Fin 3, ∫ x : Vec3, θ x * pderiv3 p (𝓕 p) x := by
      rw [← integral_finsetSum univ (fun p _ => hint_R p)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [mul_sum]
    rw [hL_sum, hR_sum]
    exact sum_congr rfl fun p _ => hibp_p p
  have hmink := minkowski_shell_curvature_eq3 hF_c2 hc₀ hδ_pos hδ_le_half hbound_D₀
    fun x hlo hhi => (hcollar x hlo hhi).1
  have harea := shell_area_lower_bound3 hF_c2 hD₀ hδ_pos hδ_le_δ₀ hbound_D₀
  dsimp only at hmink harea
  have hη_nonneg : ∀ x : Vec3, 0 ≤ η x := fun x =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt hδ_pos)) (quinticBump1_nonneg _)
  have hint_η_rF : Integrable (fun x : Vec3 => η x * rF x) :=
    (hη_cont.mul hrF_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_δ_cpt
        ((Function.support_mul_subset_left _ _).trans hη_supp_K))
  have hint_shell_g : Integrable (fun x : Vec3 =>
      η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x)) := by
    refine integrable_of_continuousOn_open_of_support_subset_compact
      (isOpen_lt continuous_const hF_cont |>.inter hU₀_open)
      (IsCompact.of_isClosed_subset hK_δ_cpt
        ((isClosed_le continuous_const hF_cont).inter hK_δ_closed) fun x hx => hx.2)
      (fun x hx => ⟨lt_of_lt_of_le (by linarith : - (δ₀ / 2) < 0) hx.1, hK_δ_U₀ hx.2⟩)
      ((Function.support_mul_subset_left _ _).trans hη_supp_shell) ?_
    intro x hx
    change - (δ₀ / 2) < F x ∧ F x < (3 / 4 : ℝ) * δ₀ at hx
    have hxU₀ : x ∈ U₀ := hx.2
    have hxΩ : x ∈ Ω := hU₀_Ω hxU₀
    have hg1_x : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x :=
      fun a b => (hg_c2 x hxΩ a b).differentiableAt two_ne_zero
    have hinv_ca : ∀ a b : Fin 3, ContinuousAt (fun y => (g y)⁻¹ a b) x :=
      fun a b => (differentiableAt_inv_entry3 (hvac.riemannian x hxΩ) hg1_x a b).continuousAt
    have hgn_ca : ContinuousAt (gradNorm3 g F) x := by
      unfold gradNorm3
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_fin3_sum fun a => continuousAt_fin3_sum fun b =>
          ((hinv_ca a b).mul (hdF_cont a).continuousAt).mul (hdF_cont b).continuousAt)
    have hgn_ne : gradNorm3 g F x ≠ 0 := by
      refine ne_of_gt (Real.sqrt_pos.mpr ?_)
      have hquad := (hginv_bounds x hxΩ).2 (fun p => pderiv3 p F x)
      have hrF_lb : c₀ ≤ rF x := (hcollar x (by linarith [hx.1]) (by linarith [hx.2])).1
      have hsq : c₀ ^ 2 ≤ ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
        have := pow_le_pow_left₀ (le_of_lt hc₀) hrF_lb 2
        rwa [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)] at this
      have hc2 : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
      linarith
    have hunit_ca : ∀ a : Fin 3, ContinuousAt (fun y => unitNormal3 g F y a) x := fun a =>
      (continuousAt_fin3_sum fun b => (hinv_ca a b).mul (hdF_cont b).continuousAt).div
        hgn_ca hgn_ne
    have hproj_ca : ∀ a b : Fin 3, ContinuousAt (fun y => tangentialProj3 g F y a b) x :=
      fun a b => (hinv_ca a b).sub ((hunit_ca a).mul (hunit_ca b))
    exact (hη_cont.continuousAt.mul ((hα_c1.1 x hxU₀).continuousAt.mul
      (continuousAt_fin3_sum fun a => continuousAt_fin3_sum fun b =>
        (hproj_ca a b).mul (hddF_cont a b).continuousAt))).continuousWithinAt
  let shell_e : Vec3 → ℝ := fun x =>
    η x * (∑ q : Fin 3, (x q - x₀ q) *
        (pderiv3 q F x / Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2)))) *
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((if a = b then 1 else 0) -
          (pderiv3 a F x / Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2))) *
          (pderiv3 b F x / Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2)))) *
        pderiv3 a (pderiv3 b F) x)
  have hint_shell_e : Integrable shell_e := by
    have hrS_cont : Continuous (fun x : Vec3 =>
        Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2))) :=
      Real.continuous_sqrt.comp (continuous_const.max
        (continuous_finsetSum _ fun p _ => (hdF_cont p).pow 2))
    have hrS_ne : ∀ x : Vec3,
        Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2)) ≠ 0 :=
      fun x => ne_of_gt (Real.sqrt_pos.mpr
        (lt_of_lt_of_le (by positivity : 0 < c₀ ^ 2 / 4) (le_max_left _ _)))
    have hnS_cont : ∀ q : Fin 3, Continuous (fun x : Vec3 =>
        pderiv3 q F x / Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2))) :=
      fun q => (hdF_cont q).div hrS_cont hrS_ne
    have hcont_e : Continuous shell_e :=
      (hη_cont.mul (continuous_finsetSum _ fun q _ =>
        ((contDiff_coord3 (n := 1) q).continuous.sub continuous_const).mul (hnS_cont q))).mul
        (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.sub ((hnS_cont a).mul (hnS_cont b))).mul (hddF_cont a b))
    exact hcont_e.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_δ_cpt fun x hx => by
        rw [Function.mem_support] at hx
        have hη_ne : η x ≠ 0 := fun h0 => hx (by simp [shell_e, h0])
        exact hη_supp_K (Function.mem_support.mpr hη_ne))
  have hshell_pw_lb : ∀ x : Vec3,
      shell_e x - η x * rF x ≤
        η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
          tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) := by
    intro x
    by_cases hη0 : η x = 0
    · simp [shell_e, hη0]
    · obtain ⟨hx0, hxδ⟩ := hη_supp_shell (Function.mem_support.mpr hη0)
      have hFx_δ₀ : F x ≤ δ₀ := hxδ.trans hδ_le_δ₀
      have hxΩ : x ∈ Ω := hsub_Ω hFx_δ₀
      have hcol_x := hcollar x (by linarith) hFx_δ₀
      have hsq_lb : c₀ ^ 2 ≤ ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
        have := pow_le_pow_left₀ (le_of_lt hc₀) hcol_x.1 2
        rwa [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)] at this
      have hmax_eq : max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2) =
          ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := max_eq_right (by linarith [sq_nonneg c₀])
      have hhnz : ∑ p : Fin 3, (pderiv3 p F x) ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hc₀) hsq_lb)
      obtain ⟨hn_eq, _⟩ := hcollar_agree g x hFx_δ₀ (fun _ _ => trivial) hx0
      have hα_eq : (∑ q : Fin 3, (x q - x₀ q) *
          (pderiv3 q F x / Real.sqrt (max (c₀ ^ 2 / 4) (∑ p : Fin 3, (pderiv3 p F x) ^ 2)))) =
          α x := by
        rw [hmax_eq]
        unfold α posWeight3
        exact sum_congr rfl fun q _ => by rw [hn_eq q]
      have hdiff_P :
          |α x * (∑ a : Fin 3, ∑ b : Fin 3,
            (((if a = b then 1 else 0) -
              (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
              tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x)| ≤ rF x := by
        rw [abs_mul]
        have hsum_P : |∑ a : Fin 3, ∑ b : Fin 3,
            (((if a = b then 1 else 0) -
              (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
              tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x| ≤
            8100 * ε₀ * C₂ := by
          calc
            |∑ a : Fin 3, ∑ b : Fin 3,
                (((if a = b then 1 else 0) -
                  (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
                  tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x|
                ≤ ∑ a : Fin 3, ∑ b : Fin 3,
                    |(((if a = b then 1 else 0) -
                      (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
                      tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (900 * ε₀ * C₂) := by
                  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
                  rw [abs_mul, abs_sub_comm]
                  have hP := tangentialProj3_sub_euclid_le g F x (le_of_lt hε₀_pos) hε₀_200
                    (entry_abs_le_of_frobNormSq3_le (le_of_lt hε₀_pos) (hlinf x hxΩ)) hhnz a b
                  calc
                    |tangentialProj3 g F x a b -
                        ((if a = b then 1 else 0) -
                          (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x))| *
                        |pderiv3 a (pderiv3 b F) x|
                        ≤ (900 * ε₀) * C₂ :=
                          mul_le_mul hP (hcol_x.2.2 a b) (abs_nonneg _) (by positivity)
                    _ = 900 * ε₀ * C₂ := by ring
            _ = 8100 * ε₀ * C₂ := by simp; ring
        calc
          |α x| * |∑ a : Fin 3, ∑ b : Fin 3,
              (((if a = b then 1 else 0) -
                (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
                tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x|
              ≤ D₀ * (8100 * ε₀ * C₂) :=
                mul_le_mul (hα_abs x hFx_δ₀) hsum_P (abs_nonneg _) (le_of_lt hD₀)
          _ = 8100 * ε₀ * (C₂ * D₀) := by ring
          _ ≤ 8100 * ε₀ * (Λ * c₀) :=
              mul_le_mul_of_nonneg_left hC₂D₀_le (by positivity)
          _ = (8100 * Λ * ε₀) * c₀ := by ring
          _ ≤ 1 * c₀ := mul_le_mul_of_nonneg_right hε₀_shell (le_of_lt hc₀)
          _ ≤ rF x := by rw [one_mul]; exact hcol_x.1
      have hshell_e_rew : shell_e x =
          η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
            ((if a = b then 1 else 0) - (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) *
              pderiv3 a (pderiv3 b F) x) := by
        dsimp only [shell_e]
        rw [hα_eq, hmax_eq]
        dsimp only [rF]
        ring
      rw [hshell_e_rew]
      have hsub_alg :
          η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
            ((if a = b then 1 else 0) - (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) *
              pderiv3 a (pderiv3 b F) x) -
          η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
            tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) =
          η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
            (((if a = b then 1 else 0) - (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
              tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x) := by
        simp_rw [sub_mul, sum_sub_distrib]
        ring
      have h1 : η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
          (((if a = b then 1 else 0) - (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) -
            tangentialProj3 g F x a b) * pderiv3 a (pderiv3 b F) x) ≤
          η x * rF x :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff_P) (hη_nonneg x)
      linarith
  have hshell_lb : 3 * Λ⁻¹ * D₀ ^ 2 ≤
      ∫ x : Vec3, η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) := by
    have hint_diff : (∫ x : Vec3, shell_e x - η x * rF x) ≤
        ∫ x : Vec3, η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
          tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) := by
      have hsub_int : Integrable (fun x : Vec3 => shell_e x - η x * rF x) :=
        hint_shell_e.sub hint_η_rF
      exact integral_mono hsub_int hint_shell_g hshell_pw_lb
    rw [integral_sub hint_shell_e hint_η_rF] at hint_diff
    change (∫ x : Vec3, shell_e x) = 2 * ∫ x : Vec3, η x * rF x at hmink
    have h1 : (∫ x : Vec3, η x * rF x) ≤
        ∫ x : Vec3, η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
          tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) := by linarith
    have h2 : 3 * Λ⁻¹ * D₀ ^ 2 ≤ ∫ x : Vec3, η x * rF x := by
      have hmul : 3 * (Λ⁻¹ * D₀ ^ 3) ≤ D₀ * ∫ x : Vec3, η x * rF x :=
        (mul_le_mul_of_nonneg_left hvol_lb (by norm_num)).trans harea
      have hrew : 3 * (Λ⁻¹ * D₀ ^ 3) = D₀ * (3 * Λ⁻¹ * D₀ ^ 2) := by ring
      rw [hrew] at hmul
      exact le_of_mul_le_mul_left hmul hD₀
    exact h2.trans h1
  have hshell_pw_ub : ∀ x : Vec3,
      η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) ≤
      - (η x * (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x)) := by
    intro x
    by_cases hη0 : η x = 0
    · simp [hη0]
    · obtain ⟨hx0, hxδ⟩ := hη_supp_shell (Function.mem_support.mpr hη0)
      have hFx_δ₀ : F x ≤ δ₀ := hxδ.trans hδ_le_δ₀
      have hxΩ : x ∈ Ω := hsub_Ω hFx_δ₀
      have hcol_x := hcollar x (by linarith) hFx_δ₀
      have hsq_lb : c₀ ^ 2 ≤ ∑ p : Fin 3, (pderiv3 p F x) ^ 2 := by
        have := pow_le_pow_left₀ (le_of_lt hc₀) hcol_x.1 2
        rwa [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _)] at this
      have hhnz : ∑ p : Fin 3, (pderiv3 p F x) ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hc₀) hsq_lb)
      obtain ⟨hn_eq, hs2_eq⟩ := hcollar_agree g x hFx_δ₀ (fun _ _ => trivial) hx0
      have hcontr := collar_flux_contraction_eq3 g k F x (α x) D₀ (hvac.riemannian x hxΩ) hhnz
      dsimp only at hcontr
      have h𝓕_match : ∀ p : Fin 3,
          (- (1 / 2 : ℝ) * (α x * harmonicVec3 g x p) +
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3,
              (α x * (∑ a_1 : Fin 3, ∑ b_1 : Fin 3,
                  (g x)⁻¹ a_1 b_1 *
                    (pderiv3 a_1 F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2)) *
                    (pderiv3 b_1 F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2)))⁻¹ *
                compensatedNormalForm3 (fun u v => (g x)⁻¹ u v)
                  (fun a_1 => pderiv3 a_1 F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2))
                  (curlBasisTensor3
                    (fun a_1 => pderiv3 a_1 F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2))
                    a b m)) *
              curlGrad3 m (fun y => (g y - euclidMetric3 y) a b) x p) +
            (∑ i : Fin 3,
              (- D₀ * (Real.sqrt (∑ a_1 : Fin 3, ∑ b_1 : Fin 3,
                  (g x)⁻¹ a_1 b_1 *
                    (pderiv3 a_1 F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2)) *
                    (pderiv3 b_1 F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2))))⁻¹ *
                ∑ e : Fin 3, (g x)⁻¹ i e *
                  (pderiv3 e F x / Real.sqrt (∑ q : Fin 3, (pderiv3 q F x) ^ 2))) *
              momentumFlux3 g k x i p)) = 𝓕 p x := by
        intro p
        have hfun_n :
            (fun a_1 : Fin 3 => pderiv3 a_1 S.definingFn x /
              Real.sqrt (∑ q : Fin 3, (pderiv3 q S.definingFn x) ^ 2)) =
            regNormal3 S.definingFn δ₀ c₀ x := by
          ext a_1; exact (hn_eq a_1).symm
        dsimp only [𝓕, α, F]
        unfold vacuumFlux3 vacuumFlux1_3 vacuumFlux2_3 vacuumFlux3_3
          fluxCurlCoeff3 fluxMomCoeff3
        rw [← hs2_eq, hfun_n]
        simp_rw [← hn_eq]
      simp_rw [h𝓕_match] at hcontr
      have hψ_np := hψ_le_on_δ x hx0 hxδ
      have hterm_np :
          rF x * Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3,
            (g x)⁻¹ a b * (pderiv3 a F x / rF x) * (pderiv3 b F x / rF x)) *
            (α x * meanCurvature3 g F x + D₀ * surfaceTrace3 g k F x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hψ_np
      dsimp only [rF, α, F] at hcontr hterm_np
      have hle_inner :
          α x * (∑ a : Fin 3, ∑ b : Fin 3,
            tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x) ≤
          - (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x) := by
        dsimp only [α, F]
        linarith
      have hmul_η := mul_le_mul_of_nonneg_left hle_inner (hη_nonneg x)
      linarith
  have hint_η_𝓕 : Integrable (fun x : Vec3 => η x * (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x)) :=
    integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
      (Function.support_mul_subset_left _ _ |>.trans hη_supp_K)
      (hη_cont.continuousOn.mul (continuousOn_finsetSum _ fun p _ =>
        (h𝓕_c1 p).continuousOn.mul (hdF_cont p).continuousOn))
  have hint_θ_div : Integrable (fun x : Vec3 => θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x)) :=
    integrable_of_continuousOn_open_of_support_subset_compact hU₀_open hK_δ_cpt hK_δ_U₀
      (Function.support_mul_subset_left _ _ |>.trans hθ_supp_K)
      (hθ_cont.continuousOn.mul
        ((continuousOn_finsetSum _ fun p _ => (h𝓕_c1 p).pderiv3_continuousOn).neg))
  have hshell_to_bulk :
      (∫ x : Vec3, η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x)) ≤
      ∫ x : Vec3, θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x) := by
    have h1 : (∫ x : Vec3, η x * (α x * ∑ a : Fin 3, ∑ b : Fin 3,
        tangentialProj3 g F x a b * pderiv3 a (pderiv3 b F) x)) ≤
        ∫ x : Vec3, - (η x * (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x)) := by
      have hneg_int : Integrable (fun x : Vec3 => - (η x * (∑ p : Fin 3, 𝓕 p x * pderiv3 p F x))) :=
        hint_η_𝓕.neg
      exact integral_mono hint_shell_g hneg_int hshell_pw_ub
    rw [integral_neg, hibp_𝓕] at h1
    have hneg_r : - ∫ x : Vec3, θ x * (∑ p : Fin 3, pderiv3 p (𝓕 p) x) =
        ∫ x : Vec3, θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x) := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    linarith
  let G_fn : Vec3 → ℝ := fun x => Real.sqrt (gradFrobNormSq3 g x)
  let K_fn : Vec3 → ℝ := fun x => Real.sqrt (frobNormSq3 (k x))
  let τ : ℝ := ε₀ / D₀
  have hτ_pos : 0 < τ := div_pos hε₀_pos hD₀
  let A₁ : ℝ := 15000000000 * (Λ ^ 3 / (3 * τ ^ 2) + (2 * D₀) / (3 * τ))
  let A₂ : ℝ := 15000000000 * ((4 * Λ ^ 3 * τ) / 3 + (2 * D₀ * τ ^ 2) / 3)
  have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  let indG : Vec3 → ℝ := Ω.indicator (fun x => (G_fn x) ^ 3)
  let indK : Vec3 → ℝ := Ω.indicator (fun x => (K_fn x) ^ 3)
  let indB : Vec3 → ℝ := (Metric.closedBall x₀ D₀).indicator (fun _ => (1 : ℝ))
  have hindG_int : Integrable indG := (integrable_indicator_iff hΩ.measurableSet).mpr hG_int
  have hindK_int : Integrable indK := (integrable_indicator_iff hΩ.measurableSet).mpr hK_int
  have hindB_int : Integrable indB :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hdom_int : Integrable (fun x : Vec3 => A₁ * indG x + A₁ * indK x + A₂ * indB x) :=
    ((hindG_int.const_mul A₁).add (hindK_int.const_mul A₁)).add (hindB_int.const_mul A₂)
  have hpw_dom : ∀ x : Vec3,
      θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x) ≤
        A₁ * indG x + A₁ * indK x + A₂ * indB x := by
    intro x
    by_cases hθ0 : θ x = 0
    · rw [hθ0, zero_mul]
      have hg0 : 0 ≤ indG x := Set.indicator_nonneg (fun y _ => pow_nonneg (Real.sqrt_nonneg _) 3) x
      have hk0 : 0 ≤ indK x := Set.indicator_nonneg (fun y _ => pow_nonneg (Real.sqrt_nonneg _) 3) x
      have hb0 : 0 ≤ indB x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
      positivity
    · have hxK : x ∈ K_δ := hθ_supp_K (Function.mem_support.mpr hθ0)
      have hxU₀ : x ∈ U₀ := hK_δ_U₀ hxK
      have hxΩ : x ∈ Ω := hU₀_Ω hxU₀
      have hxB : x ∈ Metric.closedBall x₀ D₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hbound_D₀ x (le_trans hxK hδ_le_δ₀)
      obtain ⟨hθ_nn, hθ_le1⟩ := quinticStep1_bounds (F x / δ)
      change 0 ≤ θ x at hθ_nn
      change θ x ≤ 1 at hθ_le1
      have h1 : θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x) ≤
          |∑ p : Fin 3, pderiv3 p (𝓕 p) x| := by
        calc
          θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x)
              ≤ θ x * |∑ p : Fin 3, pderiv3 p (𝓕 p) x| :=
                mul_le_mul_of_nonneg_left (neg_le_abs _) hθ_nn
          _ ≤ 1 * |∑ p : Fin 3, pderiv3 p (𝓕 p) x| :=
              mul_le_mul_of_nonneg_right hθ_le1 (abs_nonneg _)
          _ = |∑ p : Fin 3, pderiv3 p (𝓕 p) x| := one_mul _
      have huG := u_le_cube_add3 (Real.sqrt_nonneg (gradFrobNormSq3 g x)) hτ_pos
      have huK := u_le_cube_add3 (Real.sqrt_nonneg (frobNormSq3 (k x))) hτ_pos
      have hsqG := sq_le_cube_add3 (Real.sqrt_nonneg (gradFrobNormSq3 g x)) hτ_pos
      have hsqK := sq_le_cube_add3 (Real.sqrt_nonneg (frobNormSq3 (k x))) hτ_pos
      dsimp only [indG, indK, indB]
      rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxB]
      have hdb := hdiv_bound x hxU₀
      have halg :
          15000000000 * Λ ^ 3 *
              (((G_fn x) ^ 3 / (3 * τ ^ 2) + 2 * τ / 3) +
               ((K_fn x) ^ 3 / (3 * τ ^ 2) + 2 * τ / 3)) +
            15000000000 * D₀ *
              (((2 * (G_fn x) ^ 3) / (3 * τ) + τ ^ 2 / 3) +
               ((2 * (K_fn x) ^ 3) / (3 * τ) + τ ^ 2 / 3)) =
          A₁ * (G_fn x) ^ 3 + A₁ * (K_fn x) ^ 3 + A₂ * 1 := by
        dsimp only [A₁, A₂]
        ring
      have hstep :
          15000000000 * Λ ^ 3 * (G_fn x + K_fn x) +
            15000000000 * D₀ * ((G_fn x) ^ 2 + (K_fn x) ^ 2) ≤
          15000000000 * Λ ^ 3 *
              (((G_fn x) ^ 3 / (3 * τ ^ 2) + 2 * τ / 3) +
               ((K_fn x) ^ 3 / (3 * τ ^ 2) + 2 * τ / 3)) +
            15000000000 * D₀ *
              (((2 * (G_fn x) ^ 3) / (3 * τ) + τ ^ 2 / 3) +
               ((2 * (K_fn x) ^ 3) / (3 * τ) + τ ^ 2 / 3)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add huG huK) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add hsqG hsqK) (by positivity))
      exact (h1.trans hdb).trans (halg ▸ hstep)
  have hvol_cB : (volume (Metric.closedBall x₀ D₀)).toReal ≤ 8 * B₁ * D₀ ^ 3 := by
    have hsub : Metric.closedBall x₀ D₀ ⊆ Metric.ball x₀ (2 * D₀) := fun y hy => by
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      linarith
    have hto := ENNReal.toReal_mono
      (measure_ball_lt_top (μ := (volume : Measure Vec3)) (x := x₀) (r := 2 * D₀)).ne
      (measure_mono hsub)
    have hfinrank : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
    have hball : (volume (Metric.ball x₀ (2 * D₀))).toReal = 8 * B₁ * D₀ ^ 3 := by
      dsimp only [B₁]
      rw [Measure.addHaar_ball volume x₀ (by positivity), hfinrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      ring
    rwa [hball] at hto
  have hbulk_ub :
      (∫ x : Vec3, θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x)) ≤ Λ⁻¹ * D₀ ^ 2 := by
    have hmono := integral_mono hint_θ_div hdom_int hpw_dom
    have hdom_eq : (∫ x : Vec3, A₁ * indG x + A₁ * indK x + A₂ * indB x) =
        A₁ * (∫ x : Vec3, indG x) + A₁ * (∫ x : Vec3, indK x) + A₂ * (∫ x : Vec3, indB x) := by
      have h1_int : Integrable (fun x : Vec3 => A₁ * indG x) := hindG_int.const_mul A₁
      have h2_int : Integrable (fun x : Vec3 => A₁ * indK x) := hindK_int.const_mul A₁
      have h3_int : Integrable (fun x : Vec3 => A₂ * indB x) := hindB_int.const_mul A₂
      have h12_int : Integrable (fun x : Vec3 => A₁ * indG x + A₁ * indK x) := h1_int.add h2_int
      rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hdom_eq] at hmono
    have hiG : (∫ x : Vec3, indG x) = ∫ x in Ω, (G_fn x) ^ 3 :=
      integral_indicator hΩ.measurableSet
    have hiK : (∫ x : Vec3, indK x) = ∫ x in Ω, (K_fn x) ^ 3 :=
      integral_indicator hΩ.measurableSet
    have hiB : (∫ x : Vec3, indB x) = (volume (Metric.closedBall x₀ D₀)).toReal := by
      dsimp only [indB]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hiG, hiK, hiB] at hmono
    have hsum_ub :
        A₁ * (∫ x in Ω, (G_fn x) ^ 3) + A₁ * (∫ x in Ω, (K_fn x) ^ 3) +
          A₂ * (volume (Metric.closedBall x₀ D₀)).toReal ≤
        A₁ * ε₀ ^ 3 + A₁ * ε₀ ^ 3 + A₂ * (8 * B₁ * D₀ ^ 3) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hG_le hA₁_nn)
        (mul_le_mul_of_nonneg_left hK_le hA₁_nn))
        (mul_le_mul_of_nonneg_left hvol_cB hA₂_nn)
    have hsimp_τ :
        A₁ * ε₀ ^ 3 + A₁ * ε₀ ^ 3 + A₂ * (8 * B₁ * D₀ ^ 3) =
          15000000000 * (((2 + 32 * B₁) / 3) * Λ ^ 3 * ε₀ +
            ((4 + 16 * B₁) / 3) * ε₀ ^ 2) * D₀ ^ 2 := by
      dsimp only [A₁, A₂, τ]
      field_simp [ne_of_gt hε₀_pos, ne_of_gt hD₀]
      ring
    have hε2_le : ε₀ ^ 2 ≤ Λ ^ 3 * ε₀ := by
      have h1 : ε₀ ^ 2 ≤ 1 * ε₀ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hε₀_1 (le_of_lt hε₀_pos)
      have h2 : 1 * ε₀ ≤ Λ ^ 3 * ε₀ := mul_le_mul_of_nonneg_right hΛ3 (le_of_lt hε₀_pos)
      exact h1.trans h2
    have hcoeff_le :
        15000000000 * (((2 + 32 * B₁) / 3) * Λ ^ 3 * ε₀ +
          ((4 + 16 * B₁) / 3) * ε₀ ^ 2) ≤
        45000000000 * (1 + 6 * B₁) * Λ ^ 3 * ε₀ := by
      have h1 : ((4 + 16 * B₁) / 3) * ε₀ ^ 2 ≤ ((4 + 16 * B₁) / 3) * (Λ ^ 3 * ε₀) :=
        mul_le_mul_of_nonneg_left hε2_le (by positivity)
      have hnn : 0 ≤ Λ ^ 3 * ε₀ := by positivity
      have hBnn : 0 ≤ B₁ * (Λ ^ 3 * ε₀) := by positivity
      linarith
    calc
      (∫ x : Vec3, θ x * (- ∑ p : Fin 3, pderiv3 p (𝓕 p) x))
          ≤ A₁ * ε₀ ^ 3 + A₁ * ε₀ ^ 3 + A₂ * (8 * B₁ * D₀ ^ 3) := hmono.trans hsum_ub
      _ = 15000000000 * (((2 + 32 * B₁) / 3) * Λ ^ 3 * ε₀ +
            ((4 + 16 * B₁) / 3) * ε₀ ^ 2) * D₀ ^ 2 := hsimp_τ
      _ ≤ (45000000000 * (1 + 6 * B₁) * Λ ^ 3 * ε₀) * D₀ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg D₀)
      _ ≤ Λ⁻¹ * D₀ ^ 2 := mul_le_mul_of_nonneg_right hε₀_bulk (sq_nonneg D₀)
  have hchain : 3 * Λ⁻¹ * D₀ ^ 2 ≤ Λ⁻¹ * D₀ ^ 2 :=
    (hshell_lb.trans hshell_to_bulk).trans hbulk_ub
  have hpos_rhs : 0 < Λ⁻¹ * D₀ ^ 2 := by positivity
  linarith

/-- Explicit positive fractional-Sobolev threshold `ε_H(Λ) > 0` for compact `C²` closed surfaces
satisfying `UniformC2DomainSurface3 S Set.univ Λ` under pointwise `L^∞` metric proximity. -/
def vacuumH32Threshold3 (Λ : ℝ) : ℝ :=
  vacuumW13Threshold3 Λ /
    (1 + 27 * (2 * Real.pi) * (1 + sobolevEndpointConst3))

theorem vacuumH32Threshold3_pos (Λ : ℝ) : 0 < vacuumH32Threshold3 Λ := by
  unfold vacuumH32Threshold3
  have h1 : 0 < vacuumW13Threshold3 Λ := vacuumW13Threshold3_pos Λ
  have h2 : 0 < sobolevEndpointConst3 := sobolevEndpointConst3_pos
  have h3 : 0 < Real.pi := Real.pi_pos
  positivity

/-- **Conditional 3D Einstein vacuum trapped-surface exclusion on `ℝ³` for
`∇g, k ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)` without `L²(ℝ³)` decay on `g - e`.**

For every dimensionless collar/shape bound `Λ ≥ 1` and every global `C² × C¹` solution `(g, k)`
of the 3D Einstein vacuum constraint equations on `ℝ³` with
`∂_m g_{ab} ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)` (`MemL2DotH12_3`) and
`k_{ab} ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)` (`MemL2DotH12_3`) satisfying
* pointwise `L^∞` metric proximity `∀ x ∈ ℝ³, frobNormSq3 (g x - euclidMetric3 x) ≤ ε_H(Λ)²`,
* `∀ m, ∑_{a,b} ‖∂_m g_{ab}‖_{Ḣ^{1/2}(ℝ³)}² ≤ (2π · ε_H(Λ))²`, and
* `∑_{a,b} ‖k_{ab}‖_{Ḣ^{1/2}(ℝ³)}² ≤ ε_H(Λ)²`
with `ε_H(Λ) = vacuumH32Threshold3 Λ > 0` (imposing no `L²(ℝ³)` membership on `g - e` itself, so
`O(|x|⁻¹)` asymptotically flat metrics are permitted), no compact `C²` closed `2`-surface `S`
satisfying `UniformC2DomainSurface3 S Set.univ Λ` can be a trapped surface in `(ℝ³, g, k)`. -/
theorem no_trapped_surface_vacuum_gradL2DotH12_l2DotH12 {Λ : ℝ} {g k : Sym2Field3}
    {S : ClosedSurface3}
    (hg_c2 : ∀ a b : Fin 3, ContDiff ℝ 2 (fun x => g x a b))
    (hk_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => k x a b))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hS : UniformC2DomainSurface3 S Set.univ Λ)
    (hdg_H12 : ∀ m a b : Fin 3, MemL2DotH12_3 (pderiv3 m (fun x => g x a b)))
    (hk_H12 : ∀ a b : Fin 3, MemL2DotH12_3 (fun x => k x a b))
    (hlinf : ∀ x : Vec3, frobNormSq3 (g x - euclidMetric3 x) ≤ (vacuumH32Threshold3 Λ) ^ 2)
    (hdg_small : ∀ m : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (pderiv3 m (fun x => g x a b))) ≤
        (2 * Real.pi * vacuumH32Threshold3 Λ) ^ 2)
    (hk_small : (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (fun x => k x a b)) ≤
        (vacuumH32Threshold3 Λ) ^ 2) :
    ¬ IsTrappedSurface3 g k S Set.univ := by
  let ε_H : ℝ := vacuumH32Threshold3 Λ
  let ε_W : ℝ := vacuumW13Threshold3 Λ
  have hεH_pos : 0 < ε_H := vacuumH32Threshold3_pos Λ
  have hεW_pos : 0 < ε_W := vacuumW13Threshold3_pos Λ
  have hC_pos : 0 < sobolevEndpointConst3 := sobolevEndpointConst3_pos
  have hpi_ge2 : 2 ≤ Real.pi := Real.two_le_pi
  let den : ℝ := 1 + 27 * (2 * Real.pi) * (1 + sobolevEndpointConst3)
  have hden_ge1 : 1 ≤ den := by
    dsimp only [den]
    have : 0 ≤ 27 * (2 * Real.pi) * (1 + sobolevEndpointConst3) := by positivity
    linarith
  have hden_pos : 0 < den := lt_of_lt_of_le zero_lt_one hden_ge1
  have hεH_le_εW : ε_H ≤ ε_W :=
    div_le_self (le_of_lt hεW_pos) hden_ge1
  have hmult_le :
      19683 * (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3 ≤ ε_W ^ 3 := by
    have hεW_eq : ε_W = den * ε_H := by
      dsimp only [ε_H, vacuumH32Threshold3, den, ε_W]
      field_simp [ne_of_gt hden_pos]
    rw [hεW_eq, mul_pow den ε_H]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hεH_pos) 3)
    have h1 : 27 * (2 * Real.pi) * (1 + sobolevEndpointConst3) ≤ den := by
      dsimp only [den]; linarith
    have hnn_lhs : 0 ≤ 27 * (2 * Real.pi) * (1 + sobolevEndpointConst3) := by positivity
    have hcube1 : (27 * (2 * Real.pi) * (1 + sobolevEndpointConst3)) ^ 3 ≤ den ^ 3 :=
      pow_le_pow_left₀ hnn_lhs h1 3
    have hcube2 : sobolevEndpointConst3 ≤ (1 + sobolevEndpointConst3) ^ 3 := by
      have hexp : (1 + sobolevEndpointConst3) ^ 3 - sobolevEndpointConst3 =
          1 + 2 * sobolevEndpointConst3 + 3 * sobolevEndpointConst3 ^ 2 +
            sobolevEndpointConst3 ^ 3 := by ring
      have hnn : 0 ≤ 1 + 2 * sobolevEndpointConst3 + 3 * sobolevEndpointConst3 ^ 2 +
          sobolevEndpointConst3 ^ 3 := by positivity
      linarith
    calc
      19683 * (2 * Real.pi) ^ 3 * sobolevEndpointConst3
          ≤ 19683 * (2 * Real.pi) ^ 3 * (1 + sobolevEndpointConst3) ^ 3 :=
            mul_le_mul_of_nonneg_left hcube2 (by positivity)
      _ = (27 * (2 * Real.pi) * (1 + sobolevEndpointConst3)) ^ 3 := by ring
      _ ≤ den ^ 3 := hcube1
  -- Gradient `L³(ℝ³)` bound for `g`:
  have hdg_L3 : ∀ m a b : Fin 3,
      Integrable (fun x : Vec3 => |pderiv3 m (fun y => g y a b) x| ^ 3) ∧
      (∫ x : Vec3, |pderiv3 m (fun y => g y a b) x| ^ 3) ≤
        (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3 := by
    intro m a b
    obtain ⟨hmem, hint_le⟩ := endpoint_sobolev_l2DotH12_to_L3 (hdg_H12 m a b)
    have hint : Integrable
        (fun x : Vec3 => |pderiv3 m (fun y => g y a b) x| ^ 3) := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num)
    refine ⟨hint, hint_le.trans ?_⟩
    have hsq_le :
        dotH12SeminormSq3 (pderiv3 m (fun y => g y a b)) ≤ (2 * Real.pi * ε_H) ^ 2 := by
      have h1 : dotH12SeminormSq3 (pderiv3 m (fun y => g y a b)) ≤
          ∑ q : Fin 3, dotH12SeminormSq3 (pderiv3 m (fun y => g y a q)) :=
        single_le_sum (f := fun q => dotH12SeminormSq3 (pderiv3 m (fun y => g y a q)))
          (fun q _ => by
            unfold dotH12SeminormSq3
            exact integral_nonneg fun ξ => by positivity) (mem_univ b)
      have h2 : (∑ q : Fin 3, dotH12SeminormSq3 (pderiv3 m (fun y => g y a q))) ≤
          ∑ p : Fin 3, ∑ q : Fin 3, dotH12SeminormSq3 (pderiv3 m (fun y => g y p q)) :=
        single_le_sum
          (f := fun p => ∑ q : Fin 3, dotH12SeminormSq3 (pderiv3 m (fun y => g y p q)))
          (fun p _ => sum_nonneg fun q _ => by
            unfold dotH12SeminormSq3
            exact integral_nonneg fun ξ => by positivity) (mem_univ a)
      exact (h1.trans h2).trans (hdg_small m)
    have hsemi : dotH12Seminorm3 (pderiv3 m (fun y => g y a b)) ≤ 2 * Real.pi * ε_H := by
      unfold dotH12Seminorm3
      calc
        Real.sqrt (dotH12SeminormSq3 (pderiv3 m (fun y => g y a b)))
            ≤ Real.sqrt ((2 * Real.pi * ε_H) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 2 * Real.pi * ε_H := Real.sqrt_sq (by positivity)
    calc
      sobolevEndpointConst3 * (dotH12Seminorm3 (pderiv3 m (fun y => g y a b))) ^ 3
          ≤ sobolevEndpointConst3 * (2 * Real.pi * ε_H) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsemi 3) (by positivity)
      _ = (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3 := by ring
  have hG_pw : ∀ x : Vec3,
      (Real.sqrt (gradFrobNormSq3 g x)) ^ 3 ≤
        729 * ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          |pderiv3 m (fun y => g y a b) x| ^ 3 := by
    intro x
    have hcb := sum_abs_cube_bound3 (univ : Finset (Fin 3 × Fin 3 × Fin 3))
      (fun t => pderiv3 t.1 (fun y => g y t.2.1 t.2.2) x)
    have hcard : ((univ : Finset (Fin 3 × Fin 3 × Fin 3)).card : ℝ) ^ 2 = 729 := by
      norm_num
    have hsum_sq : (∑ t ∈ (univ : Finset (Fin 3 × Fin 3 × Fin 3)),
        (pderiv3 t.1 (fun y => g y t.2.1 t.2.2) x) ^ 2) = gradFrobNormSq3 g x := by
      unfold gradFrobNormSq3
      simp_rw [← Fintype.sum_prod_type']
    have hsum_cb : (∑ t ∈ (univ : Finset (Fin 3 × Fin 3 × Fin 3)),
        |pderiv3 t.1 (fun y => g y t.2.1 t.2.2) x| ^ 3) =
        ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          |pderiv3 m (fun y => g y a b) x| ^ 3 := by
      simp_rw [← Fintype.sum_prod_type']
    rwa [hcard, hsum_sq, hsum_cb] at hcb
  have hG_dom_int : Integrable (fun x : Vec3 =>
      729 * ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        |pderiv3 m (fun y => g y a b) x| ^ 3) :=
    (integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hdg_L3 m a b).1).const_mul 729
  have hG_cont : Continuous (fun x : Vec3 => (Real.sqrt (gradFrobNormSq3 g x)) ^ 3) := by
    have hpd_cont : ∀ m a b : Fin 3, Continuous (pderiv3 m (fun y => g y a b)) := fun m a b => by
      have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 m)).contDiff.comp
        ((hg_c2 a b).fderiv_right (m := 1) h12)).continuous
    unfold gradFrobNormSq3
    exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun m _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (hpd_cont m a b).pow 2)).pow 3
  have hG_int_glob : Integrable (fun x : Vec3 => (Real.sqrt (gradFrobNormSq3 g x)) ^ 3) := by
    refine hG_dom_int.mono hG_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hG_pw x
  have hG_le_W : (∫ x in Set.univ, (Real.sqrt (gradFrobNormSq3 g x)) ^ 3) ≤ ε_W ^ 3 := by
    rw [setIntegral_univ]
    have h1 := integral_mono hG_int_glob hG_dom_int hG_pw
    rw [integral_const_mul,
      integral_finsetSum univ (fun m _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => (hdg_L3 m a b).1)] at h1
    have hsum27 :
        (∑ m : Fin 3, ∫ x : Vec3, ∑ a : Fin 3, ∑ b : Fin 3,
          |pderiv3 m (fun y => g y a b) x| ^ 3) ≤
        27 * ((2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3) := by
      calc
        (∑ m : Fin 3, ∫ x : Vec3, ∑ a : Fin 3, ∑ b : Fin 3,
            |pderiv3 m (fun y => g y a b) x| ^ 3)
            = ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                ∫ x : Vec3, |pderiv3 m (fun y => g y a b) x| ^ 3 := by
              refine sum_congr rfl fun m _ => ?_
              rw [integral_finsetSum univ (fun a _ =>
                integrable_finsetSum _ fun b _ => (hdg_L3 m a b).1)]
              exact sum_congr rfl fun a _ =>
                integral_finsetSum univ (fun b _ => (hdg_L3 m a b).1)
        _ ≤ ∑ _m : Fin 3, ∑ _a : Fin 3, ∑ _b : Fin 3,
              ((2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3) :=
              sum_le_sum fun m _ => sum_le_sum fun a _ => sum_le_sum fun b _ => (hdg_L3 m a b).2
        _ = 27 * ((2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3) := by simp; ring
    calc
      (∫ x : Vec3, (Real.sqrt (gradFrobNormSq3 g x)) ^ 3)
          ≤ 729 * (27 * ((2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum27 (by norm_num))
      _ = 19683 * (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3 := by ring
      _ ≤ ε_W ^ 3 := hmult_le
  -- `L³(ℝ³)` bound for `k`:
  have hk_L3 : ∀ a b : Fin 3,
      Integrable (fun x : Vec3 => |k x a b| ^ 3) ∧
      (∫ x : Vec3, |k x a b| ^ 3) ≤ sobolevEndpointConst3 * ε_H ^ 3 := by
    intro a b
    obtain ⟨hmem, hint_le⟩ := endpoint_sobolev_l2DotH12_to_L3 (hk_H12 a b)
    have hint : Integrable (fun x : Vec3 => |k x a b| ^ 3) := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num)
    refine ⟨hint, hint_le.trans ?_⟩
    have hsq_le : dotH12SeminormSq3 (fun x => k x a b) ≤ ε_H ^ 2 := by
      have h1 : dotH12SeminormSq3 (fun x => k x a b) ≤
          ∑ q : Fin 3, dotH12SeminormSq3 (fun x => k x a q) :=
        single_le_sum (f := fun q => dotH12SeminormSq3 (fun x => k x a q))
          (fun q _ => by
            unfold dotH12SeminormSq3
            exact integral_nonneg fun ξ => by positivity) (mem_univ b)
      have h2 : (∑ q : Fin 3, dotH12SeminormSq3 (fun x => k x a q)) ≤
          ∑ p : Fin 3, ∑ q : Fin 3, dotH12SeminormSq3 (fun x => k x p q) :=
        single_le_sum
          (f := fun p => ∑ q : Fin 3, dotH12SeminormSq3 (fun x => k x p q))
          (fun p _ => sum_nonneg fun q _ => by
            unfold dotH12SeminormSq3
            exact integral_nonneg fun ξ => by positivity) (mem_univ a)
      exact (h1.trans h2).trans hk_small
    have hsemi : dotH12Seminorm3 (fun x => k x a b) ≤ ε_H := by
      unfold dotH12Seminorm3
      calc
        Real.sqrt (dotH12SeminormSq3 (fun x => k x a b))
            ≤ Real.sqrt (ε_H ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = ε_H := Real.sqrt_sq (le_of_lt hεH_pos)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsemi 3) (by positivity)
  have hK_pw : ∀ x : Vec3,
      (Real.sqrt (frobNormSq3 (k x))) ^ 3 ≤
        81 * ∑ a : Fin 3, ∑ b : Fin 3, |k x a b| ^ 3 := by
    intro x
    have hcb := sum_abs_cube_bound3 (univ : Finset (Fin 3 × Fin 3))
      (fun t => k x t.1 t.2)
    have hcard : ((univ : Finset (Fin 3 × Fin 3)).card : ℝ) ^ 2 = 81 := by norm_num
    have hsum_sq : (∑ t ∈ (univ : Finset (Fin 3 × Fin 3)), (k x t.1 t.2) ^ 2) =
        frobNormSq3 (k x) := by
      unfold frobNormSq3
      rw [← Fintype.sum_prod_type']
    have hsum_cb : (∑ t ∈ (univ : Finset (Fin 3 × Fin 3)), |k x t.1 t.2| ^ 3) =
        ∑ a : Fin 3, ∑ b : Fin 3, |k x a b| ^ 3 := by
      rw [← Fintype.sum_prod_type']
    rwa [hcard, hsum_sq, hsum_cb] at hcb
  have hK_dom_int : Integrable (fun x : Vec3 =>
      81 * ∑ a : Fin 3, ∑ b : Fin 3, |k x a b| ^ 3) :=
    (integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hk_L3 a b).1).const_mul 81
  have hK_cont : Continuous (fun x : Vec3 => (Real.sqrt (frobNormSq3 (k x))) ^ 3) := by
    unfold frobNormSq3
    exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => ((hk_c1 a b).continuous).pow 2)).pow 3
  have hK_int_glob : Integrable (fun x : Vec3 => (Real.sqrt (frobNormSq3 (k x))) ^ 3) := by
    refine hK_dom_int.mono hK_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hK_pw x
  have hK_le_W : (∫ x in Set.univ, (Real.sqrt (frobNormSq3 (k x))) ^ 3) ≤ ε_W ^ 3 := by
    rw [setIntegral_univ]
    have h1 := integral_mono hK_int_glob hK_dom_int hK_pw
    rw [integral_const_mul,
      integral_finsetSum univ (fun a _ => integrable_finsetSum _ fun b _ => (hk_L3 a b).1)] at h1
    have hsum9 :
        (∑ a : Fin 3, ∫ x : Vec3, ∑ b : Fin 3, |k x a b| ^ 3) ≤
        9 * (sobolevEndpointConst3 * ε_H ^ 3) := by
      calc
        (∑ a : Fin 3, ∫ x : Vec3, ∑ b : Fin 3, |k x a b| ^ 3)
            = ∑ a : Fin 3, ∑ b : Fin 3, ∫ x : Vec3, |k x a b| ^ 3 :=
              sum_congr rfl fun a _ =>
                integral_finsetSum univ (fun b _ => (hk_L3 a b).1)
        _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (sobolevEndpointConst3 * ε_H ^ 3) :=
              sum_le_sum fun a _ => sum_le_sum fun b _ => (hk_L3 a b).2
        _ = 9 * (sobolevEndpointConst3 * ε_H ^ 3) := by simp; ring
    have h2pi_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 3 := by
      have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith
      simpa using pow_le_pow_left₀ zero_le_one h1 3
    have h729_le : 729 * sobolevEndpointConst3 * ε_H ^ 3 ≤
        19683 * (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3 := by
      have hcoeff : (729 : ℝ) ≤ 19683 * (2 * Real.pi) ^ 3 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hC_pos)) (by positivity)
    calc
      (∫ x : Vec3, (Real.sqrt (frobNormSq3 (k x))) ^ 3)
          ≤ 81 * (9 * (sobolevEndpointConst3 * ε_H ^ 3)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum9 (by norm_num))
      _ = 729 * sobolevEndpointConst3 * ε_H ^ 3 := by ring
      _ ≤ 19683 * (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * ε_H ^ 3 := h729_le
      _ ≤ ε_W ^ 3 := hmult_le
  exact no_trapped_surface_vacuum_w13_l3 isOpen_univ
    (fun x _ a b => (hg_c2 a b).contDiffAt)
    (fun x _ a b => (hk_c1 a b).contDiffAt)
    hvac hS
    (fun x _ => (hlinf x).trans (pow_le_pow_left₀ (le_of_lt hεH_pos) hεH_le_εW 2))
    (integrableOn_univ.mpr hG_int_glob) hG_le_W
    (integrableOn_univ.mpr hK_int_glob) hK_le_W

/-- **Conditional 3D Einstein vacuum trapped-surface exclusion on `ℝ³` for `L²(ℝ³)` perturbations
with small homogeneous `Ḣ^{3/2}(ℝ³) × Ḣ^{1/2}(ℝ³)` seminorms.**

For every dimensionless collar/shape bound `Λ ≥ 1` and every global `C² × C¹` solution `(g, k)` of
the 3D Einstein vacuum constraint equations on `ℝ³` with
`(g - e)_{ab} ∈ L²(ℝ³) ∩ Ḣ^{3/2}(ℝ³)` (`MemL2DotH32_3`, with no bound imposed on `‖g - e‖_{L²}`)
and `k_{ab} ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)` (`MemL2DotH12_3`, with no bound imposed on `‖k‖_{L²}`)
satisfying
* pointwise `L^∞` metric proximity `∀ x ∈ ℝ³, frobNormSq3 (g x - euclidMetric3 x) ≤ ε_H(Λ)²`,
* `∑_{a,b} ‖(g - e)_{ab}‖_{Ḣ^{3/2}(ℝ³)}² ≤ ε_H(Λ)²`, and
* `∑_{a,b} ‖k_{ab}‖_{Ḣ^{1/2}(ℝ³)}² ≤ ε_H(Λ)²`,
no compact `C²` closed `2`-surface `S` satisfying `UniformC2DomainSurface3 S Set.univ Λ` can be
trapped in `(ℝ³, g, k)`. -/
theorem no_trapped_surface_vacuum_l2DotH32_l2DotH12 {Λ : ℝ} {g k : Sym2Field3}
    {S : ClosedSurface3}
    (hg_c2 : ∀ a b : Fin 3, ContDiff ℝ 2 (fun x => g x a b))
    (hk_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => k x a b))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hS : UniformC2DomainSurface3 S Set.univ Λ)
    (hg_l2DotH32 : ∀ a b : Fin 3, MemL2DotH32_3 (fun x => (g x - euclidMetric3 x) a b))
    (hk_l2DotH12 : ∀ a b : Fin 3, MemL2DotH12_3 (fun x => k x a b))
    (hlinf : ∀ x : Vec3, frobNormSq3 (g x - euclidMetric3 x) ≤ (vacuumH32Threshold3 Λ) ^ 2)
    (hg_small : (∑ a : Fin 3, ∑ b : Fin 3,
        dotH32SeminormSq3 (fun x => (g x - euclidMetric3 x) a b)) ≤
        (vacuumH32Threshold3 Λ) ^ 2)
    (hk_small : (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (fun x => k x a b)) ≤
        (vacuumH32Threshold3 Λ) ^ 2) :
    ¬ IsTrappedSurface3 g k S Set.univ := by
  have hpd_eq : ∀ (m a b : Fin 3),
      pderiv3 m (fun y => g y a b) = pderiv3 m (fun y => (g y - euclidMetric3 y) a b) := by
    intro m a b; ext x; symm
    change fderiv ℝ (fun y : Vec3 => g y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) x
        (basisVec3 m) = _
    rw [fderiv_sub_const]; rfl
  have hge_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => (g x - euclidMetric3 x) a b) :=
    fun a b => by
      change ContDiff ℝ 1 (fun x => g x a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)
      exact ((hg_c2 a b).of_le one_le_two).sub contDiff_const
  have hdg_H12 : ∀ m a b : Fin 3, MemL2DotH12_3 (pderiv3 m (fun x => g x a b)) := fun m a b => by
    rw [hpd_eq m a b]
    exact (memL2DotH12_pderiv3_of_memL2DotH32 m (hge_c1 a b) (hg_l2DotH32 a b)).1
  have hdg_small : ∀ m : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (pderiv3 m (fun x => g x a b))) ≤
        (2 * Real.pi * vacuumH32Threshold3 Λ) ^ 2 := fun m => by
    calc
      (∑ a : Fin 3, ∑ b : Fin 3, dotH12SeminormSq3 (pderiv3 m (fun x => g x a b)))
          ≤ ∑ a : Fin 3, ∑ b : Fin 3,
              (2 * Real.pi) ^ 2 * dotH32SeminormSq3 (fun x => (g x - euclidMetric3 x) a b) := by
            refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
            rw [hpd_eq m a b]
            exact (memL2DotH12_pderiv3_of_memL2DotH32 m (hge_c1 a b) (hg_l2DotH32 a b)).2
      _ = (2 * Real.pi) ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3,
            dotH32SeminormSq3 (fun x => (g x - euclidMetric3 x) a b) := by
          simp_rw [← mul_sum]
      _ ≤ (2 * Real.pi) ^ 2 * (vacuumH32Threshold3 Λ) ^ 2 :=
          mul_le_mul_of_nonneg_left hg_small (by positivity)
      _ = (2 * Real.pi * vacuumH32Threshold3 Λ) ^ 2 := by ring
  exact no_trapped_surface_vacuum_gradL2DotH12_l2DotH12 hg_c2 hk_c1 hvac hS
    hdg_H12 hk_l2DotH12 hlinf hdg_small hk_small

/-- **Conditional 3D Einstein vacuum trapped-surface exclusion in
`(L^∞(ℝ³) ∩ H^{3/2}(ℝ³)) × H^{1/2}(ℝ³)` without symmetry assumptions**
(conditional counterpart to the `H^{3/2} × H^{1/2}` vacuum question of Luk–Moschidis,
*Pure Appl. Math. Q.* **20** (2024), no. 4, `arXiv:2204.09855v3`, Section 1, p. 2, under
pointwise `L^∞` metric proximity and `UniformC2DomainSurface3 S Set.univ Λ`). -/
theorem no_trapped_surface_vacuum_h32_h12 {Λ : ℝ} {g k : Sym2Field3}
    {S : ClosedSurface3}
    (hg_c2 : ∀ a b : Fin 3, ContDiff ℝ 2 (fun x => g x a b))
    (hk_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => k x a b))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hS : UniformC2DomainSurface3 S Set.univ Λ)
    (hg_H32 : ∀ a b : Fin 3, MemH32_3 (fun x => (g x - euclidMetric3 x) a b))
    (hk_H12 : ∀ a b : Fin 3, MemH12_3 (fun x => k x a b))
    (hlinf : ∀ x : Vec3, frobNormSq3 (g x - euclidMetric3 x) ≤ (vacuumH32Threshold3 Λ) ^ 2)
    (hg_small : (∑ a : Fin 3, ∑ b : Fin 3,
        h32NormSq3 (fun x => (g x - euclidMetric3 x) a b)) ≤
        (vacuumH32Threshold3 Λ) ^ 2)
    (hk_small : (∑ a : Fin 3, ∑ b : Fin 3,
        h12NormSq3 (fun x => k x a b)) ≤
        (vacuumH32Threshold3 Λ) ^ 2) :
    ¬ IsTrappedSurface3 g k S Set.univ := by
  have hg_dot_le : ∀ a b : Fin 3,
      dotH32SeminormSq3 (fun x => (g x - euclidMetric3 x) a b) ≤
        h32NormSq3 (fun x => (g x - euclidMetric3 x) a b) := by
    intro a b
    have hle := dotH32Seminorm3_le_h32Norm3 (hg_H32 a b)
    unfold dotH32Seminorm3 h32Norm3 at hle
    have hnn1 : 0 ≤ dotH32SeminormSq3 (fun x => (g x - euclidMetric3 x) a b) := by
      unfold dotH32SeminormSq3; exact integral_nonneg fun ξ => by positivity
    have hnn2 : 0 ≤ h32NormSq3 (fun x => (g x - euclidMetric3 x) a b) := by
      unfold h32NormSq3; exact integral_nonneg fun ξ => by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq
  have hk_dot_le : ∀ a b : Fin 3,
      dotH12SeminormSq3 (fun x => k x a b) ≤ h12NormSq3 (fun x => k x a b) := by
    intro a b
    have hle := dotH12Seminorm3_le_h12Norm3 (hk_H12 a b)
    unfold dotH12Seminorm3 h12Norm3 at hle
    have hnn1 : 0 ≤ dotH12SeminormSq3 (fun x => k x a b) := by
      unfold dotH12SeminormSq3; exact integral_nonneg fun ξ => by positivity
    have hnn2 : 0 ≤ h12NormSq3 (fun x => k x a b) := by
      unfold h12NormSq3; exact integral_nonneg fun ξ => by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq
  exact no_trapped_surface_vacuum_l2DotH32_l2DotH12 hg_c2 hk_c1 hvac hS
    (fun a b => (hg_H32 a b).memL2DotH32_3)
    (fun a b => (hk_H12 a b).memL2DotH12_3)
    hlinf
    ((sum_le_sum fun a _ => sum_le_sum fun b _ => hg_dot_le a b).trans hg_small)
    ((sum_le_sum fun a _ => sum_le_sum fun b _ => hk_dot_le a b).trans hk_small)

/-- **All-centers, all-radii conditional trapped round `2`-sphere exclusion on `ℝ³` for
`∇g, k ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)`** (conditional on pointwise `L^∞` metric proximity, under a
single universal threshold independent of `x₀ ∈ ℝ³` and `R > 0`, and requiring no `L²(ℝ³)`
membership on `g - e`). -/
theorem no_trapped_roundSphere_vacuum_gradL2DotH12_l2DotH12 {g k : Sym2Field3}
    (hg_c2 : ∀ a b : Fin 3, ContDiff ℝ 2 (fun x => g x a b))
    (hk_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => k x a b))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hdg_H12 : ∀ m a b : Fin 3, MemL2DotH12_3 (pderiv3 m (fun x => g x a b)))
    (hk_H12 : ∀ a b : Fin 3, MemL2DotH12_3 (fun x => k x a b))
    (hlinf : ∀ x : Vec3,
      frobNormSq3 (g x - euclidMetric3 x) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (hdg_small : ∀ m : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (pderiv3 m (fun x => g x a b))) ≤
        (2 * Real.pi * vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (hk_small : (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (fun x => k x a b)) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (x₀ : Vec3) {R : ℝ} (hR : 0 < R) :
    ¬ IsTrappedSurface3 g k (roundSphere3 x₀ R hR) Set.univ :=
  no_trapped_surface_vacuum_gradL2DotH12_l2DotH12 hg_c2 hk_c1 hvac
    (uniformC2DomainSurface3_roundSphere3 x₀ hR)
    hdg_H12 hk_H12 hlinf hdg_small hk_small

/-- **All-centers, all-radii conditional trapped round `2`-sphere exclusion on `ℝ³` for `L²(ℝ³)`
data with small homogeneous `Ḣ^{3/2}(ℝ³) × Ḣ^{1/2}(ℝ³)` seminorms** (conditional on pointwise
`L^∞` metric proximity, under a single universal threshold independent of `x₀ ∈ ℝ³` and `R > 0`). -/
theorem no_trapped_roundSphere_vacuum_l2DotH32_l2DotH12 {g k : Sym2Field3}
    (hg_c2 : ∀ a b : Fin 3, ContDiff ℝ 2 (fun x => g x a b))
    (hk_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => k x a b))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hg_l2DotH32 : ∀ a b : Fin 3, MemL2DotH32_3 (fun x => (g x - euclidMetric3 x) a b))
    (hk_l2DotH12 : ∀ a b : Fin 3, MemL2DotH12_3 (fun x => k x a b))
    (hlinf : ∀ x : Vec3,
      frobNormSq3 (g x - euclidMetric3 x) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (hg_small : (∑ a : Fin 3, ∑ b : Fin 3,
        dotH32SeminormSq3 (fun x => (g x - euclidMetric3 x) a b)) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (hk_small : (∑ a : Fin 3, ∑ b : Fin 3,
        dotH12SeminormSq3 (fun x => k x a b)) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (x₀ : Vec3) {R : ℝ} (hR : 0 < R) :
    ¬ IsTrappedSurface3 g k (roundSphere3 x₀ R hR) Set.univ :=
  no_trapped_surface_vacuum_l2DotH32_l2DotH12 hg_c2 hk_c1 hvac
    (uniformC2DomainSurface3_roundSphere3 x₀ hR)
    hg_l2DotH32 hk_l2DotH12 hlinf hg_small hk_small

/-- **All-centers, all-radii conditional trapped round `2`-sphere exclusion in
`(L^∞(ℝ³) ∩ H^{3/2}(ℝ³)) × H^{1/2}(ℝ³)`** (conditional on pointwise `L^∞` metric proximity, under
a single universal threshold independent of center `x₀ ∈ ℝ³` and radius `R > 0`). -/
theorem no_trapped_roundSphere_vacuum_h32_h12 {g k : Sym2Field3}
    (hg_c2 : ∀ a b : Fin 3, ContDiff ℝ 2 (fun x => g x a b))
    (hk_c1 : ∀ a b : Fin 3, ContDiff ℝ 1 (fun x => k x a b))
    (hvac : SatisfiesVacuumConstraints3 g k Set.univ)
    (hg_H32 : ∀ a b : Fin 3, MemH32_3 (fun x => (g x - euclidMetric3 x) a b))
    (hk_H12 : ∀ a b : Fin 3, MemH12_3 (fun x => k x a b))
    (hlinf : ∀ x : Vec3,
      frobNormSq3 (g x - euclidMetric3 x) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (hg_small : (∑ a : Fin 3, ∑ b : Fin 3,
        h32NormSq3 (fun x => (g x - euclidMetric3 x) a b)) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (hk_small : (∑ a : Fin 3, ∑ b : Fin 3,
        h12NormSq3 (fun x => k x a b)) ≤
        (vacuumH32Threshold3 roundSphereShapeConst3) ^ 2)
    (x₀ : Vec3) {R : ℝ} (hR : 0 < R) :
    ¬ IsTrappedSurface3 g k (roundSphere3 x₀ R hR) Set.univ :=
  no_trapped_surface_vacuum_h32_h12 hg_c2 hk_c1 hvac
    (uniformC2DomainSurface3_roundSphere3 x₀ hR)
    hg_H32 hk_H12 hlinf hg_small hk_small

end TruthMines.VacuumTrappedSurfaces
