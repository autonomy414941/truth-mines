module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.RotatingDegenerateHawkingRigidity.Defs

/-!
# Pole-Free `S²` Section Calibration and Spherical-Chart Equivalence

Establishes full geometric consistency, pole-free regularity, and spherical-chart equivalence for
the intrinsic `S²` horizon section definitions in `Defs.lean`:

1. **`RotatingMeanDegenerateHorizonData4.horizon_subset_domain`, `section_mapsTo_domain`,
   `horizonChart4_zero_eq`, `horizonChartDv4_zero_eq`**:
   `Σ₀ = ι '' unitSphere2 ⊆ H ⊆ Ω`, so `ΦT 0 (ι q) = ι q ∈ H` and `∂_v Ψ_H(0, y, φ) = T(ι q)`
   hold unconditionally on `[-1, 1] × ℝ`.
2. **`sectionGramMat3_det_pos`**:
   for every `q ∈ unitSphere2` (including both poles `q = (0, 0, ±1)`), `sectionGramMat3 g ι q` is
   symmetric with strictly positive determinant `0 < (sectionGramMat3 g ι q).det` and strictly
   positive area density `0 < sectionAreaDensity3 g ι q`.
3. **`sectionGeneratorVec4_orthog_and_ne_zero`**:
   for every `q ∈ unitSphere2` (including both poles), `sectionShiftVec4 g T ι q ∈ T_{ι(q)} Σ₀`,
   `sectionGeneratorVec4 g T ι q` is `g`-orthogonal to `T_{ι(q)} Σ₀`, and
   `sectionGeneratorVec4 g T ι q ≠ 0` (so `‖n₀(q)‖² > 0` never vanishes on `unitSphere2`).
4. **`sectionMetricDet2_eq_sectionGramMat3_det` & `slicingGeneratorChart4_eq_sectionGeneratorVec4`**
   (*deliberate definition-calibration theorems*):
   retained as standalone specification-calibration results verifying that everywhere away from the
   two measure-zero poles (`y ∈ (-1, 1)`, `φ ∈ ℝ`), the classical `(y, φ)`-chart area determinant
   `sectionMetricDet2` and generator `slicingGeneratorChart4` agree identically with the pole-free
   definitions `(sectionGramMat3 g ι (sphereChart2 y φ)).det` and
   `sectionGeneratorVec4 g T ι (sphereChart2 y φ)`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### 1. Basic `ℝ³` inner-product, unit-sphere, and domain membership lemmas -/

lemma vec3_inner_eq_sum (x y : Vec3) :
    @inner ℝ Vec3 _ x y = ∑ i : Fin 3, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma unitSphere2_sq_sum {q : Vec3} (hq : q ∈ unitSphere2) :
    (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
  have hq1 : ‖q‖ = 1 := hq
  have h1 : ‖q‖ ^ 2 = 1 := by rw [hq1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1

lemma unitSphere2_inner_self {q : Vec3} (hq : q ∈ unitSphere2) :
    @inner ℝ Vec3 _ q q = 1 := by
  rw [real_inner_self_eq_norm_sq, show ‖q‖ = 1 from hq]
  norm_num

/-- `sphereChart2 y φ ∈ unitSphere2` for all `(y, φ) ∈ [-1, 1] × ℝ`. -/
theorem sphereChart2_mem_unitSphere2 {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereChart2 y φ ∈ unitSphere2 := by
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  change ‖sphereChart2 y φ‖ = 1
  have hsq : ‖sphereChart2 y φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, sphereChart2,
      mkVec3_zero, mkVec3_one, mkVec3_two]
    calc (Real.sqrt (1 - y ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - y ^ 2) * Real.sin φ) ^ 2 + y ^ 2
        = (Real.sqrt (1 - y ^ 2)) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + y ^ 2 := by ring
      _ = (1 - y ^ 2) * 1 + y ^ 2 := by
          rw [Real.sq_sqrt hy2, Real.cos_sq_add_sin_sq]
      _ = 1 := by ring
  nlinarith [norm_nonneg (sphereChart2 y φ), hsq]

/-- `sphereChart2` is globally continuous on `ℝ × ℝ`. -/
theorem continuous_sphereChart2 : Continuous (Function.uncurry sphereChart2) := by
  have hfn : Function.uncurry sphereChart2 = fun p : ℝ × ℝ =>
      (Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2) • basisVec3 0 +
      (Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2) • basisVec3 1 +
      p.1 • basisVec3 2 := by
    ext p i
    fin_cases i <;> simp [Function.uncurry, sphereChart2, mkVec3, basisVec3,
      EuclideanSpace.single]
  rw [hfn]
  fun_prop

theorem RotatingMeanDegenerateHorizonData4.horizon_subset_domain
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    H ⊆ Ω := by
  rw [hData.horizon_def]
  exact fun _ hx => hx.1

theorem RotatingMeanDegenerateHorizonData4.section_mapsTo_domain
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    MapsTo ι unitSphere2 Ω :=
  hData.section_mapsTo.mono_right hData.horizon_subset_domain

theorem RotatingMeanDegenerateHorizonData4.horizonChart4_zero_eq
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    horizonChart4 ΦT ι 0 y φ = ι (sphereChart2 y φ) ∧
      horizonChart4 ΦT ι 0 y φ ∈ H := by
  have hq := sphereChart2_mem_unitSphere2 hy φ
  have hH : ι (sphereChart2 y φ) ∈ H := hData.section_mapsTo hq
  have hΩ : ι (sphereChart2 y φ) ∈ Ω := hData.horizon_subset_domain hH
  have h0 : horizonChart4 ΦT ι 0 y φ = ι (sphereChart2 y φ) :=
    hData.flow_zero _ hΩ
  exact ⟨h0, h0.symm ▸ hH⟩

theorem RotatingMeanDegenerateHorizonData4.horizonChartDv4_zero_eq
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    horizonChartDv4 ΦT ι 0 y φ = T (ι (sphereChart2 y φ)) := by
  have hq := sphereChart2_mem_unitSphere2 hy φ
  have hΩ : ι (sphereChart2 y φ) ∈ Ω := hData.section_mapsTo_domain hq
  ext σ
  exact (hData.flow_generator (ι (sphereChart2 y φ)) hΩ σ).deriv

/-! ### 2. Pole-free positivity of `sectionGramMat3` and uniqueness of `sectionGeneratorVec4` -/

lemma inner_sphereTangentProj3_self {q : Vec3} (hq : q ∈ unitSphere2) (w : Vec3) :
    @inner ℝ Vec3 _ q (sphereTangentProj3 q w) = 0 := by
  unfold sphereTangentProj3
  rw [inner_sub_right, real_inner_smul_right, unitSphere2_inner_self hq, mul_one, sub_self]

lemma sphereTangentProj3_eq_self_of_orthog {q w : Vec3} (horth : @inner ℝ Vec3 _ q w = 0) :
    sphereTangentProj3 q w = w := by
  unfold sphereTangentProj3
  rw [horth, zero_smul, sub_zero]

lemma sphereTangentProj3_self {q : Vec3} (hq : q ∈ unitSphere2) :
    sphereTangentProj3 q q = 0 := by
  unfold sphereTangentProj3
  rw [unitSphere2_inner_self hq, one_smul, sub_self]

lemma sum_basisVec3_smul (w : Vec3) :
    ∑ i : Fin 3, w i • basisVec3 i = w := by
  ext j
  fin_cases j <;>
    simp [Fin.sum_univ_three, basisVec3, EuclideanSpace.single]

lemma sum_sphereTangentProj3_basis (q w : Vec3) :
    ∑ i : Fin 3, w i • sphereTangentProj3 q (basisVec3 i) = sphereTangentProj3 q w := by
  unfold sphereTangentProj3
  ext j
  simp only [vec3_inner_eq_sum, Fin.sum_univ_three]
  fin_cases j <;>
    simp [basisVec3, EuclideanSpace.single] <;>
    ring

lemma bilinForm4_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (hSymm : M.IsSymm) (u v : Vec4) :
    bilinForm4 M u v = bilinForm4 M v u := by
  have hM : ∀ μ ν : Fin 4, M μ ν = M ν μ := fun μ ν =>
    congr_fun (congr_fun hSymm ν) μ
  unfold bilinForm4
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [hM ν μ]
  ring

lemma bilinForm4_add_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ + u₂) v = bilinForm4 M u₁ v + bilinForm4 M u₂ v := by
  unfold bilinForm4
  simp only [Fin.sum_univ_four, PiLp.add_apply]
  ring

lemma bilinForm4_sub_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ - u₂) v = bilinForm4 M u₁ v - bilinForm4 M u₂ v := by
  unfold bilinForm4
  simp only [Fin.sum_univ_four, PiLp.sub_apply]
  ring

lemma bilinForm4_smul_left (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (u v : Vec4) :
    bilinForm4 M (c • u) v = c * bilinForm4 M u v := by
  unfold bilinForm4
  simp only [Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul]
  ring

lemma bilinForm4_add_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Vec4) :
    bilinForm4 M u (v₁ + v₂) = bilinForm4 M u v₁ + bilinForm4 M u v₂ := by
  unfold bilinForm4
  simp only [Fin.sum_univ_four, PiLp.add_apply]
  ring

lemma bilinForm4_smul_right (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (u v : Vec4) :
    bilinForm4 M u (c • v) = c * bilinForm4 M u v := by
  unfold bilinForm4
  simp only [Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul]
  ring

lemma bilinForm4_sum_left {ι' : Type*} (s : Finset ι') (M : Matrix (Fin 4) (Fin 4) ℝ)
    (f : ι' → Vec4) (v : Vec4) :
    bilinForm4 M (∑ i ∈ s, f i) v = ∑ i ∈ s, bilinForm4 M (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinForm4]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, bilinForm4_add_left, ih, Finset.sum_insert ha]

lemma bilinForm4_sum_right {ι' : Type*} (s : Finset ι') (M : Matrix (Fin 4) (Fin 4) ℝ)
    (u : Vec4) (f : ι' → Vec4) :
    bilinForm4 M u (∑ i ∈ s, f i) = ∑ i ∈ s, bilinForm4 M u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinForm4]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, bilinForm4_add_right, ih, Finset.sum_insert ha]

/-- Given any `ℝ³`-orthonormal frame `(q, u₁, u₂)` at `q ∈ unitSphere2`, `det(sectionGramMat3 g ι q)`
equals the 2D Riemannian Gram determinant `g(dι u₁, dι u₁) g(dι u₂, dι u₂) - g(dι u₁, dι u₂)²`. -/
theorem sectionGramMat3_det_eq_orthog_frame {g : Sym2Field4} {ι : Vec3 → Vec4}
    {q u₁ u₂ : Vec3} (hq : q ∈ unitSphere2)
    (hSymm : (g (ι q)).IsSymm)
    (hu₁ : @inner ℝ Vec3 _ u₁ u₁ = 1) (hu₂ : @inner ℝ Vec3 _ u₂ u₂ = 1)
    (hqu₁ : @inner ℝ Vec3 _ q u₁ = 0) (hqu₂ : @inner ℝ Vec3 _ q u₂ = 0)
    (hu₁₂ : @inner ℝ Vec3 _ u₁ u₂ = 0) :
    (sectionGramMat3 g ι q).det =
      quadForm4 (g (ι q)) (fderiv ℝ ι q u₁) * quadForm4 (g (ι q)) (fderiv ℝ ι q u₂) -
        (bilinForm4 (g (ι q)) (fderiv ℝ ι q u₁) (fderiv ℝ ι q u₂)) ^ 2 := by
  let f : Fin 3 → Vec3 := ![q, u₁, u₂]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i a => f a i
  have hqq : @inner ℝ Vec3 _ q q = 1 := unitSphere2_inner_self hq
  have hQtQ : Q.transpose * Q = 1 := by
    ext a b
    have hsum : ∑ i : Fin 3, f a i * f b i = @inner ℝ Vec3 _ (f a) (f b) :=
      (vec3_inner_eq_sum (f a) (f b)).symm
    change ∑ i : Fin 3, f a i * f b i = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
    rw [hsum]
    fin_cases a <;> fin_cases b <;> dsimp [f]
    · simpa using hqq
    · simpa using hqu₁
    · simpa using hqu₂
    · rw [real_inner_comm]; simpa using hqu₁
    · simpa using hu₁
    · simpa using hu₁₂
    · rw [real_inner_comm]; simpa using hqu₂
    · rw [real_inner_comm]; simpa using hu₁₂
    · simpa using hu₂
  have hdetQ2 : Q.det * Q.det = 1 := by
    have h1 := congr_arg Matrix.det hQtQ
    simpa [Matrix.det_mul, Matrix.det_transpose] using h1
  let L := fderiv ℝ ι q
  let E₁ := L u₁
  let E₂ := L u₂
  have hentry : ∀ a b : Fin 3,
      (Q.transpose * sectionGramMat3 g ι q * Q) a b =
        (@inner ℝ Vec3 _ q (f a)) * (@inner ℝ Vec3 _ q (f b)) +
          bilinForm4 (g (ι q)) (L (sphereTangentProj3 q (f a)))
            (L (sphereTangentProj3 q (f b))) := by
    intro a b
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, sectionGramMat3]
    have hq_dot : ∀ c : Fin 3, ∑ i : Fin 3, q i * f c i = @inner ℝ Vec3 _ q (f c) :=
      fun c => (vec3_inner_eq_sum q (f c)).symm
    have hL_sum : ∀ c : Fin 3,
        L (sphereTangentProj3 q (f c)) =
          ∑ i : Fin 3, f c i • L (sphereTangentProj3 q (basisVec3 i)) := by
      intro c
      rw [← sum_sphereTangentProj3_basis q (f c), map_sum]
      simp [map_smul]
    rw [hL_sum a, hL_sum b, bilinForm4_sum_left, ← hq_dot a, ← hq_dot b]
    simp_rw [bilinForm4_smul_left, bilinForm4_sum_right, bilinForm4_smul_right]
    simp only [Fin.sum_univ_three]
    ring
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, 0, 0;
       0, quadForm4 (g (ι q)) E₁, bilinForm4 (g (ι q)) E₁ E₂;
       0, bilinForm4 (g (ι q)) E₁ E₂, quadForm4 (g (ι q)) E₂]
  have hQGQ : Q.transpose * sectionGramMat3 g ι q * Q = B := by
    ext a b
    rw [hentry a b]
    have hp0 : L (sphereTangentProj3 q q) = 0 := by
      rw [sphereTangentProj3_self hq, map_zero]
    have hp1 : L (sphereTangentProj3 q u₁) = E₁ := by
      rw [sphereTangentProj3_eq_self_of_orthog hqu₁]
    have hp2 : L (sphereTangentProj3 q u₂) = E₂ := by
      rw [sphereTangentProj3_eq_self_of_orthog hqu₂]
    have hsym12 : bilinForm4 (g (ι q)) E₂ E₁ = bilinForm4 (g (ι q)) E₁ E₂ :=
      bilinForm4_symm hSymm E₂ E₁
    have h0L : ∀ v : Vec4, bilinForm4 (g (ι q)) 0 v = 0 := by
      intro v; simp [bilinForm4]
    have h0R : ∀ v : Vec4, bilinForm4 (g (ι q)) v 0 = 0 := by
      intro v; simp [bilinForm4]
    fin_cases a <;> fin_cases b
    · dsimp [f, B]; rw [hqq, hp0, h0L]; ring
    · dsimp [f, B]; rw [hqq, hqu₁, hp0, h0L]; ring
    · dsimp [f, B]; rw [hqq, hqu₂, hp0, h0L]; ring
    · dsimp [f, B]; rw [hqu₁, hqq, hp1, hp0, h0R]; ring
    · dsimp [f, B]; rw [hqu₁, hp1, quadForm4]; ring
    · dsimp [f, B]; rw [hqu₁, hqu₂, hp1, hp2]; ring
    · dsimp [f, B]; rw [hqu₂, hqq, hp2, hp0, h0R]; simp
    · dsimp [f, B]; rw [hqu₂, hqu₁, hp2, hp1, hsym12]; simp
    · dsimp [f, B]; rw [hqu₂, hp2, quadForm4]; simp
  have hdet_lhs : (Q.transpose * sectionGramMat3 g ι q * Q).det =
      (sectionGramMat3 g ι q).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    linear_combination (sectionGramMat3 g ι q).det * hdetQ2
  have hdet_B : B.det =
      quadForm4 (g (ι q)) E₁ * quadForm4 (g (ι q)) E₂ -
        (bilinForm4 (g (ι q)) E₁ E₂) ^ 2 := by
    simp [B, Matrix.det_fin_three]
    ring
  rw [← hdet_lhs, hQGQ, hdet_B]

/-- **Pole-free positivity of `det(sectionGramMat3 g ι q)` across all of `unitSphere2`**. -/
theorem sectionGramMat3_det_pos {g : Sym2Field4} {ι : Vec3 → Vec4} {q : Vec3}
    (hq : q ∈ unitSphere2) (hSymm : (g (ι q)).IsSymm)
    (hSpace : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι q)) (fderiv ℝ ι q u)) :
    0 < (sectionGramMat3 g ι q).det := by
  have hq_sq := unitSphere2_sq_sum hq
  -- Suffices to exhibit an orthonormal frame (q, u₁, u₂)
  suffices hframe : ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ u₁ u₁ = 1 ∧ @inner ℝ Vec3 _ u₂ u₂ = 1 ∧
      @inner ℝ Vec3 _ q u₁ = 0 ∧ @inner ℝ Vec3 _ q u₂ = 0 ∧
      @inner ℝ Vec3 _ u₁ u₂ = 0 by
    rcases hframe with ⟨u₁, u₂, hu₁, hu₂, hqu₁, hqu₂, hu₁₂⟩
    rw [sectionGramMat3_det_eq_orthog_frame hq hSymm hu₁ hu₂ hqu₁ hqu₂ hu₁₂]
    let L := fderiv ℝ ι q
    let E₁ := L u₁
    let E₂ := L u₂
    let g11 := quadForm4 (g (ι q)) E₁
    let g22 := quadForm4 (g (ι q)) E₂
    let g12 := bilinForm4 (g (ι q)) E₁ E₂
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hu₁; norm_num at hu₁
    have hg11_pos : 0 < g11 := hSpace u₁ hqu₁ hu₁_ne
    let w : Vec3 := g12 • u₁ - g11 • u₂
    have hqw : @inner ℝ Vec3 _ q w = 0 := by
      dsimp [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hqu₁, hqu₂]
      ring
    have hw_ne : w ≠ 0 := by
      intro h0
      have hdot : @inner ℝ Vec3 _ u₂ w = 0 := by rw [h0, inner_zero_right]
      have hu₂₁ : @inner ℝ Vec3 _ u₂ u₁ = 0 := by rw [real_inner_comm, hu₁₂]
      dsimp [w] at hdot
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hu₂₁, hu₂] at hdot
      linarith
    have hgw_pos : 0 < quadForm4 (g (ι q)) (L w) := hSpace w hqw hw_ne
    have hLw : L w = g12 • E₁ - g11 • E₂ := by
      dsimp [w, E₁, E₂]
      rw [map_sub, map_smul, map_smul]
    have hquad_w : quadForm4 (g (ι q)) (g12 • E₁ - g11 • E₂) =
        g11 * (g11 * g22 - g12 ^ 2) := by
      have hsym12 : bilinForm4 (g (ι q)) E₂ E₁ = g12 :=
        bilinForm4_symm hSymm E₂ E₁
      have hsubR : ∀ x y₁ y₂ : Vec4,
          bilinForm4 (g (ι q)) x (y₁ - y₂) =
            bilinForm4 (g (ι q)) x y₁ - bilinForm4 (g (ι q)) x y₂ := by
        intro x y₁ y₂
        rw [bilinForm4_symm hSymm, bilinForm4_sub_left,
            bilinForm4_symm hSymm y₁ x, bilinForm4_symm hSymm y₂ x]
      unfold quadForm4
      rw [bilinForm4_sub_left, hsubR, hsubR,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          hsym12]
      dsimp [g11, g22, g12, quadForm4]
      ring
    rw [hLw, hquad_w] at hgw_pos
    exact pos_of_mul_pos_right hgw_pos hg11_pos.le
  -- Construct (u₁, u₂) with pole/non-pole case split
  by_cases h01 : (q 0) ^ 2 + (q 1) ^ 2 = 0
  · have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [vec3_inner_eq_sum];
       simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two, hq0, hq1];
       norm_num)
  · have h01_pos : 0 < (q 0) ^ 2 + (q 1) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r := Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h01_pos
    have hr_sq : r ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt h01_pos.le
    refine ⟨mkVec3 (-q 2 * q 0 / r) (-q 2 * q 1 / r) r,
            mkVec3 (-q 1 / r) (q 0 / r) 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [hr_pos.ne']
      nlinarith [hr_sq, hq_sq]
    · rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [hr_pos.ne']
      nlinarith [hr_sq]
    · rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [hr_pos.ne']
      linear_combination q 2 * hr_sq
    · rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [hr_pos.ne']
      ring
    · rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [hr_pos.ne']
      ring

/-- **Pole-free `g`-orthogonality and non-vanishing of `sectionGeneratorVec4` across `unitSphere2`**. -/
theorem sectionGeneratorVec4_orthog_and_ne_zero
    {g : Sym2Field4} {T : VecField4} {ι : Vec3 → Vec4} {q : Vec3}
    (hq : q ∈ unitSphere2) (hSymm : (g (ι q)).IsSymm)
    (hSpace : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι q)) (fderiv ℝ ι q u))
    (hTrans : T (ι q) ∉ (fderiv ℝ ι q) '' {u : Vec3 | @inner ℝ Vec3 _ q u = 0}) :
    @inner ℝ Vec3 _ q (sectionShiftParam3 g T ι q) = 0 ∧
    (∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (ι q)) (sectionGeneratorVec4 g T ι q) (fderiv ℝ ι q u) = 0) ∧
    sectionGeneratorVec4 g T ι q ≠ 0 := by
  have hdet_pos : 0 < (sectionGramMat3 g ι q).det :=
    sectionGramMat3_det_pos hq hSymm hSpace
  have hunit : IsUnit (sectionGramMat3 g ι q).det :=
    isUnit_iff_ne_zero.mpr hdet_pos.ne'
  let G := sectionGramMat3 g ι q
  let L := fderiv ℝ ι q
  let b : Fin 3 → ℝ := fun j =>
    bilinForm4 (g (ι q)) (T (ι q)) (L (sphereTangentProj3 q (basisVec3 j)))
  let c : Fin 3 → ℝ := fun i => ∑ j : Fin 3, G⁻¹ i j * b j
  have hGc : ∀ k : Fin 3, ∑ i : Fin 3, G k i * c i = b k := by
    intro k
    have hmul : G * G⁻¹ = 1 := G.mul_nonsing_inv hunit
    calc ∑ i : Fin 3, G k i * (∑ j : Fin 3, G⁻¹ i j * b j)
        = ∑ j : Fin 3, (∑ i : Fin 3, G k i * G⁻¹ i j) * b j := by
            simp only [Fin.sum_univ_three]; ring
      _ = b k := by
            have hdelta : ∀ j : Fin 3, (∑ i : Fin 3, G k i * G⁻¹ i j) =
                if k = j then 1 else 0 := by
              intro j
              have h1 := congr_fun (congr_fun hmul k) j
              simpa [Matrix.mul_apply, Matrix.one_apply] using h1
            simp [hdelta]
  have hus_orth : @inner ℝ Vec3 _ q (sectionShiftParam3 g T ι q) = 0 := by
    unfold sectionShiftParam3
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [real_inner_smul_right, inner_sphereTangentProj3_self hq, mul_zero]
  -- Show ∑ i, q i * c i = 0 by contracting G * c = b with q
  have hqc_zero : ∑ i : Fin 3, q i * c i = 0 := by
    have hqb : ∑ k : Fin 3, q k * b k = 0 := by
      dsimp [b]
      simp_rw [← bilinForm4_smul_right]
      rw [← bilinForm4_sum_right]
      have hsumP : ∑ k : Fin 3, q k • L (sphereTangentProj3 q (basisVec3 k)) = 0 := by
        simp_rw [← map_smul]
        rw [← map_sum, sum_sphereTangentProj3_basis q q, sphereTangentProj3_self hq, map_zero]
      rw [hsumP]
      simp [bilinForm4]
    have hqGc : ∑ k : Fin 3, q k * (∑ i : Fin 3, G k i * c i) = ∑ i : Fin 3, q i * c i := by
      dsimp [G, sectionGramMat3]
      have hqq : ∑ k : Fin 3, (q k) ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using unitSphere2_sq_sum hq
      have hsumP : ∀ i : Fin 3,
          ∑ k : Fin 3, q k *
            bilinForm4 (g (ι q)) (L (sphereTangentProj3 q (basisVec3 k)))
              (L (sphereTangentProj3 q (basisVec3 i))) = 0 := by
        intro i
        simp_rw [← bilinForm4_smul_left]
        rw [← bilinForm4_sum_left]
        have h0 : ∑ k : Fin 3, q k • L (sphereTangentProj3 q (basisVec3 k)) = 0 := by
          simp_rw [← map_smul]
          rw [← map_sum, sum_sphereTangentProj3_basis q q, sphereTangentProj3_self hq, map_zero]
        rw [h0]
        simp [bilinForm4]
      calc ∑ k : Fin 3, q k * (∑ i : Fin 3,
              (q k * q i + bilinForm4 (g (ι q)) (L (sphereTangentProj3 q (basisVec3 k)))
                (L (sphereTangentProj3 q (basisVec3 i)))) * c i)
          = (∑ k : Fin 3, (q k) ^ 2) * (∑ i : Fin 3, q i * c i) +
              ∑ i : Fin 3, c i *
                (∑ k : Fin 3, q k * bilinForm4 (g (ι q)) (L (sphereTangentProj3 q (basisVec3 k)))
                  (L (sphereTangentProj3 q (basisVec3 i)))) := by
              simp only [Fin.sum_univ_three]; ring
        _ = ∑ i : Fin 3, q i * c i := by
              simp [hqq, hsumP]
    rw [← hqGc]
    simp_rw [hGc]
    exact hqb
  refine ⟨hus_orth, ?_, ?_⟩
  · intro u hu
    have hbasis : ∀ k : Fin 3,
        bilinForm4 (g (ι q)) (sectionShiftVec4 g T ι q)
          (L (sphereTangentProj3 q (basisVec3 k))) = b k := by
      intro k
      have hk := hGc k
      dsimp [G, sectionGramMat3] at hk
      have h1 : ∑ i : Fin 3,
          (q k * q i + bilinForm4 (g (ι q)) (L (sphereTangentProj3 q (basisVec3 k)))
            (L (sphereTangentProj3 q (basisVec3 i)))) * c i =
          q k * (∑ i : Fin 3, q i * c i) +
            bilinForm4 (g (ι q)) (L (sphereTangentProj3 q (basisVec3 k)))
              (sectionShiftVec4 g T ι q) := by
        unfold sectionShiftVec4 sectionShiftParam3
        rw [map_sum]
        simp_rw [map_smul]
        rw [bilinForm4_sum_right]
        simp_rw [bilinForm4_smul_right]
        dsimp [c, G, b, L]
        simp only [Fin.sum_univ_three]
        ring
      rw [h1, hqc_zero, mul_zero, zero_add,
          bilinForm4_symm hSymm _ (sectionShiftVec4 g T ι q)] at hk
      exact hk
    have hu_eq : L u = ∑ k : Fin 3, u k • L (sphereTangentProj3 q (basisVec3 k)) := by
      conv_lhs => rw [← sphereTangentProj3_eq_self_of_orthog hu, ← sum_sphereTangentProj3_basis q u]
      rw [map_sum]
      simp [map_smul]
    unfold sectionGeneratorVec4
    rw [hu_eq, bilinForm4_sub_left, bilinForm4_sum_right, bilinForm4_sum_right]
    simp_rw [bilinForm4_smul_right, hbasis]
    dsimp [b]
    ring
  · intro hzero
    apply hTrans
    refine ⟨sectionShiftParam3 g T ι q, hus_orth, ?_⟩
    unfold sectionGeneratorVec4 at hzero
    exact (sub_eq_zero.mp hzero).symm

/-! ### 3. Spherical-chart equivalence on `(-1, 1) × ℝ` -/

lemma hasDerivAt_sphereChart2_y {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let s := Real.sqrt (1 - y ^ 2)
    ∀ i : Fin 3,
      HasDerivAt (fun z => sphereChart2 z φ i)
        (((1 / s) • mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) s) i) y := by
  intro s i
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hpoly : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    have h1 : HasDerivAt (fun z : ℝ => z * z) (1 * y + y * 1) y :=
      (hasDerivAt_id y).mul (hasDerivAt_id y)
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      have hfn : (fun z : ℝ => z ^ 2) = fun z => z * z := by ext z; ring
      rw [hfn]
      convert h1 using 1; ring
    convert (hasDerivAt_const y (1 : ℝ)).sub hsq using 1
    ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-y / s) y := by
    have h1 := hpoly.sqrt hy2_pos.ne'
    convert h1 using 1
    dsimp [s]
    field_simp [hs_pos.ne']
  fin_cases i
  · simpa [sphereChart2, mkVec3, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hsqrt.mul_const (Real.cos φ)
  · simpa [sphereChart2, mkVec3, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hsqrt.mul_const (Real.sin φ)
  · dsimp [sphereChart2, mkVec3]
    have h1 : (1 / s) * s = 1 := one_div_mul_cancel hs_pos.ne'
    rw [h1]
    exact hasDerivAt_id y

lemma hasDerivAt_sphereChart2_phi (y φ : ℝ) :
    let s := Real.sqrt (1 - y ^ 2)
    ∀ i : Fin 3,
      HasDerivAt (fun ψ => sphereChart2 y ψ i)
        ((s • mkVec3 (-Real.sin φ) (Real.cos φ) 0) i) φ := by
  intro s i
  fin_cases i
  · dsimp [sphereChart2, mkVec3]
    convert (Real.hasDerivAt_cos φ).const_mul s using 1
  · dsimp [sphereChart2, mkVec3]
    convert (Real.hasDerivAt_sin φ).const_mul s using 1
  · dsimp [sphereChart2, mkVec3]
    simp only [mul_zero]
    exact hasDerivAt_const φ y

lemma hasDerivAt_vec3_of_coords {f : ℝ → Vec3} {v : Vec3} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun z => f z i) (v i) t) :
    HasDerivAt f v t := by
  have hf_eq : f = fun z => ∑ i : Fin 3, (f z i) • basisVec3 i := by
    ext z j
    exact (congr_arg (fun w => w j) (sum_basisVec3_smul (f z))).symm
  have hv_eq : v = ∑ i : Fin 3, (v i) • basisVec3 i :=
    (sum_basisVec3_smul v).symm
  rw [hf_eq, hv_eq]
  have hsum := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
    (A := fun (i : Fin 3) (z : ℝ) => (f z i) • basisVec3 i)
    (fun i _ => (h i).smul_const (basisVec3 i))
  simpa [Finset.sum_fn] using hsum

lemma hasDerivAt_vec4_coord {g_fn : ℝ → Vec4} {w : Vec4} {t : ℝ}
    (hg : HasDerivAt g_fn w t) (σ : Fin 4) :
    HasDerivAt (fun z => g_fn z σ) (w σ) t := by
  let proj : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj σ
  exact proj.hasFDerivAt.comp_hasDerivAt t hg

lemma horizonChartDy4_zero_eq {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let s := Real.sqrt (1 - y ^ 2)
    horizonChartDy4 ΦT ι 0 y φ =
      (1 / s) • fderiv ℝ ι (sphereChart2 y φ)
        (mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) s) := by
  intro s
  have heq : ∀ᶠ z in nhds y, horizonChart4 ΦT ι 0 z φ = ι (sphereChart2 z φ) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact (hData.horizonChart4_zero_eq ⟨hz.1.le, hz.2.le⟩ φ).1
  have hchart : HasDerivAt (fun z => sphereChart2 z φ)
      ((1 / s) • mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) s) y :=
    hasDerivAt_vec3_of_coords (hasDerivAt_sphereChart2_y hy φ)
  have hcomp : HasDerivAt (fun z => ι (sphereChart2 z φ))
      (fderiv ℝ ι (sphereChart2 y φ)
        ((1 / s) • mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) s)) y :=
    (hData.smooth_section.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      y hchart
  rw [map_smul] at hcomp
  ext σ
  change deriv (fun z => horizonChart4 ΦT ι 0 z φ σ) y = _
  have heq_σ : (fun z => horizonChart4 ΦT ι 0 z φ σ) =ᶠ[nhds y]
      (fun z => ι (sphereChart2 z φ) σ) := heq.mono fun z hz => congr_arg (fun v => v σ) hz
  rw [heq_σ.deriv_eq]
  exact (hasDerivAt_vec4_coord hcomp σ).deriv

lemma horizonChartDphi4_zero_eq {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    let s := Real.sqrt (1 - y ^ 2)
    horizonChartDphi4 ΦT ι 0 y φ =
      s • fderiv ℝ ι (sphereChart2 y φ) (mkVec3 (-Real.sin φ) (Real.cos φ) 0) := by
  intro s
  have h0 : ∀ ψ : ℝ, horizonChart4 ΦT ι 0 y ψ = ι (sphereChart2 y ψ) :=
    fun ψ => (hData.horizonChart4_zero_eq hy ψ).1
  have hchart : HasDerivAt (fun ψ => sphereChart2 y ψ)
      (s • mkVec3 (-Real.sin φ) (Real.cos φ) 0) φ :=
    hasDerivAt_vec3_of_coords (hasDerivAt_sphereChart2_phi y φ)
  have hcomp : HasDerivAt (fun ψ => ι (sphereChart2 y ψ))
      (fderiv ℝ ι (sphereChart2 y φ) (s • mkVec3 (-Real.sin φ) (Real.cos φ) 0)) φ :=
    (hData.smooth_section.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      φ hchart
  rw [map_smul] at hcomp
  ext σ
  change deriv (fun ψ => horizonChart4 ΦT ι 0 y ψ σ) φ = _
  simp_rw [h0]
  exact (hasDerivAt_vec4_coord hcomp σ).deriv

/-- **Exact spherical-chart area equivalence**: everywhere away from the poles
(`y ∈ (-1, 1)`, `φ ∈ ℝ`), `sectionMetricDet2 g ΦT ι y φ = (sectionGramMat3 g ι (sphereChart2 y φ)).det`. -/
theorem sectionMetricDet2_eq_sectionGramMat3_det
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    sectionMetricDet2 g ΦT ι y φ =
      (sectionGramMat3 g ι (sphereChart2 y φ)).det := by
  have hy_icc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hq : sphereChart2 y φ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_icc φ
  have hp_eq : horizonChart4 ΦT ι 0 y φ = ι (sphereChart2 y φ) :=
    (hData.horizonChart4_zero_eq hy_icc φ).1
  have hΩ : ι (sphereChart2 y φ) ∈ Ω := hData.section_mapsTo_domain hq
  have hSymm : (g (ι (sphereChart2 y φ))).IsSymm := (hData.vacuum.lorentzian _ hΩ).isSymm
  let s := Real.sqrt (1 - y ^ 2)
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  let u₁ := mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) s
  let u₂ := mkVec3 (-Real.sin φ) (Real.cos φ) 0
  have hu₁ : @inner ℝ Vec3 _ u₁ u₁ = 1 := by
    rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, u₁, mkVec3_zero, mkVec3_one, mkVec3_two]
    calc (-y * Real.cos φ) * (-y * Real.cos φ) + (-y * Real.sin φ) * (-y * Real.sin φ) + s * s
        = y ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + s ^ 2 := by ring
      _ = y ^ 2 * 1 + (1 - y ^ 2) := by rw [Real.cos_sq_add_sin_sq, hs_sq]
      _ = 1 := by ring
  have hu₂ : @inner ℝ Vec3 _ u₂ u₂ = 1 := by
    rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, u₂, mkVec3_zero, mkVec3_one, mkVec3_two]
    calc (-Real.sin φ) * (-Real.sin φ) + Real.cos φ * Real.cos φ + 0 * 0
        = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq φ
  have hqu₁ : @inner ℝ Vec3 _ (sphereChart2 y φ) u₁ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, sphereChart2, u₁, mkVec3_zero, mkVec3_one, mkVec3_two]
    calc s * Real.cos φ * (-y * Real.cos φ) + s * Real.sin φ * (-y * Real.sin φ) + y * s
        = -y * s * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + y * s := by ring
      _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring
  have hqu₂ : @inner ℝ Vec3 _ (sphereChart2 y φ) u₂ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, sphereChart2, u₂, mkVec3_zero, mkVec3_one, mkVec3_two]
    ring
  have hu₁₂ : @inner ℝ Vec3 _ u₁ u₂ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, u₁, u₂, mkVec3_zero, mkVec3_one, mkVec3_two]
    ring
  rw [sectionGramMat3_det_eq_orthog_frame hq hSymm hu₁ hu₂ hqu₁ hqu₂ hu₁₂]
  unfold sectionMetricDet2
  dsimp only
  rw [hp_eq, horizonChartDy4_zero_eq hData hy φ, horizonChartDphi4_zero_eq hData hy_icc φ]
  dsimp only [u₁, u₂, s]
  simp only [quadForm4, bilinForm4_smul_left, bilinForm4_smul_right]
  field_simp [hs_pos.ne']

/-- **Exact spherical-chart generator equivalence**: everywhere away from the poles
(`y ∈ (-1, 1)`, `φ ∈ ℝ`), `slicingGeneratorChart4 g ΦT ι 0 y φ = sectionGeneratorVec4 g T ι (sphereChart2 y φ)`. -/
theorem slicingGeneratorChart4_eq_sectionGeneratorVec4
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    slicingGeneratorChart4 g ΦT ι 0 y φ =
      sectionGeneratorVec4 g T ι (sphereChart2 y φ) := by
  have hy_icc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  let q := sphereChart2 y φ
  have hq : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_icc φ
  have hΩ : ι q ∈ Ω := hData.section_mapsTo_domain hq
  have hSymm : (g (ι q)).IsSymm := (hData.vacuum.lorentzian _ hΩ).isSymm
  have hp_eq : horizonChart4 ΦT ι 0 y φ = ι q := (hData.horizonChart4_zero_eq hy_icc φ).1
  have hEv_eq : horizonChartDv4 ΦT ι 0 y φ = T (ι q) := hData.horizonChartDv4_zero_eq hy_icc φ
  let s := Real.sqrt (1 - y ^ 2)
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  let u₁ := mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) s
  let u₂ := mkVec3 (-Real.sin φ) (Real.cos φ) 0
  have hqu₁ : @inner ℝ Vec3 _ q u₁ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, q, sphereChart2, u₁, mkVec3_zero, mkVec3_one, mkVec3_two]
    calc s * Real.cos φ * (-y * Real.cos φ) + s * Real.sin φ * (-y * Real.sin φ) + y * s
        = -y * s * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + y * s := by ring
      _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring
  have hqu₂ : @inner ℝ Vec3 _ q u₂ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, q, sphereChart2, u₂, mkVec3_zero, mkVec3_one, mkVec3_two]
    ring
  have hEy : horizonChartDy4 ΦT ι 0 y φ = (1 / s) • fderiv ℝ ι q u₁ :=
    horizonChartDy4_zero_eq hData hy φ
  have hEp : horizonChartDphi4 ΦT ι 0 y φ = s • fderiv ℝ ι q u₂ :=
    horizonChartDphi4_zero_eq hData hy_icc φ
  have hdet_pos : 0 < sectionMetricDet2 g ΦT ι y φ := by
    rw [sectionMetricDet2_eq_sectionGramMat3_det hData hy φ]
    exact sectionGramMat3_det_pos hq hSymm (hData.section_spacelike q hq)
  let sc := slicingShiftCoords2 g ΦT ι y φ
  let Ey := horizonChartDy4 ΦT ι 0 y φ
  let Ep := horizonChartDphi4 ΦT ι 0 y φ
  let u_chart : Vec3 := (sc.1 * (1 / s)) • u₁ + (sc.2 * s) • u₂
  have hu_chart_orth : @inner ℝ Vec3 _ q u_chart = 0 := by
    dsimp [u_chart]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hqu₁, hqu₂]
    ring
  have hL_uchart : fderiv ℝ ι q u_chart = sc.1 • Ey + sc.2 • Ep := by
    dsimp [u_chart, Ey, Ep]
    rw [hEy, hEp, map_add, map_smul, map_smul, smul_smul, smul_smul]
  -- Both n_chart and n_intr differ from T(ι q) by dι(u) with u ∈ T_q S² and are orthogonal to Ey, Ep
  have horth_intr := (sectionGeneratorVec4_orthog_and_ne_zero hq hSymm
    (hData.section_spacelike q hq) (hData.slicing_transverse q hq))
  let diff_u : Vec3 := sectionShiftParam3 g T ι q - u_chart
  have hdiff_orth : @inner ℝ Vec3 _ q diff_u = 0 := by
    dsimp [diff_u]
    rw [inner_sub_right, horth_intr.1, hu_chart_orth, sub_zero]
  have hgen_sub : slicingGeneratorChart4 g ΦT ι 0 y φ - sectionGeneratorVec4 g T ι q =
      fderiv ℝ ι q diff_u := by
    unfold slicingGeneratorChart4 sectionGeneratorVec4 sectionShiftVec4
    dsimp [sc, Ey, Ep, diff_u]
    rw [hEv_eq, map_sub, hL_uchart]
    abel
  -- Show diff_u = 0 by checking g-orthogonality against Ey and Ep (hence all of T_q S²)
  have hden_ne :
      quadForm4 (g (ι q)) Ey * quadForm4 (g (ι q)) Ep - (bilinForm4 (g (ι q)) Ey Ep) ^ 2 ≠ 0 := by
    have hd := hdet_pos
    unfold sectionMetricDet2 at hd
    dsimp only at hd
    rw [hp_eq] at hd
    exact hd.ne'
  have hchart_orth_Ey :
      bilinForm4 (g (ι q)) (slicingGeneratorChart4 g ΦT ι 0 y φ) Ey = 0 := by
    unfold slicingGeneratorChart4 slicingShiftCoords2
    dsimp only [Ey, Ep] at hden_ne ⊢
    rw [hp_eq, hEv_eq]
    have hsym_yp : bilinForm4 (g (ι q)) Ep Ey = bilinForm4 (g (ι q)) Ey Ep :=
      bilinForm4_symm hSymm Ep Ey
    rw [bilinForm4_sub_left, bilinForm4_sub_left, bilinForm4_smul_left, bilinForm4_smul_left,
        hsym_yp]
    change bilinForm4 (g (ι q)) (T (ι q)) Ey -
      ((quadForm4 (g (ι q)) Ep * bilinForm4 (g (ι q)) (T (ι q)) Ey -
        bilinForm4 (g (ι q)) Ey Ep * bilinForm4 (g (ι q)) (T (ι q)) Ep) /
        (quadForm4 (g (ι q)) Ey * quadForm4 (g (ι q)) Ep - (bilinForm4 (g (ι q)) Ey Ep) ^ 2)) *
        quadForm4 (g (ι q)) Ey -
      ((quadForm4 (g (ι q)) Ey * bilinForm4 (g (ι q)) (T (ι q)) Ep -
        bilinForm4 (g (ι q)) Ey Ep * bilinForm4 (g (ι q)) (T (ι q)) Ey) /
        (quadForm4 (g (ι q)) Ey * quadForm4 (g (ι q)) Ep - (bilinForm4 (g (ι q)) Ey Ep) ^ 2)) *
        bilinForm4 (g (ι q)) Ey Ep = 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_sub, ← add_div, sub_eq_zero,
        eq_div_iff hden_ne]
    ring
  have hchart_orth_Ep :
      bilinForm4 (g (ι q)) (slicingGeneratorChart4 g ΦT ι 0 y φ) Ep = 0 := by
    unfold slicingGeneratorChart4 slicingShiftCoords2
    dsimp only [Ey, Ep] at hden_ne ⊢
    rw [hp_eq, hEv_eq]
    rw [bilinForm4_sub_left, bilinForm4_sub_left, bilinForm4_smul_left, bilinForm4_smul_left]
    change bilinForm4 (g (ι q)) (T (ι q)) Ep -
      ((quadForm4 (g (ι q)) Ep * bilinForm4 (g (ι q)) (T (ι q)) Ey -
        bilinForm4 (g (ι q)) Ey Ep * bilinForm4 (g (ι q)) (T (ι q)) Ep) /
        (quadForm4 (g (ι q)) Ey * quadForm4 (g (ι q)) Ep - (bilinForm4 (g (ι q)) Ey Ep) ^ 2)) *
        bilinForm4 (g (ι q)) Ey Ep -
      ((quadForm4 (g (ι q)) Ey * bilinForm4 (g (ι q)) (T (ι q)) Ep -
        bilinForm4 (g (ι q)) Ey Ep * bilinForm4 (g (ι q)) (T (ι q)) Ey) /
        (quadForm4 (g (ι q)) Ey * quadForm4 (g (ι q)) Ep - (bilinForm4 (g (ι q)) Ey Ep) ^ 2)) *
        quadForm4 (g (ι q)) Ep = 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_sub, ← add_div, sub_eq_zero,
        eq_div_iff hden_ne]
    ring
  have hdiff_u1 : bilinForm4 (g (ι q)) (fderiv ℝ ι q diff_u) (fderiv ℝ ι q u₁) = 0 := by
    have hEy_map : Ey = fderiv ℝ ι q ((1 / s) • u₁) := by
      dsimp only [Ey]; rw [hEy, map_smul]
    have h1 : bilinForm4 (g (ι q)) (fderiv ℝ ι q diff_u) Ey = 0 := by
      rw [← hgen_sub, bilinForm4_sub_left, hchart_orth_Ey, hEy_map,
          horth_intr.2.1 ((1 / s) • u₁)
            (by rw [real_inner_smul_right, hqu₁, mul_zero]),
          sub_self]
    dsimp only [Ey] at h1
    rw [hEy, bilinForm4_smul_right] at h1
    have h1s : (1 : ℝ) / s ≠ 0 := one_div_ne_zero hs_pos.ne'
    exact (mul_eq_zero.mp h1).resolve_left h1s
  have hdiff_u2 : bilinForm4 (g (ι q)) (fderiv ℝ ι q diff_u) (fderiv ℝ ι q u₂) = 0 := by
    have hEp_map : Ep = fderiv ℝ ι q (s • u₂) := by
      dsimp only [Ep]; rw [hEp, map_smul]
    have h1 : bilinForm4 (g (ι q)) (fderiv ℝ ι q diff_u) Ep = 0 := by
      rw [← hgen_sub, bilinForm4_sub_left, hchart_orth_Ep, hEp_map,
          horth_intr.2.1 (s • u₂)
            (by rw [real_inner_smul_right, hqu₂, mul_zero]),
          sub_self]
    dsimp only [Ep] at h1
    rw [hEp, bilinForm4_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hs_pos.ne'
  -- Expand diff_u in the orthonormal basis (q, u₁, u₂) of ℝ³: since ⟨q, diff_u⟩ = 0,
  -- diff_u = ⟨u₁, diff_u⟩ • u₁ + ⟨u₂, diff_u⟩ • u₂
  have hdiff_span : diff_u = (@inner ℝ Vec3 _ u₁ diff_u) • u₁ +
      (@inner ℝ Vec3 _ u₂ diff_u) • u₂ := by
    let f : Fin 3 → Vec3 := ![q, u₁, u₂]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i a => f a i
    have hqq : @inner ℝ Vec3 _ q q = 1 := unitSphere2_inner_self hq
    have hu₁ : @inner ℝ Vec3 _ u₁ u₁ = 1 := by
      rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, u₁, mkVec3_zero, mkVec3_one, mkVec3_two]
      calc (-y * Real.cos φ) * (-y * Real.cos φ) + (-y * Real.sin φ) * (-y * Real.sin φ) + s * s
          = y ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + s ^ 2 := by ring
        _ = y ^ 2 * 1 + (1 - y ^ 2) := by rw [Real.cos_sq_add_sin_sq, hs_sq]
        _ = 1 := by ring
    have hu₂ : @inner ℝ Vec3 _ u₂ u₂ = 1 := by
      rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, u₂, mkVec3_zero, mkVec3_one, mkVec3_two]
      calc (-Real.sin φ) * (-Real.sin φ) + Real.cos φ * Real.cos φ + 0 * 0
          = Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
        _ = 1 := Real.cos_sq_add_sin_sq φ
    have hu₁₂ : @inner ℝ Vec3 _ u₁ u₂ = 0 := by
      rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three, u₁, u₂, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
    have hQtQ : Q.transpose * Q = 1 := by
      ext a b
      have hsum : ∑ i : Fin 3, f a i * f b i = @inner ℝ Vec3 _ (f a) (f b) :=
        (vec3_inner_eq_sum (f a) (f b)).symm
      change ∑ i : Fin 3, f a i * f b i = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
      rw [hsum]
      fin_cases a <;> fin_cases b <;> dsimp [f]
      · simpa using hqq
      · simpa using hqu₁
      · simpa using hqu₂
      · rw [real_inner_comm]; simpa using hqu₁
      · simpa using hu₁
      · simpa using hu₁₂
      · rw [real_inner_comm]; simpa using hqu₂
      · rw [real_inner_comm]; simpa using hu₁₂
      · simpa using hu₂
    have hQQt : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQtQ
    ext i
    have hi : ∑ j : Fin 3, (Q * Q.transpose) i j * diff_u j = diff_u i := by
      rw [hQQt]
      simp [Matrix.one_apply]
    rw [← hi]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vec3_inner_eq_sum]
    have hqd : ∑ j : Fin 3, q j * diff_u j = 0 := by
      simpa [vec3_inner_eq_sum] using hdiff_orth
    calc ∑ j : Fin 3, (∑ a : Fin 3, Q i a * Q j a) * diff_u j
        = ∑ a : Fin 3, Q i a * (∑ j : Fin 3, f a j * diff_u j) := by
            dsimp [Q]; simp only [Fin.sum_univ_three]; ring
      _ = q i * (∑ j : Fin 3, q j * diff_u j) +
            (∑ j : Fin 3, u₁ j * diff_u j) * u₁ i +
            (∑ j : Fin 3, u₂ j * diff_u j) * u₂ i := by
            dsimp [Q, f]
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Fin.isValue]
            ring
      _ = ((∑ j : Fin 3, u₁ j * diff_u j) • u₁ + (∑ j : Fin 3, u₂ j * diff_u j) • u₂) i := by
            rw [hqd, mul_zero, zero_add]; simp [smul_eq_mul]
  have hquad_zero : quadForm4 (g (ι q)) (fderiv ℝ ι q diff_u) = 0 := by
    unfold quadForm4
    have h2 : fderiv ℝ ι q diff_u =
        (@inner ℝ Vec3 _ u₁ diff_u) • fderiv ℝ ι q u₁ +
        (@inner ℝ Vec3 _ u₂ diff_u) • fderiv ℝ ι q u₂ := by
      conv_lhs => rw [hdiff_span]
      rw [map_add, map_smul, map_smul]
    calc bilinForm4 (g (ι q)) (fderiv ℝ ι q diff_u) (fderiv ℝ ι q diff_u)
        = bilinForm4 (g (ι q)) (fderiv ℝ ι q diff_u)
            ((@inner ℝ Vec3 _ u₁ diff_u) • fderiv ℝ ι q u₁ +
             (@inner ℝ Vec3 _ u₂ diff_u) • fderiv ℝ ι q u₂) := by
            conv_lhs => rhs; rw [h2]
      _ = 0 := by
            rw [bilinForm4_add_right, bilinForm4_smul_right, bilinForm4_smul_right,
                hdiff_u1, hdiff_u2]
            ring
  have hdiff_zero : diff_u = 0 := by
    by_contra hne
    have hpos := hData.section_spacelike q hq diff_u hdiff_orth hne
    linarith
  rw [hdiff_zero, map_zero] at hgen_sub
  exact sub_eq_zero.mp hgen_sub

end TruthMines.RotatingDegenerateHawkingRigidity
