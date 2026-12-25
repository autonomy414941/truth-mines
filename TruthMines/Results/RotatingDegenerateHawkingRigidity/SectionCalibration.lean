module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.Statement

/-!
# Pole-Free `S²` Section Regularity and `sphereChart2` Calculus

Establishes pole-free regularity and coordinate calculus for the intrinsic `S²` horizon section
definitions in `Statement.lean`:

1. **`RotatingMeanDegenerateHorizonData4.horizon_subset_domain` and `section_mapsTo_domain`**:
   `Σ₀ = ι '' unitSphere2 ⊆ H ⊆ Ω`.
2. **`sectionGramMat3_det_pos`**:
   for every `q ∈ unitSphere2` (including both poles `q = (0, 0, ±1)`), `sectionGramMat3 g ι q` is
   symmetric with strictly positive determinant `0 < (sectionGramMat3 g ι q).det` and strictly
   positive area density `0 < sectionAreaDensity3 g ι q`.
3. **`sectionGeneratorVec4_orthog_and_ne_zero`**:
   for every `q ∈ unitSphere2` (including both poles), `sectionShiftVec4 g T ι q ∈ T_{ι(q)} Σ₀`,
   `sectionGeneratorVec4 g T ι q` is `g`-orthogonal to `T_{ι(q)} Σ₀`, and
   `sectionGeneratorVec4 g T ι q ≠ 0` (so `‖n₀(q)‖² > 0` never vanishes on `unitSphere2`).
4. **`hasDerivAt_sphereChart2_y`, `hasDerivAt_sphereChart2_phi`, `hasDerivAt_vec3_of_coords`,
   `hasDerivAt_vec4_coord`**:
   coordinate derivative identities for `sphereChart2`, `Vec3`, and `Vec4`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### 1. Basic `ℝ³` / `ℝ⁴` coordinate helpers, unit-sphere, and domain membership lemmas -/

/-- Explicit constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

@[simp] lemma mkVec4_zero (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma mkVec4_one (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma mkVec4_two (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma mkVec4_three (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

@[simp] lemma mkVec3_zero (u₀ u₁ u₂ : ℝ) : mkVec3 u₀ u₁ u₂ 0 = u₀ := rfl
@[simp] lemma mkVec3_one (u₀ u₁ u₂ : ℝ) : mkVec3 u₀ u₁ u₂ 1 = u₁ := rfl
@[simp] lemma mkVec3_two (u₀ u₁ u₂ : ℝ) : mkVec3 u₀ u₁ u₂ 2 = u₂ := rfl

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

/-! ### 3. Coordinate derivative helpers for `sphereChart2`, `Vec3`, and `Vec4` -/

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


end TruthMines.Results.RotatingDegenerateHawkingRigidity
