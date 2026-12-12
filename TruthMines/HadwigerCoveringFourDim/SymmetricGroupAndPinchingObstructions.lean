import TruthMines.HadwigerCoveringFourDim.SubcaseTwoBAlgebraicObstruction

/-!
# Symmetric-Group 232-Box Equivariance, Pair-Sum `2 × 2`-Minor Pinching, and Widened Midpoint Theory

Building on `SubcaseTwoBAlgebraicObstruction.lean`, this module develops the `S_4`
coordinate-permutation and algebraic polar pinching machinery for the Case-2 Subcase-2b Free-Tip
Evasion locus of the four-dimensional Hadwiger covering problem (`H_4 ≤ 91`):

1. **`S_4` Coordinate-Permutation Equivariance & 232-Box Master Polar Reduction**:
   - `coordPermAffineEquiv`: Every axis permutation `σ : Equiv.Perm (Fin 4)` acts as an isometric
     unimodular linear/affine equivalence on `ℝ^4`, preserving `[0, 1]^4`, `DiffPolar` `4 × 4`
     determinant bounds `|det| ≤ 1`, unit chords, and lower non-exceptionality.
   - `coveredBySmallerHomothets_ninety_one_of_permuted_free_tip`: Pulling back the 88-box cover
     along all `σ ∈ S_4` yields `232` distinct quarter-grid free-tip illumination directions; if any
     `σ`-permuted direction illuminates its upper contact in `K`, then
     `CoveredBySmallerHomothets K 91` holds unconditionally.
   - `HasSymmetricGroupPolarCertificate` &
     `coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction`: Strengthens the pure
     finite-dimensional polar master reduction so that a single `(PointPool, PolarPool)` must
     simultaneously furnish width-1 blocking outer normals for all `24 × 4 × 88` (`232 × 4 = 928`
     distinct) `S_4`-permuted contact-direction pairs.
2. **Universal Pair-Polar Sign Bounds, `Q_K` Witness Cross-Truncation, and `2 × 2`-Minor Pair-Sum
   Pinching**:
   - `polar_pair_self_bounds` & `polar_witness_cross_truncation`: Without any midpoint hypothesis,
     every `w ∈ PolarPool` achieving `w · (c_i - c_j) = 1` satisfies `0 ≤ w_i ≤ 1`, `-1 ≤ w_j ≤ 0`,
     and `∀ y ∈ PointPool, 0 ≤ w · (y - c_j)`.
   - `polar_pair_deficit_identity`, `not_hasSubcaseTwoBPolarCertificate_of_pair_sum_excess`, and
     `polar_total_offDiag_sum_le_six_near_midpoint`: Exact deficit decomposition combined with
     two-sided `2 × 2`-minor pinching of off-diagonal polar coordinates proves both quadratic
     individual pair-sum bounds `c_{i,j} + c_{j,i} ≤ 1 + 384 * eps^2` (for `24 * eps ≤ 1`) and the
     exact linear total off-diagonal sum bound `∑_{i ≠ j} c_{i,j} ≤ 6` (for `34 * eps ≤ 1`).
3. **`S_4`-Permuted Central Diagonal-Face Asymmetric Illumination**:
   - `illuminates_permuted_central_diagFace` &
     `coveredBySmallerHomothets_ninety_one_of_permuted_central_diagFace`: Explicit closed-form
     orthotope entry criterion for all `12` `S_4`-permuted central diagonal-face boxes
     `B(p, q; v_r = 1, v_s = 0)`.
4. **`Q_K`-Truncated and Multi-Round Pinched 12D Midpoint Hypercube (`|c_{i,k} - 1/2| < 1/256`)**:
   - `not_hasSubcaseTwoBPolarCertificate_near_midpoint_wide` &
     `coveredBySmallerHomothets_ninety_one_near_midpoint_wide`: Combining `Q_K` witness cross-truncation,
     multi-round `2 × 2`-minor pinching, and active-positive single-cofactor lower bounds widens the
     unconditional 12D open midpoint hypercube by `64×` per coordinate (`2^{72}` in 12D volume).
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set
open scoped BigOperators

/-! ## Section 1: `S_4` Coordinate-Permutation Equivariance and 232-Box Master Polar Reduction -/

/-- Linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)` permuting coordinates by `σ : Perm (Fin 4)`:
`(coordPermLinearEquiv σ x) k = x (σ k)`. -/
def coordPermLinearEquiv (σ : Equiv.Perm (Fin 4)) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.piCongrLeft' ℝ (fun _ : Fin 4 => ℝ) σ.symm

/-- Affine equivalence `(Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ)` permuting coordinates by `σ`. -/
def coordPermAffineEquiv (σ : Equiv.Perm (Fin 4)) : (Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ) :=
  (coordPermLinearEquiv σ).toAffineEquiv

@[simp]
theorem coordPermLinearEquiv_apply (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (k : Fin 4) :
    coordPermLinearEquiv σ x k = x (σ k) := by
  dsimp [coordPermLinearEquiv]
  simp

@[simp]
theorem coordPermLinearEquiv_symm_apply (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (k : Fin 4) :
    (coordPermLinearEquiv σ).symm x k = x (σ.symm k) := by
  have hInv := (coordPermLinearEquiv σ).apply_symm_apply x
  have hAt := congr_fun hInv (σ.symm k)
  simpa using hAt

@[simp]
theorem coordPermAffineEquiv_apply (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (k : Fin 4) :
    coordPermAffineEquiv σ x k = x (σ k) :=
  coordPermLinearEquiv_apply σ x k

@[simp]
theorem coordPermAffineEquiv_linear (σ : Equiv.Perm (Fin 4)) :
    (coordPermAffineEquiv σ).linear = coordPermLinearEquiv σ :=
  rfl

/-- Coordinate permutations preserve the `ℓ_∞` norm on `Fin 4 → ℝ` identically. -/
theorem norm_coordPerm_eq (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℝ) :
    ‖coordPermLinearEquiv σ v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro k
    simpa using norm_le_pi_norm v (σ k)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (coordPermLinearEquiv σ v))]
    intro k
    have hBound := norm_le_pi_norm (coordPermLinearEquiv σ v) (σ.symm k)
    simpa using hBound

/-- Coordinate permutation of `stdBasis (σ k)` produces `stdBasis k`. -/
theorem coordPerm_stdBasis (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    coordPermLinearEquiv σ (stdBasis (σ k)) = stdBasis k := by
  ext r
  simp only [coordPermLinearEquiv_apply, stdBasis]
  by_cases hrk : r = k
  · subst hrk; simp
  · have hNe : σ r ≠ σ k := fun hEq => hrk (σ.injective hEq)
    simp [hrk, hNe]

/-- Dot product invariance under simultaneous coordinate permutation by `σ`. -/
theorem sum_mul_coordPerm (σ : Equiv.Perm (Fin 4)) (u v : Fin 4 → ℝ) :
    (∑ k : Fin 4, coordPermLinearEquiv σ u k * coordPermLinearEquiv σ v k) =
      ∑ k : Fin 4, u k * v k := by
  simp only [coordPermLinearEquiv_apply]
  exact Fintype.sum_equiv σ (fun k => u (σ k) * v (σ k)) (fun k => u k * v k) (fun _ => rfl)

/-- Permuting the columns of a `4 × 4` matrix by `σ` preserves `|det|` identically. -/
theorem abs_det_coordPerm (σ : Equiv.Perm (Fin 4)) (w : Fin 4 → (Fin 4 → ℝ)) :
    |(Matrix.of (fun r => coordPermLinearEquiv σ (w r))).det| = |(Matrix.of w).det| := by
  have hTrans : (Matrix.of (fun r => coordPermLinearEquiv σ (w r))).det =
      ((Matrix.transpose (Matrix.of w)).submatrix σ id).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hTrans, Matrix.det_permute, Matrix.det_transpose, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hSign | hSign <;>
    simp [hSign]

/-- `DiffPolar` equivariance: `u ∈ DiffPolar (coordPermAffineEquiv σ '' K)` implies
`(coordPermLinearEquiv σ).symm u ∈ DiffPolar K`. -/
theorem mem_diffPolar_of_coordPerm {K : Set (Fin 4 → ℝ)} (σ : Equiv.Perm (Fin 4))
    {u : Fin 4 → ℝ} (hu : u ∈ DiffPolar (coordPermAffineEquiv σ '' K)) :
    (coordPermLinearEquiv σ).symm u ∈ DiffPolar K := by
  intro x hx y hy
  have hxImg : coordPermAffineEquiv σ x ∈ coordPermAffineEquiv σ '' K := mem_image_of_mem _ hx
  have hyImg : coordPermAffineEquiv σ y ∈ coordPermAffineEquiv σ '' K := mem_image_of_mem _ hy
  have hBound := hu _ hxImg _ hyImg
  have hSumEq : (∑ k : Fin 4, (coordPermLinearEquiv σ).symm u k * (x k - y k)) =
      ∑ k : Fin 4, u k * (coordPermAffineEquiv σ x k - coordPermAffineEquiv σ y k) := by
    have hPerm := sum_mul_coordPerm σ ((coordPermLinearEquiv σ).symm u) (fun k => x k - y k)
    rw [← hPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [coordPermLinearEquiv_apply, coordPermAffineEquiv_apply]
  rwa [hSumEq]

/-- Lower non-exceptionality `¬ IsExceptionalFacet K (fun _ => 1) (σ k) 0` transfers to
`¬ IsExceptionalFacet (coordPermAffineEquiv σ '' K) (fun _ => 1) k 0`. -/
theorem not_isExceptionalFacet_coordPerm {K : Set (Fin 4 → ℝ)} (σ : Equiv.Perm (Fin 4))
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0) :
    ∀ k : Fin 4, ¬ IsExceptionalFacet (coordPermAffineEquiv σ '' K) (fun _ => 1) k 0 := by
  intro k ⟨cImg, hcImgMem, hcImgZero, hcImgRel, hcImgUniq, εVal, hεPos, hεCone⟩
  obtain ⟨cOrig, hcOrigMem, rfl⟩ := hcImgMem
  apply hLower (σ k)
  refine ⟨cOrig, hcOrigMem, ?_, ?_, ?_, εVal, hεPos, ?_⟩
  · simpa using hcImgZero
  · intro r hrNe
    have hSymmNe : σ.symm r ≠ k := fun hEq => hrNe (by rw [← hEq]; simp)
    have hRel := hcImgRel (σ.symm r) hSymmNe
    simpa using hRel
  · intro y hyMem hyZero
    have hyImgMem : coordPermAffineEquiv σ y ∈ coordPermAffineEquiv σ '' K :=
      mem_image_of_mem _ hyMem
    have hyImgZero : coordPermAffineEquiv σ y k = 0 := by simpa using hyZero
    have hImgEq := hcImgUniq _ hyImgMem hyImgZero
    exact (coordPermAffineEquiv σ).injective hImgEq
  · intro y hyMem
    have hyImgMem : coordPermAffineEquiv σ y ∈ coordPermAffineEquiv σ '' K :=
      mem_image_of_mem _ hyMem
    have hConeImg := hεCone _ hyImgMem
    have hNormEq : ‖coordPermAffineEquiv σ y - coordPermAffineEquiv σ cOrig‖ = ‖y - cOrig‖ := by
      have hSub : coordPermAffineEquiv σ y - coordPermAffineEquiv σ cOrig =
          coordPermLinearEquiv σ (y - cOrig) := by
        ext r; simp
      rw [hSub, norm_coordPerm_eq]
    simpa [hNormEq] using hConeImg

/-- Conjugate contact matrix `(c^σ)_{i, k} = c_{σ(i), σ(k)}` under `σ : Perm (Fin 4)`. -/
def permutedContactMatrix (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → (Fin 4 → ℝ)) :
    Fin 4 → (Fin 4 → ℝ) :=
  fun i k => c (σ i) (σ k)

/-- Pullback `(Π_σ)⁻¹ (contactQuarterDir c^σ m)` of the `m`-th quarter-box direction to `K`. -/
noncomputable def permutedQuarterDir (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → (Fin 4 → ℝ))
    (m : Fin 88) : Fin 4 → ℝ :=
  (coordPermLinearEquiv σ).symm (contactQuarterDir (permutedContactMatrix σ c) m)

/-- **`S_4`-Orbit Free-Tip Illumination Theorem (232 Quarter-Grid Boxes)**:
If for ANY coordinate permutation `σ : Equiv.Perm (Fin 4)`, any `iFree : Fin 4`, and any
`mFree : Fin 88`, the pulled-back quarter-box direction `permutedQuarterDir σ c mFree` illuminates
`c (σ iFree)` in a Case-2 normalized body `K ⊆ [0, 1]^4`, then `K` admits a 91-direction
illuminating family (`∃ u : Fin 91 → (Fin 4 → ℝ), IlluminatedBy K u`). -/
theorem illuminatedBy_ninety_one_of_permuted_free_tip {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    {σ : Equiv.Perm (Fin 4)} {iFree : Fin 4} {mFree : Fin 88}
    (hPermIllum : Illuminates K (permutedQuarterDir σ c mFree) (c (σ iFree))) :
    ∃ u : Fin 91 → (Fin 4 → ℝ), IlluminatedBy K u := by
  let Tσ := coordPermAffineEquiv σ
  let Kσ := Tσ '' K
  let Hσ : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := Tσ.toContinuousAffineEquiv.toHomeomorph
  have hTσH : (Tσ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = Hσ := rfl
  have hIntEq : Tσ '' interior K = interior Kσ := by
    simpa [Kσ, hTσH] using Hσ.image_interior K
  have hCompσ : IsCompact Kσ := hcomp.image Hσ.continuous
  have hConvσ : Convex ℝ Kσ := hconv.affine_image Tσ.toAffineMap
  have hIntσ : (interior Kσ).Nonempty := by
    rw [← hIntEq]; exact hint.image Tσ
  have hCubeσ : ∀ x ∈ Kσ, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1 := by
    rintro _ ⟨x, hxMem, rfl⟩ k
    exact hcube x hxMem (σ k)
  let aσ : Fin 4 → (Fin 4 → ℝ) := fun k => Tσ (a (σ k))
  have haσ : ∀ k : Fin 4, aσ k ∈ Kσ ∧ aσ k + stdBasis k ∈ Kσ := by
    intro k
    refine ⟨mem_image_of_mem Tσ (ha (σ k)).1, ?_⟩
    have hAddEq : aσ k + stdBasis k = Tσ (a (σ k) + stdBasis (σ k)) := by
      ext r
      have hBasis := congr_fun (coordPerm_stdBasis σ k) r
      simp only [aσ, Tσ, Pi.add_apply, coordPermAffineEquiv_apply]
      simp only [coordPermLinearEquiv_apply] at hBasis
      linarith
    rw [hAddEq]
    exact mem_image_of_mem Tσ (ha (σ k)).2
  have hLowerσ := not_isExceptionalFacet_coordPerm σ hLower
  let cσ : Fin 4 → (Fin 4 → ℝ) := fun j => Tσ (c (σ j))
  have hcσEq : cσ = permutedContactMatrix σ c := by
    ext j k; rfl
  have hcσMem : ∀ j : Fin 4, cσ j ∈ Kσ := fun j => mem_image_of_mem Tσ (hcMem (σ j))
  have hcσTop : ∀ j : Fin 4, cσ j j = 1 := fun j => hcTop (σ j)
  have hcσRel : ∀ j k : Fin 4, k ≠ j → 0 < cσ j k ∧ cσ j k < 1 :=
    fun j k hkj => hcRel (σ j) (σ k) (fun hEq => hkj (σ.injective hEq))
  have hcσUniq : ∀ j : Fin 4, ∀ y ∈ Kσ, y j = 1 → y = cσ j := by
    rintro j _ ⟨y, hyMem, rfl⟩ hyTop
    have hEq := hcUniq (σ j) y hyMem hyTop
    simp [cσ, hEq]
  let εσ : Fin 4 → ℝ := fun j => ε (σ j)
  have hεσPos : ∀ j : Fin 4, 0 < εσ j := fun j => hεPos (σ j)
  have hεσCone : ∀ j : Fin 4, ∀ y ∈ Kσ, εσ j * ‖y - cσ j‖ ≤ |y j - 1| := by
    rintro j _ ⟨y, hyMem, rfl⟩
    have hBase := hεCone (σ j) y hyMem
    have hNormEq : ‖Tσ y - cσ j‖ = ‖y - c (σ j)‖ := by
      have hSub : Tσ y - cσ j = coordPermLinearEquiv σ (y - c (σ j)) := by
        ext r; rfl
      rw [hSub, norm_coordPerm_eq]
    simpa [hNormEq, εσ, Tσ] using hBase
  have haσEq : ∀ k : Fin 4, aσ k = cσ k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hCubeσ haσ hcσUniq
  have hIllumσ : Illuminates Kσ (nominalQuarterBoxDir aσ mFree) (cσ iFree) := by
    rw [nominalQuarterBoxDir_eq_contactQuarterDir haσEq, hcσEq]
    obtain ⟨t, htPos, htMem⟩ := hPermIllum
    refine ⟨t, htPos, ?_⟩
    rw [← hIntEq, ← hcσEq]
    have hMapEq : Tσ (c (σ iFree) + t • permutedQuarterDir σ c mFree) =
        cσ iFree + t • contactQuarterDir cσ mFree := by
      ext r
      simp [Tσ, cσ, permutedQuarterDir, ← hcσEq]
    rw [← hMapEq]
    exact mem_image_of_mem Tσ htMem
  obtain ⟨uσ, huσ⟩ := illuminatedBy_ninety_one_of_free_tip
    hCompσ hConvσ hIntσ hCubeσ haσ hLowerσ hcσMem hcσTop hcσRel hcσUniq hεσPos hεσCone hIllumσ
  exact ⟨fun idx => Tσ.linear.symm (uσ idx), illuminatedBy_of_affineEquiv Tσ huσ⟩

/-- Covering corollary of `illuminatedBy_ninety_one_of_permuted_free_tip`. -/
theorem coveredBySmallerHomothets_ninety_one_of_permuted_free_tip {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    {σ : Equiv.Perm (Fin 4)} {iFree : Fin 4} {mFree : Fin 88}
    (hPermIllum : Illuminates K (permutedQuarterDir σ c mFree) (c (σ iFree))) :
    CoveredBySmallerHomothets K 91 := by
  obtain ⟨u, hu⟩ := illuminatedBy_ninety_one_of_permuted_free_tip
    hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hPermIllum
  exact coveredBySmallerHomothets_of_illuminatedBy (by decide) hcomp hconv hint hu

/-- **`S_4`-Equivariant Pure Finite-Dimensional Polar Certificate (`232` Quarter-Grid Boxes)**:
Encodes simultaneous evasion of all `S_4`-permuted 88-box free-tip directions inside a **single**
pair of pools `(PointPool, PolarPool)`. -/
def HasSymmetricGroupPolarCertificate (c : Fin 4 → (Fin 4 → ℝ)) : Prop :=
  (∀ j : Fin 4, c j j = 1) ∧
  (∀ j k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1) ∧
  (∀ i j : Fin 4, i ≠ j → 1 ≤ ∑ k : Fin 4, |c i k - c j k|) ∧
  ∃ (PointPool PolarPool : Set (Fin 4 → ℝ)),
    (∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) ∧
    (∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool) ∧
    (∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1) ∧
    (∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1) ∧
    (∀ k : Fin 4, stdBasis k ∈ PolarPool) ∧
    (∀ i j : Fin 4, i ≠ j →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (m : Fin 88),
      ∃ u ∈ PolarPool, ∃ yMin ∈ PointPool,
        (∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c (σ i) k) ∧
        0 ≤ (∑ k : Fin 4, u k * permutedQuarterDir σ c m k) ∧
        (∑ k : Fin 4, u k * (c (σ i) k - yMin k)) = 1)

@[simp]
theorem permutedContactMatrix_refl (c : Fin 4 → (Fin 4 → ℝ)) :
    permutedContactMatrix (Equiv.refl (Fin 4)) c = c := by
  ext i k; rfl

@[simp]
theorem permutedQuarterDir_refl (c : Fin 4 → (Fin 4 → ℝ)) (m : Fin 88) :
    permutedQuarterDir (Equiv.refl (Fin 4)) c m = contactQuarterDir c m := by
  ext k
  simp [permutedQuarterDir]

/-- `HasSymmetricGroupPolarCertificate c` strictly strengthens `HasSubcaseTwoBPolarCertificate c`
(recovered at `σ = Equiv.refl (Fin 4)`). -/
theorem hasSubcaseTwoBPolarCertificate_of_symmetricGroup {c : Fin 4 → (Fin 4 → ℝ)}
    (hSym : HasSymmetricGroupPolarCertificate c) :
    HasSubcaseTwoBPolarCertificate c := by
  obtain ⟨hcTop, hcRel, hMan, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hPermBlocks⟩ := hSym
  refine ⟨hcTop, hcRel, hMan, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, fun i m => ?_⟩
  obtain ⟨u, huMem, yMin, hyMem, huSup, huDir, huWidth⟩ := hPermBlocks (Equiv.refl (Fin 4)) i m
  rw [permutedQuarterDir_refl] at huDir
  exact ⟨u, huMem, yMin, hyMem, huSup, huDir, huWidth⟩

/-- `HasSymmetricGroupPolarCertificate` is invariant under `c ↦ permutedContactMatrix τ c`. -/
theorem hasSymmetricGroupPolarCertificate_permuted (τ : Equiv.Perm (Fin 4))
    {c : Fin 4 → (Fin 4 → ℝ)} (hCert : HasSymmetricGroupPolarCertificate c) :
    HasSymmetricGroupPolarCertificate (permutedContactMatrix τ c) := by
  obtain ⟨hcTop, hcRel, hMan, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hPermBlocks⟩ := hCert
  refine ⟨fun j => hcTop (τ j),
    fun j k hkj => hcRel (τ j) (τ k) (fun hEq => hkj (τ.injective hEq)),
    fun i j hij => ?_,
    coordPermLinearEquiv τ '' PointPool, coordPermLinearEquiv τ '' PolarPool,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hBase := hMan (τ i) (τ j) (fun hEq => hij (τ.injective hEq))
    have hSumEq : (∑ k : Fin 4, |c (τ i) (τ k) - c (τ j) (τ k)|) =
        ∑ k : Fin 4, |c (τ i) k - c (τ j) k| :=
      Fintype.sum_equiv τ (fun k => |c (τ i) (τ k) - c (τ j) (τ k)|)
        (fun k => |c (τ i) k - c (τ j) k|) (fun _ => rfl)
    dsimp [permutedContactMatrix]
    rwa [hSumEq]
  · rintro _ ⟨x, hxMem, rfl⟩ k
    exact hCube x hxMem (τ k)
  · intro k
    refine ⟨⟨c (τ k), (hChords (τ k)).1, rfl⟩,
      ⟨c (τ k) - stdBasis (τ k), (hChords (τ k)).2, ?_⟩⟩
    ext r
    have hBasis := congr_fun (coordPerm_stdBasis τ k) r
    simp only [Pi.sub_apply, coordPermLinearEquiv_apply, permutedContactMatrix] at hBasis ⊢
    linarith
  · rintro _ ⟨w, hwMem, rfl⟩ _ ⟨x, hxMem, rfl⟩ _ ⟨y, hyMem, rfl⟩
    have hEq : (∑ k : Fin 4, coordPermLinearEquiv τ w k *
        (coordPermLinearEquiv τ x k - coordPermLinearEquiv τ y k)) =
        ∑ k : Fin 4, w k * (x k - y k) := by
      simpa using sum_mul_coordPerm τ w (fun k => x k - y k)
    rw [hEq]
    exact hPolar w hwMem x hxMem y hyMem
  · intro wTuple hwTuple
    choose wOrig hwOrigMem hwOrigEq using hwTuple
    have hMatEq : wTuple = fun r => coordPermLinearEquiv τ (wOrig r) := by
      ext r k; rw [← hwOrigEq r]
    rw [hMatEq, abs_det_coordPerm]
    exact hMaxDet wOrig hwOrigMem
  · intro k
    exact ⟨stdBasis (τ k), hBasis (τ k), coordPerm_stdBasis τ k⟩
  · intro i j hij
    obtain ⟨w, hwMem, hwEq⟩ := hPairs (τ i) (τ j) (fun hEq => hij (τ.injective hEq))
    refine ⟨coordPermLinearEquiv τ w, mem_image_of_mem _ hwMem, ?_⟩
    have hSum := sum_mul_coordPerm τ w (fun k => c (τ i) k - c (τ j) k)
    simpa [permutedContactMatrix] using (hSum.trans hwEq)
  · intro σ i m
    obtain ⟨u, huMem, yMin, hyMem, huSup, huDir, huWidth⟩ := hPermBlocks (τ * σ) i m
    refine ⟨coordPermLinearEquiv τ u, mem_image_of_mem _ huMem,
      coordPermLinearEquiv τ yMin, mem_image_of_mem _ hyMem, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hyPool, rfl⟩
      rw [sum_mul_coordPerm τ u y]
      have hRhs : (∑ k : Fin 4, coordPermLinearEquiv τ u k * permutedContactMatrix τ c (σ i) k) =
          ∑ k : Fin 4, u k * c ((τ * σ) i) k := by
        simpa [permutedContactMatrix] using sum_mul_coordPerm τ u (c ((τ * σ) i))
      rw [hRhs]
      exact huSup y hyPool
    · have hDirEq : ∀ k : Fin 4,
          permutedQuarterDir σ (permutedContactMatrix τ c) m k =
            coordPermLinearEquiv τ (permutedQuarterDir (τ * σ) c m) k := by
        intro k
        have hMatAssoc : permutedContactMatrix σ (permutedContactMatrix τ c) =
            permutedContactMatrix (τ * σ) c := by
          ext a b; rfl
        have hIdx : (τ * σ).symm (τ k) = σ.symm k := by
          apply (τ * σ).injective
          simp
        simp [permutedQuarterDir, hMatAssoc, hIdx]
      have hSumEq : (∑ k : Fin 4, coordPermLinearEquiv τ u k *
          permutedQuarterDir σ (permutedContactMatrix τ c) m k) =
          ∑ k : Fin 4, u k * permutedQuarterDir (τ * σ) c m k := by
        simp_rw [hDirEq]
        exact sum_mul_coordPerm τ u (permutedQuarterDir (τ * σ) c m)
      rwa [hSumEq]
    · have hSumEq : (∑ k : Fin 4, coordPermLinearEquiv τ u k *
          (permutedContactMatrix τ c (σ i) k - coordPermLinearEquiv τ yMin k)) =
          ∑ k : Fin 4, u k * (c ((τ * σ) i) k - yMin k) := by
        simpa [permutedContactMatrix] using
          sum_mul_coordPerm τ u (fun k => c ((τ * σ) i) k - yMin k)
      rwa [hSumEq]

/-- **`S_4`-Equivariant 232-Box Pure Polar Master Reduction for `H_4 ≤ 91`**:
Every compact convex body `KInit ⊆ ℝ^4` with nonempty interior is EITHER covered by `91` smaller
positive homothets, OR produces a 12-parameter contact matrix `c` satisfying
`HasSymmetricGroupPolarCertificate c` (blocking all `232 × 4 = 928` `S_4`-permuted quarter-grid
contact-direction pairs simultaneously) and avoiding all outer corners. -/
theorem coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction
    {KInit : Set (Fin 4 → ℝ)}
    (hcompInit : IsCompact KInit) (hconvInit : Convex ℝ KInit)
    (hintInit : (interior KInit).Nonempty) :
    CoveredBySmallerHomothets KInit 91 ∨
      ∃ c : Fin 4 → (Fin 4 → ℝ),
        HasSymmetricGroupPolarCertificate c ∧
        (∀ i : Fin 4, ∃ k : Fin 4, k ≠ i ∧ (1 / 4 : ℝ) ≤ c i k ∧ c i k ≤ 3 / 4) := by
  rcases coveredBySmallerHomothets_ninety_one_master_reduction hcompInit hconvInit hintInit with
    hCovered | ⟨T, hcomp, hconv, hint, hcube, hMaxDet, hLower, a, c, ε, ha, hcProps, hPairs, _⟩
  · exact Or.inl hCovered
  · have hcMem : ∀ j : Fin 4, c j ∈ (T '' KInit) := fun j => (hcProps j).1
    have hcTop : ∀ j : Fin 4, c j j = 1 := fun j => (hcProps j).2.1
    have hcRel : ∀ j k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1 := fun j k hkj =>
      (hcProps j).2.2.1 k hkj
    have hcUniq : ∀ j : Fin 4, ∀ y ∈ (T '' KInit), y j = 1 → y = c j :=
      fun j => (hcProps j).2.2.2.1
    have hεPos : ∀ j : Fin 4, 0 < ε j := fun j => (hcProps j).2.2.2.2.1
    have hεCone : ∀ j : Fin 4, ∀ y ∈ (T '' KInit), ε j * ‖y - c j‖ ≤ |y j - 1| :=
      fun j => (hcProps j).2.2.2.2.2
    by_cases hAnyPermFree : ∃ (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (m : Fin 88),
        Illuminates (T '' KInit) (permutedQuarterDir σ c m) (c (σ i))
    · obtain ⟨σ, iFree, mFree, hPermIllum⟩ := hAnyPermFree
      obtain ⟨u, hu⟩ := illuminatedBy_ninety_one_of_permuted_free_tip
        hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hPermIllum
      exact Or.inl (coveredBySmallerHomothets_of_illuminatedBy (by decide)
        hcompInit hconvInit hintInit (illuminatedBy_of_affineEquiv T hu))
    · right
      push Not at hAnyPermFree
      have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
        chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
      have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ (T '' KInit) := by
        intro k; rw [← haEq k]; exact (ha k).1
      refine ⟨c, ⟨hcTop, hcRel, fun i j hij => (hPairs i j hij).2,
        T '' KInit, DiffPolar (T '' KInit), hcube, fun k => ⟨hcMem k, hcSubMem k⟩,
        fun w hw x hx y hy => hw x hx y hy, hMaxDet,
        fun k => stdBasis_mem_diffPolar_of_unitCube hcube k,
        fun i j hij => (hPairs i j hij).1, fun σ i m => ?_⟩, fun i => ?_⟩
      · exact exists_blocking_diffPolar_of_not_illuminates hcomp hconv hint
          (hcMem (σ i)) (hAnyPermFree σ i m)
      · by_contra hAllOuter
        push Not at hAllOuter
        have hOuter : ∀ k : Fin 4, k ≠ i → c i k < 1 / 4 ∨ 3 / 4 < c i k := by
          intro k hki
          by_cases hLt : c i k < 1 / 4
          · exact Or.inl hLt
          · exact Or.inr (hAllOuter k hki (not_lt.mp hLt))
        let flag : Fin 4 → Bool := fun k => decide ((1 / 2 : ℝ) ≤ c i k)
        have hIllum : Illuminates (T '' KInit) (contactQuarterDir c (cornerMaskOfFlags flag))
            (c i) :=
          illuminates_of_outer_corner_contact hconv hcMem hcSubMem hcTop hcRel hOuter
        rw [← permutedQuarterDir_refl c (cornerMaskOfFlags flag)] at hIllum
        exact hAnyPermFree (Equiv.refl (Fin 4)) i (cornerMaskOfFlags flag) hIllum


/-! ## Section 2: Universal Pair-Polar Bounds, `Q_K` Truncation, and `2 × 2`-Minor Pair-Sum Pinching -/

/-- **Universal Coordinate Sign Bounds on Pair-Separation Polar Vectors**:
Without any midpoint assumption, every `w ∈ PolarPool` achieving `∑ k, w k * (c i k - c j k) = 1`
satisfies `|w r| ≤ 1` for all `r : Fin 4`, `0 ≤ w i ≤ 1`, and `-1 ≤ w j ≤ 0`. -/
theorem polar_pair_self_bounds
    {c : Fin 4 → (Fin 4 → ℝ)} {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {i j : Fin 4} {w : Fin 4 → ℝ} (hw : w ∈ PolarPool)
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    (∀ r : Fin 4, |w r| ≤ 1) ∧ (0 ≤ w i ∧ w i ≤ 1) ∧ (-1 ≤ w j ∧ w j ≤ 0) := by
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := by
    intro r
    have hChordPair := hPolar w hw (c r) (hChords r).1 (c r - stdBasis r) (hChords r).2
    have hSimp : (∑ k : Fin 4, w k * (c r k - (c r - stdBasis r) k)) = w r := by
      fin_cases r <;> simp [stdBasis]
    rwa [hSimp] at hChordPair
  have hwiNonneg : 0 ≤ w i := by
    have hUpper := (abs_le.mp (hPolar w hw (c i - stdBasis i) (hChords i).2 (c j) (hChords j).1)).2
    have hSplit : (∑ k : Fin 4, w k * ((c i - stdBasis i) k - c j k)) =
        (∑ k : Fin 4, w k * (c i k - c j k)) - w i := by
      fin_cases i <;> simp [Fin.sum_univ_four, stdBasis] <;> ring
    rw [hSplit, hwPair] at hUpper
    linarith only [hUpper]
  have hwjNonpos : w j ≤ 0 := by
    have hUpper := (abs_le.mp (hPolar w hw (c i) (hChords i).1 (c j - stdBasis j) (hChords j).2)).2
    have hSplit : (∑ k : Fin 4, w k * (c i k - (c j - stdBasis j) k)) =
        (∑ k : Fin 4, w k * (c i k - c j k)) + w j := by
      fin_cases j <;> simp [Fin.sum_univ_four, stdBasis] <;> ring
    rw [hSplit, hwPair] at hUpper
    linarith only [hUpper]
  exact ⟨hwAbs, ⟨hwiNonneg, (abs_le.mp (hwAbs i)).2⟩, ⟨(abs_le.mp (hwAbs j)).1, hwjNonpos⟩⟩

/-- **Universal `Q_K` Cross-Truncation Inequality on `PointPool` Witnesses**:
For every pair-separation vector `w ∈ PolarPool` with `∑ k, w k * (c p k - c q k) = 1` and every
point `y ∈ PointPool` (in particular every minimum-width witness `yMin`),
`0 ≤ ∑ k, w k * (y k - c q k)`. -/
theorem polar_witness_cross_truncation
    {c : Fin 4 → (Fin 4 → ℝ)} {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {p q : Fin 4} {w y : Fin 4 → ℝ} (hw : w ∈ PolarPool)
    (hwPair : (∑ k : Fin 4, w k * (c p k - c q k)) = 1)
    (hyMem : y ∈ PointPool) :
    0 ≤ ∑ k : Fin 4, w k * (y k - c q k) := by
  have hUpper := (abs_le.mp (hPolar w hw (c p) (hChords p).1 y hyMem)).2
  have hDiff : (∑ k : Fin 4, w k * (y k - c q k)) =
      (∑ k : Fin 4, w k * (c p k - c q k)) - ∑ k : Fin 4, w k * (c p k - y k) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hDiff, hwPair]
  linarith only [hUpper]

/-- **Exact Pair-Deficit Algebraic Identity**:
For any distinct `i ≠ j` with `c i i = 1` and `c j j = 1`, `∑ k, w k * (c i k - c j k) = 1`
rewrites identically into the sum of two nonnegative diagonal deficits plus the pair-sum excess
`c i j + c j i - 1`, balanced exclusively by the two off-diagonal coordinates `k ∉ {i, j}`. -/
theorem polar_pair_deficit_identity
    {c : Fin 4 → (Fin 4 → ℝ)} (hcTop : ∀ r : Fin 4, c r r = 1)
    {i j : Fin 4} (hij : i ≠ j) {w : Fin 4 → ℝ}
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    (1 - c j i) * (1 - w i) + (1 - c i j) * (1 + w j) + (c i j + c j i - 1) =
      ∑ k ∈ (Finset.univ.erase i).erase j, (c i k - c j k) * w k := by
  have hSubEq :
      ((1 - c j i) * (1 - w i) + (1 - c i j) * (1 + w j) + (c i j + c j i - 1)) -
        (∑ k ∈ (Finset.univ.erase i).erase j, (c i k - c j k) * w k) =
        1 - ∑ k : Fin 4, w k * (c i k - c j k) := by
    have hZero : c 0 0 = 1 := hcTop 0
    have hOne : c 1 1 = 1 := hcTop 1
    have hTwo : c 2 2 = 1 := hcTop 2
    have hThree : c 3 3 = 1 := hcTop 3
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      { simp only [Fin.sum_univ_four, Fin.isValue, hZero, hOne, hTwo, hThree]
        ring }
  linarith only [hSubEq, hwPair]

/-- **Parametric Two-Sided `2 × 2`-Minor Pinching Lemma**:
Whenever `0 < μ`, `μ ≤ wChainSelf`, and `μ ≤ -wRevSelf`, the two `2 × 2` determinant bounds
`|wTarget * wChainTarget - wOff * wChainSelf| ≤ 1` and
`|wSelf * wRevTarget - wOff * wRevSelf| ≤ 1` imply
`μ * |wOff| ≤ max ((1 - wSelf) + (1 - wRevTarget)) ((1 + wTarget) + (1 + wChainTarget))`
and in particular
`μ * |wOff| ≤ (1 - wSelf) + (1 - wRevTarget) + (1 + wTarget) + (1 + wChainTarget)`. -/
theorem offDiag_mul_abs_le_of_pinching_minors
    {μ wSelf wTarget wOff wChainSelf wChainTarget wRevSelf wRevTarget : ℝ}
    (_hμPos : 0 < μ)
    (hwSelf : 0 ≤ wSelf ∧ wSelf ≤ 1)
    (hwTarget : -1 ≤ wTarget ∧ wTarget ≤ 0)
    (hwChainSelf : μ ≤ wChainSelf ∧ wChainSelf ≤ 1)
    (hwChainTarget : -1 ≤ wChainTarget ∧ wChainTarget ≤ 0)
    (hwRevSelf : -1 ≤ wRevSelf ∧ wRevSelf ≤ -μ)
    (hwRevTarget : 0 ≤ wRevTarget ∧ wRevTarget ≤ 1)
    (hDetLower : |wTarget * wChainTarget - wOff * wChainSelf| ≤ 1)
    (hDetUpper : |wSelf * wRevTarget - wOff * wRevSelf| ≤ 1) :
    μ * (-wOff) ≤ (1 + wTarget) + (1 + wChainTarget) ∧
    μ * wOff ≤ (1 - wSelf) + (1 - wRevTarget) := by
  have hNonneg :
      0 ≤ 1 - wSelf ∧ 0 ≤ 1 - wRevTarget ∧ 0 ≤ 1 + wTarget ∧ 0 ≤ 1 + wChainTarget :=
    ⟨by linarith only [hwSelf.2], by linarith only [hwRevTarget.2],
     by linarith only [hwTarget.1], by linarith only [hwChainTarget.1]⟩
  have hLowerProd : 1 - (1 + wTarget) - (1 + wChainTarget) ≤ wTarget * wChainTarget := by
    have hId : wTarget * wChainTarget - (1 - (1 + wTarget) - (1 + wChainTarget)) =
        (1 + wTarget) * (1 + wChainTarget) := by ring
    have hMul : 0 ≤ (1 + wTarget) * (1 + wChainTarget) := mul_nonneg hNonneg.2.2.1 hNonneg.2.2.2
    linarith only [hId, hMul]
  have hUpperProd : 1 - (1 - wSelf) - (1 - wRevTarget) ≤ wSelf * wRevTarget := by
    have hId : wSelf * wRevTarget - (1 - (1 - wSelf) - (1 - wRevTarget)) =
        (1 - wSelf) * (1 - wRevTarget) := by ring
    have hMul : 0 ≤ (1 - wSelf) * (1 - wRevTarget) := mul_nonneg hNonneg.1 hNonneg.2.1
    linarith only [hId, hMul]
  have hDetLoLe : wTarget * wChainTarget - wOff * wChainSelf ≤ 1 := (abs_le.mp hDetLower).2
  have hDetHiLe : wSelf * wRevTarget - wOff * wRevSelf ≤ 1 := (abs_le.mp hDetUpper).2
  constructor
  · by_cases hNeg : wOff ≤ 0
    · have hMulLe : μ * (-wOff) ≤ wChainSelf * (-wOff) :=
        mul_le_mul_of_nonneg_right hwChainSelf.1 (by linarith only [hNeg])
      have hRing : wChainSelf * (-wOff) = -(wOff * wChainSelf) := by ring
      linarith only [hMulLe, hRing, hLowerProd, hDetLoLe]
    · have hNegNonpos : μ * (-wOff) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt _hμPos) (by linarith only [hNeg])
      linarith only [hNegNonpos, hNonneg.2.2.1, hNonneg.2.2.2]
  · by_cases hPos : 0 ≤ wOff
    · have hMulLe : μ * wOff ≤ (-wRevSelf) * wOff :=
        mul_le_mul_of_nonneg_right (by linarith only [hwRevSelf.2]) hPos
      have hRing : (-wRevSelf) * wOff = -(wOff * wRevSelf) := by ring
      linarith only [hMulLe, hRing, hUpperProd, hDetHiLe]
    · have hPosNonpos : μ * wOff ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt _hμPos) (by linarith only [hPos])
      linarith only [hPosNonpos, hNonneg.1, hNonneg.2.1]

/-- Specialization of `offDiag_mul_abs_le_of_pinching_minors` at `μ = 1 / 2`. -/
theorem offDiag_abs_le_of_pinching_minors
    {wSelf wTarget wOff wChainSelf wChainTarget wRevSelf wRevTarget : ℝ}
    (hwSelf : 0 ≤ wSelf ∧ wSelf ≤ 1)
    (hwTarget : -1 ≤ wTarget ∧ wTarget ≤ 0)
    (hwChainSelf : (1 / 2 : ℝ) ≤ wChainSelf ∧ wChainSelf ≤ 1)
    (hwChainTarget : -1 ≤ wChainTarget ∧ wChainTarget ≤ 0)
    (hwRevSelf : -1 ≤ wRevSelf ∧ wRevSelf ≤ -(1 / 2 : ℝ))
    (hwRevTarget : 0 ≤ wRevTarget ∧ wRevTarget ≤ 1)
    (hDetLower : |wTarget * wChainTarget - wOff * wChainSelf| ≤ 1)
    (hDetUpper : |wSelf * wRevTarget - wOff * wRevSelf| ≤ 1) :
    |wOff| ≤ 2 * ((1 - wSelf) + (1 - wRevTarget) + (1 + wTarget) + (1 + wChainTarget)) := by
  obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors (by norm_num : (0 : ℝ) < 1 / 2)
    hwSelf hwTarget hwChainSelf hwChainTarget hwRevSelf hwRevTarget hDetLower hDetUpper
  have hNonneg :
      0 ≤ 1 - wSelf ∧ 0 ≤ 1 - wRevTarget ∧ 0 ≤ 1 + wTarget ∧ 0 ≤ 1 + wChainTarget :=
    ⟨by linarith only [hwSelf.2], by linarith only [hwRevTarget.2],
     by linarith only [hwTarget.1], by linarith only [hwChainTarget.1]⟩
  rw [abs_le]
  exact ⟨by linarith only [hLo, hNonneg.1, hNonneg.2.1],
         by linarith only [hHi, hNonneg.2.2.1, hNonneg.2.2.2]⟩

private def detThreeColsAux (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

private theorem det_four_rows_eq_aux (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * detThreeColsAux 1 2 3 rowA rowB rowC +
       rowD 1 * detThreeColsAux 0 2 3 rowA rowB rowC -
       rowD 2 * detThreeColsAux 0 1 3 rowA rowB rowC +
       rowD 3 * detThreeColsAux 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, detThreeColsAux]
  norm_num
  ring

private lemma polar_twoByTwo_minor_le_one
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {vFirst vSecond : Fin 4 → ℝ} (hvFirst : vFirst ∈ PolarPool) (hvSecond : vSecond ∈ PolarPool)
    {colA colB : Fin 4} (hNe : colA ≠ colB) :
    |vFirst colA * vSecond colB - vFirst colB * vSecond colA| ≤ 1 := by
  have hMemTuple : ∀ (keepA keepB : Fin 4) (idx : Fin 4),
      (![vFirst, vSecond, stdBasis keepA, stdBasis keepB] : Fin 4 → (Fin 4 → ℝ)) idx ∈ PolarPool := by
    intro keepA keepB idx
    fin_cases idx
    · exact hvFirst
    · exact hvSecond
    · exact hBasis keepA
    · exact hBasis keepB
  fin_cases colA <;> fin_cases colB
  · exact False.elim (hNe rfl)
  · have hDet := hMaxDet _ (hMemTuple 2 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 2, stdBasis 3]).det =
        vFirst 0 * vSecond 1 - vFirst 1 * vSecond 0 := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 3]).det =
        -(vFirst 0 * vSecond 2 - vFirst 2 * vSecond 0) := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 2]).det =
        vFirst 0 * vSecond 3 - vFirst 3 * vSecond 0 := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 2 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 2, stdBasis 3]).det =
        -(vFirst 1 * vSecond 0 - vFirst 0 * vSecond 1) := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · exact False.elim (hNe rfl)
  · have hDet := hMaxDet _ (hMemTuple 0 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 3]).det =
        vFirst 1 * vSecond 2 - vFirst 2 * vSecond 1 := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 2]).det =
        -(vFirst 1 * vSecond 3 - vFirst 3 * vSecond 1) := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 3]).det =
        vFirst 2 * vSecond 0 - vFirst 0 * vSecond 2 := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 3]).det =
        -(vFirst 2 * vSecond 1 - vFirst 1 * vSecond 2) := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · exact False.elim (hNe rfl)
  · have hDet := hMaxDet _ (hMemTuple 0 1)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 1]).det =
        vFirst 2 * vSecond 3 - vFirst 3 * vSecond 2 := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 2]).det =
        -(vFirst 3 * vSecond 0 - vFirst 0 * vSecond 3) := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 2]).det =
        vFirst 3 * vSecond 1 - vFirst 1 * vSecond 3 := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 1)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 1]).det =
        -(vFirst 3 * vSecond 2 - vFirst 2 * vSecond 3) := by
      rw [det_four_rows_eq_aux]; dsimp [detThreeColsAux, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · exact False.elim (hNe rfl)

private lemma diag_near_one_of_mid {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcMid : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| ≤ eps)
    {i j : Fin 4} (hij : i ≠ j)
    {w : Fin 4 → ℝ} (hwAbs : ∀ r : Fin 4, |w r| ≤ 1)
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    1 - 12 * eps ≤ w i ∧ w j ≤ -1 + 12 * eps := by
  have hTermBound : ∀ k : Fin 4,
      w k * (c i k - c j k) ≤
        if k = i then w i / 2 + eps
        else if k = j then -w j / 2 + eps
        else 2 * eps := by
    intro k
    split_ifs with hki hkj
    · subst hki; rw [hcTop k]
      have hId : w k * (1 - c j k) = w k / 2 + w k * (1 / 2 - c j k) := by ring
      rw [hId]
      have hErr : |w k * (1 / 2 - c j k)| ≤ 1 * eps := by
        rw [abs_mul]
        exact mul_le_mul (hwAbs k) (by rw [abs_sub_comm]; exact hcMid j k hij)
          (abs_nonneg _) zero_le_one
      linarith only [(abs_le.mp hErr).2]
    · subst hkj; rw [hcTop k]
      have hId : w k * (c i k - 1) = -w k / 2 + w k * (c i k - 1 / 2) := by ring
      rw [hId]
      have hErr : |w k * (c i k - 1 / 2)| ≤ 1 * eps := by
        rw [abs_mul]
        exact mul_le_mul (hwAbs k) (hcMid i k hij.symm) (abs_nonneg _) zero_le_one
      linarith only [(abs_le.mp hErr).2]
    · have hDiff : |c i k - c j k| ≤ 2 * eps := by
        calc |c i k - c j k|
            = |(c i k - 1 / 2) - (c j k - 1 / 2)| := by ring_nf
          _ ≤ |c i k - 1 / 2| + |c j k - 1 / 2| := abs_sub _ _
          _ ≤ 2 * eps := by linarith only [hcMid i k hki, hcMid j k hkj]
      have hErr : |w k * (c i k - c j k)| ≤ 1 * (2 * eps) := by
        rw [abs_mul]
        exact mul_le_mul (hwAbs k) hDiff (abs_nonneg _) zero_le_one
      linarith only [(abs_le.mp hErr).2]
  have hSumLe : (∑ k : Fin 4, w k * (c i k - c j k)) ≤ (w i - w j) / 2 + 6 * eps := by
    have hZero := hTermBound 0; have hOne := hTermBound 1
    have hTwo := hTermBound 2; have hThree := hTermBound 3
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp at hij hZero hOne hTwo hThree ⊢ <;> linarith
  have hwiHi := (abs_le.mp (hwAbs i)).2
  have hwjLo := (abs_le.mp (hwAbs j)).1
  exact ⟨by linarith only [hwPair, hSumLe, hwjLo], by linarith only [hwPair, hSumLe, hwiHi]⟩

/-- **Quadratic Individual Pair-Sum Obstruction via `2 × 2`-Minor Pinching**:
Across the 12-dimensional cube `|c p q - 1/2| ≤ eps` (`0 ≤ eps`, `24 * eps ≤ 1`), every valid
Subcase-2b contact matrix must satisfy `c i j + c j i ≤ 1 + 384 * eps ^ 2` for every pair `i ≠ j`
(using ONLY the `{e_k, w^{(p,q)}}` fragment, without any blocking normals `u`). -/
theorem polar_pair_sum_le_one_add_sq_near_midpoint
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsBound : 24 * eps ≤ 1)
    (hCert : HasSubcaseTwoBPolarCertificate c)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ eps) :
    ∀ i j : Fin 4, i ≠ j → c i j + c j i ≤ 1 + 384 * eps ^ 2 := by
  obtain ⟨hcTop, hcRel, _, PointPool, PolarPool, _, hChords, hPolar, hMaxDet, hBasis,
    hPairs, _⟩ := hCert
  have hChoice : ∀ p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2},
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p.1.1 k - c p.1.2 k)) = 1 :=
    fun p => hPairs p.1.1 p.1.2 p.2
  choose wSub hwSubMem hwSubEq using hChoice
  let wAt : (p q : Fin 4) → (p ≠ q) → (Fin 4 → ℝ) := fun p q hpq => wSub ⟨(p, q), hpq⟩
  have hwSelf : ∀ (p q : Fin 4) (hpq : p ≠ q),
      (∀ r : Fin 4, |wAt p q hpq r| ≤ 1) ∧
      (0 ≤ wAt p q hpq p ∧ wAt p q hpq p ≤ 1) ∧
      (-1 ≤ wAt p q hpq q ∧ wAt p q hpq q ≤ 0) :=
    fun p q hpq => polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(p, q), hpq⟩)
      (hwSubEq ⟨(p, q), hpq⟩)
  have hwHalf : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - 12 * eps ≤ wAt p q hpq p ∧ wAt p q hpq q ≤ -1 + 12 * eps :=
    fun p q hpq => diag_near_one_of_mid hcTop hcMid hpq (hwSelf p q hpq).1
      (hwSubEq ⟨(p, q), hpq⟩)
  intro i j hij
  have hDefId := polar_pair_deficit_identity hcTop hij (hwSubEq ⟨(i, j), hij⟩)
  have hLhsGe : c i j + c j i - 1 ≤
      (1 - c j i) * (1 - wAt i j hij i) + (1 - c i j) * (1 + wAt i j hij j) +
      (c i j + c j i - 1) := by
    have hNonnegFirst : 0 ≤ (1 - c j i) * (1 - wAt i j hij i) :=
      mul_nonneg (by linarith only [(hcRel j i hij).2])
        (by linarith only [(hwSelf i j hij).2.1.2])
    have hNonnegSecond : 0 ≤ (1 - c i j) * (1 + wAt i j hij j) :=
      mul_nonneg (by linarith only [(hcRel i j hij.symm).2])
        (by linarith only [(hwSelf i j hij).2.2.1])
    linarith only [hNonnegFirst, hNonnegSecond]
  have hOffTerm : ∀ k ∈ (Finset.univ.erase i).erase j,
      (c i k - c j k) * wAt i j hij k ≤ 192 * eps ^ 2 := by
    intro k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    have hPinch := offDiag_abs_le_of_pinching_minors
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hwHalf j k hkj.symm).1, hEpsBound], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hwHalf k i hki).2, hEpsBound]⟩
      (hwSelf k i hki).2.1
      (polar_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (polar_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    have hOffLe : |wAt i j hij k| ≤ 96 * eps := by
      have hA := (hwHalf i j hij).1
      have hB := (hwHalf k i hki).1
      have hC := (hwHalf i j hij).2
      have hD := (hwHalf j k hkj.symm).2
      linarith only [hPinch, hA, hB, hC, hD]
    have hDiffLe : |c i k - c j k| ≤ 2 * eps := by
      calc |c i k - c j k|
          = |(c i k - 1 / 2) - (c j k - 1 / 2)| := by ring_nf
        _ ≤ |c i k - 1 / 2| + |c j k - 1 / 2| := abs_sub _ _
        _ ≤ 2 * eps := by linarith only [hcMid i k hki, hcMid j k hkj]
    calc (c i k - c j k) * wAt i j hij k
        ≤ |(c i k - c j k) * wAt i j hij k| := le_abs_self _
      _ = |c i k - c j k| * |wAt i j hij k| := abs_mul _ _
      _ ≤ (2 * eps) * (96 * eps) :=
          mul_le_mul hDiffLe hOffLe (abs_nonneg _) (by linarith only [hEpsNonneg])
      _ = 192 * eps ^ 2 := by ring
  have hSumLe : (∑ k ∈ (Finset.univ.erase i).erase j, (c i k - c j k) * wAt i j hij k) ≤
      ∑ _k ∈ (Finset.univ.erase i).erase j, (192 * eps ^ 2 : ℝ) :=
    Finset.sum_le_sum hOffTerm
  have hCardTwo : ((Finset.univ.erase i).erase j).card = 2 := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [Finset.sum_const, hCardTwo] at hSumLe
  norm_num at hSumLe
  linarith only [hLhsGe, hDefId, hSumLe]

/-- Contrapositive form: any pair-sum excess `c i j + c j i > 1 + 384 * eps^2` refutes
`HasSubcaseTwoBPolarCertificate c`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_pair_sum_excess
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsBound : 24 * eps ≤ 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ eps)
    {i j : Fin 4} (hij : i ≠ j) (hExcess : 1 + 384 * eps ^ 2 < c i j + c j i) :
    ¬ HasSubcaseTwoBPolarCertificate c := fun hCert =>
  not_le.mpr hExcess (polar_pair_sum_le_one_add_sq_near_midpoint hEpsNonneg hEpsBound hCert
    hcMid i j hij)

/-- **Exact Sharp Linear Off-Diagonal Sum Theorem (`∑_{i ≠ j} c_{i, j} ≤ 6` for `34 * eps ≤ 1`)**:
Summing `polar_pair_deficit_identity` and `offDiag_abs_le_of_pinching_minors` across all `12`
ordered pairs `(i, j)` absorbs all off-diagonal perturbations into the positive diagonal deficits
whenever `34 * eps ≤ 1` (`eps ≤ 1/34 ≈ 0.0294`), proving with **zero** quadratic error that the
sum of all `12` off-diagonal contact entries cannot exceed `6`. -/
theorem polar_total_offDiag_sum_le_six_near_midpoint
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsBound : 34 * eps ≤ 1)
    (hCert : HasSubcaseTwoBPolarCertificate c)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ eps) :
    (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, c i j) ≤ 6 := by
  obtain ⟨hcTop, _, _, PointPool, PolarPool, _, hChords, hPolar, hMaxDet, hBasis,
    hPairs, _⟩ := hCert
  have hChoice : ∀ p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2},
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p.1.1 k - c p.1.2 k)) = 1 :=
    fun p => hPairs p.1.1 p.1.2 p.2
  choose wSub hwSubMem hwSubEq using hChoice
  let wFull : Fin 4 → Fin 4 → (Fin 4 → ℝ) := fun p q =>
    if hpq : p ≠ q then wSub ⟨(p, q), hpq⟩ else 0
  let αDef : Fin 4 → Fin 4 → ℝ := fun p q => if p ≠ q then 1 - wFull p q p else 0
  let βDef : Fin 4 → Fin 4 → ℝ := fun p q => if p ≠ q then 1 + wFull p q q else 0
  have hαβNonneg : ∀ p q : Fin 4, 0 ≤ αDef p q ∧ 0 ≤ βDef p q := by
    intro p q
    by_cases hpq : p = q
    · subst hpq; simp [αDef, βDef]
    · have hB := polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(p, q), hpq⟩)
        (hwSubEq ⟨(p, q), hpq⟩)
      dsimp at hB
      simp only [αDef, βDef, wFull, ne_eq, hpq, not_false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact ⟨by linarith only [hB.2.1.2], by linarith only [hB.2.2.1]⟩
  have hPairIneq : ∀ (i j : Fin 4), i ≠ j →
      (1 / 2 - eps) * (αDef i j + βDef i j) + (c i j + c j i - 1) ≤
        4 * eps * ∑ k ∈ (Finset.univ.erase i).erase j,
          (αDef i j + αDef k i + βDef i j + βDef j k) := by
    intro i j hij
    have hwSelfIJ := polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(i, j), hij⟩)
      (hwSubEq ⟨(i, j), hij⟩)
    have hDefId := polar_pair_deficit_identity hcTop hij (hwSubEq ⟨(i, j), hij⟩)
    have hCoeffJI : 1 / 2 - eps ≤ 1 - c j i := by
      linarith only [(abs_le.mp (hcMid j i hij)).2]
    have hCoeffIJ : 1 / 2 - eps ≤ 1 - c i j := by
      linarith only [(abs_le.mp (hcMid i j hij.symm)).2]
    have hαEq : αDef i j = 1 - wSub ⟨(i, j), hij⟩ i := by simp [αDef, wFull, hij]
    have hβEq : βDef i j = 1 + wSub ⟨(i, j), hij⟩ j := by simp [βDef, wFull, hij]
    have hFirstGe : (1 / 2 - eps) * αDef i j ≤ (1 - c j i) * (1 - wSub ⟨(i, j), hij⟩ i) := by
      rw [hαEq]
      exact mul_le_mul_of_nonneg_right hCoeffJI (by linarith only [hwSelfIJ.2.1.2])
    have hSecondGe : (1 / 2 - eps) * βDef i j ≤ (1 - c i j) * (1 + wSub ⟨(i, j), hij⟩ j) := by
      rw [hβEq]
      exact mul_le_mul_of_nonneg_right hCoeffIJ (by linarith only [hwSelfIJ.2.2.1])
    have hEachOff : ∀ k ∈ (Finset.univ.erase i).erase j,
        (c i k - c j k) * wSub ⟨(i, j), hij⟩ k ≤
          4 * eps * (αDef i j + αDef k i + βDef i j + βDef j k) := by
      intro k hkMem
      have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
      have hwSelfJK := polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(j, k), hkj.symm⟩)
        (hwSubEq ⟨(j, k), hkj.symm⟩)
      have hwHalfJK := diag_near_one_of_mid hcTop hcMid hkj.symm hwSelfJK.1
        (hwSubEq ⟨(j, k), hkj.symm⟩)
      have hwSelfKI := polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(k, i), hki⟩)
        (hwSubEq ⟨(k, i), hki⟩)
      have hwHalfKI := diag_near_one_of_mid hcTop hcMid hki hwSelfKI.1
        (hwSubEq ⟨(k, i), hki⟩)
      have hPinch := offDiag_abs_le_of_pinching_minors
        hwSelfIJ.2.1 hwSelfIJ.2.2
        ⟨by linarith only [hwHalfJK.1, hEpsBound, hEpsNonneg], hwSelfJK.2.1.2⟩
        hwSelfJK.2.2
        ⟨hwSelfKI.2.2.1, by linarith only [hwHalfKI.2, hEpsBound, hEpsNonneg]⟩
        hwSelfKI.2.1
        (polar_twoByTwo_minor_le_one hMaxDet hBasis
          (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
        (polar_twoByTwo_minor_le_one hMaxDet hBasis
          (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
      have hαKI : αDef k i = 1 - wSub ⟨(k, i), hki⟩ k := by simp [αDef, wFull, hki]
      have hβJK : βDef j k = 1 + wSub ⟨(j, k), hkj.symm⟩ k := by simp [βDef, wFull, hkj.symm]
      rw [← hαEq, ← hαKI, ← hβEq, ← hβJK] at hPinch
      have hDiffLe : |c i k - c j k| ≤ 2 * eps := by
        calc |c i k - c j k|
            = |(c i k - 1 / 2) - (c j k - 1 / 2)| := by ring_nf
          _ ≤ |c i k - 1 / 2| + |c j k - 1 / 2| := abs_sub _ _
          _ ≤ 2 * eps := by linarith only [hcMid i k hki, hcMid j k hkj]
      calc (c i k - c j k) * wSub ⟨(i, j), hij⟩ k
          ≤ |(c i k - c j k) * wSub ⟨(i, j), hij⟩ k| := le_abs_self _
        _ = |c i k - c j k| * |wSub ⟨(i, j), hij⟩ k| := abs_mul _ _
        _ ≤ (2 * eps) * (2 * (αDef i j + αDef k i + βDef i j + βDef j k)) :=
            mul_le_mul hDiffLe hPinch (abs_nonneg _) (by linarith only [hEpsNonneg])
        _ = 4 * eps * (αDef i j + αDef k i + βDef i j + βDef j k) := by ring
    have hOffSum := Finset.sum_le_sum hEachOff
    rw [← Finset.mul_sum] at hOffSum
    linarith only [hFirstGe, hSecondGe, hDefId, hOffSum]
  have hTotalSum :=
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ.erase i) fun j hj =>
        hPairIneq i j (Finset.ne_of_mem_erase hj).symm
  let totalDef : ℝ := ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (αDef i j + βDef i j)
  have hTotalDefNonneg : 0 ≤ totalDef :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (hαβNonneg i j).1 (hαβNonneg i j).2
  have hEraseZero : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have hEraseOne : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have hEraseTwo : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have hEraseThree : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  have hSumTwelve : ∀ f : Fin 4 → Fin 4 → ℝ,
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, f i j) =
        f 0 1 + f 0 2 + f 0 3 + f 1 0 + f 1 2 + f 1 3 +
        f 2 0 + f 2 1 + f 2 3 + f 3 0 + f 3 1 + f 3 2 := by
    intro f
    rw [Fin.sum_univ_four, hEraseZero, hEraseOne, hEraseTwo, hEraseThree]
    simp
    ring
  have hRhsEq : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      4 * eps * ∑ k ∈ (Finset.univ.erase i).erase j,
        (αDef i j + αDef k i + βDef i j + βDef j k)) = 16 * eps * totalDef := by
    dsimp [totalDef]
    rw [hSumTwelve, hSumTwelve]
    have hEZeroOne : ((Finset.univ.erase (0 : Fin 4)).erase 1) = {2, 3} := by decide
    have hEZeroTwo : ((Finset.univ.erase (0 : Fin 4)).erase 2) = {1, 3} := by decide
    have hEZeroThree : ((Finset.univ.erase (0 : Fin 4)).erase 3) = {1, 2} := by decide
    have hEOneZero : ((Finset.univ.erase (1 : Fin 4)).erase 0) = {2, 3} := by decide
    have hEOneTwo : ((Finset.univ.erase (1 : Fin 4)).erase 2) = {0, 3} := by decide
    have hEOneThree : ((Finset.univ.erase (1 : Fin 4)).erase 3) = {0, 2} := by decide
    have hETwoZero : ((Finset.univ.erase (2 : Fin 4)).erase 0) = {1, 3} := by decide
    have hETwoOne : ((Finset.univ.erase (2 : Fin 4)).erase 1) = {0, 3} := by decide
    have hETwoThree : ((Finset.univ.erase (2 : Fin 4)).erase 3) = {0, 1} := by decide
    have hEThreeZero : ((Finset.univ.erase (3 : Fin 4)).erase 0) = {1, 2} := by decide
    have hEThreeOne : ((Finset.univ.erase (3 : Fin 4)).erase 1) = {0, 2} := by decide
    have hEThreeTwo : ((Finset.univ.erase (3 : Fin 4)).erase 2) = {0, 1} := by decide
    rw [hEZeroOne, hEZeroTwo, hEZeroThree, hEOneZero, hEOneTwo, hEOneThree,
        hETwoZero, hETwoOne, hETwoThree, hEThreeZero, hEThreeOne, hEThreeTwo]
    simp
    ring
  have hLhsEq : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      ((1 / 2 - eps) * (αDef i j + βDef i j) + (c i j + c j i - 1))) =
      (1 / 2 - eps) * totalDef +
        2 * ((∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, c i j) - 6) := by
    dsimp [totalDef]
    rw [hSumTwelve, hSumTwelve, hSumTwelve]
    ring
  rw [hLhsEq, hRhsEq] at hTotalSum
  have hSlackNonneg : 0 ≤ (1 / 2 - 17 * eps) * totalDef :=
    mul_nonneg (by linarith only [hEpsBound]) hTotalDefNonneg
  linarith only [hTotalSum, hSlackNonneg]

/-- Contrapositive form: any off-diagonal contact sum exceeding `6` inside `|c p q - 1/2| ≤ eps`
(`34 * eps ≤ 1`) refutes `HasSubcaseTwoBPolarCertificate c`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_offDiag_sum_gt_six
    {c : Fin 4 → (Fin 4 → ℝ)} {eps : ℝ}
    (hEpsNonneg : 0 ≤ eps) (hEpsBound : 34 * eps ≤ 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ eps)
    (hSumGt : 6 < ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, c i j) :
    ¬ HasSubcaseTwoBPolarCertificate c := fun hCert =>
  not_le.mpr hSumGt (polar_total_offDiag_sum_le_six_near_midpoint hEpsNonneg hEpsBound hCert hcMid)


/-! ## Section 3: `S_4`-Orbit Orthotope Illumination and Central Diagonal-Face Criterion -/

/-- **General `S_4`-Orbit Open-Orthotope Refutation of `HasSymmetricGroupPolarCertificate`**:
Whenever any `S_4`-permuted quarter-grid ray `c (σ i) + η • permutedQuarterDir σ c m` (`η > 0`)
enters the open orthotope `∏_r (weightedContactSum c γ r - γ r, weightedContactSum c γ r)` for
simplex weights `γ` (`∀ k, 0 ≤ γ k`, `∑ k, γ k = 1`), `HasSymmetricGroupPolarCertificate c` is
impossible — even without assuming convexity of `PointPool`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_orthotope_entry
    {c : Fin 4 → (Fin 4 → ℝ)} {σ : Equiv.Perm (Fin 4)} {i : Fin 4} {m : Fin 88}
    {γ : Fin 4 → ℝ} {η : ℝ}
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1) (hηPos : 0 < η)
    (hOpen : ∀ r : Fin 4,
      weightedContactSum c γ r - γ r < c (σ i) r + η * permutedQuarterDir σ c m r ∧
      c (σ i) r + η * permutedQuarterDir σ c m r < weightedContactSum c γ r) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, _, hChords, _, _, _, _, hPermBlocks⟩
  obtain ⟨u, _, yMin, _, huSup, huDir, huWidth⟩ := hPermBlocks σ i m
  let halfSpace : Set (Fin 4 → ℝ) :=
    {x : Fin 4 → ℝ | (∑ k : Fin 4, u k * x k) ≤ ∑ k : Fin 4, u k * c (σ i) k}
  have hConvHalf : Convex ℝ halfSpace := by
    intro x hx y hy a b ha hb hab
    dsimp [halfSpace] at hx hy ⊢
    have hLin : (∑ k : Fin 4, u k * (a * x k + b * y k)) =
        a * (∑ k : Fin 4, u k * x k) + b * (∑ k : Fin 4, u k * y k) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hLin]
    have hA : a * (∑ k : Fin 4, u k * x k) ≤ a * (∑ k : Fin 4, u k * c (σ i) k) :=
      mul_le_mul_of_nonneg_left hx ha
    have hB : b * (∑ k : Fin 4, u k * y k) ≤ b * (∑ k : Fin 4, u k * c (σ i) k) :=
      mul_le_mul_of_nonneg_left hy hb
    have hTarget : (a + b) * (∑ k : Fin 4, u k * c (σ i) k) =
        ∑ k : Fin 4, u k * c (σ i) k := by rw [hab, one_mul]
    linarith only [hA, hB, hTarget]
  let zRay : Fin 4 → ℝ := fun r => c (σ i) r + η * permutedQuarterDir σ c m r
  have hzInt : zRay ∈ interior halfSpace :=
    chordHull_orthotope_mem_interior hConvHalf
      (fun k => huSup (c k) (hChords k).1)
      (fun k => huSup (c k - stdBasis k) (hChords k).2)
      hγNonneg hγSum hOpen
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hzInt
  obtain ⟨ρ, hρPos, hBall⟩ := hzInt
  have hzGe : (∑ k : Fin 4, u k * c (σ i) k) ≤ ∑ k : Fin 4, u k * zRay k := by
    have hSplit : (∑ k : Fin 4, u k * zRay k) =
        (∑ k : Fin 4, u k * c (σ i) k) + η * ∑ k : Fin 4, u k * permutedQuarterDir σ c m k := by
      dsimp [zRay]
      simp only [Fin.sum_univ_four]
      ring
    have hProdNonneg : 0 ≤ η * ∑ k : Fin 4, u k * permutedQuarterDir σ c m k :=
      mul_nonneg (le_of_lt hηPos) huDir
    linarith only [hSplit, hProdNonneg]
  have huZero : ∀ r : Fin 4, u r = 0 := by
    intro r
    let stepSign : ℝ := if 0 ≤ u r then ρ / 2 else -(ρ / 2)
    have hStepNorm : ‖stepSign • stdBasis r‖ < ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hBasisNorm : ‖stdBasis r‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; dsimp [stdBasis]; split_ifs <;> norm_num
      have hStepAbs : |stepSign| = ρ / 2 := by
        dsimp [stepSign]
        split_ifs <;> simp [abs_of_pos (half_pos hρPos)]
      rw [hStepAbs]
      nlinarith only [hρPos, hBasisNorm, norm_nonneg (stdBasis r)]
    have hPertMem : zRay + stepSign • stdBasis r ∈ halfSpace := by
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hStepNorm
    dsimp [halfSpace] at hPertMem
    have hPertExpand : (∑ k : Fin 4, u k * (zRay k + stepSign * stdBasis r k)) =
        (∑ k : Fin 4, u k * zRay k) + (ρ / 2) * |u r| := by
      have hProd : u r * stepSign = (ρ / 2) * |u r| := by
        dsimp [stepSign]
        split_ifs with hNonneg
        · rw [abs_of_nonneg hNonneg]; ring
        · rw [abs_of_neg (not_le.mp hNonneg)]; ring
      have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
      rcases hrCases with rfl | rfl | rfl | rfl <;>
        { simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hProd ⊢
          norm_num
          linarith [hProd] }
    rw [hPertExpand] at hPertMem
    have hAbsNonpos : (ρ / 2) * |u r| ≤ 0 := by linarith only [hPertMem, hzGe]
    have hAbsZero : |u r| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hAbsNonpos (half_pos hρPos)) (abs_nonneg _)
    exact abs_eq_zero.mp hAbsZero
  have hZeroWidth : (∑ k : Fin 4, u k * (c (σ i) k - yMin k)) = 0 := by
    simp [huZero]
  linarith only [huWidth, hZeroWidth]

/-- Box index in `Fin 88` of the prototype central diagonal-face box
`[1/4, 3/4] × [1, 1] × [1/4, 3/4] × [0, 0]`, whose `S_4` orbit produces all `12` asymmetric
chord-targeting central diagonal-face boxes `B(p, q; v_r = 1, v_s = 0)`. -/
def centralDiagFaceBoxIndex : Fin 88 :=
  indexToFin88 (.diagFace 0 true false)

/-- Explicit closed-form direction of `centralDiagFaceBoxIndex`. -/
theorem contactQuarterDir_centralDiagFace {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ j : Fin 4, c j j = 1) :
    contactQuarterDir c centralDiagFaceBoxIndex 0 = (1 / 2 : ℝ) * (c 2 0 - 1 / 2) ∧
    contactQuarterDir c centralDiagFaceBoxIndex 1 = (1 / 2 : ℝ) * (c 0 1 + c 2 1) - 1 ∧
    contactQuarterDir c centralDiagFaceBoxIndex 2 = (1 / 2 : ℝ) * (c 0 2 - 1 / 2) ∧
    contactQuarterDir c centralDiagFaceBoxIndex 3 = (1 / 2 : ℝ) * (c 0 3 + c 2 3) := by
  have hZ := hcTop 0
  have hTw := hcTop 2
  dsimp [contactQuarterDir, centralDiagFaceBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, endPtSeg, stdBasis]
  norm_num
  refine ⟨by linarith [hZ], by ring, by linarith [hTw], by ring⟩

/-- **`S_4`-Permuted Central Diagonal-Face Illumination & `H_4 ≤ 91` Criterion**:
For any permutation `σ : Equiv.Perm (Fin 4)` (selecting active central axes `p = σ 0, q = σ 2`,
source contact `r = σ 1`, and opposite target chord `s = σ 3`), simplex weights `γ`, and step
`η > 0` entering `∏_k (weightedContactSum c γ k - γ k, weightedContactSum c γ k)`, `K` is
unconditionally covered by `91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_permuted_central_diagFace
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    {σ : Equiv.Perm (Fin 4)} {γ : Fin 4 → ℝ} {η : ℝ}
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1) (hηPos : 0 < η)
    (hOpen : ∀ r : Fin 4,
      weightedContactSum c γ r - γ r <
        c (σ 1) r + η * permutedQuarterDir σ c centralDiagFaceBoxIndex r ∧
      c (σ 1) r + η * permutedQuarterDir σ c centralDiagFaceBoxIndex r <
        weightedContactSum c γ r) :
    CoveredBySmallerHomothets K 91 := by
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  have hIllum : Illuminates K (permutedQuarterDir σ c centralDiagFaceBoxIndex) (c (σ 1)) :=
    ⟨η, hηPos, chordHull_orthotope_mem_interior hconv hcMem hcSubMem hγNonneg hγSum hOpen⟩
  exact coveredBySmallerHomothets_ninety_one_of_permuted_free_tip
    hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hIllum


/-! ## Section 4: `Q_K`-Truncated and Multi-Round Pinched 12D Open Midpoint Hypercube (`< 1 / 256`) -/

private lemma refine_pair_deficits_at_wide_mid
    {c : Fin 4 → (Fin 4 → ℝ)} {oPrev : ℝ} (_hoPrev : 0 ≤ oPrev)
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 256 : ℝ))
    {i j : Fin 4} (hij : i ≠ j) {w : Fin 4 → ℝ}
    (hwSelf : (∀ r : Fin 4, |w r| ≤ 1) ∧ (0 ≤ w i ∧ w i ≤ 1) ∧ (-1 ≤ w j ∧ w j ≤ 0))
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1)
    (hwOff : ∀ k ∈ (Finset.univ.erase i).erase j, |w k| ≤ oPrev) :
    (1 - w i) + (1 + w j) ≤ (2 + 4 * oPrev) / 127 := by
  have hDefId := polar_pair_deficit_identity hcTop hij hwPair
  have hJI := abs_le.mp (hcMid j i hij)
  have hIJ := abs_le.mp (hcMid i j hij.symm)
  have hFirstGe : (127 / 256 : ℝ) * (1 - w i) ≤ (1 - c j i) * (1 - w i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hJI.2]) (by linarith only [hwSelf.2.1.2])
  have hSecondGe : (127 / 256 : ℝ) * (1 + w j) ≤ (1 - c i j) * (1 + w j) :=
    mul_le_mul_of_nonneg_right (by linarith only [hIJ.2]) (by linarith only [hwSelf.2.2.1])
  have hEachOff : ∀ k ∈ (Finset.univ.erase i).erase j,
      (c i k - c j k) * w k ≤ (1 / 128 : ℝ) * oPrev := by
    intro k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    have hDiffLe : |c i k - c j k| ≤ (1 / 128 : ℝ) := by
      calc |c i k - c j k|
          = |(c i k - 1 / 2) - (c j k - 1 / 2)| := by ring_nf
        _ ≤ |c i k - 1 / 2| + |c j k - 1 / 2| := abs_sub _ _
        _ ≤ (1 / 128 : ℝ) := by linarith only [hcMid i k hki, hcMid j k hkj]
    calc (c i k - c j k) * w k
        ≤ |(c i k - c j k) * w k| := le_abs_self _
      _ = |c i k - c j k| * |w k| := abs_mul _ _
      _ ≤ (1 / 128 : ℝ) * oPrev :=
          mul_le_mul hDiffLe (hwOff k hkMem) (abs_nonneg _) (by norm_num)
  have hSumOff := Finset.sum_le_sum hEachOff
  have hCardTwo : ((Finset.univ.erase i).erase j).card = 2 := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [Finset.sum_const, hCardTwo] at hSumOff
  norm_num at hSumOff
  linarith only [hDefId, hFirstGe, hSecondGe, hJI.1, hIJ.1, hSumOff]

private theorem wide_mid_pinched_pair_family
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 256 : ℝ))
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ i j : Fin 4, i ≠ j →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    ∃ (wZeroOne wZeroTwo wZeroThree : Fin 4 → ℝ),
      wZeroOne ∈ PolarPool ∧ wZeroTwo ∈ PolarPool ∧ wZeroThree ∈ PolarPool ∧
      (∑ k : Fin 4, wZeroOne k * (c 0 k - c 1 k)) = 1 ∧
      (∑ k : Fin 4, wZeroTwo k * (c 0 k - c 2 k)) = 1 ∧
      (∑ k : Fin 4, wZeroThree k * (c 0 k - c 3 k)) = 1 ∧
      ((49 / 50 : ℝ) ≤ wZeroOne 0 ∧ wZeroOne 0 ≤ 1 ∧
       -1 ≤ wZeroOne 1 ∧ wZeroOne 1 ≤ -(49 / 50 : ℝ) ∧
       |wZeroOne 2| ≤ (1 / 23 : ℝ) ∧ |wZeroOne 3| ≤ (1 / 23 : ℝ)) ∧
      ((49 / 50 : ℝ) ≤ wZeroTwo 0 ∧ wZeroTwo 0 ≤ 1 ∧
       |wZeroTwo 1| ≤ (1 / 23 : ℝ) ∧
       -1 ≤ wZeroTwo 2 ∧ wZeroTwo 2 ≤ -(49 / 50 : ℝ) ∧
       |wZeroTwo 3| ≤ (1 / 23 : ℝ)) ∧
      ((49 / 50 : ℝ) ≤ wZeroThree 0 ∧ wZeroThree 0 ≤ 1 ∧
       |wZeroThree 1| ≤ (1 / 23 : ℝ) ∧ |wZeroThree 2| ≤ (1 / 23 : ℝ) ∧
       -1 ≤ wZeroThree 3 ∧ wZeroThree 3 ≤ -(49 / 50 : ℝ)) := by
  have hChoice : ∀ p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2},
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p.1.1 k - c p.1.2 k)) = 1 :=
    fun p => hPairs p.1.1 p.1.2 p.2
  choose wSub hwSubMem hwSubEq using hChoice
  have hwSelf : ∀ (p q : Fin 4) (hpq : p ≠ q),
      (∀ r : Fin 4, |wSub ⟨(p, q), hpq⟩ r| ≤ 1) ∧
      (0 ≤ wSub ⟨(p, q), hpq⟩ p ∧ wSub ⟨(p, q), hpq⟩ p ≤ 1) ∧
      (-1 ≤ wSub ⟨(p, q), hpq⟩ q ∧ wSub ⟨(p, q), hpq⟩ q ≤ 0) :=
    fun p q hpq => polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(p, q), hpq⟩)
      (hwSubEq ⟨(p, q), hpq⟩)
  -- Round 1: `o_zero = 1` -> `d_one = 6 / 127` -> `o_one = 1 / 9`.
  have hdOne : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (6 / 127 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (6 / 127 : ℝ) := by
    intro p q hpq
    have hSum := refine_pair_deficits_at_wide_mid zero_le_one hcTop hcMid hpq
      (hwSelf p q hpq) (hwSubEq ⟨(p, q), hpq⟩) (fun k _ => (hwSelf p q hpq).1 k)
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hSum, hB], by linarith only [hSum, hA]⟩
  have hoOne : ∀ (i j : Fin 4) (hij : i ≠ j),
      ∀ k ∈ (Finset.univ.erase i).erase j, |wSub ⟨(i, j), hij⟩ k| ≤ (1 / 9 : ℝ) := by
    intro i j hij k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors
      (by norm_num : (0 : ℝ) < 15 / 16)
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hdOne j k hkj.symm).1], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hdOne k i hki).2]⟩
      (hwSelf k i hki).2.1
      (polar_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (polar_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    rw [abs_le]
    exact ⟨by linarith only [hLo, (hdOne i j hij).2, (hdOne j k hkj.symm).2],
           by linarith only [hHi, (hdOne i j hij).1, (hdOne k i hki).1]⟩
  -- Round 2: `o_one = 1 / 9` -> `d_two = 1 / 50` -> `o_two = 1 / 23`.
  have hdTwo : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (1 / 50 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (1 / 50 : ℝ) := by
    intro p q hpq
    have hSum := refine_pair_deficits_at_wide_mid (by norm_num) hcTop hcMid hpq
      (hwSelf p q hpq) (hwSubEq ⟨(p, q), hpq⟩) (hoOne p q hpq)
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hSum, hB], by linarith only [hSum, hA]⟩
  have hoTwo : ∀ (i j : Fin 4) (hij : i ≠ j),
      ∀ k ∈ (Finset.univ.erase i).erase j, |wSub ⟨(i, j), hij⟩ k| ≤ (1 / 23 : ℝ) := by
    intro i j hij k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors
      (by norm_num : (0 : ℝ) < 15 / 16)
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hdTwo j k hkj.symm).1], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hdTwo k i hki).2]⟩
      (hwSelf k i hki).2.1
      (polar_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (polar_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    rw [abs_le]
    exact ⟨by linarith only [hLo, (hdTwo i j hij).2, (hdTwo j k hkj.symm).2],
           by linarith only [hHi, (hdTwo i j hij).1, (hdTwo k i hki).1]⟩
  refine ⟨wSub ⟨(0, 1), by decide⟩, wSub ⟨(0, 2), by decide⟩, wSub ⟨(0, 3), by decide⟩,
    hwSubMem _, hwSubMem _, hwSubMem _, hwSubEq _, hwSubEq _, hwSubEq _,
    ⟨by linarith only [(hdTwo 0 1 (by decide)).1], (hwSelf 0 1 (by decide)).2.1.2,
     (hwSelf 0 1 (by decide)).2.2.1, by linarith only [(hdTwo 0 1 (by decide)).2],
     hoTwo 0 1 (by decide) 2 (by decide), hoTwo 0 1 (by decide) 3 (by decide)⟩,
    ⟨by linarith only [(hdTwo 0 2 (by decide)).1], (hwSelf 0 2 (by decide)).2.1.2,
     hoTwo 0 2 (by decide) 1 (by decide),
     (hwSelf 0 2 (by decide)).2.2.1, by linarith only [(hdTwo 0 2 (by decide)).2],
     hoTwo 0 2 (by decide) 3 (by decide)⟩,
    ⟨by linarith only [(hdTwo 0 3 (by decide)).1], (hwSelf 0 3 (by decide)).2.1.2,
     hoTwo 0 3 (by decide) 1 (by decide), hoTwo 0 3 (by decide) 2 (by decide),
     (hwSelf 0 3 (by decide)).2.2.1, by linarith only [(hdTwo 0 3 (by decide)).2]⟩⟩

private lemma triple_prod_ge_cube {x y z : ℝ}
    (hx : (49 / 50 : ℝ) ≤ x) (hy : (49 / 50 : ℝ) ≤ y) (hz : (49 / 50 : ℝ) ≤ z) :
    (117649 / 125000 : ℝ) ≤ x * y * z := by
  have hxy : (49 / 50 : ℝ) * (49 / 50 : ℝ) ≤ x * y :=
    mul_le_mul hx hy (by norm_num) (by linarith only [hx])
  have hxyz : ((49 / 50 : ℝ) * (49 / 50 : ℝ)) * (49 / 50 : ℝ) ≤ (x * y) * z :=
    mul_le_mul hxy hz (by norm_num) (by linarith only [hxy])
  linarith only [hxyz]

private lemma triple_prod_abs_two_small {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ (1 / 23 : ℝ)) (hz : |z| ≤ (1 / 23 : ℝ)) :
    |x * y * z| ≤ (1 / 529 : ℝ) := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 * (1 / 23 : ℝ) :=
    mul_le_mul hx hy (abs_nonneg _) zero_le_one
  have hxyz : (|x| * |y|) * |z| ≤ (1 * (1 / 23 : ℝ)) * (1 / 23 : ℝ) :=
    mul_le_mul hxy hz (abs_nonneg _) (by norm_num)
  linarith only [hxyz]

private lemma triple_prod_abs_one_small {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ (1 / 23 : ℝ)) (hz : |z| ≤ 1) :
    |x * y * z| ≤ (1 / 23 : ℝ) := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 * (1 / 23 : ℝ) :=
    mul_le_mul hx hy (abs_nonneg _) zero_le_one
  have hxyz : (|x| * |y|) * |z| ≤ (1 * (1 / 23 : ℝ)) * 1 :=
    mul_le_mul hxy hz (abs_nonneg _) (by norm_num)
  linarith only [hxyz]

private lemma detThreeColsAux_diag_pos_ge {rA rB rC : Fin 4 → ℝ}
    (hAOne : (49 / 50 : ℝ) ≤ rA 1 ∧ rA 1 ≤ 1)
    (hATwo : |rA 2| ≤ (1 / 23 : ℝ)) (hAThree : |rA 3| ≤ (1 / 23 : ℝ))
    (hBOne : |rB 1| ≤ (1 / 23 : ℝ))
    (hBTwo : (49 / 50 : ℝ) ≤ rB 2 ∧ rB 2 ≤ 1) (hBThree : |rB 3| ≤ (1 / 23 : ℝ))
    (hCOne : |rC 1| ≤ (1 / 23 : ℝ)) (hCTwo : |rC 2| ≤ (1 / 23 : ℝ))
    (hCThree : (49 / 50 : ℝ) ≤ rC 3 ∧ rC 3 ≤ 1) :
    (5 / 6 : ℝ) ≤ detThreeColsAux 1 2 3 rA rB rC := by
  have hMain := triple_prod_ge_cube hAOne.1 hBTwo.1 hCThree.1
  have hAOneAbs : |rA 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hAOne.1], hAOne.2⟩
  have hBTwoAbs : |rB 2| ≤ 1 := abs_le.mpr ⟨by linarith only [hBTwo.1], hBTwo.2⟩
  have hCThreeAbs : |rC 3| ≤ 1 := abs_le.mpr ⟨by linarith only [hCThree.1], hCThree.2⟩
  have hCOneOne : |rC 1| ≤ 1 := le_trans hCOne (by norm_num)
  have hTFirst := (abs_le.mp (triple_prod_abs_two_small hCOneOne hATwo hBThree)).1
  have hTSecond := (abs_le.mp (triple_prod_abs_two_small (le_trans hCTwo (by norm_num)) hAThree hBOne)).1
  have hTThird := (abs_le.mp (triple_prod_abs_two_small hAOneAbs hBThree hCTwo)).2
  have hTFourth := (abs_le.mp (triple_prod_abs_two_small hCThreeAbs hATwo hBOne)).2
  have hTFifth := (abs_le.mp (triple_prod_abs_two_small hBTwoAbs hAThree hCOne)).2
  dsimp [detThreeColsAux]
  linarith

private lemma detThreeColsAux_lead_neg_le {colQ colR : Fin 4} {vLead vSecond vThird : Fin 4 → ℝ}
    (hLeadZero : -1 ≤ vLead 0 ∧ vLead 0 ≤ -(49 / 50 : ℝ))
    (hLeadQ : |vLead colQ| ≤ (1 / 23 : ℝ)) (hLeadR : |vLead colR| ≤ (1 / 23 : ℝ))
    (hSecZero : |vSecond 0| ≤ 1)
    (hSecQ : (49 / 50 : ℝ) ≤ vSecond colQ ∧ vSecond colQ ≤ 1)
    (hSecR : |vSecond colR| ≤ (1 / 23 : ℝ))
    (hThirdZero : |vThird 0| ≤ 1)
    (hThirdQ : |vThird colQ| ≤ (1 / 23 : ℝ))
    (hThirdR : (49 / 50 : ℝ) ≤ vThird colR ∧ vThird colR ≤ 1) :
    detThreeColsAux 0 colQ colR vLead vSecond vThird ≤ -(5 / 6 : ℝ) := by
  have hMain := triple_prod_ge_cube (x := -vLead 0) (by linarith only [hLeadZero.2]) hSecQ.1 hThirdR.1
  have hMainNeg : vLead 0 * vSecond colQ * vThird colR ≤ -(117649 / 125000 : ℝ) := by
    linarith only [hMain]
  have hLeadAbs : |vLead 0| ≤ 1 := abs_le.mpr ⟨hLeadZero.1, by linarith only [hLeadZero.2]⟩
  have hSecQAbs : |vSecond colQ| ≤ 1 := abs_le.mpr ⟨by linarith only [hSecQ.1], hSecQ.2⟩
  have hThirdRAbs : |vThird colR| ≤ 1 := abs_le.mpr ⟨by linarith only [hThirdR.1], hThirdR.2⟩
  have hTFirst := (abs_le.mp (triple_prod_abs_two_small hThirdZero hLeadQ hSecR)).2
  have hTSecond := (abs_le.mp (triple_prod_abs_two_small hSecZero hLeadR hThirdQ)).2
  have hTThird := (abs_le.mp (triple_prod_abs_two_small hLeadAbs hSecR hThirdQ)).1
  have hTFourth := (abs_le.mp (triple_prod_abs_one_small hSecZero hLeadQ hThirdRAbs)).1
  have hTFifth := (abs_le.mp (triple_prod_abs_one_small hSecQAbs hLeadR hThirdZero)).1
  dsimp [detThreeColsAux]
  linarith

private lemma abs_det_neg_first (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![-rA, rB, rC, rD]).det| = |(Matrix.of ![rA, rB, rC, rD]).det| := by
  rw [det_four_rows_eq_aux, det_four_rows_eq_aux, ← abs_neg]
  congr 1; dsimp [detThreeColsAux, Pi.neg_apply]; ring

private lemma abs_det_neg_second (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![rA, -rB, rC, rD]).det| = |(Matrix.of ![rA, rB, rC, rD]).det| := by
  rw [det_four_rows_eq_aux, det_four_rows_eq_aux, ← abs_neg]
  congr 1; dsimp [detThreeColsAux, Pi.neg_apply]; ring

private lemma abs_det_neg_third (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![rA, rB, -rC, rD]).det| = |(Matrix.of ![rA, rB, rC, rD]).det| := by
  rw [det_four_rows_eq_aux, det_four_rows_eq_aux, ← abs_neg]
  congr 1; dsimp [detThreeColsAux, Pi.neg_apply]; ring

private lemma abs_det_sign_rows (sOne sTwo sThree : Bool) (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![if sOne then -rA else rA,
                  if sTwo then -rB else rB,
                  if sThree then -rC else rC, rD]).det| =
      |(Matrix.of ![rA, rB, rC, rD]).det| := by
  have hOne : |(Matrix.of ![if sOne then -rA else rA,
                            if sTwo then -rB else rB,
                            if sThree then -rC else rC, rD]).det| =
              |(Matrix.of ![rA,
                            if sTwo then -rB else rB,
                            if sThree then -rC else rC, rD]).det| := by
    cases sOne; rfl; exact abs_det_neg_first _ _ _ _
  have hTwo : |(Matrix.of ![rA,
                            if sTwo then -rB else rB,
                            if sThree then -rC else rC, rD]).det| =
              |(Matrix.of ![rA, rB,
                            if sThree then -rC else rC, rD]).det| := by
    cases sTwo; rfl; exact abs_det_neg_second _ _ _ _
  have hThree : |(Matrix.of ![rA, rB,
                              if sThree then -rC else rC, rD]).det| =
                |(Matrix.of ![rA, rB, rC, rD]).det| := by
    cases sThree; rfl; exact abs_det_neg_third _ _ _ _
  exact (hOne.trans hTwo).trans hThree

private theorem active_positive_sum_le_six_fifths
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {wZeroOne wZeroTwo wZeroThree u : Fin 4 → ℝ}
    (hwMemOne : wZeroOne ∈ PolarPool) (hwMemTwo : wZeroTwo ∈ PolarPool)
    (hwMemThree : wZeroThree ∈ PolarPool) (huMem : u ∈ PolarPool)
    (huZero : 0 ≤ u 0)
    (hBOne : (49 / 50 : ℝ) ≤ wZeroOne 0 ∧ wZeroOne 0 ≤ 1 ∧
      -1 ≤ wZeroOne 1 ∧ wZeroOne 1 ≤ -(49 / 50 : ℝ) ∧
      |wZeroOne 2| ≤ (1 / 23 : ℝ) ∧ |wZeroOne 3| ≤ (1 / 23 : ℝ))
    (hBTwo : (49 / 50 : ℝ) ≤ wZeroTwo 0 ∧ wZeroTwo 0 ≤ 1 ∧
      |wZeroTwo 1| ≤ (1 / 23 : ℝ) ∧
      -1 ≤ wZeroTwo 2 ∧ wZeroTwo 2 ≤ -(49 / 50 : ℝ) ∧
      |wZeroTwo 3| ≤ (1 / 23 : ℝ))
    (hBThree : (49 / 50 : ℝ) ≤ wZeroThree 0 ∧ wZeroThree 0 ≤ 1 ∧
      |wZeroThree 1| ≤ (1 / 23 : ℝ) ∧ |wZeroThree 2| ≤ (1 / 23 : ℝ) ∧
      -1 ≤ wZeroThree 3 ∧ wZeroThree 3 ≤ -(49 / 50 : ℝ)) :
    u 0 + max (u 1) 0 + max (u 2) 0 + max (u 3) 0 ≤ (6 / 5 : ℝ) := by
  let origOne : Fin 4 → ℝ := if 0 ≤ u 1 then wZeroOne else stdBasis 1
  let origTwo : Fin 4 → ℝ := if 0 ≤ u 2 then wZeroTwo else stdBasis 2
  let origThree : Fin 4 → ℝ := if 0 ≤ u 3 then wZeroThree else stdBasis 3
  let unitOne : Fin 4 → ℝ := if decide (0 ≤ u 1) then -origOne else origOne
  let unitTwo : Fin 4 → ℝ := if decide (0 ≤ u 2) then -origTwo else origTwo
  let unitThree : Fin 4 → ℝ := if decide (0 ≤ u 3) then -origThree else origThree
  have hDetOrig : |(Matrix.of ![origOne, origTwo, origThree, u]).det| ≤ 1 := by
    refine hMaxDet ![origOne, origTwo, origThree, u] fun idx => ?_
    fin_cases idx
    · dsimp [origOne]; split_ifs; exact hwMemOne; exact hBasis 1
    · dsimp [origTwo]; split_ifs; exact hwMemTwo; exact hBasis 2
    · dsimp [origThree]; split_ifs; exact hwMemThree; exact hBasis 3
    · exact huMem
  have hDetUnit : |(Matrix.of ![unitOne, unitTwo, unitThree, u]).det| ≤ 1 := by
    dsimp [unitOne, unitTwo, unitThree]
    rwa [abs_det_sign_rows (decide (0 ≤ u 1)) (decide (0 ≤ u 2)) (decide (0 ≤ u 3))]
  have hUOneBounds : |unitOne 0| ≤ 1 ∧ ((49 / 50 : ℝ) ≤ unitOne 1 ∧ unitOne 1 ≤ 1) ∧
      |unitOne 2| ≤ (1 / 23 : ℝ) ∧ |unitOne 3| ≤ (1 / 23 : ℝ) := by
    dsimp [unitOne, origOne]
    by_cases hP : 0 ≤ u 1
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨abs_le.mpr ⟨by linarith only [hBOne.1], hBOne.2.1⟩,
        ⟨by linarith only [hBOne.2.2.2.1], by linarith only [hBOne.2.2.1]⟩,
        hBOne.2.2.2.2.1, hBOne.2.2.2.2.2⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      norm_num
  have hUTwoBounds : |unitTwo 0| ≤ 1 ∧ |unitTwo 1| ≤ (1 / 23 : ℝ) ∧
      ((49 / 50 : ℝ) ≤ unitTwo 2 ∧ unitTwo 2 ≤ 1) ∧ |unitTwo 3| ≤ (1 / 23 : ℝ) := by
    dsimp [unitTwo, origTwo]
    by_cases hP : 0 ≤ u 2
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨abs_le.mpr ⟨by linarith only [hBTwo.1], hBTwo.2.1⟩, hBTwo.2.2.1,
        ⟨by linarith only [hBTwo.2.2.2.2.1], by linarith only [hBTwo.2.2.2.1]⟩, hBTwo.2.2.2.2.2⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      norm_num
  have hUThreeBounds : |unitThree 0| ≤ 1 ∧ |unitThree 1| ≤ (1 / 23 : ℝ) ∧
      |unitThree 2| ≤ (1 / 23 : ℝ) ∧ ((49 / 50 : ℝ) ≤ unitThree 3 ∧ unitThree 3 ≤ 1) := by
    dsimp [unitThree, origThree]
    by_cases hP : 0 ≤ u 3
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨abs_le.mpr ⟨by linarith only [hBThree.1], hBThree.2.1⟩,
        hBThree.2.2.1, hBThree.2.2.2.1,
        ⟨by linarith only [hBThree.2.2.2.2.2], by linarith only [hBThree.2.2.2.2.1]⟩⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      norm_num
  have hTermZero : -u 0 * detThreeColsAux 1 2 3 unitOne unitTwo unitThree ≤ -(5 / 6 : ℝ) * u 0 := by
    have hCof := detThreeColsAux_diag_pos_ge hUOneBounds.2.1 hUOneBounds.2.2.1 hUOneBounds.2.2.2
      hUTwoBounds.2.1 hUTwoBounds.2.2.1 hUTwoBounds.2.2.2
      hUThreeBounds.2.1 hUThreeBounds.2.2.1 hUThreeBounds.2.2.2
    nlinarith only [huZero, hCof]
  have hTermOne : u 1 * detThreeColsAux 0 2 3 unitOne unitTwo unitThree ≤
      -(5 / 6 : ℝ) * max (u 1) 0 := by
    by_cases hP : 0 ≤ u 1
    · have hLead : -1 ≤ unitOne 0 ∧ unitOne 0 ≤ -(49 / 50 : ℝ) := by
        dsimp [unitOne, origOne]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBOne.2.1, hBOne.1⟩
      have hCof := detThreeColsAux_lead_neg_le hLead hUOneBounds.2.2.1 hUOneBounds.2.2.2
        hUTwoBounds.1 hUTwoBounds.2.2.1 hUTwoBounds.2.2.2
        hUThreeBounds.1 hUThreeBounds.2.2.1 hUThreeBounds.2.2.2
      rw [max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqBasis : unitOne = stdBasis 1 := by
        dsimp [unitOne, origOne]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : detThreeColsAux 0 2 3 unitOne unitTwo unitThree = 0 := by
        rw [hEqBasis]; dsimp [detThreeColsAux, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hTermTwo : -u 2 * detThreeColsAux 0 1 3 unitOne unitTwo unitThree ≤
      -(5 / 6 : ℝ) * max (u 2) 0 := by
    by_cases hP : 0 ≤ u 2
    · have hLead : -1 ≤ unitTwo 0 ∧ unitTwo 0 ≤ -(49 / 50 : ℝ) := by
        dsimp [unitTwo, origTwo]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBTwo.2.1, hBTwo.1⟩
      have hSwap : detThreeColsAux 0 1 3 unitOne unitTwo unitThree =
          -detThreeColsAux 0 1 3 unitTwo unitOne unitThree := by
        dsimp [detThreeColsAux]; ring
      have hCof := detThreeColsAux_lead_neg_le hLead hUTwoBounds.2.1 hUTwoBounds.2.2.2
        hUOneBounds.1 hUOneBounds.2.1 hUOneBounds.2.2.2
        hUThreeBounds.1 hUThreeBounds.2.1 hUThreeBounds.2.2.2
      rw [hSwap, max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqBasis : unitTwo = stdBasis 2 := by
        dsimp [unitTwo, origTwo]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : detThreeColsAux 0 1 3 unitOne unitTwo unitThree = 0 := by
        rw [hEqBasis]; dsimp [detThreeColsAux, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hTermThree : u 3 * detThreeColsAux 0 1 2 unitOne unitTwo unitThree ≤
      -(5 / 6 : ℝ) * max (u 3) 0 := by
    by_cases hP : 0 ≤ u 3
    · have hLead : -1 ≤ unitThree 0 ∧ unitThree 0 ≤ -(49 / 50 : ℝ) := by
        dsimp [unitThree, origThree]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBThree.2.1, hBThree.1⟩
      have hCycle : detThreeColsAux 0 1 2 unitOne unitTwo unitThree =
          detThreeColsAux 0 1 2 unitThree unitOne unitTwo := by
        dsimp [detThreeColsAux]; ring
      have hCof := detThreeColsAux_lead_neg_le hLead hUThreeBounds.2.1 hUThreeBounds.2.2.1
        hUOneBounds.1 hUOneBounds.2.1 hUOneBounds.2.2.1
        hUTwoBounds.1 hUTwoBounds.2.1 hUTwoBounds.2.2.1
      rw [hCycle, max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqBasis : unitThree = stdBasis 3 := by
        dsimp [unitThree, origThree]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : detThreeColsAux 0 1 2 unitOne unitTwo unitThree = 0 := by
        rw [hEqBasis]; dsimp [detThreeColsAux, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hDetLower := (abs_le.mp hDetUnit).1
  rw [det_four_rows_eq_aux] at hDetLower
  linarith only [hDetLower, hTermZero, hTermOne, hTermTwo, hTermThree]

private lemma qk_witness_diff_le_at_wide_mid
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 256 : ℝ))
    {yMin w : Fin 4 → ℝ}
    (hyCube : ∀ k : Fin 4, 0 ≤ yMin k ∧ yMin k ≤ 1)
    {r : Fin 4} (hrZero : r ≠ 0)
    (hwTrunc : 0 ≤ ∑ k : Fin 4, w k * (yMin k - c r k))
    (hwZero : (49 / 50 : ℝ) ≤ w 0 ∧ w 0 ≤ 1)
    (hwR : -1 ≤ w r ∧ w r ≤ -(49 / 50 : ℝ))
    (hwOff : ∀ k : Fin 4, k ≠ 0 → k ≠ r → |w k| ≤ (1 / 23 : ℝ)) :
    yMin r - c 0 r ≤ yMin 0 + (1 / 15 : ℝ) := by
  have hZeroTerm : w 0 * (yMin 0 - c r 0) ≤ yMin 0 - (1 / 2 : ℝ) + (1 / 100 : ℝ) + (1 / 256 : ℝ) := by
    have hHyZero := hyCube 0
    have hDecomp : w 0 * (yMin 0 - c r 0) =
        (yMin 0 - 1 / 2) - (1 - w 0) * (yMin 0 - 1 / 2) + w 0 * (1 / 2 - c r 0) := by
      ring
    have hMidTerm : |(1 - w 0) * (yMin 0 - 1 / 2)| ≤ (1 / 50 : ℝ) * (1 / 2 : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [hwZero.2], by linarith only [hwZero.1]⟩)
        (abs_le.mpr ⟨by linarith only [hHyZero.1], by linarith only [hHyZero.2]⟩)
        (abs_nonneg _) (by norm_num)
    have hUpperThird : w 0 * (1 / 2 - c r 0) ≤ 1 * (1 / 256 : ℝ) := by
      have hAbs : |w 0 * (1 / 2 - c r 0)| ≤ 1 * (1 / 256 : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨by linarith only [hwZero.1], hwZero.2⟩)
          (by rw [abs_sub_comm]; exact hcMid r 0 hrZero.symm) (abs_nonneg _) zero_le_one
      exact (abs_le.mp hAbs).2
    linarith only [hDecomp, (abs_le.mp hMidTerm).1, hUpperThird]
  have hRTerm : w r * (yMin r - c r r) ≤ 1 - yMin r := by
    rw [hcTop r]
    have hHyR := hyCube r
    have hId : w r * (yMin r - 1) = (1 - yMin r) - (1 + w r) * (1 - yMin r) := by ring
    have hNonneg : 0 ≤ (1 + w r) * (1 - yMin r) :=
      mul_nonneg (by linarith only [hwR.1]) (by linarith only [hHyR.2])
    linarith only [hId, hNonneg]
  have hOffTerm : ∀ k : Fin 4, k ≠ 0 → k ≠ r →
      w k * (yMin k - c r k) ≤ (1 / 23 : ℝ) * (129 / 256 : ℝ) := by
    intro k hkZero hkr
    have hHyK := hyCube k
    have hCrK := abs_le.mp (hcMid r k hkr)
    have hDiffAbs : |yMin k - c r k| ≤ (129 / 256 : ℝ) :=
      abs_le.mpr ⟨by linarith only [hHyK.1, hCrK.2], by linarith only [hHyK.2, hCrK.1]⟩
    calc w k * (yMin k - c r k)
        ≤ |w k * (yMin k - c r k)| := le_abs_self _
      _ = |w k| * |yMin k - c r k| := abs_mul _ _
      _ ≤ (1 / 23 : ℝ) * (129 / 256 : ℝ) :=
          mul_le_mul (hwOff k hkZero hkr) hDiffAbs (abs_nonneg _) (by norm_num)
  have hCZeroR := abs_le.mp (hcMid 0 r hrZero)
  rw [Fin.sum_univ_four] at hwTrunc
  have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  rcases hrCases with rfl | rfl | rfl | rfl
  · exact False.elim (hrZero rfl)
  · have hTwo := hOffTerm 2 (by decide) (by decide)
    have hThree := hOffTerm 3 (by decide) (by decide)
    linarith only [hwTrunc, hZeroTerm, hRTerm, hTwo, hThree, hCZeroR.1]
  · have hOne := hOffTerm 1 (by decide) (by decide)
    have hThree := hOffTerm 3 (by decide) (by decide)
    linarith only [hwTrunc, hZeroTerm, hRTerm, hOne, hThree, hCZeroR.1]
  · have hOne := hOffTerm 1 (by decide) (by decide)
    have hTwo := hOffTerm 2 (by decide) (by decide)
    linarith only [hwTrunc, hZeroTerm, hRTerm, hOne, hTwo, hCZeroR.1]

private lemma wide_mid_blocker_basic_bounds
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 256 : ℝ))
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {u : Fin 4 → ℝ} (huPolar : u ∈ PolarPool)
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (huDir : 0 ≤ ∑ k : Fin 4,
      u k * contactQuarterDir c (cornerMaskOfFlags (fun k => decide (k = 0))) k) :
    (∀ k : Fin 4, |u k| ≤ 1) ∧
    0 ≤ u 0 ∧
    (∀ r : Fin 4, r ≠ 0 → |u r| ≤ u 0 + (3 / 64 : ℝ)) ∧
    -(1 / 32 : ℝ) ≤ -u 0 + u 1 + u 2 + u 3 := by
  have huAbs : ∀ k : Fin 4, |u k| ≤ 1 := by
    intro k
    have hPair := hPolar u huPolar (c k) (hChords k).1 (c k - stdBasis k) (hChords k).2
    have hSimp : (∑ r : Fin 4, u r * (c k r - (c k - stdBasis k) r)) = u k := by
      fin_cases k <;> simp [stdBasis]
    rwa [hSimp] at hPair
  have huZero : 0 ≤ u 0 := by
    have hBase := huSupport (c 0 - stdBasis 0) (hChords 0).2
    simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hBase
    norm_num at hBase
    linarith only [hBase]
  have huDom : ∀ r : Fin 4, r ≠ 0 → |u r| ≤ u 0 + (3 / 64 : ℝ) := by
    intro r hrZero
    have hUpperPt := huSupport (c r) (hChords r).1
    have hLowerPt := huSupport (c r - stdBasis r) (hChords r).2
    have hZAbs : |u 0 * c r 0 - u 0 / 2| ≤ (1 / 256 : ℝ) := by
      have hId : u 0 * c r 0 - u 0 / 2 = u 0 * (c r 0 - 1 / 2) := by ring
      rw [hId, abs_mul]
      calc |u 0| * |c r 0 - 1 / 2| ≤ 1 * (1 / 256 : ℝ) :=
          mul_le_mul (huAbs 0) (hcMid r 0 hrZero.symm) (abs_nonneg _) zero_le_one
        _ = (1 / 256 : ℝ) := one_mul _
    have hTAbs : |u r / 2 - u r * c 0 r| ≤ (1 / 256 : ℝ) := by
      have hId : u r / 2 - u r * c 0 r = -(u r * (c 0 r - 1 / 2)) := by ring
      rw [hId, abs_neg, abs_mul]
      calc |u r| * |c 0 r - 1 / 2| ≤ 1 * (1 / 256 : ℝ) :=
          mul_le_mul (huAbs r) (hcMid 0 r hrZero) (abs_nonneg _) zero_le_one
        _ = (1 / 256 : ℝ) := one_mul _
    have hRemProd : ∀ k : Fin 4, k ≠ 0 → k ≠ r → |u k * c r k - u k * c 0 k| ≤ (1 / 128 : ℝ) := by
      intro k hkZero hkr
      have hDiff : |c r k - c 0 k| ≤ (1 / 128 : ℝ) := by
        calc |c r k - c 0 k|
            = |(c r k - 1 / 2) - (c 0 k - 1 / 2)| := by ring_nf
          _ ≤ |c r k - 1 / 2| + |c 0 k - 1 / 2| := abs_sub _ _
          _ ≤ (1 / 128 : ℝ) := by linarith only [hcMid r k hkr, hcMid 0 k hkZero]
      have hSub : u k * c r k - u k * c 0 k = u k * (c r k - c 0 k) := by ring
      rw [hSub, abs_mul]
      calc |u k| * |c r k - c 0 k| ≤ 1 * (1 / 128 : ℝ) :=
          mul_le_mul (huAbs k) hDiff (abs_nonneg _) zero_le_one
        _ = (1 / 128 : ℝ) := one_mul _
    fin_cases r
    · exact False.elim (hrZero rfl)
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hA, _⟩ := abs_le.mp (hRemProd 2 (by decide) (by decide))
      obtain ⟨hB, _⟩ := abs_le.mp (hRemProd 3 (by decide) (by decide))
      obtain ⟨hZ, _⟩ := abs_le.mp hZAbs; obtain ⟨hT, _⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 1] at hUpperPt hLowerPt; norm_num at hUpperPt hLowerPt; rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZ, hT, hA, hB],
             by linarith only [hUpperPt, hZ, hT, hA, hB]⟩
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hA, _⟩ := abs_le.mp (hRemProd 1 (by decide) (by decide))
      obtain ⟨hB, _⟩ := abs_le.mp (hRemProd 3 (by decide) (by decide))
      obtain ⟨hZ, _⟩ := abs_le.mp hZAbs; obtain ⟨hT, _⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 2] at hUpperPt hLowerPt; norm_num at hUpperPt hLowerPt; rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZ, hT, hA, hB],
             by linarith only [hUpperPt, hZ, hT, hA, hB]⟩
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hA, _⟩ := abs_le.mp (hRemProd 1 (by decide) (by decide))
      obtain ⟨hB, _⟩ := abs_le.mp (hRemProd 2 (by decide) (by decide))
      obtain ⟨hZ, _⟩ := abs_le.mp hZAbs; obtain ⟨hT, _⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 3] at hUpperPt hLowerPt; norm_num at hUpperPt hLowerPt; rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZ, hT, hA, hB],
             by linarith only [hUpperPt, hZ, hT, hA, hB]⟩
  have hCent : ∀ r : Fin 4, |contactCentroid c r - 1 / 2| ≤ (3 / 1024 : ℝ) := by
    intro r
    fin_cases r
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 0]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 1 0 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 2 0 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 3 0 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 1]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 0 1 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 2 1 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 3 1 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 2]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 0 2 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 1 2 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 3 2 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 3]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 0 3 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 1 3 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 2 3 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
  have huCone : -(1 / 32 : ℝ) ≤ -u 0 + u 1 + u 2 + u 3 := by
    let flagZero : Fin 4 → Bool := fun k => decide (k = 0)
    have hTerm : ∀ r : Fin 4,
        u r * contactQuarterDir c (cornerMaskOfFlags flagZero) r ≤
          (3 / 1024 : ℝ) + u r * (1 / 2 - if flagZero r then 7 / 8 else 1 / 8) := by
      intro r
      have hP : |u r * (contactCentroid c r - 1 / 2)| ≤ (3 / 1024 : ℝ) := by
        rw [abs_mul]
        calc |u r| * |contactCentroid c r - 1 / 2| ≤ 1 * (3 / 1024 : ℝ) :=
            mul_le_mul (huAbs r) (hCent r) (abs_nonneg _) zero_le_one
          _ = (3 / 1024 : ℝ) := one_mul _
      have hEq : u r * contactQuarterDir c (cornerMaskOfFlags flagZero) r =
          u r * (contactCentroid c r - 1 / 2) +
          u r * (1 / 2 - if flagZero r then 7 / 8 else 1 / 8) := by
        rw [contactQuarterDir_cornerMask]; ring
      linarith only [(abs_le.mp hP).2, hEq]
    have hZ := hTerm 0; have hO := hTerm 1; have hTw := hTerm 2; have hTh := hTerm 3
    dsimp [flagZero] at hZ hO hTw hTh; norm_num at hZ hO hTw hTh
    rw [Fin.sum_univ_four] at huDir
    linarith only [huDir, hZ, hO, hTw, hTh]
  exact ⟨huAbs, huZero, huDom, huCone⟩

private lemma posPart_add_negPart (x : ℝ) :
    (0 ≤ x → max x 0 = x ∧ max (-x) 0 = 0) ∧
    (x ≤ 0 → max x 0 = 0 ∧ max (-x) 0 = -x) :=
  ⟨fun h => ⟨max_eq_left h, max_eq_right (by linarith only [h])⟩,
   fun h => ⟨max_eq_right h, max_eq_left (by linarith only [h])⟩⟩

private lemma wide_mid_four_var_small_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huZero : 0 ≤ uZero)
    (hDomOneLo : -(uZero + 3 / 64) ≤ uOne) (_hDomOneHi : uOne ≤ uZero + 3 / 64)
    (hDomTwoLo : -(uZero + 3 / 64) ≤ uTwo) (_hDomTwoHi : uTwo ≤ uZero + 3 / 64)
    (hDomThreeLo : -(uZero + 3 / 64) ≤ uThree) (_hDomThreeHi : uThree ≤ uZero + 3 / 64)
    (hCone : -(1 / 32 : ℝ) ≤ -uZero + uOne + uTwo + uThree)
    (hActive : uZero + max uOne 0 + max uTwo 0 + max uThree 0 ≤ (6 / 5 : ℝ))
    (hComb : 1 ≤ uZero +
      (129 / 256 : ℝ) * (max uOne 0 + max uTwo 0 + max uThree 0) +
      (1 / 3 : ℝ) * (max (-uOne) 0 + max (-uTwo) 0 + max (-uThree) 0)) :
    False := by
  rcases le_total 0 uOne with hOne | hOne
  · obtain ⟨pOne, nOne⟩ := (posPart_add_negPart uOne).1 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
  · obtain ⟨pOne, nOne⟩ := (posPart_add_negPart uOne).2 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith

private lemma wide_mid_four_var_large_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huZero : 0 ≤ uZero)
    (hDomOneLo : -(uZero + 3 / 64) ≤ uOne) (hDomOneHi : uOne ≤ uZero + 3 / 64)
    (hDomTwoLo : -(uZero + 3 / 64) ≤ uTwo) (hDomTwoHi : uTwo ≤ uZero + 3 / 64)
    (hDomThreeLo : -(uZero + 3 / 64) ≤ uThree) (hDomThreeHi : uThree ≤ uZero + 3 / 64)
    (hCone : -(1 / 32 : ℝ) ≤ -uZero + uOne + uTwo + uThree)
    (hActive : uZero + max uOne 0 + max uTwo 0 + max uThree 0 ≤ (6 / 5 : ℝ))
    (hComb : 1 ≤ (3 / 4 : ℝ) * uZero +
      (129 / 256 : ℝ) * (max uOne 0 + max (-uOne) 0 + max uTwo 0 + max (-uTwo) 0 +
        max uThree 0 + max (-uThree) 0)) :
    False := by
  rcases le_total 0 uOne with hOne | hOne
  · obtain ⟨pOne, nOne⟩ := (posPart_add_negPart uOne).1 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
  · obtain ⟨pOne, nOne⟩ := (posPart_add_negPart uOne).2 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith

/-- **`Q_K`-Enhanced 12-Dimensional Midpoint Hypercube Polar Obstruction (`< 1 / 256`)**:
No contact matrix `c` with `|c j k - 1/2| < 1 / 256` (`j ≠ k`) admits a Subcase-2b polar
certificate (`HasSubcaseTwoBPolarCertificate c`), widening the machine-verified 12D open hypercube
by `64×` per coordinate (`64^{12} = 2^{72}` in 12D volume). -/
theorem not_hasSubcaseTwoBPolarCertificate_near_midpoint_wide
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcMid : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| < (1 / 256 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  have hcMidLe : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 256 : ℝ) :=
    fun p q hqp => le_of_lt (hcMid p q hqp)
  obtain ⟨wZeroOne, wZeroTwo, wZeroThree, hwMemOne, hwMemTwo, hwMemThree,
    hwEqOne, hwEqTwo, hwEqThree, hBOne, hBTwo, hBThree⟩ :=
    wide_mid_pinched_pair_family hcTop hcMidLe hChords hPolar hMaxDet hBasis hPairs
  obtain ⟨u, huPolar, yMin, hyMinMem, huSupport, huDir, huWidth⟩ :=
    hBlocks 0 (cornerMaskOfFlags (fun k => decide (k = 0)))
  obtain ⟨_, huZero, huDom, huCone⟩ :=
    wide_mid_blocker_basic_bounds hcTop hcMidLe hChords hPolar huPolar huSupport huDir
  have hActiveLe := active_positive_sum_le_six_fifths hMaxDet hBasis
    hwMemOne hwMemTwo hwMemThree huPolar huZero hBOne hBTwo hBThree
  have hyCube : ∀ k : Fin 4, 0 ≤ yMin k ∧ yMin k ≤ 1 := hCube yMin hyMinMem
  have hQKOne : yMin 1 - c 0 1 ≤ yMin 0 + (1 / 15 : ℝ) :=
    qk_witness_diff_le_at_wide_mid hcTop hcMidLe hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemOne hwEqOne hyMinMem)
      ⟨hBOne.1, hBOne.2.1⟩ ⟨hBOne.2.2.1, hBOne.2.2.2.1⟩
      (fun k hkZ hkO => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact False.elim (hkO rfl)
        · exact hBOne.2.2.2.2.1
        · exact hBOne.2.2.2.2.2)
  have hQKTwo : yMin 2 - c 0 2 ≤ yMin 0 + (1 / 15 : ℝ) :=
    qk_witness_diff_le_at_wide_mid hcTop hcMidLe hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemTwo hwEqTwo hyMinMem)
      ⟨hBTwo.1, hBTwo.2.1⟩ ⟨hBTwo.2.2.2.1, hBTwo.2.2.2.2.1⟩
      (fun k hkZ hkT => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact hBTwo.2.2.1
        · exact False.elim (hkT rfl)
        · exact hBTwo.2.2.2.2.2)
  have hQKThree : yMin 3 - c 0 3 ≤ yMin 0 + (1 / 15 : ℝ) :=
    qk_witness_diff_le_at_wide_mid hcTop hcMidLe hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemThree hwEqThree hyMinMem)
      ⟨hBThree.1, hBThree.2.1⟩ ⟨hBThree.2.2.2.2.1, hBThree.2.2.2.2.2⟩
      (fun k hkZ hkTh => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact hBThree.2.2.1
        · exact hBThree.2.2.2.1
        · exact False.elim (hkTh rfl))
  have hDiffAbs : ∀ r : Fin 4, r ≠ 0 → -((129 / 256 : ℝ)) ≤ c 0 r - yMin r ∧
      c 0 r - yMin r ≤ (129 / 256 : ℝ) := by
    intro r hrZ
    have hC := abs_le.mp (hcMidLe 0 r hrZ)
    have hY := hyCube r
    exact ⟨by linarith only [hC.1, hY.2], by linarith only [hC.2, hY.1]⟩
  obtain ⟨hDomOneLo, hDomOneHi⟩ := abs_le.mp (huDom 1 (by decide))
  obtain ⟨hDomTwoLo, hDomTwoHi⟩ := abs_le.mp (huDom 2 (by decide))
  obtain ⟨hDomThreeLo, hDomThreeHi⟩ := abs_le.mp (huDom 3 (by decide))
  have hDOne := hDiffAbs 1 (by decide)
  have hDTwo := hDiffAbs 2 (by decide)
  have hDThree := hDiffAbs 3 (by decide)
  have hyZeroB := hyCube 0
  rw [Fin.sum_univ_four, hcTop 0] at huWidth
  rcases le_total (yMin 0) (1 / 4 : ℝ) with hySmall | hyLarge
  · have hZeroTerm : u 0 * (1 - yMin 0) ≤ u 0 := by nlinarith only [huZero, hyZeroB.1]
    have hTermOne : u 1 * (c 0 1 - yMin 1) ≤
        (129 / 256 : ℝ) * max (u 1) 0 + (1 / 3 : ℝ) * max (-u 1) 0 := by
      rcases le_total 0 (u 1) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDOne.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKOne, hySmall]
    have hTermTwo : u 2 * (c 0 2 - yMin 2) ≤
        (129 / 256 : ℝ) * max (u 2) 0 + (1 / 3 : ℝ) * max (-u 2) 0 := by
      rcases le_total 0 (u 2) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDTwo.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKTwo, hySmall]
    have hTermThree : u 3 * (c 0 3 - yMin 3) ≤
        (129 / 256 : ℝ) * max (u 3) 0 + (1 / 3 : ℝ) * max (-u 3) 0 := by
      rcases le_total 0 (u 3) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDThree.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKThree, hySmall]
    have hComb : 1 ≤ u 0 +
        (129 / 256 : ℝ) * (max (u 1) 0 + max (u 2) 0 + max (u 3) 0) +
        (1 / 3 : ℝ) * (max (-u 1) 0 + max (-u 2) 0 + max (-u 3) 0) := by
      linarith only [huWidth, hZeroTerm, hTermOne, hTermTwo, hTermThree]
    exact wide_mid_four_var_small_contradiction huZero hDomOneLo hDomOneHi hDomTwoLo hDomTwoHi
      hDomThreeLo hDomThreeHi huCone hActiveLe hComb
  · have hZeroTerm : u 0 * (1 - yMin 0) ≤ (3 / 4 : ℝ) * u 0 := by
      nlinarith only [huZero, hyLarge]
    have hTermOne : u 1 * (c 0 1 - yMin 1) ≤
        (129 / 256 : ℝ) * (max (u 1) 0 + max (-u 1) 0) := by
      rcases le_total 0 (u 1) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDOne.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hDOne.1]
    have hTermTwo : u 2 * (c 0 2 - yMin 2) ≤
        (129 / 256 : ℝ) * (max (u 2) 0 + max (-u 2) 0) := by
      rcases le_total 0 (u 2) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDTwo.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hDTwo.1]
    have hTermThree : u 3 * (c 0 3 - yMin 3) ≤
        (129 / 256 : ℝ) * (max (u 3) 0 + max (-u 3) 0) := by
      rcases le_total 0 (u 3) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDThree.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hDThree.1]
    have hComb : 1 ≤ (3 / 4 : ℝ) * u 0 +
        (129 / 256 : ℝ) * (max (u 1) 0 + max (-u 1) 0 + max (u 2) 0 + max (-u 2) 0 +
          max (u 3) 0 + max (-u 3) 0) := by
      linarith only [huWidth, hZeroTerm, hTermOne, hTermTwo, hTermThree]
    exact wide_mid_four_var_large_contradiction huZero hDomOneLo hDomOneHi hDomTwoLo hDomTwoHi
      hDomThreeLo hDomThreeHi huCone hActiveLe hComb

/-- **Unconditional `H_4 ≤ 91` on the Widened 12-Dimensional Midpoint Hypercube (`< 1 / 256`)**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose four exceptional upper
contacts satisfy `|c j k - 1/2| < 1 / 256` for all `j ≠ k` is covered by `91` smaller positive
homothets. -/
theorem coveredBySmallerHomothets_ninety_one_near_midpoint_wide {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcMid : ∀ j k : Fin 4, k ≠ j → |c j k - 1 / 2| < (1 / 256 : ℝ)) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hShared : ∃ iPair : Fin 4, ∃ jPair : Fin 4, iPair ≠ jPair ∧
      ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1
  · obtain ⟨iPair, jPair, hnePair, hPolarLt⟩ := hShared
    exact coveredBySmallerHomothets_ninety_one_of_shared_tip
      hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hnePair hPolarLt
  · by_cases hFree : ∃ iFree : Fin 4, ∃ mFree : Fin 88,
        Illuminates K (nominalQuarterBoxDir a mFree) (c iFree)
    · obtain ⟨iFree, mFree, hFreeIllum⟩ := hFree
      exact coveredBySmallerHomothets_ninety_one_of_free_tip
        hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hFreeIllum
    · push Not at hShared hFree
      have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
        chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
      have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
        intro k; rw [← haEq k]; exact (ha k).1
      have hCert : HasSubcaseTwoBPolarCertificate c :=
        ⟨hcTop, hcRel, fun i j hij => by
          by_contra hLt
          have hNotShared : ¬ ∃ d : Fin 4 → ℝ, d ≠ 0 ∧
              Illuminates K d (c i) ∧ Illuminates K d (c j) := by
            rw [shared_tip_direction_iff_polar_lt_one hcomp hconv hint (hcMem i) (hcMem j)]
            intro hAllLt
            obtain ⟨w, hwMem, hwGe⟩ := hShared i j hij
            linarith [hAllLt w hwMem]
          exact hNotShared (shared_tip_direction_of_manhattan_lt_one hcomp hconv hint ha
            (hcMem i) (hcMem j) (not_le.mp hLt)),
        K, DiffPolar K, hcube, fun k => ⟨hcMem k, hcSubMem k⟩,
        fun w hw x hx y hy => hw x hx y hy, hMaxDet,
        fun k => stdBasis_mem_diffPolar_of_unitCube hcube k,
        fun i j hij => by
          obtain ⟨w, hwMem, hwGe⟩ := hShared i j hij
          have hwLe := (abs_le.mp (hwMem (c i) (hcMem i) (c j) (hcMem j))).2
          exact ⟨w, hwMem, le_antisymm hwLe hwGe⟩,
        fun i m => by
          have hNotIllum : ¬ Illuminates K (contactQuarterDir c m) (c i) := by
            rw [← nominalQuarterBoxDir_eq_contactQuarterDir haEq m]
            exact hFree i m
          exact exists_blocking_diffPolar_of_not_illuminates hcomp hconv hint (hcMem i) hNotIllum⟩
      exact False.elim (not_hasSubcaseTwoBPolarCertificate_near_midpoint_wide hcMid hCert)

end TruthMines.HadwigerCoveringFourDim
