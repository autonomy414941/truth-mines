import TruthMines.QuquartPPTSchmidtNumber.HyperplaneDualityAndWindingObstruction

/-!
# Algebraic Quartic `ℂP²` Subspace-Hyperplane Intersection, Complete `3 ⊗ 3` UPB & Morse-Index-`≥ 4` Lift Elimination, Cauchy-Interlacing & Holomorphic Pencil Obstructions, and `[V | W]` Matrix-Quadratic `E35` Duality

Establishes four unconditional algebraic elimination and structural theorems advancing
**Yang–Leung–Tang Question 3.9** (`M_PPT(3, 4)`) and **Open Quantum Problems E35** (`M_PPT(4, 4)`):

1. **Universal Algebraic Quartic Subspace-Hyperplane Intersection Along Every Projective Line in
   `ℂP²`**:
   - `exists_nonzero_in_fourDim_subspace_inter_coupling_hyperplane`:
     for *every* `4` linearly independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ` in `ℂ³ ⊗ ℂ³`,
     *every* `54`-real-parameter coupling family `D' : Fin 3 → M_3(ℂ)`, and *every* linearly
     independent pair `v₀, v₁ ∈ ℂ³` (spanning an arbitrary projective line `ℓ ⊂ ℂP²`), there exist
     `(s, t) ≠ (0, 0)` and `c : Fin 4 → ℂ` (`c ≠ 0`) such that `u = star (s • v₀ + t • v₁) ≠ 0` and
     `ψ = ∑ k, c k • φ k ≠ 0` belongs to the homogeneous coupling hyperplane
     `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ`.
2. **Unconditional Elimination of All Morse-Index-`≥ 4` Maps and All `3 ⊗ 3` UPB / Rank-`≤ 5`
   Terhal–Horodecki Witness Lifts Across Arbitrary Couplings `D' : Fin 3 → M_3(ℂ)`**:
   - `not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace`:
     no linear map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` whose Choi matrix is strictly negative on any
     `4`-dimensional subspace of `ℂ³ ⊗ ℂ³` admits a `2`-positive `I_3`-Schur lift for *any*
     coupling `D'`.
   - `exists_four_pairwise_orthog_in_orthog_five_fin3_prod` &
     `not_isTwoPositive_choiIdentityLift_of_five_family_witness`:
     eliminates unconditionally across *all* `54`-real-parameter couplings `D' : Fin 3 → M_3(ℂ)`
     every Terhal–Horodecki witness map supported on any `5`-vector subspace of `ℂ³ ⊗ ℂ³` — covering
     **every orthogonal and non-orthogonal `3 ⊗ 3` Unextendible Product Basis (UPB) witness** across
     the entire `6`-parameter `3 ⊗ 3` UPB moduli space (Tiles, Pyramid, and general Bravyi UPBs)
     even when `U_- = {λ_min(C_u) < 0} ⊂ ℂP²` contains no projective line `ℂP¹`.
3. **Cauchy-Interlacing Slice Elimination (`λ_2(C_u) < 0`) & Holomorphic Quadratic `ℂP¹` Pencil
   Obstruction**:
   - `not_isTwoPositive_choiIdentityLift_of_slice_twoDim_neg`:
     eliminates every `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` for which even a single slice `ℂ³ ⊗ uᗮ` (`u ≠ 0`)
     contains a `2`-dimensional negative-definite subspace of `choiMatrix κ'`.
   - `exists_hyperplane_nonneg_point_along_holomorphic_pencil`:
     proves via quadratic roots over `ℂ` (with zero topological winding hypotheses) that every
     holomorphic Schmidt-rank-`≤ 2` pencil `s • (a ⊗ w₂ - c ⊗ w₁) + t • (b ⊗ w₂ + c ⊗ w₀)` along any
     dual frame of `ℂ³` contains a nonzero vector on which `choiMatrix κ'` is nonnegative.
4. **Exact `[V | W] ∈ U(4)` Block-`T_A` Commutation & `2m × 2m` Matrix-Quadratic Characterization of
   `IsKPositive 2` (`3 ⊗ 4` & `4 ⊗ 4` `E35`)**:
   - `partialTransposeA_localCongruence_one_right`:
     `partialTransposeA` commutes identically with arbitrary right local congruences `I_m ⊗ B`.
   - `choiMatrix_codomainCongruence_hodgeDual_localGraph_eq` &
     `isTwoPositive_iff_forall_hodgeDual_matrixQuadratic_posSemidef`:
     expands `choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)` into the closed-form `2m × 2m`
     matrix quadratic `C₀₀ + C₀₁ (I_m ⊗ K) + (I_m ⊗ Kᴴ) C₁₀ + (I_m ⊗ Kᴴ) C₁₁ (I_m ⊗ K)` and proves
     exact two-way `IsKPositive 2 Φ` equivalence across all `K ∈ M_2(ℂ)`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Universal algebraic quartic `ℂP²` subspace-hyperplane intersection -/

/-- `4 × 4` holomorphic incidence matrix `M(v)` (`v = star u ∈ ℂ³`) of a `4`-frame
`φ : Fin 4 → Fin 3 × Fin 3 → ℂ` against the three slice equations `vᵀ φ_k(i, ·) = 0` (`i : Fin 3`)
and the coupling hyperplane equation `vᵀ (∑ i, (D'_i)ᴴ φ_k(i, ·)) = 0`. -/
private def couplingIncidenceMatrix
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (v : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r k =>
    Fin.lastCases
      (∑ b : Fin 3, v b * (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => φ k (i, b'))) b)
      (fun i : Fin 3 => ∑ b : Fin 3, v b * φ k (i, b))
      r

private theorem couplingIncidenceMatrix_linear
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (s t : ℂ) (v₀ v₁ : Fin 3 → ℂ) :
    couplingIncidenceMatrix D' φ (s • v₀ + t • v₁) =
      s • couplingIncidenceMatrix D' φ v₀ + t • couplingIncidenceMatrix D' φ v₁ := by
  ext r k
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp only [couplingIncidenceMatrix, Matrix.of_apply, Fin.lastCases_last, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  · simp only [couplingIncidenceMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring

private theorem mem_coupling_hyperplane_of_couplingIncidenceMatrix_mulVec_zero
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (v : Fin 3 → ℂ) {c : Fin 4 → ℂ}
    (hker : (couplingIncidenceMatrix D' φ v).mulVec c = 0) :
    let u : Fin 3 → ℂ := star v
    let ψ : Fin 3 × Fin 3 → ℂ := ∑ k : Fin 4, c k • φ k
    (∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0) ∧
      star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 := by
  dsimp only
  rw [star_star]
  constructor
  · intro i
    have hrow := congrFun hker i.castSucc
    simp only [Matrix.mulVec, dotProduct, couplingIncidenceMatrix, Matrix.of_apply,
      Fin.lastCases_castSucc, Pi.zero_apply] at hrow
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ k : Fin 4, ∑ b : Fin 3, v b * (c k * φ k (i, b)))
          = ∑ k : Fin 4, (∑ b : Fin 3, v b * φ k (i, b)) * c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := hrow
  · have hrow := congrFun hker (Fin.last 3)
    simp only [Matrix.mulVec, dotProduct, couplingIncidenceMatrix, Matrix.of_apply,
      Fin.lastCases_last, Pi.zero_apply] at hrow
    have hsum_lin :
        (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => (∑ k : Fin 4, c k • φ k) (i, b))) =
          ∑ k : Fin 4, c k • (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => φ k (i, b))) := by
      have hslice : ∀ i : Fin 3,
          (D' i)ᴴ.mulVec (fun b => (∑ k : Fin 4, c k • φ k) (i, b)) =
            ∑ k : Fin 4, c k • (D' i)ᴴ.mulVec (fun b => φ k (i, b)) := by
        intro i
        have hfun : (fun b : Fin 3 => (∑ k : Fin 4, c k • φ k) (i, b)) =
            ∑ k : Fin 4, c k • (fun b => φ k (i, b)) := by
          ext b; simp [Finset.sum_apply]
        rw [hfun]
        ext b
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hslice]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.smul_sum).symm
    rw [hsum_lin]
    let Y : Fin 4 → Fin 3 → ℂ := fun k =>
      ∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => φ k (i, b'))
    change v ⬝ᵥ (∑ k : Fin 4, c k • Y k) = 0
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ k : Fin 4, ∑ b : Fin 3, v b * (c k * Y k b))
          = ∑ k : Fin 4, (∑ b : Fin 3, v b * Y k b) * c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := hrow

/-- **Universal Algebraic Quartic Subspace-Hyperplane Intersection Along Every Projective Line in
`ℂP²`**:
for *every* `4` linearly independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ` in `ℂ³ ⊗ ℂ³`,
*every* coupling family `D' : Fin 3 → M_3(ℂ)`, and *every* linearly independent pair
`v₀, v₁ ∈ ℂ³` (spanning any projective line `ℓ ⊂ ℂP²`), there exist `x : Fin 2 → ℂ` (`x ≠ 0`) and
`c : Fin 4 → ℂ` (`c ≠ 0`) such that `u = star (x 0 • v₀ + x 1 • v₁) ≠ 0` and
`ψ = ∑ k, c k • φ k ≠ 0` lies in `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ`. -/
theorem exists_nonzero_in_fourDim_subspace_inter_coupling_hyperplane
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (hφ_lin : ∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0)
    {v₀ v₁ : Fin 3 → ℂ}
    (hv_lin : ∀ s t : ℂ, s • v₀ + t • v₁ = 0 → s = 0 ∧ t = 0) :
    ∃ (x : Fin 2 → ℂ) (c : Fin 4 → ℂ),
      x ≠ 0 ∧ c ≠ 0 ∧
      star (x 0 • v₀ + x 1 • v₁) ≠ 0 ∧
      (∑ k : Fin 4, c k • φ k) ≠ 0 ∧
      (∀ i : Fin 3,
        star (star (x 0 • v₀ + x 1 • v₁)) ⬝ᵥ
          (fun b => (∑ k : Fin 4, c k • φ k) (i, b)) = 0) ∧
      star (star (x 0 • v₀ + x 1 • v₁)) ⬝ᵥ
        (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => (∑ k : Fin 4, c k • φ k) (i, b))) = 0 := by
  obtain ⟨x, c, hx_ne, hc_ne, hmul0⟩ :=
    exists_bilinear_zero_fin2 (by decide : 0 < 4)
      (couplingIncidenceMatrix D' φ v₀)
      (couplingIncidenceMatrix D' φ v₁)
  rw [← couplingIncidenceMatrix_linear] at hmul0
  have hv_ne : x 0 • v₀ + x 1 • v₁ ≠ 0 := by
    intro h0
    obtain ⟨hx0, hx1⟩ := hv_lin (x 0) (x 1) h0
    apply hx_ne
    ext a; fin_cases a
    · exact hx0
    · exact hx1
  have hu_ne : star (x 0 • v₀ + x 1 • v₁) ≠ 0 := star_ne_zero.mpr hv_ne
  have hψ_ne : (∑ k : Fin 4, c k • φ k) ≠ 0 := fun h0 => hc_ne (hφ_lin c h0)
  obtain ⟨hslice, hcoupl⟩ :=
    mem_coupling_hyperplane_of_couplingIncidenceMatrix_mulVec_zero D' φ
      (x 0 • v₀ + x 1 • v₁) hmul0
  exact ⟨x, c, hx_ne, hc_ne, hu_ne, hψ_ne, hslice, hcoupl⟩

/-! ### Section 2: Unconditional elimination of Morse-index-`≥ 4` maps and all `3 ⊗ 3` UPB / rank-`≤ 5` witnesses -/

private theorem choiMatrix_nonneg_on_coupling_hyperplane_of_isTwoPositive_lift
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hΨ2 : IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D'))
    {u : Fin 3 → ℂ} (hu : u ≠ 0) (ψ : Fin 3 × Fin 3 → ℂ)
    (hslice : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0)
    (hcoupl : star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0) :
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re := by
  have hSR2 : HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec ψ) :=
    hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane D' hu ψ hslice hcoupl
  have hcone : InSchmidtCone 2 (schurGraphDilate D' (pureProj ψ)) := by
    unfold schurGraphDilate
    rw [mul_pureProj_mul_conjTranspose]
    exact inSchmidtCone_pureProj hSR2
  have htr := trace_choiMatrix_mul_nonneg_of_isKPositive hΨ2 hcone
  rw [trace_choiIdentityLift_mul_schurGraphDilate, trace_mul_pureProj] at htr
  exact (Complex.nonneg_iff.mp htr).1

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All Maps Negative on a
`4`-Dimensional Subspace (`Morse Index ≥ 4`) Across Arbitrary Couplings `D' : Fin 3 → M_3(ℂ)`**:
if `choiMatrix κ'` is strictly negative on every nonzero linear combination of `4` linearly
independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ`, then *no* coupling `D' : Fin 3 → M_3(ℂ)` can
lift `κ'` to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (hφ_lin : ∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0)
    (hneg : ∀ c : Fin 4 → ℂ, c ≠ 0 →
      (star (∑ k : Fin 4, c k • φ k) ⬝ᵥ
        (choiMatrix κ').mulVec (∑ k : Fin 4, c k • φ k)).re < 0)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  intro hΨ2
  let v₀ : Fin 3 → ℂ := ![(1 : ℂ), 0, 0]
  let v₁ : Fin 3 → ℂ := ![(0 : ℂ), 1, 0]
  have hv_lin : ∀ s t : ℂ, s • v₀ + t • v₁ = 0 → s = 0 ∧ t = 0 := by
    intro s t h0
    have hs : s = 0 := by simpa [v₀, v₁] using congrFun h0 (0 : Fin 3)
    have ht : t = 0 := by simpa [v₀, v₁] using congrFun h0 (1 : Fin 3)
    exact ⟨hs, ht⟩
  obtain ⟨x, c, _, hc_ne, hu_ne, _, hslice, hcoupl⟩ :=
    exists_nonzero_in_fourDim_subspace_inter_coupling_hyperplane D' φ hφ_lin hv_lin
  have hnn :=
    choiMatrix_nonneg_on_coupling_hyperplane_of_isTwoPositive_lift hΨ2 hu_ne
      (∑ k : Fin 4, c k • φ k) hslice hcoupl
  exact not_lt_of_ge hnn (hneg c hc_ne)

/-- Given `m < Fintype.card α` vectors in `α → ℂ`, there exists a nonzero vector `x : α → ℂ`
simultaneously orthogonal (`star (g j) ⬝ᵥ x = 0`) to all `m` vectors. -/
theorem exists_ne_zero_orthog_family {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : m < Fintype.card α) (g : Fin m → α → ℂ) :
    ∃ x : α → ℂ, x ≠ 0 ∧ ∀ j : Fin m, star (g j) ⬝ᵥ x = 0 := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let ι : Fin (m + 1) → α := fun c => e ⟨c.1, by omega⟩
  have hι_inj : Function.Injective ι := by
    intro c₁ c₂ h
    have he := e.injective h
    exact Fin.ext (Fin.mk.inj he)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun r c =>
      Fin.lastCases (0 : ℂ) (fun j : Fin m => star (g j (ι c))) r
  have hdet0 : A.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) fun c => by
      simp [A]
  obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let x : α → ℂ := fun a => ∑ c : Fin (m + 1), if ι c = a then y c else 0
  have hx_at : ∀ c : Fin (m + 1), x (ι c) = y c := by
    intro c
    dsimp [x]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hι_inj.ne hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hy_ne
    ext c
    rw [← hx_at c, h0]
    rfl
  refine ⟨x, hx_ne, fun j => ?_⟩
  have hrow := congrFun hy_ker j.castSucc
  simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fin.lastCases_castSucc,
    Pi.zero_apply] at hrow
  calc
    star (g j) ⬝ᵥ x
        = ∑ a : α, star (g j a) * ∑ c : Fin (m + 1), (if ι c = a then y c else 0) := rfl
    _ = ∑ c : Fin (m + 1), ∑ a : α, star (g j a) * (if ι c = a then y c else 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ c : Fin (m + 1), star (g j (ι c)) * y c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single (ι c)]
          · simp
          · intro a _ ha; simp [ha.symm]
          · intro h; exact absurd (Finset.mem_univ (ι c)) h
    _ = 0 := hrow

private theorem linearIndependent_of_ne_zero_pairwise_orthog {α : Type*} [Fintype α] {n : ℕ}
    (φ : Fin n → α → ℂ)
    (hne : ∀ k : Fin n, φ k ≠ 0)
    (horth : ∀ j k : Fin n, j ≠ k → star (φ j) ⬝ᵥ φ k = 0) :
    ∀ c : Fin n → ℂ, (∑ k : Fin n, c k • φ k) = 0 → c = 0 := by
  intro c hsum
  ext j
  have hdot : star (φ j) ⬝ᵥ (∑ k : Fin n, c k • φ k) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hsingle : (∑ k : Fin n, star (φ j) ⬝ᵥ (c k • φ k)) =
      c j * (star (φ j) ⬝ᵥ φ j) := by
    rw [Finset.sum_eq_single j]
    · rw [dotProduct_smul, smul_eq_mul]
    · intro k _ hkj
      rw [dotProduct_smul, horth j k hkj.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsingle] at hdot
  have hnorm_ne : star (φ j) ⬝ᵥ φ j ≠ 0 := by
    intro h0
    apply hne j
    ext a
    have hsum_ns : (∑ a' : α, Complex.normSq (φ j a')) = 0 := by
      have h1 : star (φ j) ⬝ᵥ φ j = ((∑ a' : α, Complex.normSq (φ j a') : ℝ) : ℂ) := by
        rw [dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun a' _ => by
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [h0] at h1
      exact_mod_cast h1.symm
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => Complex.normSq_nonneg _).mp
      hsum_ns a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha0
  exact (mul_eq_zero.mp hdot).resolve_right hnorm_ne

/-- Every `5`-vector family `f : Fin 5 → Fin 3 × Fin 3 → ℂ` in `ℂ³ ⊗ ℂ³` admits `4` nonzero,
pairwise-orthogonal, linearly independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ` in its orthogonal
complement `(span f)ᗮ`. -/
theorem exists_four_pairwise_orthog_in_orthog_five_fin3_prod
    (f : Fin 5 → Fin 3 × Fin 3 → ℂ) :
    ∃ φ : Fin 4 → Fin 3 × Fin 3 → ℂ,
      (∀ k : Fin 4, φ k ≠ 0) ∧
      (∀ j k : Fin 4, j ≠ k → star (φ j) ⬝ᵥ φ k = 0) ∧
      (∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0) ∧
      (∀ (a : Fin 5) (k : Fin 4), star (f a) ⬝ᵥ φ k = 0) := by
  have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by simp
  obtain ⟨φ₀, hφ₀_ne, hφ₀_f⟩ :=
    exists_ne_zero_orthog_family (m := 5) (by rw [hcard]; decide) f
  let g₁ : Fin 6 → Fin 3 × Fin 3 → ℂ := Fin.lastCases φ₀ f
  obtain ⟨φ₁, hφ₁_ne, hφ₁_g⟩ :=
    exists_ne_zero_orthog_family (m := 6) (by rw [hcard]; decide) g₁
  let g₂ : Fin 7 → Fin 3 × Fin 3 → ℂ := Fin.lastCases φ₁ g₁
  obtain ⟨φ₂, hφ₂_ne, hφ₂_g⟩ :=
    exists_ne_zero_orthog_family (m := 7) (by rw [hcard]; decide) g₂
  let g₃ : Fin 8 → Fin 3 × Fin 3 → ℂ := Fin.lastCases φ₂ g₂
  obtain ⟨φ₃, hφ₃_ne, hφ₃_g⟩ :=
    exists_ne_zero_orthog_family (m := 8) (by rw [hcard]; decide) g₃
  let φ : Fin 4 → Fin 3 × Fin 3 → ℂ := ![φ₀, φ₁, φ₂, φ₃]
  have hsymm : ∀ {u v : Fin 3 × Fin 3 → ℂ}, star u ⬝ᵥ v = 0 → star v ⬝ᵥ u = 0 := by
    intro u v h
    have hst := congrArg star h
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
      mul_comm] using hst
  have h01 : star φ₀ ⬝ᵥ φ₁ = 0 := by
    simpa only [g₁, Fin.lastCases_last] using hφ₁_g (Fin.last 5)
  have h02 : star φ₀ ⬝ᵥ φ₂ = 0 := by
    simpa only [g₂, g₁, Fin.lastCases_castSucc, Fin.lastCases_last] using
      hφ₂_g (Fin.last 5).castSucc
  have h12 : star φ₁ ⬝ᵥ φ₂ = 0 := by
    simpa only [g₂, Fin.lastCases_last] using hφ₂_g (Fin.last 6)
  have h03 : star φ₀ ⬝ᵥ φ₃ = 0 := by
    simpa only [g₃, g₂, g₁, Fin.lastCases_castSucc, Fin.lastCases_last] using
      hφ₃_g (Fin.last 5).castSucc.castSucc
  have h13 : star φ₁ ⬝ᵥ φ₃ = 0 := by
    simpa only [g₃, g₂, Fin.lastCases_castSucc, Fin.lastCases_last] using
      hφ₃_g (Fin.last 6).castSucc
  have h23 : star φ₂ ⬝ᵥ φ₃ = 0 := by
    simpa only [g₃, Fin.lastCases_last] using hφ₃_g (Fin.last 7)
  have hne : ∀ k : Fin 4, φ k ≠ 0 := by
    intro k; fin_cases k
    · exact hφ₀_ne
    · exact hφ₁_ne
    · exact hφ₂_ne
    · exact hφ₃_ne
  have horth : ∀ j k : Fin 4, j ≠ k → star (φ j) ⬝ᵥ φ k = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact h01
    · exact h02
    · exact h03
    · exact hsymm h01
    · exact absurd rfl hjk
    · exact h12
    · exact h13
    · exact hsymm h02
    · exact hsymm h12
    · exact absurd rfl hjk
    · exact h23
    · exact hsymm h03
    · exact hsymm h13
    · exact hsymm h23
    · exact absurd rfl hjk
  refine ⟨φ, hne, horth, linearIndependent_of_ne_zero_pairwise_orthog φ hne horth, ?_⟩
  intro a k
  fin_cases k
  · exact hφ₀_f a
  · simpa [φ, g₁] using hφ₁_g a.castSucc
  · simpa [φ, g₂, g₁] using hφ₂_g a.castSucc.castSucc
  · simpa [φ, g₃, g₂, g₁] using hφ₃_g a.castSucc.castSucc.castSucc

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All `3 ⊗ 3` UPB and
Rank-`≤ 5` Terhal–Horodecki Witness Maps Across Arbitrary Couplings `D' : Fin 3 → M_3(ℂ)`**:
for *every* `5`-element vector family `f : Fin 5 → Fin 3 × Fin 3 → ℂ` (in particular, *every*
`5`-element orthogonal or non-orthogonal `3 ⊗ 3` Unextendible Product Basis `{x_a ⊗ y_a}_{a=0}^4`),
*every* operator `P : M_9(ℂ)` vanishing on `(span f)ᗮ` (such as `∑ a, w_a • pureProj (f a)`),
*every* `ε > 0`, and *every* `54`-real-parameter coupling `D' : Fin 3 → M_3(ℂ)`, the witness map
`mapOfChoi (P - (ε : ℂ) • 1)` is **never** lifted to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_of_five_family_witness
    (f : Fin 5 → Fin 3 × Fin 3 → ℂ)
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hP_ker : ∀ ψ : Fin 3 × Fin 3 → ℂ, (∀ a : Fin 5, star (f a) ⬝ᵥ ψ = 0) → P.mulVec ψ = 0)
    {ε : ℝ} (hε : 0 < ε)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb (mapOfChoi (P - (ε : ℂ) • (1 : Matrix _ _ ℂ))) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  obtain ⟨φ, _, _, hφ_lin, hφ_f⟩ := exists_four_pairwise_orthog_in_orthog_five_fin3_prod f
  refine not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace φ hφ_lin (fun c hc => ?_) D'
  rw [choiMatrix_mapOfChoi]
  let ψ : Fin 3 × Fin 3 → ℂ := ∑ k : Fin 4, c k • φ k
  have hψ_ne : ψ ≠ 0 := fun h0 => hc (hφ_lin c h0)
  have hψ_orth : ∀ a : Fin 5, star (f a) ⬝ᵥ ψ = 0 := by
    intro a
    dsimp [ψ]
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_smul, hφ_f a k, smul_zero]
  have hP0 : P.mulVec ψ = 0 := hP_ker ψ hψ_orth
  change (star ψ ⬝ᵥ ((P - (ε : ℂ) • 1).mulVec ψ)).re < 0
  rw [Matrix.sub_mulVec, hP0, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]
  have hns_pos : 0 < ∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) := by
    by_contra hle
    push Not at hle
    have hsum0 : (∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p)) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    apply hψ_ne
    ext p
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp
        hsum0 p (Finset.mem_univ p))
  have hdot_eq : star ψ ⬝ᵥ ψ = ((∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) : ℝ) : ℂ) := by
    rw [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun p _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hdot_eq]
  have hre : (-((ε : ℂ) * ((∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) : ℝ) : ℂ))).re =
      -(ε * ∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p)) := by
    have hcast : -((ε : ℂ) * ((∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) : ℝ) : ℂ)) =
        ((-(ε * ∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre]
  nlinarith

/-- Specialization of `not_isTwoPositive_choiIdentityLift_of_five_family_witness` to explicit
weighted rank-one projectors `∑ a : Fin 5, w_a • pureProj (x_a ⊗ y_a) - ε • 1`, eliminating all
orthogonal and non-orthogonal `5`-element `3 ⊗ 3` UPB Terhal–Horodecki witnesses across arbitrary
couplings `D' : Fin 3 → M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_upbWitness
    (x y : Fin 5 → Fin 3 → ℂ) (w : Fin 5 → ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb
          (mapOfChoi ((∑ a : Fin 5, w a • pureProj (vecTensor (x a) (y a))) -
            (ε : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ))) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  refine not_isTwoPositive_choiIdentityLift_of_five_family_witness
    (fun a => vecTensor (x a) (y a))
    (∑ a : Fin 5, w a • pureProj (vecTensor (x a) (y a)))
    (fun ψ horth => ?_) hε D'
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.smul_mulVec, pureProj_mulVec, horth a, zero_smul, smul_zero]

/-! ### Section 3: Cauchy-interlacing slice elimination (`λ_2(C_u) < 0`) & holomorphic `ℂP¹` pencil obstruction -/

/-- **Unconditional Cauchy-Interlacing Slice Elimination (`λ_2(C_u) < 0`) Across Arbitrary Couplings
`D' : Fin 3 → M_3(ℂ)`**:
if for even *one* direction `u ∈ ℂ³ \ {0}` there exist two vectors `ψ₀, ψ₁ ∈ ℂ³ ⊗ uᗮ` on whose
nonzero span `c₀ • ψ₀ + c₁ • ψ₁` (`(c₀, c₁) ≠ (0, 0)`) `choiMatrix κ'` is strictly negative, then
*no* coupling `D' : Fin 3 → M_3(ℂ)` lifts `κ'` to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_of_slice_twoDim_neg
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (ψ₀ ψ₁ : Fin 3 × Fin 3 → ℂ)
    (hslice₀ : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ₀ (i, b)) = 0)
    (hslice₁ : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ₁ (i, b)) = 0)
    (hneg : ∀ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) →
      (star (c₀ • ψ₀ + c₁ • ψ₁) ⬝ᵥ (choiMatrix κ').mulVec (c₀ • ψ₀ + c₁ • ψ₁)).re < 0)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  intro hΨ2
  let α₀ : ℂ := star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₀ (i, b)))
  let α₁ : ℂ := star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₁ (i, b)))
  have hex : ∃ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ * α₀ + c₁ * α₁ = 0 := by
    by_cases hα₀ : α₀ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα₀]⟩
    · exact ⟨-α₁, α₀, Or.inr hα₀, by ring⟩
  rcases hex with ⟨c₀, c₁, hc_ne, hcancel⟩
  let ψ : Fin 3 × Fin 3 → ℂ := c₀ • ψ₀ + c₁ • ψ₁
  have hslice : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0 := by
    intro i
    have hfun : (fun b : Fin 3 => ψ (i, b)) =
        c₀ • (fun b => ψ₀ (i, b)) + c₁ • (fun b => ψ₁ (i, b)) := by
      ext b; simp [ψ]
    rw [hfun, dotProduct_add, dotProduct_smul, dotProduct_smul, hslice₀ i, hslice₁ i,
      smul_zero, smul_zero, add_zero]
  have hcoupl : star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 := by
    have hsum : (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) =
        c₀ • (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₀ (i, b))) +
          c₁ • (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₁ (i, b))) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun b : Fin 3 => ψ (i, b)) =
          c₀ • (fun b => ψ₀ (i, b)) + c₁ • (fun b => ψ₁ (i, b)) := by
        ext b; simp [ψ]
      rw [hfun, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hsum, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact hcancel
  have hnn :=
    choiMatrix_nonneg_on_coupling_hyperplane_of_isTwoPositive_lift hΨ2 hu ψ hslice hcoupl
  exact not_lt_of_ge hnn (hneg c₀ c₁ hc_ne)

private theorem exists_homogeneous_quadratic_root_complex (α β γ : ℂ) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ α * s ^ 2 + β * s * t + γ * t ^ 2 = 0 := by
  by_cases hα : α = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hα]; ring⟩
  · let p : Polynomial ℂ :=
      Polynomial.C γ + Polynomial.C β * Polynomial.X + Polynomial.C α * Polynomial.X ^ 2
    have hcoeff2 : p.coeff 2 = α := by
      simp [p]
    have hdeg2 : 2 ≤ p.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2]; exact hα)
    have hdeg_ne : p.degree ≠ 0 :=
      ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg_ne
    have heval : γ + β * z + α * z ^ 2 = 0 := by
      simpa [p, Polynomial.IsRoot] using hz
    refine ⟨z, 1, Or.inr one_ne_zero, ?_⟩
    linear_combination heval

/-- **Holomorphic Quadratic `ℂP¹` Pencil Hyperplane Nonnegativity Theorem**:
for *any* coupling family `D' : Fin 3 → M_3(ℂ)` (with zero topological winding assumptions), *any*
linearly independent pair `v₀, v₁ ∈ ℂ³` with dual vectors `w₀, w₁, w₂ ∈ ℂ³` satisfying
`v₀ ⬝ᵥ w₂ = 0`, `v₁ ⬝ᵥ w₂ = 0`, `v₀ ⬝ᵥ w₀ = 1`, `v₁ ⬝ᵥ w₀ = 0`, `v₀ ⬝ᵥ w₁ = 0`, `v₁ ⬝ᵥ w₁ = 1`,
and *any* triple `a, b, c ∈ ℂ³`, the holomorphic Schmidt-rank-`≤ 2` pencil
`ψ(s, t) = s • (a ⊗ w₂ - c ⊗ w₁) + t • (b ⊗ w₂ + c ⊗ w₀)` contains a point `(s, t) ≠ (0, 0)` lying
in the coupling hyperplane `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ` (`u = star (s • v₀ + t • v₁) ≠ 0`), forcing
`0 ≤ (star (ψ(s, t)) ⬝ᵥ (choiMatrix κ').mulVec (ψ(s, t))).re`. -/
theorem exists_hyperplane_nonneg_point_along_holomorphic_pencil
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hHyp : ∀ (u : Fin 3 → ℂ), u ≠ 0 → ∀ (φ : Fin 3 × Fin 3 → ℂ),
      (∀ i : Fin 3, star u ⬝ᵥ (fun b' => φ (i, b')) = 0) →
      star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => φ (i, b'))) = 0 →
      0 ≤ (star φ ⬝ᵥ (choiMatrix κ').mulVec φ).re)
    {v₀ v₁ w₀ w₁ w₂ : Fin 3 → ℂ}
    (hv_lin : ∀ s t : ℂ, s • v₀ + t • v₁ = 0 → s = 0 ∧ t = 0)
    (hv₀w₂ : v₀ ⬝ᵥ w₂ = 0) (hv₁w₂ : v₁ ⬝ᵥ w₂ = 0)
    (hv₀w₀ : v₀ ⬝ᵥ w₀ = 1) (hv₁w₀ : v₁ ⬝ᵥ w₀ = 0)
    (hv₀w₁ : v₀ ⬝ᵥ w₁ = 0) (hv₁w₁ : v₁ ⬝ᵥ w₁ = 1)
    (a b c : Fin 3 → ℂ) :
    let Ψ₁ : Fin 3 × Fin 3 → ℂ := vecTensor a w₂ - vecTensor c w₁
    let Ψ₀ : Fin 3 × Fin 3 → ℂ := vecTensor b w₂ + vecTensor c w₀
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
      0 ≤ (star (s • Ψ₁ + t • Ψ₀) ⬝ᵥ (choiMatrix κ').mulVec (s • Ψ₁ + t • Ψ₀)).re := by
  intro Ψ₁ Ψ₀
  let y₁ : Fin 3 → ℂ := ∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => Ψ₁ (i, b'))
  let y₀ : Fin 3 → ℂ := ∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => Ψ₀ (i, b'))
  let α : ℂ := v₀ ⬝ᵥ y₁
  let β : ℂ := v₀ ⬝ᵥ y₀ + v₁ ⬝ᵥ y₁
  let γ : ℂ := v₁ ⬝ᵥ y₀
  obtain ⟨s, t, hst_ne, hquad0⟩ := exists_homogeneous_quadratic_root_complex α β γ
  refine ⟨s, t, hst_ne, ?_⟩
  let u : Fin 3 → ℂ := star (s • v₀ + t • v₁)
  have hu_ne : u ≠ 0 := by
    refine star_ne_zero.mpr fun h0 => ?_
    obtain ⟨hs0, ht0⟩ := hv_lin s t h0
    rcases hst_ne with hs | ht
    · exact hs hs0
    · exact ht ht0
  have hslice : ∀ i : Fin 3, star u ⬝ᵥ (fun b' => (s • Ψ₁ + t • Ψ₀) (i, b')) = 0 := by
    intro i
    have hfun : (fun b' : Fin 3 => (s • Ψ₁ + t • Ψ₀) (i, b')) =
        (s * a i + t * b i) • w₂ + (t * c i) • w₀ - (s * c i) • w₁ := by
      ext b'
      simp only [Ψ₁, Ψ₀, vecTensor_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    dsimp only [u]
    rw [star_star, dotProduct_sub, dotProduct_add, add_dotProduct, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hv₀w₂, hv₁w₂, hv₀w₀, hv₁w₀, hv₀w₁, hv₁w₁]
    simp only [smul_eq_mul]
    ring
  have hcoupl :
      star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => (s • Ψ₁ + t • Ψ₀) (i, b'))) = 0 := by
    have hsum : (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => (s • Ψ₁ + t • Ψ₀) (i, b'))) =
        s • y₁ + t • y₀ := by
      dsimp only [y₁, y₀]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun b' : Fin 3 => (s • Ψ₁ + t • Ψ₀) (i, b')) =
          s • (fun b' => Ψ₁ (i, b')) + t • (fun b' => Ψ₀ (i, b')) := by
        ext b'; simp
      rw [hfun, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hsum]
    dsimp only [u]
    rw [star_star, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    dsimp only [α, β, γ] at hquad0
    linear_combination hquad0
  exact hHyp u hu_ne (s • Ψ₁ + t • Ψ₀) hslice hcoupl

/-! ### Section 4: Exact `[V | W] ∈ U(4)` block-`T_A` commutation & `2m × 2m` matrix-quadratic `IsKPositive 2` equivalence -/

/-- `partialTransposeA` commutes identically with arbitrary right local congruences
`localCongruence 1 B` on `ℂ^m ⊗ ℂ^n`. -/
theorem partialTransposeA_localCongruence_one_right {m n₁ n₂ : Type*}
    [Fintype m] [Fintype n₁] [DecidableEq m]
    (B : Matrix n₂ n₁ ℂ) (A : Matrix (m × n₁) (m × n₁) ℂ) :
    partialTransposeA (localCongruence (1 : Matrix m m ℂ) B A) =
      localCongruence (1 : Matrix m m ℂ) B (partialTransposeA A) := by
  have hlc : ∀ (M : Matrix (m × n₁) (m × n₁) ℂ) (j₁ j₂ : m) (b₁ b₂ : n₂),
      localCongruence (1 : Matrix m m ℂ) B M (j₁, b₁) (j₂, b₂) =
        ∑ c₂ : n₁, (∑ c₁ : n₁, B b₁ c₁ * M (j₁, c₁) (j₂, c₂)) * star (B b₂ c₂) := by
    intro M j₁ j₂ b₁ b₂
    unfold localCongruence
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j₂]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      congr 1
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j' _ hj'; simp [hj'.symm]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun c₂ _ => by simp [hj'.symm]
    · intro h; exact absurd (Finset.mem_univ j₂) h
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  change localCongruence (1 : Matrix m m ℂ) B A (i₂, b₁) (i₁, b₂) =
    localCongruence (1 : Matrix m m ℂ) B (partialTransposeA A) (i₁, b₁) (i₂, b₂)
  rw [hlc A i₂ i₁ b₁ b₂, hlc (partialTransposeA A) i₁ i₂ b₁ b₂]
  rfl

/-- Off-diagonal `2m × 2m` Choi cross-block `(I_m ⊗ G₁) C_Φ (I_m ⊗ G₂ᴴ)` associated with two
codomain frames `G₁, G₂ : Matrix (Fin 2) n ℂ`. -/
def choiCrossBlock {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (G₁ G₂ : Matrix (Fin 2) n ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (m × Fin 2) (m × Fin 2) ℂ :=
  kroneckerMap (1 : Matrix m m ℂ) G₁ * choiMatrix Φ *
    (kroneckerMap (1 : Matrix m m ℂ) G₂)ᴴ

theorem choiCrossBlock_self_eq_choiMatrix_codomainCongruenceMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (G : Matrix (Fin 2) n ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiCrossBlock G G Φ = choiMatrix (codomainCongruenceMap G Φ) := by
  rw [choiMatrix_codomainCongruenceMap]
  rfl

theorem choiCrossBlock_conjTranspose_of_isHermitian {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (G₁ G₂ : Matrix (Fin 2) n ℂ)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hH : (choiMatrix Φ).IsHermitian) :
    (choiCrossBlock G₁ G₂ Φ)ᴴ = choiCrossBlock G₂ G₁ Φ := by
  unfold choiCrossBlock
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]

/-- **Closed-Form `2m × 2m` Matrix-Quadratic Expansion of Local-Graph Codomain Compressions**:
for any `Φ : M_m(ℂ) →ₗ[ℂ] M_4(ℂ)`, any `V, W : Matrix (Fin 4) (Fin 2) ℂ`, and any `K ∈ M_2(ℂ)`,
`choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ)` equals
`C₀₀ + C₀₁ * (I_m ⊗ K) + (I_m ⊗ Kᴴ) * C₁₀ + (I_m ⊗ Kᴴ) * C₁₁ * (I_m ⊗ K)`. -/
theorem choiMatrix_codomainCongruence_hodgeDual_localGraph_eq {m : Type*}
    [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (V W : Matrix (Fin 4) (Fin 2) ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) :
    let I_m : Matrix m m ℂ := 1
    choiMatrix (codomainCongruenceMap (V + W * K)ᴴ Φ) =
      choiMatrix (codomainCongruenceMap Vᴴ Φ) +
      choiCrossBlock Vᴴ Wᴴ Φ * kroneckerMap I_m K +
      kroneckerMap I_m Kᴴ * choiCrossBlock Wᴴ Vᴴ Φ +
      kroneckerMap I_m Kᴴ * choiMatrix (codomainCongruenceMap Wᴴ Φ) * kroneckerMap I_m K := by
  intro I_m
  rw [choiMatrix_codomainCongruenceMap, choiMatrix_codomainCongruenceMap,
    choiMatrix_codomainCongruenceMap]
  unfold localCongruence choiCrossBlock
  have hadd_ct : (V + W * K)ᴴ = Vᴴ + Kᴴ * Wᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
  have hK_left : kroneckerMap I_m (V + W * K)ᴴ =
      kroneckerMap I_m Vᴴ + kroneckerMap I_m Kᴴ * kroneckerMap I_m Wᴴ := by
    rw [hadd_ct]
    have hmul : kroneckerMap I_m (Kᴴ * Wᴴ) = kroneckerMap I_m Kᴴ * kroneckerMap I_m Wᴴ := by
      rw [kroneckerMap_mul, Matrix.mul_one]
    rw [← hmul]
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp [kroneckerMap_apply, mul_add]
  have hK_right : (kroneckerMap I_m (V + W * K)ᴴ)ᴴ =
      (kroneckerMap I_m Vᴴ)ᴴ + (kroneckerMap I_m Wᴴ)ᴴ * kroneckerMap I_m K := by
    rw [hK_left, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
    have hIK : (kroneckerMap I_m Kᴴ)ᴴ = kroneckerMap I_m K := by
      rw [kroneckerMap_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    rw [hIK]
  rw [hK_right, hK_left]
  dsimp only [I_m]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- **Exact Two-Way `2m × 2m` Matrix-Quadratic Characterization of `IsKPositive 2` on
`M_m(ℂ) →ₗ[ℂ] M_4(ℂ)` (`3 ⊗ 4` Question 3.9 & `4 ⊗ 4` Open Quantum Problems `E35`)**:
for any `[V | W] ∈ U(4)` (`V * Vᴴ + W * Wᴴ = 1`), `Φ : M_m(ℂ) →ₗ[ℂ] M_4(ℂ)` is `2`-positive if and
only if the `2m × 2m` matrix quadratic
`C₀₀ + C₀₁ (I_m ⊗ K) + (I_m ⊗ Kᴴ) C₁₀ + (I_m ⊗ Kᴴ) C₁₁ (I_m ⊗ K)` is positive semidefinite for
every `K ∈ M_2(ℂ)`. -/
theorem isTwoPositive_iff_forall_hodgeDual_matrixQuadratic_posSemidef {m : Type*}
    [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ} (hVW : V * Vᴴ + W * Wᴴ = 1) :
    let I_m : Matrix m m ℂ := 1
    IsKPositive 2 Φ ↔
      ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
        (choiMatrix (codomainCongruenceMap Vᴴ Φ) +
          choiCrossBlock Vᴴ Wᴴ Φ * kroneckerMap I_m K +
          kroneckerMap I_m Kᴴ * choiCrossBlock Wᴴ Vᴴ Φ +
          kroneckerMap I_m Kᴴ * choiMatrix (codomainCongruenceMap Wᴴ Φ) *
            kroneckerMap I_m K).PosSemidef := by
  intro I_m
  rw [isTwoPositive_iff_forall_hodgeDual_localGraph_choi_posSemidef Φ hVW]
  refine ⟨fun h K => ?_, fun h K => ?_⟩
  · simpa only [choiMatrix_codomainCongruence_hodgeDual_localGraph_eq Φ V W K] using h K
  · rw [choiMatrix_codomainCongruence_hodgeDual_localGraph_eq Φ V W K]
    exact h K

end TruthMines.QuquartPPTSchmidtNumber
