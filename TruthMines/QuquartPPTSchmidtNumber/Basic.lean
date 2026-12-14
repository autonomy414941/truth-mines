import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Bipartite Quantum States, Partial Transposition, and Schmidt-Number Cones

Foundational finite-dimensional operator-algebra definitions and theorems for bipartite quantum
entanglement dimensionality over `ℂ`, targeting **Open Quantum Problems E35**
(`https://openquantumproblems.com/p/E35`: determining the maximum Schmidt number `M_PPT(4, 4)` and
`M_PPT(3, 4)` of bipartite positive-partial-transpose states, equivalently decomposability of
`2`-positive linear maps `M_4(ℂ) → M_4(ℂ)` and `M_3(ℂ) → M_4(ℂ)`).

## Main definitions
* `pureProj ψ`: rank-at-most-one outer product `|ψ⟩⟨ψ|` (`ψ i * star (ψ j)`).
* `vecTensor u v`: tensor product `u ⊗ v : m × n → ℂ` of local vectors.
* `kroneckerMap A B` and `localCongruence A B ρ`: Kronecker action `(A ⊗ B) ρ (A ⊗ B)ᴴ`.
* `partialTransposeB ρ`, `partialTransposeA ρ`, `IsPPT ρ`, and `IsDensityState ρ`.
* `HasSchmidtRankAtMost k ψ`: vectors expressible as a sum of `k` product tensors.
* `InSchmidtCone k ρ` and `IsSeparable ρ`: unnormalized Schmidt-number-`≤ k` cones `S_k`.
* `embedBipartite f g ρ`: isometric zero-padded embedding `ℂ^m₁ ⊗ ℂ^n₁ ↪ ℂ^m₂ ⊗ ℂ^n₂`.

## Main theorems
* `posSemidef_iff_exists_sum_pureProj`: spectral characterization
  `ρ.PosSemidef ↔ ∃ t ψ, ρ = ∑ i, pureProj (ψ i)`.
* `posSemidef_dotProduct_mulVec_eq_zero_iff` & `posSemidef_sub_schur_rankOne`: kernel
  characterization `⟨e, M e⟩ = 0 ↔ M e = 0` and rank-one Cauchy–Schwarz Schur subtraction
  `M - ⟨e, M e⟩⁻¹ |M e⟩⟨M e| ≥ 0`.
* `isPPT_iff_partialTransposeA`: equivalence of partial-transpose positivity on subsystem `A` vs `B`.
* `inSchmidtCone_localCongruence`, `isSeparable_partialTransposeB_iff`, `isSeparable_isPPT`,
  `inSchmidtCone_min_of_posSemidef`, and `inSchmidtCone_embedBipartite_iff`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Outer products, spectral decomposition, and rank-one Schur subtraction -/

/-- Column-matrix view of a vector `ψ : α → ℂ`. -/
def colMatrix {α : Type*} (ψ : α → ℂ) : Matrix α (Fin 1) ℂ :=
  fun i _ => ψ i

/-- Rank-at-most-one outer-product operator `|ψ⟩⟨ψ|` with `(i, j)`-entry `ψ i * star (ψ j)`. -/
def pureProj {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  fun i j => ψ i * star (ψ j)

@[simp]
theorem pureProj_apply {α : Type*} (ψ : α → ℂ) (i j : α) :
    pureProj ψ i j = ψ i * star (ψ j) := rfl

@[simp]
theorem pureProj_zero {α : Type*} : pureProj (0 : α → ℂ) = 0 := by
  ext i j
  simp [pureProj]

theorem pureProj_smul {α : Type*} (c : ℂ) (ψ : α → ℂ) :
    pureProj (c • ψ) = ((Complex.normSq c : ℝ) : ℂ) • pureProj ψ := by
  ext i j
  simp only [pureProj, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
  have hc : c * star c = ((Complex.normSq c : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  calc
    c * ψ i * (star c * star (ψ j)) = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = ((Complex.normSq c : ℝ) : ℂ) * (ψ i * star (ψ j)) := by rw [hc]

theorem pureProj_eq_colMatrix_mul_conjTranspose {α : Type*} (ψ : α → ℂ) :
    pureProj ψ = colMatrix ψ * (colMatrix ψ)ᴴ := by
  ext i j
  simp [pureProj, colMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem pureProj_isHermitian {α : Type*} (ψ : α → ℂ) :
    (pureProj ψ).IsHermitian := by
  ext i j
  simp [pureProj, mul_comm]

theorem pureProj_posSemidef {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureProj ψ).PosSemidef := by
  rw [pureProj_eq_colMatrix_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose (colMatrix ψ)

theorem pureProj_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureProj ψ).trace = star ψ ⬝ᵥ ψ := by
  simp [Matrix.trace, Matrix.diag, pureProj, dotProduct, mul_comm]

theorem pureProj_mulVec {α : Type*} [Fintype α] (ψ x : α → ℂ) :
    (pureProj ψ).mulVec x = (star ψ ⬝ᵥ x) • ψ := by
  ext i
  simp [pureProj, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem star_dotProduct_pureProj_mulVec {α : Type*} [Fintype α] (ψ x : α → ℂ) :
    star x ⬝ᵥ (pureProj ψ).mulVec x = star (star ψ ⬝ᵥ x) * (star ψ ⬝ᵥ x) := by
  rw [pureProj_mulVec, dotProduct_smul, smul_eq_mul]
  have h : star x ⬝ᵥ ψ = star (star ψ ⬝ᵥ x) := by
    simp [dotProduct, mul_comm]
  rw [h, mul_comm]

theorem mul_pureProj_mul_conjTranspose {α β : Type*} [Fintype α]
    (A : Matrix β α ℂ) (ψ : α → ℂ) :
    A * pureProj ψ * Aᴴ = pureProj (A.mulVec ψ) := by
  ext i j
  simp only [pureProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem posSemidef_sum_pureProj {α ι : Type*} [Fintype α] (s : Finset ι) (ψ : ι → α → ℂ) :
    (∑ i ∈ s, pureProj (ψ i)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix α α ℂ).PosSemidef)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (pureProj_posSemidef (ψ a)).add ih

/-- Finite-dimensional spectral characterization: a complex matrix is positive semidefinite if and
only if it is a finite sum of rank-at-most-one outer products `|ψ_i⟩⟨ψ_i|`. -/
theorem posSemidef_iff_exists_sum_pureProj {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) :
    M.PosSemidef ↔ ∃ (t : ℕ) (ψ : Fin t → α → ℂ), M = ∑ i : Fin t, pureProj (ψ i) := by
  classical
  constructor
  · intro hM
    let e := Fintype.equivFin α
    let U : Matrix α α ℂ := (hM.1.eigenvectorUnitary : Matrix α α ℂ)
    let ψ : Fin (Fintype.card α) → α → ℂ := fun k i =>
      (Real.sqrt (hM.1.eigenvalues (e.symm k)) : ℂ) * U i (e.symm k)
    refine ⟨Fintype.card α, ψ, ?_⟩
    have hspec := hM.1.spectral_theorem
    have hU : ((Unitary.conjStarAlgAut ℂ (Matrix α α ℂ)) hM.1.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues)) =
        U * Matrix.diagonal (fun a => (hM.1.eigenvalues a : ℂ)) * Uᴴ := by
      rfl
    rw [hspec, hU]
    ext i j
    have hmul : (U * Matrix.diagonal (fun a => (hM.1.eigenvalues a : ℂ)) * Uᴴ) i j =
        ∑ a : α, U i a * (hM.1.eigenvalues a : ℂ) * (Uᴴ a j) := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hmul, Matrix.sum_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hnn : 0 ≤ hM.1.eigenvalues a := hM.eigenvalues_nonneg a
    have hsq : ((Real.sqrt (hM.1.eigenvalues a) : ℂ) * (Real.sqrt (hM.1.eigenvalues a) : ℂ)) =
        (hM.1.eigenvalues a : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hnn
    simp only [ψ, pureProj_apply, Equiv.symm_apply_apply, Matrix.conjTranspose_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    calc
      U i a * (hM.1.eigenvalues a : ℂ) * (starRingEnd ℂ) (U j a)
          = ((Real.sqrt (hM.1.eigenvalues a) : ℂ) * (Real.sqrt (hM.1.eigenvalues a) : ℂ)) *
              (U i a * (starRingEnd ℂ) (U j a)) := by rw [hsq]; ring
      _ = (Real.sqrt (hM.1.eigenvalues a) : ℂ) * U i a *
            ((Real.sqrt (hM.1.eigenvalues a) : ℂ) * (starRingEnd ℂ) (U j a)) := by ring
  · rintro ⟨t, ψ, rfl⟩
    exact posSemidef_sum_pureProj Finset.univ ψ

theorem posSemidef_transpose {α : Type*} [Fintype α] {M : Matrix α α ℂ}
    (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
  have hT : (∑ i : Fin t, pureProj (ψ i))ᵀ = ∑ i : Fin t, pureProj (star (ψ i)) := by
    ext a b
    simp [Matrix.transpose_apply, Matrix.sum_apply, pureProj, mul_comm]
  rw [hT]
  exact posSemidef_sum_pureProj Finset.univ _

theorem star_mulVec_dotProduct_of_isHermitian {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hHerm : M.IsHermitian) (e x : α → ℂ) :
    star (M.mulVec e) ⬝ᵥ x = star e ⬝ᵥ M.mulVec x := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : star (M i j) = M j i := congrFun (congrFun hHerm j) i
  rw [hij]
  ring

/-- For a positive semidefinite matrix `M`, the quadratic form `⟨e, M e⟩` vanishes if and only if
`e ∈ ker M`. -/
theorem posSemidef_dotProduct_mulVec_eq_zero_iff {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (e : α → ℂ) :
    star e ⬝ᵥ M.mulVec e = 0 ↔ M.mulVec e = 0 := by
  constructor
  · intro hzero
    obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
    have hsum : (∑ i : Fin t, Complex.normSq (star (ψ i) ⬝ᵥ e)) = 0 := by
      have h1 : star e ⬝ᵥ (∑ i : Fin t, pureProj (ψ i)).mulVec e =
          ∑ i : Fin t, ((Complex.normSq (star (ψ i) ⬝ᵥ e) : ℝ) : ℂ) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_dotProduct_pureProj_mulVec, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hzero] at h1
      exact_mod_cast h1.symm
    have hall : ∀ i : Fin t, star (ψ i) ⬝ᵥ e = 0 := by
      intro i
      have hi : Complex.normSq (star (ψ i) ⬝ᵥ e) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hsum i
          (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp hi
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pureProj_mulVec, hall i, zero_smul]
  · intro hMe
    rw [hMe, dotProduct_zero]

/-- Cauchy–Schwarz rank-one Schur subtraction: for `M ≥ 0` and any vector `e` with
`⟨e, M e⟩ ≠ 0`, `M - ⟨e, M e⟩⁻¹ |M e⟩⟨M e|` remains positive semidefinite and annihilates `e`. -/
theorem posSemidef_sub_schur_rankOne {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) (e : α → ℂ)
    (he : star e ⬝ᵥ M.mulVec e ≠ 0) :
    (M - (star e ⬝ᵥ M.mulVec e)⁻¹ • pureProj (M.mulVec e)).PosSemidef := by
  set a : ℂ := star e ⬝ᵥ M.mulVec e
  have ha_nonneg : 0 ≤ a := hM.dotProduct_mulVec_nonneg e
  have ha_im : a.im = 0 := (Complex.nonneg_iff.mp ha_nonneg).2.symm
  have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simpa using ha_im)
  have ha_star : star a = a := by
    rw [ha_eq, Complex.star_def, Complex.conj_ofReal]
  have hHerm : (M - a⁻¹ • pureProj (M.mulVec e)).IsHermitian := by
    ext i j
    have hMij : star (M j i) = M i j := congrFun (congrFun hM.1 i) j
    have hpij : star (pureProj (M.mulVec e) j i) = pureProj (M.mulVec e) i j :=
      congrFun (congrFun (pureProj_isHermitian (M.mulVec e)) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      star_sub, star_mul', star_inv₀, ha_star, hMij, hpij]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x => ?_⟩
  set s : ℂ := star (M.mulVec e) ⬝ᵥ x
  let c : ℂ := a⁻¹ * s
  have h_eval :
      star (x - c • e) ⬝ᵥ M.mulVec (x - c • e) =
        star x ⬝ᵥ (M - a⁻¹ • pureProj (M.mulVec e)).mulVec x := by
    have hMx : star e ⬝ᵥ M.mulVec x = s :=
      (star_mulVec_dotProduct_of_isHermitian hM.1 e x).symm
    have hxM : star x ⬝ᵥ M.mulVec e = star s := by
      have h1 : star (star x ⬝ᵥ M.mulVec e) = s := by
        dsimp [s]
        simp [dotProduct, mul_comm]
      rw [← h1, star_star]
    have ha_conj : (starRingEnd ℂ) a = a := by
      simpa [Complex.star_def] using ha_star
    have hs_self : star (M.mulVec e) ⬝ᵥ M.mulVec e = star (M.mulVec e) ⬝ᵥ M.mulVec e := rfl
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      star_dotProduct_pureProj_mulVec]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hMx, hxM]
    dsimp [c, s]
    simp only [map_mul, map_inv₀, ha_conj]
    field_simp [he]
    ring
  rw [← h_eval]
  exact hM.dotProduct_mulVec_nonneg (x - c • e)

theorem sub_schur_rankOne_mulVec_self {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hHerm : M.IsHermitian) (e : α → ℂ)
    (he : star e ⬝ᵥ M.mulVec e ≠ 0) :
    (M - (star e ⬝ᵥ M.mulVec e)⁻¹ • pureProj (M.mulVec e)).mulVec e = 0 := by
  have hdot : star (M.mulVec e) ⬝ᵥ e = star e ⬝ᵥ M.mulVec e :=
    star_mulVec_dotProduct_of_isHermitian hHerm e e
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, pureProj_mulVec, hdot, smul_smul,
    inv_mul_cancel₀ he, one_smul, sub_self]

/-! ### Bipartite tensor products, Kronecker operators, and partial transposition -/

/-- Tensor product `u ⊗ v : m × n → ℂ` of local vectors `u : m → ℂ` and `v : n → ℂ`. -/
def vecTensor {m n : Type*} (u : m → ℂ) (v : n → ℂ) : m × n → ℂ :=
  fun p => u p.1 * v p.2

@[simp]
theorem vecTensor_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (p : m × n) :
    vecTensor u v p = u p.1 * v p.2 := rfl

@[simp]
theorem vecTensor_zero_left {m n : Type*} (v : n → ℂ) :
    vecTensor (0 : m → ℂ) v = 0 := by
  ext p; simp [vecTensor]

@[simp]
theorem vecTensor_zero_right {m n : Type*} (u : m → ℂ) :
    vecTensor u (0 : n → ℂ) = 0 := by
  ext p; simp [vecTensor]

theorem vecTensor_add_left {m n : Type*} (u₁ u₂ : m → ℂ) (v : n → ℂ) :
    vecTensor (u₁ + u₂) v = vecTensor u₁ v + vecTensor u₂ v := by
  ext p; simp [vecTensor, add_mul]

theorem vecTensor_add_right {m n : Type*} (u : m → ℂ) (v₁ v₂ : n → ℂ) :
    vecTensor u (v₁ + v₂) = vecTensor u v₁ + vecTensor u v₂ := by
  ext p; simp [vecTensor, mul_add]

theorem vecTensor_smul_left {m n : Type*} (c : ℂ) (u : m → ℂ) (v : n → ℂ) :
    vecTensor (c • u) v = c • vecTensor u v := by
  ext p; simp [vecTensor, mul_assoc]

theorem vecTensor_smul_right {m n : Type*} (c : ℂ) (u : m → ℂ) (v : n → ℂ) :
    vecTensor u (c • v) = c • vecTensor u v := by
  ext p; simp [vecTensor, mul_left_comm]

theorem star_vecTensor {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    star (vecTensor u v) = vecTensor (star u) (star v) := by
  ext p; simp [vecTensor]

theorem star_vecTensor_dotProduct_vecTensor {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℂ) (v₁ v₂ : n → ℂ) :
    star (vecTensor u₁ v₁) ⬝ᵥ vecTensor u₂ v₂ = (star u₁ ⬝ᵥ u₂) * (star v₁ ⬝ᵥ v₂) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vecTensor, Pi.star_apply, star_mul']
  ring

/-- Kronecker product `A ⊗ B` of complex matrices acting on `m × n`. -/
def kroneckerMap {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) : Matrix (m₁ × n₁) (m₂ × n₂) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

@[simp]
theorem kroneckerMap_apply {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) (p : m₁ × n₁) (q : m₂ × n₂) :
    kroneckerMap A B p q = A p.1 q.1 * B p.2 q.2 := rfl

@[simp]
theorem kroneckerMap_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    kroneckerMap (1 : Matrix m m ℂ) (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [kroneckerMap, Matrix.one_apply, hi, hj]

theorem kroneckerMap_conjTranspose {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) :
    (kroneckerMap A B)ᴴ = kroneckerMap Aᴴ Bᴴ := by
  ext p q
  simp [kroneckerMap, Matrix.conjTranspose_apply]

theorem kroneckerMap_mul {m₁ m₂ m₃ n₁ n₂ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (A₁ : Matrix m₁ m₂ ℂ) (B₁ : Matrix n₁ n₂ ℂ)
    (A₂ : Matrix m₂ m₃ ℂ) (B₂ : Matrix n₂ n₃ ℂ) :
    kroneckerMap A₁ B₁ * kroneckerMap A₂ B₂ = kroneckerMap (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  simp only [kroneckerMap, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem kroneckerMap_mulVec_vecTensor {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₁ n₂ ℂ) (u : m₂ → ℂ) (v : n₂ → ℂ) :
    (kroneckerMap A B).mulVec (vecTensor u v) = vecTensor (A.mulVec u) (B.mulVec v) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, kroneckerMap, vecTensor]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Local filtering / congruence `(A ⊗ B) ρ (A ⊗ B)ᴴ`. -/
def localCongruence {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) : Matrix (m₂ × n₂) (m₂ × n₂) ℂ :=
  kroneckerMap A B * ρ * (kroneckerMap A B)ᴴ

theorem localCongruence_posSemidef {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    {ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ} (hρ : ρ.PosSemidef) :
    (localCongruence A B ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (kroneckerMap A B)

/-- Partial transpose on the second subsystem `B`: `(id ⊗ T)(ρ)`. -/
def partialTransposeB {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- Partial transpose on the first subsystem `A`: `(T ⊗ id)(ρ)`. -/
def partialTransposeA {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q => ρ (q.1, p.2) (p.1, q.2)

@[simp]
theorem partialTransposeB_partialTransposeB {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeB (partialTransposeB ρ) = ρ := by
  ext p q; rfl

@[simp]
theorem partialTransposeA_partialTransposeA {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeA (partialTransposeA ρ) = ρ := by
  ext p q; rfl

theorem partialTransposeA_eq_transpose_partialTransposeB {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeA ρ = (partialTransposeB ρ)ᵀ := by
  ext p q; rfl

@[simp]
theorem partialTransposeB_zero {m n : Type*} :
    partialTransposeB (0 : Matrix (m × n) (m × n) ℂ) = 0 := rfl

theorem partialTransposeB_add {m n : Type*}
    (ρ σ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeB (ρ + σ) = partialTransposeB ρ + partialTransposeB σ := rfl

theorem partialTransposeB_sub {m n : Type*}
    (ρ σ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeB (ρ - σ) = partialTransposeB ρ - partialTransposeB σ := rfl

theorem partialTransposeB_smul {m n : Type*}
    (c : ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    partialTransposeB (c • ρ) = c • partialTransposeB ρ := rfl

theorem partialTransposeB_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → Matrix (m × n) (m × n) ℂ) :
    partialTransposeB (∑ i ∈ s, f i) = ∑ i ∈ s, partialTransposeB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem partialTransposeB_trace {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    (partialTransposeB ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, partialTransposeB]

theorem partialTransposeB_isHermitian {m n : Type*}
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsHermitian) :
    (partialTransposeB ρ).IsHermitian := by
  ext p q
  simpa [partialTransposeB, Matrix.conjTranspose_apply] using
    congrFun (congrFun hρ (p.1, q.2)) (q.1, p.2)

theorem partialTransposeB_pureProj_vecTensor {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    partialTransposeB (pureProj (vecTensor u v)) = pureProj (vecTensor u (star v)) := by
  ext p q
  simp only [partialTransposeB, pureProj, vecTensor, Pi.star_apply, star_mul', star_star]
  ring

theorem partialTransposeB_localCongruence {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) :
    partialTransposeB (localCongruence A B ρ) =
      localCongruence A (Bᴴ)ᵀ (partialTransposeB ρ) := by
  ext p q
  unfold partialTransposeB localCongruence
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, kroneckerMap,
    star_mul', star_star]
  have hL :
      (∑ x : m₁ × n₁, (∑ y : m₁ × n₁, A p.1 y.1 * B q.2 y.2 * ρ y x) *
          (star (A q.1 x.1) * star (B p.2 x.2))) =
      ∑ z : (m₁ × n₁) × (m₁ × n₁),
        A p.1 z.2.1 * B q.2 z.2.2 * ρ z.2 z.1 * (star (A q.1 z.1.1) * star (B p.2 z.1.2)) := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => by dsimp only; exact (Finset.sum_mul _ _ _).symm
  have hR :
      (∑ x : m₁ × n₁, (∑ y : m₁ × n₁, A p.1 y.1 * star (B p.2 y.2) * ρ (y.1, x.2) (x.1, y.2)) *
          (star (A q.1 x.1) * B q.2 x.2)) =
      ∑ z : (m₁ × n₁) × (m₁ × n₁),
        A p.1 z.2.1 * star (B p.2 z.2.2) * ρ (z.2.1, z.1.2) (z.1.1, z.2.2) *
          (star (A q.1 z.1.1) * B q.2 z.1.2) := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => by dsimp only; exact (Finset.sum_mul _ _ _).symm
  change (∑ x : m₁ × n₁, (∑ y : m₁ × n₁, A p.1 y.1 * B q.2 y.2 * ρ y x) *
      (star (A q.1 x.1) * star (B p.2 x.2))) =
    (∑ x : m₁ × n₁, (∑ y : m₁ × n₁, A p.1 y.1 * star (B p.2 y.2) * ρ (y.1, x.2) (x.1, y.2)) *
      (star (A q.1 x.1) * B q.2 x.2))
  rw [hL, hR]
  let σ : (m₁ × n₁) × (m₁ × n₁) ≃ (m₁ × n₁) × (m₁ × n₁) :=
    { toFun := fun z => ((z.1.1, z.2.2), (z.2.1, z.1.2))
      invFun := fun z => ((z.1.1, z.2.2), (z.2.1, z.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ _ => ?_
  dsimp [σ]
  ring

/-- A bipartite operator has positive partial transpose (`IsPPT`) if both `ρ` and its partial
transpose `ρ^{T_B}` are positive semidefinite. -/
def IsPPT {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ρ.PosSemidef ∧ (partialTransposeB ρ).PosSemidef

/-- A normalized quantum density state (`ρ ≥ 0` and `Tr ρ = 1`). -/
def IsDensityState {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `IsPPT` is independent of whether partial transposition is taken on subsystem `A` or `B`. -/
theorem isPPT_iff_partialTransposeA {m n : Type*} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) :
    IsPPT ρ ↔ ρ.PosSemidef ∧ (partialTransposeA ρ).PosSemidef := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [partialTransposeA_eq_transpose_partialTransposeB]
    exact ⟨h1, posSemidef_transpose h2⟩
  · rintro ⟨h1, h2⟩
    have hB : partialTransposeB ρ = (partialTransposeA ρ)ᵀ := by
      rw [partialTransposeA_eq_transpose_partialTransposeB, Matrix.transpose_transpose]
    unfold IsPPT
    rw [hB]
    exact ⟨h1, posSemidef_transpose h2⟩

theorem isPPT_localCongruence {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    {ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ} (hρ : IsPPT ρ) :
    IsPPT (localCongruence A B ρ) := by
  refine ⟨localCongruence_posSemidef A B hρ.1, ?_⟩
  rw [partialTransposeB_localCongruence]
  exact localCongruence_posSemidef A (Bᴴ)ᵀ hρ.2

/-! ### Schmidt rank, Schmidt-number cones, and separability -/

/-- A bipartite pure vector `ψ : m × n → ℂ` has Schmidt rank at most `k` if it is a sum of `k`
product vectors `u_r ⊗ v_r`. -/
def HasSchmidtRankAtMost {m n : Type*} (k : ℕ) (ψ : m × n → ℂ) : Prop :=
  ∃ (u : Fin k → m → ℂ) (v : Fin k → n → ℂ), ψ = ∑ r : Fin k, vecTensor (u r) (v r)

@[simp]
theorem hasSchmidtRankAtMost_zero_iff {m n : Type*} (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost 0 ψ ↔ ψ = 0 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, Fin.elim0, by simp⟩

theorem hasSchmidtRankAtMost_zero {m n : Type*} (k : ℕ) :
    HasSchmidtRankAtMost k (0 : m × n → ℂ) :=
  ⟨fun _ => 0, fun _ => 0, by ext p; simp⟩

theorem hasSchmidtRankAtMost_vecTensor {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    HasSchmidtRankAtMost 1 (vecTensor u v) :=
  ⟨fun _ => u, fun _ => v, by simp⟩

theorem hasSchmidtRankAtMost_one_iff {m n : Type*} (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost 1 ψ ↔ ∃ (u : m → ℂ) (v : n → ℂ), ψ = vecTensor u v := by
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u 0, v 0, by simp⟩
  · rintro ⟨u, v, rfl⟩
    exact hasSchmidtRankAtMost_vecTensor u v

theorem hasSchmidtRankAtMost_add {m n : Type*} {k₁ k₂ : ℕ}
    {ψ₁ ψ₂ : m × n → ℂ}
    (h₁ : HasSchmidtRankAtMost k₁ ψ₁) (h₂ : HasSchmidtRankAtMost k₂ ψ₂) :
    HasSchmidtRankAtMost (k₁ + k₂) (ψ₁ + ψ₂) := by
  rcases h₁ with ⟨u₁, v₁, rfl⟩
  rcases h₂ with ⟨u₂, v₂, rfl⟩
  refine ⟨Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem hasSchmidtRankAtMost_mono {m n : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {ψ : m × n → ℂ} (hψ : HasSchmidtRankAtMost k₁ ψ) :
    HasSchmidtRankAtMost k₂ ψ := by
  have h := hasSchmidtRankAtMost_add hψ (hasSchmidtRankAtMost_zero (m := m) (n := n) (k₂ - k₁))
  rwa [add_zero, Nat.add_sub_of_le hk] at h

theorem hasSchmidtRankAtMost_smul {m n : Type*} {k : ℕ} (c : ℂ)
    {ψ : m × n → ℂ} (hψ : HasSchmidtRankAtMost k ψ) :
    HasSchmidtRankAtMost k (c • ψ) := by
  rcases hψ with ⟨u, v, rfl⟩
  refine ⟨fun r => c • u r, v, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [vecTensor_smul_left]

theorem hasSchmidtRankAtMost_kroneckerMap_mulVec {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] {k : ℕ}
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    {ψ : m₁ × n₁ → ℂ} (hψ : HasSchmidtRankAtMost k ψ) :
    HasSchmidtRankAtMost k ((kroneckerMap A B).mulVec ψ) := by
  rcases hψ with ⟨u, v, rfl⟩
  refine ⟨fun r => A.mulVec (u r), fun r => B.mulVec (v r), ?_⟩
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact kroneckerMap_mulVec_vecTensor A B (u r) (v r)

theorem hasSchmidtRankAtMost_card_left {m n : Type*} [Fintype m] [DecidableEq m]
    (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost (Fintype.card m) ψ := by
  let e := Fintype.equivFin m
  refine ⟨fun r i => if e i = r then 1 else 0,
    fun r j => ψ (e.symm r, j), ?_⟩
  ext ⟨i, j⟩
  simp only [Finset.sum_apply, vecTensor_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro r _ hr
    simp [hr.symm]
  · intro h
    exact absurd (Finset.mem_univ (e i)) h

theorem hasSchmidtRankAtMost_card_right {m n : Type*} [Fintype n] [DecidableEq n]
    (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost (Fintype.card n) ψ := by
  let e := Fintype.equivFin n
  refine ⟨fun r i => ψ (i, e.symm r),
    fun r j => if e j = r then 1 else 0, ?_⟩
  ext ⟨i, j⟩
  simp only [Finset.sum_apply, vecTensor_apply]
  rw [Finset.sum_eq_single (e j)]
  · simp
  · intro r _ hr
    simp [hr.symm]
  · intro h
    exact absurd (Finset.mem_univ (e j)) h

theorem hasSchmidtRankAtMost_min {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ψ : m × n → ℂ) :
    HasSchmidtRankAtMost (min (Fintype.card m) (Fintype.card n)) ψ := by
  by_cases h : Fintype.card m ≤ Fintype.card n
  · rw [min_eq_left h]
    exact hasSchmidtRankAtMost_card_left ψ
  · rw [min_eq_right (le_of_not_ge h)]
    exact hasSchmidtRankAtMost_card_right ψ

/-- The unnormalized Schmidt-number-`≤ k` cone `S_k`: positive semidefinite operators admitting a
finite pure-state decomposition `ρ = ∑ i, |ψ_i⟩⟨ψ_i|` into vectors of Schmidt rank at most `k`.
For any nonzero `ρ ≥ 0`, its Terhal–Horodecki Schmidt number `SN(ρ)` is at most `k` if and only if
`InSchmidtCone k ρ`. -/
def InSchmidtCone {m n : Type*} (k : ℕ) (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (t : ℕ) (ψ : Fin t → m × n → ℂ),
    (∀ i, HasSchmidtRankAtMost k (ψ i)) ∧ ρ = ∑ i : Fin t, pureProj (ψ i)

/-- Separable positive semidefinite operators (`InSchmidtCone 1`). -/
def IsSeparable {m n : Type*} (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  InSchmidtCone 1 ρ

theorem inSchmidtCone_posSemidef {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : InSchmidtCone k ρ) :
    ρ.PosSemidef := by
  rcases hρ with ⟨t, ψ, _, rfl⟩
  exact posSemidef_sum_pureProj Finset.univ ψ

theorem inSchmidtCone_zero {m n : Type*} (k : ℕ) :
    InSchmidtCone k (0 : Matrix (m × n) (m × n) ℂ) :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

theorem inSchmidtCone_pureProj {m n : Type*} {k : ℕ} {ψ : m × n → ℂ}
    (hψ : HasSchmidtRankAtMost k ψ) :
    InSchmidtCone k (pureProj ψ) :=
  ⟨1, fun _ => ψ, fun _ => hψ, by simp⟩

theorem inSchmidtCone_mono {m n : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : InSchmidtCone k₁ ρ) :
    InSchmidtCone k₂ ρ := by
  rcases hρ with ⟨t, ψ, hψ, rfl⟩
  exact ⟨t, ψ, fun i => hasSchmidtRankAtMost_mono hk (hψ i), rfl⟩

theorem inSchmidtCone_add {m n : Type*} {k : ℕ}
    {ρ₁ ρ₂ : Matrix (m × n) (m × n) ℂ}
    (h₁ : InSchmidtCone k ρ₁) (h₂ : InSchmidtCone k ρ₂) :
    InSchmidtCone k (ρ₁ + ρ₂) := by
  rcases h₁ with ⟨t₁, ψ₁, hψ₁, rfl⟩
  rcases h₂ with ⟨t₂, ψ₂, hψ₂, rfl⟩
  refine ⟨t₁ + t₂, Fin.append ψ₁ ψ₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [Fin.append_left] using hψ₁ i₁
    · simpa [Fin.append_right] using hψ₂ i₂
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

theorem inSchmidtCone_sum {m n ι : Type*} {k : ℕ} (s : Finset ι)
    (f : ι → Matrix (m × n) (m × n) ℂ)
    (hf : ∀ i ∈ s, InSchmidtCone k (f i)) :
    InSchmidtCone k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSchmidtCone_zero k
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact inSchmidtCone_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem inSchmidtCone_smul_of_nonneg {m n : Type*} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : InSchmidtCone k ρ) :
    InSchmidtCone k ((c : ℂ) • ρ) := by
  rcases hρ with ⟨t, ψ, hψ, rfl⟩
  refine ⟨t, fun i => (Real.sqrt c : ℂ) • ψ i,
    fun i => hasSchmidtRankAtMost_smul _ (hψ i), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pureProj_smul]
  have hnorm : Complex.normSq (Real.sqrt c : ℂ) = c := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt hc]
  rw [hnorm]

theorem inSchmidtCone_localCongruence {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] {k : ℕ}
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    {ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ} (hρ : InSchmidtCone k ρ) :
    InSchmidtCone k (localCongruence A B ρ) := by
  rcases hρ with ⟨t, ψ, hψ, rfl⟩
  refine ⟨t, fun i => (kroneckerMap A B).mulVec (ψ i),
    fun i => hasSchmidtRankAtMost_kroneckerMap_mulVec A B (hψ i), ?_⟩
  unfold localCongruence
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_pureProj_mul_conjTranspose (kroneckerMap A B) (ψ i)

theorem inSchmidtCone_min_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    InSchmidtCone (min (Fintype.card m) (Fintype.card n)) ρ := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj ρ).mp hρ
  exact ⟨t, ψ, fun i => hasSchmidtRankAtMost_min (ψ i), rfl⟩

theorem isSeparable_iff_exists_sum_product {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    IsSeparable ρ ↔
      ∃ (t : ℕ) (u : Fin t → m → ℂ) (v : Fin t → n → ℂ),
        ρ = ∑ i : Fin t, pureProj (vecTensor (u i) (v i)) := by
  constructor
  · rintro ⟨t, ψ, hψ, rfl⟩
    choose u v huv using fun i => (hasSchmidtRankAtMost_one_iff (ψ i)).mp (hψ i)
    refine ⟨t, u, v, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [huv i]
  · rintro ⟨t, u, v, rfl⟩
    exact ⟨t, fun i => vecTensor (u i) (v i),
      fun i => hasSchmidtRankAtMost_vecTensor (u i) (v i), rfl⟩

/-- Every separable operator has positive partial transpose (`IsPPT`). -/
theorem isSeparable_isPPT {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hsep : IsSeparable ρ) :
    IsPPT ρ := by
  obtain ⟨t, u, v, rfl⟩ := (isSeparable_iff_exists_sum_product ρ).mp hsep
  refine ⟨posSemidef_sum_pureProj Finset.univ _, ?_⟩
  rw [partialTransposeB_sum]
  have hpt : (∑ i : Fin t, partialTransposeB (pureProj (vecTensor (u i) (v i)))) =
      ∑ i : Fin t, pureProj (vecTensor (u i) (star (v i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact partialTransposeB_pureProj_vecTensor (u i) (v i)
  rw [hpt]
  exact posSemidef_sum_pureProj Finset.univ _

theorem isSeparable_partialTransposeB_iff {m n : Type*}
    (ρ : Matrix (m × n) (m × n) ℂ) :
    IsSeparable (partialTransposeB ρ) ↔ IsSeparable ρ := by
  have hfwd : ∀ σ : Matrix (m × n) (m × n) ℂ,
      IsSeparable σ → IsSeparable (partialTransposeB σ) := by
    intro σ hσ
    obtain ⟨t, u, v, rfl⟩ := (isSeparable_iff_exists_sum_product σ).mp hσ
    rw [isSeparable_iff_exists_sum_product, partialTransposeB_sum]
    refine ⟨t, u, fun i => star (v i), ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    exact partialTransposeB_pureProj_vecTensor (u i) (v i)
  exact ⟨fun h => by simpa using hfwd _ h, hfwd ρ⟩

/-! ### Isometric zero-padded subsystem embeddings -/

/-- Isometric coordinate-embedding matrix `E_f : Matrix m₂ m₁ ℂ` associated to `f : m₁ ↪ m₂`. -/
def embedMatrix {m₁ m₂ : Type*} [DecidableEq m₂] (f : m₁ ↪ m₂) : Matrix m₂ m₁ ℂ :=
  fun i₂ i₁ => if f i₁ = i₂ then 1 else 0

theorem conjTranspose_embedMatrix_mul_self {m₁ m₂ : Type*} [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (f : m₁ ↪ m₂) :
    (embedMatrix f)ᴴ * embedMatrix f = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedMatrix]
  rw [Finset.sum_eq_single (f i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : f j ≠ f i := fun h => hij (f.injective h).symm
      simp [hij, hne]
  · intro x _ hx
    simp [hx.symm]
  · intro h
    exact absurd (Finset.mem_univ (f i)) h

/-- Isometric zero-padded embedding of a bipartite operator from `m₁ × n₁` into `m₂ × n₂`. -/
def embedBipartite {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [DecidableEq m₂] [DecidableEq n₂]
    (f : m₁ ↪ m₂) (g : n₁ ↪ n₂)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) : Matrix (m₂ × n₂) (m₂ × n₂) ℂ :=
  localCongruence (embedMatrix f) (embedMatrix g) ρ

theorem retract_embedBipartite {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    (f : m₁ ↪ m₂) (g : n₁ ↪ n₂)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) :
    localCongruence (embedMatrix f)ᴴ (embedMatrix g)ᴴ (embedBipartite f g ρ) = ρ := by
  unfold embedBipartite localCongruence
  have hL : kroneckerMap (embedMatrix f)ᴴ (embedMatrix g)ᴴ *
      kroneckerMap (embedMatrix f) (embedMatrix g) = 1 := by
    rw [kroneckerMap_mul, conjTranspose_embedMatrix_mul_self,
      conjTranspose_embedMatrix_mul_self, kroneckerMap_one]
  have hR : (kroneckerMap (embedMatrix f) (embedMatrix g))ᴴ *
      (kroneckerMap (embedMatrix f)ᴴ (embedMatrix g)ᴴ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  calc
    kroneckerMap (embedMatrix f)ᴴ (embedMatrix g)ᴴ *
        (kroneckerMap (embedMatrix f) (embedMatrix g) * ρ *
          (kroneckerMap (embedMatrix f) (embedMatrix g))ᴴ) *
        (kroneckerMap (embedMatrix f)ᴴ (embedMatrix g)ᴴ)ᴴ
        = (kroneckerMap (embedMatrix f)ᴴ (embedMatrix g)ᴴ *
            kroneckerMap (embedMatrix f) (embedMatrix g)) * ρ *
          ((kroneckerMap (embedMatrix f) (embedMatrix g))ᴴ *
            (kroneckerMap (embedMatrix f)ᴴ (embedMatrix g)ᴴ)ᴴ) := by
          simp [Matrix.mul_assoc]
    _ = 1 * ρ * 1 := by rw [hL, hR]
    _ = ρ := by simp

theorem embedBipartite_trace {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    (f : m₁ ↪ m₂) (g : n₁ ↪ n₂)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) :
    (embedBipartite f g ρ).trace = ρ.trace := by
  unfold embedBipartite localCongruence
  rw [Matrix.trace_mul_comm]
  have hK : (kroneckerMap (embedMatrix f) (embedMatrix g))ᴴ *
      kroneckerMap (embedMatrix f) (embedMatrix g) = 1 := by
    rw [kroneckerMap_conjTranspose, kroneckerMap_mul,
      conjTranspose_embedMatrix_mul_self, conjTranspose_embedMatrix_mul_self, kroneckerMap_one]
  rw [← Matrix.mul_assoc, hK, Matrix.one_mul]

theorem isPPT_embedBipartite_iff {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    (f : m₁ ↪ m₂) (g : n₁ ↪ n₂)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) :
    IsPPT (embedBipartite f g ρ) ↔ IsPPT ρ := by
  constructor
  · intro h
    have hret := isPPT_localCongruence (embedMatrix f)ᴴ (embedMatrix g)ᴴ h
    rwa [retract_embedBipartite] at hret
  · exact isPPT_localCongruence (embedMatrix f) (embedMatrix g)

theorem inSchmidtCone_embedBipartite_iff {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {k : ℕ} (f : m₁ ↪ m₂) (g : n₁ ↪ n₂)
    (ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ) :
    InSchmidtCone k (embedBipartite f g ρ) ↔ InSchmidtCone k ρ := by
  constructor
  · intro h
    have hret := inSchmidtCone_localCongruence (embedMatrix f)ᴴ (embedMatrix g)ᴴ h
    rwa [retract_embedBipartite] at hret
  · exact inSchmidtCone_localCongruence (embedMatrix f) (embedMatrix g)

end TruthMines.QuquartPPTSchmidtNumber
