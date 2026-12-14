import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TruthMines.QuquartPPTSchmidtNumber.Basic
import TruthMines.QuquartPPTSchmidtNumber.Duality
import TruthMines.QuquartPPTSchmidtNumber.ConeSeparation
import TruthMines.QuquartPPTSchmidtNumber.LocalProjection
import TruthMines.QuquartPPTSchmidtNumber.DirectAndMapReductions
import TruthMines.QuquartPPTSchmidtNumber.ChoiPeelOff
import TruthMines.QuquartPPTSchmidtNumber.RankBoundedPeelOff
import TruthMines.QuquartPPTSchmidtNumber.SchurAndCompressionObstructions
import TruthMines.QuquartPPTSchmidtNumber.CoCPAndRankThreeElimination
import TruthMines.QuquartPPTSchmidtNumber.IdentityLiftAndQutritReduction
import TruthMines.QuquartPPTSchmidtNumber.TwoQubitAndAnisotropicPeel
import TruthMines.QuquartPPTSchmidtNumber.WoronowiczAndQutritDecomposability
import TruthMines.QuquartPPTSchmidtNumber.HodgeDualAndFourDimensionalSplit

/-!
# Codomain `2`-Frame Complete Positivity, Boundary Normal Factorization, Krylov Low-Rank Theorems (`2 ⊗ 4` Rank `≤ 4` & `3 ⊗ 4` Birank `(5, 5)`), and `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-Graph Dilation

Advances **Open Quantum Problems E35** (`https://openquantumproblems.com/p/E35`, `4 ⊗ 4`) and
**Yang–Leung–Tang Question 3.9** (`arXiv:1603.03534`, `3 ⊗ 4`) across four tightly coupled results:

## Main results
1. **Codomain-Only `2`-Frame Complete-Positivity Equivalence & `Gr(2, 4)` Full-Map Hodge-Dual CP**
   (`hasSchmidtRankAtMost_two_right_fin2`, `isCompletelyPositive_of_isTwoPositive_codomain_fin2`,
   `isTwoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive`,
   `hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive`):
   every `2`-positive linear map `Ψ : M_m(ℂ) →ₗ[ℂ] M_2(ℂ)` (for arbitrary domain `m`) is
   **completely positive**, and `Φ : M_m(ℂ) →ₗ[ℂ] M_{r+2}(ℂ)` is `2`-positive if and only if
   `codomainCongruenceMap Vᴴ Φ : M_m(ℂ) →ₗ[ℂ] M_2(ℂ)` is **completely positive** for every
   isometric `2`-frame `V ∈ St(2, r + 2)`. In particular, for every `2`-positive map
   `Φ : M_m(ℂ) →ₗ[ℂ] M_4(ℂ)` and every unitary `2 + 2` splitting `[V | W] ∈ U(4)`, both full
   diagonal block maps `Vᴴ Φ(·) V` and `Wᴴ Φ(·) W` and every tilted `2`-frame compression
   `(V R₁ + W R₂)ᴴ Φ(·) (V R₁ + W R₂)` are unconditionally completely positive.
2. **Boundary First-Variation Normal Factorization for Extremal `2`-Positive Maps**
   (`choiMatrix_mulVec_eq_vecTensor_normal_of_sr2_zero`,
   `alice_orthog_normal_of_sr2_zero`):
   at any Schmidt-rank-`≤ 2` boundary zero `⟨ψ, C_Ψ ψ⟩ = 0` (`ψ = x₀ ⊗ V_{·,0} + x₁ ⊗ V_{·,1}`) of
   a `2`-positive map `Ψ : M_m(ℂ) →ₗ[ℂ] M_3(ℂ)` with `[V | w] ∈ U(3)`, `C_Ψ ψ` factors as a pure
   product vector `a ⊗ w` along the orthogonal normal `w` with `a ⊥ x₀` and `a ⊥ x₁`.
3. **Krylov Invariant-Subspace Bilinear Zero Theorems & Unconditional `2 ⊗ 4` Rank-`≤ 4` /
   `3 ⊗ 4` Rank-`≤ 5` (Birank-`(5, 5)`) Settlement**
   (`exists_bilinear_zero_fin2`, `exists_bilinear_zero_fin3_succ`,
   `isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four`,
   `inSchmidtCone_two_of_isPPT_fin3_fin4_of_rank_or_ptRank_le_five`):
   gives a pure matrix-algebraic proof (via trace contradiction, Krylov observability determinants,
   Cayley–Hamilton, and Axler's polynomial factorization over `ℂ`) that every bilinear pencil
   `ℂ² × ℂⁿ → ℂⁿ` and `ℂ³ × ℂⁿ → ℂⁿ⁺¹` (`n ≥ 1`) admits a nonzero product zero. Consequently:
   * Every `2 ⊗ 4` `IsPPT` operator with `rank(ρ) ≤ 4` or `rank(ρ^{T_B}) ≤ 4` is **unconditionally
     separable** (sharp Kraus–Cirac–Karnas–Lewenstein threshold, matching Horodecki's `(5, 5)` bound).
   * Every `3 ⊗ 4` `IsPPT` operator with `rank(ρ) ≤ 5` or `rank(ρ^{T_B}) ≤ 5` — covering **all
     birank-`(5, 5)`, `(5, k)`, and `(k, 5)` edge and non-edge `3 ⊗ 4` PPT entangled states** —
     lies unconditionally in `InSchmidtCone 2`.
4. **`3 ⊗ 3 ↪ 4 ⊗ 3` Schur-Graph Dilation, Exact Trace Cancellation, Scale Gauge Invariance,
   Unconditional Separable Theorem, and Question 3.9 Bridge**
   (`schurGraphMatrix`, `schurGraphDilate`, `trace_choiIdentityLift_mul_schurGraphDilate`,
   `inSchmidtCone_schurGraphDilate_smul_iff`, `inSchmidtCone_two_schurGraphDilate_of_isSeparable`,
   `isDecomposableMap_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two`,
   `not_qutritQuquartSN3_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two`).
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators
open Polynomial

/-! ### Section 1: Codomain-only `2`-frame complete-positivity characterization of `2`-positivity -/

/-- Every bipartite vector in `ℂ^m ⊗ ℂ²` automatically has Schmidt rank at most `2`. -/
theorem hasSchmidtRankAtMost_two_right_fin2 {m : Type*} [Fintype m] [DecidableEq m]
    (ξ : m × Fin 2 → ℂ) :
    HasSchmidtRankAtMost 2 ξ := by
  refine ⟨fun s i => ξ (i, s), fun s t => if t = s then 1 else 0, ?_⟩
  ext ⟨i, t⟩
  fin_cases t <;> simp [vecTensor_apply]

/-- **Universal Complete Positivity of `2`-Positive Maps into `M_2(ℂ)`**:
for any finite domain type `m`, every `2`-positive linear map `Ψ : M_m(ℂ) →ₗ[ℂ] M_2(ℂ)` is
unconditionally completely positive. -/
theorem isCompletelyPositive_of_isTwoPositive_codomain_fin2
    {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : IsKPositive 2 Ψ) :
    IsCompletelyPositive Ψ := by
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
  exact posSemidef_of_dotProduct_mulVec_nonneg fun ξ =>
    (isKPositive_iff_choiMatrix_dotProduct_nonneg 2 Ψ).mp hΨ ξ
      (hasSchmidtRankAtMost_two_right_fin2 ξ)

private theorem choiMatrix_codomainCongruence_mulVec_apply {m n k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (V : Matrix n k ℂ) (ξ : m × k → ℂ)
    (i : m) (s : k) :
    let ψ : m × n → ℂ := fun p => ∑ t : k, V p.2 t * ξ (p.1, t)
    ((choiMatrix (codomainCongruenceMap Vᴴ Φ)).mulVec ξ) (i, s) =
      ∑ a : n, star (V a s) * ((choiMatrix Φ).mulVec ψ) (i, a) := by
  intro ψ
  have hC : ∀ (j : m) (t : k),
      choiMatrix (codomainCongruenceMap Vᴴ Φ) (i, s) (j, t) =
        ∑ a : n, ∑ b : n, star (V a s) * choiMatrix Φ (i, a) (j, b) * V b t := by
    intro j t
    rw [choiMatrix_apply, codomainCongruenceMap_apply, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, choiMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hC, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ψ]
  calc
    (∑ j : m, ∑ t : k,
        (∑ a : n, ∑ b : n, star (V a s) * choiMatrix Φ (i, a) (j, b) * V b t) * ξ (j, t))
        = ∑ j : m, ∑ a : n,
            star (V a s) *
              ∑ b : n, choiMatrix Φ (i, a) (j, b) * ∑ t : k, V b t * ξ (j, t) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a : n, star (V a s) *
          ∑ j : m, ∑ b : n, choiMatrix Φ (i, a) (j, b) * ∑ t : k, V b t * ξ (j, t) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

private theorem choiMatrix_codomainCongruence_quad {m n k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (V : Matrix n k ℂ) (ξ : m × k → ℂ) :
    let ψ : m × n → ℂ := fun p => ∑ t : k, V p.2 t * ξ (p.1, t)
    star ξ ⬝ᵥ (choiMatrix (codomainCongruenceMap Vᴴ Φ)).mulVec ξ =
      star ψ ⬝ᵥ (choiMatrix Φ).mulVec ψ := by
  intro ψ
  rw [dotProduct, Fintype.sum_prod_type, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, choiMatrix_codomainCongruence_mulVec_apply Φ V ξ i, ψ,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

private theorem exists_twoFrame_spanning_pair {r : ℕ} (w₀ w₁ : Fin (r + 2) → ℂ) :
    ∃ (V : Matrix (Fin (r + 2)) (Fin 2) ℂ) (c₀ c₁ : Fin 2 → ℂ),
      Vᴴ * V = 1 ∧ V.mulVec c₀ = w₀ ∧ V.mulVec c₁ = w₁ := by
  have hex_perp : ∀ e₁ : Fin (r + 2) → ℂ, star e₁ ⬝ᵥ e₁ = 1 →
      ∃ e₂ : Fin (r + 2) → ℂ, star e₂ ⬝ᵥ e₂ = 1 ∧ star e₁ ⬝ᵥ e₂ = 0 := by
    intro e₁ _
    let i₀ : Fin (r + 2) := ⟨0, by omega⟩
    let i₁ : Fin (r + 2) := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by intro h; injection h with h'; omega
    by_cases h01 : e₁ i₀ = 0 ∧ e₁ i₁ = 0
    · refine ⟨Pi.single i₀ 1, ?_, ?_⟩
      · simp [dotProduct, Pi.single_apply]
      · simp [dotProduct, Pi.single_apply, h01.1]
    · let v : Fin (r + 2) → ℂ :=
        star (e₁ i₁) • Pi.single i₀ (1 : ℂ) - star (e₁ i₀) • Pi.single i₁ (1 : ℂ)
      have hv_ne : v ≠ 0 := by
        intro hv0; apply h01
        have h_at0 : star (e₁ i₁) = 0 := by
          simpa [v, Pi.single_apply, hi₀₁, Ne.symm hi₀₁] using congrFun hv0 i₀
        have h_at1 : -star (e₁ i₀) = 0 := by
          simpa [v, Pi.single_apply, hi₀₁, Ne.symm hi₀₁] using congrFun hv0 i₁
        exact ⟨star_eq_zero.mp (neg_eq_zero.mp h_at1), star_eq_zero.mp h_at0⟩
      let sv : ℝ := ∑ b : Fin (r + 2), Complex.normSq (v b)
      have hsv_pos : 0 < sv := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) fun h0 => hv_ne ?_
        ext b
        exact Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm b
            (Finset.mem_univ b))
      let nv : ℝ := Real.sqrt sv
      have hnv_ne : nv ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsv_pos)
      have hnv_sq : nv ^ 2 = sv := Real.sq_sqrt (le_of_lt hsv_pos)
      let e₂ : Fin (r + 2) → ℂ := (((nv⁻¹ : ℝ) : ℂ)) • v
      refine ⟨e₂, ?_, ?_⟩
      · have hv_dot : star v ⬝ᵥ v = (sv : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, sv]
          norm_cast
        change star ((((nv⁻¹ : ℝ) : ℂ)) • v) ⬝ᵥ ((((nv⁻¹ : ℝ) : ℂ)) • v) = 1
        rw [star_smul, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul]
        have h1 : nv⁻¹ * (nv⁻¹ * sv) = 1 := by rw [← hnv_sq]; field_simp [hnv_ne]
        simpa using congr_arg (fun t : ℝ => (t : ℂ)) h1
      · have hev : star e₁ ⬝ᵥ v = 0 := by
          dsimp [v]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
          simp [dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
        dsimp [e₂]; rw [dotProduct_smul, hev, smul_zero]
  have hnorm_vec : ∀ w : Fin (r + 2) → ℂ, w ≠ 0 →
      ∃ (e : Fin (r + 2) → ℂ) (c : ℂ), star e ⬝ᵥ e = 1 ∧ w = c • e := by
    intro w hw
    let sw : ℝ := ∑ b : Fin (r + 2), Complex.normSq (w b)
    have hsw_pos : 0 < sw := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) fun h0 => hw ?_
      ext b
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h0.symm b
          (Finset.mem_univ b))
    let nw : ℝ := Real.sqrt sw
    have hnw_ne : nw ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsw_pos)
    have hnw_sq : nw ^ 2 = sw := Real.sq_sqrt (le_of_lt hsw_pos)
    let e : Fin (r + 2) → ℂ := (((nw⁻¹ : ℝ) : ℂ)) • w
    refine ⟨e, (nw : ℂ), ?_, ?_⟩
    · have hw_dot : star w ⬝ᵥ w = (sw : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, sw]
        norm_cast
      change star ((((nw⁻¹ : ℝ) : ℂ)) • w) ⬝ᵥ ((((nw⁻¹ : ℝ) : ℂ)) • w) = 1
      rw [star_smul, smul_dotProduct, dotProduct_smul, hw_dot, smul_eq_mul, smul_eq_mul]
      have h1 : nw⁻¹ * (nw⁻¹ * sw) = 1 := by rw [← hnw_sq]; field_simp [hnw_ne]
      simpa using congr_arg (fun t : ℝ => (t : ℂ)) h1
    · ext b
      change w b = (nw : ℂ) * (((nw⁻¹ : ℝ) : ℂ) * w b)
      have h1 : (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw_ne
      rw [← mul_assoc, h1, one_mul]
  have hmk : ∀ (e₁ e₂ : Fin (r + 2) → ℂ),
      star e₁ ⬝ᵥ e₁ = 1 → star e₂ ⬝ᵥ e₂ = 1 → star e₁ ⬝ᵥ e₂ = 0 →
      ∀ (a₀ b₀ a₁ b₁ : ℂ),
      w₀ = a₀ • e₁ + b₀ • e₂ → w₁ = a₁ • e₁ + b₁ • e₂ →
      ∃ (V : Matrix (Fin (r + 2)) (Fin 2) ℂ) (c₀ c₁ : Fin 2 → ℂ),
        Vᴴ * V = 1 ∧ V.mulVec c₀ = w₀ ∧ V.mulVec c₁ = w₁ := by
    intro e₁ e₂ h11 h22 h12 a₀ b₀ a₁ b₁ hw₀ hw₁
    let V : Matrix (Fin (r + 2)) (Fin 2) ℂ := Matrix.of fun b s => if s = 0 then e₁ b else e₂ b
    refine ⟨V, ![a₀, b₀], ![a₁, b₁], ?_, ?_, ?_⟩
    · ext s t; rw [Matrix.mul_apply]
      fin_cases s <;> fin_cases t
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h11
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h12
      · have h21 : star e₂ ⬝ᵥ e₁ = 0 := by
          simpa [dotProduct, star_sum, star_mul', mul_comm] using congrArg star h12
        simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h21
      · simpa [V, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h22
    · ext b; simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw₀, mul_comm]
    · ext b; simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw₁, mul_comm]
  by_cases hw₀ : w₀ = 0
  · by_cases hw₁ : w₁ = 0
    · let e₁ : Fin (r + 2) → ℂ := Pi.single ⟨0, by omega⟩ 1
      have he₁ : star e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct, Pi.single_apply]
      obtain ⟨e₂, he₂, h12⟩ := hex_perp e₁ he₁
      exact hmk e₁ e₂ he₁ he₂ h12 0 0 0 0 (by simp [hw₀]) (by simp [hw₁])
    · obtain ⟨e₁, c₁, he₁, h1eq⟩ := hnorm_vec w₁ hw₁
      obtain ⟨e₂, he₂, h12⟩ := hex_perp e₁ he₁
      exact hmk e₁ e₂ he₁ he₂ h12 0 0 c₁ 0 (by simp [hw₀]) (by simp [h1eq])
  · obtain ⟨e₁, c₀, he₁, h0eq⟩ := hnorm_vec w₀ hw₀
    let α : ℂ := star e₁ ⬝ᵥ w₁
    let w₁' : Fin (r + 2) → ℂ := w₁ - α • e₁
    by_cases hw₁' : w₁' = 0
    · obtain ⟨e₂, he₂, h12⟩ := hex_perp e₁ he₁
      exact hmk e₁ e₂ he₁ he₂ h12 c₀ 0 α 0 (by simp [h0eq])
        (by rw [sub_eq_zero.mp hw₁']; simp)
    · obtain ⟨e₂, c₁', he₂, h1'eq⟩ := hnorm_vec w₁' hw₁'
      have h12 : star e₁ ⬝ᵥ e₂ = 0 := by
        have horth : star e₁ ⬝ᵥ w₁' = 0 := by
          dsimp [w₁', α]; rw [dotProduct_sub, dotProduct_smul, he₁, smul_eq_mul, mul_one, sub_self]
        have hc : c₁' ≠ 0 := by intro hc; apply hw₁'; rw [h1'eq, hc, zero_smul]
        rw [h1'eq, dotProduct_smul, smul_eq_mul] at horth
        exact (mul_eq_zero.mp horth).resolve_left hc
      exact hmk e₁ e₂ he₁ he₂ h12 c₀ 0 α c₁' (by simp [h0eq])
        (by
          have hw₁_eq : w₁ = α • e₁ + w₁' := by dsimp [w₁']; abel
          rw [hw₁_eq, h1'eq])

/-- **Exact Codomain-Only `2`-Frame Complete-Positivity Characterization of `2`-Positivity**:
a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_{r+2}(ℂ)` is `2`-positive if and only if for every isometric
`2`-frame `V : Matrix (Fin (r + 2)) (Fin 2) ℂ` (`Vᴴ * V = 1`), the codomain-compressed map
`codomainCongruenceMap Vᴴ Φ : M_m(ℂ) →ₗ[ℂ] M_2(ℂ)` is **completely positive**. -/
theorem isTwoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive
    {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) :
    IsKPositive 2 Φ ↔
      ∀ V : Matrix (Fin (r + 2)) (Fin 2) ℂ, Vᴴ * V = 1 →
        IsCompletelyPositive (codomainCongruenceMap Vᴴ Φ) := by
  constructor
  · intro hΦ V _
    exact isCompletelyPositive_of_isTwoPositive_codomain_fin2
      (isKPositive_codomainCongruenceMap Vᴴ hΦ)
  · intro hall
    rw [isKPositive_iff_choiMatrix_dotProduct_nonneg]
    intro ψ hSR
    rcases hSR with ⟨u, w, rfl⟩
    obtain ⟨V, c₀, c₁, hV, hc₀, hc₁⟩ := exists_twoFrame_spanning_pair (w 0) (w 1)
    let ξ : m × Fin 2 → ℂ := fun p => u 0 p.1 * c₀ p.2 + u 1 p.1 * c₁ p.2
    have hψ_eq : (∑ a : Fin 2, vecTensor (u a) (w a)) =
        fun p : m × Fin (r + 2) => ∑ s : Fin 2, V p.2 s * ξ (p.1, s) := by
      ext ⟨i, b⟩
      have h0 := congrFun hc₀ b
      have h1 := congrFun hc₁ b
      simp only [Fin.sum_univ_two, Pi.add_apply, vecTensor_apply, ← h0, ← h1, Matrix.mulVec,
        dotProduct, ξ]
      ring
    rw [hψ_eq, ← choiMatrix_codomainCongruence_quad Φ V ξ]
    have hCP := (isCompletelyPositive_iff_choiMatrix_posSemidef _).mp (hall V hV)
    exact hCP.dotProduct_mulVec_nonneg ξ

/-- **Unconditional `Gr(2, 4)` Full-Map Hodge-Dual & Tilted `2`-Frame Complete Positivity**:
for every `2`-positive linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_4(ℂ)` (covering `m = 4` for `E35` and `m = 3`
for `3 ⊗ 4`) and every unitary `2 + 2` splitting `[V | W] ∈ U(4)`, both full diagonal block maps
`codomainCongruenceMap Vᴴ Φ` and `codomainCongruenceMap Wᴴ Φ : M_m(ℂ) →ₗ[ℂ] M_2(ℂ)` and every
tilted `2`-frame compression `codomainCongruenceMap (V * R₁ + W * R₂)ᴴ Φ` (`R₁, R₂ ∈ M_2(ℂ)`) are
unconditionally completely positive. -/
theorem hodgeDual_fullMap_twoFrame_compressions_isCompletelyPositive
    {m : Type*} [Fintype m] [DecidableEq m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hΦ : IsKPositive 2 Φ)
    {V W : Matrix (Fin 4) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    IsCompletelyPositive (codomainCongruenceMap Vᴴ Φ) ∧
      IsCompletelyPositive (codomainCongruenceMap Wᴴ Φ) ∧
      ∀ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℂ,
        IsCompletelyPositive (codomainCongruenceMap (V * R₁ + W * R₂)ᴴ Φ) := by
  have hall :=
    (isTwoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive (r := 2) Φ).mp hΦ
  refine ⟨hall V hV, hall W hW, fun R₁ R₂ => ?_⟩
  exact isCompletelyPositive_of_isTwoPositive_codomain_fin2
    (isKPositive_codomainCongruenceMap (V * R₁ + W * R₂)ᴴ hΦ)

/-! ### Section 2: Boundary first-variation normal factorization for extremal `2`-positive maps -/

/-- **Boundary Normal Product Factorization at Schmidt-Rank-`≤ 2` Zeros on `M_m(ℂ) →ₗ[ℂ] M_3(ℂ)`**:
let `Ψ : M_m(ℂ) →ₗ[ℂ] M_3(ℂ)` be `2`-positive, let `[V | w] ∈ U(3)` (`Vᴴ * V = 1`, `V * Vᴴ + pureProj w = 1`),
and suppose `ψ = x₀ ⊗ V_{·,0} + x₁ ⊗ V_{·,1}` achieves boundary equality
`(star ψ ⬝ᵥ (choiMatrix Ψ).mulVec ψ).re = 0`. Then `(choiMatrix Ψ).mulVec ψ` vanishes on
`ℂ^m ⊗ range(V)` and factors identically as the product vector `vecTensor a w` along the
complementary normal `w`, where `a i = ∑ b : Fin 3, star (w b) * ((choiMatrix Ψ).mulVec ψ) (i, b)`. -/
theorem choiMatrix_mulVec_eq_vecTensor_normal_of_sr2_zero
    {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ} (hΨ : IsKPositive 2 Ψ)
    {V : Matrix (Fin 3) (Fin 2) ℂ} {w : Fin 3 → ℂ}
    (hV : Vᴴ * V = 1) (hVw : V * Vᴴ + pureProj w = 1)
    (x₀ x₁ : m → ℂ)
    (hzero :
      let ψ := vecTensor x₀ (fun b => V b 0) + vecTensor x₁ (fun b => V b 1)
      (star ψ ⬝ᵥ (choiMatrix Ψ).mulVec ψ).re = 0) :
    let ψ := vecTensor x₀ (fun b => V b 0) + vecTensor x₁ (fun b => V b 1)
    let a : m → ℂ := fun i => ∑ b : Fin 3, star (w b) * ((choiMatrix Ψ).mulVec ψ) (i, b)
    (choiMatrix Ψ).mulVec ψ = vecTensor a w := by
  intro ψ a
  have hCP : (choiMatrix (codomainCongruenceMap Vᴴ Ψ)).PosSemidef :=
    (isCompletelyPositive_iff_choiMatrix_posSemidef _).mp
      ((isTwoPositive_iff_forall_twoFrame_codomainCongruence_isCompletelyPositive (r := 1) Ψ).mp
        hΨ V hV)
  let ξ : m × Fin 2 → ℂ := fun p => if p.2 = 0 then x₀ p.1 else x₁ p.1
  have hψ_eq : (fun p : m × Fin 3 => ∑ s : Fin 2, V p.2 s * ξ (p.1, s)) = ψ := by
    ext ⟨i, b⟩
    simp [ψ, ξ, vecTensor_apply, Fin.sum_univ_two, mul_comm]
  have hquad_re : (star ξ ⬝ᵥ (choiMatrix (codomainCongruenceMap Vᴴ Ψ)).mulVec ξ).re = 0 := by
    rw [choiMatrix_codomainCongruence_quad Ψ V ξ, hψ_eq]
    exact hzero
  have hquad_c : star ξ ⬝ᵥ (choiMatrix (codomainCongruenceMap Vᴴ Ψ)).mulVec ξ = 0 := by
    have him : (star ξ ⬝ᵥ (choiMatrix (codomainCongruenceMap Vᴴ Ψ)).mulVec ξ).im = 0 :=
      (Complex.nonneg_iff.mp (hCP.dotProduct_mulVec_nonneg ξ)).2.symm
    exact Complex.ext hquad_re him
  have hker : (choiMatrix (codomainCongruenceMap Vᴴ Ψ)).mulVec ξ = 0 :=
    (posSemidef_dotProduct_mulVec_eq_zero_iff hCP ξ).mp hquad_c
  have hV_orth : ∀ (i : m) (s : Fin 2),
      ∑ b : Fin 3, star (V b s) * ((choiMatrix Ψ).mulVec ψ) (i, b) = 0 := by
    intro i s
    have hs := congrFun hker (i, s)
    rw [choiMatrix_codomainCongruence_mulVec_apply Ψ V ξ i s, hψ_eq] at hs
    exact hs
  ext ⟨i, b⟩
  let y : Fin 3 → ℂ := fun c => ((choiMatrix Ψ).mulVec ψ) (i, c)
  have hy : ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec y) b = y b := by rw [Matrix.one_mulVec]
  calc
    ((choiMatrix Ψ).mulVec ψ) (i, b) = ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec y) b := hy.symm
    _ = ((V * Vᴴ + pureProj w).mulVec y) b := by rw [hVw]
    _ = ∑ c : Fin 3, (V * Vᴴ + pureProj w) b c * y c := by rfl
    _ = (∑ s : Fin 2, V b s * ∑ c : Fin 3, star (V c s) * y c) +
          (∑ c : Fin 3, star (w c) * y c) * w b := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pureProj_apply,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => by ring
      · refine Finset.sum_congr rfl fun c _ => by ring
    _ = vecTensor a w (i, b) := by
      have h1 : (∑ s : Fin 2, V b s * ∑ c : Fin 3, star (V c s) * y c) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [hV_orth i s, mul_zero]
      rw [h1, zero_add]
      rfl

/-- **First-Variation Alice Orthogonality at Boundary Schmidt-Rank-`≤ 2` Zeros**:
under the hypotheses of `choiMatrix_mulVec_eq_vecTensor_normal_of_sr2_zero` with unit normal
`star w ⬝ᵥ w = 1`, tilting `V` infinitesimally toward `w` preserves Schmidt rank `≤ 2` and forces
the normal amplitude vector `a` to be orthogonal to both Alice components `x₀` and `x₁`:
`star x₀ ⬝ᵥ a = 0 ∧ star x₁ ⬝ᵥ a = 0`. -/
theorem alice_orthog_normal_of_sr2_zero
    {m : Type*} [Fintype m] [DecidableEq m]
    {Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ} (hΨ : IsKPositive 2 Ψ)
    {V : Matrix (Fin 3) (Fin 2) ℂ} {w : Fin 3 → ℂ}
    (hV : Vᴴ * V = 1) (hw : star w ⬝ᵥ w = 1) (hVw : V * Vᴴ + pureProj w = 1)
    (x₀ x₁ : m → ℂ)
    (hzero :
      let ψ := vecTensor x₀ (fun b => V b 0) + vecTensor x₁ (fun b => V b 1)
      (star ψ ⬝ᵥ (choiMatrix Ψ).mulVec ψ).re = 0) :
    let ψ := vecTensor x₀ (fun b => V b 0) + vecTensor x₁ (fun b => V b 1)
    let a : m → ℂ := fun i => ∑ b : Fin 3, star (w b) * ((choiMatrix Ψ).mulVec ψ) (i, b)
    star x₀ ⬝ᵥ a = 0 ∧ star x₁ ⬝ᵥ a = 0 := by
  intro ψ a
  have hfac : (choiMatrix Ψ).mulVec ψ = vecTensor a w :=
    choiMatrix_mulVec_eq_vecTensor_normal_of_sr2_zero hΨ hV hVw x₀ x₁ hzero
  have h1pos : IsKPositive 1 Ψ := isKPositive_anti (by decide : 1 ≤ 2) hΨ
  have hCH : (choiMatrix Ψ).IsHermitian := isHermitian_choiMatrix_of_isKPositive (le_refl 1) h1pos
  have hre_zero : ∀ c₀ c₁ : ℂ,
      (star (c₀ • x₀ + c₁ • x₁) ⬝ᵥ a).re = 0 := by
    intro c₀ c₁
    let u_c : m → ℂ := c₀ • x₀ + c₁ • x₁
    let δ : m × Fin 3 → ℂ := vecTensor u_c w
    have hcross1 : star δ ⬝ᵥ (choiMatrix Ψ).mulVec ψ = star u_c ⬝ᵥ a := by
      rw [hfac]
      calc
        star (vecTensor u_c w) ⬝ᵥ vecTensor a w
            = (star u_c ⬝ᵥ a) * (star w ⬝ᵥ w) := by
              simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vecTensor_apply,
                star_mul']
              symm
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = star u_c ⬝ᵥ a := by rw [hw, mul_one]
    have hcross2 : star ψ ⬝ᵥ (choiMatrix Ψ).mulVec δ = star (star u_c ⬝ᵥ a) := by
      have hher : star ψ ⬝ᵥ (choiMatrix Ψ).mulVec δ =
          star (star δ ⬝ᵥ (choiMatrix Ψ).mulVec ψ) := by
        conv_lhs => rw [← hCH.eq]
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hher, hcross1]
    have hquad_t : ∀ t : ℝ,
        0 ≤ 2 * t * (star u_c ⬝ᵥ a).re +
          t ^ 2 * (star δ ⬝ᵥ (choiMatrix Ψ).mulVec δ).re := by
      intro t
      let ψ_t : m × Fin 3 → ℂ :=
        vecTensor x₀ ((fun b => V b 0) + ((t : ℂ) * c₀) • w) +
          vecTensor x₁ ((fun b => V b 1) + ((t : ℂ) * c₁) • w)
      have hSR_t : HasSchmidtRankAtMost 2 ψ_t := by
        refine ⟨![x₀, x₁],
          ![(fun b => V b 0) + ((t : ℂ) * c₀) • w, (fun b => V b 1) + ((t : ℂ) * c₁) • w], ?_⟩
        ext p; simp [ψ_t, Fin.sum_univ_two]
      have hnn := (Complex.nonneg_iff.mp
        ((isKPositive_iff_choiMatrix_dotProduct_nonneg 2 Ψ).mp hΨ ψ_t hSR_t)).1
      have hψ_t_eq : ψ_t = ψ + (t : ℂ) • δ := by
        ext ⟨i, b⟩
        simp only [ψ_t, ψ, δ, u_c, Pi.add_apply, Pi.smul_apply, vecTensor_apply, smul_eq_mul]
        ring
      rw [hψ_t_eq] at hnn
      have hexp : star (ψ + (t : ℂ) • δ) ⬝ᵥ (choiMatrix Ψ).mulVec (ψ + (t : ℂ) • δ) =
          star ψ ⬝ᵥ (choiMatrix Ψ).mulVec ψ +
            (t : ℂ) * (star ψ ⬝ᵥ (choiMatrix Ψ).mulVec δ + star δ ⬝ᵥ (choiMatrix Ψ).mulVec ψ) +
            ((t : ℂ) * (t : ℂ)) * (star δ ⬝ᵥ (choiMatrix Ψ).mulVec δ) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct,
          dotProduct_add, smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_ofReal,
          smul_eq_mul]
        ring
      rw [hexp, hcross1, hcross2] at hnn
      have hz0 : (star ψ ⬝ᵥ (choiMatrix Ψ).mulVec ψ).re = 0 := hzero
      have hre_exp :
          (star ψ ⬝ᵥ (choiMatrix Ψ).mulVec ψ +
            (t : ℂ) * (star (star u_c ⬝ᵥ a) + star u_c ⬝ᵥ a) +
            ((t : ℂ) * (t : ℂ)) * (star δ ⬝ᵥ (choiMatrix Ψ).mulVec δ)).re =
          2 * t * (star u_c ⬝ᵥ a).re + t ^ 2 * (star δ ⬝ᵥ (choiMatrix Ψ).mulVec δ).re := by
        have htt : ((t : ℂ) * (t : ℂ)) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [htt]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re]
        rw [hz0]
        ring
      linarith
    let β : ℝ := (star u_c ⬝ᵥ a).re
    let γ : ℝ := (star δ ⬝ᵥ (choiMatrix Ψ).mulVec δ).re
    by_contra hβ
    rcases lt_or_gt_of_ne hβ with hlt | hgt
    · let D_den : ℝ := |γ| + 1
      have hD_pos : 0 < D_den := by positivity
      let t₀ : ℝ := -β / D_den
      have ht₀_pos : 0 < t₀ := div_pos (neg_pos.mpr hlt) hD_pos
      have hq := hquad_t t₀
      have hγ_le : γ ≤ D_den := by dsimp [D_den]; linarith [le_abs_self γ]
      have hsq_le : t₀ ^ 2 * γ ≤ t₀ ^ 2 * D_den :=
        mul_le_mul_of_nonneg_left hγ_le (sq_nonneg t₀)
      have hsimp : t₀ ^ 2 * D_den = -t₀ * β := by
        dsimp [t₀]; field_simp [ne_of_gt hD_pos]
      have hneg : t₀ * β < 0 := mul_neg_of_pos_of_neg ht₀_pos hlt
      linarith
    · let D_den : ℝ := |γ| + 1
      have hD_pos : 0 < D_den := by positivity
      let t₀ : ℝ := -β / D_den
      have ht₀_neg : t₀ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hgt) hD_pos
      have hq := hquad_t t₀
      have hγ_le : γ ≤ D_den := by dsimp [D_den]; linarith [le_abs_self γ]
      have hsq_le : t₀ ^ 2 * γ ≤ t₀ ^ 2 * D_den :=
        mul_le_mul_of_nonneg_left hγ_le (sq_nonneg t₀)
      have hsimp : t₀ ^ 2 * D_den = -t₀ * β := by
        dsimp [t₀]; field_simp [ne_of_gt hD_pos]
      have hneg : t₀ * β < 0 := mul_neg_of_neg_of_pos ht₀_neg hgt
      linarith
  have hvec_zero : ∀ (x : m → ℂ),
      (∀ c : ℂ, (star (c • x) ⬝ᵥ a).re = 0) → star x ⬝ᵥ a = 0 := by
    intro x hall
    have h1 := hall 1
    have hi := hall Complex.I
    rw [one_smul] at h1
    rw [star_smul, smul_dotProduct, smul_eq_mul] at hi
    have hstarI : star Complex.I = -Complex.I := by simp
    rw [hstarI] at hi
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at hi
    have him : (star x ⬝ᵥ a).im = 0 := by linarith
    exact Complex.ext h1 (by simpa using him)
  refine ⟨hvec_zero x₀ fun c => by simpa using hre_zero c 0,
    hvec_zero x₁ fun c => by simpa using hre_zero 0 c⟩

/-! ### Section 3: Krylov invariant-subspace bilinear zero theorems & low-rank `2 ⊗ 4` / `3 ⊗ 4` settlement -/

private theorem exists_root_of_pos_natDegree {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    ∃ z : ℂ, p.IsRoot z :=
  IsAlgClosed.exists_root p (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hp))

/-- **Two-Parameter Complex Matrix Pencil Zero Theorem (`ℂ² × ℂⁿ → ℂⁿ`)**:
for any `n ≥ 1` and square matrices `M₀, M₁ : M_n(ℂ)`, there exist `x : Fin 2 → ℂ` (`x ≠ 0`) and
`y : Fin n → ℂ` (`y ≠ 0`) such that `(x 0 • M₀ + x 1 • M₁).mulVec y = 0`. -/
theorem exists_bilinear_zero_fin2 {n : ℕ} (hn : 0 < n)
    (M₀ M₁ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (x : Fin 2 → ℂ) (y : Fin n → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ (x 0 • M₀ + x 1 • M₁).mulVec y = 0 := by
  by_cases hdet : M₁.det = 0
  · obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨![0, 1], y, fun h => one_ne_zero (congrFun h 1), hy_ne, ?_⟩
    simp [hy0]
  · have hU : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hdet
    let A : Matrix (Fin n) (Fin n) ℂ := M₁⁻¹ * M₀
    have hdeg : 0 < A.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact hn
    obtain ⟨μ, hroot⟩ := exists_root_of_pos_natDegree hdeg
    have hdet_μ : (Matrix.scalar (Fin n) μ - A).det = 0 := by
      rw [← Matrix.eval_charpoly A μ]
      exact hroot
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_μ
    have hAy : A.mulVec y = μ • y := by
      have h1 : (Matrix.scalar (Fin n) μ).mulVec y - A.mulVec y = 0 := by
        rwa [Matrix.sub_mulVec] at hy0
      have hsc : (Matrix.scalar (Fin n) μ).mulVec y = μ • y := by
        ext i
        simp [Matrix.scalar, Matrix.mulVec_diagonal]
      rw [hsc] at h1
      exact (sub_eq_zero.mp h1).symm
    have hM₀y : M₀.mulVec y = μ • M₁.mulVec y := by
      have h2 := congrArg M₁.mulVec hAy
      dsimp [A] at h2
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M₁ hU, Matrix.one_mul,
        Matrix.mulVec_smul] at h2
      exact h2
    refine ⟨![1, -μ], y, fun h => one_ne_zero (congrFun h 0), hy_ne, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
      Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, hM₀y, add_neg_cancel]

/-- Krylov observability matrix `W(A, r)_{k, j} = ∑ i, r i * (A ^ k) i j` on `M_n(ℂ)`. -/
def krylovObsMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j => ∑ i : Fin n, r i * (A ^ k.1) i j

private theorem krylovObsMatrix_mulVec_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (r y : Fin n → ℂ) (k : Fin n) :
    ((krylovObsMatrix A r).mulVec y) k = r ⬝ᵥ ((A ^ k.1).mulVec y) := by
  simp only [krylovObsMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Krylov Invariant-Subspace Eigenpair Lemma** (via Cayley–Hamilton + Axler polynomial
factorization): if `det(krylovObsMatrix A r) = 0` (`n ≥ 1`), then `A` admits a nonzero eigenvector
`z ≠ 0` (`A.mulVec z = μ • z`) annihilated by the linear form `r` (`r ⬝ᵥ z = 0`). -/
private theorem exists_eigenpair_in_ker_of_krylovObsMatrix_det_eq_zero {n : ℕ} (_hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ)
    (hdet : (krylovObsMatrix A r).det = 0) :
    ∃ (μ : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧ A.mulVec z = μ • z ∧ r ⬝ᵥ z = 0 := by
  obtain ⟨y₀, hy₀_ne, hy₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hbase : ∀ k : ℕ, k < n → r ⬝ᵥ ((A ^ k).mulVec y₀) = 0 := by
    intro k hk
    have h1 := congrFun hy₀_ker ⟨k, hk⟩
    rwa [krylovObsMatrix_mulVec_apply] at h1
  let pA : Polynomial ℂ := A.charpoly
  have hpA_deg : pA.natDegree = n := by
    dsimp [pA]; rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpA_monic : pA.Monic := Matrix.charpoly_monic A
  have hpA_top : pA.coeff n = 1 := by rw [← hpA_deg]; exact hpA_monic.leadingCoeff
  have hAn_eq : A ^ n = -∑ i ∈ Finset.range n, pA.coeff i • A ^ i := by
    have hCH : Polynomial.aeval A pA = 0 := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, hpA_deg, Finset.sum_range_succ, hpA_top, one_smul] at hCH
    exact eq_neg_of_add_eq_zero_right hCH
  have hall_pow : ∀ m : ℕ, r ⬝ᵥ ((A ^ m).mulVec y₀) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hlt : m < n
      · exact hbase m hlt
      · push Not at hlt
        have hm_eq : m = (m - n) + n := (Nat.sub_add_cancel hlt).symm
        rw [hm_eq, pow_add, hAn_eq, Matrix.mul_neg, Matrix.neg_mulVec, dotProduct_neg,
          neg_eq_zero, Matrix.mul_sum]
        have hsum_mv : (∑ x ∈ Finset.range n, A ^ (m - n) * (pA.coeff x • A ^ x)).mulVec y₀ =
            ∑ x ∈ Finset.range n, pA.coeff x • ((A ^ ((m - n) + x)).mulVec y₀) := by
          ext j
          rw [Finset.sum_apply]
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
            Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, ← pow_add]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_mv, dotProduct_sum]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxn : x < n := Finset.mem_range.mp hx
        rw [dotProduct_smul, ih ((m - n) + x) (by omega), smul_zero]
  have haeval_orth : ∀ q : Polynomial ℂ, r ⬝ᵥ ((Polynomial.aeval A q).mulVec y₀) = 0 := by
    intro q
    rw [Polynomial.aeval_eq_sum_range]
    have hsum_mv : (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • A ^ i).mulVec y₀ =
        ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • ((A ^ i).mulVec y₀) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
        Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_mv, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dotProduct_smul, hall_pow i, smul_zero]
  have hfactor : ∀ (d : ℕ) (p : Polynomial ℂ),
      p.natDegree = d → p ≠ 0 → (Polynomial.aeval A p).mulVec y₀ = 0 →
      ∃ (μ : ℂ) (z : Fin n → ℂ), z ≠ 0 ∧ A.mulVec z = μ • z ∧ r ⬝ᵥ z = 0 := by
    intro d
    induction d with
    | zero =>
      intro p hd hp_ne hann
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hc_ne : p.coeff 0 ≠ 0 := fun hc => hp_ne (by rw [hpC, hc, map_zero])
      rw [hpC] at hann
      have hsc : (Polynomial.aeval A (Polynomial.C (p.coeff 0))).mulVec y₀ = (p.coeff 0) • y₀ := by
        ext j
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
      rw [hsc] at hann
      exact absurd ((smul_eq_zero.mp hann).resolve_left hc_ne) hy₀_ne
    | succ d ih =>
      intro p hd hp_ne hann
      obtain ⟨μ, hroot⟩ := exists_root_of_pos_natDegree (by omega : 0 < p.natDegree)
      obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hX_ne : (Polynomial.X - Polynomial.C μ : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero μ
      have hq_ne : q ≠ 0 := fun hq0 => hp_ne (by rw [hpq, hq0, mul_zero])
      have hq_deg : q.natDegree = d := by
        have hmul_deg := Polynomial.natDegree_mul hX_ne hq_ne
        rw [← hpq, hd, Polynomial.natDegree_X_sub_C] at hmul_deg
        omega
      let z : Fin n → ℂ := (Polynomial.aeval A q).mulVec y₀
      by_cases hz : z = 0
      · exact ih q hq_deg hq_ne hz
      · refine ⟨μ, z, hz, ?_, haeval_orth q⟩
        have haev_mul : (Polynomial.aeval A p).mulVec y₀ =
            A.mulVec z - μ • z := by
          rw [hpq, map_mul, ← Matrix.mulVec_mulVec]
          change ((Polynomial.aeval A (Polynomial.X - Polynomial.C μ)).mulVec z) = _
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hann] at haev_mul
        exact sub_eq_zero.mp haev_mul.symm
  exact hfactor n pA hpA_deg hpA_monic.ne_zero
    (by rw [Matrix.aeval_self_charpoly A, Matrix.zero_mulVec])

private def HasTopCoeff (m : ℕ) (c : ℂ) (f : Polynomial ℂ) : Prop :=
  (∀ d : ℕ, m < d → f.coeff d = 0) ∧ f.coeff m = c

private theorem hasTopCoeff_zero (m : ℕ) : HasTopCoeff m 0 0 :=
  ⟨fun _ _ => Polynomial.coeff_zero _, Polynomial.coeff_zero _⟩

private theorem hasTopCoeff_C (c : ℂ) : HasTopCoeff 0 c (Polynomial.C c) := by
  refine ⟨fun d hd => ?_, Polynomial.coeff_C_zero⟩
  rw [Polynomial.coeff_C]
  have hne : d ≠ 0 := by omega
  simp [hne]

private theorem hasTopCoeff_linear (c₀ c₁ : ℂ) :
    HasTopCoeff 1 c₁ (Polynomial.C c₀ + Polynomial.X * Polynomial.C c₁) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.X_mul_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X]
    have hd0 : d ≠ 0 := by omega
    have hd1 : 1 ≠ d := by omega
    simp [hd0, hd1]
  · rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.X_mul_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X]
    simp

private theorem hasTopCoeff_add {m : ℕ} {c₁ c₂ : ℂ} {f₁ f₂ : Polynomial ℂ}
    (h₁ : HasTopCoeff m c₁ f₁) (h₂ : HasTopCoeff m c₂ f₂) :
    HasTopCoeff m (c₁ + c₂) (f₁ + f₂) :=
  ⟨fun d hd => by rw [Polynomial.coeff_add, h₁.1 d hd, h₂.1 d hd, add_zero],
   by rw [Polynomial.coeff_add, h₁.2, h₂.2]⟩

private theorem hasTopCoeff_zsmul {m : ℕ} (s : ℤ) {c : ℂ} {f : Polynomial ℂ}
    (hf : HasTopCoeff m c f) :
    HasTopCoeff m (s • c) (s • f) := by
  have hcoeff : ∀ d : ℕ, (s • f).coeff d = s • f.coeff d := by
    intro d
    rw [zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  exact ⟨fun d hd => by rw [hcoeff d, hf.1 d hd, smul_zero],
    by rw [hcoeff m, hf.2]⟩

private theorem hasTopCoeff_mul {m₁ m₂ : ℕ} {c₁ c₂ : ℂ} {f₁ f₂ : Polynomial ℂ}
    (h₁ : HasTopCoeff m₁ c₁ f₁) (h₂ : HasTopCoeff m₂ c₂ f₂) :
    HasTopCoeff (m₁ + m₂) (c₁ * c₂) (f₁ * f₂) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hsum : uv.1 + uv.2 = d := Finset.mem_antidiagonal.mp huv
    by_cases hgt1 : m₁ < uv.1
    · rw [h₁.1 uv.1 hgt1, zero_mul]
    · have hgt2 : m₂ < uv.2 := by omega
      rw [h₂.1 uv.2 hgt2, mul_zero]
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (m₁, m₂)]
    · rw [h₁.2, h₂.2]
    · intro uv huv hne
      have hsum : uv.1 + uv.2 = m₁ + m₂ := Finset.mem_antidiagonal.mp huv
      by_cases hgt1 : m₁ < uv.1
      · rw [h₁.1 uv.1 hgt1, zero_mul]
      · by_cases hgt2 : m₂ < uv.2
        · rw [h₂.1 uv.2 hgt2, mul_zero]
        · exfalso
          apply hne
          ext <;> omega
    · intro hnot
      have hmem : (m₁, m₂) ∈ Finset.antidiagonal (m₁ + m₂) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem hnot

private theorem hasTopCoeff_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (c : ι → ℂ) (f : ι → Polynomial ℂ)
    (hall : ∀ i ∈ s, HasTopCoeff m (c i) (f i)) :
    HasTopCoeff m (∑ i ∈ s, c i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTopCoeff_zero m
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasTopCoeff_add (hall a (Finset.mem_insert_self a s'))
      (ih fun i hi => hall i (Finset.mem_insert_of_mem hi))

private theorem hasTopCoeff_prod {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (c : ι → ℂ) (f : ι → Polynomial ℂ)
    (hall : ∀ i ∈ s, HasTopCoeff (m i) (c i) (f i)) :
    HasTopCoeff (∑ i ∈ s, m i) (∏ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Polynomial.C_1] using hasTopCoeff_C (1 : ℂ)
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact hasTopCoeff_mul (hall a (Finset.mem_insert_self a s'))
      (ih fun i hi => hall i (Finset.mem_insert_of_mem hi))

/-- Pure matrix-trace proof (no dimension theory needed) that any injective `(n + 1) × n` matrix
`M₂` can be augmented by a standard basis column `Pi.single i₀ 1` to an invertible `(n + 1) × (n + 1)`
matrix `P_aug` satisfying `P_aug⁻¹ * M₂ = embedMatrix Fin.castSuccEmb`. -/
private theorem exists_inv_aug_of_ker_eq_zero {n : ℕ}
    (M₂ : Matrix (Fin (n + 1)) (Fin n) ℂ)
    (hinj : ∀ y : Fin n → ℂ, M₂.mulVec y = 0 → y = 0) :
    ∃ P_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      IsUnit P_inv.det ∧
        P_inv * M₂ = embedMatrix (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) := by
  let aug (k : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j =>
      Fin.lastCases (if i = k then (1 : ℂ) else 0) (fun j' => M₂ i j') j
  have hex_det : ∃ k : Fin (n + 1), (aug k).det ≠ 0 := by
    by_contra hall_zero
    push Not at hall_zero
    have hsurj : ∀ k : Fin (n + 1), ∃ r : Fin n → ℂ, M₂.mulVec r = Pi.single k 1 := by
      intro k
      obtain ⟨z, hz_ne, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hall_zero k)
      let z_init : Fin n → ℂ := fun j' => z j'.castSucc
      let z_last : ℂ := z (Fin.last n)
      have hdecomp : M₂.mulVec z_init + z_last • (Pi.single k (1 : ℂ) : Fin (n + 1) → ℂ) = 0 := by
        ext i
        have hi := congrFun hz0 i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
        simpa [aug, Matrix.mulVec, dotProduct, z_init, z_last, Pi.single_apply, mul_comm] using hi
      have hlast_ne : z_last ≠ 0 := by
        intro h0
        rw [h0, zero_smul, add_zero] at hdecomp
        have hinit0 : z_init = 0 := hinj z_init hdecomp
        apply hz_ne
        ext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact h0
        · exact congrFun hinit0 j'
      refine ⟨(-z_last⁻¹) • z_init, ?_⟩
      rw [Matrix.mulVec_smul]
      have h1 : M₂.mulVec z_init = -(z_last • (Pi.single k (1 : ℂ) : Fin (n + 1) → ℂ)) :=
        eq_neg_of_add_eq_zero_left hdecomp
      rw [h1, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hlast_ne, one_smul]
    choose rCol hrCol using hsurj
    let R : Matrix (Fin n) (Fin (n + 1)) ℂ := Matrix.of fun j k => rCol k j
    have hMR : M₂ * R = 1 := by
      ext i k
      have hik := congrFun (hrCol k) i
      simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hik
    have hRM : R * M₂ = 1 := by
      let D_mat : Matrix (Fin n) (Fin n) ℂ := R * M₂ - 1
      have hD0 : D_mat = 0 := by
        ext j₁ j₂
        have hcol : M₂.mulVec (fun j => D_mat j j₂) = 0 := by
          have hmat : M₂ * D_mat = 0 := by
            dsimp [D_mat]
            rw [Matrix.mul_sub, ← Matrix.mul_assoc, hMR, Matrix.one_mul, Matrix.mul_one, sub_self]
          ext i
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmat i) j₂
        exact congrFun (hinj _ hcol) j₁
      exact sub_eq_zero.mp hD0
    have htr1 : (M₂ * R).trace = ((n : ℂ) + 1) := by
      rw [hMR, Matrix.trace_one, Fintype.card_fin]
      push_cast; ring
    have htr2 : (R * M₂).trace = (n : ℂ) := by
      rw [hRM, Matrix.trace_one, Fintype.card_fin]
    rw [Matrix.trace_mul_comm] at htr1
    rw [htr2] at htr1
    have h10 : (1 : ℂ) = 0 := by linear_combination -htr1
    exact one_ne_zero h10
  rcases hex_det with ⟨k₀, hk₀⟩
  have hU : IsUnit (aug k₀).det := isUnit_iff_ne_zero.mpr hk₀
  have haug_emb : aug k₀ * embedMatrix (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) = M₂ := by
    ext i j'
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j'.castSucc]
    · simp [aug, embedMatrix]
    · intro l _ hl
      have hne : ¬ (j'.castSucc = l) := fun h => hl h.symm
      simp [embedMatrix, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨(aug k₀)⁻¹, ?_, ?_⟩
  · have hinv_mul : (aug k₀)⁻¹ * aug k₀ = 1 := Matrix.nonsing_inv_mul (aug k₀) hU
    have hdet_prod : ((aug k₀)⁻¹).det * (aug k₀).det = 1 := by
      rw [← Matrix.det_mul, hinv_mul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet_prod; exact zero_ne_one hdet_prod
  · calc
      (aug k₀)⁻¹ * M₂ = (aug k₀)⁻¹ * (aug k₀ * embedMatrix Fin.castSuccEmb) := by rw [haug_emb]
      _ = ((aug k₀)⁻¹ * aug k₀) * embedMatrix Fin.castSuccEmb := by rw [Matrix.mul_assoc]
      _ = embedMatrix Fin.castSuccEmb := by rw [Matrix.nonsing_inv_mul (aug k₀) hU, Matrix.one_mul]

/-- **Three-Parameter Complex Bilinear Matrix Pencil Zero Theorem (`ℂ³ × ℂⁿ → ℂⁿ⁺¹`)**:
for every `n ≥ 1` and `(n + 1) × n` matrices `M₀, M₁, M₂ : Matrix (Fin (n + 1)) (Fin n) ℂ`, there
exist `x : Fin 3 → ℂ` (`x ≠ 0`) and `y : Fin n → ℂ` (`y ≠ 0`) such that
`(x 0 • M₀ + x 1 • M₁ + x 2 • M₂).mulVec y = 0`. -/
theorem exists_bilinear_zero_fin3_succ {n : ℕ} (hn : 0 < n)
    (M₀ M₁ M₂ : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    ∃ (x : Fin 3 → ℂ) (y : Fin n → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ (x 0 • M₀ + x 1 • M₁ + x 2 • M₂).mulVec y = 0 := by
  by_cases hker₂ : ∃ y : Fin n → ℂ, y ≠ 0 ∧ M₂.mulVec y = 0
  · rcases hker₂ with ⟨y, hy_ne, hy0⟩
    refine ⟨![0, 0, 1], y, fun h => one_ne_zero (congrFun h 2), hy_ne, ?_⟩
    simp [hy0]
  · have hinj₂ : ∀ y : Fin n → ℂ, M₂.mulVec y = 0 → y = 0 := by
      intro y hy0
      by_contra hne
      exact hker₂ ⟨y, hne, hy0⟩
    obtain ⟨P_inv, hP_unit, hPM₂⟩ := exists_inv_aug_of_ker_eq_zero M₂ hinj₂
    let A₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (P_inv * M₀) i.castSucc j
    let A₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (P_inv * M₁) i.castSucc j
    let r₀ : Fin n → ℂ := fun j => (P_inv * M₀) (Fin.last n) j
    let r₁ : Fin n → ℂ := fun j => (P_inv * M₁) (Fin.last n) j
    have hfinish : ∀ (a₀ a₁ μ : ℂ) (z : Fin n → ℂ),
        (a₀ ≠ 0 ∨ a₁ ≠ 0) → z ≠ 0 →
        (a₀ • A₀ + a₁ • A₁).mulVec z = μ • z →
        (a₀ • r₀ + a₁ • r₁) ⬝ᵥ z = 0 →
        ∃ (x : Fin 3 → ℂ) (y : Fin n → ℂ),
          x ≠ 0 ∧ y ≠ 0 ∧ (x 0 • M₀ + x 1 • M₁ + x 2 • M₂).mulVec y = 0 := by
      intro a₀ a₁ μ z ha_ne hz_ne heig horth
      refine ⟨![a₀, a₁, -μ], z, ?_, hz_ne, ?_⟩
      · intro hx0
        rcases ha_ne with h0 | h1
        · exact h0 (congrFun hx0 0)
        · exact h1 (congrFun hx0 1)
      · have hP_zero : (P_inv * (a₀ • M₀ + a₁ • M₁ + (-μ) • M₂)).mulVec z = 0 := by
          have hdist : P_inv * (a₀ • M₀ + a₁ • M₁ + (-μ) • M₂) =
              a₀ • (P_inv * M₀) + a₁ • (P_inv * M₁) + (-μ) • embedMatrix Fin.castSuccEmb := by
            rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
              hPM₂]
          rw [hdist]
          ext row
          refine Fin.lastCases ?_ (fun i => ?_) row
          · have hlast :
                ((a₀ • (P_inv * M₀) + a₁ • (P_inv * M₁) +
                  (-μ) • embedMatrix (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))).mulVec z)
                  (Fin.last n) =
                (a₀ • r₀ + a₁ • r₁) ⬝ᵥ z := by
              simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul, r₀, r₁, embedMatrix,
                Fin.castSuccEmb_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
            rw [hlast, horth, Pi.zero_apply]
          · have hi := congrFun heig i
            have hrow :
                ((a₀ • (P_inv * M₀) + a₁ • (P_inv * M₁) +
                  (-μ) • embedMatrix (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))).mulVec z)
                  i.castSucc =
                ((a₀ • A₀ + a₁ • A₁).mulVec z) i - μ * z i := by
              rw [Matrix.mulVec, dotProduct]
              have hemb : ∑ j : Fin n,
                  embedMatrix (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) i.castSucc j * z j = z i := by
                rw [Finset.sum_eq_single i]
                · simp [embedMatrix]
                · intro j _ hji
                  have hne : ¬ (j.castSucc = i.castSucc) := fun h => hji (Fin.castSucc_inj.mp h)
                  simp [embedMatrix, hne]
                · intro h; exact absurd (Finset.mem_univ i) h
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, neg_mul,
                Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum,
                hemb, A₀, A₁, Matrix.mulVec, dotProduct, Matrix.of_apply]
              ring
            rw [hrow, hi, Pi.smul_apply, smul_eq_mul, sub_self, Pi.zero_apply]
        have hP_inv_L : P_inv⁻¹ * P_inv = 1 := Matrix.nonsing_inv_mul P_inv hP_unit
        have h2 := congrArg P_inv⁻¹.mulVec hP_zero
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP_inv_L,
          Matrix.one_mul] at h2
        simpa using h2
    by_cases hW₁ : (krylovObsMatrix A₁ r₁).det = 0
    · obtain ⟨μ, z, hz_ne, heig, horth⟩ :=
        exists_eigenpair_in_ker_of_krylovObsMatrix_det_eq_zero hn A₁ r₁ hW₁
      exact hfinish 0 1 μ z (Or.inr one_ne_zero) hz_ne (by simpa using heig) (by simpa using horth)
    · let A_P : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
        Matrix.of fun i j => Polynomial.C (A₀ i j) + Polynomial.X * Polynomial.C (A₁ i j)
      let r_P : Fin n → Polynomial ℂ :=
        fun i => Polynomial.C (r₀ i) + Polynomial.X * Polynomial.C (r₁ i)
      let W_P : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
        Matrix.of fun k j => ∑ i : Fin n, r_P i * (A_P ^ k.1) i j
      have hA_top : ∀ (m : ℕ) (i j : Fin n),
          HasTopCoeff m ((A₁ ^ m) i j) ((A_P ^ m) i j) := by
        intro m
        induction m with
        | zero =>
          intro i j
          simp only [pow_zero, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simpa using hasTopCoeff_C 1
          · simpa [hij] using hasTopCoeff_C 0
        | succ m ih =>
          intro i j
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
          have hmul : ∀ l : Fin n,
              HasTopCoeff (m + 1) ((A₁ ^ m) i l * A₁ l j) ((A_P ^ m) i l * A_P l j) :=
            fun l => hasTopCoeff_mul (ih i l) (hasTopCoeff_linear (A₀ l j) (A₁ l j))
          exact hasTopCoeff_sum Finset.univ (m + 1) _ _ fun l _ => hmul l
      have hW_top : ∀ (k j : Fin n),
          HasTopCoeff (k.1 + 1) ((krylovObsMatrix A₁ r₁) k j) (W_P k j) := by
        intro k j
        dsimp [W_P, krylovObsMatrix]
        have hterm : ∀ i : Fin n,
            HasTopCoeff (1 + k.1) (r₁ i * (A₁ ^ k.1) i j) (r_P i * (A_P ^ k.1) i j) :=
          fun i => hasTopCoeff_mul (hasTopCoeff_linear (r₀ i) (r₁ i)) (hA_top k.1 i j)
        rw [Nat.add_comm k.1 1]
        exact hasTopCoeff_sum Finset.univ (1 + k.1) _ _ fun i _ => hterm i
      let D_n : ℕ := ∑ k : Fin n, (k.1 + 1)
      have hdet_top : HasTopCoeff D_n (krylovObsMatrix A₁ r₁).det W_P.det := by
        rw [Matrix.det_apply W_P, Matrix.det_apply (krylovObsMatrix A₁ r₁)]
        refine hasTopCoeff_sum Finset.univ D_n _ _ fun σ _ => ?_
        refine hasTopCoeff_zsmul (Equiv.Perm.sign σ) ?_
        have hperm_sum : (∑ i : Fin n, ((σ i).1 + 1)) = D_n := by
          dsimp [D_n]
          exact Equiv.sum_comp σ (fun k : Fin n => k.1 + 1)
        rw [← hperm_sum]
        exact hasTopCoeff_prod Finset.univ (fun i => (σ i).1 + 1) _ _
          fun i _ => hW_top (σ i) i
      have hDn_pos : 0 < D_n := by
        dsimp [D_n]
        have hmem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        have hle := Finset.single_le_sum (f := fun k : Fin n => k.1 + 1)
          (fun _ _ => Nat.zero_le _) hmem
        omega
      have hcoeff_ne : (W_P.det).coeff D_n ≠ 0 := by rw [hdet_top.2]; exact hW₁
      have hdeg_pos : 0 < (W_P.det).natDegree :=
        lt_of_lt_of_le hDn_pos (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
      obtain ⟨t₀, hroot⟩ := exists_root_of_pos_natDegree hdeg_pos
      have heval_A : ∀ (m : ℕ) (i j : Fin n),
          Polynomial.eval t₀ ((A_P ^ m) i j) = ((A₀ + t₀ • A₁) ^ m) i j := by
        intro m
        induction m with
        | zero =>
          intro i j; simp only [pow_zero, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij]
        | succ m ih =>
          intro i j
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Polynomial.eval_mul, ih i l]
          dsimp [A_P]
          simp [mul_comm t₀]
      have heval_W : (Polynomial.evalRingHom t₀).mapMatrix W_P =
          krylovObsMatrix (A₀ + t₀ • A₁) (r₀ + t₀ • r₁) := by
        ext k j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
          W_P, krylovObsMatrix, Matrix.of_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          heval_A]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [r_P]
        simp [mul_comm t₀]
      have hdet_t₀ : (krylovObsMatrix (A₀ + t₀ • A₁) (r₀ + t₀ • r₁)).det = 0 := by
        rw [← heval_W, ← RingHom.map_det (Polynomial.evalRingHom t₀) W_P]
        exact hroot
      obtain ⟨μ, z, hz_ne, heig, horth⟩ :=
        exists_eigenpair_in_ker_of_krylovObsMatrix_det_eq_zero hn (A₀ + t₀ • A₁) (r₀ + t₀ • r₁) hdet_t₀
      exact hfinish 1 t₀ μ z (Or.inl one_ne_zero) hz_ne (by simpa using heig) (by simpa using horth)

/-- Every bipartite matrix on `Fin (p + 2) × Fin n` (`n ≥ 1`) of operator rank at most `n` admits a
nonzero product vector `vecTensor x y` (`x ≠ 0`, `y ≠ 0`) in its right kernel. -/
theorem exists_product_kernel_of_hasOperatorRankAtMost_fin_add_two_right
    {p n : ℕ} (hn : 0 < n)
    {ρ : Matrix (Fin (p + 2) × Fin n) (Fin (p + 2) × Fin n) ℂ}
    (hrank : HasOperatorRankAtMost n ρ) :
    ∃ (x : Fin (p + 2) → ℂ) (y : Fin n → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ρ.mulVec (vecTensor x y) = 0 := by
  rcases hrank with ⟨u, v, hρ_eq⟩
  let i₀ : Fin (p + 2) := ⟨0, by omega⟩
  let i₁ : Fin (p + 2) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; injection h with h'; omega
  let M₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a j => star (v a (i₀, j))
  let M₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a j => star (v a (i₁, j))
  obtain ⟨x₂, y, hx₂_ne, hy_ne, hker⟩ := exists_bilinear_zero_fin2 hn M₀ M₁
  let x : Fin (p + 2) → ℂ := fun i =>
    if i = i₀ then x₂ 0 else if i = i₁ then x₂ 1 else 0
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hx₂_ne
    ext s; fin_cases s
    · simpa [x, i₀] using congrFun hx0 i₀
    · simpa [x, hi₀₁, Ne.symm hi₀₁] using congrFun hx0 i₁
  refine ⟨x, y, hx_ne, hy_ne, ?_⟩
  have horth : ∀ a : Fin n,
      ∑ q : Fin (p + 2) × Fin n, star (v a q) * vecTensor x y q = 0 := by
    intro a
    have ha := congrFun hker a
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ i : Fin (p + 2),
        (∑ j : Fin n, star (v a (i, j)) * vecTensor x y (i, j)) =
          x i * ∑ j : Fin n, star (v a (i, j)) * y j := by
      intro i
      simp only [vecTensor_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [hsplit]
    have hsum2 : (∑ i : Fin (p + 2), x i * ∑ j : Fin n, star (v a (i, j)) * y j) =
        x₂ 0 * (∑ j : Fin n, star (v a (i₀, j)) * y j) +
          x₂ 1 * (∑ j : Fin n, star (v a (i₁, j)) * y j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin (p + 2))).erase i₀ :=
        Finset.mem_erase.mpr ⟨Ne.symm hi₀₁, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ hi₁_mem]
      have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (p + 2))).erase i₀).erase i₁,
          x i * ∑ j : Fin n, star (v a (i, j)) * y j = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [x, hne0, hne1]
      rw [hrest, add_zero]
      simp [x, Ne.symm hi₀₁]
    rw [Pi.zero_apply] at ha
    rw [hsum2, ← ha]
    simp only [M₀, M₁, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
  ext p_idx
  rw [Matrix.mulVec, dotProduct]
  simp only [hρ_eq p_idx, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : (∑ q : Fin (p + 2) × Fin n, u a p_idx * star (v a q) * vecTensor x y q) =
      u a p_idx * ∑ q : Fin (p + 2) × Fin n, star (v a q) * vecTensor x y q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [h1, horth a, mul_zero]

/-- **Krylov Product-Kernel Existence Theorem (`Fin 3 × Fin n`, Operator Rank `≤ n + 1`)**:
every bipartite matrix `ρ` on `Fin 3 × Fin n` (`n ≥ 1`) satisfying `HasOperatorRankAtMost (n + 1) ρ`
admits a nonzero product vector `vecTensor x y` (`x ≠ 0`, `y ≠ 0`) in `ker ρ`. -/
theorem exists_product_kernel_of_hasOperatorRankAtMost_fin3_succ {n : ℕ} (hn : 0 < n)
    {ρ : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ}
    (hrank : HasOperatorRankAtMost (n + 1) ρ) :
    ∃ (x : Fin 3 → ℂ) (y : Fin n → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ρ.mulVec (vecTensor x y) = 0 := by
  rcases hrank with ⟨u, v, hρ_eq⟩
  let M₀ : Matrix (Fin (n + 1)) (Fin n) ℂ := Matrix.of fun a j => star (v a (0, j))
  let M₁ : Matrix (Fin (n + 1)) (Fin n) ℂ := Matrix.of fun a j => star (v a (1, j))
  let M₂ : Matrix (Fin (n + 1)) (Fin n) ℂ := Matrix.of fun a j => star (v a (2, j))
  obtain ⟨x, y, hx_ne, hy_ne, hker⟩ := exists_bilinear_zero_fin3_succ hn M₀ M₁ M₂
  refine ⟨x, y, hx_ne, hy_ne, ?_⟩
  have horth : ∀ a : Fin (n + 1),
      ∑ q : Fin 3 × Fin n, star (v a q) * vecTensor x y q = 0 := by
    intro a
    have ha := congrFun hker a
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have hsplit : ∀ i : Fin 3,
        (∑ j : Fin n, star (v a (i, j)) * vecTensor x y (i, j)) =
          x i * ∑ j : Fin n, star (v a (i, j)) * y j := by
      intro i
      simp only [vecTensor_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [hsplit]
    rw [Pi.zero_apply] at ha
    rw [← ha]
    simp only [M₀, M₁, M₂, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  ext p_idx
  rw [Matrix.mulVec, dotProduct]
  simp only [hρ_eq p_idx, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : (∑ q : Fin 3 × Fin n, u a p_idx * star (v a q) * vecTensor x y q) =
      u a p_idx * ∑ q : Fin 3 × Fin n, star (v a q) * vecTensor x y q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [h1, horth a, mul_zero]

/-- **Unconditional Low-Rank `2 ⊗ 4` PPT Separability Theorem** (sharp Kraus–Cirac–Karnas–Lewenstein
threshold, matching P. Horodecki's birank-`(5, 5)` `2 ⊗ 4` PPT entangled bound):
every `2 ⊗ 4` `IsPPT` operator `ρ` satisfying `HasOperatorRankAtMost 4 ρ` or
`HasOperatorRankAtMost 4 (partialTransposeB ρ)` is unconditionally separable. -/
theorem isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four
    {ρ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 4 ρ ∨ HasOperatorRankAtMost 4 (partialTransposeB ρ)) :
    IsSeparable ρ := by
  rcases hrank with hr | hpt
  · obtain ⟨x, y, hx, hy, hker⟩ :=
      exists_product_kernel_of_hasOperatorRankAtMost_fin_add_two_right (p := 0) (by decide : 0 < 4) hr
    exact isSeparable_twoByFour_of_product_kernel hPPT hx hy (Or.inl hker)
  · obtain ⟨x, y, hx, hy, hker⟩ :=
      exists_product_kernel_of_hasOperatorRankAtMost_fin_add_two_right (p := 0) (by decide : 0 < 4) hpt
    exact isSeparable_twoByFour_of_product_kernel hPPT hx hy (Or.inr hker)

/-- **Unconditional Birank-`(5, 5)` and Rank-`≤ 5` `3 ⊗ 4` PPT `InSchmidtCone 2` Theorem**:
every `3 ⊗ 4` `IsPPT` operator `ρ` satisfying `HasOperatorRankAtMost 5 ρ` or
`HasOperatorRankAtMost 5 (partialTransposeB ρ)` — covering **all birank-`(5, 5)`, `(5, k)`, and
`(k, 5)` edge and non-edge `3 ⊗ 4` PPT entangled states** — lies unconditionally in
`InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_isPPT_fin3_fin4_of_rank_or_ptRank_le_five
    {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ} (hPPT : IsPPT ρ)
    (hrank : HasOperatorRankAtMost 5 ρ ∨ HasOperatorRankAtMost 5 (partialTransposeB ρ)) :
    InSchmidtCone 2 ρ := by
  rcases hrank with hr | hpt
  · obtain ⟨x, y, hx, hy, hker⟩ :=
      exists_product_kernel_of_hasOperatorRankAtMost_fin3_succ (by decide : 0 < 4) hr
    exact inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel hPPT hx hy (Or.inl hker)
  · obtain ⟨x, y, hx, hy, hker⟩ :=
      exists_product_kernel_of_hasOperatorRankAtMost_fin3_succ (by decide : 0 < 4) hpt
    exact inSchmidtCone_two_of_isPPT_fin3_fin4_of_product_kernel hPPT hx hy (Or.inr hker)

/-! ### Section 4: `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-graph dilation, exact trace cancellation, scale invariance, and Question 3.9 bridge -/

/-- Schur-graph dilation matrix `G_D : Matrix (Fin (d + 1) × n) (Fin d × n) ℂ` with top `dn × dn`
identity block and bottom `n × dn` row `-(D_j)ᴴ`. -/
def schurGraphMatrix {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) :
    Matrix (Fin (d + 1) × n) (Fin d × n) ℂ :=
  Matrix.of fun p q =>
    Fin.lastCases (-(D q.1)ᴴ p.2 q.2)
      (fun p' => if p' = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) p.1

/-- Schur-graph dilated operator `G_D * ρ * G_Dᴴ` on `Fin (d + 1) × n`. -/
def schurGraphDilate {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    Matrix (Fin (d + 1) × n) (Fin (d + 1) × n) ℂ :=
  schurGraphMatrix D * ρ * (schurGraphMatrix D)ᴴ

/-- `schurGraphDilate D ρ` is positive semidefinite whenever `ρ` is positive semidefinite. -/
theorem schurGraphDilate_posSemidef {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) {ρ : Matrix (Fin d × n) (Fin d × n) ℂ} (hρ : ρ.PosSemidef) :
    (schurGraphDilate D ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (schurGraphMatrix D)

/-- **Exact Schur-Graph Choi Compression Identity**:
conjugating `choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift 1 D)` by `schurGraphMatrix D`
cancels all `D_i`, `D_jᴴ`, and `D_i D_jᴴ` blocks identically, recovering `choiMatrix κ`. -/
theorem conj_schurGraphMatrix_choiIdentityLift {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ) :
    (schurGraphMatrix D)ᴴ *
      choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) *
      schurGraphMatrix D = choiMatrix κ := by
  let E_d : Matrix (Fin (d + 1)) (Fin d) ℂ := embedMatrix (Fin.castSuccEmb : Fin d ↪ Fin (d + 1))
  have hPin1 : psdPseudoInv (1 : Matrix n n ℂ) = 1 :=
    psdPseudoInv_eq_self_of_isHermitian_idempotent Matrix.isHermitian_one (Matrix.mul_one 1)
  have hC : ∀ (p₁ p₂ : Fin (d + 1)) (c₁ c₂ : n),
      choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D)
        (p₁, c₁) (p₂, c₂) =
        Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' =>
          κ (Matrix.single i' j' 1) c₁ c₂) p₂) p₁ +
        Fin.lastCases
          (Fin.lastCases ((1 : Matrix n n ℂ) c₁ c₂) (fun j' => (D j')ᴴ c₁ c₂) p₂)
          (fun i' => Fin.lastCases (D i' c₁ c₂) (fun j' => (D i' * (D j')ᴴ) c₁ c₂) p₂) p₁ := by
    intro p₁ p₂ c₁ c₂
    rw [choiMatrix_add, Matrix.add_apply]
    congr 1
    · rw [choiMatrix_apply, trivialLift, congruenceMap_apply, Matrix.conjTranspose_conjTranspose]
      have hE : E_dᴴ * Matrix.single p₁ p₂ (1 : ℂ) * E_d =
          Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' =>
            Matrix.single i' j' (1 : ℂ)) p₂) p₁ := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E_d, embedMatrix,
          Matrix.single_apply, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun i' => ?_) p₁
        · simp only [Fin.lastCases_last, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun l _ => ?_
          apply mul_eq_zero_of_left
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : Fin.last d = k
          · subst hk; simp [Fin.castSucc_ne_last]
          · simp [hk]
        · refine Fin.lastCases ?_ (fun j' => ?_) p₂
          · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun l _ => ?_
            by_cases hl : Fin.last d = l
            · subst hl; simp [Fin.castSucc_ne_last]
            · simp [hl]
          · simp only [Fin.lastCases_castSucc]
            rw [Finset.sum_eq_single j'.castSucc]
            · rw [Finset.sum_eq_single i'.castSucc]
              · by_cases hx : i' = x <;> by_cases hy : j' = y
                · subst hx; subst hy; simp
                · subst hx
                  have hne : ¬ (y.castSucc = j'.castSucc) := fun h => hy (Fin.castSucc_inj.mp h).symm
                  simp [hy, hne]
                · have hne : ¬ (x.castSucc = i'.castSucc) := fun h => hx (Fin.castSucc_inj.mp h).symm
                  simp [hx, hne]
                · have hne : ¬ (x.castSucc = i'.castSucc) := fun h => hx (Fin.castSucc_inj.mp h).symm
                  simp [hx, hne]
              · intro k _ hk; simp [hk.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro l _ hl
              have hne : ¬ (j'.castSucc = l) := hl.symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      rw [hE]
      refine Fin.lastCases ?_ (fun i' => ?_) p₁
      · simp
      · refine Fin.lastCases ?_ (fun j' => ?_) p₂ <;> simp
    · rw [choiRankLift, choiMatrix_mapOfChoi, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i' => ?_) p₁
      · refine Fin.lastCases ?_ (fun j' => ?_) p₂ <;> simp
      · refine Fin.lastCases ?_ (fun j' => ?_) p₂
        · simp
        · simp [hPin1]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  -- Evaluate inner sum over (p₁, c₁) first:
  have hinner : ∀ (p₂ : Fin (d + 1)) (c₂ : n),
      (∑ p₁ : Fin (d + 1), ∑ c₁ : n,
        star (schurGraphMatrix D (p₁, c₁) (i, a)) *
          choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D)
            (p₁, c₁) (p₂, c₂)) =
      Fin.lastCases 0
        (fun j' => κ (Matrix.single i j' 1) a c₂) p₂ := by
    intro p₂ c₂
    rw [Fin.sum_univ_castSucc]
    simp only [hC, schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      apply_ite star, star_one, star_zero, star_neg, Matrix.conjTranspose_apply, star_star]
    have htop : (∑ p₁' : Fin d, ∑ c₁ : n,
        (if p₁' = i ∧ c₁ = a then (1 : ℂ) else 0) *
          (Fin.lastCases 0 (fun j' => κ (Matrix.single p₁' j' 1) c₁ c₂) p₂ +
            Fin.lastCases (D p₁' c₁ c₂) (fun j' => (D p₁' * (D j')ᴴ) c₁ c₂) p₂)) =
        Fin.lastCases 0 (fun j' => κ (Matrix.single i j' 1) a c₂) p₂ +
          Fin.lastCases (D i a c₂) (fun j' => (D i * (D j')ᴴ) a c₂) p₂ := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c₁ _ hc₁; simp [hc₁]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro p₁' _ hp₁'; simp [hp₁']
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htop]
    refine Fin.lastCases ?_ (fun j' => ?_) p₂
    · simp only [Fin.lastCases_last, zero_add, Matrix.one_apply]
      have hbot : (∑ c₁ : n, -(D i a c₁) * (if c₁ = c₂ then (1 : ℂ) else 0)) = -(D i a c₂) := by
        rw [Finset.sum_eq_single c₂]
        · simp
        · intro c₁ _ hc₁; simp [hc₁]
        · intro h; exact absurd (Finset.mem_univ c₂) h
      rw [hbot]; ring
    · simp only [Fin.lastCases_castSucc, zero_add]
      have hbot : (∑ c₁ : n, -(D i a c₁) * star (D j' c₂ c₁)) = -((D i * (D j')ᴴ) a c₂) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, neg_mul, Finset.sum_neg_distrib]
      rw [hbot]; ring
  simp only [hinner]
  rw [Fin.sum_univ_castSucc]
  simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b]
    · simp [choiMatrix_apply]
    · intro c₂ _ hc₂; simp [hc₂]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro j' _ hj'; simp [hj']
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Exact Schur-Graph Trace Cancellation Identity**:
for every base map `κ : M_d(ℂ) →ₗ[ℂ] M_n(ℂ)`, coupling `D : Fin d → M_n(ℂ)`, and operator
`ρ : M_{dn}(ℂ)`, pairing `trivialLift Fin.castSuccEmb κ + choiRankLift 1 D` with
`schurGraphDilate D ρ` equals `(choiMatrix κ * ρ).trace` identically. -/
theorem trace_choiIdentityLift_mul_schurGraphDilate {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (κ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (D : Fin d → Matrix n n ℂ)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    (choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D) *
      schurGraphDilate D ρ).trace =
      (choiMatrix κ * ρ).trace := by
  unfold schurGraphDilate
  let C_Φ := choiMatrix (trivialLift Fin.castSuccEmb κ + choiRankLift (1 : Matrix n n ℂ) D)
  let G := schurGraphMatrix D
  calc
    (C_Φ * (G * ρ * Gᴴ)).trace = ((C_Φ * (G * ρ)) * Gᴴ).trace := by
      simp only [Matrix.mul_assoc]
    _ = (Gᴴ * (C_Φ * (G * ρ))).trace := Matrix.trace_mul_comm _ _
    _ = ((Gᴴ * C_Φ * G) * ρ).trace := by simp only [Matrix.mul_assoc]
    _ = (choiMatrix κ * ρ).trace := by rw [conj_schurGraphMatrix_choiIdentityLift]

/-- **Local Alice Scale-Gauge Invariance of `InSchmidtCone k` on `schurGraphDilate`**:
for every nonzero scalar `c ∈ ℂ \ {0}`, scaling the coupling `D ↦ c • D` acts on `schurGraphDilate`
by the invertible local Alice diagonal operator `diag(1, …, 1, star c) ⊗ I_n`, preserving
`InSchmidtCone k` in both directions. -/
theorem inSchmidtCone_schurGraphDilate_smul_iff {d k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0)
    (D : Fin d → Matrix n n ℂ)
    (ρ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    InSchmidtCone k (schurGraphDilate (c • D) ρ) ↔
      InSchmidtCone k (schurGraphDilate D ρ) := by
  have hrel : ∀ (α : ℂ) (D' : Fin d → Matrix n n ℂ),
      let S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
        Matrix.diagonal (Fin.lastCases (star α) (fun _ => (1 : ℂ)))
      schurGraphDilate (α • D') ρ =
        localCongruence S (1 : Matrix n n ℂ) (schurGraphDilate D' ρ) := by
    intro α D' S
    have hGS : schurGraphMatrix (α • D') =
        kroneckerMap S (1 : Matrix n n ℂ) * schurGraphMatrix D' := by
      ext ⟨p₁, c₁⟩ ⟨q₁, c₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p₁]
      · rw [Finset.sum_eq_single c₁]
        · refine Fin.lastCases ?_ (fun p' => ?_) p₁
          · simp [S, schurGraphMatrix, kroneckerMap_apply]
          · simp [S, schurGraphMatrix, kroneckerMap_apply]
        · intro c' _ hc'; simp [kroneckerMap_apply, hc'.symm]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      · intro p' _ hp'; simp [S, kroneckerMap_apply, hp'.symm]
      · intro h; exact absurd (Finset.mem_univ p₁) h
    unfold schurGraphDilate localCongruence
    rw [hGS, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  constructor
  · intro h
    have heq : schurGraphDilate D ρ = schurGraphDilate (c⁻¹ • (c • D)) ρ := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [heq, hrel c⁻¹ (c • D)]
    exact inSchmidtCone_localCongruence _ _ h
  · intro h
    rw [hrel c D]
    exact inSchmidtCone_localCongruence _ _ h

private theorem hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_vecTensor
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (x : Fin d → ℂ) (y : n → ℂ) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (vecTensor x y)) := by
  let xLift : Fin (d + 1) → ℂ := Fin.lastCases 0 x
  let eLast : Fin (d + 1) → ℂ := Pi.single (Fin.last d) 1
  let z : n → ℂ := fun c => -∑ j : Fin d, x j * ∑ b : n, (D j)ᴴ c b * y b
  refine ⟨![xLift, eLast], ![y, z], ?_⟩
  ext ⟨p₁, c₁⟩
  simp only [Fin.sum_univ_two, Pi.add_apply, vecTensor_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Fin.lastCases ?_ (fun p' => ?_) p₁
  · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, xLift, eLast,
      Pi.single_eq_same, zero_mul, one_mul, zero_add, z]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  · have hno_last : eLast p'.castSucc = 0 := by
      simp [eLast, Fin.castSucc_ne_last]
    simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, xLift, hno_last,
      zero_mul, add_zero]
    rw [Finset.sum_eq_single p']
    · rw [Finset.sum_eq_single c₁]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ c₁) h
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ p') h

/-- **Unconditional Separable Schur-Graph `InSchmidtCone 2` Theorem**:
for every separable operator `ρ` on `Fin d × n` (`IsSeparable ρ`) and every coupling
`D : Fin d → M_n(ℂ)`, the Schur-graph dilated operator `schurGraphDilate D ρ` lies unconditionally
in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_schurGraphDilate_of_isSeparable
    {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ)
    {ρ : Matrix (Fin d × n) (Fin d × n) ℂ} (hsep : IsSeparable ρ) :
    InSchmidtCone 2 (schurGraphDilate D ρ) := by
  rcases hsep with ⟨t, ψ, hSR1, rfl⟩
  let G := schurGraphMatrix D
  have hsum : schurGraphDilate D (∑ r : Fin t, pureProj (ψ r)) =
      ∑ r : Fin t, pureProj (G.mulVec (ψ r)) := by
    unfold schurGraphDilate
    change G * (∑ r : Fin t, pureProj (ψ r)) * Gᴴ = _
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureProj_apply, Matrix.mulVec,
      dotProduct, star_sum, star_mul']
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨t, fun r => G.mulVec (ψ r), fun r => ?_, hsum⟩
  obtain ⟨u, w, hψ_eq⟩ := hSR1 r
  have h1 : ψ r = vecTensor (u 0) (w 0) := by
    rw [hψ_eq, Fin.sum_univ_one]
  dsimp only
  rw [h1]
  exact hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_vecTensor D (u 0) (w 0)

/-- **Schur-Graph Decomposability Criterion for `St(2, 3)` `I_3`-Schur Lifts on `M_3(ℂ)`**:
if `schurGraphDilate D' ρ` lies in `InSchmidtCone 2` for every `3 ⊗ 3` `IsPPT` operator `ρ`, then
every `1`-positive map `κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` satisfying
`∀ V ∈ St(2, 3), grassmannSchurMatrix κ' D' V ⪰ 0` is unconditionally decomposable. -/
theorem isDecomposableMap_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hκ1 : IsKPositive 1 κ')
    (hGS : ∀ V : Matrix (Fin 3) (Fin 2) ℂ, Vᴴ * V = 1 →
      (grassmannSchurMatrix κ' D' V).PosSemidef)
    (hSG : ∀ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      IsPPT ρ → InSchmidtCone 2 (schurGraphDilate D' ρ)) :
    IsDecomposableMap κ' := by
  have hΨ2 : IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' + choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') :=
    (isTwoPositive_choiIdentityLift_iff_grassmannSchurMatrix_posSemidef (r := 1) hκ1 D').mpr hGS
  have hCH : (choiMatrix κ').IsHermitian :=
    isHermitian_choiMatrix_of_isKPositive (le_refl 1) hκ1
  rw [isDecomposableMap_iff_forall_isPPT_trace_nonneg hCH]
  intro ρ hρ
  rw [← trace_choiIdentityLift_mul_schurGraphDilate κ' D' ρ]
  exact trace_choiMatrix_mul_nonneg_of_isKPositive hΨ2 (hSG ρ hρ)

/-- **Yang–Leung–Tang Question 3.9 Reduction to `3 ⊗ 3 ↪ 4 ⊗ 3` Schur-Graph Dilation**:
if `InSchmidtCone 2 (schurGraphDilate D' ρ)` holds for every `3 ⊗ 3` `IsPPT` operator `ρ` and
coupling `D' : Fin 3 → M_3(ℂ)` (already proved unconditionally for all separable `ρ` by
`inSchmidtCone_two_schurGraphDilate_of_isSeparable`), then every `2`-positive linear map
`Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable and every `3 ⊗ 4` `IsPPT` operator lies in
`InSchmidtCone 2`. -/
theorem forall_fin3_fin4_isPPT_inSchmidtCone_two_of_schurGraphDilate
    (hSG : ∀ (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
      (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
      IsPPT ρ → InSchmidtCone 2 (schurGraphDilate D' ρ)) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hmaps : ∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ := by
    intro Φ hΦ2
    by_contra hnd
    obtain ⟨κ', D', hκ1, hκ_nd, hGS, _, _⟩ :=
      exists_twoPositive_indecomposable_fin3_fin4_iff_swapped_qutrit_identity_schurLift.mp
        ⟨Φ, hΦ2, hnd⟩
    exact hκ_nd (isDecomposableMap_of_forall_isPPT_schurGraphDilate_inSchmidtCone_two
      hκ1 hGS (hSG D'))
  exact ⟨hmaps,
    (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (m := Fin 3)
      (n := Fin 4) (by decide : 1 ≤ 2)).mp hmaps⟩

end TruthMines.QuquartPPTSchmidtNumber


