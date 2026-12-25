module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coordinate-Free Complex `*-`Subalgebra Decomposition and Linear `2`-WL Matrix-Sequence Bounds

Proves from first principles (zero external axioms) the finite-dimensional complex `*-`algebra
length machinery underlying Simon Döring & Daniel Neuen's linear `O(n)` stabilization theorem for
`2`-dimensional Weisfeiler–Leman (`arXiv:2609.17364`, Sept. 2026), lifted to finite direct products
`ι → Mat_m(ℂ)` for joint higher-dimensional subspace closure:

1. **Minimal Self-Adjoint Projections and Coordinate-Free Wedderburn Block Embedding**:
   Every proper `ᴴ`-closed unital subalgebra `𝒜 < Mat_m(ℂ)` (`m ≥ 2`) decomposes `1 = ∑ P_j` into
   pairwise orthogonal minimal self-adjoint projections, whose partial-isometry equivalence classes
   `a : Fin q` (`q ≥ 1`) have multiplicities `α a ≥ 1` and block sizes `1 ≤ β a < m` with
   `∑ a, α a * β a = m`, inducing an injective unital `*-`algebra embedding
   `𝒜 → ∀ a : Fin q, Mat_{β a}(ℂ)` (`WedderburnBlockDecomp`) and yielding `β a` orthonormal vectors
   whose rank-`1` outer products lie in `𝒜` whenever `2 * β a > m` (`α a = 1`).
2. **Subspace `*-`Sequences, Direct-Product Subadditivity, and Pure `Nat.clog 2` Linear Bound**:
   Every strictly ascending `*-`closed subspace sequence `V 0 < V 1 < ... < V ℓ ≤ Mat_m(ℂ)` with
   `V 0 = ℂ · 1` and `V i · V i ≤ V (i + 1)` has length `ℓ ≤ 6 (m - 1)` (`starLambda_matrix_le`),
   binary products satisfy `Λ(A × B) ≤ Λ(A) + Λ(B) + 1` (`starLambda_prod_le`), and nonempty finite
   `Fin q`-indexed products (`q ≥ 1`) satisfy
   `Λ(∀ a : Fin q, B a) + 1 ≤ ∑ a : Fin q, (Λ(B a) + 1)` (`starLambda_pi_add_one_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix BigOperators

namespace TruthMines.Results.TreewidthHomomorphismBounds

/-! ## Euclidean and Hilbert–Schmidt Inner Products on `ℂ^m` and `Mat_m(ℂ)` -/

/-- Standard sesquilinear inner product `∑ i, star (u i) * v i` on `Fin m → ℂ`. -/
def vecInner {m : ℕ} (u v : Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, star (u i) * v i

/-- Squared Euclidean norm `∑ i, ‖u i‖^2` on `Fin m → ℂ`. -/
noncomputable def vecNormSq {m : ℕ} (u : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖u i‖ ^ 2

/-- Rank-`1` outer product matrix `(u vᴴ)_{p,q} = u p * star (v q)`. -/
def outerMat {m : ℕ} (u v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun p q => u p * star (v q)

/-- Frobenius (Hilbert–Schmidt) inner product `tr(Aᴴ * B)` on `Mat_m(ℂ)`. -/
def matInner {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖^2` on `Mat_m(ℂ)`. -/
noncomputable def matNormSq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ ^ 2

lemma complex_star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

lemma vecInner_self_eq_vecNormSq {m : ℕ} (u : Fin m → ℂ) :
    vecInner u u = (vecNormSq u : ℂ) := by
  unfold vecInner vecNormSq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [complex_star_mul_self_eq_norm_sq, Complex.ofReal_pow]

lemma vecNormSq_nonneg {m : ℕ} (u : Fin m → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_eq_zero_iff {m : ℕ} (u : Fin m → ℂ) : vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi : ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl
    simp [vecNormSq]

lemma vecInner_self_eq_zero_iff {m : ℕ} (u : Fin m → ℂ) : vecInner u u = 0 ↔ u = 0 := by
  rw [vecInner_self_eq_vecNormSq]
  exact ⟨fun h => (vecNormSq_eq_zero_iff u).mp (Complex.ofReal_injective (by simpa using h)),
    fun h => by subst h; simp [vecNormSq]⟩

lemma vecInner_add_right {m : ℕ} (u vA vB : Fin m → ℂ) :
    vecInner u (vA + vB) = vecInner u vA + vecInner u vB := by
  simp only [vecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vecInner_smul_left {m : ℕ} (c : ℂ) (u v : Fin m → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]

lemma vecInner_smul_right {m : ℕ} (c : ℂ) (u v : Fin m → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecInner_sub_right {m : ℕ} (u vA vB : Fin m → ℂ) :
    vecInner u (vA - vB) = vecInner u vA - vecInner u vB := by
  rw [sub_eq_add_neg, vecInner_add_right]
  have hNeg : (-vB) = (-1 : ℂ) • vB := by ext i; simp
  rw [hNeg, vecInner_smul_right]
  ring

lemma vecInner_conj_symm {m : ℕ} (u v : Fin m → ℂ) :
    star (vecInner u v) = vecInner v u := by
  simp only [vecInner, star_sum, star_mul', star_star, mul_comm]

lemma vecInner_mulVec_left {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (u v : Fin m → ℂ) :
    vecInner (M.mulVec u) v = vecInner u (Mᴴ.mulVec v) := by
  simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma matInner_self_eq_matNormSq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matInner A A = (matNormSq A : ℂ) := by
  unfold matInner matNormSq
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [complex_star_mul_self_eq_norm_sq, Complex.ofReal_pow]

lemma matNormSq_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ matNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matNormSq_eq_zero_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j', ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hj : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    simp [matNormSq]

lemma matNormSq_pos_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    0 < matNormSq A ↔ A ≠ 0 := by
  constructor
  · intro h hZ; subst hZ; simp [matNormSq] at h
  · intro hNe
    exact lt_of_le_of_ne (matNormSq_nonneg A) (fun hEq => hNe ((matNormSq_eq_zero_iff A).mp hEq.symm))

lemma outerMat_conjTranspose {m : ℕ} (u v : Fin m → ℂ) :
    (outerMat u v)ᴴ = outerMat v u := by
  ext p q
  simp [outerMat, Matrix.conjTranspose_apply, mul_comm]

lemma outerMat_mul_outerMat {m : ℕ} (u v w z : Fin m → ℂ) :
    outerMat u v * outerMat w z = vecInner v w • outerMat u z := by
  ext p q
  simp only [outerMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vecInner,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma outerMat_mul_matrix_mul_outerMat {m : ℕ} (v w : Fin m → ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    outerMat v v * A * outerMat w w = vecInner v (A.mulVec w) • outerMat v w := by
  ext p q
  simp only [outerMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    vecInner, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

/-- Inductive Gram–Schmidt orthonormal basis for any subspace `W : Submodule ℂ (Fin m → ℂ)`. -/
theorem exists_orthonormal_family_of_submodule {m : ℕ} :
    ∀ (d : ℕ) (W : Submodule ℂ (Fin m → ℂ)),
      Module.finrank ℂ W = d →
      ∃ e : Fin d → (Fin m → ℂ),
        (∀ a : Fin d, e a ∈ W) ∧
        (∀ a b : Fin d, vecInner (e a) (e b) = if a = b then 1 else 0) ∧
        (∀ w ∈ W, w = ∑ a : Fin d, vecInner (e a) w • e a) := by
  intro d
  induction d with
  | zero =>
      intro W hDim
      have hBot : W = ⊥ := Submodule.finrank_eq_zero.mp hDim
      refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
      intro w hw
      rw [hBot] at hw
      rw [hw]; simp
  | succ d ih =>
      intro W hDim
      let bW : Module.Basis (Fin (d + 1)) ℂ W := Module.finBasisOfFinrankEq ℂ W hDim
      let idxZero : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
      let uHead : Fin m → ℂ := (bW idxZero : Fin m → ℂ)
      have huHeadMem : uHead ∈ W := (bW idxZero).coe_prop
      have huHeadNe : uHead ≠ 0 := fun hZ => bW.ne_zero idxZero (Subtype.ext hZ)
      have hNormPos : 0 < vecNormSq uHead :=
        lt_of_le_of_ne (vecNormSq_nonneg uHead)
          (fun hEq => huHeadNe ((vecNormSq_eq_zero_iff uHead).mp hEq.symm))
      let sNorm : ℝ := Real.sqrt (vecNormSq uHead)
      have hsPos : 0 < sNorm := Real.sqrt_pos.mpr hNormPos
      have hsSq : sNorm ^ 2 = vecNormSq uHead := Real.sq_sqrt (le_of_lt hNormPos)
      let eHead : Fin m → ℂ := ((sNorm : ℂ)⁻¹) • uHead
      have heHeadMem : eHead ∈ W := Submodule.smul_mem W _ huHeadMem
      have hHeadUnit : vecInner eHead eHead = 1 := by
        dsimp [eHead]
        rw [vecInner_smul_left, vecInner_smul_right, vecInner_self_eq_vecNormSq]
        have hsNe : (sNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
        have hStar : star ((sNorm : ℂ)⁻¹) = (sNorm : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
        rw [hStar]
        have hSq : (vecNormSq uHead : ℂ) = (sNorm : ℂ) * (sNorm : ℂ) := by
          rw [← hsSq]; push_cast; ring
        rw [hSq]; field_simp [hsNe]
      let phi : W →ₗ[ℂ] ℂ :=
        { toFun := fun w => vecInner eHead (w : Fin m → ℂ)
          map_add' := fun w w' => vecInner_add_right eHead _ _
          map_smul' := fun c w => by
            simpa [smul_eq_mul] using vecInner_smul_right c eHead (w : Fin m → ℂ) }
      have hRangePhi : LinearMap.range phi = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨c • ⟨eHead, heHeadMem⟩, ?_⟩
        rw [map_smul, smul_eq_mul]
        change c * vecInner eHead eHead = c
        rw [hHeadUnit, mul_one]
      have hKerDim : Module.finrank ℂ (LinearMap.ker phi) = d := by
        have hRN := LinearMap.finrank_range_add_finrank_ker phi
        rw [hRangePhi, finrank_top, Module.finrank_self, hDim] at hRN
        omega
      let Wsub : Submodule ℂ (Fin m → ℂ) := Submodule.map W.subtype (LinearMap.ker phi)
      let emb : LinearMap.ker phi →ₗ[ℂ] Wsub :=
        { toFun := fun x => ⟨((x : W) : Fin m → ℂ), ⟨(x : W), x.coe_prop, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hEmbBij : Function.Bijective emb := by
        refine ⟨fun x y hxy => ?_, fun y => ?_⟩
        · exact Subtype.ext (Subtype.ext (congrArg (fun z : Wsub => (z : Fin m → ℂ)) hxy))
        · rcases y.coe_prop with ⟨w, hwKer, hwEq⟩
          exact ⟨⟨w, hwKer⟩, Subtype.ext hwEq⟩
      have hDimSub : Module.finrank ℂ Wsub = d := by
        rw [← hKerDim]
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective emb hEmbBij)).symm
      obtain ⟨eTail, hTailMemSub, hTailOrth, hTailSpan⟩ := ih Wsub hDimSub
      have hTailMemW : ∀ j : Fin d, eTail j ∈ W := by
        intro j; rcases hTailMemSub j with ⟨w, _, hwEq⟩; rw [← hwEq]; exact w.coe_prop
      have hHeadOrthTail : ∀ j : Fin d, vecInner eHead (eTail j) = 0 := by
        intro j; rcases hTailMemSub j with ⟨w, hwKer, hwEq⟩; rw [← hwEq]; exact hwKer
      have hTailOrthHead : ∀ j : Fin d, vecInner (eTail j) eHead = 0 := by
        intro j; rw [← vecInner_conj_symm, hHeadOrthTail j, star_zero]
      let e : Fin (d + 1) → (Fin m → ℂ) := Fin.cons eHead eTail
      refine ⟨e, ?_, ?_, ?_⟩
      · intro a
        refine Fin.cases ?_ ?_ a
        · simpa [e] using heHeadMem
        · intro j; simpa [e] using hTailMemW j
      · intro a b
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · simpa [e] using hHeadUnit
          · intro j
            have hNe : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [e, hNe, hHeadOrthTail j]
        · intro i
          refine Fin.cases ?_ ?_ b
          · have hNe : i.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero i
            simp [e, hNe, hTailOrthHead i]
          · intro j
            simp [e, Fin.succ_inj, hTailOrth i j]
      · intro w hw
        let wProj : Fin m → ℂ := w - vecInner eHead w • eHead
        have hwProjW : wProj ∈ W :=
          Submodule.sub_mem W hw (Submodule.smul_mem W _ heHeadMem)
        have hwProjSub : wProj ∈ Wsub := by
          refine ⟨⟨wProj, hwProjW⟩, ?_, rfl⟩
          change vecInner eHead wProj = 0
          dsimp [wProj]
          rw [vecInner_sub_right, vecInner_smul_right, hHeadUnit, mul_one, sub_self]
        have hDecomp := hTailSpan wProj hwProjSub
        have hTailCoeffs : ∀ j : Fin d, vecInner (eTail j) wProj = vecInner (eTail j) w := by
          intro j
          dsimp [wProj]
          rw [vecInner_sub_right, vecInner_smul_right, hTailOrthHead j, mul_zero, sub_zero]
        rw [Fin.sum_univ_succ]
        simp only [e, Fin.cons_zero, Fin.cons_succ]
        have hSumEq : (∑ j : Fin d, vecInner (eTail j) w • eTail j) = wProj := by
          conv_rhs => rw [hDecomp]
          refine Finset.sum_congr rfl fun j _ => by rw [hTailCoeffs j]
        rw [hSumEq]; dsimp [wProj]; abel

/-! ## Self-Adjoint Projections, Minimal Projections, and Scalar Compression -/

/-- A matrix `P ∈ Mat_m(ℂ)` is a self-adjoint projection when `P * P = P` and `Pᴴ = P`. -/
def IsSelfAdjointProj {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P

lemma selfAdjointProj_mulVec_of_mem_range {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) {u : Fin m → ℂ} (hu : u ∈ LinearMap.range P.mulVecLin) :
    P.mulVec u = u := by
  rcases hu with ⟨x, rfl⟩
  change P.mulVec (P.mulVec x) = P.mulVec x
  rw [Matrix.mulVec_mulVec, hP.1]

lemma selfAdjointProj_eq_orthonormal_outer_sum {m d : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) {e : Fin d → (Fin m → ℂ)}
    (heMem : ∀ a : Fin d, e a ∈ LinearMap.range P.mulVecLin)
    (heSpan : ∀ w ∈ LinearMap.range P.mulVecLin, w = ∑ a : Fin d, vecInner (e a) w • e a) :
    P = ∑ a : Fin d, outerMat (e a) (e a) := by
  ext p q
  have hCol : P.mulVec (Pi.single q (1 : ℂ)) =
      ∑ a : Fin d, vecInner (e a) (Pi.single q (1 : ℂ)) • e a := by
    have hMem : P.mulVec (Pi.single q (1 : ℂ)) ∈ LinearMap.range P.mulVecLin :=
      ⟨Pi.single q (1 : ℂ), rfl⟩
    rw [heSpan _ hMem]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hFix := selfAdjointProj_mulVec_of_mem_range hP (heMem a)
    have hInner : vecInner (e a) (P.mulVec (Pi.single q (1 : ℂ))) =
        vecInner (e a) (Pi.single q (1 : ℂ)) := by
      calc
        vecInner (e a) (P.mulVec (Pi.single q (1 : ℂ))) =
            vecInner (Pᴴ.mulVec (e a)) (Pi.single q (1 : ℂ)) := by
              rw [← vecInner_conj_symm, vecInner_mulVec_left, vecInner_conj_symm]
        _ = vecInner (e a) (Pi.single q (1 : ℂ)) := by rw [hP.2, hFix]
    rw [hInner]
  have hEvalP := congrFun hCol p
  have hLHS : P.mulVec (Pi.single q (1 : ℂ)) p = P p q := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hLHS] at hEvalP
  rw [hEvalP, Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hCoeff : vecInner (e a) (Pi.single q (1 : ℂ)) = star (e a q) := by
    simp [vecInner, Pi.single_apply]
  simp [outerMat, hCoeff, mul_comm]

lemma selfAdjointProj_trace_eq_rank {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) :
    P.trace = (P.rank : ℂ) := by
  obtain ⟨e, heMem, heOrth, heSpan⟩ :=
    exists_orthonormal_family_of_submodule P.rank (LinearMap.range P.mulVecLin) rfl
  have hEq := selfAdjointProj_eq_orthonormal_outer_sum hP heMem heSpan
  change (∑ i : Fin m, P i i) = (P.rank : ℂ)
  have hDiag : ∀ i : Fin m, P i i = ∑ a : Fin P.rank, star (e a i) * e a i := by
    intro i
    have hi := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M i i) hEq
    rw [hi, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => by simp [outerMat, mul_comm]
  simp_rw [hDiag]
  rw [Finset.sum_comm]
  have hUnit : ∀ a : Fin P.rank, (∑ i : Fin m, star (e a i) * e a i) = 1 :=
    fun a => by simpa [vecInner] using heOrth a a
  simp_rw [hUnit]; simp

lemma selfAdjointProj_rank_pos_of_ne_zero {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsSelfAdjointProj P) (hNe : P ≠ 0) :
    1 ≤ P.rank := by
  by_contra hNotPos
  have hrZero : P.rank = 0 := by omega
  obtain ⟨e, heMem, _, heSpan⟩ :=
    exists_orthonormal_family_of_submodule 0 (LinearMap.range P.mulVecLin) hrZero
  exact hNe ((selfAdjointProj_eq_orthonormal_outer_sum hP heMem heSpan).trans (by simp))

/-- If `H ≤ ℂ^m` (`m ≥ 1`) has `finrank ≥ m - 1`, there exist `v : Fin m → (Fin m → ℂ)` with
`∑ i, outerMat (v i) (v i) = 1` and `v i ∈ H` for all `i.val < m - 1`. -/
lemma exists_resolution_of_identity_codim_one {m : ℕ} (hm : 1 ≤ m)
    (H : Submodule ℂ (Fin m → ℂ)) (hDim : m - 1 ≤ Module.finrank ℂ H) :
    ∃ v : Fin m → (Fin m → ℂ),
      (∀ i : Fin m, i.val < m - 1 → v i ∈ H) ∧
      (∑ i : Fin m, outerMat (v i) (v i)) = 1 := by
  have hMax : Module.finrank ℂ H ≤ m := by
    have hTop : Module.finrank ℂ (Fin m → ℂ) = m := Module.finrank_fin_fun ℂ
    simpa [hTop] using Submodule.finrank_le H
  have hCases : Module.finrank ℂ H = m ∨ Module.finrank ℂ H = m - 1 := by omega
  rcases hCases with hFull | hCodim1
  · have hTopEq : H = ⊤ := Submodule.eq_top_of_finrank_eq (hFull.trans (Module.finrank_fin_fun ℂ).symm)
    have hRangeOne : LinearMap.range (1 : Matrix (Fin m) (Fin m) ℂ).mulVecLin = ⊤ := by
      rw [eq_top_iff]; intro x _; exact ⟨x, by simp⟩
    have hRankOne : (1 : Matrix (Fin m) (Fin m) ℂ).rank = m := by
      change Module.finrank ℂ (LinearMap.range (1 : Matrix (Fin m) (Fin m) ℂ).mulVecLin) = m
      rw [hRangeOne, finrank_top, Module.finrank_fin_fun]
    obtain ⟨v, hvMem, _, hvSpan⟩ :=
      exists_orthonormal_family_of_submodule m
        (LinearMap.range (1 : Matrix (Fin m) (Fin m) ℂ).mulVecLin) hRankOne
    refine ⟨v, fun i _ => hTopEq ▸ Submodule.mem_top, ?_⟩
    exact (selfAdjointProj_eq_orthonormal_outer_sum ⟨mul_one 1, Matrix.conjTranspose_one⟩
      hvMem hvSpan).symm
  · obtain ⟨e₀, he₀Mem, he₀Orth, _⟩ := exists_orthonormal_family_of_submodule (m - 1) H hCodim1
    let P : Matrix (Fin m) (Fin m) ℂ := ∑ a : Fin (m - 1), outerMat (e₀ a) (e₀ a)
    have hPherm : Pᴴ = P := by
      dsimp [P]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => outerMat_conjTranspose _ _
    have hPidem : P * P = P := by
      dsimp [P]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      have hEach : ∀ b : Fin (m - 1),
          outerMat (e₀ a) (e₀ a) * outerMat (e₀ b) (e₀ b) =
            if a = b then outerMat (e₀ a) (e₀ a) else 0 := by
        intro b
        rw [outerMat_mul_outerMat, he₀Orth a b]
        split_ifs with hab
        · subst hab; simp
        · simp
      simp_rw [hEach]
      simp
    have hPtrace : P.trace = ((m - 1 : ℕ) : ℂ) := by
      dsimp [P]
      rw [Matrix.trace_sum]
      have hEach : ∀ a : Fin (m - 1), (outerMat (e₀ a) (e₀ a)).trace = 1 := by
        intro a
        change (∑ i : Fin m, (outerMat (e₀ a) (e₀ a)) i i) = 1
        have h1 : (∑ i : Fin m, (outerMat (e₀ a) (e₀ a)) i i) = vecInner (e₀ a) (e₀ a) := by
          simp [outerMat, vecInner, mul_comm]
        rw [h1, he₀Orth a a]; simp
      simp_rw [hEach]; simp
    let Q : Matrix (Fin m) (Fin m) ℂ := 1 - P
    have hQproj : IsSelfAdjointProj Q := by
      refine ⟨?_, ?_⟩
      · dsimp [Q]; rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, hPidem]; abel
      · dsimp [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPherm]
    have hQrank : Q.rank = 1 := by
      have hTr : Q.trace = 1 := by
        dsimp [Q]
        rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hPtrace]
        have hmEq : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; ring
        rw [hmEq]; ring
      rw [selfAdjointProj_trace_eq_rank hQproj] at hTr
      exact_mod_cast hTr
    obtain ⟨e₁, he₁Mem, _, he₁Span⟩ :=
      exists_orthonormal_family_of_submodule 1 (LinearMap.range Q.mulVecLin) hQrank
    let zeroIdx : Fin 1 := ⟨0, by decide⟩
    have hQeq : Q = outerMat (e₁ zeroIdx) (e₁ zeroIdx) := by
      simpa [zeroIdx] using selfAdjointProj_eq_orthonormal_outer_sum hQproj he₁Mem he₁Span
    let v : Fin m → (Fin m → ℂ) := fun i =>
      if hi : i.val < m - 1 then e₀ ⟨i.val, hi⟩ else e₁ zeroIdx
    refine ⟨v, ?_, ?_⟩
    · intro i hi
      dsimp [v]
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact he₀Mem ⟨i.val, hi⟩
    · let emb : Fin (m - 1) → Fin m := fun a => ⟨a.val, by omega⟩
      let lastIdx : Fin m := ⟨m - 1, by omega⟩
      have hDisj : lastIdx ∉ Finset.image emb Finset.univ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro a hEq
        have hv : a.val = m - 1 := congrArg Fin.val hEq
        omega
      have hUniv : (Finset.univ : Finset (Fin m)) =
          insert lastIdx (Finset.image emb Finset.univ) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hi : i.val < m - 1
        · right; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · left; exact Fin.ext (by dsimp [lastIdx]; omega)
      rw [hUniv, Finset.sum_insert hDisj]
      have hEmbInj : ∀ a ∈ (Finset.univ : Finset (Fin (m - 1))),
          ∀ b ∈ (Finset.univ : Finset (Fin (m - 1))), emb a = emb b → a = b :=
        fun a _ b _ hEq => Fin.ext (by simpa [emb] using congrArg Fin.val hEq)
      have hImg : ∑ x ∈ Finset.image emb Finset.univ, outerMat (v x) (v x) = P := by
        rw [Finset.sum_image hEmbInj]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hvEq : v (emb a) = e₀ a := by
          change (if hi : a.val < m - 1 then e₀ ⟨a.val, hi⟩ else e₁ zeroIdx) = e₀ a
          rw [dite_eq_left_of_eq_true (eq_true a.isLt)]
        rw [hvEq]
      have hLast : outerMat (v lastIdx) (v lastIdx) = Q := by
        have hnl : ¬ lastIdx.val < m - 1 := by dsimp [lastIdx]; omega
        have hvLast : v lastIdx = e₁ zeroIdx := by
          dsimp [v]
          rw [dite_eq_right_of_eq_false (eq_false hnl)]
        rw [hvLast, hQeq]
      rw [hImg, hLast]
      dsimp [Q]; abel

lemma mul_outerMat_mul_conjTranspose {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (w z : Fin m → ℂ) :
    A * outerMat w z * Bᴴ = outerMat (A.mulVec w) (B.mulVec z) := by
  ext p q
  simp only [outerMat, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- A minimal self-adjoint projection in a matrix subalgebra `𝒜 ≤ Mat_m(ℂ)`. -/
def IsMinimalSelfAdjointProj {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ))
    (P : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  P ∈ 𝒜 ∧ IsSelfAdjointProj P ∧ P ≠ 0 ∧
    ∀ Q ∈ 𝒜, IsSelfAdjointProj Q → P * Q = Q → Q * P = Q → Q = 0 ∨ Q = P

/-- Scalar compression on Hermitian elements `Hᴴ = H` of a `ᴴ`-closed subalgebra `𝒜 ≤ Mat_m(ℂ)`. -/
theorem minimal_selfAdjointProj_compress_hermitian {m : ℕ}
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    {P : Matrix (Fin m) (Fin m) ℂ} (hMin : IsMinimalSelfAdjointProj 𝒜 P)
    {H : Matrix (Fin m) (Fin m) ℂ} (hHmem : H ∈ 𝒜) (hHherm : Hᴴ = H) :
    ∃ μ : ℂ, P * H * P = μ • P := by
  rcases hMin with ⟨hPmem, hPproj, hPne, hPmin⟩
  set Y : Matrix (Fin m) (Fin m) ℂ := P * H * P
  have hYmem : Y ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hPmem hHmem) hPmem
  have hYherm : Yᴴ = Y := by
    dsimp [Y]; simp only [Matrix.conjTranspose_mul, hPproj.2, hHherm, Matrix.mul_assoc]
  have hPY : P * Y = Y := by
    dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPproj.1]
  have hYP : Y * P = Y := by
    dsimp [Y]; rw [Matrix.mul_assoc, hPproj.1]
  let WP : Submodule ℂ (Fin m → ℂ) := LinearMap.range P.mulVecLin
  have hWPpos : 1 ≤ Module.finrank ℂ WP := selfAdjointProj_rank_pos_of_ne_zero hPproj hPne
  have : Nontrivial WP := Module.nontrivial_of_finrank_pos hWPpos
  let fY : Module.End ℂ WP :=
    { toFun := fun w =>
        ⟨Y.mulVec (w : Fin m → ℂ), by
          rw [← hPY, ← Matrix.mulVec_mulVec]
          exact ⟨Y.mulVec (w : Fin m → ℂ), rfl⟩⟩
      map_add' := fun w w' => Subtype.ext (Matrix.mulVec_add Y _ _)
      map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul Y c _) }
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fY
  obtain ⟨wEig, hwEigMem, hwEigNe⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one] at hwEigMem
  let vEig : Fin m → ℂ := (wEig : Fin m → ℂ)
  have hvNe : vEig ≠ 0 := fun hZ => hwEigNe (Subtype.ext hZ)
  have hPv : P.mulVec vEig = vEig := selfAdjointProj_mulVec_of_mem_range hPproj wEig.coe_prop
  have hYv : Y.mulVec vEig = μ • vEig := congrArg Subtype.val hwEigMem
  have hStarMu : star μ = μ := by
    have hInnerNe : vecInner vEig vEig ≠ 0 :=
      fun hZ => hvNe ((vecInner_self_eq_zero_iff vEig).mp hZ)
    have hLeft : vecInner vEig (Y.mulVec vEig) = μ * vecInner vEig vEig := by
      rw [hYv, vecInner_smul_right]
    have hRight : vecInner vEig (Y.mulVec vEig) = star μ * vecInner vEig vEig := by
      calc
        vecInner vEig (Y.mulVec vEig) = vecInner (Yᴴ.mulVec vEig) vEig := by
          rw [← vecInner_conj_symm, vecInner_mulVec_left, vecInner_conj_symm]
        _ = vecInner (μ • vEig) vEig := by rw [hYherm, hYv]
        _ = star μ * vecInner vEig vEig := vecInner_smul_left μ vEig vEig
    exact mul_right_cancel₀ hInnerNe (hRight.symm.trans hLeft)
  set Z : Matrix (Fin m) (Fin m) ℂ := Y - μ • P
  have hZmem : Z ∈ 𝒜 := 𝒜.sub_mem hYmem (Subalgebra.smul_mem 𝒜 hPmem μ)
  have hZherm : Zᴴ = Z := by
    dsimp [Z]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hYherm, hStarMu, hPproj.2]
  have hPZ : P * Z = Z := by
    dsimp [Z]; rw [mul_sub, hPY, mul_smul_comm, hPproj.1]
  have hZP : Z * P = Z := by
    dsimp [Z]; rw [sub_mul, hYP, smul_mul_assoc, hPproj.1]
  have hZv : Z.mulVec vEig = 0 := by
    dsimp [Z]
    have hSmul : (μ • P).mulVec vEig = μ • P.mulVec vEig := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [Matrix.sub_mulVec, hYv, hSmul, hPv, sub_self]
  refine ⟨μ, ?_⟩
  suffices hZzero : Z = 0 by exact sub_eq_zero.mp hZzero
  by_contra hZne
  let ℐ : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ) :=
    { carrier := { T | ∃ G ∈ 𝒜, T = Z * G ∧ T = G * Z }
      zero_mem' := ⟨0, 𝒜.zero_mem, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨GA, hGA, hAL, hAR⟩ ⟨GB, hGB, hBL, hBR⟩
        exact ⟨GA + GB, 𝒜.add_mem hGA hGB,
          by rw [hAL, hBL, mul_add], by rw [hAR, hBR, add_mul]⟩
      smul_mem' := by
        rintro c _ ⟨G, hG, hL, hR⟩
        exact ⟨c • G, Subalgebra.smul_mem 𝒜 hG c,
          by rw [hL, mul_smul_comm], by rw [hR, smul_mul_assoc]⟩ }
  have hMemAlgOfI : ∀ {T}, T ∈ ℐ → T ∈ 𝒜 := by
    rintro T ⟨G, hG, rfl, _⟩; exact 𝒜.mul_mem hZmem hG
  have hCommZOfI : ∀ {T}, T ∈ ℐ → Z * T = T * Z := by
    rintro T ⟨G, _, hL, hR⟩
    calc
      Z * T = Z * (G * Z) := by rw [← hR]
      _ = (Z * G) * Z := (Matrix.mul_assoc Z G Z).symm
      _ = T * Z := by rw [← hL]
  let leftMulZ : ℐ →ₗ[ℂ] ℐ :=
    { toFun := fun x =>
        ⟨Z * (x : Matrix (Fin m) (Fin m) ℂ),
          ⟨(x : Matrix (Fin m) (Fin m) ℂ), hMemAlgOfI x.coe_prop,
            rfl, hCommZOfI x.coe_prop⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add Z _ _)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c Z _) }
  have hInj : Function.Injective leftMulZ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hZx : Z * (x : Matrix (Fin m) (Fin m) ℂ) = 0 := congrArg Subtype.val hx
    rcases x.coe_prop with ⟨G, _, hxL, _⟩
    have hConjX : (x : Matrix (Fin m) (Fin m) ℂ)ᴴ = Gᴴ * Zᴴ := by
      rw [hxL, Matrix.conjTranspose_mul]
    have hAdjMul : (x : Matrix (Fin m) (Fin m) ℂ)ᴴ * (x : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      calc
        (x : Matrix (Fin m) (Fin m) ℂ)ᴴ * (x : Matrix (Fin m) (Fin m) ℂ) =
            (Gᴴ * Zᴴ) * (x : Matrix (Fin m) (Fin m) ℂ) := by rw [hConjX]
        _ = Gᴴ * (Z * (x : Matrix (Fin m) (Fin m) ℂ)) := by rw [hZherm, Matrix.mul_assoc]
        _ = 0 := by rw [hZx, mul_zero]
    have hNormSq : matNormSq (x : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      have hHS : matInner (x : Matrix (Fin m) (Fin m) ℂ)
          (x : Matrix (Fin m) (Fin m) ℂ) = 0 := by
        unfold matInner; rw [hAdjMul, Matrix.trace_zero]
      rw [matInner_self_eq_matNormSq] at hHS
      exact Complex.ofReal_injective (by simpa using hHS)
    exact Subtype.ext ((matNormSq_eq_zero_iff _).mp hNormSq)
  have hRangeTop : LinearMap.range leftMulZ = ⊤ := by
    have hRN := LinearMap.finrank_range_add_finrank_ker leftMulZ
    rw [LinearMap.ker_eq_bot.mpr hInj, finrank_bot, add_zero] at hRN
    exact Submodule.eq_top_of_finrank_eq hRN
  have hZinI : Z ∈ ℐ := ⟨1, 𝒜.one_mem, (mul_one Z).symm, (one_mul Z).symm⟩
  have hZinRange : (⟨Z, hZinI⟩ : ℐ) ∈ LinearMap.range leftMulZ := hRangeTop ▸ Submodule.mem_top
  rcases hZinRange with ⟨qElem, hqEq⟩
  let Q : Matrix (Fin m) (Fin m) ℂ := (qElem : Matrix (Fin m) (Fin m) ℂ)
  have hQinI : Q ∈ ℐ := qElem.coe_prop
  have hZQ : Z * Q = Z := congrArg Subtype.val hqEq
  have hQZ : Q * Z = Z := (hCommZOfI hQinI).symm.trans hZQ
  rcases hQinI with ⟨G, hGmem, hQL, hQR⟩
  have hQmem : Q ∈ 𝒜 := hQL ▸ 𝒜.mul_mem hZmem hGmem
  have hQsqInI : Q * Q ∈ ℐ := by
    have hGQcomm : G * Q = Q * G := by
      calc
        G * Q = G * (Z * G) := congrArg (G * ·) hQL
        _ = (G * Z) * G := (Matrix.mul_assoc G Z G).symm
        _ = Q * G := by rw [← hQR]
    refine ⟨G * Q, 𝒜.mul_mem hGmem hQmem, ?_, ?_⟩
    · calc
        Q * Q = (Z * G) * Q := congrArg (· * Q) hQL
        _ = Z * (G * Q) := Matrix.mul_assoc Z G Q
    · calc
        Q * Q = Q * (G * Z) := congrArg (Q * ·) hQR
        _ = (Q * G) * Z := (Matrix.mul_assoc Q G Z).symm
        _ = (G * Q) * Z := by rw [hGQcomm]
  have hQidem : Q * Q = Q := by
    have hDiffInI : Q * Q - Q ∈ ℐ := Submodule.sub_mem ℐ hQsqInI qElem.coe_prop
    have hZero : leftMulZ ⟨Q * Q - Q, hDiffInI⟩ = 0 := by
      apply Subtype.ext; change Z * (Q * Q - Q) = 0
      rw [mul_sub, ← Matrix.mul_assoc, hZQ, hZQ, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val (hInj (hZero.trans leftMulZ.map_zero.symm)))
  have hQstarInI : Qᴴ ∈ ℐ := by
    refine ⟨Gᴴ, hStar𝒜 hGmem, ?_, ?_⟩
    · calc
        Qᴴ = (G * Z)ᴴ := by rw [← hQR]
        _ = Z * Gᴴ := by rw [Matrix.conjTranspose_mul, hZherm]
    · calc
        Qᴴ = (Z * G)ᴴ := by rw [← hQL]
        _ = Gᴴ * Z := by rw [Matrix.conjTranspose_mul, hZherm]
  have hQherm : Qᴴ = Q := by
    have hZQstar : Z * Qᴴ = Z := by
      calc
        Z * Qᴴ = Zᴴ * Qᴴ := by rw [hZherm]
        _ = (Q * Z)ᴴ := (Matrix.conjTranspose_mul Q Z).symm
        _ = Z := by rw [hQZ, hZherm]
    have hDiffInI : Qᴴ - Q ∈ ℐ := Submodule.sub_mem ℐ hQstarInI qElem.coe_prop
    have hZero : leftMulZ ⟨Qᴴ - Q, hDiffInI⟩ = 0 := by
      apply Subtype.ext; change Z * (Qᴴ - Q) = 0
      rw [mul_sub, hZQstar, hZQ, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val (hInj (hZero.trans leftMulZ.map_zero.symm)))
  have hPQ : P * Q = Q := by
    calc
      P * Q = P * (Z * G) := by conv_lhs => rw [hQL]
      _ = (P * Z) * G := (Matrix.mul_assoc P Z G).symm
      _ = Q := by rw [hPZ, ← hQL]
  have hQP : Q * P = Q := by
    calc
      Q * P = (G * Z) * P := by conv_lhs => rw [hQR]
      _ = G * (Z * P) := Matrix.mul_assoc G Z P
      _ = Q := by rw [hZP, ← hQR]
  have hQneZero : Q ≠ 0 := by
    intro hQZ0; rw [hQZ0, mul_zero] at hZQ; exact hZne hZQ.symm
  have hQneP : Q ≠ P := by
    intro hQPeq
    have hQv : Q.mulVec vEig = 0 := by
      rw [hQR, ← Matrix.mulVec_mulVec, hZv, Matrix.mulVec_zero]
    rw [hQPeq, hPv] at hQv
    exact hvNe hQv
  rcases hPmin Q hQmem ⟨hQidem, hQherm⟩ hPQ hQP with hQ0 | hQPeq
  · exact hQneZero hQ0
  · exact hQneP hQPeq

theorem minimal_selfAdjointProj_compress {m : ℕ}
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    {P : Matrix (Fin m) (Fin m) ℂ} (hMin : IsMinimalSelfAdjointProj 𝒜 P)
    {X : Matrix (Fin m) (Fin m) ℂ} (hXmem : X ∈ 𝒜) :
    ∃ c : ℂ, P * X * P = c • P := by
  let Hre : Matrix (Fin m) (Fin m) ℂ := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let Him : Matrix (Fin m) (Fin m) ℂ := (-(Complex.I * (2 : ℂ)⁻¹)) • (X - Xᴴ)
  have hHreMem : Hre ∈ 𝒜 := Subalgebra.smul_mem 𝒜 (𝒜.add_mem hXmem (hStar𝒜 hXmem)) _
  have hHimMem : Him ∈ 𝒜 := Subalgebra.smul_mem 𝒜 (𝒜.sub_mem hXmem (hStar𝒜 hXmem)) _
  have hStarHalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [this, Complex.star_def, Complex.conj_ofReal]
  have hHreHerm : Hreᴴ = Hre := by
    dsimp [Hre]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, hStarHalf, add_comm]
  have hHimHerm : Himᴴ = Him := by
    dsimp [Him]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hStarI : star (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by
      simp [hStarHalf]
    rw [hStarI]; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  obtain ⟨cRe, hcRe⟩ := minimal_selfAdjointProj_compress_hermitian hStar𝒜 hMin hHreMem hHreHerm
  obtain ⟨cIm, hcIm⟩ := minimal_selfAdjointProj_compress_hermitian hStar𝒜 hMin hHimMem hHimHerm
  have hXsplit : X = Hre + Complex.I • Him := by
    ext i j
    change X i j = (2 : ℂ)⁻¹ * (X i j + Xᴴ i j) +
      Complex.I * (-(Complex.I * (2 : ℂ)⁻¹) * (X i j - Xᴴ i j))
    have hIsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      X i j = (2 : ℂ)⁻¹ * (X i j + Xᴴ i j) + (-1 : ℂ) * (-(2 : ℂ)⁻¹ * (X i j - Xᴴ i j)) := by ring
      _ = (2 : ℂ)⁻¹ * (X i j + Xᴴ i j) +
            Complex.I * (-(Complex.I * (2 : ℂ)⁻¹) * (X i j - Xᴴ i j)) := by rw [← hIsq]; ring
  refine ⟨cRe + Complex.I * cIm, ?_⟩
  have hPXP : P * X * P = P * Hre * P + Complex.I • (P * Him * P) := by
    conv_lhs => rw [hXsplit]
    rw [mul_add, add_mul]; congr 1; rw [mul_smul_comm, smul_mul_assoc]
  rw [hPXP, hcRe, hcIm, smul_smul, add_smul]

/-- Pairwise orthogonal decomposition of a self-adjoint projection `P ∈ 𝒜` into minimal
self-adjoint projections of `𝒜`. -/
structure OrthogonalMinimalDecomp {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ))
    (P : Matrix (Fin m) (Fin m) ℂ) where
  count : ℕ
  proj : Fin count → Matrix (Fin m) (Fin m) ℂ
  isMinimal : ∀ i : Fin count, IsMinimalSelfAdjointProj 𝒜 (proj i)
  mul_orth : ∀ {i j : Fin count}, i ≠ j → proj i * proj j = 0
  left_absorb : ∀ i : Fin count, P * proj i = proj i
  right_absorb : ∀ i : Fin count, proj i * P = proj i
  sum_eq : (∑ i : Fin count, proj i) = P

theorem exists_orthogonalMinimalDecomp_of_rank {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) :
    ∀ (d : ℕ) {P : Matrix (Fin m) (Fin m) ℂ},
      P ∈ 𝒜 → IsSelfAdjointProj P → P.rank = d →
      Nonempty (OrthogonalMinimalDecomp 𝒜 P) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hPmem hPproj hPrank
    by_cases hPzero : P = 0
    · subst hPzero
      exact ⟨{
        count := 0
        proj := Fin.elim0
        isMinimal := fun i => Fin.elim0 i
        mul_orth := fun {i _} _ => Fin.elim0 i
        left_absorb := fun i => Fin.elim0 i
        right_absorb := fun i => Fin.elim0 i
        sum_eq := by simp
      }⟩
    · by_cases hMinP : IsMinimalSelfAdjointProj 𝒜 P
      · exact ⟨{
          count := 1
          proj := fun _ => P
          isMinimal := fun _ => hMinP
          mul_orth := fun {i j} hij => False.elim (hij (Subsingleton.elim i j))
          left_absorb := fun _ => hPproj.1
          right_absorb := fun _ => hPproj.1
          sum_eq := by simp
        }⟩
      · have hNotAll : ¬ (∀ Q ∈ 𝒜, IsSelfAdjointProj Q → P * Q = Q → Q * P = Q →
            Q = 0 ∨ Q = P) :=
          fun hAll => hMinP ⟨hPmem, hPproj, hPzero, hAll⟩
        push Not at hNotAll
        rcases hNotAll with ⟨Q, hQmem, hQproj, hPQ, hQP, hQneZero, hQneP⟩
        let Rproj : Matrix (Fin m) (Fin m) ℂ := P - Q
        have hRmem : Rproj ∈ 𝒜 := 𝒜.sub_mem hPmem hQmem
        have hRidem : Rproj * Rproj = Rproj := by
          dsimp [Rproj]; rw [mul_sub, sub_mul, sub_mul, hPproj.1, hPQ, hQP, hQproj.1]; abel
        have hRherm : Rprojᴴ = Rproj := by
          dsimp [Rproj]; rw [Matrix.conjTranspose_sub, hPproj.2, hQproj.2]
        have hRproj : IsSelfAdjointProj Rproj := ⟨hRidem, hRherm⟩
        have hRneZero : Rproj ≠ 0 := fun hZ => hQneP (sub_eq_zero.mp hZ).symm
        have hQRzero : Q * Rproj = 0 := by
          dsimp [Rproj]; rw [mul_sub, hQP, hQproj.1, sub_self]
        have hRQzero : Rproj * Q = 0 := by
          dsimp [Rproj]; rw [sub_mul, hPQ, hQproj.1, sub_self]
        have hPR : P * Rproj = Rproj := by
          dsimp [Rproj]; rw [mul_sub, hPproj.1, hPQ]
        have hRP : Rproj * P = Rproj := by
          dsimp [Rproj]; rw [sub_mul, hPproj.1, hQP]
        have hTraceAdd : P.trace = Q.trace + Rproj.trace := by
          have hSplit : P = Q + Rproj := by dsimp [Rproj]; abel
          conv_lhs => rw [hSplit]
          exact Matrix.trace_add Q Rproj
        rw [selfAdjointProj_trace_eq_rank hPproj, selfAdjointProj_trace_eq_rank hQproj,
          selfAdjointProj_trace_eq_rank hRproj, ← Nat.cast_add] at hTraceAdd
        have hRankAdd : P.rank = Q.rank + Rproj.rank := Nat.cast_injective hTraceAdd
        have hQpos : 1 ≤ Q.rank := selfAdjointProj_rank_pos_of_ne_zero hQproj hQneZero
        have hRpos : 1 ≤ Rproj.rank := selfAdjointProj_rank_pos_of_ne_zero hRproj hRneZero
        obtain ⟨DQ⟩ := ih Q.rank (by omega) hQmem hQproj rfl
        obtain ⟨DR⟩ := ih Rproj.rank (by omega) hRmem hRproj rfl
        let eSum : Fin DQ.count ⊕ Fin DR.count ≃ Fin (DQ.count + DR.count) := finSumFinEquiv
        let combProj (k : Fin (DQ.count + DR.count)) : Matrix (Fin m) (Fin m) ℂ :=
          Sum.elim DQ.proj DR.proj (eSum.symm k)
        refine ⟨{
          count := DQ.count + DR.count
          proj := combProj
          isMinimal := fun k => by
            dsimp [combProj]
            rcases eSum.symm k with i | j
            · exact DQ.isMinimal i
            · exact DR.isMinimal j
          mul_orth := fun {kA kB} hNe => by
            dsimp [combProj]
            rcases hkA : eSum.symm kA with iA | jA <;>
              rcases hkB : eSum.symm kB with iB | jB
            · refine DQ.mul_orth fun hEq => hNe ?_
              exact eSum.symm.injective (hkA.trans (hEq ▸ hkB.symm))
            · dsimp [Sum.elim]
              calc
                DQ.proj iA * DR.proj jB = (DQ.proj iA * Q) * (Rproj * DR.proj jB) := by
                  rw [DQ.right_absorb iA, DR.left_absorb jB]
                _ = DQ.proj iA * ((Q * Rproj) * DR.proj jB) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hQRzero, zero_mul, mul_zero]
            · dsimp [Sum.elim]
              calc
                DR.proj jA * DQ.proj iB = (DR.proj jA * Rproj) * (Q * DQ.proj iB) := by
                  rw [DR.right_absorb jA, DQ.left_absorb iB]
                _ = DR.proj jA * ((Rproj * Q) * DQ.proj iB) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hRQzero, zero_mul, mul_zero]
            · refine DR.mul_orth fun hEq => hNe ?_
              exact eSum.symm.injective (hkA.trans (hEq ▸ hkB.symm))
          left_absorb := fun k => by
            dsimp [combProj]
            rcases eSum.symm k with i | j
            · dsimp [Sum.elim]; rw [← DQ.left_absorb i, ← Matrix.mul_assoc, hPQ, DQ.left_absorb i]
            · dsimp [Sum.elim]; rw [← DR.left_absorb j, ← Matrix.mul_assoc, hPR, DR.left_absorb j]
          right_absorb := fun k => by
            dsimp [combProj]
            rcases eSum.symm k with i | j
            · dsimp [Sum.elim]; rw [← DQ.right_absorb i, Matrix.mul_assoc, hQP, DQ.right_absorb i]
            · dsimp [Sum.elim]; rw [← DR.right_absorb j, Matrix.mul_assoc, hRP, DR.right_absorb j]
          sum_eq := by
            rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
            simp only [combProj, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
              DQ.sum_eq, DR.sum_eq]
            dsimp [Rproj]; abel
        }⟩

theorem exists_unit_orthogonalMinimalDecomp {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) :
    Nonempty (OrthogonalMinimalDecomp 𝒜 (1 : Matrix (Fin m) (Fin m) ℂ)) :=
  exists_orthogonalMinimalDecomp_of_rank 𝒜
    (1 : Matrix (Fin m) (Fin m) ℂ).rank 𝒜.one_mem
    ⟨mul_one 1, Matrix.conjTranspose_one⟩ rfl

/-- Partial-isometry extraction from `Pj * X * Pi ≠ 0` between minimal projections `Pi, Pj ∈ 𝒜`. -/
theorem exists_partialIsometry_of_nonzero_sandwich {m : ℕ}
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    {Pi Pj X : Matrix (Fin m) (Fin m) ℂ}
    (hMinI : IsMinimalSelfAdjointProj 𝒜 Pi)
    (hMinJ : IsMinimalSelfAdjointProj 𝒜 Pj)
    (hXmem : X ∈ 𝒜) (hNonzero : Pj * X * Pi ≠ 0) :
    ∃ E ∈ 𝒜, Pj * E = E ∧ E * Pi = E ∧ Eᴴ * E = Pi ∧ E * Eᴴ = Pj := by
  rcases hMinI with ⟨hPiMem, hPiProj, hPiNe, hPiMin⟩
  rcases hMinJ with ⟨hPjMem, hPjProj, hPjNe, hPjMin⟩
  let Y : Matrix (Fin m) (Fin m) ℂ := Pj * X * Pi
  have hYmem : Y ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hPjMem hXmem) hPiMem
  have hPjY : Pj * Y = Y := by
    dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPjProj.1]
  have hYPi : Y * Pi = Y := by
    dsimp [Y]; rw [Matrix.mul_assoc, hPiProj.1]
  have hPiYYPi : Pi * (Yᴴ * Y) * Pi = Yᴴ * Y := by
    have hLeft : Pi * Yᴴ = Yᴴ := by
      calc
        Pi * Yᴴ = Piᴴ * Yᴴ := by rw [hPiProj.2]
        _ = (Y * Pi)ᴴ := (Matrix.conjTranspose_mul Y Pi).symm
        _ = Yᴴ := by rw [hYPi]
    rw [← Matrix.mul_assoc Pi Yᴴ Y, hLeft, Matrix.mul_assoc, hYPi]
  obtain ⟨c, hc⟩ := minimal_selfAdjointProj_compress hStar𝒜
    ⟨hPiMem, hPiProj, hPiNe, hPiMin⟩ (𝒜.mul_mem (hStar𝒜 hYmem) hYmem)
  rw [hPiYYPi] at hc
  have hTraceEq : (matNormSq Y : ℂ) = c * (Pi.rank : ℂ) := by
    have hHS : matInner Y Y = (c • Pi).trace := by unfold matInner; rw [hc]
    rw [matInner_self_eq_matNormSq, Matrix.trace_smul, smul_eq_mul,
      selfAdjointProj_trace_eq_rank hPiProj] at hHS
    exact hHS
  have hRankIPos : 1 ≤ Pi.rank := selfAdjointProj_rank_pos_of_ne_zero hPiProj hPiNe
  have hNormYPos : 0 < matNormSq Y := (matNormSq_pos_iff Y).mpr hNonzero
  let alpha : ℝ := matNormSq Y / (Pi.rank : ℝ)
  have hAlphaPos : 0 < alpha := div_pos hNormYPos (by exact_mod_cast hRankIPos)
  have hcEqAlpha : c = (alpha : ℂ) := by
    have hRankNe : ((Pi.rank : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hAlphaMul : (alpha : ℂ) * (Pi.rank : ℂ) = (matNormSq Y : ℂ) := by
      dsimp [alpha]; push_cast; exact div_mul_cancel₀ _ hRankNe
    exact mul_right_cancel₀ hRankNe (hTraceEq.symm.trans hAlphaMul.symm)
  let sNorm : ℝ := Real.sqrt alpha
  have hsPos : 0 < sNorm := Real.sqrt_pos.mpr hAlphaPos
  have hsSq : sNorm ^ 2 = alpha := Real.sq_sqrt (le_of_lt hAlphaPos)
  let E : Matrix (Fin m) (Fin m) ℂ := ((sNorm : ℂ)⁻¹) • Y
  have hEmem : E ∈ 𝒜 := Subalgebra.smul_mem 𝒜 hYmem _
  have hPjE : Pj * E = E := by dsimp [E]; rw [mul_smul_comm, hPjY]
  have hEPi : E * Pi = E := by dsimp [E]; rw [smul_mul_assoc, hYPi]
  have hStarInv : star ((sNorm : ℂ)⁻¹) = (sNorm : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hEstarE : Eᴴ * E = Pi := by
    dsimp [E]
    rw [Matrix.conjTranspose_smul, hStarInv, smul_mul_assoc, mul_smul_comm, hc, hcEqAlpha,
      smul_smul, smul_smul]
    have hsNe : (sNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsPos)
    have hSqC : (alpha : ℂ) = (sNorm : ℂ) * (sNorm : ℂ) := by rw [← hsSq]; push_cast; ring
    have hOne : (sNorm : ℂ)⁻¹ * (sNorm : ℂ)⁻¹ * (alpha : ℂ) = 1 := by
      rw [hSqC]; field_simp [hsNe]
    rw [hOne, one_smul]
  have hEEstarIdem : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
    calc
      (E * Eᴴ) * (E * Eᴴ) = E * (Eᴴ * E) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = (E * Pi) * Eᴴ := by rw [hEstarE]
      _ = E * Eᴴ := by rw [hEPi]
  have hEEstarHerm : (E * Eᴴ)ᴴ = E * Eᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPjEE : Pj * (E * Eᴴ) = E * Eᴴ := by rw [← Matrix.mul_assoc, hPjE]
  have hEEPj : (E * Eᴴ) * Pj = E * Eᴴ := by
    calc
      (E * Eᴴ) * Pj = E * (Pjᴴ * E)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = E * Eᴴ := by rw [hPjProj.2, hPjE]
  have hEEne : E * Eᴴ ≠ 0 := by
    intro hZ
    have hPiZero : Pi = 0 := by
      calc
        Pi = Pi * Pi := hPiProj.1.symm
        _ = (Eᴴ * E) * (Eᴴ * E) := by rw [hEstarE]
        _ = Eᴴ * ((E * Eᴴ) * E) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, zero_mul, mul_zero]
    exact hPiNe hPiZero
  rcases hPjMin (E * Eᴴ) (𝒜.mul_mem hEmem (hStar𝒜 hEmem)) ⟨hEEstarIdem, hEEstarHerm⟩
      hPjEE hEEPj with hZero | hEqPj
  · exact False.elim (hEEne hZero)
  · exact ⟨E, hEmem, hPjE, hEPi, hEstarE, hEqPj⟩

/-! ## Coordinate-Free Wedderburn Block Embedding of `ᴴ`-Closed Subalgebras -/

/-- Coordinate-free Wedderburn block embedding data for a `ᴴ`-closed proper subalgebra
`𝒜 < Mat_m(ℂ)` (`m ≥ 2`), packaging block sizes `1 ≤ β a < m`, multiplicities `α a ≥ 1` with
`∑ a, α a * β a = m`, and a jointly injective unital `*-`algebra homomorphism into
`∀ a : Fin numBlocks, Mat_{β a}(ℂ)`. -/
structure WedderburnBlockDecomp {m : ℕ}
    (𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) where
  numBlocks : ℕ
  numBlocks_pos : 1 ≤ numBlocks
  alpha : Fin numBlocks → ℕ
  beta : Fin numBlocks → ℕ
  alpha_pos : ∀ a : Fin numBlocks, 1 ≤ alpha a
  beta_pos : ∀ a : Fin numBlocks, 1 ≤ beta a
  beta_lt : ∀ a : Fin numBlocks, beta a < m
  sum_alpha_mul_beta : (∑ a : Fin numBlocks, alpha a * beta a) = m
  toBlock : (a : Fin numBlocks) → Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin (beta a)) (Fin (beta a)) ℂ
  toBlock_one : ∀ a : Fin numBlocks, toBlock a 1 = 1
  toBlock_mul : ∀ (a : Fin numBlocks) {X Y : Matrix (Fin m) (Fin m) ℂ},
    X ∈ 𝒜 → Y ∈ 𝒜 → toBlock a (X * Y) = toBlock a X * toBlock a Y
  toBlock_conjTranspose : ∀ (a : Fin numBlocks) (X : Matrix (Fin m) (Fin m) ℂ),
    toBlock a Xᴴ = (toBlock a X)ᴴ
  inj_on_alg : ∀ {X Y : Matrix (Fin m) (Fin m) ℂ}, X ∈ 𝒜 → Y ∈ 𝒜 →
    (∀ a : Fin numBlocks, toBlock a X = toBlock a Y) → X = Y
  orthonormal_outer_of_gt_half : ∀ a : Fin numBlocks, m < 2 * beta a →
    ∃ e : Fin (beta a) → (Fin m → ℂ),
      (∀ u v : Fin (beta a), vecInner (e u) (e v) = if u = v then 1 else 0) ∧
      (∀ u v : Fin (beta a), outerMat (e u) (e v) ∈ 𝒜)

theorem exists_wedderburn_block_decomp {m : ℕ} (hm : 2 ≤ m)
    {𝒜 : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (hStar𝒜 : ∀ {X}, X ∈ 𝒜 → Xᴴ ∈ 𝒜)
    (hProper : 𝒜 ≠ ⊤) :
    Nonempty (WedderburnBlockDecomp 𝒜) := by
  classical
  obtain ⟨D⟩ := exists_unit_orthogonalMinimalDecomp 𝒜
  have hCountPos : 1 ≤ D.count := by
    by_contra hZero
    have hc0 : D.count = 0 := by omega
    have hOneZero : (1 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
      rw [← D.sum_eq]
      exact Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; omega)
    have h00 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M ⟨0, by omega⟩ ⟨0, by omega⟩) hOneZero
    simp at h00
  let Ps : Fin D.count → Matrix (Fin m) (Fin m) ℂ := D.proj
  have hPsMin : ∀ i : Fin D.count, IsMinimalSelfAdjointProj 𝒜 (Ps i) := D.isMinimal
  have hPsMem : ∀ i : Fin D.count, Ps i ∈ 𝒜 := fun i => (hPsMin i).1
  have hPsProj : ∀ i : Fin D.count, IsSelfAdjointProj (Ps i) := fun i => (hPsMin i).2.1
  -- Equivalence relation `i ~ j ↔ ∃ X ∈ 𝒜, Ps j * X * Ps i ≠ 0`
  let rel (i j : Fin D.count) : Prop := ∃ X ∈ 𝒜, Ps j * X * Ps i ≠ 0
  have hRelRefl : ∀ i, rel i i := fun i =>
    ⟨1, 𝒜.one_mem, by rw [mul_one, (hPsProj i).1]; exact (hPsMin i).2.2.1⟩
  have hRelSymm : ∀ {i j}, rel i j → rel j i := by
    rintro i j ⟨X, hX, hNe⟩
    refine ⟨Xᴴ, hStar𝒜 hX, fun hZ => hNe ?_⟩
    have hConj := congrArg Matrix.conjTranspose hZ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hPsProj i).2, (hPsProj j).2, Matrix.conjTranspose_zero] at hConj
    simpa only [Matrix.mul_assoc] using hConj
  have hRelTrans : ∀ {i j k}, rel i j → rel j k → rel i k := by
    rintro i j k ⟨X₁, hX₁, hNe₁⟩ ⟨X₂, hX₂, hNe₂⟩
    obtain ⟨E₁, hE₁Mem, hPjE₁, hE₁Pi, hE₁StarE₁, _⟩ :=
      exists_partialIsometry_of_nonzero_sandwich hStar𝒜 (hPsMin i) (hPsMin j) hX₁ hNe₁
    obtain ⟨E₂, hE₂Mem, hPkE₂, hE₂Pj, hE₂StarE₂, _⟩ :=
      exists_partialIsometry_of_nonzero_sandwich hStar𝒜 (hPsMin j) (hPsMin k) hX₂ hNe₂
    refine ⟨E₂ * E₁, 𝒜.mul_mem hE₂Mem hE₁Mem, ?_⟩
    intro hZ
    have hProd : Ps k * (E₂ * E₁) * Ps i = E₂ * E₁ := by
      calc
        Ps k * (E₂ * E₁) * Ps i = (Ps k * E₂) * (E₁ * Ps i) := by simp only [Matrix.mul_assoc]
        _ = E₂ * E₁ := by rw [hPkE₂, hE₁Pi]
    rw [hProd] at hZ
    have hPiZ : Ps i = 0 := by
      calc
        Ps i = E₁ᴴ * E₁ := hE₁StarE₁.symm
        _ = E₁ᴴ * (Ps j * E₁) := by rw [hPjE₁]
        _ = E₁ᴴ * ((E₂ᴴ * E₂) * E₁) := by rw [hE₂StarE₂]
        _ = (E₁ᴴ * E₂ᴴ) * (E₂ * E₁) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, mul_zero]
    exact (hPsMin i).2.2.1 hPiZ
  let sRel : Setoid (Fin D.count) :=
    { r := rel
      iseqv := ⟨hRelRefl, @hRelSymm, @hRelTrans⟩ }
  let Q := Quotient sRel
  let q : ℕ := Fintype.card Q
  have hQnonempty : Nonempty Q := ⟨Quotient.mk sRel ⟨0, hCountPos⟩⟩
  have hqPos : 1 ≤ q := Fintype.card_pos_iff.mpr hQnonempty
  let eQ : Fin q ≃ Q := (Fintype.equivFin Q).symm
  let cls (a : Fin q) : Finset (Fin D.count) :=
    Finset.univ.filter (fun j : Fin D.count => Quotient.mk sRel j = eQ a)
  have hClsNonempty : ∀ a : Fin q, (cls a).Nonempty := by
    intro a
    obtain ⟨j, hj⟩ := Quotient.exists_rep (eQ a)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let beta (a : Fin q) : ℕ := (cls a).card
  have hBetaPos : ∀ a : Fin q, 1 ≤ beta a := fun a => Finset.card_pos.mpr (hClsNonempty a)
  let eCls (a : Fin q) : Fin (beta a) ≃ {j : Fin D.count // j ∈ cls a} :=
    ((Fintype.equivFin {j : Fin D.count // j ∈ cls a}).trans
      (Equiv.cast (congrArg Fin (Fintype.card_coe (cls a))))).symm
  let idx (a : Fin q) (u : Fin (beta a)) : Fin D.count := (eCls a u).1
  have hIdxInj : ∀ (a : Fin q), Function.Injective (idx a) := by
    intro a u v huv
    exact (eCls a).injective (Subtype.ext huv)
  have hIdxMem : ∀ (a : Fin q) (u : Fin (beta a)), idx a u ∈ cls a := fun a u => (eCls a u).2
  have hIdxDisj : ∀ {a b : Fin q}, a ≠ b → ∀ u v, idx a u ≠ idx b v := by
    intro a b hab u v hEq
    have ha : Quotient.mk sRel (idx a u) = eQ a := (Finset.mem_filter.mp (hIdxMem a u)).2
    have hb : Quotient.mk sRel (idx b v) = eQ b := (Finset.mem_filter.mp (hIdxMem b v)).2
    rw [hEq, hb] at ha
    exact hab (eQ.injective ha.symm)
  let rep (a : Fin q) : Fin D.count := idx a ⟨0, hBetaPos a⟩
  let alpha (a : Fin q) : ℕ := (Ps (rep a)).rank
  have hAlphaPos : ∀ a : Fin q, 1 ≤ alpha a :=
    fun a => selfAdjointProj_rank_pos_of_ne_zero (hPsProj (rep a)) (hPsMin (rep a)).2.2.1
  -- Partial isometries `E a u ∈ 𝒜` from `Ps (rep a)` to `Ps (idx a u)`
  have hRelRepIdx : ∀ (a : Fin q) (u : Fin (beta a)), rel (rep a) (idx a u) := by
    intro a u
    have h1 : Quotient.mk sRel (rep a) = eQ a :=
      (Finset.mem_filter.mp (hIdxMem a ⟨0, hBetaPos a⟩)).2
    have h2 : Quotient.mk sRel (idx a u) = eQ a := (Finset.mem_filter.mp (hIdxMem a u)).2
    exact Quotient.exact (h1.trans h2.symm)
  have hExistsE : ∀ (a : Fin q) (u : Fin (beta a)),
      ∃ E ∈ 𝒜, Ps (idx a u) * E = E ∧ E * Ps (rep a) = E ∧
        Eᴴ * E = Ps (rep a) ∧ E * Eᴴ = Ps (idx a u) := by
    intro a u
    rcases hRelRepIdx a u with ⟨X, hX, hNe⟩
    exact exists_partialIsometry_of_nonzero_sandwich hStar𝒜 (hPsMin (rep a))
      (hPsMin (idx a u)) hX hNe
  let E (a : Fin q) (u : Fin (beta a)) : Matrix (Fin m) (Fin m) ℂ :=
    Classical.choose (hExistsE a u)
  have hESpec : ∀ (a : Fin q) (u : Fin (beta a)),
      E a u ∈ 𝒜 ∧ Ps (idx a u) * E a u = E a u ∧ E a u * Ps (rep a) = E a u ∧
        (E a u)ᴴ * E a u = Ps (rep a) ∧ E a u * (E a u)ᴴ = Ps (idx a u) :=
    fun a u => Classical.choose_spec (hExistsE a u)
  have hRankIdx : ∀ (a : Fin q) (u : Fin (beta a)), (Ps (idx a u)).rank = alpha a := by
    intro a u
    have hTr1 : (Ps (idx a u)).trace = (Ps (rep a)).trace := by
      rw [← (hESpec a u).2.2.2.2, ← (hESpec a u).2.2.2.1, Matrix.trace_mul_comm]
    rw [selfAdjointProj_trace_eq_rank (hPsProj (idx a u)),
      selfAdjointProj_trace_eq_rank (hPsProj (rep a))] at hTr1
    exact Nat.cast_injective hTr1
  -- Partition of `Fin D.count` into `cls a` gives `∑ a, alpha a * beta a = m`
  have hSumAlphaBeta : (∑ a : Fin q, alpha a * beta a) = m := by
    have hOneTr : (1 : Matrix (Fin m) (Fin m) ℂ).trace = (m : ℂ) := by
      rw [Matrix.trace_one, Fintype.card_fin]
    rw [← D.sum_eq, Matrix.trace_sum] at hOneTr
    have hEachTr : ∀ j : Fin D.count, (D.proj j).trace = ((Ps j).rank : ℂ) :=
      fun j => selfAdjointProj_trace_eq_rank (hPsProj j)
    simp_rw [hEachTr] at hOneTr
    have hSumNat : (∑ j : Fin D.count, (Ps j).rank) = m := by exact_mod_cast hOneTr
    rw [← hSumNat]
    have hPart : (Finset.univ : Finset (Fin D.count)) =
        Finset.univ.biUnion cls := by
      ext j
      rw [Finset.mem_biUnion]
      exact ⟨fun _ => ⟨eQ.symm (Quotient.mk sRel j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (eQ.apply_symm_apply _).symm⟩⟩,
        fun _ => Finset.mem_univ j⟩
    have hPairwiseDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q))) cls := by
      intro a _ b _ hab
      change Disjoint (cls a) (cls b)
      rw [Finset.disjoint_left]
      intro j hja hjb
      have ha : Quotient.mk sRel j = eQ a := (Finset.mem_filter.mp hja).2
      have hb : Quotient.mk sRel j = eQ b := (Finset.mem_filter.mp hjb).2
      exact hab (eQ.injective (ha.symm.trans hb))
    conv_rhs => rw [hPart, Finset.sum_biUnion hPairwiseDisj]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hClsImg : cls a = Finset.image (idx a) Finset.univ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hj; exact ⟨(eCls a).symm ⟨j, hj⟩, by simp [idx]⟩
      · rintro ⟨u, rfl⟩; exact hIdxMem a u
    rw [hClsImg, Finset.sum_image (fun u _ v _ h => hIdxInj a h)]
    simp_rw [hRankIdx a]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  -- Mutual orthogonality of `E a u` across distinct indices
  have hEOrth : ∀ {a : Fin q} {u v : Fin (beta a)}, u ≠ v → (E a u)ᴴ * E a v = 0 := by
    intro a u v huv
    have hNeIdx : idx a u ≠ idx a v := fun h => huv (hIdxInj a h)
    calc
      (E a u)ᴴ * E a v = (Ps (idx a u) * E a u)ᴴ * (Ps (idx a v) * E a v) := by
        rw [(hESpec a u).2.1, (hESpec a v).2.1]
      _ = (E a u)ᴴ * ((Ps (idx a u))ᴴ * Ps (idx a v)) * E a v := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (E a u)ᴴ * (Ps (idx a u) * Ps (idx a v)) * E a v := by
        rw [(hPsProj (idx a u)).2]
      _ = 0 := by rw [D.mul_orth hNeIdx, mul_zero, zero_mul]
  -- Define the explicit trace linear maps `toBlock a`
  let toBlock (a : Fin q) :
      Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin (beta a)) (Fin (beta a)) ℂ :=
    { toFun := fun X => Matrix.of fun u v =>
        ((alpha a : ℂ)⁻¹) * ((E a u)ᴴ * X * E a v).trace
      map_add' := fun X Y => by
        ext u v
        simp only [Matrix.of_apply, Matrix.add_apply]
        rw [mul_add, add_mul, Matrix.trace_add, mul_add]
      map_smul' := fun c X => by
        ext u v
        simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
          mul_smul_comm, smul_mul_assoc, Matrix.trace_smul]
        ring }
  -- Key compression identity: `(E a u)ᴴ * X * E a v = (toBlock a X u v) • Ps (rep a)` for `X ∈ 𝒜`
  have hCompressE : ∀ (a : Fin q) (u v : Fin (beta a)) {X : Matrix (Fin m) (Fin m) ℂ},
      X ∈ 𝒜 → (E a u)ᴴ * X * E a v = (toBlock a X u v) • Ps (rep a) := by
    intro a u v X hX
    have hMem : (E a u)ᴴ * X * E a v ∈ 𝒜 :=
      𝒜.mul_mem (𝒜.mul_mem (hStar𝒜 (hESpec a u).1) hX) (hESpec a v).1
    have hSand : Ps (rep a) * ((E a u)ᴴ * X * E a v) * Ps (rep a) = (E a u)ᴴ * X * E a v := by
      have hL : Ps (rep a) * (E a u)ᴴ = (E a u)ᴴ := by
        calc
          Ps (rep a) * (E a u)ᴴ = (Ps (rep a))ᴴ * (E a u)ᴴ := by rw [(hPsProj (rep a)).2]
          _ = (E a u * Ps (rep a))ᴴ := (Matrix.conjTranspose_mul _ _).symm
          _ = (E a u)ᴴ := by rw [(hESpec a u).2.2.1]
      calc
        Ps (rep a) * ((E a u)ᴴ * X * E a v) * Ps (rep a) =
            (Ps (rep a) * (E a u)ᴴ) * X * (E a v * Ps (rep a)) := by simp only [Matrix.mul_assoc]
        _ = (E a u)ᴴ * X * E a v := by rw [hL, (hESpec a v).2.2.1]
    obtain ⟨c, hc⟩ := minimal_selfAdjointProj_compress hStar𝒜 (hPsMin (rep a)) hMem
    rw [hSand] at hc
    have hTr := congrArg Matrix.trace hc
    rw [Matrix.trace_smul, selfAdjointProj_trace_eq_rank (hPsProj (rep a)), smul_eq_mul] at hTr
    have hAlphaNe : ((alpha a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hAlphaPos a; omega)
    have hRankNe : (((Ps (rep a)).rank : ℕ) : ℂ) ≠ 0 := hAlphaNe
    have hcVal : c = toBlock a X u v := by
      dsimp [toBlock, alpha] at hTr ⊢
      calc
        c = (c * ((Ps (rep a)).rank : ℂ)) * (((Ps (rep a)).rank : ℂ)⁻¹) := by
          rw [mul_assoc, mul_inv_cancel₀ hRankNe, mul_one]
        _ = ((Ps (rep a)).rank : ℂ)⁻¹ * ((E a u)ᴴ * X * E a v).trace := by rw [← hTr]; ring
    rw [hc, hcVal]
  have hCornerE : ∀ (a : Fin q) (u v : Fin (beta a)) {X : Matrix (Fin m) (Fin m) ℂ},
      X ∈ 𝒜 → Ps (idx a u) * X * Ps (idx a v) = (toBlock a X u v) • (E a u * (E a v)ᴴ) := by
    intro a u v X hX
    calc
      Ps (idx a u) * X * Ps (idx a v) =
          (E a u * (E a u)ᴴ) * X * (E a v * (E a v)ᴴ) := by
            rw [(hESpec a u).2.2.2.2, (hESpec a v).2.2.2.2]
      _ = E a u * ((E a u)ᴴ * X * E a v) * (E a v)ᴴ := by simp only [Matrix.mul_assoc]
      _ = E a u * ((toBlock a X u v) • Ps (rep a)) * (E a v)ᴴ := by rw [hCompressE a u v hX]
      _ = (toBlock a X u v) • ((E a u * Ps (rep a)) * (E a v)ᴴ) := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = (toBlock a X u v) • (E a u * (E a v)ᴴ) := by rw [(hESpec a u).2.2.1]
  have hToBlockOne : ∀ a : Fin q, toBlock a 1 = 1 := by
    intro a
    ext u v
    have hAlphaNe : ((alpha a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hAlphaPos a; omega)
    dsimp [toBlock]
    rw [mul_one]
    by_cases huv : u = v
    · subst huv
      rw [(hESpec a u).2.2.2.1, selfAdjointProj_trace_eq_rank (hPsProj (rep a))]
      change ((alpha a : ℂ)⁻¹) * (alpha a : ℂ) = (1 : Matrix _ _ ℂ) u u
      rw [Matrix.one_apply_eq, inv_mul_cancel₀ hAlphaNe]
    · rw [hEOrth huv, Matrix.trace_zero, mul_zero, Matrix.one_apply_ne huv]
  have hToBlockConj : ∀ (a : Fin q) (X : Matrix (Fin m) (Fin m) ℂ),
      toBlock a Xᴴ = (toBlock a X)ᴴ := by
    intro a X
    ext u v
    change ((alpha a : ℂ)⁻¹) * ((E a u)ᴴ * Xᴴ * E a v).trace =
      star (((alpha a : ℂ)⁻¹) * ((E a v)ᴴ * X * E a u).trace)
    rw [star_mul']
    have hConjMat : ((E a v)ᴴ * X * E a u)ᴴ = (E a u)ᴴ * Xᴴ * E a v := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hTrConj : star (((E a v)ᴴ * X * E a u).trace) = ((E a u)ᴴ * Xᴴ * E a v).trace := by
      rw [← hConjMat, Matrix.trace_conjTranspose]
    have hRealAlpha : star ((alpha a : ℂ)⁻¹) = (alpha a : ℂ)⁻¹ := by
      have : (alpha a : ℂ) = ((alpha a : ℝ) : ℂ) := by norm_cast
      rw [this, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    rw [hRealAlpha, hTrConj]
  -- Cross-class corners vanish on `𝒜`
  have hCrossZero : ∀ {i j : Fin D.count} {X : Matrix (Fin m) (Fin m) ℂ},
      X ∈ 𝒜 → Quotient.mk sRel i ≠ Quotient.mk sRel j → Ps j * X * Ps i = 0 := by
    intro i j X hX hNeQ
    by_contra hNeZ
    exact hNeQ (Quotient.sound ⟨X, hX, hNeZ⟩)
  have hToBlockMul : ∀ (a : Fin q) {X Y : Matrix (Fin m) (Fin m) ℂ},
      X ∈ 𝒜 → Y ∈ 𝒜 → toBlock a (X * Y) = toBlock a X * toBlock a Y := by
    intro a X Y hX hY
    ext u v
    have hInsert1 : (E a u)ᴴ * (X * Y) * E a v =
        ∑ j : Fin D.count, (E a u)ᴴ * X * Ps j * Y * E a v := by
      calc
        (E a u)ᴴ * (X * Y) * E a v = (E a u)ᴴ * X * 1 * Y * E a v := by simp [Matrix.mul_assoc]
        _ = (E a u)ᴴ * X * (∑ j : Fin D.count, Ps j) * Y * E a v := by rw [D.sum_eq]
        _ = ∑ j : Fin D.count, (E a u)ᴴ * X * Ps j * Y * E a v := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    have hRestrict : ∑ j : Fin D.count, (E a u)ᴴ * X * Ps j * Y * E a v =
        ∑ j ∈ cls a, (E a u)ᴴ * X * Ps j * Y * E a v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjNot => ?_
      have hQa : Quotient.mk sRel (idx a u) = eQ a := (Finset.mem_filter.mp (hIdxMem a u)).2
      have hQj : Quotient.mk sRel j ≠ eQ a := fun h => hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hZeroCorner : Ps (idx a u) * X * Ps j = 0 :=
        hCrossZero hX fun hEq => hQj (hEq.trans hQa)
      have hEuP : (E a u)ᴴ = (E a u)ᴴ * Ps (idx a u) := by
        calc
          (E a u)ᴴ = (Ps (idx a u) * E a u)ᴴ := by rw [(hESpec a u).2.1]
          _ = (E a u)ᴴ * Ps (idx a u) := by rw [Matrix.conjTranspose_mul, (hPsProj (idx a u)).2]
      calc
        (E a u)ᴴ * X * Ps j * Y * E a v =
            (E a u)ᴴ * (Ps (idx a u) * X * Ps j) * Y * E a v := by
              conv_lhs => rw [hEuP]
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZeroCorner, mul_zero, zero_mul, zero_mul]
    have hClsImg : cls a = Finset.image (idx a) Finset.univ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hj => ⟨(eCls a).symm ⟨j, hj⟩, by simp [idx]⟩, fun ⟨w, hw⟩ => hw ▸ hIdxMem a w⟩
    have hSumW : (E a u)ᴴ * (X * Y) * E a v =
        (∑ w : Fin (beta a), toBlock a X u w * toBlock a Y w v) • Ps (rep a) := by
      rw [hInsert1, hRestrict, hClsImg,
        Finset.sum_image (fun w₁ _ w₂ _ h => hIdxInj a h)]
      have hEach : ∀ w : Fin (beta a),
          (E a u)ᴴ * X * Ps (idx a w) * Y * E a v =
            (toBlock a X u w * toBlock a Y w v) • Ps (rep a) := by
        intro w
        calc
          (E a u)ᴴ * X * Ps (idx a w) * Y * E a v =
              (E a u)ᴴ * X * (E a w * (E a w)ᴴ) * Y * E a v := by rw [(hESpec a w).2.2.2.2]
          _ = ((E a u)ᴴ * X * E a w) * ((E a w)ᴴ * Y * E a v) := by simp only [Matrix.mul_assoc]
          _ = ((toBlock a X u w) • Ps (rep a)) * ((toBlock a Y w v) • Ps (rep a)) := by
                rw [hCompressE a u w hX, hCompressE a w v hY]
          _ = (toBlock a X u w * toBlock a Y w v) • (Ps (rep a) * Ps (rep a)) := by
                rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = (toBlock a X u w * toBlock a Y w v) • Ps (rep a) := by rw [(hPsProj (rep a)).1]
      simp_rw [hEach, ← Finset.sum_smul]
    have hAlphaNe : ((alpha a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hAlphaPos a; omega)
    have hLHS := hCompressE a u v (𝒜.mul_mem hX hY)
    rw [hLHS] at hSumW
    have hTr := congrArg Matrix.trace hSumW
    rw [Matrix.trace_smul, Matrix.trace_smul,
      selfAdjointProj_trace_eq_rank (hPsProj (rep a)), smul_eq_mul, smul_eq_mul] at hTr
    exact mul_right_cancel₀ hAlphaNe hTr
  -- Injectivity of `toBlock` on `𝒜`
  have hInjOnAlg : ∀ {X Y : Matrix (Fin m) (Fin m) ℂ}, X ∈ 𝒜 → Y ∈ 𝒜 →
      (∀ a : Fin q, toBlock a X = toBlock a Y) → X = Y := by
    intro X Y hX hY hEqBlocks
    suffices hZero : X - Y = 0 by exact sub_eq_zero.mp hZero
    let Z := X - Y
    have hZmem : Z ∈ 𝒜 := 𝒜.sub_mem hX hY
    have hZblocks : ∀ a : Fin q, toBlock a Z = 0 := by
      intro a; dsimp [Z]; rw [map_sub, hEqBlocks a, sub_self]
    have hAllCorners : ∀ i j : Fin D.count, Ps i * Z * Ps j = 0 := by
      intro i j
      by_cases hSame : Quotient.mk sRel j = Quotient.mk sRel i
      · let a : Fin q := eQ.symm (Quotient.mk sRel i)
        have hiCls : i ∈ cls a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (eQ.apply_symm_apply _).symm⟩
        have hjCls : j ∈ cls a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hSame.trans (eQ.apply_symm_apply _).symm⟩
        let u : Fin (beta a) := (eCls a).symm ⟨i, hiCls⟩
        let v : Fin (beta a) := (eCls a).symm ⟨j, hjCls⟩
        have hu : idx a u = i := by simp [idx, u]
        have hv : idx a v = j := by simp [idx, v]
        rw [← hu, ← hv, hCornerE a u v hZmem, hZblocks a]
        simp
      · exact hCrossZero hZmem hSame
    calc
      Z = 1 * Z * 1 := by simp
      _ = (∑ i : Fin D.count, Ps i) * Z * (∑ j : Fin D.count, Ps j) := by rw [D.sum_eq]
      _ = ∑ i : Fin D.count, ∑ j : Fin D.count, Ps i * Z * Ps j := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = 0 := by simp_rw [hAllCorners]; simp
  -- Matrix units `F a u v = E a u * (E a v)ᴴ ∈ 𝒜` map to standard matrix units in `toBlock a`,
  -- proving surjectivity of `toBlock a` restricted to `𝒜` and hence `(beta a)^2 < m^2` (`beta a < m`).
  have hUnitBlock : ∀ (a : Fin q) (u v : Fin (beta a)),
      toBlock a (E a u * (E a v)ᴴ) = Matrix.single u v (1 : ℂ) := by
    intro a u v
    ext u' v'
    have hAlphaNe : ((alpha a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hAlphaPos a; omega)
    dsimp [toBlock]
    have hProd : (E a u')ᴴ * (E a u * (E a v)ᴴ) * E a v' =
        ((E a u')ᴴ * E a u) * ((E a v)ᴴ * E a v') := by simp only [Matrix.mul_assoc]
    rw [hProd]
    by_cases hu : u' = u
    · subst hu
      rw [(hESpec a u').2.2.2.1]
      by_cases hv : v' = v
      · subst hv
        rw [(hESpec a v').2.2.2.1, (hPsProj (rep a)).1,
          selfAdjointProj_trace_eq_rank (hPsProj (rep a))]
        change ((alpha a : ℂ)⁻¹) * (alpha a : ℂ) = Matrix.single u' v' (1 : ℂ) u' v'
        rw [inv_mul_cancel₀ hAlphaNe, Matrix.single_apply_same]
      · rw [hEOrth (Ne.symm hv), mul_zero, Matrix.trace_zero, mul_zero]
        simp [Matrix.single, Ne.symm hv]
    · rw [hEOrth hu, zero_mul, Matrix.trace_zero, mul_zero]
      simp [Matrix.single, Ne.symm hu]
  have hBetaLt : ∀ a : Fin q, beta a < m := by
    intro a
    let resA : 𝒜 →ₗ[ℂ] Matrix (Fin (beta a)) (Fin (beta a)) ℂ :=
      (toBlock a).comp 𝒜.val.toLinearMap
    have hSurj : Function.Surjective resA := by
      intro M
      let X : Matrix (Fin m) (Fin m) ℂ :=
        ∑ u : Fin (beta a), ∑ v : Fin (beta a), M u v • (E a u * (E a v)ᴴ)
      have hXmem : X ∈ 𝒜 :=
        Subalgebra.sum_mem 𝒜 fun u _ => Subalgebra.sum_mem 𝒜 fun v _ =>
          Subalgebra.smul_mem 𝒜 (𝒜.mul_mem (hESpec a u).1 (hStar𝒜 (hESpec a v).1)) (M u v)
      refine ⟨⟨X, hXmem⟩, ?_⟩
      change toBlock a X = M
      dsimp [X]
      simp only [map_sum, map_smul, hUnitBlock]
      ext u v
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hv'; simp [hv']
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ v))
      · intro u' _ hu'; refine Finset.sum_eq_zero fun v' _ => by simp [hu']
      · intro hAbs; exact False.elim (hAbs (Finset.mem_univ u))
    have hDimLe : Module.finrank ℂ (Matrix (Fin (beta a)) (Fin (beta a)) ℂ) ≤
        Module.finrank ℂ 𝒜 := LinearMap.finrank_le_finrank_of_surjective hSurj
    let subA : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ) := Subalgebra.toSubmodule 𝒜
    have hSubNeTop : subA ≠ ⊤ := by
      intro hTop
      apply hProper
      ext x
      have hx : x ∈ subA := hTop ▸ Submodule.mem_top
      exact ⟨fun _ => Algebra.mem_top, fun _ => hx⟩
    have hAlgLt : Module.finrank ℂ subA < Module.finrank ℂ (Matrix (Fin m) (Fin m) ℂ) :=
      Submodule.finrank_lt hSubNeTop
    have hDimEq : Module.finrank ℂ 𝒜 = Module.finrank ℂ subA := rfl
    rw [← hDimEq] at hAlgLt
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hDimLe hAlgLt
    have hSqLt : beta a * beta a < m * m := lt_of_le_of_lt hDimLe hAlgLt
    nlinarith
  -- Rank-`1` orthonormal outer-product extraction when `m < 2 * beta a`
  have hOuterHalf : ∀ a : Fin q, m < 2 * beta a →
      ∃ e : Fin (beta a) → (Fin m → ℂ),
        (∀ u v : Fin (beta a), vecInner (e u) (e v) = if u = v then 1 else 0) ∧
        (∀ u v : Fin (beta a), outerMat (e u) (e v) ∈ 𝒜) := by
    intro a hHalf
    have hTermLe : alpha a * beta a ≤ m := by
      rw [← hSumAlphaBeta]
      exact Finset.single_le_sum (f := fun b : Fin q => alpha b * beta b)
        (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
    have hAlpha1 : alpha a = 1 := by
      have h1 := hAlphaPos a
      have h2 := hBetaPos a
      nlinarith
    obtain ⟨eBase, heBaseMem, heBaseOrth, heBaseSpan⟩ :=
      exists_orthonormal_family_of_submodule 1 (LinearMap.range (Ps (rep a)).mulVecLin) hAlpha1
    let w₀ : Fin m → ℂ := eBase ⟨0, by decide⟩
    have hP0eq : Ps (rep a) = outerMat w₀ w₀ := by
      simpa [w₀] using selfAdjointProj_eq_orthonormal_outer_sum (hPsProj (rep a)) heBaseMem heBaseSpan
    have hw₀Unit : vecInner w₀ w₀ = 1 := by simpa [w₀] using heBaseOrth ⟨0, by decide⟩ ⟨0, by decide⟩
    have hw₀Fix : (Ps (rep a)).mulVec w₀ = w₀ :=
      selfAdjointProj_mulVec_of_mem_range (hPsProj (rep a)) (heBaseMem ⟨0, by decide⟩)
    let e : Fin (beta a) → (Fin m → ℂ) := fun u => (E a u).mulVec w₀
    refine ⟨e, ?_, ?_⟩
    · intro u v
      dsimp [e]
      rw [vecInner_mulVec_left, Matrix.mulVec_mulVec]
      by_cases huv : u = v
      · subst huv
        rw [(hESpec a u).2.2.2.1, hw₀Fix, hw₀Unit]; simp
      · rw [hEOrth huv, Matrix.zero_mulVec]
        simp [vecInner, huv]
    · intro u v
      have hEqOuter : outerMat (e u) (e v) = E a u * (E a v)ᴴ := by
        dsimp [e]
        rw [← mul_outerMat_mul_conjTranspose, ← hP0eq, (hESpec a u).2.2.1]
      rw [hEqOuter]
      exact 𝒜.mul_mem (hESpec a u).1 (hStar𝒜 (hESpec a v).1)
  exact ⟨{
    numBlocks := q
    numBlocks_pos := hqPos
    alpha := alpha
    beta := beta
    alpha_pos := hAlphaPos
    beta_pos := hBetaPos
    beta_lt := hBetaLt
    sum_alpha_mul_beta := hSumAlphaBeta
    toBlock := toBlock
    toBlock_one := hToBlockOne
    toBlock_mul := fun a {X Y} hX hY => hToBlockMul a hX hY
    toBlock_conjTranspose := hToBlockConj
    inj_on_alg := fun {X Y} hX hY h => hInjOnAlg hX hY h
    orthonormal_outer_of_gt_half := hOuterHalf
  }⟩

/-! ## Subspace `*-`Sequences and Direct-Product Subadditivity -/

section AbstractStarSeq

/-- Iterated product power `W^{[k]}` of a subspace `W : Submodule ℂ A` in a unital `ℂ`-algebra:
`W^{[0]} = ℂ · 1` and `W^{[k + 1]} = span ℂ { x * y | x ∈ W^{[k]}, y ∈ W }`. -/
def subspacePow {A : Type*} [Ring A] [Algebra ℂ A] (W : Submodule ℂ A) : ℕ → Submodule ℂ A
  | 0 => Submodule.span ℂ {(1 : A)}
  | k + 1 => Submodule.span ℂ {z : A | ∃ x ∈ subspacePow W k, ∃ y ∈ W, z = x * y}

lemma one_mem_subspacePow {A : Type*} [Ring A] [Algebra ℂ A] {W : Submodule ℂ A}
    (_h1 : (1 : A) ∈ W) : ∀ k : ℕ, (1 : A) ∈ subspacePow W k
  | 0 => Submodule.subset_span rfl
  | k + 1 => Submodule.subset_span ⟨1, one_mem_subspacePow _h1 k, 1, _h1, (mul_one 1).symm⟩

lemma subspacePow_one_eq {A : Type*} [Ring A] [Algebra ℂ A] {W : Submodule ℂ A}
    (_ : (1 : A) ∈ W) : subspacePow W 1 = W := by
  apply le_antisymm
  · rw [subspacePow, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [subspacePow, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    simpa [Algebra.smul_def, mul_assoc] using W.smul_mem c hy
  · intro w hw
    exact Submodule.subset_span ⟨1, Submodule.subset_span rfl, w, hw, (one_mul w).symm⟩

lemma subspacePow_succ_ge {A : Type*} [Ring A] [Algebra ℂ A] {W : Submodule ℂ A}
    (h1 : (1 : A) ∈ W) (k : ℕ) : subspacePow W k ≤ subspacePow W (k + 1) := by
  intro x hx
  exact Submodule.subset_span ⟨x, hx, 1, h1, (mul_one x).symm⟩

lemma subspacePow_mono_step {A : Type*} [Ring A] [Algebra ℂ A] {W : Submodule ℂ A}
    (h1 : (1 : A) ∈ W) {a b : ℕ} (hab : a ≤ b) : subspacePow W a ≤ subspacePow W b := by
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih => exact le_trans ih (subspacePow_succ_ge h1 b)

lemma mul_mem_subspacePow {A : Type*} [Ring A] [Algebra ℂ A] (W : Submodule ℂ A) :
    ∀ (b : ℕ) {a : ℕ} {x y : A},
      x ∈ subspacePow W a → y ∈ subspacePow W b → x * y ∈ subspacePow W (a + b)
  | 0, a, x, y, hx, hy => by
      rw [Nat.add_zero]
      rw [subspacePow, Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      have hcy : x * (c • (1 : A)) = c • x := by
        rw [mul_smul_comm, mul_one]
      rw [hcy]
      exact (subspacePow W a).smul_mem c hx
  | b + 1, a, x, y, hx, hy => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro z ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        have hxy₁ : x * y₁ ∈ subspacePow W (a + b) := mul_mem_subspacePow W b hx hy₁
        have hAdd : a + (b + 1) = (a + b) + 1 := by omega
        rw [hAdd, ← mul_assoc]
        exact Submodule.subset_span ⟨x * y₁, hxy₁, y₂, hy₂, rfl⟩
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu

lemma star_mem_subspacePow {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {W : Submodule ℂ A} (hStar : ∀ w ∈ W, star w ∈ W) :
    ∀ (k : ℕ) {x : A}, x ∈ subspacePow W k → star x ∈ subspacePow W k
  | 0, x, hx => by
      rw [subspacePow, Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      exact ⟨star c, by rw [star_smul, star_one]⟩
  | k + 1, x, hx => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro z ⟨u, hu, v, hv, rfl⟩
        rw [star_mul]
        have hv1 : star v ∈ subspacePow W 1 :=
          Submodule.subset_span ⟨1, Submodule.subset_span rfl, star v, hStar v hv, (one_mul _).symm⟩
        have huK : star u ∈ subspacePow W k := star_mem_subspacePow hStar k hu
        have hProd := mul_mem_subspacePow W k hv1 huK
        have hEq : 1 + k = k + 1 := Nat.add_comm 1 k
        exact hEq ▸ hProd
      · simp
      · intro u v _ _ hu hv; rw [star_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [star_smul]; exact Submodule.smul_mem _ (star c) hu

lemma subspacePow_le_adjoin {A : Type*} [Ring A] [Algebra ℂ A] (W : Submodule ℂ A) :
    ∀ k : ℕ, subspacePow W k ≤ Subalgebra.toSubmodule (Algebra.adjoin ℂ (W : Set A))
  | 0 => by
      rw [subspacePow, Submodule.span_le]
      rintro x rfl
      exact (Algebra.adjoin ℂ (W : Set A)).one_mem
  | k + 1 => by
      rw [subspacePow, Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact (Algebra.adjoin ℂ (W : Set A)).mul_mem
        (subspacePow_le_adjoin W k hx) (Algebra.subset_adjoin hy)

lemma subspacePow_eq_of_stabilize {A : Type*} [Ring A] [Algebra ℂ A] {W : Submodule ℂ A}
    (h1 : (1 : A) ∈ W) {t : ℕ} (hStab : subspacePow W t = subspacePow W (t + 1)) :
    subspacePow W t = Subalgebra.toSubmodule (Algebra.adjoin ℂ (W : Set A)) := by
  have hAll : ∀ d : ℕ, subspacePow W (t + d) = subspacePow W t := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        change subspacePow W ((t + d) + 1) = subspacePow W t
        rw [subspacePow, ih, ← subspacePow, ← hStab]
  apply le_antisymm (subspacePow_le_adjoin W t)
  let S : Subalgebra ℂ A :=
    { carrier := subspacePow W t
      add_mem' := (subspacePow W t).add_mem
      zero_mem' := (subspacePow W t).zero_mem
      one_mem' := one_mem_subspacePow h1 t
      mul_mem' := fun {x y} hx hy => by
        have hxy := mul_mem_subspacePow W t hx hy
        have hEq : t + t = t + t := rfl
        rw [hAll t] at hxy
        exact hxy
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (subspacePow W t).smul_mem c (one_mem_subspacePow h1 t) }
  have hAdjoinLe : Algebra.adjoin ℂ (W : Set A) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro w hw
    have hw1 : w ∈ subspacePow W 1 :=
      Submodule.subset_span ⟨1, Submodule.subset_span rfl, w, hw, (one_mul w).symm⟩
    have hLe : subspacePow W 1 ≤ subspacePow W (t + 1) :=
      subspacePow_mono_step h1 (by omega : 1 ≤ t + 1)
    have hMem : w ∈ subspacePow W t := hStab.symm ▸ hLe hw1
    exact hMem
  intro x hx
  exact hAdjoinLe hx

lemma subspacePow_finrank_eq_adjoin {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Submodule ℂ A} (h1 : (1 : A) ∈ W) :
    subspacePow W (Module.finrank ℂ A) =
      Subalgebra.toSubmodule (Algebra.adjoin ℂ (W : Set A)) := by
  let D := Module.finrank ℂ A
  by_cases hExists : ∃ t < D, subspacePow W t = subspacePow W (t + 1)
  · rcases hExists with ⟨t, ht, hStab⟩
    have hEq := subspacePow_eq_of_stabilize h1 hStab
    exact le_antisymm (subspacePow_le_adjoin W D)
      (le_trans (le_of_eq hEq.symm) (subspacePow_mono_step h1 (Nat.le_of_lt ht)))
  · push Not at hExists
    have hGrow : ∀ t ≤ D, t ≤ Module.finrank ℂ (subspacePow W t) := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
          intro htD
          have hStrict : subspacePow W t < subspacePow W (t + 1) :=
            lt_of_le_of_ne (subspacePow_succ_ge h1 t) (hExists t (by omega))
          have hLtDim : Module.finrank ℂ (subspacePow W t) <
              Module.finrank ℂ (subspacePow W (t + 1)) := Submodule.finrank_lt_finrank_of_lt hStrict
          have hPrev := ih (by omega)
          omega
    have hMax : Module.finrank ℂ (subspacePow W D) ≤ D := Submodule.finrank_le _
    have hMin : D ≤ Module.finrank ℂ (subspacePow W D) := hGrow D le_rfl
    have hTop : subspacePow W D = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm hMax hMin)
    exact le_antisymm (subspacePow_le_adjoin W D) (by rw [hTop]; exact le_top)

/-- A strictly ascending `*-`subspace squaring sequence of length `ℓ` in a unital `ℂ`-`*-`algebra:
`V 0 = ℂ · 1`, each `V i` is `star`-closed, `V j < V (j + 1)`, and `V j · V j ≤ V (j + 1)`. -/
structure IsStarSubspaceSeq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {ℓ : ℕ} (V : Fin (ℓ + 1) → Submodule ℂ A) : Prop where
  zero_eq : V 0 = Submodule.span ℂ {(1 : A)}
  star_closed : ∀ (i : Fin (ℓ + 1)) {x : A}, x ∈ V i → star x ∈ V i
  strict_mono : ∀ (j : ℕ) (hj : j < ℓ), V ⟨j, by omega⟩ < V ⟨j + 1, by omega⟩
  mul_step : ∀ (j : ℕ) (hj : j < ℓ) {x y : A},
    x ∈ V ⟨j, by omega⟩ → y ∈ V ⟨j, by omega⟩ → x * y ∈ V ⟨j + 1, by omega⟩

lemma IsStarSubspaceSeq.mono {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A} (hV : IsStarSubspaceSeq V)
    {a b : ℕ} (ha : a ≤ ℓ) (hb : b ≤ ℓ) (hab : a ≤ b) :
    V ⟨a, by omega⟩ ≤ V ⟨b, by omega⟩ := by
  induction hab with
  | refl => exact le_rfl
  | @step c hca ih =>
      exact le_trans (ih (by omega)) (le_of_lt (hV.strict_mono c (by omega)))

lemma IsStarSubspaceSeq.one_mem {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A} (hV : IsStarSubspaceSeq V)
    (i : Fin (ℓ + 1)) : (1 : A) ∈ V i := by
  have h0 : (1 : A) ∈ V 0 := by rw [hV.zero_eq]; exact Submodule.subset_span rfl
  have hLe : V ⟨0, by omega⟩ ≤ V ⟨i.val, by omega⟩ := hV.mono (by omega) (by omega) (Nat.zero_le _)
  exact hLe h0

lemma IsStarSubspaceSeq.pow_two_le {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A} (hV : IsStarSubspaceSeq V)
    (s : ℕ) : ∀ (r : ℕ) (hsr : s + r ≤ ℓ),
      subspacePow (V ⟨s, by omega⟩) (2 ^ r) ≤ V ⟨s + r, by omega⟩
  | 0, hsr => by
      have hEq : V ⟨s + 0, by omega⟩ = V ⟨s, by omega⟩ := congrArg V (Fin.ext (Nat.add_zero s))
      rw [pow_zero, hEq, subspacePow_one_eq (hV.one_mem ⟨s, by omega⟩)]
  | r + 1, hsr => by
      have ih := hV.pow_two_le s r (by omega)
      let Ws : Submodule ℂ A := V ⟨s, by omega⟩
      have hSplit : ∀ (b a : ℕ),
          subspacePow Ws (a + b) ≤
            Submodule.span ℂ {w : A | ∃ x ∈ subspacePow Ws a,
              ∃ y ∈ subspacePow Ws b, w = x * y} := by
        intro b
        induction b with
        | zero =>
            intro a w hw
            rw [Nat.add_zero] at hw
            exact Submodule.subset_span ⟨w, hw, 1, Submodule.subset_span rfl, (mul_one w).symm⟩
        | succ b ihB =>
            intro a
            have hEqAdd : a + (b + 1) = (a + b) + 1 := by omega
            rw [hEqAdd, subspacePow, Submodule.span_le]
            rintro w ⟨u, hu, y, hy, rfl⟩
            have huSpan := ihB a hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ huSpan
            · rintro _ ⟨x, hx, y₁, hy₁, rfl⟩
              rw [mul_assoc]
              exact Submodule.subset_span
                ⟨x, hx, y₁ * y, Submodule.subset_span ⟨y₁, hy₁, y, hy, rfl⟩, rfl⟩
            · simp
            · intro p q _ _ hp hq; rw [add_mul]; exact Submodule.add_mem _ hp hq
            · intro c p _ hp; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
      intro z hz
      have hTwo : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
      change z ∈ subspacePow Ws (2 ^ (r + 1)) at hz
      rw [hTwo] at hz
      have hzSpan := hSplit (2 ^ r) (2 ^ r) hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hzSpan
      · rintro w ⟨x, hx, y, hy, rfl⟩
        exact hV.mul_step (s + r) (by omega) (ih hx) (ih hy)
      · exact (V ⟨s + (r + 1), by omega⟩).zero_mem
      · intro p q _ _ hp hq; exact Submodule.add_mem _ hp hq
      · intro c p _ hp; exact Submodule.smul_mem _ c hp

lemma IsStarSubspaceSeq.length_le_finrank {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A}
    (hV : IsStarSubspaceSeq V) : ℓ ≤ Module.finrank ℂ A := by
  have hDim : ∀ (j : ℕ) (hj : j ≤ ℓ), j ≤ Module.finrank ℂ (V ⟨j, by omega⟩) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
        intro hj
        have hLt := Submodule.finrank_lt_finrank_of_lt (hV.strict_mono j (by omega))
        have hPrev := ih (by omega)
        omega
  exact le_trans (hDim ℓ le_rfl) (Submodule.finrank_le _)

/-- Existence of a `*-`subspace squaring sequence of length `ℓ` in `A`. -/
def HasStarSeq (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] (ℓ : ℕ) : Prop :=
  ∃ V : Fin (ℓ + 1) → Submodule ℂ A, IsStarSubspaceSeq V

lemma hasStarSeq_zero (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    HasStarSeq A 0 := by
  refine ⟨fun _ => Submodule.span ℂ {(1 : A)}, ?_⟩
  refine ⟨rfl, ?_, fun j hj => by omega, fun j hj => by omega⟩
  intro _ x hx
  rw [Submodule.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, rfl⟩
  exact ⟨star c, by rw [star_smul, star_one]⟩

/-- Maximum length `Λ(A)` of a `*-`subspace squaring sequence in a finite-dimensional `ℂ`-`*-`algebra. -/
noncomputable def starLambda (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] : ℕ := by
  classical
  exact ((Finset.range (Module.finrank ℂ A + 1)).filter (fun ℓ => HasStarSeq A ℓ)).sup id

lemma length_le_starLambda {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A}
    (hV : IsStarSubspaceSeq V) : ℓ ≤ starLambda A := by
  classical
  unfold starLambda
  have hBound : ℓ < Module.finrank ℂ A + 1 := Nat.lt_succ_of_le hV.length_le_finrank
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hBound, ⟨V, hV⟩⟩)

lemma exists_max_starSeq (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] : HasStarSeq A (starLambda A) := by
  classical
  let S := (Finset.range (Module.finrank ℂ A + 1)).filter (fun ℓ => HasStarSeq A ℓ)
  have hNonempty : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hasStarSeq_zero A⟩⟩
  obtain ⟨m, hmMem, hmMax⟩ := S.exists_max_image id hNonempty
  have hSupEq : S.sup id = m :=
    le_antisymm (Finset.sup_le fun x hx => hmMax x hx) (Finset.le_sup (f := id) hmMem)
  change HasStarSeq A (S.sup id)
  rw [hSupEq]
  exact (Finset.mem_filter.mp hmMem).2

/-- Any monotone `*-`squaring chain `W 0 ≤ W 1 ≤ ... ≤ W ℓ` starting at `ℂ · 1` can make at most
`starLambda A` strict jumps `W j < W (j + 1)` (proved by extracting the subsequence of jump indices). -/
lemma monotone_star_chain_strict_steps_le {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {ℓ : ℕ} (W : Fin (ℓ + 1) → Submodule ℂ A)
    (hW0 : W 0 = Submodule.span ℂ {(1 : A)})
    (hStar : ∀ (i : Fin (ℓ + 1)) {x : A}, x ∈ W i → star x ∈ W i)
    (hMono : ∀ (j : ℕ) (hj : j < ℓ), W ⟨j, by omega⟩ ≤ W ⟨j + 1, by omega⟩)
    (hMul : ∀ (j : ℕ) (hj : j < ℓ) {x y : A},
      x ∈ W ⟨j, by omega⟩ → y ∈ W ⟨j, by omega⟩ → x * y ∈ W ⟨j + 1, by omega⟩)
    (S : Finset (Fin ℓ)) (hStrict : ∀ j ∈ S, W j.castSucc < W j.succ) :
    S.card ≤ starLambda A := by
  let emb := S.orderEmbOfFin rfl
  let z := S.card
  let Vseq : Fin (z + 1) → Submodule ℂ A := fun i =>
    if hi : i.val = 0 then W 0
    else W (emb ⟨i.val - 1, by omega⟩).succ
  have hMonoAll : ∀ {a b : ℕ} (ha : a ≤ ℓ) (hb : b ≤ ℓ), a ≤ b →
      W ⟨a, by omega⟩ ≤ W ⟨b, by omega⟩ := by
    intro a b ha hb hab
    induction hab with
    | refl => exact le_rfl
    | @step c _ ihM => exact le_trans (ihM (by omega)) (hMono c (by omega))
  have hIsSeq : IsStarSubspaceSeq Vseq := by
    refine ⟨by simp [Vseq, hW0], ?_, ?_, ?_⟩
    · intro i x hx
      dsimp [Vseq] at hx ⊢
      split_ifs at hx ⊢ with hi
      · exact hStar 0 hx
      · exact hStar _ hx
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have hL : Vseq ⟨0, by omega⟩ = W ⟨0, by omega⟩ := by simp [Vseq]
        have hR : Vseq ⟨1, by omega⟩ = W (emb ⟨0, hj⟩).succ := by simp [Vseq]
        rw [hL, hR]
        exact lt_of_le_of_lt
          (hMonoAll (Nat.zero_le _) (Nat.le_of_lt (emb ⟨0, hj⟩).isLt) (Nat.zero_le _))
          (hStrict (emb ⟨0, hj⟩) (S.orderEmbOfFin_mem rfl _))
      · have hL : Vseq ⟨j, by omega⟩ = W (emb ⟨j - 1, by omega⟩).succ := by simp [Vseq, hj0]
        have hR : Vseq ⟨j + 1, by omega⟩ = W (emb ⟨j, hj⟩).succ := by simp [Vseq]
        rw [hL, hR]
        have hOrdLt : (emb ⟨j - 1, by omega⟩).val < (emb ⟨j, hj⟩).val :=
          emb.strictMono (by show (⟨j - 1, _⟩ : Fin z) < ⟨j, hj⟩; simp [Fin.lt_def]; omega)
        exact lt_of_le_of_lt
          (hMonoAll (emb ⟨j - 1, by omega⟩).isLt (Nat.le_of_lt (emb ⟨j, hj⟩).isLt) (by omega))
          (hStrict (emb ⟨j, hj⟩) (S.orderEmbOfFin_mem rfl _))
    · intro j hj x y hx hy
      by_cases hj0 : j = 0
      · subst hj0
        have hL : Vseq ⟨0, by omega⟩ = W ⟨0, by omega⟩ := by simp [Vseq]
        have hR : Vseq ⟨1, by omega⟩ = W (emb ⟨0, hj⟩).succ := by simp [Vseq]
        rw [hL] at hx hy; rw [hR]
        have hLe := hMonoAll (Nat.zero_le _) (Nat.le_of_lt (emb ⟨0, hj⟩).isLt) (Nat.zero_le _)
        exact hMul (emb ⟨0, hj⟩).val (emb ⟨0, hj⟩).isLt (hLe hx) (hLe hy)
      · have hL : Vseq ⟨j, by omega⟩ = W (emb ⟨j - 1, by omega⟩).succ := by simp [Vseq, hj0]
        have hR : Vseq ⟨j + 1, by omega⟩ = W (emb ⟨j, hj⟩).succ := by simp [Vseq]
        rw [hL] at hx hy; rw [hR]
        have hOrdLt : (emb ⟨j - 1, by omega⟩).val < (emb ⟨j, hj⟩).val :=
          emb.strictMono (by show (⟨j - 1, _⟩ : Fin z) < ⟨j, hj⟩; simp [Fin.lt_def]; omega)
        have hLe := hMonoAll (emb ⟨j - 1, by omega⟩).isLt
          (Nat.le_of_lt (emb ⟨j, hj⟩).isLt) (by omega)
        exact hMul (emb ⟨j, hj⟩).val (emb ⟨j, hj⟩).isLt (hLe hx) (hLe hy)
  exact length_le_starLambda hIsSeq

/-- Direct-product subadditivity (`Lemma 5.7` of Simon Döring & Daniel Neuen, `arXiv:2609.17364`):
`Λ(A × B) ≤ Λ(A) + Λ(B) + 1`. -/
theorem starLambda_prod_le (A B : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ B] :
    starLambda (A × B) ≤ starLambda A + starLambda B + 1 := by
  classical
  obtain ⟨V, hV⟩ := exists_max_starSeq (A × B)
  let ℓ := starLambda (A × B)
  let πA : A × B →ₗ[ℂ] A := LinearMap.fst ℂ A B
  let ιB : B →ₗ[ℂ] A × B := LinearMap.inr ℂ A B
  let P : Fin (ℓ + 1) → Submodule ℂ A := fun i => Submodule.map πA (V i)
  let N : Fin (ℓ + 1) → Submodule ℂ B := fun i => Submodule.comap ιB (V i)
  let U₁ : Submodule ℂ B := Submodule.span ℂ {(1 : B)}
  let T : Fin (ℓ + 1) → Submodule ℂ B := fun i => U₁ ⊔ N i
  have hP0 : P 0 = Submodule.span ℂ {(1 : A)} := by
    dsimp [P]; rw [hV.zero_eq, Submodule.map_span]; simp [πA]
  have hPstar : ∀ (i : Fin (ℓ + 1)) {x : A}, x ∈ P i → star x ∈ P i := by
    rintro i _ ⟨ab, hab, rfl⟩
    exact ⟨star ab, hV.star_closed i hab, rfl⟩
  have hPmono : ∀ (j : ℕ) (hj : j < ℓ), P ⟨j, by omega⟩ ≤ P ⟨j + 1, by omega⟩ :=
    fun j hj => Submodule.map_mono (le_of_lt (hV.strict_mono j hj))
  have hPmul : ∀ (j : ℕ) (hj : j < ℓ) {x y : A},
      x ∈ P ⟨j, by omega⟩ → y ∈ P ⟨j, by omega⟩ → x * y ∈ P ⟨j + 1, by omega⟩ := by
    rintro j hj _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, hV.mul_step j hj hp hq, rfl⟩
  have hN0_le : N 0 ≤ U₁ := by
    intro b hb
    change ((0 : A), b) ∈ V 0 at hb
    rw [hV.zero_eq, Submodule.mem_span_singleton] at hb
    rcases hb with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Prod.snd hc⟩
  have hT0 : T 0 = U₁ := sup_eq_left.mpr hN0_le
  have hNmono : ∀ (j : ℕ) (hj : j < ℓ), N ⟨j, by omega⟩ ≤ N ⟨j + 1, by omega⟩ :=
    fun j hj => Submodule.comap_mono (le_of_lt (hV.strict_mono j hj))
  have hTmono : ∀ (j : ℕ) (hj : j < ℓ), T ⟨j, by omega⟩ ≤ T ⟨j + 1, by omega⟩ :=
    fun j hj => sup_le_sup_left (hNmono j hj) U₁
  have hTstar : ∀ (i : Fin (ℓ + 1)) {y : B}, y ∈ T i → star y ∈ T i := by
    intro i y hy
    rw [Submodule.mem_sup] at hy ⊢
    rcases hy with ⟨u, hu, n, hn, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    refine ⟨star c • (1 : B), Submodule.mem_span_singleton.mpr ⟨star c, rfl⟩, star n, ?_, ?_⟩
    · change ((0 : A), n) ∈ V i at hn
      change ((0 : A), star n) ∈ V i
      have hStarProd : star ((0 : A), n) = ((0 : A), star n) := Prod.ext (star_zero A) rfl
      rw [← hStarProd]
      exact hV.star_closed i hn
    · rw [star_add, star_smul, star_one]
  have hTmul : ∀ (j : ℕ) (hj : j < ℓ) {x y : B},
      x ∈ T ⟨j, by omega⟩ → y ∈ T ⟨j, by omega⟩ → x * y ∈ T ⟨j + 1, by omega⟩ := by
    intro j hj x y hx hy
    rw [Submodule.mem_sup] at hx hy ⊢
    rcases hx with ⟨u₁, hu₁, n₁, hn₁, rfl⟩
    rcases hy with ⟨u₂, hu₂, n₂, hn₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hu₁ hu₂
    rcases hu₁ with ⟨c₁, rfl⟩
    rcases hu₂ with ⟨c₂, rfl⟩
    have hn₁' : n₁ ∈ N ⟨j + 1, by omega⟩ := hNmono j hj hn₁
    have hn₂' : n₂ ∈ N ⟨j + 1, by omega⟩ := hNmono j hj hn₂
    have hn₁₂ : n₁ * n₂ ∈ N ⟨j + 1, by omega⟩ := by
      change ((0 : A), n₁) ∈ V ⟨j, by omega⟩ at hn₁
      change ((0 : A), n₂) ∈ V ⟨j, by omega⟩ at hn₂
      change ((0 : A), n₁ * n₂) ∈ V ⟨j + 1, by omega⟩
      simpa using hV.mul_step j hj hn₁ hn₂
    refine ⟨(c₁ * c₂) • (1 : B), Submodule.mem_span_singleton.mpr ⟨c₁ * c₂, rfl⟩,
      c₁ • n₂ + c₂ • n₁ + n₁ * n₂,
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ c₁ hn₂')
        (Submodule.smul_mem _ c₂ hn₁')) hn₁₂, ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul]
    rw [mul_comm c₂ c₁]
    abel
  -- Rank-nullity on `πA` restricted to `V i`: `finrank (V i) = finrank (P i) + finrank (N i)`
  have hDimSplit : ∀ i : Fin (ℓ + 1),
      Module.finrank ℂ (V i) = Module.finrank ℂ (P i) + Module.finrank ℂ (N i) := by
    intro i
    let f : V i →ₗ[ℂ] A := πA.comp (V i).subtype
    have hRN := LinearMap.finrank_range_add_finrank_ker f
    have hRange : LinearMap.range f = P i := by
      ext a
      simp [f, P]
    let gKer : LinearMap.ker f →ₗ[ℂ] N i :=
      { toFun := fun z => ⟨(z.1 : A × B).2, by
          change ((0 : A), (z.1 : A × B).2) ∈ V i
          have hf : (z.1 : A × B).1 = 0 := z.2
          have hPair : ((0 : A), (z.1 : A × B).2) = (z.1 : A × B) :=
            Prod.ext hf.symm rfl
          rw [hPair]; exact z.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eKer : LinearMap.ker f ≃ₗ[ℂ] N i :=
      LinearEquiv.ofBijective gKer
        ⟨fun z₁ z₂ hEq => by
            have h2 : (z₁.1 : A × B).2 = (z₂.1 : A × B).2 := congrArg Subtype.val hEq
            have h1 : (z₁.1 : A × B).1 = (z₂.1 : A × B).1 := z₁.2.trans z₂.2.symm
            exact Subtype.ext (Subtype.ext (Prod.ext h1 h2)),
          fun y => ⟨⟨⟨(0, y.1), y.2⟩, rfl⟩, rfl⟩⟩
    rw [hRange, LinearEquiv.finrank_eq eKer] at hRN
    exact hRN.symm
  -- Partition `Finset.univ : Finset (Fin ℓ)` into `S_P`, `S_T`, and `S_extra` (where `N` jumps with `T` fixed)
  let S_P : Finset (Fin ℓ) := Finset.univ.filter (fun j : Fin ℓ => P j.castSucc < P j.succ)
  let S_T : Finset (Fin ℓ) := Finset.univ.filter (fun j : Fin ℓ => T j.castSucc < T j.succ)
  let S_E : Finset (Fin ℓ) :=
    Finset.univ.filter (fun j : Fin ℓ => N j.castSucc < N j.succ ∧ T j.castSucc = T j.succ)
  have hCover : (Finset.univ : Finset (Fin ℓ)) ⊆ S_P ∪ (S_T ∪ S_E) := by
    intro j _
    have hVlt : Module.finrank ℂ (V j.castSucc) < Module.finrank ℂ (V j.succ) :=
      Submodule.finrank_lt_finrank_of_lt (hV.strict_mono j.val j.isLt)
    rw [hDimSplit j.castSucc, hDimSplit j.succ] at hVlt
    have hP_le : Module.finrank ℂ (P j.castSucc) ≤ Module.finrank ℂ (P j.succ) :=
      Submodule.finrank_mono (hPmono j.val j.isLt)
    have hN_le : Module.finrank ℂ (N j.castSucc) ≤ Module.finrank ℂ (N j.succ) :=
      Submodule.finrank_mono (hNmono j.val j.isLt)
    by_cases hPlt : Module.finrank ℂ (P j.castSucc) < Module.finrank ℂ (P j.succ)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
      exact lt_of_le_of_ne (hPmono j.val j.isLt)
        (fun hEq => by rw [hEq] at hPlt; exact Nat.lt_irrefl _ hPlt)
    · have hNlt_dim : Module.finrank ℂ (N j.castSucc) < Module.finrank ℂ (N j.succ) := by omega
      have hNlt : N j.castSucc < N j.succ :=
        lt_of_le_of_ne (hNmono j.val j.isLt)
          (fun hEq => by rw [hEq] at hNlt_dim; exact Nat.lt_irrefl _ hNlt_dim)
      refine Finset.mem_union_right _ ?_
      by_cases hTeq : T j.castSucc = T j.succ
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hNlt, hTeq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          lt_of_le_of_ne (hTmono j.val j.isLt) hTeq⟩)
  -- At most one index in `S_E` (where `(1 : B)` first enters `N`)
  have hSE_le_one : S_E.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨hNlt₁, hTeq₁⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨hNlt₂, hTeq₂⟩
    have hOneIn : ∀ j : Fin ℓ, N j.castSucc < N j.succ → T j.castSucc = T j.succ →
        (1 : B) ∉ N j.castSucc ∧ (1 : B) ∈ N j.succ := by
      intro j hNlt hTeq
      have hNotIn : (1 : B) ∉ N j.castSucc := by
        intro h1Mem
        have hUle : U₁ ≤ N j.castSucc := by
          rw [Submodule.span_singleton_le_iff_mem]; exact h1Mem
        have hT1 : T j.castSucc = N j.castSucc := sup_eq_right.mpr hUle
        have hT2 : T j.succ = N j.succ :=
          sup_eq_right.mpr (le_trans hUle (le_of_lt hNlt))
        rw [hT1, hT2] at hTeq
        exact (ne_of_lt hNlt) hTeq
      have hIn : (1 : B) ∈ N j.succ := by
        by_contra h1Not
        rcases IsConcreteLE.exists_of_lt hNlt with ⟨y, hySucc, hyNot⟩
        have hyT : y ∈ T j.castSucc := by
          rw [hTeq]; exact (le_sup_right : N j.succ ≤ U₁ ⊔ N j.succ) hySucc
        rw [Submodule.mem_sup] at hyT
        rcases hyT with ⟨u, hu, n, hn, hEqY⟩
        rw [Submodule.mem_span_singleton] at hu
        rcases hu with ⟨c, rfl⟩
        have hcNe : c ≠ 0 := by
          intro hc0
          subst hc0
          simp only [zero_smul, zero_add] at hEqY
          exact hyNot (hEqY ▸ hn)
        have hc1Mem : c • (1 : B) ∈ N j.succ := by
          have : c • (1 : B) = y - n := eq_sub_of_add_eq hEqY
          rw [this]
          exact Submodule.sub_mem _ hySucc ((le_of_lt hNlt) hn)
        have h1MemSucc : (1 : B) ∈ N j.succ := by
          simpa [inv_smul_smul₀ hcNe] using (N j.succ).smul_mem c⁻¹ hc1Mem
        exact h1Not h1MemSucc
      exact ⟨hNotIn, hIn⟩
    have h1 := hOneIn j₁ hNlt₁ hTeq₁
    have h2 := hOneIn j₂ hNlt₂ hTeq₂
    have hNmonoAll : ∀ {a b : ℕ} (ha : a ≤ ℓ) (hb : b ≤ ℓ), a ≤ b →
        N ⟨a, by omega⟩ ≤ N ⟨b, by omega⟩ := by
      intro a b ha hb hab
      induction hab with
      | refl => exact le_rfl
      | @step c _ ihN => exact le_trans (ihN (by omega)) (hNmono c (by omega))
    by_contra hNe
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hLt | hGt
    · exact h2.1 (hNmonoAll j₁.isLt (Nat.le_of_lt j₂.isLt) (by omega) h1.2)
    · exact h1.1 (hNmonoAll j₂.isLt (Nat.le_of_lt j₁.isLt) (by omega) h2.2)
  have hSP_le : S_P.card ≤ starLambda A :=
    monotone_star_chain_strict_steps_le P hP0 hPstar hPmono hPmul S_P
      (fun j hj => (Finset.mem_filter.mp hj).2)
  have hST_le : S_T.card ≤ starLambda B :=
    monotone_star_chain_strict_steps_le T hT0 hTstar hTmono hTmul S_T
      (fun j hj => (Finset.mem_filter.mp hj).2)
  calc
    ℓ = (Finset.univ : Finset (Fin ℓ)).card := by simp
    _ ≤ (S_P ∪ (S_T ∪ S_E)).card := Finset.card_le_card hCover
    _ ≤ S_P.card + (S_T ∪ S_E).card := Finset.card_union_le _ _
    _ ≤ S_P.card + (S_T.card + S_E.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ starLambda A + (starLambda B + 1) :=
        Nat.add_le_add hSP_le (Nat.add_le_add hST_le hSE_le_one)
    _ = starLambda A + starLambda B + 1 := by omega



/-- Pushing a `*-`subspace squaring sequence forward along a linear map that preserves `1`, `star`,
and `*` on an ambient submodule `S` (and is injective on `S`) preserves the sequence length. -/
lemma starLambda_le_of_linear_star_inj
    {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    (S : Submodule ℂ A) (f : A →ₗ[ℂ] B)
    (hOne : f 1 = 1)
    (hStar : ∀ x ∈ S, f (star x) = star (f x))
    (hMul : ∀ x ∈ S, ∀ y ∈ S, f (x * y) = f x * f y)
    (hInj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A} (hV : IsStarSubspaceSeq V)
    (hVS : ∀ i : Fin (ℓ + 1), V i ≤ S) :
    ℓ ≤ starLambda B := by
  let W : Fin (ℓ + 1) → Submodule ℂ B := fun i => Submodule.map f (V i)
  have hW : IsStarSubspaceSeq W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [W]
      rw [hV.zero_eq, Submodule.map_span, Set.image_singleton, hOne]
    · intro i y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨star x, hV.star_closed i hx, hStar x (hVS i hx)⟩
    · intro j hj
      refine lt_of_le_of_ne (Submodule.map_mono (le_of_lt (hV.strict_mono j hj))) ?_
      intro hEq
      rcases IsConcreteLE.exists_of_lt (hV.strict_mono j hj) with ⟨x, hx1, hx0⟩
      have hfx : f x ∈ W ⟨j, by omega⟩ := by
        rw [hEq]; exact ⟨x, hx1, rfl⟩
      rcases hfx with ⟨x', hx', hEqF⟩
      have hxx : x' = x := hInj x' (hVS ⟨j, by omega⟩ hx') x (hVS ⟨j + 1, by omega⟩ hx1) hEqF
      exact hx0 (hxx ▸ hx')
    · intro j hj u v hu hv
      rcases hu with ⟨x, hx, rfl⟩
      rcases hv with ⟨y, hy, rfl⟩
      exact ⟨x * y, hV.mul_step j hj hx hy, hMul x (hVS _ hx) y (hVS _ hy)⟩
  exact length_le_starLambda hW

/-- Subadditivity of `starLambda + 1` across non-empty finite direct products of `*-`algebras. -/
theorem starLambda_pi_add_one_le :
    ∀ {q : ℕ} (_hq : 1 ≤ q) (B : Fin q → Type*)
      [∀ a, Ring (B a)] [∀ a, StarRing (B a)] [∀ a, Algebra ℂ (B a)]
      [∀ a, StarModule ℂ (B a)] [∀ a, FiniteDimensional ℂ (B a)],
      starLambda (∀ a : Fin q, B a) + 1 ≤ ∑ a : Fin q, (starLambda (B a) + 1)
  | 0, hq, _, _, _, _, _, _ => by omega
  | 1, _, B, _, _, _, _, _ => by
      obtain ⟨V, hV⟩ := exists_max_starSeq (∀ a : Fin 1, B a)
      let f : (∀ a : Fin 1, B a) →ₗ[ℂ] B 0 :=
        { toFun := fun g => g 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hLe : starLambda (∀ a : Fin 1, B a) ≤ starLambda (B 0) :=
        starLambda_le_of_linear_star_inj ⊤ f rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl)
          (fun x _ y _ hxy => funext fun a => by fin_cases a; exact hxy)
          hV (fun _ _ _ => Submodule.mem_top)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      omega
  | q + 2, _, B, _, _, _, _, _ => by
      obtain ⟨V, hV⟩ := exists_max_starSeq (∀ a : Fin (q + 2), B a)
      let f : (∀ a : Fin (q + 2), B a) →ₗ[ℂ] B 0 × (∀ j : Fin (q + 1), B j.succ) :=
        { toFun := fun g => (g 0, fun j => g j.succ)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hLeProd : starLambda (∀ a : Fin (q + 2), B a) ≤
          starLambda (B 0 × (∀ j : Fin (q + 1), B j.succ)) :=
        starLambda_le_of_linear_star_inj ⊤ f rfl
          (fun _ _ => rfl)
          (fun _ _ _ _ => rfl)
          (fun x _ y _ hxy => by
            funext a
            refine Fin.cases ?_ ?_ a
            · exact congrArg Prod.fst hxy
            · intro j; exact congrFun (congrArg Prod.snd hxy) j)
          hV (fun _ _ _ => Submodule.mem_top)
      have hProd := starLambda_prod_le (B 0) (∀ j : Fin (q + 1), B j.succ)
      have hIH := starLambda_pi_add_one_le (Nat.le_add_left 1 q) (fun j : Fin (q + 1) => B j.succ)
      rw [Fin.sum_univ_succ]
      omega

/-- A `*-`subspace sequence of maximal length `starLambda A` must end at `⊤`. -/
lemma max_starSeq_last_eq_top {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A}
    (hV : IsStarSubspaceSeq V) (hMax : ℓ = starLambda A) :
    V ⟨ℓ, Nat.lt_succ_self ℓ⟩ = ⊤ := by
  by_contra hNeTop
  have hLtTop : V ⟨ℓ, Nat.lt_succ_self ℓ⟩ < ⊤ := lt_top_iff_ne_top.mpr hNeTop
  let V' : Fin (ℓ + 2) → Submodule ℂ A := fun i =>
    if hi : i.val ≤ ℓ then V ⟨i.val, Nat.lt_succ_of_le hi⟩ else ⊤
  have hV'_le : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1 : k ≤ ℓ),
      V' ⟨k, hk⟩ = V ⟨k, Nat.lt_succ_of_le h1⟩ := fun hk h1 => by simp [V', h1]
  have hV'_gt : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1 : ¬ (k ≤ ℓ)),
      V' ⟨k, hk⟩ = ⊤ := fun hk h1 => by simp [V', h1]
  have hV' : IsStarSubspaceSeq V' := by
    refine ⟨by simp [V', hV.zero_eq], ?_, ?_, ?_⟩
    · intro i x hx
      dsimp [V'] at hx ⊢
      split_ifs at hx ⊢ with hi
      · exact hV.star_closed ⟨i.val, Nat.lt_succ_of_le hi⟩ hx
      · exact Submodule.mem_top
    · intro j hj
      by_cases hjL : j < ℓ
      · rw [hV'_le (by omega) (Nat.le_of_lt hjL), hV'_le (Nat.succ_lt_succ hj) hjL]
        exact hV.strict_mono j hjL
      · have hjEq : j = ℓ := by omega
        rw [hV'_le (by omega) (by omega : j ≤ ℓ), hV'_gt (Nat.succ_lt_succ hj) (by omega : ¬ (j + 1 ≤ ℓ))]
        have hFinEq : (⟨j, Nat.lt_succ_of_le (by omega : j ≤ ℓ)⟩ : Fin (ℓ + 1)) =
            ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hjEq
        rw [hFinEq]
        exact hLtTop
    · intro j hj x y hx hy
      by_cases hjL : j < ℓ
      · rw [hV'_le (by omega) (Nat.le_of_lt hjL)] at hx hy
        rw [hV'_le (Nat.succ_lt_succ hj) hjL]
        exact hV.mul_step j hjL hx hy
      · rw [hV'_gt (Nat.succ_lt_succ hj) (by omega : ¬ (j + 1 ≤ ℓ))]
        exact Submodule.mem_top
  have hLen := length_le_starLambda hV'
  omega

/-- Lemma 5.5 of Simon Döring & Daniel Neuen (`arXiv:2609.17364`, handling both `s + r ≤ ℓ` and
`s + r > ℓ`): in a `*-`subspace sequence of maximal length `ℓ = starLambda A`, at any index `s < ℓ`
where `V (s + 1)` escapes the subalgebra generated by `V s`, `V s` is already equal to its generated
subalgebra. -/
lemma max_starSeq_eq_adjoin_at_jump {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [FiniteDimensional ℂ A] {ℓ : ℕ} {V : Fin (ℓ + 1) → Submodule ℂ A}
    (hV : IsStarSubspaceSeq V) (hMax : ℓ = starLambda A)
    {s : ℕ} (hs : s < ℓ)
    (hJump : ¬ (V ⟨s + 1, by omega⟩ ≤
      Subalgebra.toSubmodule (Algebra.adjoin ℂ (V ⟨s, by omega⟩ : Set A)))) :
    V ⟨s, by omega⟩ =
      Subalgebra.toSubmodule (Algebra.adjoin ℂ (V ⟨s, by omega⟩ : Set A)) := by
  classical
  let Ws : Submodule ℂ A := V ⟨s, by omega⟩
  let As : Submodule ℂ A := Subalgebra.toSubmodule (Algebra.adjoin ℂ (Ws : Set A))
  by_contra hNe
  have h1 : (1 : A) ∈ Ws := hV.one_mem ⟨s, by omega⟩
  let P : ℕ → Submodule ℂ A := fun k => subspacePow Ws (2 ^ k)
  have hP0 : P 0 = Ws := subspacePow_one_eq h1
  let D := Module.finrank ℂ A
  have hPD : P D = As :=
    le_antisymm (subspacePow_le_adjoin Ws (2 ^ D))
      (le_trans (le_of_eq (subspacePow_finrank_eq_adjoin h1).symm)
        (subspacePow_mono_step h1 (Nat.le_of_lt Nat.lt_two_pow_self)))
  have hEx : ∃ k : ℕ, P k = As := ⟨D, hPD⟩
  let r : ℕ := Nat.find hEx
  have hPr : P r = As := Nat.find_spec hEx
  have hrPos : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    rw [h0, hP0] at hPr
    exact hNe hPr
  have hPstar : ∀ (k : ℕ) {x : A}, x ∈ P k → star x ∈ P k :=
    fun k _ hx => star_mem_subspacePow (fun _ hw => hV.star_closed _ hw) (2 ^ k) hx
  have hPmul : ∀ (k : ℕ) {x y : A}, x ∈ P k → y ∈ P k → x * y ∈ P (k + 1) := by
    intro k x y hx hy
    have hProd := mul_mem_subspacePow Ws (2 ^ k) hx hy
    have hTwo : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_two]
    dsimp [P]; rw [← hTwo]; exact hProd
  have hPmono : ∀ k : ℕ, P k ≤ P (k + 1) := by
    intro k
    refine subspacePow_mono_step h1 ?_
    rw [pow_succ]; omega
  have hPstrict : ∀ {k : ℕ}, k < r → P k < P (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (hPmono k) ?_
    intro hEqP
    have h1Pk : (1 : A) ∈ P k := one_mem_subspacePow h1 (2 ^ k)
    have hPow2Le : subspacePow (P k) 2 ≤ P (k + 1) := by
      change Submodule.span ℂ _ ≤ P (k + 1)
      rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rw [subspacePow_one_eq h1Pk] at hx
      exact hPmul k hx hy
    have hStabPk : subspacePow (P k) 1 = subspacePow (P k) 2 := by
      apply le_antisymm (subspacePow_succ_ge h1Pk 1)
      calc
        subspacePow (P k) 2 ≤ P (k + 1) := hPow2Le
        _ = P k := hEqP.symm
        _ = subspacePow (P k) 1 := (subspacePow_one_eq h1Pk).symm
    have hPkAdjoin := subspacePow_eq_of_stabilize h1Pk hStabPk
    rw [subspacePow_one_eq h1Pk] at hPkAdjoin
    have hWsLePk : Ws ≤ P k := by
      rw [← hP0]
      exact subspacePow_mono_step h1 Nat.one_le_two_pow
    have hAsLePk : As ≤ P k := by
      rw [hPkAdjoin]
      intro x hx
      exact Algebra.adjoin_mono (show (Ws : Set A) ⊆ (P k : Set A) from hWsLePk) hx
    have hPkEqAs : P k = As := le_antisymm (subspacePow_le_adjoin Ws (2 ^ k)) hAsLePk
    exact Nat.find_min hEx hk hPkEqAs
  by_cases hsr : s + r ≤ ℓ
  · let N : Fin (ℓ + 2) → Submodule ℂ A := fun i =>
      if hi1 : i.val ≤ s then V ⟨i.val, by omega⟩
      else if _hi2 : i.val ≤ s + r then P (i.val - s)
      else V ⟨i.val - 1, by omega⟩
    have hN1 : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1k : k ≤ s),
        N ⟨k, hk⟩ = V ⟨k, by omega⟩ := fun hk h1k => by simp [N, h1k]
    have hN2 : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1k : ¬ (k ≤ s)) (h2k : k ≤ s + r),
        N ⟨k, hk⟩ = P (k - s) := fun hk h1k h2k => by simp [N, h1k, h2k]
    have hN3 : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1k : ¬ (k ≤ s)) (h2k : ¬ (k ≤ s + r)),
        N ⟨k, hk⟩ = V ⟨k - 1, by omega⟩ := fun hk h1k h2k => by simp [N, h1k, h2k]
    have hN : IsStarSubspaceSeq N := by
      refine ⟨by simp [N, hV.zero_eq], ?_, ?_, ?_⟩
      · intro i x hx
        dsimp [N] at hx ⊢
        split_ifs at hx ⊢
        · exact hV.star_closed _ hx
        · exact hPstar _ hx
        · exact hV.star_closed _ hx
      · intro j hj
        by_cases h1j : j < s
        · rw [hN1 (by omega) (by omega), hN1 (Nat.succ_lt_succ hj) (by omega)]
          exact hV.strict_mono j (by omega)
        · by_cases h2j : j = s
          · rw [hN1 (by omega) (by omega), hN2 (Nat.succ_lt_succ hj) (by omega) (by omega)]
            have hFinS : (⟨j, by omega⟩ : Fin (ℓ + 1)) = ⟨s, by omega⟩ := Fin.ext h2j
            have hSub : j + 1 - s = 1 := by omega
            rw [hFinS, hSub]
            change Ws < P 1
            rw [← hP0]
            exact hPstrict (by omega : 0 < r)
          · by_cases h3j : j < s + r
            · rw [hN2 (by omega) (by omega) (by omega), hN2 (Nat.succ_lt_succ hj) (by omega) (by omega)]
              have hSub : j + 1 - s = (j - s) + 1 := by omega
              rw [hSub]
              exact hPstrict (by omega : j - s < r)
            · by_cases h4j : j = s + r
              · rw [hN2 (by omega) (by omega) (by omega), hN3 (Nat.succ_lt_succ hj) (by omega) (by omega)]
                have hSub1 : j - s = r := by omega
                have hFinSR : (⟨j + 1 - 1, by omega⟩ : Fin (ℓ + 1)) = ⟨s + r, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hSub1, hFinSR, hPr]
                have hLeV : As ≤ V ⟨s + r, by omega⟩ := by
                  rw [← hPr]; exact hV.pow_two_le s r hsr
                refine lt_of_le_of_ne hLeV ?_
                intro hEqAs
                apply hJump
                change V ⟨s + 1, by omega⟩ ≤ As
                rw [hEqAs]
                exact hV.mono (by omega) (by omega) (by omega : s + 1 ≤ s + r)
              · rw [hN3 (by omega) (by omega) (by omega), hN3 (Nat.succ_lt_succ hj) (by omega) (by omega)]
                have hFinJ : (⟨j + 1 - 1, by omega⟩ : Fin (ℓ + 1)) = ⟨(j - 1) + 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hFinJ]
                exact hV.strict_mono (j - 1) (by omega)
      · intro j hj x y hx hy
        by_cases h1j : j < s
        · rw [hN1 (by omega) (by omega)] at hx hy
          rw [hN1 (Nat.succ_lt_succ hj) (by omega)]
          exact hV.mul_step j (by omega) hx hy
        · by_cases h2j : j = s
          · rw [hN1 (by omega) (by omega)] at hx hy
            rw [hN2 (Nat.succ_lt_succ hj) (by omega) (by omega)]
            have hFinS : (⟨j, by omega⟩ : Fin (ℓ + 1)) = ⟨s, by omega⟩ := Fin.ext h2j
            have hSub : j + 1 - s = 1 := by omega
            rw [hFinS] at hx hy
            change x ∈ Ws at hx; change y ∈ Ws at hy
            rw [← hP0] at hx hy
            rw [hSub]
            exact hPmul 0 hx hy
          · by_cases h3j : j < s + r
            · rw [hN2 (by omega) (by omega) (by omega)] at hx hy
              rw [hN2 (Nat.succ_lt_succ hj) (by omega) (by omega)]
              have hSub : j + 1 - s = (j - s) + 1 := by omega
              rw [hSub]
              exact hPmul (j - s) hx hy
            · by_cases h4j : j = s + r
              · rw [hN2 (by omega) (by omega) (by omega)] at hx hy
                rw [hN3 (Nat.succ_lt_succ hj) (by omega) (by omega)]
                have hSub1 : j - s = r := by omega
                have hFinSR : (⟨j + 1 - 1, by omega⟩ : Fin (ℓ + 1)) = ⟨s + r, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hSub1, hPr] at hx hy
                rw [hFinSR]
                have hProdAs : x * y ∈ As :=
                  (Algebra.adjoin ℂ (Ws : Set A)).mul_mem hx hy
                have hLeV : As ≤ V ⟨s + r, by omega⟩ := by
                  rw [← hPr]; exact hV.pow_two_le s r hsr
                exact hLeV hProdAs
              · rw [hN3 (by omega) (by omega) (by omega)] at hx hy
                rw [hN3 (Nat.succ_lt_succ hj) (by omega) (by omega)]
                have hFinJ : (⟨j + 1 - 1, by omega⟩ : Fin (ℓ + 1)) = ⟨(j - 1) + 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hFinJ]
                exact hV.mul_step (j - 1) (by omega) hx hy
    have hLen := length_le_starLambda hN
    omega
  · let N : Fin (ℓ + 2) → Submodule ℂ A := fun i =>
      if hi : i.val ≤ s then V ⟨i.val, by omega⟩ else P (i.val - s)
    have hN1 : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1k : k ≤ s),
        N ⟨k, hk⟩ = V ⟨k, by omega⟩ := fun hk h1k => by simp [N, h1k]
    have hN2 : ∀ {k : ℕ} (hk : k < ℓ + 2) (h1k : ¬ (k ≤ s)),
        N ⟨k, hk⟩ = P (k - s) := fun hk h1k => by simp [N, h1k]
    have hN : IsStarSubspaceSeq N := by
      refine ⟨by simp [N, hV.zero_eq], ?_, ?_, ?_⟩
      · intro i x hx
        dsimp [N] at hx ⊢
        split_ifs at hx ⊢
        · exact hV.star_closed _ hx
        · exact hPstar _ hx
      · intro j hj
        by_cases h1j : j < s
        · rw [hN1 (by omega) (by omega), hN1 (Nat.succ_lt_succ hj) (by omega)]
          exact hV.strict_mono j (by omega)
        · by_cases h2j : j = s
          · rw [hN1 (by omega) (by omega), hN2 (Nat.succ_lt_succ hj) (by omega)]
            have hFinS : (⟨j, by omega⟩ : Fin (ℓ + 1)) = ⟨s, by omega⟩ := Fin.ext h2j
            have hSub : j + 1 - s = 1 := by omega
            rw [hFinS, hSub]
            change Ws < P 1
            rw [← hP0]
            exact hPstrict hrPos
          · rw [hN2 (by omega) (by omega), hN2 (Nat.succ_lt_succ hj) (by omega)]
            have hSub : j + 1 - s = (j - s) + 1 := by omega
            rw [hSub]
            exact hPstrict (by omega : j - s < r)
      · intro j hj x y hx hy
        by_cases h1j : j < s
        · rw [hN1 (by omega) (by omega)] at hx hy
          rw [hN1 (Nat.succ_lt_succ hj) (by omega)]
          exact hV.mul_step j (by omega) hx hy
        · by_cases h2j : j = s
          · rw [hN1 (by omega) (by omega)] at hx hy
            rw [hN2 (Nat.succ_lt_succ hj) (by omega)]
            have hFinS : (⟨j, by omega⟩ : Fin (ℓ + 1)) = ⟨s, by omega⟩ := Fin.ext h2j
            have hSub : j + 1 - s = 1 := by omega
            rw [hFinS] at hx hy
            change x ∈ Ws at hx; change y ∈ Ws at hy
            rw [← hP0] at hx hy
            rw [hSub]
            exact hPmul 0 hx hy
          · rw [hN2 (by omega) (by omega)] at hx hy
            rw [hN2 (Nat.succ_lt_succ hj) (by omega)]
            have hSub : j + 1 - s = (j - s) + 1 := by omega
            rw [hSub]
            exact hPmul (j - s) hx hy
    have hLen := length_le_starLambda hN
    omega

end AbstractStarSeq

/-! ## Coordinate-Free Large-Block Generation and Linear `Mat_m(ℂ)` Sequence Bound -/

/-- Coordinate-free form of Simon Döring & Daniel Neuen Lemma 5.12 (`arXiv:2609.17364`): if
`W ≤ Mat_m(ℂ)` (`m ≥ 2`) contains `1`, is closed under `ᴴ`, generates `Mat_m(ℂ)` as an algebra, and
contains all `b × b` rank-1 outer products `outerMat (e u) (e v)` of an orthonormal system
`e : Fin b → ℂ^m` (`1 ≤ b < m`), then `subspacePow W (2 * (m - b)) = ⊤`. -/
lemma subspacePow_two_sub_eq_top_of_orthonormal_outer
    {m b : ℕ} (hm : 2 ≤ m) (hbPos : 1 ≤ b) (hbLt : b < m)
    {W : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ)}
    (h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ W)
    (hStar : ∀ X ∈ W, Xᴴ ∈ W)
    (hGen : Subalgebra.toSubmodule (Algebra.adjoin ℂ (W : Set (Matrix (Fin m) (Fin m) ℂ))) = ⊤)
    {e : Fin b → (Fin m → ℂ)}
    (heOrth : ∀ u v : Fin b, vecInner (e u) (e v) = if u = v then 1 else 0)
    (heOuter : ∀ u v : Fin b, outerMat (e u) (e v) ∈ W) :
    subspacePow W (2 * (m - b)) = ⊤ := by
  let U : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range e)
  have hLinInd : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hPair : vecInner (e u) (∑ v : Fin b, c v • e v) = 0 := by
      rw [hc]; simp [vecInner]
    have hExpand : vecInner (e u) (∑ v : Fin b, c v • e v) = c u := by
      have hSum : ∀ s : Finset (Fin b),
          vecInner (e u) (∑ v ∈ s, c v • e v) = ∑ v ∈ s, c v * vecInner (e u) (e v) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [vecInner]
        | cons a s ha ih =>
            rw [Finset.sum_cons, vecInner_add_right, vecInner_smul_right, ih, Finset.sum_cons]
      rw [hSum Finset.univ]
      simp [heOrth]
    exact hExpand.symm.trans hPair
  have hDimU : Module.finrank ℂ U = b := by
    simpa [U, Fintype.card_fin] using finrank_span_eq_card hLinInd
  have hOuterU : ∀ {x y : Fin m → ℂ}, x ∈ U → y ∈ U → outerMat x y ∈ W := by
    intro x y hx hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨v, rfl⟩; exact heOuter u v
      · have hZ : outerMat (e u) 0 = 0 := by ext p q; simp [outerMat]
        rw [hZ]; exact W.zero_mem
      · intro y₁ y₂ _ _ hy₁ hy₂
        have hAdd : outerMat (e u) (y₁ + y₂) = outerMat (e u) y₁ + outerMat (e u) y₂ := by
          ext p q; simp [outerMat, mul_add]
        rw [hAdd]; exact W.add_mem hy₁ hy₂
      · intro c y₁ _ hy₁
        have hSmul : outerMat (e u) (c • y₁) = star c • outerMat (e u) y₁ := by
          ext p q; simp [outerMat, mul_left_comm]
        rw [hSmul]; exact W.smul_mem (star c) hy₁
    · have hZ : outerMat 0 y = 0 := by ext p q; simp [outerMat]
      rw [hZ]; exact W.zero_mem
    · intro x₁ x₂ _ _ hx₁ hx₂
      have hAdd : outerMat (x₁ + x₂) y = outerMat x₁ y + outerMat x₂ y := by
        ext p q; simp [outerMat, add_mul]
      rw [hAdd]; exact W.add_mem hx₁ hx₂
    · intro c x₁ _ hx₁
      have hSmul : outerMat (c • x₁) y = c • outerMat x₁ y := by
        ext p q; simp [outerMat, mul_assoc]
      rw [hSmul]; exact W.smul_mem c hx₁
  let H : ℕ → Submodule ℂ (Fin m → ℂ) := fun t =>
    Submodule.span ℂ {z : Fin m → ℂ | ∃ A ∈ subspacePow W t, ∃ u ∈ U, z = A.mulVec u}
  have hH0 : H 0 = U := by
    apply le_antisymm
    · dsimp [H]
      rw [Submodule.span_le]
      rintro z ⟨A, hA, u, hu, rfl⟩
      rw [subspacePow, Submodule.mem_span_singleton] at hA
      rcases hA with ⟨c, rfl⟩
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      exact U.smul_mem c hu
    · intro u hu
      exact Submodule.subset_span
        ⟨1, Submodule.subset_span rfl, u, hu, (Matrix.one_mulVec u).symm⟩
  have hHmono : ∀ t : ℕ, H t ≤ H (t + 1) := by
    intro t
    dsimp [H]
    refine Submodule.span_mono ?_
    rintro z ⟨A, hA, u, hu, rfl⟩
    exact ⟨A, subspacePow_succ_ge h1 t hA, u, hu, rfl⟩
  have hWact : ∀ (t : ℕ) {M : Matrix (Fin m) (Fin m) ℂ}, M ∈ W →
      ∀ {v : Fin m → ℂ}, v ∈ H t → M.mulVec v ∈ H (t + 1) := by
    intro t M hM v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨A, hA, u, hu, rfl⟩
      rw [Matrix.mulVec_mulVec]
      have hM1 : M ∈ subspacePow W 1 := by rw [subspacePow_one_eq h1]; exact hM
      have hMA : M * A ∈ subspacePow W (1 + t) := mul_mem_subspacePow W t hM1 hA
      have hAdd : 1 + t = t + 1 := Nat.add_comm 1 t
      exact Submodule.subset_span ⟨M * A, hAdd ▸ hMA, u, hu, rfl⟩
    · simp
    · intro v₁ v₂ _ _ hv₁ hv₂; rw [Matrix.mulVec_add]; exact (H (t + 1)).add_mem hv₁ hv₂
    · intro c v₁ _ hv₁; rw [Matrix.mulVec_smul]; exact (H (t + 1)).smul_mem c hv₁
  have hHstabTop : ∀ t : ℕ, H t = H (t + 1) → H t = ⊤ := by
    intro t hStab
    let StabAlg : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ) :=
      { carrier := {X | ∀ v ∈ H t, X.mulVec v ∈ H t}
        add_mem' := fun {X Y} hX hY v hv => by
          rw [Matrix.add_mulVec]; exact (H t).add_mem (hX v hv) (hY v hv)
        zero_mem' := fun v _ => by simp
        one_mem' := fun v hv => by simpa using hv
        mul_mem' := fun {X Y} hX hY v hv => by
          rw [← Matrix.mulVec_mulVec]; exact hX _ (hY v hv)
        algebraMap_mem' := fun c v hv => by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
          exact (H t).smul_mem c hv }
    have hWleStab : (W : Set (Matrix (Fin m) (Fin m) ℂ)) ⊆ StabAlg := by
      intro M hM v hv
      rw [hStab]; exact hWact t hM hv
    have hTopLeStab : (⊤ : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ)) ≤
        Subalgebra.toSubmodule StabAlg := by
      rw [← hGen]
      exact Algebra.adjoin_le hWleStab
    let e0 : Fin m → ℂ := e ⟨0, hbPos⟩
    have he0H0 : e0 ∈ H 0 := by rw [hH0]; exact Submodule.subset_span ⟨⟨0, hbPos⟩, rfl⟩
    have hH0leHt : H 0 ≤ H t := by
      clear hStab StabAlg hWleStab hTopLeStab
      induction t with
      | zero => exact le_rfl
      | succ k ih => exact le_trans ih (hHmono k)
    have he0Ht : e0 ∈ H t := hH0leHt he0H0
    have he0Unit : vecInner e0 e0 = 1 := by simpa [e0] using heOrth ⟨0, hbPos⟩ ⟨0, hbPos⟩
    rw [eq_top_iff]
    intro w _
    have hAllMem : outerMat w e0 ∈ StabAlg := hTopLeStab Submodule.mem_top
    have hImg : (outerMat w e0).mulVec e0 ∈ H t := hAllMem e0 he0Ht
    have hEqW : (outerMat w e0).mulVec e0 = w := by
      have hCalc : (outerMat w e0).mulVec e0 = vecInner e0 e0 • w := by
        ext i
        simp only [outerMat, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
          smul_eq_mul, vecInner, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hCalc, he0Unit, one_smul]
    exact hEqW ▸ hImg
  have hDimH : ∀ t : ℕ, min m (b + t) ≤ Module.finrank ℂ (H t) := by
    intro t
    induction t with
    | zero =>
        rw [hH0, hDimU, Nat.add_zero, Nat.min_eq_right (Nat.le_of_lt hbLt)]
    | succ t ih =>
        by_cases hTop : H t = ⊤
        · rw [eq_top_iff.mpr (le_trans (le_of_eq hTop.symm) (hHmono t)),
            finrank_top, Module.finrank_fin_fun]
          exact Nat.min_le_left _ _
        · have hNe : H t ≠ H (t + 1) := fun hEq => hTop (hHstabTop t hEq)
          have hStrict : H t < H (t + 1) := lt_of_le_of_ne (hHmono t) hNe
          have hLtDim := Submodule.finrank_lt_finrank_of_lt hStrict
          omega
  have hDimPrev : m - 1 ≤ Module.finrank ℂ (H (m - b - 1)) := by
    have h1 := hDimH (m - b - 1)
    omega
  have hTopFull : H (m - b) = ⊤ := by
    have h1 := hDimH (m - b)
    have hMax : Module.finrank ℂ (H (m - b)) ≤ m := by
      have hF : Module.finrank ℂ (Fin m → ℂ) = m := Module.finrank_fin_fun ℂ
      simpa [hF] using Submodule.finrank_le (H (m - b))
    have hEqM : Module.finrank ℂ (H (m - b)) = m := by omega
    exact Submodule.eq_top_of_finrank_eq (hEqM.trans (Module.finrank_fin_fun ℂ).symm)
  have hOuterPair : ∀ (p q : ℕ) {v w : Fin m → ℂ},
      v ∈ H p → w ∈ H q → outerMat v w ∈ subspacePow W (p + q + 1) := by
    intro p q v w hv hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨A, hA, x, hx, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨B, hB, y, hy, rfl⟩
        have hEqMat : outerMat (A.mulVec x) (B.mulVec y) = A * outerMat x y * Bᴴ := by
          ext i j
          simp only [outerMat, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
            Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
        rw [hEqMat]
        have hxy1 : outerMat x y ∈ subspacePow W 1 := by
          rw [subspacePow_one_eq h1]; exact hOuterU hx hy
        have hAx : A * outerMat x y ∈ subspacePow W (p + 1) :=
          mul_mem_subspacePow W 1 hA hxy1
        have hBstar : Bᴴ ∈ subspacePow W q :=
          star_mem_subspacePow (fun M hM => hStar M hM) q hB
        have hTot := mul_mem_subspacePow W q hAx hBstar
        have hIdx : p + 1 + q = p + q + 1 := by omega
        exact hIdx ▸ hTot
      · have hZ : outerMat (A.mulVec x) 0 = 0 := by ext i j; simp [outerMat]
        rw [hZ]; exact (subspacePow W _).zero_mem
      · intro w₁ w₂ _ _ hw₁ hw₂
        have hAdd : outerMat (A.mulVec x) (w₁ + w₂) =
            outerMat (A.mulVec x) w₁ + outerMat (A.mulVec x) w₂ := by
          ext i j; simp [outerMat, mul_add]
        rw [hAdd]; exact (subspacePow W _).add_mem hw₁ hw₂
      · intro c w₁ _ hw₁
        have hSmul : outerMat (A.mulVec x) (c • w₁) = star c • outerMat (A.mulVec x) w₁ := by
          ext i j; simp [outerMat, mul_left_comm]
        rw [hSmul]; exact (subspacePow W _).smul_mem (star c) hw₁
    · have hZ : outerMat 0 w = 0 := by ext i j; simp [outerMat]
      rw [hZ]; exact (subspacePow W _).zero_mem
    · intro v₁ v₂ _ _ hv₁ hv₂
      have hAdd : outerMat (v₁ + v₂) w = outerMat v₁ w + outerMat v₂ w := by
        ext i j; simp [outerMat, add_mul]
      rw [hAdd]; exact (subspacePow W _).add_mem hv₁ hv₂
    · intro c v₁ _ hv₁
      have hSmul : outerMat (c • v₁) w = c • outerMat v₁ w := by
        ext i j; simp [outerMat, mul_assoc]
      rw [hSmul]; exact (subspacePow W _).smul_mem c hv₁
  obtain ⟨v, hvPrev, hvRes⟩ :=
    exists_resolution_of_identity_codim_one (by omega : 1 ≤ m) (H (m - b - 1)) hDimPrev
  have hvFull : ∀ i : Fin m, v i ∈ H (m - b) := fun i => hTopFull ▸ Submodule.mem_top
  have hAllOuter : ∀ i j : Fin m, outerMat (v i) (v j) ∈ subspacePow W (2 * (m - b)) := by
    intro i j
    by_cases hi : i.val < m - 1
    · have hMem := hOuterPair (m - b - 1) (m - b) (hvPrev i hi) (hvFull j)
      have hIdx : (m - b - 1) + (m - b) + 1 = 2 * (m - b) := by omega
      exact hIdx ▸ hMem
    · by_cases hj : j.val < m - 1
      · have hMem := hOuterPair (m - b) (m - b - 1) (hvFull i) (hvPrev j hj)
        have hIdx : (m - b) + (m - b - 1) + 1 = 2 * (m - b) := by omega
        exact hIdx ▸ hMem
      · let last : Fin m := ⟨m - 1, by omega⟩
        have hiVal : i.val = m - 1 := by have := i.isLt; omega
        have hjVal : j.val = m - 1 := by have := j.isLt; omega
        have hiLast : i = last := Fin.ext hiVal
        have hjLast : j = last := Fin.ext hjVal
        rw [hiLast, hjLast]
        have hSplitSum : outerMat (v last) (v last) +
            ∑ k ∈ Finset.univ.erase last, outerMat (v k) (v k) = 1 := by
          rw [Finset.add_sum_erase Finset.univ (fun k => outerMat (v k) (v k))
            (Finset.mem_univ last), hvRes]
        have hEqSub : outerMat (v last) (v last) =
            1 - ∑ k ∈ Finset.univ.erase last, outerMat (v k) (v k) :=
          eq_sub_of_add_eq hSplitSum
        rw [hEqSub]
        refine Submodule.sub_mem _ (one_mem_subspacePow h1 _) ?_
        refine Submodule.sum_mem _ fun k hk => ?_
        have hkNe : k ≠ last := (Finset.mem_erase.mp hk).1
        have hkLt : k.val < m - 1 := by
          have := k.isLt
          have hValNe : k.val ≠ m - 1 := fun hV => hkNe (Fin.ext hV)
          omega
        have hMem := hOuterPair (m - b - 1) (m - b) (hvPrev k hkLt) (hvFull k)
        have hIdx : (m - b - 1) + (m - b) + 1 = 2 * (m - b) := by omega
        exact hIdx ▸ hMem
  rw [eq_top_iff]
  intro M _
  have hDecompM : M = ∑ i : Fin m, ∑ j : Fin m,
      vecInner (v i) (M.mulVec (v j)) • outerMat (v i) (v j) := by
    calc
      M = 1 * M * 1 := by simp
      _ = (∑ i : Fin m, outerMat (v i) (v i)) * M * (∑ j : Fin m, outerMat (v j) (v j)) := by
            rw [hvRes]
      _ = ∑ i : Fin m, ∑ j : Fin m, outerMat (v i) (v i) * M * outerMat (v j) (v j) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin m,
            vecInner (v i) (M.mulVec (v j)) • outerMat (v i) (v j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              outerMat_mul_matrix_mul_outerMat (v i) (v j) M
  rw [hDecompM]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    (subspacePow W _).smul_mem _ (hAllOuter i j)

/-! ### Arithmetic Potential `f(m) = 6 * m - (Nat.clog 2 (m ^ 2) + 5)` -/

/-- Potential function `starPot m = 6 * m - (Nat.clog 2 (m ^ 2) + 5)` bounding `starLambda + 1`. -/
def starPot (m : ℕ) : ℕ :=
  6 * m - (Nat.clog 2 (m ^ 2) + 5)

private lemma clog_sq_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.clog 2 ((a + b) ^ 2) ≤ Nat.clog 2 (a ^ 2) + Nat.clog 2 (b ^ 2) + 2 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hab : a + b ≤ 2 * a * b := by nlinarith
  have hSq : (a + b) ^ 2 ≤ 4 * a ^ 2 * b ^ 2 := by nlinarith
  have hPowA : a ^ 2 ≤ 2 ^ Nat.clog 2 (a ^ 2) := Nat.le_pow_clog (by decide : 1 < 2) _
  have hPowB : b ^ 2 ≤ 2 ^ Nat.clog 2 (b ^ 2) := Nat.le_pow_clog (by decide : 1 < 2) _
  calc
    (a + b) ^ 2 ≤ 4 * a ^ 2 * b ^ 2 := hSq
    _ = 2 ^ 2 * (a ^ 2 * b ^ 2) := by ring
    _ ≤ 2 ^ 2 * (2 ^ Nat.clog 2 (a ^ 2) * 2 ^ Nat.clog 2 (b ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hPowA hPowB)
    _ = 2 ^ (Nat.clog 2 (a ^ 2) + Nat.clog 2 (b ^ 2) + 2) := by
        rw [← pow_add, ← pow_add]; ring_nf

private lemma clog_sq_le_four_mul_sub_four {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 (m ^ 2) ≤ 4 * m - 4 := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have hk1 : 1 ≤ k := by omega
        have hStep := clog_sq_add_le hk1 (le_refl 1)
        have hC1 : Nat.clog 2 (1 ^ 2) = 0 := by decide
        have hPrev := ih hk1
        omega

private lemma starPot_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ starPot m := by
  unfold starPot
  have h := clog_sq_le_four_mul_sub_four hm
  omega

private lemma starPot_superadd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    starPot a + starPot b ≤ starPot (a + b) := by
  unfold starPot
  have h1 := clog_sq_le_four_mul_sub_four ha
  have h2 := clog_sq_le_four_mul_sub_four hb
  have h3 := clog_sq_add_le ha hb
  omega

private lemma starPot_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    starPot a ≤ starPot b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hca ih =>
      have hc1 : 1 ≤ c := le_trans ha hca
      have h1 : 1 ≤ starPot 1 := starPot_pos le_rfl
      have hSup := starPot_superadd hc1 (le_refl 1)
      exact le_trans ih (by omega : starPot c ≤ starPot (c + 1))

private lemma sum_list_starPot_le :
    ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
      (l.map starPot).sum ≤ starPot l.sum
  | [], hNe, _ => False.elim (hNe rfl)
  | [x], _, _ => by simp
  | x :: y :: rest, _, hPos => by
      have hx : 1 ≤ x := hPos x List.mem_cons_self
      have hTailNe : y :: rest ≠ [] := List.cons_ne_nil y rest
      have hTailPos : ∀ z ∈ y :: rest, 1 ≤ z :=
        fun z hz => hPos z (List.mem_cons_of_mem x hz)
      have hTailSumPos : 1 ≤ (y :: rest).sum := by
        simp only [List.sum_cons]
        have hy : 1 ≤ y := hTailPos y List.mem_cons_self
        omega
      have ih := sum_list_starPot_le hTailNe hTailPos
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (Nat.add_le_add_left ih _) (starPot_superadd hx hTailSumPos)

private lemma two_mul_clog_le_clog_sq_add_one (X : ℕ) :
    2 * Nat.clog 2 X ≤ Nat.clog 2 (X ^ 2) + 1 := by
  cases hk : Nat.clog 2 X with
  | zero => omega
  | succ k =>
      have hNotLe : ¬ (X ≤ 2 ^ k) := by
        intro hLe
        have hkLe : Nat.clog 2 X ≤ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hLe
        omega
      have hGt : 2 ^ k < X := Nat.lt_of_not_ge hNotLe
      have hSqGt : 2 ^ (2 * k) < X ^ 2 := by
        have hPow : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [Nat.mul_comm 2 k, pow_mul]
        rw [hPow]
        exact Nat.pow_lt_pow_left hGt (by decide : 2 ≠ 0)
      have hNotSqLe : ¬ (X ^ 2 ≤ 2 ^ (2 * k)) := Nat.not_le_of_gt hSqGt
      have hClogGt : 2 * k < Nat.clog 2 (X ^ 2) := by
        by_contra hLe
        push Not at hLe
        exact hNotSqLe (le_trans (Nat.le_pow_clog (by decide : 1 < 2) _)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hLe))
      omega

private lemma triangle_triple_sq_le {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hAB : C ≤ A + B) (hBC : A ≤ B + C) (hCA : B ≤ A + C) :
    (A + B + C) ^ 2 ≤ 16 * A * B * C := by
  have hSorted : ∀ {x y z : ℕ}, 1 ≤ x → x ≤ y → y ≤ z → z ≤ x + y →
      (x + y + z) ^ 2 ≤ 16 * x * y * z := by
    intro x y z hx hxy hyz hzxy
    have h1 : (x + y + z) ^ 2 ≤ 16 * y * z := by nlinarith
    calc
      (x + y + z) ^ 2 ≤ 16 * y * z := h1
      _ = 1 * (16 * y * z) := (one_mul _).symm
      _ ≤ x * (16 * y * z) := Nat.mul_le_mul_right _ hx
      _ = 16 * x * y * z := by ring
  rcases le_total A B with hab | hba
  · rcases le_total B C with hbc | hcb
    · exact hSorted hA hab hbc hAB
    · rcases le_total A C with hac | hca
      · simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
          hSorted hA hac hcb (by omega)
      · simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
          hSorted hC hca hab (by omega)
  · rcases le_total A C with hac | hca
    · simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
        hSorted hB hba hac (by omega)
    · rcases le_total B C with hbc | hcb
      · simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
          hSorted hB hbc hca (by omega)
      · simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
          hSorted hC hcb hba (by omega)

private lemma starPot_triple_le {m A B C : ℕ}
    (hSum : A + B + C = m) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h2A : 2 * A ≤ m) (h2B : 2 * B ≤ m) (h2C : 2 * C ≤ m) :
    starPot A + starPot B + starPot C + 1 + Nat.clog 2 (m ^ 2) ≤ starPot m := by
  have hTri := triangle_triple_sq_le hA hB hC (by omega) (by omega) (by omega)
  rw [hSum] at hTri
  have hPow4 : (m ^ 2) ^ 2 ≤ 2 ^ (Nat.clog 2 (A ^ 2) + Nat.clog 2 (B ^ 2) + Nat.clog 2 (C ^ 2) + 8) := by
    have hSq : (m ^ 2) ^ 2 ≤ 2 ^ 8 * (A ^ 2 * (B ^ 2 * C ^ 2)) := by
      calc
        (m ^ 2) ^ 2 ≤ (16 * A * B * C) ^ 2 := Nat.pow_le_pow_left hTri 2
        _ = 2 ^ 8 * (A ^ 2 * (B ^ 2 * C ^ 2)) := by ring
    have hPA : A ^ 2 ≤ 2 ^ Nat.clog 2 (A ^ 2) := Nat.le_pow_clog (by decide : 1 < 2) _
    have hPB : B ^ 2 ≤ 2 ^ Nat.clog 2 (B ^ 2) := Nat.le_pow_clog (by decide : 1 < 2) _
    have hPC : C ^ 2 ≤ 2 ^ Nat.clog 2 (C ^ 2) := Nat.le_pow_clog (by decide : 1 < 2) _
    calc
      (m ^ 2) ^ 2 ≤ 2 ^ 8 * (A ^ 2 * (B ^ 2 * C ^ 2)) := hSq
      _ ≤ 2 ^ 8 * (2 ^ Nat.clog 2 (A ^ 2) * (2 ^ Nat.clog 2 (B ^ 2) * 2 ^ Nat.clog 2 (C ^ 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hPA (Nat.mul_le_mul hPB hPC))
      _ = 2 ^ (Nat.clog 2 (A ^ 2) + Nat.clog 2 (B ^ 2) + Nat.clog 2 (C ^ 2) + 8) := by
          rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hClog4 : Nat.clog 2 ((m ^ 2) ^ 2) ≤
      Nat.clog 2 (A ^ 2) + Nat.clog 2 (B ^ 2) + Nat.clog 2 (C ^ 2) + 8 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hPow4
  have hDouble := two_mul_clog_le_clog_sq_add_one (m ^ 2)
  have hLA := clog_sq_le_four_mul_sub_four hA
  have hLB := clog_sq_le_four_mul_sub_four hB
  have hLC := clog_sq_le_four_mul_sub_four hC
  have hLm := clog_sq_le_four_mul_sub_four (by omega : 1 ≤ m)
  unfold starPot
  omega

private lemma starPot_half_pair_le {a : ℕ} (ha : 1 ≤ a) :
    starPot a + starPot a + 1 + Nat.clog 2 ((2 * a) ^ 2) ≤ starPot (2 * a) := by
  have hClog : Nat.clog 2 ((2 * a) ^ 2) ≤ Nat.clog 2 (a ^ 2) + 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    calc
      (2 * a) ^ 2 = 2 ^ 2 * a ^ 2 := by ring
      _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 (a ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)
      _ = 2 ^ (Nat.clog 2 (a ^ 2) + 2) := by rw [← pow_add]; ring_nf
  have hLA := clog_sq_le_four_mul_sub_four ha
  unfold starPot
  omega

private lemma starPot_walk_le_half {m : ℕ} :
    ∀ (rest : List ℕ) (acc : ℕ),
      1 ≤ acc → 2 * acc ≤ m →
      (∀ b ∈ rest, 1 ≤ b ∧ 2 * b ≤ m) →
      acc + rest.sum = m →
      starPot acc + (rest.map starPot).sum + 1 + Nat.clog 2 (m ^ 2) ≤ starPot m
  | [], acc, _, h2Acc, _, hSum => by
      simp only [List.sum_nil, add_zero] at hSum
      omega
  | b :: tail, acc, hAcc, h2Acc, hRest, hSum => by
      have hb := hRest b List.mem_cons_self
      have hTail : ∀ x ∈ tail, 1 ≤ x ∧ 2 * x ≤ m :=
        fun x hx => hRest x (List.mem_cons_of_mem b hx)
      by_cases hMerge : 2 * (acc + b) ≤ m
      · have ih := starPot_walk_le_half tail (acc + b) (by omega) hMerge hTail
          (by simp only [List.sum_cons] at hSum; omega)
        have hSup := starPot_superadd hAcc hb.1
        simp only [List.map_cons, List.sum_cons]
        omega
      · cases tail with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hSum
            have hEq : b = acc := by omega
            have hmEq : m = 2 * acc := by omega
            subst hEq; subst hmEq
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact starPot_half_pair_le hAcc
        | cons c more =>
            let tailList := c :: more
            have hTailNe : tailList ≠ [] := List.cons_ne_nil c more
            have hTailPos : ∀ x ∈ tailList, 1 ≤ x := fun x hx => (hTail x hx).1
            have hcPos : 1 ≤ c := hTailPos c List.mem_cons_self
            have hCpos : 1 ≤ tailList.sum := by
              change 1 ≤ c + more.sum; omega
            have hTailPot := sum_list_starPot_le hTailNe hTailPos
            have hSumABC : acc + b + tailList.sum = m := by
              change acc + (b + tailList.sum) = m at hSum
              omega
            have h2C : 2 * tailList.sum ≤ m := by omega
            have hTrip := starPot_triple_le hSumABC hAcc hb.1 hCpos h2Acc hb.2 h2C
            change starPot acc + (starPot b + (tailList.map starPot).sum) + 1 +
              Nat.clog 2 (m ^ 2) ≤ starPot m
            omega

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.map f (Multiset.ofList s.toList)).sum = (Multiset.map f s.val).sum
  rw [Finset.coe_toList]

/-- Inductive potential bound on `starLambda (Matrix (Fin m) (Fin m) ℂ) + 1`. -/
theorem starLambda_matrix_add_one_le_starPot :
    ∀ {m : ℕ} (_hm : 1 ≤ m),
      starLambda (Matrix (Fin m) (Fin m) ℂ) + 1 ≤ starPot m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1
        obtain ⟨V, hV⟩ := exists_max_starSeq (Matrix (Fin 1) (Fin 1) ℂ)
        have hDim1 : Module.finrank ℂ (Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
          simp [Module.finrank_matrix]
        have h0Dim : Module.finrank ℂ (V 0) = 1 := by
          rw [hV.zero_eq]
          have hOneNe : (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 := one_ne_zero
          exact finrank_span_singleton hOneNe
        have hLambda0 : starLambda (Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
          by_contra hPos
          have hLt : Module.finrank ℂ (V 0) < Module.finrank ℂ (V ⟨1, by omega⟩) :=
            Submodule.finrank_lt_finrank_of_lt (hV.strict_mono 0 (by omega))
          have hLe1 : Module.finrank ℂ (V ⟨1, by omega⟩) ≤ 1 := by
            simpa [hDim1] using Submodule.finrank_le (V ⟨1, by omega⟩)
          rw [h0Dim] at hLt
          omega
        rw [hLambda0]
        decide
      · have hm2 : 2 ≤ m := by omega
        let A := Matrix (Fin m) (Fin m) ℂ
        let ℓ := starLambda A
        obtain ⟨V, hV⟩ := exists_max_starSeq A
        have hTopLast : V ⟨ℓ, Nat.lt_succ_self ℓ⟩ = ⊤ := max_starSeq_last_eq_top hV rfl
        let algOf : Fin (ℓ + 1) → Submodule ℂ A := fun i =>
          Subalgebra.toSubmodule (Algebra.adjoin ℂ (V i : Set A))
        have hAlg0NeTop : algOf 0 ≠ ⊤ := by
          intro hTop0
          let S1 : Subalgebra ℂ A :=
            { carrier := Submodule.span ℂ {(1 : A)}
              add_mem' := (Submodule.span ℂ {(1 : A)}).add_mem
              zero_mem' := (Submodule.span ℂ {(1 : A)}).zero_mem
              one_mem' := Submodule.subset_span rfl
              mul_mem' := fun {x y} hx hy => by
                change x ∈ Submodule.span ℂ {(1 : A)} at hx
                change y ∈ Submodule.span ℂ {(1 : A)} at hy
                change x * y ∈ Submodule.span ℂ {(1 : A)}
                rw [Submodule.mem_span_singleton] at hx hy ⊢
                rcases hx with ⟨c₁, rfl⟩
                rcases hy with ⟨c₂, rfl⟩
                exact ⟨c₁ * c₂, by rw [smul_mul_smul_comm, mul_one]⟩
              algebraMap_mem' := fun c => by
                rw [Algebra.algebraMap_eq_smul_one]
                exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ }
          have hLe1 : algOf 0 ≤ Submodule.span ℂ {(1 : A)} := by
            dsimp [algOf]
            rw [hV.zero_eq]
            exact Algebra.adjoin_le (show (Submodule.span ℂ {(1 : A)} : Set A) ⊆ S1 from fun _ h => h)
          have hDimA : Module.finrank ℂ A = m * m := by
            dsimp [A]; simp [Module.finrank_matrix]
          have hDimSpan : Module.finrank ℂ (Submodule.span ℂ {(1 : A)}) ≤ 1 :=
            finrank_span_le_card ({(1 : A)} : Set A)
          have hDimAlg0 : Module.finrank ℂ (algOf 0) = m * m := by
            rw [hTop0, finrank_top, hDimA]
          have hMonoDim := Submodule.finrank_mono hLe1
          rw [hDimAlg0] at hMonoDim
          nlinarith
        have hAlgLastTop : algOf ⟨ℓ, Nat.lt_succ_self ℓ⟩ = ⊤ := by
          apply top_unique
          rw [← hTopLast]
          intro x hx; exact Algebra.subset_adjoin hx
        -- Choose largest `s ≤ ℓ` with `algOf s ≠ ⊤`
        let Sproper : Finset ℕ := (Finset.range (ℓ + 1)).filter
          (fun k => if hk : k ≤ ℓ then algOf ⟨k, Nat.lt_succ_of_le hk⟩ ≠ ⊤ else False)
        have hSnonempty : Sproper.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ ℓ), by simp [hAlg0NeTop]⟩⟩
        let s : ℕ := Sproper.max' hSnonempty
        have hsMem : s ∈ Sproper := Finset.max'_mem Sproper hSnonempty
        have hsLtSucc : s < ℓ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hsMem).1
        have hsLe : s ≤ ℓ := Nat.lt_succ_iff.mp hsLtSucc
        have hsProper : algOf ⟨s, Nat.lt_succ_of_le hsLe⟩ ≠ ⊤ := by
          have hProp := (Finset.mem_filter.mp hsMem).2
          simpa [hsLe] using hProp
        have hsLtEll : s < ℓ := by
          refine lt_of_le_of_ne hsLe ?_
          intro hEqS
          have hFinEq : (⟨s, Nat.lt_succ_of_le hsLe⟩ : Fin (ℓ + 1)) =
              ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hEqS
          exact hsProper (hFinEq ▸ hAlgLastTop)
        have hsSuccTop : algOf ⟨s + 1, by omega⟩ = ⊤ := by
          by_contra hNotTop
          have hIn : s + 1 ∈ Sproper := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have hLe1 : s + 1 ≤ ℓ := hsLtEll
            simp [hLe1, hNotTop]
          have hMaxS := Finset.le_max' Sproper (s + 1) hIn
          omega
        have hJump : ¬ (V ⟨s + 1, by omega⟩ ≤ algOf ⟨s, by omega⟩) := by
          intro hSub
          apply hsProper
          rw [eq_top_iff, ← hsSuccTop]
          exact Algebra.adjoin_le hSub
        have hVsEqAlg : V ⟨s, by omega⟩ = algOf ⟨s, by omega⟩ :=
          max_starSeq_eq_adjoin_at_jump hV rfl hsLtEll hJump
        let 𝒜 : Subalgebra ℂ A := Algebra.adjoin ℂ (V ⟨s, by omega⟩ : Set A)
        have h𝒜Proper : 𝒜 ≠ ⊤ := by
          intro hTopA
          apply hsProper
          dsimp [algOf]
          rw [show Algebra.adjoin ℂ (V ⟨s, Nat.lt_succ_of_le hsLe⟩ : Set A) = 𝒜 from rfl, hTopA]
          rfl
        have h𝒜Star : ∀ {X : A}, X ∈ 𝒜 → Xᴴ ∈ 𝒜 := by
          intro X hX
          have hMemV : X ∈ V ⟨s, by omega⟩ := by
            rw [hVsEqAlg]; exact hX
          have hStarV : Xᴴ ∈ V ⟨s, by omega⟩ := hV.star_closed ⟨s, by omega⟩ hMemV
          change Xᴴ ∈ algOf ⟨s, by omega⟩
          rw [← hVsEqAlg]
          exact hStarV
        obtain ⟨D⟩ := exists_wedderburn_block_decomp (𝒜 := 𝒜) hm2 h𝒜Star h𝒜Proper
        -- Bound `s + 1 ≤ ∑ a : Fin D.numBlocks, starPot (D.beta a)`
        let Vprefix : Fin (s + 1) → Submodule ℂ A := fun i => V ⟨i.val, by omega⟩
        have hVprefix : IsStarSubspaceSeq Vprefix :=
          ⟨hV.zero_eq, fun i _ hx => hV.star_closed _ hx,
            fun j hj => hV.strict_mono j (by omega),
            fun j hj _ _ hx hy => hV.mul_step j (by omega) hx hy⟩
        have hVprefixSub : ∀ i : Fin (s + 1), Vprefix i ≤ Subalgebra.toSubmodule 𝒜 := by
          intro i
          calc
            V ⟨i.val, by omega⟩ ≤ V ⟨s, by omega⟩ :=
              hV.mono (by omega) (by omega) (Nat.lt_succ_iff.mp i.isLt)
            _ = Subalgebra.toSubmodule 𝒜 := hVsEqAlg
        let fBlock : A →ₗ[ℂ] ∀ a : Fin D.numBlocks, Matrix (Fin (D.beta a)) (Fin (D.beta a)) ℂ :=
          LinearMap.pi D.toBlock
        have hsLePi : s ≤ starLambda
            (∀ a : Fin D.numBlocks, Matrix (Fin (D.beta a)) (Fin (D.beta a)) ℂ) :=
          starLambda_le_of_linear_star_inj (Subalgebra.toSubmodule 𝒜) fBlock
            (funext fun a => D.toBlock_one a)
            (fun X _ => funext fun a => D.toBlock_conjTranspose a X)
            (fun X hX Y hY => funext fun a => D.toBlock_mul a hX hY)
            (fun X hX Y hY hEq => D.inj_on_alg hX hY (fun a => congrFun hEq a))
            hVprefix hVprefixSub
        have hPiLe := starLambda_pi_add_one_le D.numBlocks_pos
          (fun a => Matrix (Fin (D.beta a)) (Fin (D.beta a)) ℂ)
        have hSumIH : (∑ a : Fin D.numBlocks,
            (starLambda (Matrix (Fin (D.beta a)) (Fin (D.beta a)) ℂ) + 1)) ≤
            ∑ a : Fin D.numBlocks, starPot (D.beta a) :=
          Finset.sum_le_sum fun a _ => ih (D.beta a) (D.beta_lt a) (D.beta_pos a)
        have hsAddOne : s + 1 ≤ ∑ a : Fin D.numBlocks, starPot (D.beta a) :=
          le_trans (Nat.add_le_add_right hsLePi 1) (le_trans hPiLe hSumIH)
        have hSumBetaLe : (∑ a : Fin D.numBlocks, D.beta a) ≤ m := by
          calc
            (∑ a : Fin D.numBlocks, D.beta a) ≤
                ∑ a : Fin D.numBlocks, D.alpha a * D.beta a := by
              refine Finset.sum_le_sum fun a _ => ?_
              calc
                D.beta a = 1 * D.beta a := (one_mul _).symm
                _ ≤ D.alpha a * D.beta a := Nat.mul_le_mul_right _ (D.alpha_pos a)
            _ = m := D.sum_alpha_mul_beta
        -- Case split on whether some block has `m < 2 * D.beta a₀`
        by_cases hBig : ∃ a₀ : Fin D.numBlocks, m < 2 * D.beta a₀
        · rcases hBig with ⟨a₀, ha₀Big⟩
          obtain ⟨e, heOrth, heMem𝒜⟩ := D.orthonormal_outer_of_gt_half a₀ ha₀Big
          have heMemVs1 : ∀ u v : Fin (D.beta a₀), outerMat (e u) (e v) ∈ V ⟨s + 1, by omega⟩ := by
            intro u v
            have hInVs : outerMat (e u) (e v) ∈ V ⟨s, by omega⟩ := hVsEqAlg.symm ▸ heMem𝒜 u v
            exact (le_of_lt (hV.strict_mono s hsLtEll)) hInVs
          have hPowTop : subspacePow (V ⟨s + 1, by omega⟩) (2 * (m - D.beta a₀)) = ⊤ :=
            subspacePow_two_sub_eq_top_of_orthonormal_outer hm2
              (D.beta_pos a₀) (D.beta_lt a₀)
              (hV.one_mem ⟨s + 1, by omega⟩)
              (fun X hX => hV.star_closed ⟨s + 1, by omega⟩ hX)
              hsSuccTop heOrth heMemVs1
          let cStep : ℕ := 1 + Nat.clog 2 (m - D.beta a₀)
          have hEllBound : ℓ ≤ s + 1 + cStep := by
            by_contra hGt
            have hLeEll : (s + 1) + cStep ≤ ℓ := by omega
            have hTopAt : V ⟨(s + 1) + cStep, by omega⟩ = ⊤ := by
              rw [eq_top_iff, ← hPowTop]
              refine le_trans (subspacePow_mono_step (hV.one_mem ⟨s + 1, by omega⟩) ?_)
                (hV.pow_two_le (s + 1) cStep hLeEll)
              dsimp [cStep]
              rw [pow_add, pow_one]
              exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) _)
            have hLtNext : V ⟨(s + 1) + cStep, by omega⟩ < V ⟨(s + 1) + cStep + 1, by omega⟩ :=
              hV.strict_mono ((s + 1) + cStep) (by omega)
            rw [hTopAt] at hLtNext
            exact not_top_lt hLtNext
          -- Sum over `a ≠ a₀` is nonempty since `D.beta a₀ < m` and `D.alpha a₀ = 1`
          have hAlpha0Eq1 : D.alpha a₀ = 1 := by
            have hTermLe : D.alpha a₀ * D.beta a₀ ≤ m := by
              calc
                D.alpha a₀ * D.beta a₀ ≤ ∑ b : Fin D.numBlocks, D.alpha b * D.beta b :=
                  Finset.single_le_sum (f := fun b => D.alpha b * D.beta b)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀)
                _ = m := D.sum_alpha_mul_beta
            have hPosA := D.alpha_pos a₀
            nlinarith
          let restSet : Finset (Fin D.numBlocks) := Finset.univ.erase a₀
          have hRestSumAlphaBeta :
              ∑ a ∈ restSet, D.alpha a * D.beta a = m - D.beta a₀ := by
            dsimp [restSet]
            have hSplit := Finset.add_sum_erase Finset.univ
              (fun a => D.alpha a * D.beta a) (Finset.mem_univ a₀)
            rw [D.sum_alpha_mul_beta, hAlpha0Eq1, one_mul] at hSplit
            have hLtB := D.beta_lt a₀
            omega
          have hRestNonempty : restSet.Nonempty := by
            by_contra hEmp
            rw [Finset.not_nonempty_iff_eq_empty] at hEmp
            have hPosSub : 1 ≤ m - D.beta a₀ := Nat.sub_pos_of_lt (D.beta_lt a₀)
            have hZ : m - D.beta a₀ = 0 := by
              rw [← hRestSumAlphaBeta, hEmp]; simp
            omega
          have hRestBetaPos : 1 ≤ ∑ a ∈ restSet, D.beta a := by
            rcases hRestNonempty with ⟨a₁, ha₁⟩
            exact le_trans (D.beta_pos a₁)
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha₁)
          have hRestBetaLe : ∑ a ∈ restSet, D.beta a ≤ m - D.beta a₀ := by
            rw [← hRestSumAlphaBeta]
            refine Finset.sum_le_sum fun a _ => ?_
            calc
              D.beta a = 1 * D.beta a := (one_mul _).symm
              _ ≤ D.alpha a * D.beta a := Nat.mul_le_mul_right _ (D.alpha_pos a)
          have hRestPotLe : ∑ a ∈ restSet, starPot (D.beta a) ≤ starPot (m - D.beta a₀) := by
            let rl : List ℕ := restSet.toList.map D.beta
            have hrlNe : rl ≠ [] := by
              dsimp [rl]
              intro hNil
              rcases hRestNonempty with ⟨a₁, ha₁⟩
              have hMemList : a₁ ∈ restSet.toList := Finset.mem_toList.mpr ha₁
              have : D.beta a₁ ∈ ([] : List ℕ) := hNil ▸ List.mem_map_of_mem hMemList
              simp at this
            have hrlPos : ∀ x ∈ rl, 1 ≤ x := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
              exact D.beta_pos a
            have hSumEq1 : (rl.map starPot).sum = ∑ a ∈ restSet, starPot (D.beta a) := by
              dsimp [rl]
              rw [List.map_map]
              exact list_sum_map_toList restSet (starPot ∘ D.beta)
            have hSumEq2 : rl.sum = ∑ a ∈ restSet, D.beta a :=
              list_sum_map_toList restSet D.beta
            calc
              ∑ a ∈ restSet, starPot (D.beta a) = (rl.map starPot).sum := hSumEq1.symm
              _ ≤ starPot rl.sum := sum_list_starPot_le hrlNe hrlPos
              _ = starPot (∑ a ∈ restSet, D.beta a) := by rw [hSumEq2]
              _ ≤ starPot (m - D.beta a₀) := starPot_mono hRestBetaPos hRestBetaLe
          have hTotalPotLe : ∑ a : Fin D.numBlocks, starPot (D.beta a) ≤
              starPot (D.beta a₀) + starPot (m - D.beta a₀) := by
            rw [← Finset.add_sum_erase Finset.univ (fun a => starPot (D.beta a))
              (Finset.mem_univ a₀)]
            exact Nat.add_le_add_left hRestPotLe _
          let b₀ := D.beta a₀
          let d₀ := m - b₀
          have hd₀Pos : 1 ≤ d₀ := by have := D.beta_lt a₀; omega
          have hClogDleSq : Nat.clog 2 d₀ ≤ Nat.clog 2 (d₀ ^ 2) :=
            Nat.clog_mono_right _ (by nlinarith : d₀ ≤ d₀ ^ 2)
          have hClogMleB : Nat.clog 2 (m ^ 2) ≤ Nat.clog 2 (b₀ ^ 2) + 2 := by
            rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
            have hmLe2b : m ≤ 2 * b₀ := by omega
            calc
              m ^ 2 ≤ (2 * b₀) ^ 2 := Nat.pow_le_pow_left hmLe2b 2
              _ = 2 ^ 2 * b₀ ^ 2 := by ring
              _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 (b₀ ^ 2) :=
                  Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)
              _ = 2 ^ (Nat.clog 2 (b₀ ^ 2) + 2) := by rw [← pow_add]; ring_nf
          have hLb := clog_sq_le_four_mul_sub_four (D.beta_pos a₀)
          have hLd := clog_sq_le_four_mul_sub_four hd₀Pos
          have hLm := clog_sq_le_four_mul_sub_four hm
          have hbLtM : b₀ < m := D.beta_lt a₀
          have hArithA : starPot b₀ + starPot d₀ + 1 + cStep ≤ starPot m := by
            unfold starPot
            dsimp [cStep, b₀, d₀] at hClogDleSq hClogMleB hLb hLd ⊢
            omega
          change ℓ + 1 ≤ starPot m
          change starPot b₀ + starPot d₀ + 1 + cStep ≤ starPot m at hArithA
          dsimp [b₀, d₀] at hArithA
          omega
        · push Not at hBig
          let cStep : ℕ := Nat.clog 2 (m ^ 2)
          have hEllBound : ℓ ≤ s + 1 + cStep := by
            by_contra hGt
            have hLeEll : (s + 1) + cStep ≤ ℓ := by omega
            have hPowTop : subspacePow (V ⟨s + 1, by omega⟩) (Module.finrank ℂ A) = ⊤ := by
              rw [subspacePow_finrank_eq_adjoin (hV.one_mem ⟨s + 1, by omega⟩)]
              exact hsSuccTop
            have hDimA : Module.finrank ℂ A = m ^ 2 := by
              dsimp [A]; simp [Module.finrank_matrix, sq]
            have hTopAt : V ⟨(s + 1) + cStep, by omega⟩ = ⊤ := by
              rw [eq_top_iff, ← hPowTop, hDimA]
              exact le_trans (subspacePow_mono_step (hV.one_mem ⟨s + 1, by omega⟩)
                (Nat.le_pow_clog (by decide : 1 < 2) _))
                (hV.pow_two_le (s + 1) cStep hLeEll)
            have hLtNext : V ⟨(s + 1) + cStep, by omega⟩ < V ⟨(s + 1) + cStep + 1, by omega⟩ :=
              hV.strict_mono ((s + 1) + cStep) (by omega)
            rw [hTopAt] at hLtNext
            exact not_top_lt hLtNext
          let a0 : Fin D.numBlocks := ⟨0, D.numBlocks_pos⟩
          let restIdx : List (Fin D.numBlocks) := (Finset.univ.erase a0).toList
          let padOnes : List ℕ := List.replicate (m - ∑ a : Fin D.numBlocks, D.beta a) 1
          let restList : List ℕ := restIdx.map D.beta ++ padOnes
          have hAcc1 : 1 ≤ D.beta a0 := D.beta_pos a0
          have hAcc2 : 2 * D.beta a0 ≤ m := hBig a0
          have hRestValid : ∀ b ∈ restList, 1 ≤ b ∧ 2 * b ≤ m := by
            intro b hb
            rcases List.mem_append.mp hb with hInMap | hInPad
            · rcases List.mem_map.mp hInMap with ⟨a, _, rfl⟩
              exact ⟨D.beta_pos a, hBig a⟩
            · have hb1 : b = 1 := List.eq_of_mem_replicate hInPad
              subst hb1; exact ⟨le_rfl, hm2⟩
          have hRestSumEq : D.beta a0 + restList.sum = m := by
            dsimp [restList, restIdx, padOnes]
            rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
              list_sum_map_toList (Finset.univ.erase a0) D.beta]
            have hSplit := Finset.add_sum_erase Finset.univ D.beta (Finset.mem_univ a0)
            omega
          have hWalk := starPot_walk_le_half restList (D.beta a0) hAcc1 hAcc2 hRestValid hRestSumEq
          have hSumPotLe : ∑ a : Fin D.numBlocks, starPot (D.beta a) ≤
              starPot (D.beta a0) + (restList.map starPot).sum := by
            dsimp [restList, restIdx]
            rw [List.map_append, List.sum_append, List.map_map]
            have hToList : ((Finset.univ.erase a0).toList.map (starPot ∘ D.beta)).sum =
                ∑ a ∈ Finset.univ.erase a0, starPot (D.beta a) :=
              list_sum_map_toList (Finset.univ.erase a0) (starPot ∘ D.beta)
            rw [hToList, ← add_assoc,
              Finset.add_sum_erase Finset.univ (fun a => starPot (D.beta a)) (Finset.mem_univ a0)]
            exact Nat.le_add_right _ _
          dsimp [cStep] at hEllBound
          change ℓ + 1 ≤ starPot m
          omega

/-- Main linear bound on `*-`subspace squaring sequences in `Mat_m(ℂ)`:
for every `m ≥ 1`, `starLambda (Matrix (Fin m) (Fin m) ℂ) ≤ 6 * (m - 1)`. -/
theorem starLambda_matrix_le {m : ℕ} (hm : 1 ≤ m) :
    starLambda (Matrix (Fin m) (Fin m) ℂ) ≤ 6 * (m - 1) := by
  have hPot := starLambda_matrix_add_one_le_starPot hm
  have hL := clog_sq_le_four_mul_sub_four hm
  unfold starPot at hPot
  omega
