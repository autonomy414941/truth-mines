import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import TruthMines.FirschingPolytopality.Data

/-!
# General 4D Convex Hull, Supporting Hyperplane, and Determinant Geometry

This module establishes the general finite-dimensional convex and affine geometry in `ℝ^4`
(`Fin 4 → ℝ`) directly over Mathlib's `convexHull ℝ`, `Set.extremePoints ℝ`, `AffineIndependent ℝ`,
`affineSpan ℝ`, and `Matrix.det` (with no proxies):

* exact `4 × 4` determinant bridge `det_matrix4_eq_det4`, non-singularity linear-functional
  vanishing, affine independence of 5-tuples (`affineIndependent_five_of_det4_ne_zero`), and
  full dimensionality (`affineSpan_five_eq_top_of_det4_ne_zero`);
* strict general position consequences: injectivity of `p`, affine independence of all 5- and
  4-element subsets, and hyperplane capacity (`≤ 4` vertices on any nontrivial hyperplane);
* unique normal characterization (`linearMap_eq_scale_cross4`): any linear functional constant on
  4 vertices of a general-position configuration is a scalar multiple of the 4D cross product;
* exact facet intersection `convexHull ℝ (Set.range p) ∩ hyperplane φ c = convexHull ℝ (p '' F)`
  and exact extreme point membership `p u ∈ Set.extremePoints ℝ (convexHull ℝ (Set.range p))`.
-/

open scoped BigOperators Matrix

namespace TruthMines.FirschingPolytopality

/-! ### Hyperplanes and supporting hyperplanes in `ℝ^4` -/

/-- The affine hyperplane `{x ∈ ℝ^4 | φ x = c}` defined by a linear functional `φ` and level `c`. -/
def hyperplane (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | φ x = c}

/-- A nontrivial supporting hyperplane of `P ⊆ ℝ^4`: `φ ≠ 0`, `H` meets `P`, and `P` lies in one
closed half-space of `H`. -/
def IsSupportingHyperplane (P : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  φ ≠ 0 ∧ (∃ x ∈ P, φ x = c) ∧ ((∀ x ∈ P, φ x ≤ c) ∨ (∀ x ∈ P, c ≤ φ x))

/-- A strict supporting hyperplane of `P ⊆ ℝ^4`: a supporting hyperplane that does not contain all
of `P`. -/
def IsStrictSupportingHyperplane (P : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  IsSupportingHyperplane P φ c ∧ ∃ x ∈ P, φ x ≠ c

/-- The linear functional `x ↦ dot4 n x` on `Fin 4 → ℝ`. -/
def dotLinear (n : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dot4 n x
  map_add' x y := by unfold dot4; simp only [Pi.add_apply]; ring
  map_smul' r x := by unfold dot4; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma dotLinear_apply (n x : Fin 4 → ℝ) : dotLinear n x = dot4 n x := rfl

lemma linearMap_eq_dotLinear (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) :
    φ = dotLinear (fun k ↦ φ (Pi.single k 1)) := by
  apply LinearMap.ext
  intro x
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 +
      x 2 • Pi.single 2 1 + x 3 • Pi.single 3 1 := by
    ext k
    fin_cases k <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, dotLinear_apply, dot4]
  ring

/-! ### Exact `4 × 4` determinant bridge and Cramer non-singularity -/

/-- Exact equality between Mathlib's `Matrix.det` on `4 × 4` real matrices and `det4`. -/
lemma det_matrix4_eq_det4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det = det4 (M 0) (M 1) (M 2) (M 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul, neg_one_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [hv3, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2]
  unfold det4
  ring

/-- Row-matrix built from four vectors in `ℝ^4`. -/
def rowsMatrix4 (u₀ u₁ u₂ u₃ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r c ↦ match r with
    | ⟨0, _⟩ => u₀ c
    | ⟨1, _⟩ => u₁ c
    | ⟨2, _⟩ => u₂ c
    | ⟨3, _⟩ => u₃ c

lemma det_rowsMatrix4 (u₀ u₁ u₂ u₃ : Fin 4 → ℝ) :
    (rowsMatrix4 u₀ u₁ u₂ u₃).det = det4 u₀ u₁ u₂ u₃ := by
  rw [det_matrix4_eq_det4]
  rfl

/-- If `det4 u₀ u₁ u₂ u₃ ≠ 0` and `a` is orthogonal to all four `u_k`, then `a = 0`. -/
lemma vec_eq_zero_of_dot4_eq_zero_of_det4_ne_zero {u₀ u₁ u₂ u₃ a : Fin 4 → ℝ}
    (hdet : det4 u₀ u₁ u₂ u₃ ≠ 0)
    (h0 : dot4 a u₀ = 0) (h1 : dot4 a u₁ = 0) (h2 : dot4 a u₂ = 0) (h3 : dot4 a u₃ = 0) :
    a = 0 := by
  let M := rowsMatrix4 u₀ u₁ u₂ u₃
  have hMdet : M.det ≠ 0 := by rw [det_rowsMatrix4]; exact hdet
  have hmul : M.mulVec a = 0 := by
    ext r
    fin_cases r
    · simp only [M, rowsMatrix4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
      unfold dot4 at h0; linarith
    · simp only [M, rowsMatrix4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
      unfold dot4 at h1; linarith
    · simp only [M, rowsMatrix4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
      unfold dot4 at h2; linarith
    · simp only [M, rowsMatrix4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
      unfold dot4 at h3; linarith
  have hadj := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ ↦ N.mulVec a) (Matrix.adjugate_mul M)
  rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  exact (smul_eq_zero.mp hadj.symm).resolve_left hMdet

/-- If `det4 u₀ u₁ u₂ u₃ ≠ 0` and a linear functional vanishes on all four `u_k`, then `φ = 0`. -/
lemma linearMap_eq_zero_of_apply_eq_zero_of_det4_ne_zero {u₀ u₁ u₂ u₃ : Fin 4 → ℝ}
    {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} (hdet : det4 u₀ u₁ u₂ u₃ ≠ 0)
    (h0 : φ u₀ = 0) (h1 : φ u₁ = 0) (h2 : φ u₂ = 0) (h3 : φ u₃ = 0) :
    φ = 0 := by
  let a : Fin 4 → ℝ := fun k ↦ φ (Pi.single k 1)
  have hφ : φ = dotLinear a := linearMap_eq_dotLinear φ
  rw [hφ] at h0 h1 h2 h3 ⊢
  have ha : a = 0 := vec_eq_zero_of_dot4_eq_zero_of_det4_ne_zero hdet h0 h1 h2 h3
  rw [ha]
  ext x
  simp [dotLinear, dot4]

/-- If `det4 u₀ u₁ u₂ u₃ ≠ 0`, then `u₀, u₁, u₂, u₃` are linearly independent. -/
lemma vec_eq_zero_of_linComb_eq_zero_of_det4_ne_zero {u₀ u₁ u₂ u₃ w : Fin 4 → ℝ}
    (hdet : det4 u₀ u₁ u₂ u₃ ≠ 0)
    (hcomb : w 0 • u₀ + w 1 • u₁ + w 2 • u₂ + w 3 • u₃ = 0) :
    w = 0 := by
  let M := (rowsMatrix4 u₀ u₁ u₂ u₃)ᵀ
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, det_rowsMatrix4]
    exact hdet
  have hmul : M.mulVec w = 0 := by
    ext k
    have hk := congrFun hcomb k
    simp only [M, Matrix.transpose_apply, rowsMatrix4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.zero_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    linarith
  have hadj := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ ↦ N.mulVec w) (Matrix.adjugate_mul M)
  rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  exact (smul_eq_zero.mp hadj.symm).resolve_left hMdet

/-- Five points in `ℝ^4` whose edge-difference `det4` is nonzero are affinely independent. -/
lemma affineIndependent_five_of_det4_ne_zero (q : Fin 5 → (Fin 4 → ℝ))
    (hdet : det4 (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) (q 4 - q 0) ≠ 0) :
    AffineIndependent ℝ q := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ q (0 : Fin 5)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let w : Fin 4 → ℝ := fun k ↦ g ⟨k.succ, Fin.succ_ne_zero k⟩
  have hsum :
      w 0 • (q 1 - q 0) + w 1 • (q 2 - q 0) + w 2 • (q 3 - q 0) + w 3 • (q 4 - q 0) = 0 := by
    have heq :
        (∑ i : {i : Fin 5 // i ≠ 0}, g i • (q i -ᵥ q 0)) =
        w 0 • (q 1 - q 0) + w 1 • (q 2 - q 0) + w 2 • (q 3 - q 0) + w 3 • (q 4 - q 0) := by
      let e : Fin 4 ≃ {i : Fin 5 // i ≠ 0} :=
        { toFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
          invFun := fun i ↦ i.1.pred i.2
          left_inv := fun k ↦ Fin.pred_succ k
          right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
      rw [← Equiv.sum_comp e, Fin.sum_univ_four]
      rfl
    rw [← heq]
    exact hg
  have hw0 : w = 0 := vec_eq_zero_of_linComb_eq_zero_of_det4_ne_zero hdet hsum
  intro i
  have hpred : (⟨(i.1.pred i.2).succ, Fin.succ_ne_zero _⟩ : {j : Fin 5 // j ≠ 0}) = i :=
    Subtype.ext (Fin.succ_pred i.1 i.2)
  rw [← hpred]
  exact congrFun hw0 (i.1.pred i.2)

/-- Five points in `ℝ^4` with nonzero `det4` span all of `ℝ^4` affinely (`affineSpan = ⊤`). -/
lemma affineSpan_five_eq_top_of_det4_ne_zero (q : Fin 5 → (Fin 4 → ℝ))
    (hdet : det4 (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) (q 4 - q 0) ≠ 0) :
    affineSpan ℝ (Set.range q) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let M := (rowsMatrix4 (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) (q 4 - q 0))ᵀ
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, det_rowsMatrix4]
    exact hdet
  let w : Fin 4 → ℝ := (M.det)⁻¹ • M.adjugate.mulVec (x - q 0)
  have hMw : M.mulVec w = x - q 0 := by
    dsimp only [w]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hMdet, one_smul]
  let W : Fin 5 → ℝ := fun i ↦
    match i with
    | ⟨0, _⟩ => 1 - w 0 - w 1 - w 2 - w 3
    | ⟨1, _⟩ => w 0
    | ⟨2, _⟩ => w 1
    | ⟨3, _⟩ => w 2
    | ⟨4, _⟩ => w 3
  have hWsum : ∑ i : Fin 5, W i = 1 := by
    rw [Fin.sum_univ_five]
    dsimp only [W]
    ring
  have hx_eq : Finset.univ.affineCombination ℝ q W = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hWsum, Fin.sum_univ_five]
    ext k
    have hMwk := congrFun hMw k
    simp only [M, Matrix.transpose_apply, rowsMatrix4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.sub_apply] at hMwk
    simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [← hx_eq]
  exact affineCombination_mem_affineSpan hWsum q

/-! ### Strict general position consequences on `Fin 12` -/

/-- If every strictly increasing 5-tuple of `p : Fin 12 → (Fin 4 → ℝ)` has nonzero `orient5`, then
every 5-element subset of `Fin 12` is affinely independent. -/
lemma affineIndependent_five_of_general_position {p : Fin 12 → (Fin 4 → ℝ)}
    (hgp : ∀ a b c d e : Fin 12, a < b → b < c → c < d → d < e → orient5 p a b c d e ≠ 0)
    {S : Finset (Fin 12)} (hS : S.card = 5) :
    AffineIndependent ℝ (fun i : S ↦ p i) := by
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, rfl⟩ := exists_strict_quint_of_card_five hS
  let q : Fin 5 → (Fin 4 → ℝ) := ![p a, p b, p c, p d, p e]
  have hq_ind : AffineIndependent ℝ q :=
    affineIndependent_five_of_det4_ne_zero q (hgp a b c d e hab hbc hcd hde)
  let idx : Fin 5 → ({a, b, c, d, e} : Finset (Fin 12)) := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨a, by simp⟩
    | ⟨1, _⟩ => ⟨b, by simp⟩
    | ⟨2, _⟩ => ⟨c, by simp⟩
    | ⟨3, _⟩ => ⟨d, by simp⟩
    | ⟨4, _⟩ => ⟨e, by simp⟩
  have hidx_surj : Function.Surjective idx := by
    rintro ⟨v, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ heq
    have hv := congrArg Subtype.val heq
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [idx] at hv <;> first | rfl | omega
  let eqv : ({a, b, c, d, e} : Finset (Fin 12)) ≃ Fin 5 :=
    (Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩).symm
  have hcomp : (fun i : ({a, b, c, d, e} : Finset (Fin 12)) ↦ p i) = q ∘ eqv := by
    funext i
    have hinv : idx (eqv i) = i := Equiv.ofBijective_apply_symm_apply idx ⟨hidx_inj, hidx_surj⟩ i
    have hq_idx : ∀ k : Fin 5, q k = p (idx k) := by
      intro k; fin_cases k <;> rfl
    rw [Function.comp_apply, hq_idx, hinv]
  rw [hcomp]
  exact hq_ind.comp_embedding eqv.toEmbedding

/-- Under strict general position on `Fin 12`, every 4-element subset is affinely independent. -/
lemma affineIndependent_four_of_general_position {p : Fin 12 → (Fin 4 → ℝ)}
    (hgp : ∀ a b c d e : Fin 12, a < b → b < c → c < d → d < e → orient5 p a b c d e ≠ 0)
    {F : Finset (Fin 12)} (hF : F.card = 4) :
    AffineIndependent ℝ (fun i : F ↦ p i) := by
  have hex : ∃ v : Fin 12, v ∉ F := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 12)) ⊆ F := fun v _ ↦ hall v
    have hle := Finset.card_le_card hsub
    simp [hF] at hle
  obtain ⟨v, hv⟩ := hex
  have hS : (insert v F).card = 5 := by
    rw [Finset.card_insert_of_notMem hv, hF]
  have h5 := affineIndependent_five_of_general_position hgp hS
  let emb : F ↪ (insert v F : Finset (Fin 12)) :=
    ⟨fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
     fun i j hij ↦ Subtype.ext (congrArg (Subtype.val (p := fun x ↦ x ∈ insert v F)) hij)⟩
  exact h5.comp_embedding emb

/-- Under strict general position on `Fin 12`, the realization map `p` is injective. -/
lemma injective_of_general_position {p : Fin 12 → (Fin 4 → ℝ)}
    (hgp : ∀ a b c d e : Fin 12, a < b → b < c → c < d → d < e → orient5 p a b c d e ≠ 0) :
    Function.Injective p := by
  intro i j hij
  by_contra hne
  have hex : ∃ S : Finset (Fin 12), S.card = 5 ∧ i ∈ S ∧ j ∈ S := by
    have hcard_rest : ((Finset.univ.erase i).erase j).card = 10 := by
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
      decide
    obtain ⟨T, hT_sub, hT_card⟩ :=
      Finset.exists_subset_card_eq (show 3 ≤ ((Finset.univ.erase i).erase j).card by omega)
    have hiT : i ∉ T := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub h))).1 rfl
    have hjT : j ∉ T := fun h ↦
      (Finset.mem_erase.mp (hT_sub h)).1 rfl
    refine ⟨insert i (insert j T), ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hi_jT : i ∉ insert j T := by
      simp [hne, hiT]
    rw [Finset.card_insert_of_notMem hi_jT, Finset.card_insert_of_notMem hjT, hT_card]
  obtain ⟨S, hS, hiS, hjS⟩ := hex
  have hind := affineIndependent_five_of_general_position hgp hS
  have heq_sub : (⟨i, hiS⟩ : S) = ⟨j, hjS⟩ := hind.injective hij
  exact hne (congrArg Subtype.val heq_sub)

/-- Under strict general position on `Fin 12`, every nontrivial hyperplane in `ℝ^4` contains at
most `4` vertices of `p`. -/
lemma hyperplane_card_le_four_of_general_position {p : Fin 12 → (Fin 4 → ℝ)}
    (hgp : ∀ a b c d e : Fin 12, a < b → b < c → c < d → d < e → orient5 p a b c d e ≠ 0)
    (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (hφ : φ ≠ 0) :
    (Finset.univ.filter (fun i ↦ φ (p i) = c)).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (Finset.univ.filter (fun i ↦ φ (p i) = c)).card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge5
  obtain ⟨a, b, d₁, d₂, e, hab, hbd₁, hd₁₂, hd₂e, rfl⟩ := exists_strict_quint_of_card_five hS_card
  have hon : ∀ v ∈ ({a, b, d₁, d₂, e} : Finset (Fin 12)), φ (p v) = c := fun v hv ↦
    (Finset.mem_filter.mp (hS_sub hv)).2
  have ha : φ (p a) = c := hon a (by simp)
  have hb : φ (p b - p a) = 0 := by rw [map_sub, hon b (by simp), ha, sub_self]
  have hd1 : φ (p d₁ - p a) = 0 := by rw [map_sub, hon d₁ (by simp), ha, sub_self]
  have hd2 : φ (p d₂ - p a) = 0 := by rw [map_sub, hon d₂ (by simp), ha, sub_self]
  have he : φ (p e - p a) = 0 := by rw [map_sub, hon e (by simp), ha, sub_self]
  exact hφ (linearMap_eq_zero_of_apply_eq_zero_of_det4_ne_zero
    (hgp a b d₁ d₂ e hab hbd₁ hd₁₂ hd₂e) hb hd1 hd2 he)

/-- Uniqueness of the hyperplane normal up to scaling: if `φ` takes the constant value `c` on
`p(a), p(b), p(c₀), p(d)` and `orient5 p a b c₀ d v₀ ≠ 0`, then `φ x - c` is a scalar multiple
of `dot4 (cross4 (p b - p a) (p c₀ - p a) (p d - p a)) (x - p a)`. -/
lemma linearMap_eq_scale_cross4 {p : Fin 12 → (Fin 4 → ℝ)} {a b c₀ d v₀ : Fin 12}
    {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (ha : φ (p a) = c) (hb : φ (p b) = c) (hc₀ : φ (p c₀) = c) (hd : φ (p d) = c)
    (hdet : orient5 p a b c₀ d v₀ ≠ 0) :
    ∃ r : ℝ, (φ ≠ 0 → r ≠ 0) ∧
      ∀ x : Fin 4 → ℝ,
        φ x - c = r * dot4 (cross4 (p b - p a) (p c₀ - p a) (p d - p a)) (x - p a) := by
  let n := cross4 (p b - p a) (p c₀ - p a) (p d - p a)
  let r : ℝ := (φ (p v₀) - c) / orient5 p a b c₀ d v₀
  let ψ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := φ - r • dotLinear n
  have hψ_b : ψ (p b - p a) = 0 := by
    change φ (p b - p a) - r * dot4 n (p b - p a) = 0
    rw [map_sub, ha, hb, sub_self, dot4_cross4_left]; ring
  have hψ_c : ψ (p c₀ - p a) = 0 := by
    change φ (p c₀ - p a) - r * dot4 n (p c₀ - p a) = 0
    rw [map_sub, ha, hc₀, sub_self, dot4_cross4_mid]; ring
  have hψ_d : ψ (p d - p a) = 0 := by
    change φ (p d - p a) - r * dot4 n (p d - p a) = 0
    rw [map_sub, ha, hd, sub_self, dot4_cross4_right]; ring
  have hψ_v : ψ (p v₀ - p a) = 0 := by
    change φ (p v₀ - p a) - r * dot4 n (p v₀ - p a) = 0
    rw [map_sub, ha, dot4_cross4]
    change (φ (p v₀) - c) - r * orient5 p a b c₀ d v₀ = 0
    dsimp only [r]
    rw [div_mul_cancel₀ _ hdet, sub_self]
  have hψ0 : ψ = 0 :=
    linearMap_eq_zero_of_apply_eq_zero_of_det4_ne_zero hdet hψ_b hψ_c hψ_d hψ_v
  have hφ_eq : φ = r • dotLinear n := sub_eq_zero.mp hψ0
  refine ⟨r, ?_, ?_⟩
  · intro hφ hr0
    apply hφ
    rw [hφ_eq, hr0, zero_smul]
  · intro x
    have hx : φ (x - p a) = r * dot4 n (x - p a) := by
      rw [hφ_eq]
      rfl
    rw [map_sub, ha] at hx
    exact hx

/-! ### Exact convex hull intersections and extreme points -/

/-- A convex hull of a point family lies in `{x | φ x ≤ c}` whenever all generators do. -/
lemma convexHull_le_of_forall_le {m : ℕ} {p : Fin m → (Fin 4 → ℝ)}
    {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hle : ∀ i : Fin m, φ (p i) ≤ c) :
    ∀ x ∈ convexHull ℝ (Set.range p), φ x ≤ c := by
  have hconv : Convex ℝ {x : Fin 4 → ℝ | φ x ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * φ x ≤ a * c := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * φ y ≤ b * c := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hsub : Set.range p ⊆ {x : Fin 4 → ℝ | φ x ≤ c} := by
    rintro _ ⟨i, rfl⟩
    exact hle i
  exact convexHull_min hsub hconv

/-- Exact facet intersection theorem: if `φ (p u) = c` for `u ∈ F` and `φ (p v) < c` for `v ∉ F`,
then `convexHull ℝ (Set.range p) ∩ hyperplane φ c = convexHull ℝ (p '' F)`. -/
lemma convexHull_inter_hyperplane_eq_of_lt {m : ℕ} {p : Fin m → (Fin 4 → ℝ)}
    {F : Finset (Fin m)} {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hEq : ∀ u ∈ F, φ (p u) = c) (hLt : ∀ v ∉ F, φ (p v) < c) :
    convexHull ℝ (Set.range p) ∩ hyperplane φ c = convexHull ℝ (p '' (F : Set (Fin m))) := by
  classical
  have hle : ∀ i : Fin m, φ (p i) ≤ c := fun i ↦
    if hi : i ∈ F then le_of_eq (hEq i hi) else le_of_lt (hLt i hi)
  apply Set.Subset.antisymm
  · rintro x ⟨hxP, hxH⟩
    simp only [hyperplane, Set.mem_ofPred_eq] at hxH
    rw [convexHull_eq] at hxP
    rcases hxP with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, rfl⟩
    have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i :=
      Finset.centerMass_eq_of_sum_1 t z hw_sum
    rw [hcm] at hxH ⊢
    have hz_le : ∀ i ∈ t, φ (z i) ≤ c := by
      intro i hi
      rcases hz_mem i hi with ⟨k, hk⟩
      rw [← hk]
      exact hle k
    have hsum_zero : ∑ i ∈ t, w i * (c - φ (z i)) = 0 := by
      have h1 : ∑ i ∈ t, w i * (c - φ (z i)) =
          c * (∑ i ∈ t, w i) - ∑ i ∈ t, w i * φ (z i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i ∈ t, w i * φ (z i) = φ (∑ i ∈ t, w i • z i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [h1, hw_sum, mul_one, h2, hxH, sub_self]
    have hterm_zero : ∀ i ∈ t, w i * (c - φ (z i)) = 0 := by
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦
        mul_nonneg (hw_nn j hj) (sub_nonneg.mpr (hz_le j hj)))).mp hsum_zero i hi
    let s : Finset ι := t.filter (fun i ↦ w i ≠ 0)
    have hs_sub : s ⊆ t := Finset.filter_subset _ _
    have hs_sum : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset hs_sub fun i hi hns ↦ by
        simp only [s, Finset.mem_filter, hi, true_and, not_not] at hns
        exact hns
    have hs_eq : ∑ i ∈ s, w i • z i = ∑ i ∈ t, w i • z i := by
      exact Finset.sum_subset hs_sub fun i hi hns ↦ by
        simp only [s, Finset.mem_filter, hi, true_and, not_not] at hns
        rw [hns, zero_smul]
    rw [← hs_eq]
    refine (convex_convexHull ℝ (p '' (F : Set (Fin m)))).sum_mem
      (fun i hi ↦ hw_nn i (hs_sub hi)) hs_sum (fun i hi ↦ ?_)
    have hit : i ∈ t := hs_sub hi
    have hwi_ne : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hφz : φ (z i) = c := by
      have h0 := (mul_eq_zero.mp (hterm_zero i hit)).resolve_left hwi_ne
      linarith
    rcases hz_mem i hit with ⟨k, hk⟩
    rw [← hk] at hφz ⊢
    have hkF : k ∈ F := by
      by_contra hk_not
      linarith [hLt k hk_not]
    exact subset_convexHull ℝ _ ⟨k, hkF, rfl⟩
  · refine Set.subset_inter (convexHull_mono (Set.image_subset_range p _)) ?_
    have hconv : Convex ℝ (hyperplane φ c) := by
      intro x hx y hy a b _ _ hab
      simp only [hyperplane, Set.mem_ofPred_eq] at hx hy ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]
    refine convexHull_min ?_ hconv
    rintro _ ⟨u, hu, rfl⟩
    exact hEq u hu

/-- Symmetric version of `convexHull_inter_hyperplane_eq_of_lt` for the `c < φ (p v)` orientation. -/
lemma convexHull_inter_hyperplane_eq_of_gt {m : ℕ} {p : Fin m → (Fin 4 → ℝ)}
    {F : Finset (Fin m)} {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hEq : ∀ u ∈ F, φ (p u) = c) (hGt : ∀ v ∉ F, c < φ (p v)) :
    convexHull ℝ (Set.range p) ∩ hyperplane φ c = convexHull ℝ (p '' (F : Set (Fin m))) := by
  have hH : hyperplane (-φ) (-c) = hyperplane φ c := by
    ext x
    simp [hyperplane]
  rw [← hH]
  exact convexHull_inter_hyperplane_eq_of_lt
    (fun u hu ↦ by simp [hEq u hu]) (fun v hv ↦ by simp [hGt v hv])

/-- Every element of `convexHull ℝ (p '' F)` is a convex combination indexed directly by `F`. -/
lemma exists_convex_comb_of_mem_convexHull_image {m : ℕ} {p : Fin m → (Fin 4 → ℝ)}
    {F : Finset (Fin m)} {x : Fin 4 → ℝ} (hx : x ∈ convexHull ℝ (p '' (F : Set (Fin m)))) :
    ∃ α : F → ℝ, (∀ u : F, 0 ≤ α u) ∧ (∑ u : F, α u = 1) ∧ (∑ u : F, α u • p u = x) := by
  classical
  rw [convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, rfl⟩
  have hpick : ∀ i : t, ∃ u : F, p u = z i := by
    intro i
    rcases hz_mem i.1 i.2 with ⟨k, hk, heq⟩
    exact ⟨⟨k, hk⟩, heq⟩
  choose idx hidx using hpick
  let α : F → ℝ := fun u ↦ ∑ i ∈ Finset.univ.filter (fun i : t ↦ idx i = u), w i.1
  refine ⟨α, ?_, ?_, ?_⟩
  · intro u
    exact Finset.sum_nonneg fun i _ ↦ hw_nn i.1 i.2
  · dsimp only [α]
    rw [Finset.sum_fiberwise_of_maps_to (fun (i : t) _ ↦ Finset.mem_univ (idx i))]
    rw [Finset.sum_coe_sort t w]
    exact hw_sum
  · dsimp only [α]
    calc ∑ u : F, (∑ i ∈ Finset.univ.filter (fun i : t ↦ idx i = u), w i.1) • p u
        = ∑ u : F, ∑ i ∈ Finset.univ.filter (fun i : t ↦ idx i = u), w i.1 • p u := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_smul ..
      _ = ∑ u : F, ∑ i ∈ Finset.univ.filter (fun i : t ↦ idx i = u), w i.1 • z i.1 := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            have hiu : idx i = u := (Finset.mem_filter.mp hi).2
            rw [← hiu, hidx i]
      _ = ∑ i : t, w i.1 • z i.1 :=
            Finset.sum_fiberwise_of_maps_to (fun (i : t) _ ↦ Finset.mem_univ (idx i)) _
      _ = ∑ i ∈ t, w i • z i := Finset.sum_coe_sort t (fun i ↦ w i • z i)
      _ = t.centerMass w z := (Finset.centerMass_eq_of_sum_1 t z hw_sum).symm

/-- Every vertex of a strictly supported affinely independent face is an extreme point of
`convexHull ℝ (Set.range p)`. -/
lemma mem_extremePoints_of_supported_simplex {m : ℕ} {p : Fin m → (Fin 4 → ℝ)}
    {F : Finset (Fin m)} {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hEq : ∀ u ∈ F, φ (p u) = c) (hLt : ∀ v ∉ F, φ (p v) < c)
    (hInd : AffineIndependent ℝ (fun u : F ↦ p u)) {u₀ : Fin m} (hu₀ : u₀ ∈ F) :
    p u₀ ∈ Set.extremePoints ℝ (convexHull ℝ (Set.range p)) := by
  classical
  have hle : ∀ i : Fin m, φ (p i) ≤ c := fun i ↦
    if hi : i ∈ F then le_of_eq (hEq i hi) else le_of_lt (hLt i hi)
  have hP_le : ∀ x ∈ convexHull ℝ (Set.range p), φ x ≤ c := convexHull_le_of_forall_le hle
  have hInter : convexHull ℝ (Set.range p) ∩ hyperplane φ c =
      convexHull ℝ (p '' (F : Set (Fin m))) :=
    convexHull_inter_hyperplane_eq_of_lt hEq hLt
  refine ⟨subset_convexHull ℝ _ ⟨u₀, rfl⟩, ?_⟩
  intro x hxP y hyP hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hxy⟩
  have hφx_le : φ x ≤ c := hP_le x hxP
  have hφy_le : φ y ≤ c := hP_le y hyP
  have hφ_comb : a * φ x + b * φ y = c := by
    have := congrArg φ hxy
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hEq u₀ hu₀] at this
    exact this
  have h_ac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have hφx : φ x = c := by
    have h1 : b * φ y ≤ b * c := mul_le_mul_of_nonneg_left hφy_le (le_of_lt hb)
    have h2 : a * (c - φ x) ≤ 0 := by linarith
    have h3 : c - φ x ≤ 0 := by nlinarith
    linarith
  have hφy : φ y = c := by
    have h1 : b * (c - φ y) = 0 := by rw [hφx] at hφ_comb; linarith
    have h2 : c - φ y = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hb)
    linarith
  have hxF : x ∈ convexHull ℝ (p '' (F : Set (Fin m))) := hInter ▸ ⟨hxP, hφx⟩
  have hyF : y ∈ convexHull ℝ (p '' (F : Set (Fin m))) := hInter ▸ ⟨hyP, hφy⟩
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := exists_convex_comb_of_mem_convexHull_image hxF
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := exists_convex_comb_of_mem_convexHull_image hyF
  let target : F := ⟨u₀, hu₀⟩
  let δ : F → ℝ := fun u ↦ if u = target then 1 else 0
  let w : F → ℝ := fun u ↦ a * α u + b * β u
  have hw_sum : ∑ u : F, w u = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hα_sum, hβ_sum, mul_one]
    exact hab
  have hδ_sum : ∑ u : F, δ u = 1 := by
    simp [δ]
  have hw_vsub_zero :
      ∑ u : {u : F // u ≠ target}, (w u.1 - δ u.1) • (p u.1 -ᵥ p target) = 0 := by
    have hfull : ∑ u : F, (w u - δ u) • (p u - p target) = 0 := by
      have h1 : ∑ u : F, (w u - δ u) • (p u - p target) =
          (∑ u : F, w u • p u) - (∑ u : F, δ u • p u) - (∑ u : F, (w u - δ u)) • p target := by
        simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      have hLHS : ∑ u : F, w u • p u = p u₀ := by
        simp only [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hα_eq, hβ_eq]
        exact hxy
      have hRHS : ∑ u : F, δ u • p u = p u₀ := by
        simp [δ, target]
      have hsum0 : ∑ u : F, (w u - δ u) = 0 := by
        rw [Finset.sum_sub_distrib, hw_sum, hδ_sum, sub_self]
      rw [h1, hLHS, hRHS, hsum0, sub_self, zero_smul, sub_zero]
    rw [← hfull]
    have hsplit : ∑ u : F, (w u - δ u) • (p u - p target) =
        ∑ u ∈ Finset.univ.erase target, (w u - δ u) • (p u - p target) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ target)]
      simp
    rw [hsplit]
    let e : {u : F // u ≠ target} ≃ (Finset.univ.erase target : Finset F) :=
      { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.erase target)]
    exact Equiv.sum_comp e (fun u : (Finset.univ.erase target : Finset F) ↦
      (w u.1 - δ u.1) • (p u.1 - p target))
  have hlin := Fintype.linearIndependent_iff.mp
    ((affineIndependent_iff_linearIndependent_vsub ℝ (fun u : F ↦ p u) target).mp hInd)
  have hwd_zero : ∀ u : F, u ≠ target → w u = 0 := by
    intro u hu
    have h0 := hlin (fun i : {i : F // i ≠ target} ↦ w i.1 - δ i.1) hw_vsub_zero ⟨u, hu⟩
    simp only [δ, hu, ↓reduceIte, sub_zero] at h0
    exact h0
  have hα_zero : ∀ u : F, u ≠ target → α u = 0 := by
    intro u hu
    have h0 : a * α u + b * β u = 0 := hwd_zero u hu
    nlinarith [hα_nn u, hβ_nn u]
  have hα_one : α target = 1 := by
    have := Finset.sum_eq_single target (fun u _ hu ↦ hα_zero u hu)
      (fun h ↦ (h (Finset.mem_univ target)).elim)
    linarith
  rw [← hα_eq, Finset.sum_eq_single target (fun u _ hu ↦ by rw [hα_zero u hu, zero_smul])
    (fun h ↦ (h (Finset.mem_univ target)).elim), hα_one, one_smul]

end TruthMines.FirschingPolytopality
