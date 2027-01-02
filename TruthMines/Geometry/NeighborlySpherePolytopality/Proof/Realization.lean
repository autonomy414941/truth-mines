module

public import TruthMines.Geometry.NeighborlySpherePolytopality.Statement
import TruthMines.Geometry.NeighborlySpherePolytopality.Proof.Data
import TruthMines.Geometry.NeighborlySpherePolytopality.Proof.Combinatorics
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# 4D Convex Geometry and Polytopal Realization of Firsching's Neighborly 3-Sphere `F374225`

Combines the general 4D convex hull, determinant, and supporting-hyperplane geometry with the
single-pass kernel verification over all `495 = C(12, 4)` four-tuples (covering all `792 = C(12, 5)`
five-point orientations) and proves `firschingF374225Polytopality_proof`.
-/

open scoped BigOperators Matrix

namespace TruthMines.Geometry.NeighborlySpherePolytopality

/-! ### Hyperplanes and supporting hyperplanes in `ℝ^4` -/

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


/-! ### Single-pass kernel check over all 495 four-tuples (covering all 792 five-tuples) -/

/-- Computable per-quadruplet kernel check: computes the 4D cross-product normal `n` once per
4-tuple `(a, b, c, d)` and checks both non-vanishing on all 8 other vertices (hence all 792
5-point orientations are nonzero) and exact one-sidedness iff `(a, b, c, d) ∈ f374225FacetTuples`. -/
def checkQuadKernel (a b c d : Fin 12) : Bool :=
  let n := facetNormalInt a b c d
  let pa := f374225IntPoint a
  let others := (List.finRange 12).filter (fun v ↦ v != a && v != b && v != c && v != d)
  let vals := others.map (fun v ↦ dot4 n (f374225IntPoint v - pa))
  let allNz := vals.all (fun z ↦ z != 0)
  let allPos := vals.all (fun z ↦ decide (0 < z))
  let allNeg := vals.all (fun z ↦ decide (z < 0))
  allNz && ((allPos || allNeg) == (f374225FacetTuples.contains (a, b, c, d)))

private lemma checkQuadKernel_all :
    ∀ a : Fin 12, ∀ b : Fin 12, a < b → ∀ c : Fin 12, b < c → ∀ d : Fin 12, c < d →
      checkQuadKernel a b c d = true := by
  decide

private lemma checkQuadKernel_spec {a b c d : Fin 12} (h : checkQuadKernel a b c d = true) :
    (∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v ≠ 0) ∧
    (((∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → 0 < sideValInt a b c d v) ∨
      (∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v < 0)) ↔
      (a, b, c, d) ∈ f374225FacetTuples) := by
  unfold checkQuadKernel at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hNz, hIff⟩ := h
  rw [beq_iff_eq] at hIff
  have hmem_others : ∀ v : Fin 12,
      v ∈ (List.finRange 12).filter (fun w ↦ w != a && w != b && w != c && w != d) ↔
        v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := by
    intro v
    simp [List.mem_filter, List.mem_finRange, and_assoc]
  have hNz' : ∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v ≠ 0 := by
    intro v hva hvb hvc hvd
    rw [List.all_eq_true] at hNz
    have hv_in := (hmem_others v).mpr ⟨hva, hvb, hvc, hvd⟩
    have hval := hNz (sideValInt a b c d v) (List.mem_map_of_mem hv_in)
    simpa [sideValInt] using hval
  have hPos_iff :
      (((List.finRange 12).filter (fun w ↦ w != a && w != b && w != c && w != d)).map
          (fun v ↦ dot4 (facetNormalInt a b c d) (f374225IntPoint v - f374225IntPoint a))).all
        (fun z ↦ decide (0 < z)) = true ↔
      ∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → 0 < sideValInt a b c d v := by
    rw [List.all_eq_true]
    constructor
    · intro hp v hva hvb hvc hvd
      have hv_in := (hmem_others v).mpr ⟨hva, hvb, hvc, hvd⟩
      exact of_decide_eq_true (hp _ (List.mem_map_of_mem hv_in))
    · intro hp z hz
      rw [List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hmem_others v).mp hv
      exact decide_eq_true (hp v hva hvb hvc hvd)
  have hNeg_iff :
      (((List.finRange 12).filter (fun w ↦ w != a && w != b && w != c && w != d)).map
          (fun v ↦ dot4 (facetNormalInt a b c d) (f374225IntPoint v - f374225IntPoint a))).all
        (fun z ↦ decide (z < 0)) = true ↔
      ∀ v : Fin 12, v ≠ a → v ≠ b → v ≠ c → v ≠ d → sideValInt a b c d v < 0 := by
    rw [List.all_eq_true]
    constructor
    · intro hn v hva hvb hvc hvd
      have hv_in := (hmem_others v).mpr ⟨hva, hvb, hvc, hvd⟩
      exact of_decide_eq_true (hn _ (List.mem_map_of_mem hv_in))
    · intro hn z hz
      rw [List.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hmem_others v).mp hv
      exact decide_eq_true (hn v hva hvb hvc hvd)
  refine ⟨hNz', ?_⟩
  rw [← hPos_iff, ← hNeg_iff, ← Bool.or_eq_true, hIff, List.contains_iff_mem]

lemma sideValInt_ne_zero_of_strict {a b c d v : Fin 12}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) :
    sideValInt a b c d v ≠ 0 :=
  (checkQuadKernel_spec (checkQuadKernel_all a b hab c hbc d hcd)).1 v hva hvb hvc hvd

/-! ### Requirement (a): Strict general position and full 4-dimensionality -/

/-- All `792 = C(12, 5)` strictly increasing 5-tuples have nonzero affine orientation determinant. -/
theorem f374225_orient5_ne_zero :
    ∀ a b c d e : Fin 12, a < b → b < c → c < d → d < e →
      orient5 f374225Point a b c d e ≠ 0 := by
  intro a b c d e hab hbc hcd hde
  rw [orient5_f374225Point_eq_intCast, ← sideValInt_eq_orient5]
  have hne : sideValInt a b c d e ≠ 0 :=
    sideValInt_ne_zero_of_strict hab hbc hcd
      (ne_of_gt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde))
      (ne_of_gt (lt_trans (lt_trans hbc hcd) hde))
      (ne_of_gt (lt_trans hcd hde))
      (ne_of_gt hde)
  exact Int.cast_ne_zero.mpr hne

/-- The 12 vertices of the realization are pairwise distinct. -/
theorem f374225Point_injective : Function.Injective f374225Point :=
  injective_of_general_position f374225_orient5_ne_zero

/-- Every 5-element subset of the 12 vertices is affinely independent (non-coplanar). -/
theorem f374225_affineIndependent_five :
    ∀ S : Finset (Fin 12), S.card = 5 → AffineIndependent ℝ (fun i : S ↦ f374225Point i) :=
  fun _ hS ↦ affineIndependent_five_of_general_position f374225_orient5_ne_zero hS

/-- Every 4-element subset of the 12 vertices is affinely independent (spans a unique hyperplane). -/
theorem f374225_affineIndependent_four :
    ∀ F : Finset (Fin 12), F.card = 4 → AffineIndependent ℝ (fun i : F ↦ f374225Point i) :=
  fun _ hF ↦ affineIndependent_four_of_general_position f374225_orient5_ne_zero hF

/-- Every nontrivial affine hyperplane in `ℝ^4` contains at most `4` of the 12 vertices. -/
theorem f374225_hyperplane_card_le_four :
    ∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 →
      (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card ≤ 4 :=
  hyperplane_card_le_four_of_general_position f374225_orient5_ne_zero

/-- `f374225Polytope` is full-dimensional in `ℝ^4` (`affineSpan ℝ f374225Polytope = ⊤`). -/
theorem f374225_full_dimensional : affineSpan ℝ f374225Polytope = ⊤ := by
  let q : Fin 5 → (Fin 4 → ℝ) :=
    ![f374225Point 0, f374225Point 1, f374225Point 2, f374225Point 3, f374225Point 4]
  have hdet : det4 (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) (q 4 - q 0) ≠ 0 :=
    f374225_orient5_ne_zero 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have htop : affineSpan ℝ (Set.range q) = ⊤ := affineSpan_five_eq_top_of_det4_ne_zero q hdet
  have hsub : Set.range q ⊆ f374225Polytope := by
    rintro _ ⟨k, rfl⟩
    refine subset_convexHull ℝ (Set.range f374225Point) ?_
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  exact top_unique (htop ▸ affineSpan_mono ℝ hsub)

/-! ### Real hyperplane functionals from exact integer facet normals -/

/-- Real linear functional induced by `facetNormalInt a b c d`. -/
def facetNormalLinear (a b c d : Fin 12) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  dotLinear (fun k ↦ (facetNormalInt a b c d k : ℝ))

/-- Hyperplane level `⟨n_{a,b,c,d}, p(a)⟩ ∈ ℝ`. -/
def facetLevel (a b c d : Fin 12) : ℝ :=
  facetNormalLinear a b c d (f374225Point a)

lemma facetNormalLinear_eq_cross4 (a b c d : Fin 12) (x : Fin 4 → ℝ) :
    facetNormalLinear a b c d x =
      dot4 (cross4 (f374225Point b - f374225Point a)
                   (f374225Point c - f374225Point a)
                   (f374225Point d - f374225Point a)) x := by
  have hsub : ∀ i j : Fin 12,
      f374225Point i - f374225Point j =
        fun k ↦ ((f374225IntPoint i - f374225IntPoint j) k : ℝ) := by
    intro i j; ext k; simp [f374225Point]
  simp only [facetNormalLinear, dotLinear_apply, facetNormalInt]
  rw [hsub, hsub, hsub]
  have hc : ∀ k : Fin 4,
      cross4 (fun j ↦ ((f374225IntPoint b - f374225IntPoint a) j : ℝ))
             (fun j ↦ ((f374225IntPoint c - f374225IntPoint a) j : ℝ))
             (fun j ↦ ((f374225IntPoint d - f374225IntPoint a) j : ℝ)) k =
      ((cross4 (f374225IntPoint b - f374225IntPoint a)
               (f374225IntPoint c - f374225IntPoint a)
               (f374225IntPoint d - f374225IntPoint a) k : ℤ) : ℝ) :=
    cross4_intCast _ _ _
  unfold dot4
  rw [hc 0, hc 1, hc 2, hc 3]

lemma facetNormalLinear_sub_level (a b c d v : Fin 12) :
    facetNormalLinear a b c d (f374225Point v) - facetLevel a b c d =
      (sideValInt a b c d v : ℝ) := by
  unfold facetLevel
  rw [← map_sub]
  have hsub : f374225Point v - f374225Point a =
      fun k ↦ ((f374225IntPoint v - f374225IntPoint a) k : ℝ) := by
    ext k; simp [f374225Point]
  rw [hsub, facetNormalLinear, dotLinear_apply, dot4_intCast]
  rfl

lemma facetNormalLinear_eq_level_on_quad {a b c d u : Fin 12}
    (hu : u ∈ ({a, b, c, d} : Finset (Fin 12))) :
    facetNormalLinear a b c d (f374225Point u) = facetLevel a b c d := by
  have hdiff : facetNormalLinear a b c d (f374225Point u) - facetLevel a b c d = 0 := by
    unfold facetLevel
    rw [← map_sub, facetNormalLinear_eq_cross4]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [sub_self]; unfold dot4; simp
    · exact dot4_cross4_left _ _ _
    · exact dot4_cross4_mid _ _ _
    · exact dot4_cross4_right _ _ _
  linarith

private lemma exists_not_mem_of_card_four {F : Finset (Fin 12)} (hF : F.card = 4) :
    ∃ v : Fin 12, v ∉ F := by
  by_contra hall
  push Not at hall
  have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 12)) ⊆ F from fun v _ ↦ hall v)
  simp [hF] at hle

/-! ### Requirement (c), part 1: Exact 4-subset one-sidedness characterization -/

/-- For every 4-element subset `F ⊆ Fin 12`, all 8 remaining vertices lie strictly on one side of
a nontrivial hyperplane through `F` if and only if `F ∈ f374225Facets`. -/
theorem f374225_fourSubset_oneSided_iff :
    ∀ F : Finset (Fin 12), F.card = 4 →
      ((∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        φ ≠ 0 ∧ (∀ u ∈ F, φ (f374225Point u) = c) ∧
        ((∀ v ∉ F, φ (f374225Point v) < c) ∨ (∀ v ∉ F, c < φ (f374225Point v)))) ↔
      F ∈ f374225Facets) := by
  intro F hF
  obtain ⟨a, b, c₀, d, hab, hbc, hcd, rfl⟩ := exists_strict_quad_of_card_four hF
  have hspec := checkQuadKernel_spec (checkQuadKernel_all a b hab c₀ hbc d hcd)
  have hnot_mem_iff : ∀ v : Fin 12,
      v ∉ ({a, b, c₀, d} : Finset (Fin 12)) ↔ v ≠ a ∧ v ≠ b ∧ v ≠ c₀ ∧ v ≠ d := by
    intro v; simp [not_or]
  constructor
  · rintro ⟨φ, c, hφ, hEq, hSide⟩
    obtain ⟨v₀, hv₀⟩ := exists_not_mem_of_card_four hF
    obtain ⟨hv0a, hv0b, hv0c, hv0d⟩ := (hnot_mem_iff v₀).mp hv₀
    have hdet : orient5 f374225Point a b c₀ d v₀ ≠ 0 := by
      rw [orient5_f374225Point_eq_intCast, ← sideValInt_eq_orient5]
      exact Int.cast_ne_zero.mpr (hspec.1 v₀ hv0a hv0b hv0c hv0d)
    obtain ⟨r, hr_ne, hr_eq⟩ := linearMap_eq_scale_cross4
      (hEq a (by simp)) (hEq b (by simp)) (hEq c₀ (by simp)) (hEq d (by simp)) hdet
    have hr0 : r ≠ 0 := hr_ne hφ
    have hval_eq : ∀ v : Fin 12, φ (f374225Point v) - c = r * (sideValInt a b c₀ d v : ℝ) := by
      intro v
      rw [hr_eq (f374225Point v), ← facetNormalLinear_eq_cross4, map_sub]
      change r * (facetNormalLinear a b c₀ d (f374225Point v) - facetLevel a b c₀ d) = _
      rw [facetNormalLinear_sub_level]
    have hmem_tuple : (a, b, c₀, d) ∈ f374225FacetTuples := by
      rw [← hspec.2]
      rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
      · rcases hSide with hLt | hGt
        · left
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hlt : φ (f374225Point v) - c < 0 := sub_neg.mpr (hLt v hv)
          rw [hval_eq v] at hlt
          have hpos_r : (0 : ℝ) < (sideValInt a b c₀ d v : ℝ) := by nlinarith
          exact_mod_cast hpos_r
        · right
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hgt : 0 < φ (f374225Point v) - c := sub_pos.mpr (hGt v hv)
          rw [hval_eq v] at hgt
          have hneg_r : (sideValInt a b c₀ d v : ℝ) < 0 := by nlinarith
          exact_mod_cast hneg_r
      · rcases hSide with hLt | hGt
        · right
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hlt : φ (f374225Point v) - c < 0 := sub_neg.mpr (hLt v hv)
          rw [hval_eq v] at hlt
          have hneg_r : (sideValInt a b c₀ d v : ℝ) < 0 := by nlinarith
          exact_mod_cast hneg_r
        · left
          intro v hva hvb hvc hvd
          have hv : v ∉ ({a, b, c₀, d} : Finset (Fin 12)) := (hnot_mem_iff v).mpr ⟨hva, hvb, hvc, hvd⟩
          have hgt : 0 < φ (f374225Point v) - c := sub_pos.mpr (hGt v hv)
          rw [hval_eq v] at hgt
          have hpos_r : (0 : ℝ) < (sideValInt a b c₀ d v : ℝ) := by nlinarith
          exact_mod_cast hpos_r
    exact (quadFinset_mem_f374225Facets_iff hab hbc hcd).mpr hmem_tuple
  · intro hmem
    have hmem_tuple : (a, b, c₀, d) ∈ f374225FacetTuples :=
      (quadFinset_mem_f374225Facets_iff hab hbc hcd).mp hmem
    have hside := hspec.2.mpr hmem_tuple
    obtain ⟨v₀, hv₀⟩ := exists_not_mem_of_card_four hF
    obtain ⟨hv0a, hv0b, hv0c, hv0d⟩ := (hnot_mem_iff v₀).mp hv₀
    have hφ_ne : facetNormalLinear a b c₀ d ≠ 0 := by
      intro h0
      have hsub := facetNormalLinear_sub_level a b c₀ d v₀
      unfold facetLevel at hsub
      rw [h0] at hsub
      simp only [LinearMap.zero_apply, sub_self] at hsub
      exact (Int.cast_ne_zero (α := ℝ)).mpr (hspec.1 v₀ hv0a hv0b hv0c hv0d) hsub.symm
    refine ⟨facetNormalLinear a b c₀ d, facetLevel a b c₀ d, hφ_ne,
      fun u hu ↦ facetNormalLinear_eq_level_on_quad hu, ?_⟩
    rcases hside with hPos | hNeg
    · right
      intro v hv
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hnot_mem_iff v).mp hv
      have hpos : (0 : ℝ) < (sideValInt a b c₀ d v : ℝ) := by exact_mod_cast hPos v hva hvb hvc hvd
      linarith [facetNormalLinear_sub_level a b c₀ d v]
    · left
      intro v hv
      obtain ⟨hva, hvb, hvc, hvd⟩ := (hnot_mem_iff v).mp hv
      have hneg : (sideValInt a b c₀ d v : ℝ) < 0 := by exact_mod_cast hNeg v hva hvb hvc hvd
      linarith [facetNormalLinear_sub_level a b c₀ d v]

/-! ### Requirement (b): Every facet is a 3-simplex facet of `P`, and extreme points = 12 vertices -/

/-- Each of the 54 facets `F ∈ f374225Facets` spans a strict supporting hyperplane `H_F` of
`f374225Polytope` with `f374225Polytope ∩ H_F = convexHull ℝ (f374225Point '' F)` and affinely
independent vertices (a 3-simplex facet). -/
theorem f374225_facet_realized {F : Finset (Fin 12)} (hF : F ∈ f374225Facets) :
    ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      IsStrictSupportingHyperplane f374225Polytope φ c ∧
      (∀ u ∈ F, φ (f374225Point u) = c) ∧
      (∀ v ∉ F, φ (f374225Point v) < c) ∧
      f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))) ∧
      AffineIndependent ℝ (fun i : F ↦ f374225Point i) := by
  have hcard : F.card = 4 := card_eq_four_of_mem_f374225Facets hF
  obtain ⟨φ₀, c₀, hφ₀, hEq₀, hSide₀⟩ := (f374225_fourSubset_oneSided_iff F hcard).mpr hF
  -- Orient `(φ, c)` so that `φ (p v) < c` for all `v ∉ F`
  have horient : ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      φ ≠ 0 ∧ (∀ u ∈ F, φ (f374225Point u) = c) ∧ (∀ v ∉ F, φ (f374225Point v) < c) := by
    rcases hSide₀ with hLt | hGt
    · exact ⟨φ₀, c₀, hφ₀, hEq₀, hLt⟩
    · refine ⟨-φ₀, -c₀, neg_ne_zero.mpr hφ₀, fun u hu ↦ by simp [hEq₀ u hu],
        fun v hv ↦ by simp [hGt v hv]⟩
  obtain ⟨φ, c, hφ, hEq, hLt⟩ := horient
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨v₀, hv₀⟩ := exists_not_mem_of_card_four hcard
  have hle : ∀ i : Fin 12, φ (f374225Point i) ≤ c := fun i ↦
    if hi : i ∈ F then le_of_eq (hEq i hi) else le_of_lt (hLt i hi)
  have hsup : IsStrictSupportingHyperplane f374225Polytope φ c :=
    ⟨⟨hφ, ⟨f374225Point u₀, subset_convexHull ℝ _ ⟨u₀, rfl⟩, hEq u₀ hu₀⟩,
      Or.inl (convexHull_le_of_forall_le hle)⟩,
     ⟨f374225Point v₀, subset_convexHull ℝ _ ⟨v₀, rfl⟩, ne_of_lt (hLt v₀ hv₀)⟩⟩
  exact ⟨φ, c, hsup, hEq, hLt, convexHull_inter_hyperplane_eq_of_lt hEq hLt,
    f374225_affineIndependent_four F hcard⟩

/-- The extreme points (vertices) of `f374225Polytope` are precisely the 12 points `f374225Point`. -/
theorem f374225_extremePoints_eq_range :
    Set.extremePoints ℝ f374225Polytope = Set.range f374225Point := by
  apply Set.Subset.antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    obtain ⟨F, hF, hiF⟩ := vertex_mem_some_facet i
    obtain ⟨φ, c, _, hEq, hLt, _, hInd⟩ := f374225_facet_realized hF
    exact mem_extremePoints_of_supported_simplex hEq hLt hInd hiF

/-! ### Requirement (c), part 2: Every nontrivial supporting hyperplane with ≥ 4 vertices is a unique facet -/

/-- Every nontrivial supporting hyperplane `H = {x | φ x = c}` of `f374225Polytope` cuts out the
exact convex hull `convexHull ℝ (f374225Point '' S_H)` of the vertex set `S_H` lying on `H`, with
`S_H.card ≤ 4`. -/
theorem f374225_supportingHyperplane_face_eq_convexHull
    (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hsup : IsSupportingHyperplane f374225Polytope φ c) :
    let S := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
    S.card ≤ 4 ∧
    hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (S : Set (Fin 12)) ∧
    f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (S : Set (Fin 12))) := by
  obtain ⟨hφ, _, hhalf⟩ := hsup
  let S : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
  have hle4 : S.card ≤ 4 := f374225_hyperplane_card_le_four φ c hφ
  have hEq : ∀ u ∈ S, φ (f374225Point u) = c := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hNe : ∀ v ∉ S, φ (f374225Point v) ≠ c := fun v hv heq ↦
    hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
  have hSide : (∀ v ∉ S, φ (f374225Point v) < c) ∨ (∀ v ∉ S, c < φ (f374225Point v)) := by
    rcases hhalf with hleP | hgeP
    · left
      intro v hv
      exact lt_of_le_of_ne (hleP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (hNe v hv)
    · right
      intro v hv
      exact lt_of_le_of_ne (hgeP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (Ne.symm (hNe v hv))
  have hInterPts : hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (S : Set (Fin 12)) := by
    ext x
    constructor
    · rintro ⟨hxH, ⟨i, rfl⟩⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxH⟩, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      exact ⟨hEq i hiS, ⟨i, rfl⟩⟩
  have hInterP : f374225Polytope ∩ hyperplane φ c =
      convexHull ℝ (f374225Point '' (S : Set (Fin 12))) := by
    rcases hSide with hLt | hGt
    · exact convexHull_inter_hyperplane_eq_of_lt hEq hLt
    · exact convexHull_inter_hyperplane_eq_of_gt hEq hGt
  exact ⟨hle4, hInterPts, hInterP⟩

/-- Every nontrivial supporting hyperplane `H = {x | φ x = c}` of `f374225Polytope` that contains at
least `4` vertices meets `Set.range f374225Point` in `f374225Point '' F` and meets
`f374225Polytope` in `convexHull ℝ (f374225Point '' F)` for a **unique** `F ∈ f374225Facets`. -/
theorem f374225_supportingHyperplane_four_vertices_unique_facet
    (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hsup : IsSupportingHyperplane f374225Polytope φ c)
    (hge4 : 4 ≤ (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card) :
    ∃! F : Finset (Fin 12),
      F ∈ f374225Facets ∧
      hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (F : Set (Fin 12)) ∧
      f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))) := by
  obtain ⟨hle4, hInterPts, hInterP⟩ := f374225_supportingHyperplane_face_eq_convexHull φ c hsup
  obtain ⟨hφ, _, hhalf⟩ := hsup
  let F : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
  have hF_card : F.card = 4 := le_antisymm hle4 hge4
  have hEq : ∀ u ∈ F, φ (f374225Point u) = c := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hNe : ∀ v ∉ F, φ (f374225Point v) ≠ c := fun v hv heq ↦
    hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
  have hSide : (∀ v ∉ F, φ (f374225Point v) < c) ∨ (∀ v ∉ F, c < φ (f374225Point v)) := by
    rcases hhalf with hleP | hgeP
    · left
      intro v hv
      exact lt_of_le_of_ne (hleP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (hNe v hv)
    · right
      intro v hv
      exact lt_of_le_of_ne (hgeP (f374225Point v) (subset_convexHull ℝ _ ⟨v, rfl⟩)) (Ne.symm (hNe v hv))
  have hF_mem : F ∈ f374225Facets :=
    (f374225_fourSubset_oneSided_iff F hF_card).mp ⟨φ, c, hφ, hEq, hSide⟩
  refine ⟨F, ⟨hF_mem, hInterPts, hInterP⟩, ?_⟩
  rintro F' ⟨_, hInterPts', _⟩
  have hImg : f374225Point '' (F' : Set (Fin 12)) = f374225Point '' (F : Set (Fin 12)) :=
    hInterPts'.symm.trans hInterPts
  have hSet : (F' : Set (Fin 12)) = (F : Set (Fin 12)) :=
    f374225Point_injective.image_injective hImg
  exact Finset.coe_injective hSet

public theorem firschingF374225Polytopality_proof : Claim.firschingF374225Polytopality := by
  refine ⟨⟨f374225IntPoint_abs_le, f374225Point_injective, f374225_affineIndependent_five,
      f374225_affineIndependent_four, f374225_hyperplane_card_le_four, f374225_full_dimensional⟩,
    ⟨fun F hF ↦ ?_, f374225_extremePoints_eq_range⟩,
    ⟨f374225_fourSubset_oneSided_iff, f374225_supportingHyperplane_face_eq_convexHull,
      f374225_supportingHyperplane_four_vertices_unique_facet⟩,
    ⟨f374225Facets_card, fun _ hF ↦ card_eq_four_of_mem_f374225Facets hF,
      f374225_two_neighborly, f374225Edges_card, ridge_in_exactly_two_facets,
      f374225Ridges_card, f374225_facet_graph_connected⟩⟩
  obtain ⟨φ, c, hsup, _, _, hInter, hInd⟩ := f374225_facet_realized hF
  exact ⟨φ, c, hsup, hInter, hInd⟩

end TruthMines.Geometry.NeighborlySpherePolytopality
