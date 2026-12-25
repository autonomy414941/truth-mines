/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.AdelicCompact
public import TruthMines.Core.NumberTheory.Automorphic.Iwasawa
public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne

/-! # Global line-parabolic times compact factorization -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix Set Filter Topology NumberField
open scoped Matrix Classical RestrictedProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K]

private theorem unitary_inv_val {F : Type*} [RCLike F] {n : ℕ} {g : Gn n F}
    (h : g.val∈Matrix.unitaryGroup (Fin n) F) :
    g⁻¹.val∈Matrix.unitaryGroup (Fin n) F := by
  have he : g=Unitary.toUnits ⟨g.val,h⟩ := Units.ext rfl
  rw [he,← map_inv]
  exact ((⟨g.val,h⟩ : Matrix.unitaryGroup (Fin n) F)⁻¹).property

private theorem real_unitary_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A∈Matrix.unitaryGroup (Fin n) ℝ) :
    A.map Complex.ofRealHom∈Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have he : (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  change A.map Complex.ofRealHom*(A.map Complex.ofRealHom)ᴴ=1
  rw [he,← Matrix.map_mul,((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA),Matrix.map_one] <;> simp

private theorem infinite_factorization_of_equiv {F : Type*} [RCLike F] {n : ℕ}
    (v : InfinitePlace K) (e : (Place.inf v).Completion ≃+* F) (i : F→+*ℂ)
    (he : ∀ x, Place.Infinity.embedding v (e.symm x)=i x)
    (hi : ∀ A : Matrix (Fin (n+1)) (Fin (n+1)) F,
      A∈Matrix.unitaryGroup (Fin (n+1)) F → A.map i∈Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (g : PlaceGL (n+1) (Place.inf v)) :
    ∃ b k : PlaceGL (n+1) (Place.inf v), g=b*k ∧
      b∈upperBorel (F:=(Place.inf v).Completion) (n+1) ∧ k∈infiniteCompactGL (n+1) v := by
  let f : PlaceGL (n+1) (Place.inf v) →* Gn (n+1) F := GeneralLinearGroup.map e.toRingHom
  let h : Gn (n+1) F →* PlaceGL (n+1) (Place.inf v) := GeneralLinearGroup.map e.symm.toRingHom
  obtain ⟨b,k,hg,hb,hk⟩ := unitary_upper (f g)
  refine ⟨h b,h k,?_,?_,?_⟩
  · rw [← map_mul,← hg]
    apply Units.ext
    ext i j
    exact (e.symm_apply_apply (g.val i j)).symm
  · apply mem_upperBorel_of_triangular
    intro i j hij
    change e.symm (b.val i j)=0
    exact (congrArg e.symm (hb hij)).trans (map_zero e.symm)
  · rw [infiniteCompactGL,Submonoid.mem_units_iff]
    constructor
    · change ((h k).val.map (Place.Infinity.embedding v))∈Matrix.unitaryGroup (Fin (n+1)) ℂ
      have heq : (h k).val.map (Place.Infinity.embedding v)=k.val.map i := by
        ext j l
        exact he (k.val j l)
      rw [heq]
      exact hi _ hk
    · rw [← map_inv]
      change ((h k⁻¹).val.map (Place.Infinity.embedding v))∈Matrix.unitaryGroup (Fin (n+1)) ℂ
      have heq : (h k⁻¹).val.map (Place.Infinity.embedding v)=k⁻¹.val.map i := by
        ext j l
        exact he (k⁻¹.val j l)
      rw [heq]
      exact hi _ (unitary_inv_val hk)

/-- Both real and complex local completions use their actual Iwasawa
factors, with the existing finite-place factorization at every finite
place. -/
theorem local_upperBorel_factorization (n : ℕ) (v : Place K)
    (g : PlaceGL (n+1) v) :
    ∃ b k : PlaceGL (n+1) v, g=b*k ∧
      b∈upperBorel (F:=v.Completion) (n+1) ∧ k∈localCompactGL (n+1) v := by
  cases v with
  | fin v =>
    obtain ⟨b,hb,k,hk,hg⟩ := finitePlace_iwasawa (n+1) v g
    exact ⟨b,k,hg,hb,hk⟩
  | inf v =>
    rcases v.isReal_or_isComplex with hv|hv
    · let e := Place.Infinity.ringEquivReal hv
      exact infinite_factorization_of_equiv v e Complex.ofRealHom
        (fun x => by rw [← Place.Infinity.coe_ringEquivReal hv]; exact congrArg Complex.ofReal (e.apply_symm_apply x))
        real_unitary_complex g
    · let e := Place.Infinity.ringEquivComplex hv
      exact infinite_factorization_of_equiv v e (RingHom.id ℂ)
        (fun x => e.apply_symm_apply x) (fun A h => by simpa using h) g

/-- Line-parabolic factorization is the immediate consequence of
the full upper-triangular factorization. -/
theorem local_lineParabolic_factorization (n : ℕ) (v : Place K)
    (g : PlaceGL (n+1) v) :
    ∃ b k : PlaceGL (n+1) v, g=b*k ∧
      b∈lineParabolic n v.Completion ∧ k∈localCompactGL (n+1) v := by
  obtain ⟨b,k,hg,hb,hk⟩ := local_upperBorel_factorization n v g
  exact ⟨b,k,hg,fun j=>hb.1 (Fin.castSucc_lt_last j),hk⟩

/-- Assemble the actual local compact factors in the restricted product.
The remaining adelic matrix has its last row on the last standard line. -/
theorem adelic_upperBorel_factorization (n : ℕ) (g : AdelicGL (n+1) K) :
    ∃ b k : AdelicGL (n+1) K, g=b*k ∧
      b∈upperBorel (F:=Adele K) (n+1) ∧ k∈adelicCompactGL (n+1) K := by
  choose b k hg hb hk using fun v : Place K =>
    local_upperBorel_factorization n v (adelicGLEval (n+1) v g)
  let kLoc : RestrictedAdelicGL (n+1) K :=
    ⟨k,Filter.Eventually.of_forall fun v => localCompactGL_le_reference (n+1) v (hk v)⟩
  let e := adelicGLRestrictedProductEquiv (n+1) K
  let kG := e.symm kLoc
  let bG := g*kG⁻¹
  have hkG (v : Place K) : adelicGLEval (n+1) v kG=k v := by
    change GeneralLinearGroup.map (Adele.eval v).toRingHom kG = k v
    rw [← adelicGLRestrictedProductEquiv_apply]
    exact congrArg (fun x : RestrictedAdelicGL (n+1) K => x v) (e.apply_symm_apply kLoc)
  have hbG (v : Place K) : adelicGLEval (n+1) v bG=b v := by
    dsimp [bG]
    rw [map_mul,map_inv,hkG,hg v,mul_inv_cancel_right]
  refine ⟨bG,kG,by dsimp [bG]; group,?_,mem_adelicCompactGL.mpr fun v => hkG v ▸ hk v⟩
  · apply mem_upperBorel_of_triangular
    intro i j hij
    ext v
    change (adelicGLEval (n+1) v bG).val i j=0
    rw [hbG]
    exact (hb v).1 hij

/-- The existing line-parabolic factorization follows by forgetting
the other triangular equations. -/
theorem adelic_lineParabolic_factorization (n : ℕ) (g : AdelicGL (n+1) K) :
    ∃ b k : AdelicGL (n+1) K, g=b*k ∧
      b∈lineParabolic n (Adele K) ∧ k∈adelicCompactGL (n+1) K := by
  obtain ⟨b,k,hg,hb,hk⟩ := adelic_upperBorel_factorization n g
  exact ⟨b,k,hg,fun j=>hb.1 (Fin.castSucc_lt_last j),hk⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
