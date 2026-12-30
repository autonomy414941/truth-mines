/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Moments
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.VolumeTensor
import Mathlib.Logic.Equiv.Prod

/-! # Special-unitary mixed-tensor invariant theory, determinant sectors

A q-fold determinant tensor inserts an unbalanced representation into
the balanced tensor power. Compression of its actual invariant Haar
projector gives the full Gram formula, and the complete invariant
space is the span of genuine delta contractions and alternating
volume tensors. The balanced Gram pseudoinverse is unchanged, with no
rank or linear-independence restriction.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open BigOperators Matrix Finset Classical MeasureTheory
open scoped Matrix InnerProductSpace
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open CompactGraph
open TruthMines.Core.NumberTheory.Transcendence.TPower
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
variable {N : ℕ}

/-- Native tensor-coordinate splitting at the boundary between two lists of legs. -/
def splitIndex (N s t : ℕ) : MultiIndex N (s+t) ≃ MultiIndex N s × MultiIndex N t :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin N))).trans
    (Equiv.sumArrowEquivProdArrow (Fin s) (Fin t) (Fin N))

/-- Separately index the mixed tensor and its added determinant slots in the balanced basis. -/
def sectorEquiv (N s q : ℕ) : PairIndex N (s+q*N) ≃ MixedIndex N (s+q*N) s × MultiIndex N (q*N) :=
  ((Equiv.refl _).prodCongr (splitIndex N s (q*N))).trans (Equiv.prodAssoc _ _ _).symm

theorem sectorEquiv_apply {s q : ℕ} (i : PairIndex N (s+q*N)) :
    sectorEquiv N s q i = ((i.1,(splitIndex N s (q*N) i.2).1),(splitIndex N s (q*N) i.2).2) := rfl

/-- Tensor a mixed vector with q genuine determinant tensors in the conjugate slots. -/
def insertion (N s q : ℕ) : Matrix (PairIndex N (s+q*N)) (MixedIndex N (s+q*N) s) ℂ :=
  Matrix.of fun i j =>
    if (sectorEquiv N s q i).1=j then blockVolume (q:=q) (sectorEquiv N s q i).2 else 0

theorem insertion_entry {s q : ℕ} (p : MixedIndex N (s+q*N) s × MultiIndex N (q*N))
    (j : MixedIndex N (s+q*N) s) :
    insertion N s q ((sectorEquiv N s q).symm p) j =
      if p.1=j then blockVolume (q:=q) p.2 else 0 := by simp [insertion]

/-- Exact scaled isometry, with scale (N!)^q even outside the stable range. -/
theorem insertion_adjoint_mul {s q : ℕ} :
    (insertion N s q)ᴴ * insertion N s q = (N.factorial:ℂ)^q •
      (1 : Matrix (MixedIndex N (s+q*N) s) (MixedIndex N (s+q*N) s) ℂ) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  have hh : (∑ p : PairIndex N (s+q*N), (insertion N s q)ᴴ i p * insertion N s q p j) =
    ∑ p : MixedIndex N (s+q*N) s × MultiIndex N (q*N),
      star (if p.1=i then blockVolume (q:=q) p.2 else 0)*
        (if p.1=j then blockVolume (q:=q) p.2 else 0) := by
    apply Fintype.sum_equiv (sectorEquiv N s q)
    intro p
    simp [insertion, Matrix.conjTranspose_apply]
  rw [hh,Fintype.sum_prod_type]
  have hrow (u : MixedIndex N (s+q*N) s) :
      (∑ t : MultiIndex N (q*N),star (if u=i then blockVolume (q:=q) t else 0)*
        (if u=j then blockVolume (q:=q) t else 0)) =
      if u=i ∧ u=j then (N.factorial:ℂ)^q else 0 := by
    have he (t : MultiIndex N (q*N)) :
        star (if u=i then blockVolume (q:=q) t else 0)*
          (if u=j then blockVolume (q:=q) t else 0) =
        if u=i ∧ u=j then star (blockVolume (q:=q) t)*blockVolume t else 0 := by
      by_cases h1:u=i
      · by_cases h2:u=j
        · rw [ite_eq_left h1,ite_eq_left h2,ite_eq_left ⟨h1,h2⟩]
        · rw [ite_eq_left h1,ite_eq_right h2,ite_eq_right (fun h => h2 h.2),mul_zero]
      · have hn : ¬ (u=i ∧ u=j) := fun h => h1 h.1
        rw [ite_eq_right h1,star_zero,zero_mul,ite_eq_right hn]
    simp_rw [he]
    by_cases h:u=i ∧ u=j
    · simp only [ite_eq_left h,blockVolume_normSquare]
    · simp only [ite_eq_right h,Finset.sum_const_zero]
  simp_rw [hrow]
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h:i=j
  · subst j
    simp
  · have hh (u : MixedIndex N (s+q*N) s) : ¬ (u=i ∧ u=j) := by
      rintro ⟨h1,h2⟩; exact h (h1.symm.trans h2)
    simp [hh,h]


theorem tmat_split {s t : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : MultiIndex N (s+t)) :
    tmat (Fin (s+t)) A i j =
      tmat (Fin s) A (splitIndex N s t i).1 (splitIndex N s t j).1 *
        tmat (Fin t) A (splitIndex N s t i).2 (splitIndex N s t j).2 := by
  simp only [tmat_apply,Fin.prod_univ_add]
  rfl

theorem balanced_split_entry {s q : ℕ} (g : SUN N) (i j : PairIndex N (s+q*N)) :
    (balancedRep N (s+q*N) g).val i j =
      (mixedRep N (s+q*N) s g).val (sectorEquiv N s q i).1 (sectorEquiv N s q j).1 *
        star (tmat (Fin (q*N)) g.val (sectorEquiv N s q i).2 (sectorEquiv N s q j).2) := by
  rw [balancedRep_entry,mixedRep_entry,tmat_split (s:=s) (t:=q*N) g.val i.2 j.2,
    sectorEquiv_apply,sectorEquiv_apply,star_mul]
  ring

theorem blockVolume_transform_conj {q : ℕ} (g : SUN N) (i : MultiIndex N (q*N)) :
    (∑ j : MultiIndex N (q*N),star (tmat (Fin (q*N)) g.val i j)*blockVolume (q:=q) j) =
      blockVolume i := by
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).2
  have h := congrArg (starRingEnd ℂ) (blockVolume_transform (q:=q) g.val i)
  rw [map_sum] at h
  simp only [map_mul,hdet,one_pow,one_mul] at h
  change (∑ j,star (∏ t,g.val (i t) (j t))*star (blockVolume j))=star (blockVolume i) at h
  simp_rw [blockVolume_star] at h
  simpa only [tmat_apply] using h

set_option maxHeartbeats 600000 in
/-- The volume tensor insertion intertwines the actual special-unitary actions. -/
theorem insertion_intertwines {s q : ℕ} (g : SUN N) :
    (balancedRep N (s+q*N) g).val*insertion N s q =
      insertion N s q*(mixedRep N (s+q*N) s g).val := by
  classical
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let e := sectorEquiv N s q
  let M := (mixedRep N (s+q*N) s g).val
  let T := tmat (Fin (q*N)) g.val
  have he : (∑ k : PairIndex N (s+q*N), (balancedRep N (s+q*N) g).val i k * insertion N s q k j) =
      ∑ p : MixedIndex N (s+q*N) s × MultiIndex N (q*N),
        (M (e i).1 p.1*star (T (e i).2 p.2))*
          (if p.1=j then blockVolume (q:=q) p.2 else 0) := by
    apply Fintype.sum_equiv e
    intro k
    rw [balanced_split_entry]
    rfl
  rw [he,Fintype.sum_prod_type]
  have hrow (u : MixedIndex N (s+q*N) s) :
      (∑ t : MultiIndex N (q*N), (M (e i).1 u*star (T (e i).2 t))*
          (if u=j then blockVolume (q:=q) t else 0)) =
      if u=j then M (e i).1 u*blockVolume (q:=q) (e i).2 else 0 := by
    by_cases h:u=j
    · simp only [ite_eq_left h,mul_assoc,← Finset.mul_sum]
      rw [blockVolume_transform_conj]
    · simp only [ite_eq_right h,mul_zero,Finset.sum_const_zero]
  simp_rw [hrow]
  change _ = ∑ x : MixedIndex N (s+q*N) s,
    (if (e i).1=x then blockVolume (q:=q) (e i).2 else 0)*M x j
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,ite_mul,zero_mul,Finset.sum_ite_eq]
  exact mul_comm _ _


theorem insertion_average_intertwines {s q : ℕ}
    (x : EuclideanSpace ℂ (MixedIndex N (s+q*N) s)) :
    (euclideanMatrixRep (balancedRep N (s+q*N))).invariants.starProjection
        ((insertion N s q).toEuclideanLin x) =
      (insertion N s q).toEuclideanLin
        ((euclideanMatrixRep (mixedRep N (s+q*N) s)).invariants.starProjection x) := by
  let J := insertion N s q
  let B := balancedRep N (s+q*N)
  let M := mixedRep N (s+q*N) s
  let L := J.toEuclideanLin.toContinuousLinearMap
  have he (g : SUN N) : euclideanMatrixRep B g (L x) = L (euclideanMatrixRep M g x) := by
    apply PiLp.ext
    intro p
    change ((B g).val *ᵥ (J *ᵥ fun i => x i)) p = (J *ᵥ ((M g).val *ᵥ fun i => x i)) p
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,insertion_intertwines]
  rw [matrixRep_starProjection (balancedRep N (s+q*N)) (continuous_balancedRep N _) (sunHaar N),
    matrixRep_starProjection (mixedRep N (s+q*N) s) (continuous_mixedRep N _ _) (sunHaar N)]
  change (∫ g : SUN N, euclideanMatrixRep B g⁻¹ (L x) ∂sunHaar N) =
    L (∫ g : SUN N, euclideanMatrixRep M g⁻¹ x ∂sunHaar N)
  have hi : Integrable (fun g : SUN N => euclideanMatrixRep M g⁻¹ x) (sunHaar N) :=
    ((euclideanMatrixRep_continuousOrbits M (continuous_mixedRep N _ _) x).comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← L.integral_comp_comm hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => he g⁻¹)

/-- Exact Haar projection in the positive determinant sector, as a compression of the balanced projector. -/
theorem positive_sector_projection {s q : ℕ} (hN : 0<N)
    (x : EuclideanSpace ℂ (MixedIndex N (s+q*N) s)) :
    (euclideanMatrixRep (mixedRep N (s+q*N) s)).invariants.starProjection x =
      (((N.factorial:ℂ)^q)⁻¹ • ((insertion N s q)ᴴ *
        weingartenProjection N (s+q*N) * insertion N s q)).toEuclideanLin x := by
  let J := insertion N s q
  let P := weingartenProjection N (s+q*N)
  let y := (euclideanMatrixRep (mixedRep N (s+q*N) s)).invariants.starProjection x
  let c := (N.factorial:ℂ)^q
  have hc : c≠0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero N)
  have h := insertion_average_intertwines (s:=s) (q:=q) x
  rw [balanced_projection hN] at h
  have hv := congrArg (fun z : EuclideanSpace ℂ (PairIndex N (s+q*N)) =>
    Jᴴ *ᵥ (fun i => z i)) h
  change Jᴴ *ᵥ (P *ᵥ (J *ᵥ fun i => x i)) = Jᴴ *ᵥ (J *ᵥ fun i => y i) at hv
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc,insertion_adjoint_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at hv
  apply PiLp.ext
  intro i
  change y i = ((c⁻¹ • (Jᴴ*P*J)) *ᵥ (fun i => x i)) i
  rw [Matrix.smul_mulVec]
  have hw := congrFun hv i
  change ((Jᴴ*(P*J)) *ᵥ (fun i => x i)) i = c*y i at hw
  rw [← Matrix.mul_assoc] at hw
  change y i = c⁻¹ * ((Jᴴ*P*J) *ᵥ (fun i => x i)) i
  rw [hw,← mul_assoc,inv_mul_cancel₀ hc,one_mul]


/-- The full determinant-and-delta synthesis in a nonnegative determinant sector. -/
def chargedSynthesis (N s q : ℕ) :
    Matrix (MixedIndex N (s+q*N) s) (Equiv.Perm (Fin (s+q*N))) ℂ :=
  (insertion N s q)ᴴ * synthesis N (s+q*N)

/-- Every synthesis column is exactly a permutation of pairings and q volume tensors. -/
theorem chargedSynthesis_entry {s q : ℕ} (i : MixedIndex N (s+q*N) s)
    (σ : Equiv.Perm (Fin (s+q*N))) :
    chargedSynthesis N s q i σ =
      if (splitIndex N s (q*N) ((placePerm σ).symm i.1)).1=i.2
      then blockVolume (q:=q) (splitIndex N s (q*N) ((placePerm σ).symm i.1)).2 else 0 := by
  classical
  rw [chargedSynthesis,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  have hrow (k : MultiIndex N (s+q*N)) :
      (∑ a : MultiIndex N (s+q*N),
        (insertion N s q)ᴴ i (a,k) * synthesis N (s+q*N) (a,k) σ) =
      star (if (placePerm σ k,(splitIndex N s (q*N) k).1)=i then
        blockVolume (q:=q) (splitIndex N s (q*N) k).2 else 0) := by
    simp only [Matrix.conjTranspose_apply,insertion,synthesis,Matrix.of_apply,
      sectorEquiv_apply,placeMatrix_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  simp_rw [hrow]
  have hp (k : MultiIndex N (s+q*N)) :
      (placePerm σ k,(splitIndex N s (q*N) k).1)=i ↔
      k=(placePerm σ).symm i.1 ∧ (splitIndex N s (q*N) k).1=i.2 := by
    constructor
    · intro h
      refine ⟨?_,congrArg Prod.snd h⟩
      simpa using congrArg (fun p : MixedIndex N (s+q*N) s => (placePerm σ).symm p.1) h
    · rintro ⟨h,h'⟩
      apply Prod.ext
      · rw [h,Equiv.apply_symm_apply]
      · exact h'
  simp_rw [hp]
  have hf (k : MultiIndex N (s+q*N)) :
      star (if k=(placePerm σ).symm i.1 ∧ (splitIndex N s (q*N) k).1=i.2 then
        blockVolume (q:=q) (splitIndex N s (q*N) k).2 else 0) =
      if k=(placePerm σ).symm i.1 then
        (if (splitIndex N s (q*N) k).1=i.2 then blockVolume (q:=q) (splitIndex N s (q*N) k).2 else 0)
      else 0 := by
    by_cases h:k=(placePerm σ).symm i.1
    · by_cases h':(splitIndex N s (q*N) k).1=i.2
      · rw [ite_eq_left ⟨h,h'⟩,blockVolume_star,ite_eq_left h,ite_eq_left h']
      · have hn : ¬ (k=(placePerm σ).symm i.1 ∧ (splitIndex N s (q*N) k).1=i.2) :=
          fun ht => h' ht.2
        rw [ite_eq_right hn,star_zero,ite_eq_left h,ite_eq_right h']
    · have hn : ¬ (k=(placePerm σ).symm i.1 ∧ (splitIndex N s (q*N) k).1=i.2) :=
        fun ht => h ht.1
      rw [ite_eq_right hn,star_zero,ite_eq_right h]
  simp_rw [hf]
  simp

theorem positive_sector_projection_gram {s q : ℕ} (hN : 0<N)
    (x : EuclideanSpace ℂ (MixedIndex N (s+q*N) s)) :
    (euclideanMatrixRep (mixedRep N (s+q*N) s)).invariants.starProjection x =
      (((N.factorial:ℂ)^q)⁻¹ • (chargedSynthesis N s q *
        weingartenMatrix N (s+q*N) * (chargedSynthesis N s q)ᴴ)).toEuclideanLin x := by
  rw [positive_sector_projection hN,chargedSynthesis,weingartenProjection,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem insertion_adjoint_intertwines {s q : ℕ} (g : SUN N) :
    (insertion N s q)ᴴ*(balancedRep N (s+q*N) g).val =
      (mixedRep N (s+q*N) s g).val*(insertion N s q)ᴴ := by
  let J := insertion N s q
  let B := (balancedRep N (s+q*N) g).val
  let M := (mixedRep N (s+q*N) s g).val
  have hh := congrArg Matrix.conjTranspose (insertion_intertwines (s:=s) (q:=q) g)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at hh
  change Jᴴ*Bᴴ=Mᴴ*Jᴴ at hh
  have hB : Bᴴ*B=1 := Matrix.mem_unitaryGroup_iff'.mp (balancedRep N _ g).prop
  have hM : M*Mᴴ=1 := Matrix.mem_unitaryGroup_iff.mp (mixedRep N _ _ g).prop
  change Jᴴ*B=M*Jᴴ
  calc
    _ = ((M*Mᴴ)*Jᴴ)*B := by rw [hM,Matrix.one_mul]
    _ = (M*(Mᴴ*Jᴴ))*B := by rw [Matrix.mul_assoc M Mᴴ Jᴴ]
    _ = M*Jᴴ := by rw [← hh,Matrix.mul_assoc,Matrix.mul_assoc Jᴴ Bᴴ B,hB,Matrix.mul_one]

/-- The mixed-tensor first fundamental theorem, in every nonnegative determinant sector. -/
theorem positive_sector_invariants {s q : ℕ} (hN : 0<N)
    (x : EuclideanSpace ℂ (MixedIndex N (s+q*N) s)) :
    x ∈ (euclideanMatrixRep (mixedRep N (s+q*N) s)).invariants ↔
      ∃ c : Equiv.Perm (Fin (s+q*N)) → ℂ, WithLp.toLp 2 (chargedSynthesis N s q *ᵥ c)=x := by
  let S := chargedSynthesis N s q
  let W := weingartenMatrix N (s+q*N)
  let J := insertion N s q
  let c₀ := ((N.factorial:ℂ)^q)⁻¹
  constructor
  · intro hx
    have h := positive_sector_projection_gram (s:=s) (q:=q) hN x
    rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
    refine ⟨c₀ • ((W*Sᴴ) *ᵥ fun i => x i),?_⟩
    apply PiLp.ext
    intro i
    have he := congrArg (fun z : EuclideanSpace ℂ (MixedIndex N (s+q*N) s) => z i) h
    change x i = ((c₀ • (S*W*Sᴴ))*ᵥ (fun i => x i)) i at he
    change (S *ᵥ (c₀ • ((W*Sᴴ) *ᵥ fun i => x i))) i = x i
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.smul_mulVec]
    exact he.symm
  · rintro ⟨c,rfl⟩
    let y : EuclideanSpace ℂ (PairIndex N (s+q*N)) := WithLp.toLp 2 (synthesis N (s+q*N) *ᵥ c)
    have hy : y ∈ (euclideanMatrixRep (balancedRep N (s+q*N))).invariants := by
      apply Submodule.starProjection_eq_self_iff.mp
      rw [balanced_projection hN]
      apply PiLp.ext
      intro i
      change (weingartenProjection N (s+q*N) *ᵥ (synthesis N (s+q*N) *ᵥ c)) i =
        (synthesis N (s+q*N) *ᵥ c) i
      rw [Matrix.mulVec_mulVec,weingartenProjection_synthesis]
    rw [Representation.mem_invariants] at hy ⊢
    intro g
    apply PiLp.ext
    intro i
    have hh := congrArg (fun z : EuclideanSpace ℂ (PairIndex N (s+q*N)) => z) (hy g)
    have hvec : (balancedRep N (s+q*N) g).val *ᵥ (synthesis N (s+q*N) *ᵥ c) =
        synthesis N (s+q*N) *ᵥ c := congrArg (fun z : EuclideanSpace ℂ (PairIndex N (s+q*N)) =>
          fun i => z i) hh
    change ((mixedRep N (s+q*N) s g).val *ᵥ ((Jᴴ*synthesis N (s+q*N)) *ᵥ c)) i =
      ((Jᴴ*synthesis N (s+q*N)) *ᵥ c) i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← insertion_adjoint_intertwines,
      ← Matrix.mulVec_mulVec,hvec,Matrix.mulVec_mulVec]



end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
