module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAntiCoordinates
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false





section RawCoordinates

open Set.powersetCard
local notation "PV" => AbelianCover 3
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "B₀" => ttNormalizedBasis
local notation "Δ" => (-4*Complex.I : ℂ)

private abbrev ttRaw (m n k : ℕ) := (Fin k→Fin 3)→PV→Matrix (Fin m) (Fin n) ℂ

private def ttRawExtract {m n k : ℕ} (F : ttForm 3 m n k) : ttRaw m n k :=
  fun j v=>ttEval F (d5ZCoordInv v) (B₀ ∘ j)

private def ttRawAlternating {m n k : ℕ} (f : ttRaw m n k) : Prop :=
  (∀ j, ¬Function.Injective j→∀ z, f j z=0) ∧
    ∀ j (σ : Equiv.Perm (Fin k)) z, f (j ∘ σ) z=Equiv.Perm.sign σ • f j z

private theorem ttRawExtract_alternating {m n k : ℕ} (F : ttForm 3 m n k) :
    ttRawAlternating (ttRawExtract F) := by
  constructor
  · intro j hj z
    ext a b
    obtain ⟨i,l,he,hn⟩ := Function.not_injective_iff.mp hj
    exact (F (d5ZCoordInv z) a b).map_eq_zero_of_eq (B₀ ∘ j) (congrArg B₀ he) hn
  · intro j σ z
    ext a b
    exact (F (d5ZCoordInv z) a b).toAlternatingMap.map_perm (B₀ ∘ j) σ

private def ttRawRealize {m n k : ℕ} (f : ttRaw m n k) : ttForm 3 m n k :=
  fun y a b=>∑ s : Set.powersetCard (Fin 3) k,
    f (ofFinEmbEquiv.symm s) (ppavZCoord y) a b • ttAntiDetRaw B₀ k s

private theorem ttAntiDetRaw_sorted {k : ℕ} (s t : Set.powersetCard (Fin 3) k) :
    ttAntiDetRaw B₀ k s (B₀ ∘ ofFinEmbEquiv.symm t)=if s=t then 1 else 0 := by
  rw [ttAntiDetRaw_eval]
  have hm : (Matrix.of fun i j => (starRingEnd ℂ)
      (ttNormalizedBasis.coord (ofFinEmbEquiv.symm s j) ((B₀ ∘ ofFinEmbEquiv.symm t) i))) =
      Matrix.of fun i j => ttNormalizedBasis.coord (ofFinEmbEquiv.symm s j) (B₀ (ofFinEmbEquiv.symm t i)) := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  rw [hm,←exteriorPower.ιMultiDual_apply_ιMulti]
  change exteriorPower.ιMultiDual ℂ k B₀ s (exteriorPower.ιMulti_family ℂ k B₀ t)=_
  split_ifs with h
  · subst t; exact exteriorPower.ιMultiDual_apply_diag ℂ k B₀ s
  · exact exteriorPower.ιMultiDual_apply_nondiag ℂ k B₀ s t h

private theorem ttRawRealize_sorted {m n k : ℕ} (f : ttRaw m n k)
    (t : Set.powersetCard (Fin 3) k) (z : PV) :
    ttRawExtract (ttRawRealize f) (ofFinEmbEquiv.symm t) z=f (ofFinEmbEquiv.symm t) z := by
  ext a b
  change (∑ s : Set.powersetCard (Fin 3) k,
    f (ofFinEmbEquiv.symm s) (ppavZCoord (d5ZCoordInv z)) a b • ttAntiDetRaw B₀ k s)
      (B₀ ∘ ofFinEmbEquiv.symm t)=_
  simp only [d5ZCoord_right_inv,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,ttAntiDetRaw_sorted,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem ttTuple_sorted {k : ℕ} (j : Fin k→Fin 3) (hj : Function.Injective j) :
    ∃ (t : Set.powersetCard (Fin 3) k) (σ : Equiv.Perm (Fin k)), j=(ofFinEmbEquiv.symm t) ∘ σ := by
  classical
  let t := ofFinEmb k (Fin 3) ⟨j,hj⟩
  have h : ∀ i, ∃ r, (ofFinEmbEquiv.symm t) r=j i := by
    intro i
    apply (mem_range_ofFinEmbEquiv_symm_iff_mem t (j i)).mpr
    apply (mem_ofFinEmb_iff_mem_range k (Fin 3) ⟨j,hj⟩ (j i)).mpr
    exact ⟨i,rfl⟩
  choose e he using h
  have hi : Function.Injective e := by
    intro x y hxy
    apply hj
    rw [←he x,←he y,hxy]
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective e ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  exact ⟨t,σ,funext fun i=>(he i).symm⟩

private theorem ttRawRealize_extract {m n k : ℕ} (f : ttRaw m n k)
    (hf : ttRawAlternating f) : ttRawExtract (ttRawRealize f)=f := by
  funext j z
  by_cases hj : Function.Injective j
  · obtain ⟨t,σ,rfl⟩ := ttTuple_sorted j hj
    rw [(ttRawExtract_alternating (ttRawRealize f)).2,hf.2,ttRawRealize_sorted]
  · rw [(ttRawExtract_alternating (ttRawRealize f)).1 j hj, hf.1 j hj]

private def ttPureCast {g k : ℕ} (a : Alt k (AbelianCover g))
    (ha : K a=weight k 0 • a) : torusPureCovectors (E:=AbelianCover g) 0 k :=
  ⟨cast (congrArg (fun n=>Alt n (AbelianCover g)) (Nat.zero_add k).symm) a,by
    apply (mem_torusPureCovectors_iff 0 k _).2
    apply (hodgeWeight_iff_rotationCharacter _ 0).2
    intro v t
    rw [covector_cast_eval (Nat.zero_add k).symm a,covector_cast_eval (Nat.zero_add k).symm a]
    rw [show weight (0+k) 0=weight k 0 by rw [Nat.zero_add]]
    exact (hodgeWeight_iff_rotationCharacter _ 0).1 ha (v ∘ finCongr (Nat.zero_add k).symm) t⟩

private theorem ttPureCoeff_ext {k : ℕ} (a b : Alt k PV)
    (ha : K a=weight k 0 • a) (hb : K b=weight k 0 • b)
    (h : ∀ t : Set.powersetCard (Fin 3) k,
      a (B₀ ∘ ofFinEmbEquiv.symm t)=b (B₀ ∘ ofFinEmbEquiv.symm t)) : a=b := by
  have he : ttPureCast a ha=ttPureCast b hb := by
    apply (ttAntiCoeffEquiv B₀ k).injective
    ext t
    change ttAntiEval B₀ k (ttPureCast a ha) t=ttAntiEval B₀ k (ttPureCast b hb) t
    change (cast (congrArg (fun n=>Alt n PV) (Nat.zero_add k).symm) a)
      (fun j=>B₀ (ofFinEmbEquiv.symm t (Fin.cast (Nat.zero_add k) j))) =
      (cast (congrArg (fun n=>Alt n PV) (Nat.zero_add k).symm) b)
      (fun j=>B₀ (ofFinEmbEquiv.symm t (Fin.cast (Nat.zero_add k) j)))
    rw [covector_cast_eval (Nat.zero_add k).symm a,covector_cast_eval (Nat.zero_add k).symm b]
    have ht : (fun j : Fin (0+k)=>B₀ (ofFinEmbEquiv.symm t (Fin.cast (Nat.zero_add k) j))) ∘
      finCongr (Nat.zero_add k).symm = B₀ ∘ ofFinEmbEquiv.symm t := by
      funext j
      exact congrArg (fun i : Fin k=>B₀ (ofFinEmbEquiv.symm t i)) (Fin.ext rfl)
    rw [ht,h]
  have hc := congrArg Subtype.val he
  exact eq_of_heq ((cast_heq _ a).symm.trans ((heq_of_eq hc).trans (cast_heq _ b)))

private theorem ttRawExtract_injective {m n k : ℕ} (F H : ttForm 3 m n k)
    (hF : ttPure F) (hH : ttPure H) (h : ttRawExtract F=ttRawExtract H) : F=H := by
  funext y a b
  apply ttPureCoeff_ext _ _ (hF y a b) (hH y a b)
  intro t
  have ht := congrArg (fun M : ttRaw m n k=>M (ofFinEmbEquiv.symm t) (ppavZCoord y) a b) h
  change F (d5ZCoordInv (ppavZCoord y)) a b (B₀ ∘ ofFinEmbEquiv.symm t)=_ at ht
  simpa only [ttRawExtract,ttEval,d5ZCoord_left_inv] using ht

private theorem ttRawRealize_pure {m n k : ℕ} (f : ttRaw m n k) : ttPure (ttRawRealize f) := by
  intro y a b
  simp only [ttRawRealize,map_sum,map_smul,ttAntiDetRaw_weight,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact smul_comm _ _ _

private theorem ttRawRealize_smooth {m n k : ℕ} (f : ttRaw m n k)
    (hf : ∀ j a b, ContDiff ℝ ∞ (fun z=>f j z a b)) (a : Fin m) (b : Fin n) :
    ContDiff ℝ ∞ (fun y=>ttRawRealize f y a b) := by
  unfold ttRawRealize
  exact ContDiff.sum fun s _=>((hf (ofFinEmbEquiv.symm s) a b).comp
    (ppavZCoord.restrictScalars ℝ).contDiff).smul contDiff_const

private theorem ttRawExtract_D {m n k : ℕ} (F : ttForm 3 m n k)
    (hf : ∀ a b,ContDiff ℝ ∞ (fun y=>F y a b)) (j : Fin (k+1)→Fin 3) (z : PV) :
    Δ • ttRawExtract (ttD F) j z =
      ∑ i : Fin (k+1), (-1:ℂ)^i.val • ppavRectMatrixD (j i) (ttRawExtract F (i.removeNth j)) z := by
  ext a b
  have hd := ttD_coordinate_alternate (fun y=>F y a b) (d5ZCoordInv z)
    ((hf a b).differentiable (by simp) _) j
  have hrem (i : Fin (k+1)) : i.removeNth (B₀ ∘ j) = B₀ ∘ i.removeNth j := by
    funext q
    rfl
  simp_rw [hrem] at hd
  simpa [ttRawExtract,ttEval,ttD,ppavRectMatrixD,d5ZCoord_right_inv,smul_eq_mul,
    Matrix.sum_apply,Matrix.smul_apply] using hd

private theorem ttRawExtract_at {m n k : ℕ} (f : ttRaw m n k) (hf : ttRawAlternating f)
    (j : Fin k→Fin 3) (y : PV) :
    ttEval (ttRawRealize f) y (B₀ ∘ j)=f j (ppavZCoord y) := by
  have h := congrFun (congrFun (ttRawRealize_extract f hf) j) (ppavZCoord y)
  simpa only [ttRawExtract,d5ZCoord_left_inv] using h

private theorem ttRawExtract_smooth {m n k : ℕ} (F : ttForm 3 m n k)
    (hF : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (j : Fin k→Fin 3) (a : Fin m) (b : Fin n) :
    ContDiff ℝ ∞ (fun z=>ttRawExtract F j z a b) := by
  exact (ttEvalCovectorCLM (B₀ ∘ j)).contDiff.comp
    ((hF a b).comp (d5ZCoordInv.restrictScalars ℝ).contDiff)

private def ttRawDeck {m n k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (f : ttRaw m n k) : Prop :=
  ∀ j (l : L₀) z, f j (z+ppavZCoord l.val)*D.J l (d5ZCoordInv z)=
    C.J l (d5ZCoordInv z)*f j z

private theorem ttRawExtract_deck {m n k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (F : ttForm 3 m n k) (hF : ttDeck C.J D.J F) :
    ttRawDeck C D (ttRawExtract F) := by
  intro j l z
  simpa only [ttRawExtract,map_add,d5ZCoord_left_inv] using hF (d5ZCoordInv z) l (B₀ ∘ j)

private theorem ttRawRealize_deck {m n k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (f : ttRaw m n k) (ha : ttRawAlternating f)
    (hf : ttRawDeck C D f) : ttDeck C.J D.J (ttRawRealize f) := by
  intro y l v
  let F := ttRawRealize f
  let H1 : ttForm 3 m n k := ttRight (fun _=>F (y+l.val)) (fun _=>D.J l y)
  let H2 : ttForm 3 m n k := ttLeft (fun _=>C.J l y) (fun _=>F y)
  have he : H1=H2 := by
    apply ttRawExtract_injective H1 H2
    · exact ttRight_pure _ _ (fun z=>ttRawRealize_pure f (y+l.val))
    · exact ttLeft_pure _ _ (fun z=>ttRawRealize_pure f y)
    · funext j z
      change ttEval (ttRight (fun _=>F (y+l.val)) (fun _=>D.J l y)) (d5ZCoordInv z) (B₀ ∘ j)=
        ttEval (ttLeft (fun _=>C.J l y) (fun _=>F y)) (d5ZCoordInv z) (B₀ ∘ j)
      rw [ttEval_right,ttEval_left]
      change ttEval F (y+l.val) (B₀ ∘ j)*D.J l y=C.J l y*ttEval F y (B₀ ∘ j)
      rw [ttRawExtract_at f ha,ttRawExtract_at f ha,map_add]
      simpa only [d5ZCoord_left_inv] using hf j l (ppavZCoord y)
  have h := congrArg (fun H : ttForm 3 m n k=>ttEval H y v) he
  simp only [H1,H2,ttEval_right,ttEval_left] at h
  change ttEval F (y+l.val) v*D.J l y=C.J l y*ttEval F y v at h
  exact h

private def ttRawSection {m n k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (D : HolomorphicCocycle L₀ (Fin n)) (f : ttRaw m n k) (ha : ttRawAlternating f)
    (hs : ∀ j a b, ContDiff ℝ ∞ (fun z=>f j z a b)) (hd : ttRawDeck C D f) : ttSections C D k :=
  ⟨ttRawRealize f,ttRawRealize_smooth f hs,ttRawRealize_pure f,ttRawRealize_deck C D f ha hd⟩

private theorem ttCentralA_J (l : L₀) (z : PV) :
    (ppavCocycle10 (g:=3) le_rfl).J l (d5ZCoordInv z)=ppavJTheta l z • ppavJE10 l z := by
  have hl : ppavProjL0 (g:=3) le_rfl l=l := Subtype.ext (d5CoverProj_three l.val)
  simp only [ppavCocycle10,hl,d5CoverProj_three,ppavJTilde10,d5ZCoord_right_inv]

private theorem ttCentralB_J (l : L₀) (z : PV) :
    (ppavCocycle6 (g:=3) le_rfl).J l (d5ZCoordInv z)=ppavJTheta l z • ppavJ6 l := by
  have hl : ppavProjL0 (g:=3) le_rfl l=l := Subtype.ext (d5CoverProj_three l.val)
  simp only [ppavCocycle6,hl,d5CoverProj_three,ppavJTilde6,d5ZCoord_right_inv]

private theorem ttCancelTheta {m n : ℕ} (θ : ℂ) (hθ : θ≠0)
    (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (W : Matrix (Fin m) (Fin n) ℂ) :
    X*(θ • Y)=(θ • Z)*W ↔ X*Y=Z*W := by
  rw [Matrix.mul_smul,Matrix.smul_mul]
  constructor
  · intro h
    exact (smul_right_injective _ hθ) h
  · intro h; rw [h]

private def ttRawExtractLM (m n k : ℕ) : ttForm 3 m n k →ₗ[ℂ] ttRaw m n k where
  toFun := ttRawExtract
  map_add' F H := by funext j z; exact ttEval_add _ _ _ _
  map_smul' c F := by funext j z; exact ttEval_smul _ _ _ _

private def ttRawRealizeLM (m n k : ℕ) : ttRaw m n k →ₗ[ℂ] ttForm 3 m n k where
  toFun := ttRawRealize
  map_add' f h := by
    funext y a b
    simp only [ttRawRealize,Pi.add_apply,Matrix.add_apply]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ext v
    simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,smul_eq_mul]
    ring
  map_smul' c f := by
    funext y a b
    simp only [ttRawRealize,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,RingHom.id_apply]

private theorem ttRawRealize_extract_actual {m n k : ℕ} (F : ttForm 3 m n k)
    (hF : ttPure F) : ttRawRealize (ttRawExtract F)=F := by
  exact ttRawExtract_injective _ _ (ttRawRealize_pure _) hF
    (ttRawRealize_extract _ (ttRawExtract_alternating F))

private def ttRawD {m n k : ℕ} (f : ttRaw m n k) : ttRaw m n (k+1) :=
  fun j z=>∑ i : Fin (k+1), (-1:ℂ)^i.val • ppavRectMatrixD (j i) (f (i.removeNth j)) z

private theorem ttRawExtract_D_eq {m n k : ℕ} (F : ttForm 3 m n k)
    (hF : ∀ a b,ContDiff ℝ ∞ (fun y=>F y a b)) :
    ttRawExtract (Δ • ttD F)=ttRawD (ttRawExtract F) := by
  funext j z
  change ttEval (Δ • ttD F) (d5ZCoordInv z) (B₀ ∘ j)=_
  rw [ttEval_smul]
  exact ttRawExtract_D F hF j z

private theorem ttRawRealize_D_eq {m n k : ℕ} (f : ttRaw m n k)
    (ha : ttRawAlternating f) (hs : ∀ j a b,ContDiff ℝ ∞ (fun z=>f j z a b)) :
    Δ • ttD (ttRawRealize f)=ttRawRealize (ttRawD f) := by
  have h := ttRawExtract_D_eq (ttRawRealize f) (ttRawRealize_smooth f hs)
  rw [ttRawRealize_extract f ha] at h
  have hp : ttPure (Δ • ttD (ttRawRealize f)) := by
    intro y a b
    have ht := ttD_pure (F:=ttRawRealize f) (ttRawRealize_smooth f hs) (ttRawRealize_pure f) y a b
    simp only [Pi.smul_apply,Matrix.smul_apply,map_smul,ht]
    exact smul_comm _ _ _
  rw [←h,ttRawRealize_extract_actual _ hp]

end RawCoordinates

end
end TruthMines.Results.WeakSemiregularityObstruction
