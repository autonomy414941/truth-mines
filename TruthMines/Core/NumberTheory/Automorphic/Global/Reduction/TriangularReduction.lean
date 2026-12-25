/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.LineSeparation

/-! # Inductive reduction into a genuine upper triangular chamber -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set
open scoped Classical Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem rationalGL_lineLift (γ : GeneralLinearGroup (Fin n) K) :
    rationalGL (n+1) K (lineParabolicElement γ 1 0) =
      lineParabolicElement (rationalGL n K γ) 1 0 := by
  rw [rationalGL,lineParabolicElement_map]
  simp [rationalGL]
  rfl

private theorem unitary_lineLift {U : GeneralLinearGroup (Fin n) ℂ}
    (hU : U.val ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (lineParabolicElement U 1 0).val ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.star_apply,Matrix.one_apply]
    | cast j => simp [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.star_apply,Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last j)]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.star_apply,Matrix.one_apply]
    | cast j =>
      simpa [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.star_apply,Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℂ=>M i j) hU

private theorem lineLift_mem_compact (g : AdelicGL n K) (hg : g ∈ adelicCompactGL n K) :
    lineParabolicElement g 1 0 ∈ adelicCompactGL (n+1) K := by
  rw [mem_adelicCompactGL] at hg ⊢
  intro v
  have he : adelicGLEval (n+1) v (lineParabolicElement g 1 0) =
      lineParabolicElement (adelicGLEval n v g) 1 0 := by
    rw [adelicGLEval,lineParabolicElement_map]
    simp [adelicGLEval]
    rfl
  rw [he]
  specialize hg v
  cases v with
  | fin v =>
    change adelicGLEval n (.fin v) g ∈ (GeneralLinearGroup.map (Place.fin v).subring.subtype).range at hg
    obtain ⟨k,hk⟩ := hg
    change lineParabolicElement (adelicGLEval n (.fin v) g) 1 0 ∈
      (GeneralLinearGroup.map (Place.fin v).subring.subtype).range
    refine ⟨lineParabolicElement k 1 0,?_⟩
    rw [lineParabolicElement_map,hk]
    simp
    rfl
  | inf v =>
    rw [localCompactGL,infiniteCompactGL,Submonoid.mem_units_iff] at hg ⊢
    have aux (x : PlaceGL n (.inf v))
        (hx : x.val ∈ infiniteCompactMatrices n v) :
        (lineParabolicElement x 1 0).val ∈ infiniteCompactMatrices (n+1) v := by
      change x.val.map (Place.Infinity.embedding v) ∈ Matrix.unitaryGroup (Fin n) ℂ at hx
      change (GeneralLinearGroup.map (Place.Infinity.embedding v)
        (lineParabolicElement x 1 0)).val ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ
      rw [lineParabolicElement_map]
      simp only [map_one,Pi.zero_apply,map_zero]
      exact unitary_lineLift hx
    refine ⟨aux _ hg.1,?_⟩
    rw [lineParabolicElement_inv]
    simp only [inv_one,Matrix.mulVec_zero,smul_zero,neg_zero]
    exact aux _ hg.2

private theorem lineParabolic_upper {A : AdelicGL n K} (a : (Adele K)ˣ)
    (u : Fin n→Adele K) (d : Fin n→(Adele K)ˣ)
    (hu : ∀ i j : Fin n, j < i → A.val i j=0)
    (hd : ∀ i, A.val i i=(d i:Adele K)) :
    (∀ i j : Fin (n+1), j < i → (lineParabolicElement A a u).val i j=0) ∧
      ∀ i, (lineParabolicElement A a u).val i i=(↑((Fin.snoc d a : Fin (n+1)→(Adele K)ˣ) i):Adele K) := by
  constructor
  · intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (lt_irrefl _ hij).elim
    · simp
    · exact (not_lt_of_ge (Fin.le_last _) hij).elim
    · simp only [lineParabolicElement_val,trailingBlock_castSucc]
      exact hu _ _ (by exact Fin.castSucc_lt_castSucc_iff.mp hij)
  · intro i
    induction i using Fin.lastCases <;> simp [hd]

private theorem lastBasis_maxIdele (n : ℕ) :
    IsMaxRowIdele (fun j : Fin (n+1) => if j=Fin.last n then (1:Adele K) else 0) (1:Idele K) := by
  intro v
  constructor
  · intro i
    by_cases h : i=Fin.last n <;> simp [h]
  · exact ⟨Fin.last n, by simp⟩

private theorem rowModule_lastRow_upper_mul (A k : AdelicGL (n+1) K) (a : (Adele K)ˣ)
    (hu : ∀ i j : Fin (n+1), j < i → A.val i j=0)
    (hd : A.val (Fin.last n) (Fin.last n)=(a:Adele K)) :
    (fun j=>(A*k).val (Fin.last n) j) =
      (a:Adele K) • ((fun j : Fin (n+1) => if j=Fin.last n then (1:Adele K) else 0) ᵥ* k.val) := by
  have hr : (fun j=>A.val (Fin.last n) j) =
      (a:Adele K) • (fun j : Fin (n+1) => if j=Fin.last n then (1:Adele K) else 0) := by
    funext j
    by_cases h : j=Fin.last n
    · subst j
      simp [hd]
    · have hlt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last _) h
      simp [h,hu _ _ hlt]
  have hm : (fun j=>(A*k).val (Fin.last n) j) =
      (fun j=>A.val (Fin.last n) j) ᵥ* k.val := rfl
  rw [hm,hr,Matrix.smul_vecMul]

private theorem scalar_mul_upper (B : AdelicGL n K) (a : (Adele K)ˣ)
    (d : Fin n→(Adele K)ˣ) (hu : ∀ i j : Fin n, j < i → B.val i j=0)
    (hd : ∀ i, B.val i i=(d i:Adele K)) :
    (∀ i j : Fin n, j < i → (B*Gn.scalar n a).val i j=0) ∧
      ∀ i, (B*Gn.scalar n a).val i i=(↑(d i*a):Adele K) := by
  have he : (B*Gn.scalar n a).val=B.val*Matrix.diagonal (fun _ : Fin n=>(a:Adele K)) := rfl
  rw [he]
  exact ⟨fun i j hij=>by simp [Matrix.mul_diagonal,hu i j hij],
    fun i=>by simp [Matrix.mul_diagonal,hd i]⟩

private theorem snoc_ratio_bound (c : ℝ) (d : Fin (n+1)→(Adele K)ˣ) (a : (Adele K)ˣ)
    (h : ∀ i j : Fin (n+1), i.val+1=j.val → c*unitModule K (d j)≤unitModule K (d i))
    (ha : c*unitModule K a≤unitModule K (d (Fin.last n))) :
    ∀ i j : Fin (n+2), i.val+1=j.val →
      c*unitModule K ((Fin.snoc d a : Fin (n+2)→(Adele K)ˣ) j)≤
        unitModule K ((Fin.snoc d a : Fin (n+2)→(Adele K)ˣ) i) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => omega
    | cast i =>
      have hi : i=Fin.last n := by ext; change i.val+1=n+1 at hij; simp; omega
      subst i
      simpa only [Fin.snoc_last,Fin.snoc_castSucc] using ha
  | cast j =>
    induction i using Fin.lastCases with
    | last => change n+1+1=j.val at hij; omega
    | cast i =>
      simpa only [Fin.snoc_castSucc] using h i j hij

set_option maxHeartbeats 800000 in
/-- A single uniform adjacent-module ratio bound in a true rational
upper-triangular reduction, before compact normalization of the torus
and unipotent coordinates. -/
theorem exists_upperTriangular_reduction (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ g : normOneGL (n+1) K,
      ∃ γ : GeneralLinearGroup (Fin (n+1)) K,
      ∃ B k : AdelicGL (n+1) K, ∃ d : Fin (n+1)→(Adele K)ˣ,
        rationalGL (n+1) K γ*g.val=B*k ∧
        k∈adelicCompactGL (n+1) K ∧
        (∀ i j : Fin (n+1),j < i → B.val i j=0) ∧
        (∀ i, B.val i i=(d i:Adele K)) ∧
        ∀ i j : Fin (n+1),i.val+1=j.val → c*unitModule K (d j)≤unitModule K (d i) := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,fun g=>⟨1,g.val,1,fun _=>GeneralLinearGroup.det g.val,?_,?_,?_,?_,?_⟩⟩
    · simp
    · exact (adelicCompactGL 1 K).one_mem
    · intro i j h
      omega
    · intro i
      change g.val.val i i=g.val.val.det
      simpa [Fin.fin_one_eq_zero i] using (Matrix.det_fin_one g.val.val).symm
    · intro i j h
      omega
  | succ n ih =>
    obtain ⟨c,hc,hInd⟩ := ih
    obtain ⟨b,hb,hSep⟩ := exists_projectedLineModule_lowerBound (K:=K) n
    obtain ⟨M,hM,hDist⟩ := exists_rowModule_compactMul_bound
      (adelicCompactGL (n+1) K : Set (AdelicGL (n+1) K)) (isCompact_adelicCompactGL (n+1) K)
    have hMp : 0<M := zero_lt_one.trans_le hM
    refine ⟨min c (b/M),lt_min hc (div_pos hb hMp),?_⟩
    intro g
    obtain ⟨γ,hMin⟩ := exists_rational_nearMinimalBottom g.val
    let g' := rationalNormOneGL (n+2) K γ*g
    obtain ⟨p,k,hpk⟩ := normOne_lineParabolic_factorization (n+1) g'
    let e := normOneParabolicHomeomorph (K:=K) (Nat.succ_pos n)
    let t := e.symm p
    have ht : p=normOneParabolicElement (Nat.succ_pos n) t.1 t.2.1 t.2.2 :=
      (e.apply_symm_apply p).symm
    let h := t.1
    let a := t.2.1
    let u := t.2.2
    have hMin' : NearMinimalBottom ((normOneParabolicElement (Nat.succ_pos n) h a u).val.val*k.val.val) := by
      have heq := congrArg Subtype.val hpk
      change rationalGL (n+2) K γ*g.val=p.val.val*k.val.val at heq
      rwa [← ht,← heq]
    obtain ⟨δ,B,l,d,hδ,hl,hU,hD,hRatio⟩ := hInd h
    let z : (Adele K)ˣ := Idele.unitsEquiv
      (realCenterIdele (K:=K) (-Real.log (unitModule K a)/(Module.finrank ℚ K*(n+1))))
    have hAz : normalizedLevi h a=h.val*Gn.scalar (n+1) z := by
      simp only [normalizedLevi,splitCenter,z,Gn.scalar,Nat.cast_succ]
    let B' := B*Gn.scalar (n+1) z
    have hδA : rationalGL (n+1) K δ*normalizedLevi h a=B'*l := by
      rw [hAz,← mul_assoc,hδ,mul_assoc,← GeneralLinearGroup.scalar_commute,mul_assoc]
    obtain ⟨hU',hD'⟩ := scalar_mul_upper B z d hU hD
    let y : Fin (n+1)→K := fun j=>δ.val (Fin.last n) j
    have hy : y≠0 := by
      intro hy
      have hh := congrArg (fun T : Matrix (Fin (n+1)) (Fin (n+1)) K=>T (Fin.last n) (Fin.last n)) δ.val_inv
      have hz (j : Fin (n+1)) : δ.val (Fin.last n) j=0 := congrFun hy j
      simp [Matrix.mul_apply,hz] at hh
    have hr : diagVec (Fin (n+1)) K y ᵥ* (normalizedLevi h a).val =
        fun j=>(B'*l).val (Fin.last n) j := by
      rw [← hδA]
      rfl
    have hS := hSep h a u k hMin' y hy
    rw [hr,rowModule_lastRow_upper_mul B' l (d (Fin.last n)*z) hU' (hD' _)] at hS
    let ep : Fin (n+1)→Adele K := fun j=>if j=Fin.last n then 1 else 0
    let v := Idele.unitsEquiv.symm (d (Fin.last n)*z)
    have hv : Idele.toAdele v=(↑(d (Fin.last n)*z):Adele K) :=
      congrArg Units.val (Idele.unitsEquiv.apply_symm_apply _)
    have hE := lastBasis_maxIdele (K:=K) n
    obtain ⟨w,hw⟩ := exists_maxRowIdele_vecMul hE l
    have hbnd := hDist ep l 1 w hl hE hw
    have hEp : rowModule ep=1 := by rw [rowModule_eq_moduleCharacter hE,map_one]
    rw [hEp,mul_one] at hbnd
    rw [← hv,rowModule_smul hw] at hS
    have hLast : b*unitModule K a≤M*unitModule K (d (Fin.last n)*z) := by
      exact hS.trans (by
        change Idele.moduleCharacter v*rowModule (ep ᵥ* l.val)≤M*Idele.moduleCharacter v
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left hbnd (Idele.moduleCharacter_pos v).le)
    let D : Fin (n+2)→(Adele K)ˣ := Fin.snoc (fun i=>d i*z) a
    let P := lineParabolicElement B' a ((rationalGL (n+1) K δ).val *ᵥ u)
    let L := lineParabolicElement l 1 0
    have hL : L∈adelicCompactGL (n+2) K := lineLift_mem_compact l hl
    have hg' : rationalGL (n+2) K γ*g.val =
        lineParabolicElement (normalizedLevi h a) a u*k.val.val := by
      have hh := congrArg Subtype.val hpk
      rw [ht] at hh
      exact hh
    have hP : rationalGL (n+2) K (lineParabolicElement δ 1 0)*
        (lineParabolicElement (normalizedLevi h a) a u) = P*L := by
      rw [rationalGL_lineLift,lineParabolicElement_mul,lineParabolicElement_mul,hδA]
      simp [P,L]
    refine ⟨lineParabolicElement δ 1 0*γ,P,L*k.val.val,D,?_,
      (adelicCompactGL _ _).mul_mem hL k.property,?_,?_,?_⟩
    · rw [map_mul,mul_assoc,hg',← mul_assoc,hP,mul_assoc]
    · exact (lineParabolic_upper a _ _ hU' hD').1
    · exact (lineParabolic_upper a _ _ hU' hD').2
    · apply snoc_ratio_bound
      · intro i j hij
        simp only [map_mul]
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (unitModule_pos z).le
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (unitModule_pos (d j)).le).trans
          (hRatio i j hij)
      · have hlast : (b/M)*unitModule K a≤unitModule K (d (Fin.last n)*z) := by
          rw [div_mul_eq_mul_div,div_le_iff₀ hMp]
          rw [mul_comm (unitModule K (d (Fin.last n)*z)) M]
          exact hLast
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (unitModule_pos a).le).trans hlast

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
