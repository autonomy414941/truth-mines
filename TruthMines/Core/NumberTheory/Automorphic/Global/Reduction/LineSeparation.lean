/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SmallProjectedRow

/-! # Uniform separation of the projected line-parabolic row module -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem vecMul_snoc_lineParabolic {R : Type*} [CommRing R]
    (A : GeneralLinearGroup (Fin n) R) (a : Rˣ) (u x : Fin n→R) (b : R) :
    Fin.snoc x b ᵥ* (lineParabolicElement A a u).val =
      Fin.snoc (x ᵥ* A.val) ((a:R)*(dotProduct x u+b)) := by
  rw [lineParabolicElement_val]
  funext j
  induction j using Fin.lastCases
  · simp only [Matrix.vecMul,dotProduct,Fin.snoc_last,Fin.sum_univ_castSucc,Fin.snoc_castSucc,
      trailingBlock_upperRight,trailingBlock_lowerRight,Pi.smul_apply,smul_eq_mul]
    rw [mul_add,Finset.mul_sum,mul_comm b]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [Matrix.vecMul,dotProduct,Fin.sum_univ_castSucc]

/-- The bottom rational row of a genuine adelic matrix is within a factor
two of every nonzero rational row in homogeneous row module. -/
def NearMinimalBottom (g : AdelicGL (n+1) K) : Prop :=
  ∀ y : Fin (n+1)→K, y≠0 →
    rowModule (fun j=>g.val (Fin.last n) j)≤
      2*rowModule (diagVec (Fin (n+1)) K y ᵥ* g.val)

theorem exists_rational_nearMinimalBottom (g : AdelicGL (n+1) K) :
    ∃ γ : GeneralLinearGroup (Fin (n+1)) K,
      NearMinimalBottom (rationalGL (n+1) K γ*g) := by
  obtain ⟨x,hx,hxMin⟩ := exists_nearMinimal_rationalRow g
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let γ := Whittaker.lastRowSection i ⟨x,hi⟩
  have hγ : Whittaker.lastMatrixRow γ=x := Whittaker.lastMatrixRow_lastRowSection i ⟨x,hi⟩
  refine ⟨γ,?_⟩
  intro y hy
  have hrow : (fun j=>(rationalGL (n+1) K γ*g).val (Fin.last n) j) =
      diagVec (Fin (n+1)) K x ᵥ* g.val := by
    funext j
    rw [← hγ]
    simp [rationalGL,Whittaker.lastMatrixRow,diagVec,Matrix.vecMul,dotProduct,Matrix.mul_apply]
  have he : diagVec (Fin (n+1)) K y ᵥ* (rationalGL (n+1) K γ*g).val =
      diagVec (Fin (n+1)) K (y ᵥ* γ.val) ᵥ* g.val := by
    rw [Units.val_mul,← Matrix.vecMul_vecMul]
    congr 1
    funext j
    simp [rationalGL,diagVec,Matrix.vecMul,dotProduct,map_sum,map_mul]
  have hny : y ᵥ* γ.val≠0 := by
    intro hz
    apply hy
    have hh := congrArg (· ᵥ* γ⁻¹.val) hz
    simpa [Matrix.vecMul_vecMul,← Units.val_mul] using hh
  rw [hrow,he]
  exact hxMin _ hny

/-- Once the bottom row is near-minimal, every nonzero rational row of
the actual projected complementary block has homogeneous module at
least a fixed positive multiple of the bottom diagonal module. The
constant is independent of all the parabolic coordinates. -/
theorem exists_projectedLineModule_lowerBound (n : ℕ) :
    ∃ c : ℝ,0<c ∧
      ∀ (h : normOneGL (n+1) K) (a : (Adele K)ˣ) (u : Fin (n+1)→Adele K)
        (k : compactNormOne (n+2) K),
        NearMinimalBottom ((normOneParabolicElement (Nat.succ_pos n) h a u).val.val * k.val.val) →
        ∀ y : Fin (n+1)→K,y≠0 →
        c*unitModule K a≤rowModule (diagVec (Fin (n+1)) K y ᵥ* (normalizedLevi h a).val) := by
  let C := (adelicCompactGL (n+2) K : Set (AdelicGL (n+2) K))
  obtain ⟨B,hB,hDist⟩ := exists_rowModule_compactMul_bound C (isCompact_adelicCompactGL (n+2) K)
  have hBp : 0<B := zero_lt_one.trans_le hB
  let ε : ℝ := (4*B*B)⁻¹
  have hε : 0<ε := inv_pos.mpr (by positivity)
  obtain ⟨c,hc,hShort⟩ := exists_shortened_projectedRow (K:=K) (n:=n) ε hε
  refine ⟨c,hc,?_⟩
  intro h a u k hmin y hy
  let A := normalizedLevi h a
  let p := (normOneParabolicElement (Nat.succ_pos n) h a u).val.val
  let t := Idele.unitsEquiv.symm a
  have ha : Idele.toAdele t=(a:Adele K) := congrArg Units.val (Idele.unitsEquiv.apply_symm_apply a)
  have hp : p=lineParabolicElement A a u := rfl
  have hkp : k.val.val∈C := k.property
  have hkinv : k.val.val⁻¹∈C := (adelicCompactGL (n+2) K).inv_mem hkp
  let e : Fin (n+2)→K := Fin.snoc 0 1
  have he : e≠0 := by
    intro hz
    have hi := congrFun hz (Fin.last (n+1))
    simp [e] at hi
  let ep := diagVec (Fin (n+2)) K e
  have hE : IsMaxRowIdele ep 1 := by
    intro v
    constructor
    · intro i
      induction i using Fin.lastCases <;> simp [ep,e,diagVec]
    · exact ⟨Fin.last _,by simp [ep,e,diagVec]⟩
  have hrowp : (fun j=>p.val (Fin.last (n+1)) j) = Idele.toAdele t • ep := by
    funext i
    induction i using Fin.lastCases <;> simp [hp,ep,e,diagVec,ha,lineParabolicElement_val]
  have hrowpk : (fun j=>(p*k.val.val).val (Fin.last (n+1)) j) =
      (Idele.toAdele t • ep) ᵥ* k.val.val.val := by
    rw [← hrowp]
    rfl
  have hbottom : rowModule (Idele.toAdele t • ep)=Idele.moduleCharacter t := by
    rw [rowModule_smul hE,rowModule_eq_moduleCharacter hE,map_one,mul_one]
  obtain ⟨t1,ht1⟩ := exists_maxRowIdele_vecMul (hE.smul t) k.val.val
  have hback : ((Idele.toAdele t • ep) ᵥ* k.val.val.val) ᵥ* (k.val.val⁻¹).val =
      Idele.toAdele t • ep := by
    rw [Matrix.vecMul_vecMul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.vecMul_one]
  have htBack : IsMaxRowIdele (((Idele.toAdele t • ep) ᵥ* k.val.val.val) ᵥ* (k.val.val⁻¹).val) t := by
    simpa only [hback,map_one,mul_one] using hE.smul t
  have hlow := hDist _ _ t1 t hkinv ht1 htBack
  rw [hback,hbottom,← hrowpk] at hlow
  by_contra! hs
  let x := diagVec (Fin (n+1)) K y ᵥ* A.val
  obtain ⟨r,hr⟩ := exists_maxRowIdele_rationalVecMul hy A
  let z := Idele.toAdele t⁻¹ • x
  have hz := hr.smul t⁻¹
  have hzc : rowModule z≤c := by
    rw [show z=Idele.toAdele t⁻¹ • x from rfl,rowModule_smul hr,map_inv,
      inv_mul_le_iff₀ (Idele.moduleCharacter_pos t)]
    change rowModule x < c*Idele.moduleCharacter t at hs
    simpa only [mul_comm] using hs.le
  let w := dotProduct (diagVec (Fin (n+1)) K y) u
  obtain ⟨m,b,d,hm,hsmall⟩ := hShort z _ w hz hzc
  let q : Fin (n+2)→K := Fin.snoc (((m:K)*(b:K)) • y) d
  have hq : q≠0 := by
    intro hzero
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    have hzero' := congrFun hzero i.castSucc
    simp only [q,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hzero'
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hm.ne') b.ne_zero) hi) hzero'
  let z' : Fin (n+2)→Adele K := Fin.snoc (((m:Adele K)*Idele.toAdele (Idele.diag b)) • z)
    ((m:Adele K)*Idele.toAdele (Idele.diag b)*w+algebraMap K (Adele K) d)
  have hqrow : diagVec (Fin (n+2)) K q ᵥ* p.val=Idele.toAdele t • z' := by
    have hqv : diagVec (Fin (n+2)) K q =
        Fin.snoc (((m:Adele K)*Idele.toAdele (Idele.diag b)) • diagVec (Fin (n+1)) K y)
          (algebraMap K (Adele K) d) := by
      funext i
      induction i using Fin.lastCases <;>
        simp [diagVec,q,smul_eq_mul,map_mul]
    rw [hqv,hp,vecMul_snoc_lineParabolic]
    funext i
    induction i using Fin.lastCases
    · simp only [z',Fin.snoc_last,Pi.smul_apply,smul_eq_mul,ha,w]
      congr 1
      rw [smul_dotProduct,smul_eq_mul]
    · rename_i i
      simp only [z',Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul,z,x]
      rw [Matrix.smul_vecMul]
      simp only [Pi.smul_apply,smul_eq_mul,ha]
      rw [show Idele.toAdele t⁻¹=(↑a⁻¹:Adele K) from by
        change (Idele.unitsEquiv t⁻¹).val=_
        rw [map_inv,Idele.unitsEquiv.apply_symm_apply]]
      have hav : (a:Adele K)*(↑a⁻¹:Adele K)=1 := a.val_inv
      calc
        _ = ((a:Adele K)*(↑a⁻¹:Adele K))*((m:Adele K)*Idele.toAdele (Idele.diag b))*
              (diagVec (Fin (n+1)) K y ᵥ* A.val) i := by rw [hav,one_mul]
        _ = _ := by ring
  obtain ⟨j,hj⟩ := exists_maxRowIdele_rationalVecMul hq p
  have hj' : IsMaxRowIdele (Idele.toAdele t • z') j := by simpa only [hqrow] using hj
  have hz' : IsMaxRowIdele z' (t⁻¹*j) := by
    have hh := hj'.smul t⁻¹
    rw [smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at hh
    exact hh
  have hqbound : rowModule (diagVec (Fin (n+2)) K q ᵥ* p.val)≤
      Idele.moduleCharacter t*ε := by
    rw [hqrow,rowModule_smul hz']
    exact mul_le_mul_of_nonneg_left hsmall (Idele.moduleCharacter_pos t).le
  obtain ⟨j',hj'⟩ := exists_maxRowIdele_vecMul hj k.val.val
  have hqk := hDist _ _ j j' hkp hj hj'
  rw [Matrix.vecMul_vecMul,← Units.val_mul] at hqk
  have hm' := hmin q hq
  have hfinal : Idele.moduleCharacter t≤B*(2*(B*(Idele.moduleCharacter t*ε))) :=
    hlow.trans (mul_le_mul_of_nonneg_left
      (hm'.trans (mul_le_mul_of_nonneg_left
        (hqk.trans (mul_le_mul_of_nonneg_left hqbound hBp.le)) (by norm_num))) hBp.le)
  have htpos := Idele.moduleCharacter_pos t
  have hεeq : B*(2*(B*ε))=1/2 := by
    dsimp [ε]
    field_simp [hBp.ne'] <;> norm_num
  have hfin : Idele.moduleCharacter t≤(Idele.moduleCharacter t)/2 := by
    calc
      _ ≤ _ := hfinal
      _ = (Idele.moduleCharacter t)*(B*(2*(B*ε))) := by ring
      _ = _ := by rw [hεeq]; ring
  linarith

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
