/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.BorelDiagonal
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SiegelCover

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def torusModule (n : ℕ) (K : Type*) [Field K] [NumberField K] : (Fin n→Idele K)→*ℝ where
  toFun t := ∏ i,Idele.moduleCharacter (t i)
  map_one' := by simp
  map_mul' t u := by simp [Finset.prod_mul_distrib]

def normOneTorus (n : ℕ) (K : Type*) [Field K] [NumberField K] : Subgroup (Fin n→Idele K) :=
  (torusModule n K).ker

theorem continuous_torusModule : Continuous (torusModule n K) := by
  change Continuous (fun t : Fin n→Idele K=>∏ i,Idele.moduleCharacter (t i))
  exact continuous_finsetProd _ (fun i _=>Idele.continuous_moduleCharacter.comp (continuous_apply i))

theorem isClosed_normOneTorus : IsClosed (normOneTorus n K : Set (Fin n→Idele K)) :=
  isClosed_eq continuous_torusModule continuous_const

instance normOneTorus_locallyCompactSpace : LocallyCompactSpace (normOneTorus n K) :=
  isClosed_normOneTorus.locallyCompactSpace

instance normOneTorus_secondCountableTopology : SecondCountableTopology (normOneTorus n K) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def normOneBorel (n : ℕ) (K : Type*) [Field K] [NumberField K] : Subgroup (normOneGL n K) :=
  (upperBorel (F:=Adele K) n).comap (normOneGL n K).subtype

theorem isClosed_normOneBorel : IsClosed (normOneBorel n K : Set (normOneGL n K)) :=
  isClosed_upperBorel.preimage continuous_subtype_val

theorem normOne_borel_factorization (r : ℕ) (g : normOneGL (r+1) K) :
    ∃ b : normOneBorel (r+1) K,∃ k : compactNormOne (r+1) K,g=b.val*k.val := by
  obtain ⟨b,k,hg,hb,hk⟩ := adelic_upperBorel_factorization r g.val
  have hkn := determinantModulus_adelicCompactGL hk
  have hbn : determinantModulus (r+1) K b=1 := by
    have h := g.property
    change determinantModulus (r+1) K g.val=1 at h
    rw [hg,map_mul,hkn,mul_one] at h
    exact h
  exact ⟨⟨⟨b,hbn⟩,hb⟩,⟨⟨k,hkn⟩,hk⟩,Subtype.ext hg⟩

local notation "B" => normOneBorel n K
local notation "D" => normOneTorus n K
local notation "N" => Pattern.grp (Pattern.full n) (Adele K)

def borelForget (b : B) : upperBorel (F:=Adele K) n := ⟨b.val.val,b.property⟩

def borelDiagonal : B →* D where
  toFun b := ⟨fun i=>Idele.unitsEquiv.symm (upperBorelDiagonal n (borelForget b) i),by
    have h := b.val.property
    change determinantModulus n K b.val.val=1 at h
    change torusModule n K _=1
    change unitModule K (Gn.det b.val.val)=1 at h
    rw [show Gn.det b.val.val=∏ i,upperBorelDiagonal n (borelForget b) i from upperBorelDiagonal_det (borelForget b),
      map_prod] at h
    exact h⟩
  map_one' := by
    apply Subtype.ext
    funext i
    change Idele.unitsEquiv.symm (upperBorelDiagonal n 1 i)=1
    simp
  map_mul' x y := by
    apply Subtype.ext
    funext i
    change Idele.unitsEquiv.symm (upperBorelDiagonal n (borelForget (x*y)) i)=
      Idele.unitsEquiv.symm (upperBorelDiagonal n (borelForget x) i)*
      Idele.unitsEquiv.symm (upperBorelDiagonal n (borelForget y) i)
    rw [show borelForget (x*y)=borelForget x*borelForget y from rfl,map_mul]
    exact map_mul Idele.unitsEquiv.symm _ _

theorem borelDiagonal_val (b : B) (i : Fin n) :
    Idele.toAdele ((borelDiagonal b).val i)=b.val.val i i := rfl

theorem continuous_borelDiagonal : Continuous (borelDiagonal (n:=n) (K:=K)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have hf : Continuous (borelForget (n:=n) (K:=K)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun b : B=>b.val.val)
    exact continuous_subtype_val.comp continuous_subtype_val
  exact Idele.continuous_unitsEquiv_symm.comp ((continuous_apply i).comp (continuous_upperBorelDiagonal.comp hf))

theorem borel_unipotent_mem (b : B) :
    b.val.val*(ideleDiag (borelDiagonal b).val)⁻¹∈(Pattern.full n).grp (Adele K) := by
  intro i j hij
  have hij' : ¬i<j := hij
  change (b.val.val*(ideleDiag (borelDiagonal b).val)⁻¹).val i j=_
  rw [Units.val_mul,show (ideleDiag (borelDiagonal b).val)⁻¹=
    Gn.diag (fun i=>(Idele.unitsEquiv ((borelDiagonal b).val i))⁻¹) from by
      rw [ideleDiag,←map_inv];rfl,Gn.val_diag,Matrix.mul_diagonal]
  by_cases he : i=j
  · subst j
    rw [Matrix.one_apply_eq,←borelDiagonal_val b i]
    change (Idele.unitsEquiv ((borelDiagonal b).val i)).val*
      ((Idele.unitsEquiv ((borelDiagonal b).val i))⁻¹).val=1
    exact Units.val_inv _
  · have hzero : b.val.val i j=0 := b.property.1 (lt_of_le_of_ne (le_of_not_gt hij') (Ne.symm he))
    rw [hzero,zero_mul,Matrix.one_apply_ne he]

def borelUnipotent (b : B) : N :=
  ⟨b.val.val*(ideleDiag (borelDiagonal b).val)⁻¹,borel_unipotent_mem b⟩

theorem continuous_borelUnipotent : Continuous (borelUnipotent (n:=n) (K:=K)) := by
  apply continuous_induced_rng.mpr
  exact (continuous_subtype_val.comp continuous_subtype_val).mul
    (continuous_ideleDiag.comp (continuous_subtype_val.comp continuous_borelDiagonal)).inv

theorem unipotent_detModule (u : N) : determinantModulus n K u.val=1 := by
  change unitModule K (Gn.det u.val)=1
  rw [show Gn.det u.val=1 from Units.ext u.property.det,map_one]

def borelElement (t : D) (u : N) : B :=
  ⟨⟨u.val*ideleDiag t.val,by
    change determinantModulus n K _=1
    rw [map_mul,unipotent_detModule,one_mul,ideleDiag_detModulus]
    exact t.property⟩,
    (upperBorel (F:=Adele K) n).mul_mem (mem_upperBorel_of_mem_unipotent u.val u.property)
      (by rw [ideleDiag,←diagonalInBorel_val];exact (diagonalInBorel _).property)⟩

@[simp] theorem borelElement_val (t : D) (u : N) :
    (borelElement t u).val.val=u.val*ideleDiag t.val := rfl

theorem borelDiagonal_borelElement (t : D) (u : N) : borelDiagonal (borelElement t u)=t := by
  apply Subtype.ext
  funext i
  apply Idele.unitsEquiv.injective
  apply Units.ext
  change Idele.toAdele ((borelDiagonal (borelElement t u)).val i)=Idele.toAdele (t.val i)
  have hdiag : u.val i i=1 := (u.property (lt_irrefl i)).trans (Matrix.one_apply_eq i)
  rw [borelDiagonal_val,borelElement_val,Units.val_mul,ideleDiag,Gn.val_diag,Matrix.mul_diagonal,hdiag,one_mul]
  rfl

theorem borelUnipotent_borelElement (t : D) (u : N) :
    borelUnipotent (borelElement t u)=u := by
  apply Subtype.ext
  change (u.val*ideleDiag t.val)*(ideleDiag (borelDiagonal (borelElement t u)).val)⁻¹=u.val
  rw [borelDiagonal_borelElement,mul_inv_cancel_right]

theorem borelElement_eq (b : B) : borelElement (borelDiagonal b) (borelUnipotent b)=b := by
  apply Subtype.ext
  apply Subtype.ext
  change (b.val.val*(ideleDiag (borelDiagonal b).val)⁻¹)*ideleDiag (borelDiagonal b).val=b.val.val
  simp [mul_assoc]

def normOneBorelHomeomorph : (D×N) ≃ₜ B where
  toFun z := borelElement z.1 z.2
  invFun b := (borelDiagonal b,borelUnipotent b)
  left_inv z := Prod.ext (borelDiagonal_borelElement z.1 z.2) (borelUnipotent_borelElement z.1 z.2)
  right_inv := borelElement_eq
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    exact (continuous_subtype_val.comp continuous_snd).mul
      (continuous_ideleDiag.comp (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := continuous_borelDiagonal.prodMk continuous_borelUnipotent

@[simp] theorem normOneBorelHomeomorph_apply (z : D×N) :
    normOneBorelHomeomorph z=borelElement z.1 z.2 := rfl

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
