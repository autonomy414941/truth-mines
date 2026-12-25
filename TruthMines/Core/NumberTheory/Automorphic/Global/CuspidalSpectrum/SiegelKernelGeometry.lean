/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.BorelHaar
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.GLKernelBound
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.QuotientHeight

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
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
local notation "N" => Pattern.grp (Pattern.full (r+1)) (Adele K)
local notation "D" => normOneTorus (r+1) K
local notation "G" => AdelicGL (r+1) K

def siegelTorus (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0) : D :=
  ⟨fun i=>moduleCenter K (s i),by
    change (∏ i,Idele.moduleCharacter (moduleCenter K (s i)))=1
    simp only [moduleCenter_module,←Real.exp_sum,hs,Real.exp_zero]⟩

@[simp] theorem ideleDiag_siegelTorus (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0) :
    ideleDiag (siegelTorus (K:=K) s hs).val=siegelDiagonal s := rfl

def torusLog (t : D) : Fin (r+1)→ℝ := fun i=>Real.log (Idele.moduleCharacter (t.val i))

theorem torusLog_sum (t : D) : ∑ i,torusLog t i=0 := by
  have he : ∏ i,Idele.moduleCharacter (t.val i)=1 := t.property
  rw [←Real.log_one,←he,Real.log_prod (fun i _=>(Idele.moduleCharacter_pos (t.val i)).ne')]
  rfl

def torusUnit (t : D) : Fin (r+1)→Idele K := fun i=>t.val i*moduleCenter K (-torusLog t i)

theorem torusUnit_module (t : D) (i : Fin (r+1)) : Idele.moduleCharacter (torusUnit t i)=1 := by
  rw [torusUnit,map_mul,moduleCenter_module,torusLog,Real.exp_neg,Real.exp_log (Idele.moduleCharacter_pos _)]
  exact mul_inv_cancel₀ (Idele.moduleCharacter_pos _).ne'

theorem torusUnit_split (t : D) :
    t.val=torusUnit t * fun i=>moduleCenter K (torusLog t i) := by
  funext i
  simp only [torusUnit,Pi.mul_apply,moduleCenter_neg,mul_assoc,inv_mul_cancel,mul_one]

theorem continuous_torusLog : Continuous (torusLog (r:=r) (K:=K)) := by
  apply continuous_pi
  intro i
  exact (Idele.continuous_moduleCharacter.comp ((continuous_apply i).comp continuous_subtype_val)).log
    (fun t=>(Idele.moduleCharacter_pos _).ne')

theorem continuous_torusUnit : Continuous (torusUnit (K:=K) (r:=r)) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_subtype_val).mul
    (continuous_moduleCenter.comp ((continuous_apply i).comp continuous_torusLog).neg)

/-- A compact diagonal shell gives an enlarged compact torus family
and a fixed wider Siegel chamber, uniformly in the original chamber. -/
theorem torusShell_siegel {C : Set D} (hC : IsCompact C) (c : ℝ) :
    ∃ T : Set (Fin (r+1)→Idele K),IsCompact T ∧ ∃ d : ℝ,
    ∀ (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0),
      (∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) →
      ∀ t∈C, ∃ q∈T,(∀ i,Idele.moduleCharacter (q i)=1) ∧
        ∃ a : Fin (r+1)→ℝ,(∑ i,a i)=0 ∧
          (∀ i j : Fin (r+1),i.val+1=j.val→d≤a i-a j) ∧
          ideleDiag ((siegelTorus s hs)*t).val=ideleDiag q*siegelDiagonal a := by
  let T := torusUnit '' C
  let L := ⋃ i : Fin (r+1),(fun t : D=>|torusLog t i|) '' C
  have hL : IsCompact L := isCompact_iUnion fun i=>hC.image
    (continuous_abs.comp ((continuous_apply i).comp continuous_torusLog))
  obtain ⟨M,hM⟩ := hL.bddAbove
  refine ⟨T,hC.image continuous_torusUnit,c-2*M,?_⟩
  intro s hs hc t ht
  refine ⟨torusUnit t,⟨t,ht,rfl⟩,torusUnit_module t,s+torusLog t,?_,?_,?_⟩
  · simp only [Pi.add_apply,Finset.sum_add_distrib,hs,torusLog_sum,add_zero]
  · intro i j hij
    have hi : |torusLog t i|≤M := hM (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)
    have hj : |torusLog t j|≤M := hM (mem_iUnion.mpr ⟨j,t,ht,rfl⟩)
    simp only [Pi.add_apply]
    linarith [(abs_le.mp hi).1,(abs_le.mp hj).2,hc i j hij]
  · rw [siegelDiagonal,←ideleDiag_mul]
    congr 1
    funext i
    change moduleCenter K (s i)*t.val i=torusUnit t i*moduleCenter K (s i+torusLog t i)
    rw [moduleCenter_add,torusUnit,moduleCenter_neg]
    simp [mul_assoc,mul_left_comm,mul_comm]

/-- Uniform compactness of the inverse positive-chamber conjugates of
a compact family in the true upper-unipotent group. -/
theorem compact_chamberConjugates {U : Set N} (hU : IsCompact U) (c : ℝ) :
    ∃ C : Set N, IsCompact C ∧
      ∀ u∈U,∀ s : Fin (r+1)→ℝ,
        (∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) →
        chamberConjugation s u∈C := by
  let e := homeomorphCoords (Pattern.full (r+1)) K
  let H := ⋃ α : PositiveRoot r,(fun u : N=>(e u α).height) '' U
  have hH : IsCompact H := isCompact_iUnion fun α=>hU.image
    (Adele.continuous_height.comp ((continuous_apply α).comp e.continuous))
  obtain ⟨M,hM⟩ := hH.bddAbove
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  let C := e ⁻¹' (univ.pi fun _ : PositiveRoot r=>{x : Adele K | x.height≤Real.exp A*max 1 M})
  refine ⟨C,e.isCompact_preimage.mpr (isCompact_univ_pi fun _=>Adele.isCompact_height_le _),?_⟩
  intro u hu s hs α _
  have hroot : -rootExponent s α≤A := by
    have hh : s α.val.2-s α.val.1≤A := chamber_reverse_bound s c _ (le_max_left _ _) (le_max_right _ _) hs (le_of_lt α.property)
    simpa only [rootExponent,neg_sub] using hh
  have hscalar : (Idele.toAdele (rootScale (K:=K) s α)).height≤Real.exp A := by
    rw [rootScale,moduleCenter_height]
    exact max_le (Real.one_le_exp_iff.mpr (by positivity)) (Real.exp_le_exp.mpr hroot)
  have hu' : (e u α).height≤max 1 M := (hM (mem_iUnion.mpr ⟨α,u,hu,rfl⟩)).trans (le_max_right _ _)
  change (e ((e.symm) (coordinateScale (rootScale s) (e u))) α).height≤_
  rw [e.apply_symm_apply]
  exact (Adele.height_mul _ _).trans (mul_le_mul hscalar hu'
    (Adele.height_pos _).le (Real.exp_pos _).le)

/-- On a fixed lower-bounded chamber, the modular exponential product
controls both the positive and negative individual logarithms. -/
theorem chamber_log_abs_le (c : ℝ) (s : Fin (r+1)→ℝ) (hs : ∑ i,s i=0)
    (hc : ∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) (i : Fin (r+1)) :
    |s i| ≤ s 0-s (Fin.last r)+2*((r+1:ℕ):ℝ)*max 0 (-c) := by
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  have hrev : ∀ i j : Fin (r+1),i≤j→s j-s i≤A := fun i j hij=>
    chamber_reverse_bound s c _ (le_max_left _ _) (le_max_right _ _) hc hij
  have htop : s (Fin.last r)≤A := by
    by_contra hn
    have hp (j : Fin (r+1)) : 0<s j := by linarith [hrev j (Fin.last r) (Fin.le_last j)]
    exact (Finset.sum_pos (fun j _=>hp j) Finset.univ_nonempty).ne' hs
  have hbottom : -A≤s 0 := by
    by_contra hn
    have hp (j : Fin (r+1)) : s j<0 := by linarith [hrev 0 j (Fin.zero_le j)]
    exact (Finset.sum_neg (fun j _=>hp j) Finset.univ_nonempty).ne hs
  apply abs_le.mpr
  constructor <;> dsimp [A] at * <;> linarith [hrev 0 i (Fin.zero_le i),hrev i (Fin.last r) (Fin.le_last i)]

theorem chamberBeta_eq_exp (s : Fin (r+1)→ℝ) :
    chamberBeta s=Real.exp (s 0-s (Fin.last r)) := by
  rw [chamberBeta,←Real.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc s,Fin.sum_univ_succ s]


/-- The actual rational-orbit matrix height, including inverse entries,
is polynomially controlled by the whole chamber product on every
compact-coordinate Siegel set. -/
theorem siegelCoordinates_quotientHeight (U : Set N) (T : Set (Fin (r+1)→Idele K))
    (hU : IsCompact U) (hT : IsCompact T) (c : ℝ) :
    ∃ B≥1,∀ u∈U,∀ q∈T,∀ s : Fin (r+1)→ℝ,(∑ i,s i)=0 →
      (∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) →
      ∀ k∈adelicCompactGL (r+1) K,
      quotientGLHeight (u.val*ideleDiag q*siegelDiagonal s*k)≤B*chamberBeta s^((r+1)^3) := by
  let S₀ : Set G := (fun z : N×(Fin (r+1)→Idele K)=>z.1.val*ideleDiag z.2) '' (U×ˢT)
  have hS₀ : IsCompact S₀ := (hU.prod hT).image
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_ideleDiag.comp continuous_snd))
  let S₁ : Set G := adelicCompactGL (r+1) K
  have hS₁ : IsCompact S₁ := isCompact_adelicCompactGL _ _
  let S := (S₀∪S₀⁻¹)∪(S₁∪S₁⁻¹)
  have hS : IsCompact S := (hS₀.union hS₀.inv).union (hS₁.union hS₁.inv)
  obtain ⟨M,hM,hb⟩ := exists_compact_matrixEntry_bound S hS
  obtain ⟨C,hC,hadd⟩ := exists_adele_height_sum_bound K
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  let E := Real.exp (2*A)
  have hE : 1≤E := Real.one_le_exp_iff.mpr (by positivity)
  let H₀ := (C^(r+1)*(M^2*E)^(r+1))
  have hME : 1≤M^2*E := by
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ hM (n:=2)) hE zero_le_one (pow_nonneg (zero_le_one.trans hM) _)
  have hD : 1≤H₀ := by
    simpa only [H₀,one_mul] using mul_le_mul (one_le_pow₀ hC (n:=r+1))
      (one_le_pow₀ hME (n:=r+1)) zero_le_one (pow_nonneg (zero_le_one.trans hC) _)
  refine ⟨H₀^((r+1)^2),one_le_pow₀ hD,?_⟩
  intro u hu q hq s hs hch k hk
  let g : G := u.val*ideleDiag q*siegelDiagonal s*k
  have hB : g=u.val*ideleDiag q*siegelDiagonal s*k := rfl
  have h₀ : u.val*ideleDiag q∈S₀ := ⟨(u,q),⟨hu,hq⟩,rfl⟩
  have hk₀ : k∈S₁ := hk
  have hscalar (i : Fin (r+1)) (sgn : Bool) :
      (Idele.toAdele (moduleCenter K (if sgn then s i else -s i))).height ≤ E*chamberBeta s := by
    have hh := chamber_log_abs_le c s hs hch i
    have hsabs : |s i|≤s 0-s (Fin.last r)+2*A := by
      convert hh using 1 <;> simp [A,mul_assoc]
    have hsgn : (if sgn then s i else -s i)≤|s i| := by
      cases sgn <;> simp only [Bool.false_eq_true,↓reduceIte] <;> simp [le_abs_self,neg_le_abs]
    rw [moduleCenter_height,chamberBeta_eq_exp,←Real.exp_add]
    apply max_le
    · apply Real.one_le_exp_iff.mpr
      linarith [abs_nonneg (s i)]
    · apply Real.exp_le_exp.mpr
      exact hsgn.trans (hsabs.trans_eq (by ring))
  have hentry (X Y : G) (hX : X∈S) (hY : Y∈S) (sgn : Bool) (i j : Fin (r+1)) :
      ((X*siegelDiagonal (fun l=>if sgn then s l else -s l)*Y).val i j).height≤
        H₀*chamberBeta s^(r+1) := by
    have he : (X*siegelDiagonal (fun l=>if sgn then s l else -s l)*Y).val i j =
        ∑ l : Fin (r+1), X.val i l*Idele.toAdele (moduleCenter K (if sgn then s l else -s l))*Y.val l j := by
      rw [Units.val_mul,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [Units.val_mul,siegelDiagonal,ideleDiag,Gn.val_diag,Matrix.mul_diagonal]
      rfl
    rw [he]
    have hsum := hadd (Finset.univ : Finset (Fin (r+1)))
      (fun l=>X.val i l*Idele.toAdele (moduleCenter K (if sgn then s l else -s l))*Y.val l j)
    rw [Finset.card_univ,Fintype.card_fin] at hsum
    have hprod : (∏ l : Fin (r+1),(X.val i l*Idele.toAdele
        (moduleCenter K (if sgn then s l else -s l))*Y.val l j).height)≤
        (M^2*E*chamberBeta s)^(r+1) := by
      calc
        _ ≤ ∏ _l : Fin (r+1),M^2*E*chamberBeta s := by
          apply Finset.prod_le_prod₀ (fun _ _=>(Adele.height_pos _).le)
          intro l _
          calc
            _ ≤ (X.val i l).height*(Idele.toAdele (moduleCenter K (if sgn then s l else -s l))).height*
                (Y.val l j).height := (Adele.height_mul _ _).trans
                  (mul_le_mul_of_nonneg_right (Adele.height_mul _ _) (Adele.height_pos _).le)
            _ ≤ M*(E*chamberBeta s)*M := mul_le_mul
              (mul_le_mul (hb X hX i l).1 (hscalar l sgn) (Adele.height_pos _).le (zero_le_one.trans hM))
              (hb Y hY l j).1 (Adele.height_pos _).le
                (mul_nonneg (zero_le_one.trans hM) (mul_nonneg (zero_le_one.trans hE) (chamberBeta_pos s).le))
            _ = _ := by ring
        _ = _ := by simp
    exact hsum.trans ((mul_le_mul_of_nonneg_left hprod (pow_nonneg (zero_le_one.trans hC) _)).trans_eq (by
      rw [mul_pow];unfold H₀;ring))
  have hplus (i j : Fin (r+1)) : (g.val i j).height≤H₀*chamberBeta s^(r+1) := by
    exact hentry _ _ (Or.inl (Or.inl h₀)) (Or.inr (Or.inl hk₀)) true i j
  have hminus (i j : Fin (r+1)) : ((g⁻¹ : G).val i j).height≤H₀*chamberBeta s^(r+1) := by
    have he : g⁻¹=k⁻¹*siegelDiagonal (fun i=>-s i)*(u.val*ideleDiag q)⁻¹ := by
      rw [hB,_root_.mul_inv_rev,_root_.mul_inv_rev,siegelDiagonal_inv_eq]
      group
    rw [he]
    exact hentry _ _ (Or.inr (Or.inr (Set.inv_mem_inv.mpr hk₀)))
      (Or.inl (Or.inr (Set.inv_mem_inv.mpr h₀))) false i j
  have hmat (M₀ : Matrix (Fin (r+1)) (Fin (r+1)) (Adele K))
      (hM₀ : ∀ i j,(M₀ i j).height≤H₀*chamberBeta s^(r+1)) :
      adelicMatrixEntryHeight M₀≤H₀^((r+1)^2)*chamberBeta s^((r+1)^3) := by
    unfold adelicMatrixEntryHeight
    calc
      _ ≤ ∏ _i : Fin (r+1),∏ _j : Fin (r+1),H₀*chamberBeta s^(r+1) :=
        Finset.prod_le_prod₀ (fun _ _=>Finset.prod_nonneg fun _ _=>(Adele.height_pos _).le)
          (fun i _=>Finset.prod_le_prod₀ (fun _ _=>(Adele.height_pos _).le) (fun j _=>hM₀ i j))
      _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul,mul_pow];ring_nf
  have hheight : adelicGLHeight g≤H₀^((r+1)^2)*chamberBeta s^((r+1)^3) :=
    max_le (hmat g.val hplus) (hmat (g⁻¹ : G).val hminus)
  have hqle : quotientGLHeight g≤adelicGLHeight g := by
    have hh := ciInf_le (bddBelow_adelicGLHeight_rationalOrbit g) (1:GeneralLinearGroup (Fin (r+1)) K)
    simpa only [quotientGLHeight,map_one,one_mul] using hh
  exact hqle.trans hheight

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
