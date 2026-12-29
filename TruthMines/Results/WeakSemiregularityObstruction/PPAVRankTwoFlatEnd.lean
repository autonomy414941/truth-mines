module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatDeckCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatRectCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD
local notation "S" => ppavFixedRectS
local notation "P" => ppavFixedRectP
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

/-- The four scalar channels of the genuine rank-two block endomorphisms:
identity, diagonal difference, symmetric and antisymmetric off-diagonals. -/
private def ppavPauliChannel (k:Fin 4) (A:Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ![(A 0 0+A 1 1)/2,(A 0 0-A 1 1)/2,
    (A 0 1+A 1 0)/2,(A 0 1-A 1 0)/2] k

private def ppavPauliM (k:Fin 4) : ℤ := ![0,0,1,1] k
private def ppavPauliS (k:Fin 4) : ℤ := ![0,1,0,1] k
private def ppavPauliSign (k:Fin 4) (m s:ℤ) : ℂ :=
  (-1:ℂ)^(ppavPauliM k*m+ppavPauliS k*s)

private theorem ppavNegOne_parity (m:ℤ) :
    (-1:ℂ)^m=if m%2=0 then 1 else -1 := by
  by_cases h:m%2=0
  · rw [ite_eq_left h]
    obtain ⟨k,rfl⟩ : ∃ k:ℤ,m=2*k:=⟨m/2,by omega⟩
    rw [zpow_mul,show (-1:ℂ)^(2:ℤ)=1 by norm_num,one_zpow]
  · rw [ite_eq_right h]
    obtain ⟨k,rfl⟩ : ∃ k:ℤ,m=2*k+1:=⟨(m-1)/2,by omega⟩
    rw [zpow_add₀ (by norm_num:(-1:ℂ)≠0),zpow_mul,
      show (-1:ℂ)^(2:ℤ)=1 by norm_num,one_zpow,zpow_one,one_mul]

/-- The genuine automorphy block has a scalar nonzero factor times a
parity sign and swap. Its conjugation therefore acts on these four
channels by the actual characters. -/
private theorem ppavPauliChannel_transform
    (A B:Matrix (Fin 2) (Fin 2) ℂ) (eb w:ℂ) (m s:ℤ)
    (h:B*ppavBlock2 eb w m s=ppavBlock2 eb w m s*A) (k:Fin 4) :
    ppavPauliChannel k B=ppavPauliSign k m s*ppavPauliChannel k A := by
  unfold ppavBlock2 at h
  rw [Matrix.mul_smul,Matrix.smul_mul] at h
  have h' : B*(ppavDiagSign m*ppavPermParity s)=(ppavDiagSign m*ppavPermParity s)*A :=
    by
      ext i j
      have e:=congrArg (fun mat:Matrix (Fin 2) (Fin 2) ℂ=>mat i j) h
      simp only [Matrix.smul_apply,smul_eq_mul] at e
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) e
  have e00:=congrArg (fun mat:Matrix (Fin 2) (Fin 2) ℂ=>mat 0 0) h'
  have e01:=congrArg (fun mat:Matrix (Fin 2) (Fin 2) ℂ=>mat 0 1) h'
  have e10:=congrArg (fun mat:Matrix (Fin 2) (Fin 2) ℂ=>mat 1 0) h'
  have e11:=congrArg (fun mat:Matrix (Fin 2) (Fin 2) ℂ=>mat 1 1) h'
  have hm:m%2=0∨m%2=1:=by omega
  have hs:s%2=0∨s%2=1:=by omega
  rcases hm with hm|hm <;> rcases hs with hs|hs <;> fin_cases k <;>
    simp [ppavPauliChannel,ppavPauliSign,ppavPauliM,ppavPauliS,
      ppavDiagSign,ppavPermParity,ppavNegOne_parity,hm,hs,
      zpow_add₀ (by norm_num:(-1:ℂ)≠0),Matrix.mul_apply,Fin.sum_univ_two] at e00 e01 e10 e11 ⊢ <;>
    first
    | linear_combination (1/2:ℂ)*e00+(1/2:ℂ)*e11
    | linear_combination (1/2:ℂ)*e00-(1/2:ℂ)*e11
    | linear_combination (1/2:ℂ)*e01+(1/2:ℂ)*e10
    | linear_combination (1/2:ℂ)*e01-(1/2:ℂ)*e10
    | linear_combination (1/2:ℂ)*e11+(1/2:ℂ)*e00
    | linear_combination (1/2:ℂ)*e11-(1/2:ℂ)*e00
    | linear_combination (1/2:ℂ)*e10+(1/2:ℂ)*e01
    | linear_combination (1/2:ℂ)*e10-(1/2:ℂ)*e01
    | linear_combination -(1/2:ℂ)*e00+(1/2:ℂ)*e11
    | linear_combination -(1/2:ℂ)*e00-(1/2:ℂ)*e11
    | linear_combination -(1/2:ℂ)*e01+(1/2:ℂ)*e10
    | linear_combination -(1/2:ℂ)*e01-(1/2:ℂ)*e10
    | linear_combination -(1/2:ℂ)*e11+(1/2:ℂ)*e00
    | linear_combination -(1/2:ℂ)*e11-(1/2:ℂ)*e00
    | linear_combination -(1/2:ℂ)*e10+(1/2:ℂ)*e01
    | linear_combination -(1/2:ℂ)*e10-(1/2:ℂ)*e01
    | linear_combination e00+e11
    | linear_combination e00-e11
    | linear_combination e01+e10
    | linear_combination e01-e10
    | linear_combination e11+e00
    | linear_combination e11-e00
    | linear_combination e10+e01
    | linear_combination e10-e01
    | linear_combination -e00+e11
    | linear_combination -e00-e11

private def ppavPauliDeckSign (j:Fin 3) (k:Fin 4) (L:LL) : ℂ :=
  ppavPauliSign k (ppavLatticeM L j) (ppavLatticeS L j)

private theorem ppavPauliDeckSign_zero (j:Fin 3) (k:Fin 4) : ppavPauliDeckSign j k 0=1 := by
  simp [ppavPauliDeckSign,ppavPauliSign,ppavLatticeM_zero,ppavLatticeS_zero]

private theorem ppavPauliDeckSign_add (j:Fin 3) (k:Fin 4) (L K:LL) :
    ppavPauliDeckSign j k (L+K)=ppavPauliDeckSign j k L*ppavPauliDeckSign j k K := by
  unfold ppavPauliDeckSign ppavPauliSign
  rw [ppavLatticeM_add,ppavLatticeS_add,Pi.add_apply,Pi.add_apply]
  rw [show ppavPauliM k*(ppavLatticeM L j+ppavLatticeM K j)+
      ppavPauliS k*(ppavLatticeS L j+ppavLatticeS K j)=
      (ppavPauliM k*ppavLatticeM L j+ppavPauliS k*ppavLatticeS L j)+
       (ppavPauliM k*ppavLatticeM K j+ppavPauliS k*ppavLatticeS K j) by ring,
      zpow_add₀ (by norm_num:(-1:ℂ)≠0)]

private theorem ppavPauliDeckSign_evenX (j:Fin 3) (k:Fin 4) (a:Fin 3) :
    ppavPauliDeckSign j k (d5LatticeEvenX a)=1 := by
  rw [ppavPauliDeckSign,ppavPauliSign,(d5LatticeEvenX_coords a).1,
    (d5LatticeEvenX_coords a).2]
  fin_cases j <;> fin_cases a <;> fin_cases k <;> norm_num [ppavPauliM,ppavPauliS]

private theorem ppavPauliDeckSign_evenY (j:Fin 3) (k:Fin 4) (a:Fin 3) :
    ppavPauliDeckSign j k (d5LatticeEvenY a)=1 := by
  rw [ppavPauliDeckSign,ppavPauliSign,(d5LatticeEvenY_coords a).1,
    (d5LatticeEvenY_coords a).2]
  fin_cases j <;> fin_cases a <;> fin_cases k <;> norm_num [ppavPauliM,ppavPauliS]

private theorem ppavPauliDeckSign_sq (j:Fin 3) (k:Fin 4) (L:LL) :
    ppavPauliDeckSign j k L*ppavPauliDeckSign j k L=1 := by
  unfold ppavPauliDeckSign ppavPauliSign
  rw [←zpow_add₀ (by norm_num:(-1:ℂ)≠0),←two_mul,zpow_mul,
    show (-1:ℂ)^(2:ℤ)=1 by norm_num,one_zpow]

/-- Every non-identity Pauli channel has a nontrivial character on the
actual central lattice, not just on a formal two-generator group. -/
private theorem ppavPauliDeckSign_nontrivial (j:Fin 3) (k:Fin 4) (hk:k≠0) :
    ∃ L:LL,ppavPauliDeckSign j k L≠1 := by
  fin_cases k
  · contradiction
  · refine ⟨d5LatticeHalfY,?_⟩
    rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfY_coords.1,d5LatticeHalfY_coords.2]
    norm_num [ppavPauliM,ppavPauliS]
  · fin_cases j
    · refine ⟨d5LatticeHalfX0,?_⟩
      rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfX0_coords.1,d5LatticeHalfX0_coords.2]
      norm_num [ppavPauliM,ppavPauliS]
    · refine ⟨d5LatticeHalfX1,?_⟩
      rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfX1_coords.1,d5LatticeHalfX1_coords.2]
      norm_num [ppavPauliM,ppavPauliS]
    · refine ⟨d5LatticeHalfX0,?_⟩
      rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfX0_coords.1,d5LatticeHalfX0_coords.2]
      norm_num [ppavPauliM,ppavPauliS]
  · fin_cases j
    · refine ⟨d5LatticeHalfX0,?_⟩
      rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfX0_coords.1,d5LatticeHalfX0_coords.2]
      norm_num [ppavPauliM,ppavPauliS]
    · refine ⟨d5LatticeHalfX1,?_⟩
      rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfX1_coords.1,d5LatticeHalfX1_coords.2]
      norm_num [ppavPauliM,ppavPauliS]
    · refine ⟨d5LatticeHalfX0,?_⟩
      rw [ppavPauliDeckSign,ppavPauliSign,d5LatticeHalfX0_coords.1,d5LatticeHalfX0_coords.2]
      norm_num [ppavPauliM,ppavPauliS]

private abbrev ppavPauliFlatDeck (j:Fin 3) (k:Fin 4) : ppavIncidenceDeck M₀ :=
  ppavFlatCharacterDeck (ppavPauliDeckSign j k) (ppavPauliDeckSign_zero j k)
    (ppavPauliDeckSign_add j k) (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k)

private theorem ppavPauliChannel_reconstruct (A:Matrix (Fin 2) (Fin 2) ℂ) :
    A=!![ppavPauliChannel 0 A+ppavPauliChannel 1 A,
      ppavPauliChannel 2 A+ppavPauliChannel 3 A;
      ppavPauliChannel 2 A-ppavPauliChannel 3 A,
      ppavPauliChannel 0 A-ppavPauliChannel 1 A] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ppavPauliChannel] <;> ring

private theorem ppavPauliFlatField_transform (j:Fin 3) (k:Fin 4)
    (A:PV→Matrix (Fin 2) (Fin 2) ℂ) (eb:LL→ℂ)
    (hA:∀ L v,A (v+ppavZCoord L.val)*ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)=
      ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)*A v)
    (L:LL) (v:PV) :
    ppavPauliChannel k (A (v+ppavZCoord L.val))=ppavPauliDeckSign j k L*ppavPauliChannel k (A v) :=
  ppavPauliChannel_transform _ _ _ _ _ _ (hA L v) k

private def ppavPauliFlatSection (j:Fin 3) (k:Fin 4)
    (A:PV→Matrix (Fin 2) (Fin 2) ℂ) (eb:LL→ℂ)
    (hs:∀ r s,ContDiff ℝ ∞ (fun v=>A v r s))
    (hA:∀ L v,A (v+ppavZCoord L.val)*ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)=
      ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)*A v) : M₀ := by
  refine ⟨fun v=>ppavPauliChannel k (A v),?_,?_⟩
  · fin_cases k
    · exact ((hs 0 0).add (hs 1 1)).div_const 2
    · exact ((hs 0 0).sub (hs 1 1)).div_const 2
    · exact ((hs 0 1).add (hs 1 0)).div_const 2
    · exact ((hs 0 1).sub (hs 1 0)).div_const 2
  · constructor
    · intro a v
      have h:=ppavPauliFlatField_transform j k A eb hA (d5LatticeEvenX a) v
      rwa [d5LatticeEvenX_shift,ppavPauliDeckSign_evenX,one_mul] at h
    · intro a v
      have h:=ppavPauliFlatField_transform j k A eb hA (d5LatticeEvenY a) v
      rw [d5LatticeEvenY_shift,ppavPauliDeckSign_evenY,one_mul] at h
      simpa [d5AxisPhase] using h

private theorem ppavPauliFlatSection_fixed (j:Fin 3) (k:Fin 4)
    (A:PV→Matrix (Fin 2) (Fin 2) ℂ) (eb:LL→ℂ)
    (hs:∀ r s,ContDiff ℝ ∞ (fun v=>A v r s))
    (hA:∀ L v,A (v+ppavZCoord L.val)*ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)=
      ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)*A v)
    (L:LL) : (ppavPauliFlatDeck j k).T L (ppavPauliFlatSection j k A eb hs hA)=
      ppavPauliFlatSection j k A eb hs hA := by
  apply Subtype.ext
  funext v
  change ppavPauliDeckSign j k L*ppavPauliChannel k (A (v+ppavZCoord L.val))=ppavPauliChannel k (A v)
  rw [ppavPauliFlatField_transform j k A eb hA,←mul_assoc,ppavPauliDeckSign_sq,one_mul]

/-- The actual rank-two nonidentity channels are exact in degree two.
The identity channel is the scalar harmonic representative. -/
private theorem ppavPauliFlat_nonidentity_exact_two (j:Fin 3) (k:Fin 4) (hk:k≠0)
    (u:Fin 3→Fin 3→M₀) (hd:∀ i,u i i=0) (hs:∀ i l,u i l= -u l i)
    (hc:ppavRectClosed2 0 0 u)
    (hu:∀ i l L,(ppavPauliFlatDeck j k).T L (u i l)=u i l) :
    ∃ w:Fin 3→M₀,(∀ i L,(ppavPauliFlatDeck j k).T L (w i)=w i) ∧
      ∀ i l,ppavRectBoundary2 0 0 w i l=u i l := by
  let χ:=ppavPauliDeckSign j k
  obtain ⟨w,hw,he⟩:=ppavFlatCharacter_const_rep_two χ (ppavPauliDeckSign_zero j k)
    (ppavPauliDeckSign_add j k) (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k) u hd hs hc hu
  refine ⟨w,hw,fun i l=>?_⟩
  have hzero:=ppavFlatCharacter_mean_zero χ (ppavPauliDeckSign_zero j k) (ppavPauliDeckSign_add j k)
    (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k) (u i l) (hu i l)
    (ppavPauliDeckSign_nontrivial j k hk)
  have h:=he i l
  rw [hzero,show ppavTraceConst 0=0 by apply Subtype.ext;funext v;rfl] at h
  exact (sub_eq_zero.mp h).symm

private theorem ppavPauliFlat_nonidentity_exact_one (j:Fin 3) (k:Fin 4) (hk:k≠0)
    (u:Fin 3→M₀) (hc:∀ i l,D 0 0 i (u l)=D 0 0 l (u i))
    (hu:∀ i L,(ppavPauliFlatDeck j k).T L (u i)=u i) :
    ∃ w:M₀,(∀ L,(ppavPauliFlatDeck j k).T L w=w) ∧ ∀ i,D 0 0 i w=u i := by
  let χ:=ppavPauliDeckSign j k
  obtain ⟨w,hw,he⟩:=ppavFlatCharacter_const_rep_one χ (ppavPauliDeckSign_zero j k)
    (ppavPauliDeckSign_add j k) (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k) u hc hu
  refine ⟨w,hw,fun i=>?_⟩
  have hzero:=ppavFlatCharacter_mean_zero χ (ppavPauliDeckSign_zero j k) (ppavPauliDeckSign_add j k)
    (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k) (u i) (hu i)
    (ppavPauliDeckSign_nontrivial j k hk)
  have h:=he i
  rw [hzero,show ppavTraceConst 0=0 by apply Subtype.ext;funext v;rfl] at h
  exact (sub_eq_zero.mp h).symm

private def ppavPauliReconstruct (a:Fin 4→ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a 0+a 1,a 2+a 3;a 2-a 3,a 0-a 1]

private theorem ppavPauliCoord_reconstruct (a:Fin 4→ℂ) (k:Fin 4) :
    ppavPauliChannel k (ppavPauliReconstruct a)=a k := by
  fin_cases k <;> simp [ppavPauliChannel,ppavPauliReconstruct]

private theorem ppavPauliChannel_injective :
    Function.Injective (fun A:Matrix (Fin 2) (Fin 2) ℂ=>fun k=>ppavPauliChannel k A) := by
  intro A B h
  rw [ppavPauliChannel_reconstruct A,ppavPauliChannel_reconstruct B]
  simp only [congrFun h]

private theorem ppavPauliChannel_zero (k:Fin 4) :
    ppavPauliChannel k (0:Matrix (Fin 2) (Fin 2) ℂ)=0 := by
  fin_cases k <;> simp [ppavPauliChannel]

private theorem ppavPauliChannel_neg (k:Fin 4) (A:Matrix (Fin 2) (Fin 2) ℂ) :
    ppavPauliChannel k (-A)= -ppavPauliChannel k A := by
  fin_cases k <;> simp [ppavPauliChannel,Matrix.neg_apply] <;> ring

private theorem ppavPauliChannel_add (k:Fin 4) (A B:Matrix (Fin 2) (Fin 2) ℂ) :
    ppavPauliChannel k (A+B)=ppavPauliChannel k A+ppavPauliChannel k B := by
  fin_cases k <;> simp [ppavPauliChannel,Matrix.add_apply] <;> ring

private theorem ppavPauliChannel_sub (k:Fin 4) (A B:Matrix (Fin 2) (Fin 2) ℂ) :
    ppavPauliChannel k (A-B)=ppavPauliChannel k A-ppavPauliChannel k B := by
  rw [sub_eq_add_neg,ppavPauliChannel_add,ppavPauliChannel_neg,sub_eq_add_neg]

private theorem ppavPauliChannel_scalar (k:Fin 4) (a:ℂ) :
    ppavPauliChannel k (a • (1:Matrix (Fin 2) (Fin 2) ℂ))=if k=0 then a else 0 := by
  fin_cases k <;> simp [ppavPauliChannel,Matrix.smul_apply,smul_eq_mul]

/-- The converse parity calculation ensures that the reconstructed
primitive satisfies the original rank-two automorphy equation. -/
private theorem ppavPauliChannel_transform_converse
    (A B:Matrix (Fin 2) (Fin 2) ℂ) (eb w:ℂ) (m s:ℤ)
    (h:∀ k,ppavPauliChannel k B=ppavPauliSign k m s*ppavPauliChannel k A) :
    B*ppavBlock2 eb w m s=ppavBlock2 eb w m s*A := by
  unfold ppavBlock2
  rw [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  have h0:=h 0
  have h1:=h 1
  have h2:=h 2
  have h3:=h 3
  have hm:m%2=0∨m%2=1:=by omega
  have hs:s%2=0∨s%2=1:=by omega
  rcases hm with hm|hm <;> rcases hs with hs|hs <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ppavPauliChannel,ppavPauliSign,ppavPauliM,ppavPauliS,
      ppavDiagSign,ppavPermParity,ppavNegOne_parity,hm,hs,
      zpow_add₀ (by norm_num:(-1:ℂ)≠0),Matrix.mul_apply,Fin.sum_univ_two] at h0 h1 h2 h3 ⊢ <;>
    first
    | linear_combination h0+h1
    | linear_combination h0-h1
    | linear_combination -h0+h1
    | linear_combination -h0-h1
    | linear_combination h2+h3
    | linear_combination h2-h3
    | linear_combination -h2+h3
    | linear_combination -h2-h3
    | linear_combination (1/2:ℂ)*h0+(1/2:ℂ)*h1
    | linear_combination (1/2:ℂ)*h0-(1/2:ℂ)*h1
    | linear_combination -(1/2:ℂ)*h0+(1/2:ℂ)*h1
    | linear_combination -(1/2:ℂ)*h0-(1/2:ℂ)*h1
    | linear_combination (1/2:ℂ)*h2+(1/2:ℂ)*h3
    | linear_combination (1/2:ℂ)*h2-(1/2:ℂ)*h3
    | linear_combination -(1/2:ℂ)*h2+(1/2:ℂ)*h3
    | linear_combination -(1/2:ℂ)*h2-(1/2:ℂ)*h3
    | linear_combination (1/2:ℂ)*h0+h1
    | linear_combination (1/2:ℂ)*h0-h1
    | linear_combination -(1/2:ℂ)*h0+h1
    | linear_combination -(1/2:ℂ)*h0-h1
    | linear_combination h0+(1/2:ℂ)*h1
    | linear_combination h0-(1/2:ℂ)*h1
    | linear_combination -h0+(1/2:ℂ)*h1
    | linear_combination -h0-(1/2:ℂ)*h1
    | linear_combination (1/2:ℂ)*h2+h3
    | linear_combination (1/2:ℂ)*h2-h3
    | linear_combination -(1/2:ℂ)*h2+h3
    | linear_combination -(1/2:ℂ)*h2-h3
    | linear_combination h2+(1/2:ℂ)*h3
    | linear_combination h2-(1/2:ℂ)*h3
    | linear_combination -h2+(1/2:ℂ)*h3
    | linear_combination -h2-(1/2:ℂ)*h3

private theorem ppavFlatD_add (a:Fin 3) {f g:PV→ℂ} {v:PV}
    (hf:DifferentiableAt ℝ f v) (hg:DifferentiableAt ℝ g v) :
    d5RectD a (fun v=>f v+g v) v=d5RectD a f v+d5RectD a g v := by
  unfold d5RectD
  rw [fderiv_fun_add hf hg]
  simp only [_root_.add_apply]
  ring

private theorem ppavFlatD_sub (a:Fin 3) {f g:PV→ℂ} {v:PV}
    (hf:DifferentiableAt ℝ f v) (hg:DifferentiableAt ℝ g v) :
    d5RectD a (fun v=>f v-g v) v=d5RectD a f v-d5RectD a g v := by
  unfold d5RectD
  rw [fderiv_fun_sub hf hg]
  simp only [_root_.sub_apply]
  ring

private theorem ppavFlatD_divTwo (a:Fin 3) {f:PV→ℂ} {v:PV}
    (hf:DifferentiableAt ℝ f v) :
    d5RectD a (fun v=>f v/2) v=d5RectD a f v/2 := by
  have h:=d5RectD_mul a (f:=f) (g:=fun _=>((2:ℂ)⁻¹)) hf (differentiableAt_const _)
  have hz:d5RectD a (fun _=>((2:ℂ)⁻¹)) v=0:=by simp [d5RectD]
  rw [hz,mul_zero,zero_add] at h
  simpa [div_eq_mul_inv,mul_comm] using h

/-- The scalar channels use the same native derivative as the actual
matrix-valued rectangular differential. -/
private theorem ppavPauliChannel_D (k:Fin 4) (a:Fin 3)
    (A:PV→Matrix (Fin 2) (Fin 2) ℂ) (v:PV)
    (hA:∀ i j,DifferentiableAt ℝ (fun w=>A w i j) v) :
    d5RectD a (fun w=>ppavPauliChannel k (A w)) v=
      ppavPauliChannel k (ppavRectMatrixD a A v) := by
  fin_cases k
  · change d5RectD a (fun w=>(A w 0 0+A w 1 1)/2) v=
      (d5RectD a (fun w=>A w 0 0) v+d5RectD a (fun w=>A w 1 1) v)/2
    calc
      _ = d5RectD a (fun w=>A w 0 0+A w 1 1) v/2 :=
        ppavFlatD_divTwo a (f:=fun w=>A w 0 0+A w 1 1) ((hA 0 0).add (hA 1 1))
      _ = _ := congrArg (fun z:ℂ=>z/2) (ppavFlatD_add a (hA 0 0) (hA 1 1))
  · change d5RectD a (fun w=>(A w 0 0-A w 1 1)/2) v=
      (d5RectD a (fun w=>A w 0 0) v-d5RectD a (fun w=>A w 1 1) v)/2
    calc
      _ = d5RectD a (fun w=>A w 0 0-A w 1 1) v/2 :=
        ppavFlatD_divTwo a (f:=fun w=>A w 0 0-A w 1 1) ((hA 0 0).sub (hA 1 1))
      _ = _ := congrArg (fun z:ℂ=>z/2) (ppavFlatD_sub a (hA 0 0) (hA 1 1))
  · change d5RectD a (fun w=>(A w 0 1+A w 1 0)/2) v=
      (d5RectD a (fun w=>A w 0 1) v+d5RectD a (fun w=>A w 1 0) v)/2
    calc
      _ = d5RectD a (fun w=>A w 0 1+A w 1 0) v/2 :=
        ppavFlatD_divTwo a (f:=fun w=>A w 0 1+A w 1 0) ((hA 0 1).add (hA 1 0))
      _ = _ := congrArg (fun z:ℂ=>z/2) (ppavFlatD_add a (hA 0 1) (hA 1 0))
  · change d5RectD a (fun w=>(A w 0 1-A w 1 0)/2) v=
      (d5RectD a (fun w=>A w 0 1) v-d5RectD a (fun w=>A w 1 0) v)/2
    calc
      _ = d5RectD a (fun w=>A w 0 1-A w 1 0) v/2 :=
        ppavFlatD_divTwo a (f:=fun w=>A w 0 1-A w 1 0) ((hA 0 1).sub (hA 1 0))
      _ = _ := congrArg (fun z:ℂ=>z/2) (ppavFlatD_sub a (hA 0 1) (hA 1 0))

private abbrev PauliMat := Matrix (Fin 2) (Fin 2) ℂ

/-- The actual block equivariance on the central rectangular cover. -/
private abbrev ppavRankTwoEquivariant (j : Fin 3) (eb : LL → ℂ)
    (A : PV → PauliMat) : Prop :=
  ∀ L v,A (v+ppavZCoord L.val)*ppavBlock2 (eb L) (v j)
    (ppavLatticeM L j) (ppavLatticeS L j) =
    ppavBlock2 (eb L) (v j) (ppavLatticeM L j) (ppavLatticeS L j)*A v

private theorem ppavPauliReconstruct_smooth (f : Fin 4 → M₀) (r s : Fin 2) :
    ContDiff ℝ ∞ (fun v => ppavPauliReconstruct (fun k => (f k).val v) r s) := by
  fin_cases r <;> fin_cases s
  · exact (f 0).property.1.add (f 1).property.1
  · exact (f 2).property.1.add (f 3).property.1
  · exact (f 2).property.1.sub (f 3).property.1
  · exact (f 0).property.1.sub (f 1).property.1

private theorem ppavPauliReconstruct_equivariant (j : Fin 3) (eb : LL → ℂ)
    (f : Fin 4 → M₀) (hf : ∀ k L,(ppavPauliFlatDeck j k).T L (f k)=f k) :
    ppavRankTwoEquivariant j eb (fun v=>ppavPauliReconstruct (fun k=>(f k).val v)) := by
  intro L v
  apply ppavPauliChannel_transform_converse
  intro k
  rw [ppavPauliCoord_reconstruct,ppavPauliCoord_reconstruct]
  have h:=congrArg (fun a:M₀=>a.val v) (hf k L)
  change ppavPauliDeckSign j k L*(f k).val (v+ppavZCoord L.val)=(f k).val v at h
  have hmul:=congrArg (fun z:ℂ=>ppavPauliDeckSign j k L*z) h
  rw [←mul_assoc,ppavPauliDeckSign_sq,one_mul] at hmul
  exact hmul

private theorem ppavPauliSection_D_value (j : Fin 3) (k : Fin 4) (a : Fin 3)
    (A : PV → PauliMat) (eb : LL → ℂ)
    (hs : ∀ r s,ContDiff ℝ ∞ (fun v=>A v r s))
    (he : ppavRankTwoEquivariant j eb A) (v : PV) :
    (D 0 0 a (ppavPauliFlatSection j k A eb hs he)).val v =
      ppavPauliChannel k (ppavRectMatrixD a A v) := by
  rw [ppavFixedRectD_apply]
  change d5RectD a (fun v=>ppavPauliChannel k (A v)) v +
    (2*(Real.pi:ℂ)*((0:ℤ):ℂ)*(d5RectY v a:ℂ)+0)*ppavPauliChannel k (A v)=_
  simp only [Int.cast_zero,mul_zero,zero_mul,add_zero]
  exact ppavPauliChannel_D k a A v (fun r s=>(hs r s).differentiable (by simp) v)

private theorem ppavPauliReconstruct_D_channel (k:Fin 4) (a:Fin 3)
    (f:Fin 4→M₀) (v:PV) :
    ppavPauliChannel k (ppavRectMatrixD a
        (fun w=>ppavPauliReconstruct (fun l=>(f l).val w)) v) =
      (D 0 0 a (f k)).val v := by
  rw [←ppavPauliChannel_D k a _ v
    (fun r s=>(ppavPauliReconstruct_smooth f r s).differentiable (by simp) v)]
  have he : (fun w=>ppavPauliChannel k (ppavPauliReconstruct (fun l=>(f l).val w))) =
      (f k).val := funext fun w=>ppavPauliCoord_reconstruct _ k
  rw [he,ppavFixedRectD_apply]
  simp

/-- Every closed actual rank-two block endomorphism one-form differs
from its scalar trace mean by the derivative of a genuine equivariant
smooth matrix. In particular no noncentral Pauli channel survives. -/
private theorem ppavRankTwoFlat_rep_one (j:Fin 3) (eb:LL→ℂ)
    (u:Fin 3→PV→PauliMat)
    (hs:∀ a r s,ContDiff ℝ ∞ (fun v=>u a v r s))
    (he:∀ a,ppavRankTwoEquivariant j eb (u a))
    (hc:∀ a b v,ppavRectMatrixD a (u b) v=ppavRectMatrixD b (u a) v) :
    ∃ w:PV→PauliMat,(∀ r s,ContDiff ℝ ∞ (fun v=>w v r s)) ∧
      ppavRankTwoEquivariant j eb w ∧
      ∀ a v,u a v-ppavRectMatrixD a w v=
        ppavTraceMean 0 1 2 (ppavPauliFlatSection j 0 (u a) eb (hs a) (he a)) • (1:PauliMat) := by
  let f k a := ppavPauliFlatSection j k (u a) eb (hs a) (he a)
  have hf (k:Fin 4) (a b:Fin 3):D 0 0 a (f k b)=D 0 0 b (f k a):=by
    apply Subtype.ext
    funext v
    change (D 0 0 a (ppavPauliFlatSection j k (u b) eb (hs b) (he b))).val v = _
    rw [ppavPauliSection_D_value,show (f k a)=ppavPauliFlatSection j k (u a) eb (hs a) (he a) from rfl,
      ppavPauliSection_D_value,hc]
  have hfix (k:Fin 4) (a:Fin 3) (L:LL):(ppavPauliFlatDeck j k).T L (f k a)=f k a :=
    ppavPauliFlatSection_fixed j k (u a) eb (hs a) (he a) L
  have H (k:Fin 4) : ∃ w:M₀,(∀ L,(ppavPauliFlatDeck j k).T L w=w) ∧
      ∀ a,f k a-D 0 0 a w=ppavTraceConst (if k=0 then ppavTraceMean 0 1 2 (f k a) else 0) := by
    by_cases hk:k=0
    · obtain ⟨w,hw,hd⟩:=ppavFlatCharacter_const_rep_one
        (ppavPauliDeckSign j k) (ppavPauliDeckSign_zero j k) (ppavPauliDeckSign_add j k)
        (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k) (f k) (hf k) (hfix k)
      exact ⟨w,hw,fun a=>by rw [ite_eq_left hk];exact hd a⟩
    · obtain ⟨w,hw,hd⟩:=ppavPauliFlat_nonidentity_exact_one j k hk (f k) (hf k) (hfix k)
      exact ⟨w,hw,fun a=>by rw [hd,sub_self,ite_eq_right hk];rfl⟩
  choose W HW Hdiff using H
  refine ⟨fun v=>ppavPauliReconstruct (fun k=>(W k).val v),
    ppavPauliReconstruct_smooth W,ppavPauliReconstruct_equivariant j eb W HW,
    fun a v=>?_⟩
  apply ppavPauliChannel_injective
  funext k
  change ppavPauliChannel k (u a v-ppavRectMatrixD a
    (fun v=>ppavPauliReconstruct (fun l=>(W l).val v)) v)=
    ppavPauliChannel k (ppavTraceMean 0 1 2 (f 0 a) • (1:PauliMat))
  rw [ppavPauliChannel_sub,ppavPauliReconstruct_D_channel,ppavPauliChannel_scalar]
  have h:=congrArg (fun x:M₀=>x.val v) (Hdiff k a)
  change ppavPauliChannel k (u a v) - (D 0 0 a (W k)).val v =
    (if k=0 then ppavTraceMean 0 1 2 (f k a) else 0) at h
  by_cases hk:k=0
  · subst k
    simpa using h
  · simpa [hk] using h

/-- The full actual degree-two block result, using the same rectangular
derivative at each cochain degree and the original lattice automorphy. -/
private theorem ppavRankTwoFlat_rep_two (j:Fin 3) (eb:LL→ℂ)
    (u:Fin 3→Fin 3→PV→PauliMat)
    (hs:∀ a b r s,ContDiff ℝ ∞ (fun v=>u a b v r s))
    (he:∀ a b,ppavRankTwoEquivariant j eb (u a b))
    (hd:∀ a v,u a a v=0) (ha:∀ a b v,u a b v= -u b a v)
    (hc:∀ a b c v,ppavRectMatrixD a (u b c) v - ppavRectMatrixD b (u a c) v +
      ppavRectMatrixD c (u a b) v=0) :
    ∃ w:Fin 3→PV→PauliMat,(∀ a r s,ContDiff ℝ ∞ (fun v=>w a v r s)) ∧
      (∀ a,ppavRankTwoEquivariant j eb (w a)) ∧
      ∀ a b v,u a b v-(ppavRectMatrixD a (w b) v-ppavRectMatrixD b (w a) v)=
        ppavTraceMean 0 1 2 (ppavPauliFlatSection j 0 (u a b) eb (hs a b) (he a b)) • (1:PauliMat) := by
  let f k a b:=ppavPauliFlatSection j k (u a b) eb (hs a b) (he a b)
  have hd' (k:Fin 4) (a:Fin 3):f k a a=0:=by
    apply Subtype.ext;funext v
    change ppavPauliChannel k (u a a v)=0
    rw [hd,ppavPauliChannel_zero]
  have ha' (k:Fin 4) (a b:Fin 3):f k a b= -f k b a:=by
    apply Subtype.ext;funext v
    change ppavPauliChannel k (u a b v)= -ppavPauliChannel k (u b a v)
    rw [ha,ppavPauliChannel_neg]
  have hc' (k:Fin 4):ppavRectClosed2 0 0 (f k):=by
    intro a b c
    apply Subtype.ext;funext v
    change (D 0 0 a (f k b c)).val v-(D 0 0 b (f k a c)).val v+
      (D 0 0 c (f k a b)).val v=0
    dsimp only [f]
    rw [ppavPauliSection_D_value,ppavPauliSection_D_value,ppavPauliSection_D_value,
      ←ppavPauliChannel_sub,←ppavPauliChannel_add,hc,ppavPauliChannel_zero]
  have hfix (k:Fin 4) (a b:Fin 3) (L:LL):(ppavPauliFlatDeck j k).T L (f k a b)=f k a b :=
    ppavPauliFlatSection_fixed j k (u a b) eb (hs a b) (he a b) L
  have H (k:Fin 4) : ∃ w:Fin 3→M₀,(∀ a L,(ppavPauliFlatDeck j k).T L (w a)=w a) ∧
      ∀ a b,f k a b-ppavRectBoundary2 0 0 w a b=
        ppavTraceConst (if k=0 then ppavTraceMean 0 1 2 (f k a b) else 0) := by
    by_cases hk:k=0
    · obtain ⟨w,hw,hdiff⟩:=ppavFlatCharacter_const_rep_two
        (ppavPauliDeckSign j k) (ppavPauliDeckSign_zero j k) (ppavPauliDeckSign_add j k)
        (ppavPauliDeckSign_evenX j k) (ppavPauliDeckSign_evenY j k) (f k)
        (hd' k) (ha' k) (hc' k) (hfix k)
      exact ⟨w,hw,fun a b=>by rw [ite_eq_left hk];exact hdiff a b⟩
    · obtain ⟨w,hw,hdiff⟩:=ppavPauliFlat_nonidentity_exact_two j k hk (f k)
        (hd' k) (ha' k) (hc' k) (hfix k)
      exact ⟨w,hw,fun a b=>by rw [hdiff,sub_self,ite_eq_right hk];rfl⟩
  choose W HW Hdiff using H
  refine ⟨fun a v=>ppavPauliReconstruct (fun k=>(W k a).val v),
    fun a=>ppavPauliReconstruct_smooth (fun k=>W k a),
    fun a=>ppavPauliReconstruct_equivariant j eb (fun k=>W k a) (fun k L=>HW k a L),
    fun a b v=>?_⟩
  apply ppavPauliChannel_injective
  funext k
  change ppavPauliChannel k (u a b v-(ppavRectMatrixD a
    (fun v=>ppavPauliReconstruct (fun l=>(W l b).val v)) v -
    ppavRectMatrixD b (fun v=>ppavPauliReconstruct (fun l=>(W l a).val v)) v))=
    ppavPauliChannel k (ppavTraceMean 0 1 2 (f 0 a b) • (1:PauliMat))
  rw [ppavPauliChannel_sub,ppavPauliChannel_sub,ppavPauliReconstruct_D_channel,
    ppavPauliReconstruct_D_channel,ppavPauliChannel_scalar]
  have h:=congrArg (fun x:M₀=>x.val v) (Hdiff k a b)
  change ppavPauliChannel k (u a b v) - ((D 0 0 a (W k b)).val v-(D 0 0 b (W k a)).val v) =
    (if k=0 then ppavTraceMean 0 1 2 (f k a b) else 0) at h
  by_cases hk:k=0
  · subst k
    simpa using h
  · simpa [hk] using h

end
end TruthMines.Results.WeakSemiregularityObstruction
