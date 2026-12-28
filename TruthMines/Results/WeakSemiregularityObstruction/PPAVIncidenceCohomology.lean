module
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Cohomology of the genuine central incidence blocks

We use the ordered rectangular axes (active, first transverse, second
transverse). The differentials are those of the true normalized theta blocks.
The flat Fourier contractions and the positive/negative oscillator calculations
are the same operators used for the central simplicity and obstruction proofs.
-/

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction

open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix

noncomputable section

section TransverseKoszul

private theorem ppavKoszulSecondMean {M : Type} [AddCommGroup M] [Module ℂ M]
    (X Y Z S P : M →ₗ[ℂ] M)
    (hSY : ∀ x,S (Y x)=x-P x) (hYS : ∀ x,Y (S x)=x-P x)
    (hSX : ∀ x,S (X x)=X (S x)) (hSZ : ∀ x,S (Z x)=Z (S x)) :
    (∀ u:M×M×M,d5OpKoszul1 X Y Z u=0 →
      u-d5OpKoszul0 X Y Z (S u.2.1)=d5TripleMap P u) ∧
    ∀ u:M×M×M,d5OpKoszul2 X Y Z u=0 →
      u-d5OpKoszul1 X Y Z (-S u.1,0,S u.2.2)=d5TripleMap P u := by
  constructor
  · intro u hu
    have hxy:X u.2.1=Y u.1:=sub_eq_zero.mp (congrArg Prod.fst hu)
    have hyz:Y u.2.2=Z u.2.1:=sub_eq_zero.mp (congrArg (fun x:M×M×M=>x.2.2) hu)
    apply Prod.ext
    · change u.1-X (S u.2.1)=P u.1
      rw [←hSX,hxy,hSY]
      abel
    · apply Prod.ext
      · change u.2.1-Y (S u.2.1)=P u.2.1
        rw [hYS]
        abel
      · change u.2.2-Z (S u.2.1)=P u.2.2
        rw [←hSZ,←hyz,hSY]
        abel
  · intro u hu
    have h:X u.2.2+Z u.1=Y u.2.1:=by
      change X u.2.2-Y u.2.1+Z u.1=0 at hu
      apply sub_eq_zero.mp
      calc
        X u.2.2+Z u.1-Y u.2.1=X u.2.2-Y u.2.1+Z u.1:=by abel
        _=0:=hu
    apply Prod.ext
    · change u.1-(X 0-Y (-S u.1))=P u.1
      rw [map_zero,map_neg,sub_neg_eq_add,zero_add,hYS]
      abel
    · apply Prod.ext
      · change u.2.1-(X (S u.2.2)-Z (-S u.1))=P u.2.1
        rw [map_neg,sub_neg_eq_add,←hSX,←hSZ,←map_add,h,hSY]
        abel
      · change u.2.2-(Y (S u.2.2)-Z 0)=P u.2.2
        rw [map_zero,sub_zero,hYS]
        abel

private theorem ppavKoszulThirdMean {M : Type} [AddCommGroup M] [Module ℂ M]
    (X Y Z S P : M →ₗ[ℂ] M)
    (hSZ : ∀ x,S (Z x)=x-P x) (hZS : ∀ x,Z (S x)=x-P x)
    (hSX : ∀ x,S (X x)=X (S x)) (hSY : ∀ x,S (Y x)=Y (S x)) :
    (∀ u:M×M×M,d5OpKoszul1 X Y Z u=0 →
      u-d5OpKoszul0 X Y Z (S u.2.2)=d5TripleMap P u) ∧
    ∀ u:M×M×M,d5OpKoszul2 X Y Z u=0 →
      u-d5OpKoszul1 X Y Z (-S u.2.1,-S u.2.2,0)=d5TripleMap P u := by
  constructor
  · intro u hu
    have hxz:X u.2.2=Z u.1:=sub_eq_zero.mp (congrArg (fun x:M×M×M=>x.2.1) hu)
    have hyz:Y u.2.2=Z u.2.1:=sub_eq_zero.mp (congrArg (fun x:M×M×M=>x.2.2) hu)
    apply Prod.ext
    · change u.1-X (S u.2.2)=P u.1
      rw [←hSX,hxz,hSZ]
      abel
    · apply Prod.ext
      · change u.2.1-Y (S u.2.2)=P u.2.1
        rw [←hSY,hyz,hSZ]
        abel
      · change u.2.2-Z (S u.2.2)=P u.2.2
        rw [hZS]
        abel
  · intro u hu
    have h:Y u.2.1-X u.2.2=Z u.1:=by
      change X u.2.2-Y u.2.1+Z u.1=0 at hu
      apply sub_eq_zero.mp
      calc
        Y u.2.1-X u.2.2-Z u.1=-(X u.2.2-Y u.2.1+Z u.1):=by abel
        _=0:=by rw [hu,neg_zero]
    apply Prod.ext
    · change u.1-(X (-S u.2.2)-Y (-S u.2.1))=P u.1
      rw [map_neg,map_neg,neg_sub_neg,←hSX,←hSY,←map_sub,h,hSZ]
      abel
    · apply Prod.ext
      · change u.2.1-(X 0-Z (-S u.2.1))=P u.2.1
        rw [map_zero,map_neg,sub_neg_eq_add,zero_add,hZS]
        abel
      · change u.2.2-(Y 0-Z (-S u.2.2))=P u.2.2
        rw [map_zero,map_neg,sub_neg_eq_add,zero_add,hZS]
        abel

end TransverseKoszul

section FixedRectangle

local notation "PV" => AbelianCover 3
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD

private def ppavRectD0 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3) :=
  d5OpKoszul0 (D d b j) (D d b k) (D d b l)

private def ppavRectD1 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3) :=
  d5OpKoszul1 (D d b j) (D d b k) (D d b l)

private def ppavRectD2 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3) :=
  d5OpKoszul2 (D d b j) (D d b k) (D d b l)

private theorem ppavRectD_sq (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3) :
    (∀ u,ppavRectD1 d b j k l (ppavRectD0 d b j k l u)=0) ∧
    ∀ u,ppavRectD2 d b j k l (ppavRectD1 d b j k l u)=0 :=
  d5OpKoszul_sq _ _ _ (ppavFixedRectD_comm d b j k)
    (ppavFixedRectD_comm d b j l) (ppavFixedRectD_comm d b k l)

private theorem ppavRectFlatSecond (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hkl:k≠l) (hk:d k=0) (hb:‖b k‖<3*Real.pi/2) :
    (∀ u,ppavRectD1 d b j k l u=0 →
      ∃ w,u-ppavRectD0 d b j k l w=d5TripleMap (ppavFixedRectP d k hk) u) ∧
    ∀ u,ppavRectD2 d b j k l u=0 →
      ∃ w,u-ppavRectD1 d b j k l w=d5TripleMap (ppavFixedRectP d k hk) u := by
  let S:=ppavFixedRectS d k hk (b k) hb
  let P:=ppavFixedRectP d k hk
  have h:=ppavKoszulSecondMean (D d b j) (D d b k) (D d b l) S P
    (fun x=>(ppavFixedRect_flat_inverse d b k hk hb x).2)
    (fun x=>(ppavFixedRect_flat_inverse d b k hk hb x).1)
    (ppavFixedRectS_commD d b k j hk hb hjk)
    (ppavFixedRectS_commD d b k l hk hb (Ne.symm hkl))
  exact ⟨fun u hu=>⟨S u.2.1,h.1 u hu⟩,fun u hu=>⟨(-S u.1,0,S u.2.2),h.2 u hu⟩⟩

private theorem ppavRectFlatThird (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjl:j≠l) (hkl:k≠l) (hl:d l=0) (hb:‖b l‖<3*Real.pi/2) :
    (∀ u,ppavRectD1 d b j k l u=0 →
      ∃ w,u-ppavRectD0 d b j k l w=d5TripleMap (ppavFixedRectP d l hl) u) ∧
    ∀ u,ppavRectD2 d b j k l u=0 →
      ∃ w,u-ppavRectD1 d b j k l w=d5TripleMap (ppavFixedRectP d l hl) u := by
  let S:=ppavFixedRectS d l hl (b l) hb
  let P:=ppavFixedRectP d l hl
  have h:=ppavKoszulThirdMean (D d b j) (D d b k) (D d b l) S P
    (fun x=>(ppavFixedRect_flat_inverse d b l hl hb x).2)
    (fun x=>(ppavFixedRect_flat_inverse d b l hl hb x).1)
    (ppavFixedRectS_commD d b l j hl hb hjl)
    (ppavFixedRectS_commD d b l k hl hb hkl)
  exact ⟨fun u hu=>⟨S u.2.2,h.1 u hu⟩,fun u hu=>⟨(-S u.2.1,-S u.2.2,0),h.2 u hu⟩⟩

private theorem ppavRectFlatFullInverse (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3)
    (ha:d a=0) (hb:‖b a‖<3*Real.pi/2) (hn:b a≠0) :
    ∃ S:M d→ₗ[ℂ]M d,
      (∀ x,S (D d b a x)=x) ∧ (∀ x,D d b a (S x)=x) ∧
      ∀ i,i≠a→∀ x,S (D d b i x)=D d b i (S x) := by
  let S₀:=ppavFixedRectS d a ha (b a) hb
  let P:=ppavFixedRectP d a ha
  let S:=S₀+(b a)⁻¹ • P
  have hPD:=d5HomotopyProjection_comm_same (D d b a) S₀ P
    (fun x=>(ppavFixedRect_flat_inverse d b a ha hb x).2)
    (fun x=>(ppavFixedRect_flat_inverse d b a ha hb x).1)
  have hSD (x:M d):S (D d b a x)=x:=by
    change S₀ (D d b a x)+(b a)⁻¹ • P (D d b a x)=x
    rw [(ppavFixedRect_flat_inverse d b a ha hb x).2,hPD,
      ppavFixedRectP_onMean d b a ha,smul_smul,inv_mul_cancel₀ hn,one_smul]
    abel
  refine ⟨S,hSD,?_,?_⟩
  · intro x
    change D d b a (S₀ x+(b a)⁻¹ • P x)=x
    rw [map_add,map_smul,(ppavFixedRect_flat_inverse d b a ha hb x).1,
      ppavFixedRectP_onMean d b a ha,smul_smul,inv_mul_cancel₀ hn,one_smul]
    abel
  · intro i hi x
    change S₀ (D d b i x)+(b a)⁻¹ • P (D d b i x)=D d b i (S₀ x+(b a)⁻¹ • P x)
    rw [ppavFixedRectS_commD d b a i ha hb hi,ppavFixedRectP_commD d b a i ha hi,map_add,map_smul]

private theorem ppavRectFlatSecond_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hkl:k≠l) (hk:d k=0) (hb:‖b k‖<3*Real.pi/2) (hn:b k≠0) :
    (∀ u,ppavRectD1 d b j k l u=0 →∃ w,ppavRectD0 d b j k l w=u) ∧
    ∀ u,ppavRectD2 d b j k l u=0 →∃ w,ppavRectD1 d b j k l w=u := by
  obtain ⟨S,hSY,hYS,hcomm⟩:=ppavRectFlatFullInverse d b k hk hb hn
  have h:=ppavKoszulSecondMean (D d b j) (D d b k) (D d b l) S 0
    (fun x=>by simpa using hSY x) (fun x=>by simpa using hYS x)
    (hcomm j hjk) (hcomm l (Ne.symm hkl))
  constructor
  · intro u hu
    refine ⟨S u.2.1,?_⟩
    have he:=h.1 u hu
    rw [show d5TripleMap (0:M d→ₗ[ℂ]M d) u=0 by simp [d5TripleMap]] at he
    exact (sub_eq_zero.mp he).symm
  · intro u hu
    refine ⟨(-S u.1,0,S u.2.2),?_⟩
    have he:=h.2 u hu
    rw [show d5TripleMap (0:M d→ₗ[ℂ]M d) u=0 by simp [d5TripleMap]] at he
    exact (sub_eq_zero.mp he).symm

private theorem ppavRectFlatThird_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjl:j≠l) (hkl:k≠l) (hl:d l=0) (hb:‖b l‖<3*Real.pi/2) (hn:b l≠0) :
    (∀ u,ppavRectD1 d b j k l u=0 →∃ w,ppavRectD0 d b j k l w=u) ∧
    ∀ u,ppavRectD2 d b j k l u=0 →∃ w,ppavRectD1 d b j k l w=u := by
  obtain ⟨S,hSZ,hZS,hcomm⟩:=ppavRectFlatFullInverse d b l hl hb hn
  have h:=ppavKoszulThirdMean (D d b j) (D d b k) (D d b l) S 0
    (fun x=>by simpa using hSZ x) (fun x=>by simpa using hZS x)
    (hcomm j hjl) (hcomm k hkl)
  constructor
  · intro u hu
    refine ⟨S u.2.2,?_⟩
    have he:=h.1 u hu
    rw [show d5TripleMap (0:M d→ₗ[ℂ]M d) u=0 by simp [d5TripleMap]] at he
    exact (sub_eq_zero.mp he).symm
  · intro u hu
    refine ⟨(-S u.2.1,-S u.2.2,0),?_⟩
    have he:=h.2 u hu
    rw [show d5TripleMap (0:M d→ₗ[ℂ]M d) u=0 by simp [d5TripleMap]] at he
    exact (sub_eq_zero.mp he).symm


private theorem ppavRectMeanBoth (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hk:d k=0) (hl:d l=0)
    (hbk:b k=0) (hbl:b l=0) :
    let P:=(ppavFixedRectP d l hl).comp (ppavFixedRectP d k hk)
    (∀ u,ppavRectD1 d b j k l u=0 →∃ w,u-ppavRectD0 d b j k l w=d5TripleMap P u) ∧
    ∀ u,ppavRectD2 d b j k l u=0 →∃ w,u-ppavRectD1 d b j k l w=d5TripleMap P u := by
  dsimp only
  have hk':‖b k‖<3*Real.pi/2:=by rw [hbk,norm_zero];positivity
  have hl':‖b l‖<3*Real.pi/2:=by rw [hbl,norm_zero];positivity
  have hK:=ppavRectFlatSecond d b j k l hjk hkl hk hk'
  have hL:=ppavRectFlatThird d b j k l hjl hkl hl hl'
  constructor
  · intro u hu
    obtain ⟨w,hw⟩:=hK.1 u hu
    have hc:ppavRectD1 d b j k l (d5TripleMap (ppavFixedRectP d k hk) u)=0:=by
      rw [←hw,map_sub,hu,(ppavRectD_sq d b j k l).1,sub_self]
    obtain ⟨v,hv⟩:=hL.1 _ hc
    refine ⟨w+v,?_⟩
    rw [map_add,←sub_sub,hw,hv]
    rfl
  · intro u hu
    obtain ⟨w,hw⟩:=hK.2 u hu
    have hc:ppavRectD2 d b j k l (d5TripleMap (ppavFixedRectP d k hk) u)=0:=by
      rw [←hw,map_sub,hu,(ppavRectD_sq d b j k l).2,sub_self]
    obtain ⟨v,hv⟩:=hL.2 _ hc
    refine ⟨w+v,?_⟩
    rw [map_add,←sub_sub,hw,hv]
    rfl

private theorem ppavRectMeanBoth_D (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (k l:Fin 3) (hkl:k≠l) (hk:d k=0) (hl:d l=0) (hbk:b k=0) (hbl:b l=0) (u:M d) :
    let P:=(ppavFixedRectP d l hl).comp (ppavFixedRectP d k hk)
    D d b k (P u)=0 ∧ D d b l (P u)=0 := by
  dsimp only [LinearMap.comp_apply]
  constructor
  · rw [ppavFixedRectD_indep d b k hk _ (ppavFixedRectP_keep_indep d l k hl (Ne.symm hkl) _
      (ppavFixedRectP_indep d k hk u)),hbk,zero_smul]
  · rw [ppavFixedRectD_indep d b l hl _ (ppavFixedRectP_indep d l hl _),hbl,zero_smul]

private theorem ppavRectChar_natural (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) :
    let T:=ppavFixedChar d a m
    let b':=ppavShiftWeight b a m
    (∀ x,ppavRectD0 d b j k l (T x)=d5TripleMap T (ppavRectD0 d b' j k l x)) ∧
    (∀ x,ppavRectD1 d b j k l (d5TripleMap T x)=d5TripleMap T (ppavRectD1 d b' j k l x)) ∧
    ∀ x,ppavRectD2 d b j k l (d5TripleMap T x)=T (ppavRectD2 d b' j k l x) :=
  d5OpKoszul_natural _ _ _ _ _ _ _ (ppavFixedChar_D d b a j m)
    (ppavFixedChar_D d b a k m) (ppavFixedChar_D d b a l m)

private theorem ppavRectChar_triple_inverse (d:Fin 3→ℤ) (a:Fin 3) (m:ℤ×ℤ) (u:M d×M d×M d) :
    d5TripleMap (ppavFixedChar d a m) (d5TripleMap (ppavFixedChar d a (-m)) u)=u := by
  apply Prod.ext
  · exact ppavFixedChar_inverse d a m u.1
  · exact Prod.ext (ppavFixedChar_inverse d a m u.2.1) (ppavFixedChar_inverse d a m u.2.2)

private theorem ppavRectChar_triple_injective (d:Fin 3→ℤ) (a:Fin 3) (m:ℤ×ℤ) :
    Function.Injective (d5TripleMap (ppavFixedChar d a m)) := by
  intro u v h
  apply Prod.ext
  · exact ppavFixedChar_injective d a m (congrArg Prod.fst h)
  · exact Prod.ext (ppavFixedChar_injective d a m (congrArg (fun x:M d×M d×M d=>x.2.1) h))
      (ppavFixedChar_injective d a m (congrArg (fun x:M d×M d×M d=>x.2.2) h))

private theorem ppavRectChar_closed1 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) (u:M d×M d×M d) (hu:ppavRectD1 d b j k l u=0) :
    ppavRectD1 d (ppavShiftWeight b a m) j k l (d5TripleMap (ppavFixedChar d a (-m)) u)=0 := by
  apply ppavRectChar_triple_injective d a m
  rw [←(ppavRectChar_natural d b a m j k l).2.1,ppavRectChar_triple_inverse,hu,map_zero]

private theorem ppavRectChar_closed2 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) (u:M d×M d×M d) (hu:ppavRectD2 d b j k l u=0) :
    ppavRectD2 d (ppavShiftWeight b a m) j k l (d5TripleMap (ppavFixedChar d a (-m)) u)=0 := by
  apply ppavFixedChar_injective d a m
  rw [←(ppavRectChar_natural d b a m j k l).2.2,ppavRectChar_triple_inverse,hu,map_zero]

private theorem ppavRectChar_exact1 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) (u:M d×M d×M d)
    (h:∃ w,ppavRectD0 d (ppavShiftWeight b a m) j k l w=d5TripleMap (ppavFixedChar d a (-m)) u) :
    ∃ w,ppavRectD0 d b j k l w=u := by
  obtain ⟨w,hw⟩:=h
  refine ⟨ppavFixedChar d a m w,?_⟩
  rw [(ppavRectChar_natural d b a m j k l).1,hw,ppavRectChar_triple_inverse]

private theorem ppavRectChar_exact2 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) (u:M d×M d×M d)
    (h:∃ w,ppavRectD1 d (ppavShiftWeight b a m) j k l w=d5TripleMap (ppavFixedChar d a (-m)) u) :
    ∃ w,ppavRectD1 d b j k l w=u := by
  obtain ⟨w,hw⟩:=h
  refine ⟨d5TripleMap (ppavFixedChar d a m) w,?_⟩
  rw [(ppavRectChar_natural d b a m j k l).2.1,hw,ppavRectChar_triple_inverse]

/-- The nearest two true transverse Fourier characters reduce both
degrees to the resonant case; a genuinely nontrivial flat character is
contractible without an additional hypothesis. -/
private theorem ppavRectTransverse_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hk:d k=0) (hl:d l=0) :
    (∀ u,ppavRectD1 d b j k l u=0 →
      (∀ mk ml:ℤ×ℤ,
        let b':=ppavShiftWeight (ppavShiftWeight b k mk) l ml
        let v:=d5TripleMap (ppavFixedChar d l (-ml)) (d5TripleMap (ppavFixedChar d k (-mk)) u)
        b' k=0→b' l=0→∃ w,ppavRectD0 d b' j k l w=v) →
      ∃ w,ppavRectD0 d b j k l w=u) ∧
    ∀ u,ppavRectD2 d b j k l u=0 →
      (∀ mk ml:ℤ×ℤ,
        let b':=ppavShiftWeight (ppavShiftWeight b k mk) l ml
        let v:=d5TripleMap (ppavFixedChar d l (-ml)) (d5TripleMap (ppavFixedChar d k (-mk)) u)
        b' k=0→b' l=0→∃ w,ppavRectD1 d b' j k l w=v) →
      ∃ w,ppavRectD1 d b j k l w=u := by
  obtain ⟨mk,hmk⟩:=d5FlatCharacter_small (b k)
  obtain ⟨ml,hml⟩:=d5FlatCharacter_small (b l)
  let b₁:=ppavShiftWeight b k mk
  let b₂:=ppavShiftWeight b₁ l ml
  have hbK : ‖b₂ k‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml k‖<_
    rw [ppavShiftWeight_other _ _ _ _ hkl]
    change ‖ppavShiftWeight b k mk k‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hmk
  have hbL : ‖b₂ l‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml l‖<_
    rw [ppavShiftWeight_self]
    change ‖ppavShiftWeight b k mk l+d5DoubleModeLinear ml‖<_
    rw [ppavShiftWeight_other _ _ _ _ (Ne.symm hkl),add_comm]
    exact hml
  constructor
  · intro u hu hres
    let u₁:=d5TripleMap (ppavFixedChar d k (-mk)) u
    let u₂:=d5TripleMap (ppavFixedChar d l (-ml)) u₁
    have hc₁:=ppavRectChar_closed1 d b k mk j k l u hu
    have hc₂:=ppavRectChar_closed1 d b₁ l ml j k l u₁ hc₁
    apply ppavRectChar_exact1 d b k mk j k l u
    apply ppavRectChar_exact1 d b₁ l ml j k l u₁
    by_cases hK:b₂ k=0
    · by_cases hL:b₂ l=0
      · exact hres mk ml hK hL
      · exact (ppavRectFlatThird_exact d b₂ j k l hjl hkl hl hbL hL).1 u₂ hc₂
    · exact (ppavRectFlatSecond_exact d b₂ j k l hjk hkl hk hbK hK).1 u₂ hc₂
  · intro u hu hres
    let u₁:=d5TripleMap (ppavFixedChar d k (-mk)) u
    let u₂:=d5TripleMap (ppavFixedChar d l (-ml)) u₁
    have hc₁:=ppavRectChar_closed2 d b k mk j k l u hu
    have hc₂:=ppavRectChar_closed2 d b₁ l ml j k l u₁ hc₁
    apply ppavRectChar_exact2 d b k mk j k l u
    apply ppavRectChar_exact2 d b₁ l ml j k l u₁
    by_cases hK:b₂ k=0
    · by_cases hL:b₂ l=0
      · exact hres mk ml hK hL
      · exact (ppavRectFlatThird_exact d b₂ j k l hjl hkl hl hbL hL).2 u₂ hc₂
    · exact (ppavRectFlatSecond_exact d b₂ j k l hjk hkl hk hbK hK).2 u₂ hc₂


private def ppavRectTraceMoment (d:Fin 3→ℤ) (j k l:Fin 3) (h:M (-d)) : M d→ₗ[ℂ]ℂ :=
  (ppavTraceMean j k l).comp (ppavTraceProductLinear d h)

private theorem ppavRectTraceMoment_boundary (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (i:Fin 3)
    (h:M (-d)) (hh:∀ i,D (-d) (-b) i h=0) (w:M d) :
    ppavRectTraceMoment d j k l h (D d b i w)=0 :=
  ppavTraceProduct_boundary d b j k l hjk hjl hkl i h (hh i) w

private theorem ppavRectTraceMoment_boundary2 (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    (h:M (-d)) (hh:∀ i,D (-d) (-b) i h=0) (w:M d×M d×M d) :
    ppavRectTraceMoment d j k l h (ppavRectD1 d b j k l w).1=0 ∧
    ppavRectTraceMoment d j k l h (ppavRectD1 d b j k l w).2.1=0 := by
  let F:=ppavRectTraceMoment d j k l h
  constructor
  · change F (D d b j w.2.1-D d b k w.1)=0
    rw [map_sub,ppavRectTraceMoment_boundary d b j k l hjk hjl hkl j h hh,
      ppavRectTraceMoment_boundary d b j k l hjk hjl hkl k h hh,sub_self]
  · change F (D d b j w.2.2-D d b l w.1)=0
    rw [map_sub,ppavRectTraceMoment_boundary d b j k l hjk hjl hkl j h hh,
      ppavRectTraceMoment_boundary d b j k l hjk hjl hkl l h hh,sub_self]

/-- An active negative function that is closed in the two transverse
directions has a primitive with both transverse derivatives zero, provided
its authentic Gaussian moments against the positive dual vanish. -/
private theorem ppavRectNegativeActiveExact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:d j<0) (hk:d k=0) (hl:d l=0)
    (hbk:b k=0) (hbl:b l=0) (u:M d)
    (huK:D d b k u=0) (huL:D d b l u=0)
    (hdual:∀ h:M (-d),(∀ i,D (-d) (-b) i h=0)→ppavRectTraceMoment d j k l h u=0) :
    ∃ w:M d,D d b j w=u ∧ D d b k w=0 ∧ D d b l w=0 := by
  let U (i:Fin 3):M d:=if i=j then u else 0
  have hU (a i:Fin 3):D d b a (U i)=D d b i (U a):=by
    by_cases ha:a=j
    · subst a
      by_cases hi:i=j
      · subst i;rfl
      · have hi':i=k∨i=l:=by omega
        rcases hi' with rfl|rfl <;> simp [U,hi,huK,huL]
    · by_cases hi:i=j
      · subst i
        have ha':a=k∨a=l:=by omega
        rcases ha' with rfl|rfl <;> simp [U,ha,huK,huL]
      · simp [U,ha,hi]
  have hmoment (r:Fin (-(d j)).toNat):ppavNegativeAxisMoment (d j) (r.val:ℤ) (b j)
      (fun q=>(ppavFixedRectP d l hl (ppavFixedRectP d k hk (U j))).val (d5AxisInsert j 0 q))=0 := by
    obtain ⟨h,hh,he⟩:=ppavAxisDual_traceMean d b j k l hjk hjl hkl hd hk hl hbk hbl r u
    have hz:=hdual h hh
    change ppavTraceMean j k l (ppavTraceProduct d h u)=0 at hz
    rw [show U j=u by simp [U],←he,hz]
  obtain ⟨w,hw⟩:=ppavFixedRect_negative_exact d b j k l hjk hjl hkl hd hk hl hbk hbl U hU hmoment
  exact ⟨w,by simpa [U] using hw j,by simpa [U,Ne.symm hjk] using hw k,by simpa [U,Ne.symm hjl] using hw l⟩

private theorem ppavRectNegativeH2_resonant (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:d j<0) (hk:d k=0) (hl:d l=0)
    (hbk:b k=0) (hbl:b l=0) (u:M d×M d×M d) (hu:ppavRectD2 d b j k l u=0)
    (hdual:∀ h:M (-d),(∀ i,D (-d) (-b) i h=0)→
      ppavRectTraceMoment d j k l h u.1=0 ∧ ppavRectTraceMoment d j k l h u.2.1=0) :
    ∃ w,ppavRectD1 d b j k l w=u := by
  let P:=(ppavFixedRectP d l hl).comp (ppavFixedRectP d k hk)
  let v:=d5TripleMap P u
  obtain ⟨w,hw⟩:=(ppavRectMeanBoth d b j k l hjk hjl hkl hk hl hbk hbl).2 u hu
  have he:u-ppavRectD1 d b j k l w=v:=hw
  have hv:ppavRectD2 d b j k l v=0:=by
    rw [←he,map_sub,hu,(ppavRectD_sq d b j k l).2,sub_self]
  have hk₁:D d b k v.1=0:=(ppavRectMeanBoth_D d b k l hkl hk hl hbk hbl u.1).1
  have hk₂:D d b k v.2.1=0:=(ppavRectMeanBoth_D d b k l hkl hk hl hbk hbl u.2.1).1
  have hl₁:D d b l v.1=0:=(ppavRectMeanBoth_D d b k l hkl hk hl hbk hbl u.1).2
  have hl₂:D d b l v.2.1=0:=(ppavRectMeanBoth_D d b k l hkl hk hl hbk hbl u.2.1).2
  have hthird:D d b j v.2.2=0:=by
    change D d b j v.2.2-D d b k v.2.1+D d b l v.1=0 at hv
    rwa [hk₂,hl₁,sub_zero,add_zero] at hv
  have hz:v.2.2=0:=ppavFixedRectD_kernel_negative d b j hd v.2.2 hthird
  have hm (h:M (-d)) (hh:∀ i,D (-d) (-b) i h=0) :
      ppavRectTraceMoment d j k l h v.1=0 ∧ ppavRectTraceMoment d j k l h v.2.1=0 := by
    have h₁:=congrArg Prod.fst he
    have h₂:=congrArg (fun x:M d×M d×M d=>x.2.1) he
    change u.1-(ppavRectD1 d b j k l w).1=v.1 at h₁
    change u.2.1-(ppavRectD1 d b j k l w).2.1=v.2.1 at h₂
    constructor
    · rw [←h₁,map_sub,(hdual h hh).1,(ppavRectTraceMoment_boundary2 d b j k l hjk hjl hkl h hh w).1,sub_self]
    · rw [←h₂,map_sub,(hdual h hh).2,(ppavRectTraceMoment_boundary2 d b j k l hjk hjl hkl h hh w).2,sub_self]
  obtain ⟨a,ha,hak,hal⟩:=ppavRectNegativeActiveExact d b j k l hjk hjl hkl hd hk hl hbk hbl v.1 hk₁ hl₁
    (fun h hh=>(hm h hh).1)
  obtain ⟨c,hc,hck,hcl⟩:=ppavRectNegativeActiveExact d b j k l hjk hjl hkl hd hk hl hbk hbl v.2.1 hk₂ hl₂
    (fun h hh=>(hm h hh).2)
  have hD:ppavRectD1 d b j k l (0,a,c)=v:=by
    apply Prod.ext
    · change D d b j a-D d b k 0=v.1
      rw [map_zero,sub_zero,ha]
    · apply Prod.ext
      · change D d b j c-D d b l 0=v.2.1
        rw [map_zero,sub_zero,hc]
      · change D d b k c-D d b l a=v.2.2
        rw [hck,hal,hz,sub_zero]
  exact ⟨w+(0,a,c),by rw [map_add,hD,←he];abel⟩

/-- Negative degree-two classes are detected by the two separate,
actual holomorphic dual moments on the active-transverse components.
The inactive pair is killed by the negative oscillator's zero kernel. -/
private theorem ppavRectNegativeH2_exact_of_dual (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:d j<0) (hk:d k=0) (hl:d l=0)
    (u:M d×M d×M d) (hu:ppavRectD2 d b j k l u=0)
    (hdual:∀ h:M (-d),(∀ i,D (-d) (-b) i h=0)→
      ppavRectTraceMoment d j k l h u.1=0 ∧ ppavRectTraceMoment d j k l h u.2.1=0) :
    ∃ w,ppavRectD1 d b j k l w=u := by
  apply (ppavRectTransverse_exact d b j k l hjk hjl hkl hk hl).2 u hu
  intro mk ml b' u' hK hL
  let b₁:=ppavShiftWeight b k mk
  let b₂:=ppavShiftWeight b₁ l ml
  let u₁:=d5TripleMap (ppavFixedChar d k (-mk)) u
  let u₂:=d5TripleMap (ppavFixedChar d l (-ml)) u₁
  have hc₁:=ppavRectChar_closed2 d b k mk j k l u hu
  have hc₂:=ppavRectChar_closed2 d b₁ l ml j k l u₁ hc₁
  apply ppavRectNegativeH2_resonant d b₂ j k l hjk hjl hkl hd hk hl hK hL u₂ hc₂
  intro H hH
  let H₁:=ppavFixedChar (-d) l (-ml) H
  let H₀:=ppavFixedChar (-d) k (-mk) H₁
  have hH₁ (i:Fin 3):D (-d) (-b₁) i H₁=0:=by
    change D (-d) (-b₁) i (ppavFixedChar (-d) l (-ml) H)=0
    rw [ppavFixedChar_D,ppavShiftWeight_neg,hH i,map_zero]
  have hH₀ (i:Fin 3):D (-d) (-b) i H₀=0:=by
    change D (-d) (-b) i (ppavFixedChar (-d) k (-mk) H₁)=0
    rw [ppavFixedChar_D,ppavShiftWeight_neg,hH₁,map_zero]
  have he:=hdual H₀ hH₀
  constructor
  · have h:=he.1
    change ppavTraceMean j k l (ppavTraceProduct d
      (ppavFixedChar (-d) k (-mk) (ppavFixedChar (-d) l (-ml) H)) u.1)=0 at h
    change ppavTraceMean j k l (ppavTraceProduct d H (ppavFixedChar d l (-ml) (ppavFixedChar d k (-mk) u.1)))=0
    rwa [ppavTraceProduct_shift,ppavTraceProduct_shift] at h
  · have h:=he.2
    change ppavTraceMean j k l (ppavTraceProduct d
      (ppavFixedChar (-d) k (-mk) (ppavFixedChar (-d) l (-ml) H)) u.2.1)=0 at h
    change ppavTraceMean j k l (ppavTraceProduct d H (ppavFixedChar d l (-ml) (ppavFixedChar d k (-mk) u.2.1)))=0
    rwa [ppavTraceProduct_shift,ppavTraceProduct_shift] at h


/-- On the two transverse invariant directions the positive active
oscillator is surjective. The simultaneous parameter solver from the
obstruction proof is specialized to a constant actual family. -/
private theorem ppavRectPositiveActiveExact (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:0<d j) (hk:d k=0) (hl:d l=0)
    (hbk:b k=0) (hbl:b l=0) (f:M d)
    (hK:ppavFixedRectIndep k f) (hL:ppavFixedRectIndep l f) :
    ∃ w:M d,D d b j w=f ∧ D d b k w=0 ∧ D d b l w=0 := by
  let F:ℝ×ℝ→ℂ:=fun q=>f.val (d5AxisInsert j 0 q)
  have hFs:ContDiff ℝ ∞ F:=d5RectFlatSlice_smooth (f:=ppavRectLift f) (p:=0) f.property.1 j 0
  have hFa:d5AxisAutomorphy (d j) F:=d5RectPeriods_slice f.property.2 j 0
  let G:PV×(ℝ×ℝ)→ℂ:=fun x=>F x.2
  have hG:d5CRSmooth ((Set.univ:Set PV)×ˢ(Set.univ:Set (ℝ×ℝ))) G:=by
    refine d5CR_of_fibers (isOpen_univ.prod isOpen_univ) (hFs.comp contDiff_snd).contDiffOn ?_
    intro x hx
    change DifferentiableAt ℂ (fun _:PV=>F x.2) x.1
    exact differentiableAt_const _
  obtain ⟨w,hws,hw⟩:=d5ParamPositiveAxis_twisted_exact isOpen_univ (d j) hd
    (ppavRectCoeff_const (b j)) hG (fun _ _=>hFa)
  let W:ℝ×ℝ→ℂ:=fun q=>w (0,q)
  have hW:ContDiff ℝ ∞ W:=d5CR_slice_smooth hws (Set.mem_univ (0:PV))
  obtain ⟨hA,hD,_⟩:=hw 0 (Set.mem_univ _)
  have hdeg:∀ a,a≠j→d a=0:=by
    intro a ha
    have h:a=k∨a=l:=by omega
    rcases h with rfl|rfl
    · exact hk
    · exact hl
  let V:=ppavFixedRectFromAxis d j hdeg W hW hA
  refine ⟨V,?_,?_,?_⟩
  · apply Subtype.ext
    funext v
    rw [ppavFixedRectFromAxis_D d b j hdeg W hW hA,hD,
      ppavFixedRect_toAxis j k l hjk hjl hkl hK hL]
  · rw [ppavFixedRectD_indep d b k hk V (ppavFixedRectFromAxis_indep d j k hjk hdeg W hW hA),hbk,zero_smul]
  · rw [ppavFixedRectD_indep d b l hl V (ppavFixedRectFromAxis_indep d j l hjl hdeg W hW hA),hbl,zero_smul]

private def ppavRectPosRep1 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (u:M d×M d×M d) : Prop :=
  ∃ w:M d,∃ a c:M d,(∀ i,D d b i a=0) ∧ (∀ i,D d b i c=0) ∧
    u-ppavRectD0 d b j k l w=(0,a,c)

private def ppavRectPosRep2 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (u:M d×M d×M d) : Prop :=
  ∃ w:M d×M d×M d,∃ a:M d,(∀ i,D d b i a=0) ∧
    u-ppavRectD1 d b j k l w=(0,0,a)

/-- Resonant rectangular positive cochains are represented by the
true holomorphic active kernel times the transverse exterior algebra. -/
private theorem ppavRectPositive_resonant (d:Fin 3→ℤ) (b:Fin 3→ℂ) (j k l:Fin 3)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:0<d j) (hk:d k=0) (hl:d l=0)
    (hbk:b k=0) (hbl:b l=0) :
    (∀ u,ppavRectD1 d b j k l u=0→ppavRectPosRep1 d b j k l u) ∧
    ∀ u,ppavRectD2 d b j k l u=0→ppavRectPosRep2 d b j k l u := by
  let P:=(ppavFixedRectP d l hl).comp (ppavFixedRectP d k hk)
  have hkI (f:M d):ppavFixedRectIndep k (P f):=
    ppavFixedRectP_keep_indep d l k hl (Ne.symm hkl) _ (ppavFixedRectP_indep d k hk f)
  have hlI (f:M d):ppavFixedRectIndep l (P f):=ppavFixedRectP_indep d l hl _
  have hkD (f:M d):D d b k (P f)=0:=(ppavRectMeanBoth_D d b k l hkl hk hl hbk hbl f).1
  have hlD (f:M d):D d b l (P f)=0:=(ppavRectMeanBoth_D d b k l hkl hk hl hbk hbl f).2
  have hactive (f:M d): ∃ w:M d,D d b j w=P f ∧ D d b k w=0 ∧ D d b l w=0:=
    ppavRectPositiveActiveExact d b j k l hjk hjl hkl hd hk hl hbk hbl (P f) (hkI f) (hlI f)
  have hall (f:M d) (h:D d b j (P f)=0) (i:Fin 3):D d b i (P f)=0:=by
    have hi:i=j∨i=k∨i=l:=by omega
    rcases hi with rfl|rfl|rfl
    · exact h
    · exact hkD f
    · exact hlD f
  constructor
  · intro u hu
    let v:=d5TripleMap P u
    obtain ⟨w,hw⟩:=(ppavRectMeanBoth d b j k l hjk hjl hkl hk hl hbk hbl).1 u hu
    have he:u-ppavRectD0 d b j k l w=v:=hw
    have hv:ppavRectD1 d b j k l v=0:=by
      rw [←he,map_sub,hu,(ppavRectD_sq d b j k l).1,sub_self]
    have hx:D d b j (P u.2.1)=0:=by
      have h:=congrArg Prod.fst hv
      change D d b j (P u.2.1)-D d b k (P u.1)=0 at h
      rwa [hkD,sub_zero] at h
    have hy:D d b j (P u.2.2)=0:=by
      have h:=congrArg (fun x:M d×M d×M d=>x.2.1) hv
      change D d b j (P u.2.2)-D d b l (P u.1)=0 at h
      rwa [hlD,sub_zero] at h
    obtain ⟨a,ha,hak,hal⟩:=hactive u.1
    refine ⟨w+a,P u.2.1,P u.2.2,hall _ hx,hall _ hy,?_⟩
    rw [map_add,←sub_sub,he]
    apply Prod.ext
    · change P u.1-D d b j a=0
      rw [ha,sub_self]
    · apply Prod.ext
      · change P u.2.1-D d b k a=P u.2.1
        rw [hak,sub_zero]
      · change P u.2.2-D d b l a=P u.2.2
        rw [hal,sub_zero]
  · intro u hu
    let v:=d5TripleMap P u
    obtain ⟨w,hw⟩:=(ppavRectMeanBoth d b j k l hjk hjl hkl hk hl hbk hbl).2 u hu
    have he:u-ppavRectD1 d b j k l w=v:=hw
    have hv:ppavRectD2 d b j k l v=0:=by
      rw [←he,map_sub,hu,(ppavRectD_sq d b j k l).2,sub_self]
    have hx:D d b j (P u.2.2)=0:=by
      change D d b j (P u.2.2)-D d b k (P u.2.1)+D d b l (P u.1)=0 at hv
      rwa [hkD,hlD,sub_zero,add_zero] at hv
    obtain ⟨a,ha,hak,hal⟩:=hactive u.1
    obtain ⟨c,hc,hck,hcl⟩:=hactive u.2.1
    refine ⟨w+(0,a,c),P u.2.2,hall _ hx,?_⟩
    rw [map_add,←sub_sub,he]
    apply Prod.ext
    · change P u.1-(D d b j a-D d b k 0)=0
      rw [ha,map_zero,sub_zero,sub_self]
    · apply Prod.ext
      · change P u.2.1-(D d b j c-D d b l 0)=0
        rw [hc,map_zero,sub_zero,sub_self]
      · change P u.2.2-(D d b k c-D d b l a)=P u.2.2
        rw [hck,hal,sub_self,sub_zero]

private theorem ppavRectChar_pos1 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) (u:M d×M d×M d)
    (h:ppavRectPosRep1 d (ppavShiftWeight b a m) j k l (d5TripleMap (ppavFixedChar d a (-m)) u)) :
    ppavRectPosRep1 d b j k l u := by
  obtain ⟨w,c,e,hc,he,hw⟩:=h
  let T:=ppavFixedChar d a m
  refine ⟨T w,T c,T e,?_,?_,?_⟩
  · intro i
    rw [ppavFixedChar_D,hc,map_zero]
  · intro i
    rw [ppavFixedChar_D,he,map_zero]
  · have h:=congrArg (d5TripleMap T) hw
    rw [map_sub,ppavRectChar_triple_inverse,←(ppavRectChar_natural d b a m j k l).1] at h
    simpa [d5TripleMap] using h

private theorem ppavRectChar_pos2 (d:Fin 3→ℤ) (b:Fin 3→ℂ) (a:Fin 3) (m:ℤ×ℤ)
    (j k l:Fin 3) (u:M d×M d×M d)
    (h:ppavRectPosRep2 d (ppavShiftWeight b a m) j k l (d5TripleMap (ppavFixedChar d a (-m)) u)) :
    ppavRectPosRep2 d b j k l u := by
  obtain ⟨w,c,hc,hw⟩:=h
  let T:=ppavFixedChar d a m
  refine ⟨d5TripleMap T w,T c,?_,?_⟩
  · intro i
    rw [ppavFixedChar_D,hc,map_zero]
  · have h:=congrArg (d5TripleMap T) hw
    rw [map_sub,ppavRectChar_triple_inverse,←(ppavRectChar_natural d b a m j k l).2.1] at h
    simpa [d5TripleMap] using h

private theorem ppavRectPositiveRepresentatives (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:0<d j) (hk:d k=0) (hl:d l=0) :
    (∀ u,ppavRectD1 d b j k l u=0→ppavRectPosRep1 d b j k l u) ∧
    ∀ u,ppavRectD2 d b j k l u=0→ppavRectPosRep2 d b j k l u := by
  obtain ⟨mk,hmk⟩:=d5FlatCharacter_small (b k)
  obtain ⟨ml,hml⟩:=d5FlatCharacter_small (b l)
  let b₁:=ppavShiftWeight b k mk
  let b₂:=ppavShiftWeight b₁ l ml
  have hbK : ‖b₂ k‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml k‖<_
    rw [ppavShiftWeight_other _ _ _ _ hkl]
    change ‖ppavShiftWeight b k mk k‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hmk
  have hbL : ‖b₂ l‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml l‖<_
    rw [ppavShiftWeight_self]
    change ‖ppavShiftWeight b k mk l+d5DoubleModeLinear ml‖<_
    rw [ppavShiftWeight_other _ _ _ _ (Ne.symm hkl),add_comm]
    exact hml
  have hex₁ (u:M d×M d×M d) (h:∃ w,ppavRectD0 d b₂ j k l w=u):ppavRectPosRep1 d b₂ j k l u:=by
    obtain ⟨w,hw⟩:=h
    exact ⟨w,0,0,fun _=>map_zero _,fun _=>map_zero _,by rw [hw,sub_self];rfl⟩
  have hex₂ (u:M d×M d×M d) (h:∃ w,ppavRectD1 d b₂ j k l w=u):ppavRectPosRep2 d b₂ j k l u:=by
    obtain ⟨w,hw⟩:=h
    exact ⟨w,0,fun _=>map_zero _,by rw [hw,sub_self];rfl⟩
  constructor
  · intro u hu
    let u₁:=d5TripleMap (ppavFixedChar d k (-mk)) u
    let u₂:=d5TripleMap (ppavFixedChar d l (-ml)) u₁
    have h₁:=ppavRectChar_closed1 d b k mk j k l u hu
    have h₂:=ppavRectChar_closed1 d b₁ l ml j k l u₁ h₁
    apply ppavRectChar_pos1 d b k mk j k l u
    apply ppavRectChar_pos1 d b₁ l ml j k l u₁
    by_cases hK:b₂ k=0
    · by_cases hL:b₂ l=0
      · exact (ppavRectPositive_resonant d b₂ j k l hjk hjl hkl hd hk hl hK hL).1 u₂ h₂
      · exact hex₁ u₂ ((ppavRectFlatThird_exact d b₂ j k l hjl hkl hl hbL hL).1 u₂ h₂)
    · exact hex₁ u₂ ((ppavRectFlatSecond_exact d b₂ j k l hjk hkl hk hbK hK).1 u₂ h₂)
  · intro u hu
    let u₁:=d5TripleMap (ppavFixedChar d k (-mk)) u
    let u₂:=d5TripleMap (ppavFixedChar d l (-ml)) u₁
    have h₁:=ppavRectChar_closed2 d b k mk j k l u hu
    have h₂:=ppavRectChar_closed2 d b₁ l ml j k l u₁ h₁
    apply ppavRectChar_pos2 d b k mk j k l u
    apply ppavRectChar_pos2 d b₁ l ml j k l u₁
    by_cases hK:b₂ k=0
    · by_cases hL:b₂ l=0
      · exact (ppavRectPositive_resonant d b₂ j k l hjk hjl hkl hd hk hl hK hL).2 u₂ h₂
      · exact hex₂ u₂ ((ppavRectFlatThird_exact d b₂ j k l hjl hkl hl hbL hL).2 u₂ h₂)
    · exact hex₂ u₂ ((ppavRectFlatSecond_exact d b₂ j k l hjk hkl hk hbK hK).2 u₂ h₂)


end FixedRectangle

section ActualFiberDeck

local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD

/-- The lattice action on the actual fixed rectangular fibre. It is
obtained by descending the already constructed action on germs through
the genuine scalar evaluation, not by choosing an abstract model. -/
private structure ppavIncidenceDeck (V:Type) [AddCommGroup V] [Module ℂ V] where
  T : LL→V→ₗ[ℂ]V
  zero : ∀ x,T 0 x=x
  add : ∀ L K x,T L (T K x)=T (L+K) x
  evenX : ∀ a x,T (d5LatticeEvenX a) x=x
  evenY : ∀ a x,T (d5LatticeEvenY a) x=x

private def ppavFiberInducedMap {R X V:Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup V] [Module ℂ V] {σ:R→+*ℂ} (hσ:Function.Surjective σ)
    (E:X→ₛₗ[σ]V) (I:V→X) (hI:∀ x,E (I x)=x)
    (T:X→ₗ[R]X) (hT:∀ x y,E x=E y→E (T x)=E (T y)) : V→ₗ[ℂ]V where
  toFun x:=E (T (I x))
  map_add' x y:=by
    have he:E (I (x+y))=E (I x+I y):=by rw [hI,map_add,hI,hI]
    rw [hT _ _ he,map_add,map_add]
  map_smul' a x:=by
    obtain ⟨c,hc⟩:=hσ a
    have he:E (I (a • x))=E (c • I x):=by rw [hI,map_smulₛₗ,hI,hc]
    rw [hT _ _ he,map_smul,map_smulₛₗ,hc]
    rfl

private theorem ppavFiberInducedMap_value {R X V:Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup V] [Module ℂ V] {σ:R→+*ℂ} (hσ:Function.Surjective σ)
    (E:X→ₛₗ[σ]V) (I:V→X) (hI:∀ x,E (I x)=x)
    (T:X→ₗ[R]X) (hT:∀ x y,E x=E y→E (T x)=E (T y)) (x:X) :
    ppavFiberInducedMap hσ E I hI T hT (E x)=E (T x):=
  hT _ _ (hI (E x))

private def ppavIncidenceDeckDescend {R X V:Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup V] [Module ℂ V] {σ:R→+*ℂ} (hσ:Function.Surjective σ)
    (E:X→ₛₗ[σ]V) (I:V→X) (hI:∀ x,E (I x)=x)
    (T:LL→X→ₗ[R]X) (hT:∀ L x y,E x=E y→E (T L x)=E (T L y))
    (h0:∀ x,T 0 x=x) (hadd:∀ L K x,T L (T K x)=T (L+K) x)
    (hX:∀ a x,T (d5LatticeEvenX a) x=x) (hY:∀ a x,T (d5LatticeEvenY a) x=x) :
    ppavIncidenceDeck V where
  T L:=ppavFiberInducedMap hσ E I hI (T L) (hT L)
  zero x:=by
    change E (T 0 (I x))=x
    rw [h0,hI]
  add L K x:=by
    change ppavFiberInducedMap hσ E I hI (T L) (hT L) (E (T K (I x)))=E (T (L+K) (I x))
    rw [ppavFiberInducedMap_value,hadd]
  evenX a x:=by
    change E (T (d5LatticeEvenX a) (I x))=x
    rw [hX,hI]
  evenY a x:=by
    change E (T (d5LatticeEvenY a) (I x))=x
    rw [hY,hI]

private def ppavIncidenceDeck.mean {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) : V→ₗ[ℂ]V :=
  d5GaussianDeckMean (1/2:ℂ) A.T

private theorem ppavIncidenceDeck.fixed_iff {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (x:V) :
    A.mean x=x ↔ ∀ L,A.T L x=x :=
  d5GaussianDeckMean_fixed_iff _ (by norm_num) A.T A.zero A.add A.evenX A.evenY x

private theorem ppavIncidenceDeck.mean_fixed {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (x:V) (L:LL) : A.T L (A.mean x)=A.mean x :=
  (A.fixed_iff (A.mean x)).mp
    (d5GaussianDeckMean_idem _ (by norm_num) A.T A.zero A.add A.evenX A.evenY x) L

private theorem ppavIncidenceDeck.mean_comm {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (X:V→ₗ[ℂ]V)
    (h:∀ L x,A.T L (X x)=X (A.T L x)) (x:V) :
    A.mean (X x)=X (A.mean x) :=
  d5GaussianDeckMean_comm _ A.T X h x

private theorem ppavRectCoeffSurjective (p:PV):Function.Surjective (d5CoeffValue p) :=
  fun a=>⟨d5RectConstScalar p a,d5RectValue_constScalar p a⟩

private def ppavRectFiberPairSection (n:Fin 6) (p:PV) :
    (d5BlockSection n p×d5BlockSection n p)→ₛₗ[d5CoeffValue p](M (d5RectBlockDegree n)×M (d5RectBlockDegree n)) where
  toFun x:=(ppavRectFiberSection (d5RectBlockDegree n) p x.1,ppavRectFiberSection (d5RectBlockDegree n) p x.2)
  map_add' _ _:=Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _:=Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)

private def ppavRectPairLift (n:Fin 6) (p:PV) (x:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)) :
    d5BlockSection n p×d5BlockSection n p :=
  (ppavRectLiftGerm _ p x.1,ppavRectLiftGerm _ p x.2)

private theorem ppavRectPairLift_value (n:Fin 6) (p:PV)
    (x:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)) :
    ppavRectFiberPairSection n p (ppavRectPairLift n p x)=x:=
  Prod.ext (ppavRectLiftGerm_value _ p x.1) (ppavRectLiftGerm_value _ p x.2)

private theorem ppavRectFiberPair_congr (n:Fin 6) (p:PV) (L:LL)
    (x y:d5BlockSection n p×d5BlockSection n p)
    (h:ppavRectFiberPairSection n p x=ppavRectFiberPairSection n p y) :
    ppavRectFiberPairSection n p (d5RectPairDeck n L p x)=
      ppavRectFiberPairSection n p (d5RectPairDeck n L p y) := by
  have he:d5RectPairValue n p x=d5RectPairValue n p y:=
    Prod.ext (congrArg (fun z:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)=>z.1.val) h)
      (congrArg (fun z:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)=>z.2.val) h)
  have h':=d5RectPairValue_deck_congr n p L he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))

private def ppavIncidencePositive4 (n:Fin 6) (p:PV) (hd:d5RectDegree n=4) :
    ppavIncidenceDeck (M (d5RectBlockDegree n)) :=
  ppavIncidenceDeckDescend (ppavRectCoeffSurjective p) (ppavRectFiberSection _ p)
    (ppavRectLiftGerm _ p) (ppavRectLiftGerm_value _ p) (fun L=>d5RectGermDeck n L p)
    (fun L _ _ h=>Subtype.ext (d5RectDeck_value_congr n L p (congrArg Subtype.val h)))
    (d5RectGermDeck_zero n p) (fun L K=>d5RectGermDeck_add_degree4 hd L K p)
    (fun a=>d5RectGermDeck_evenX n a p) (fun a=>d5RectGermDeck_evenY n a p)

private def ppavIncidencePositive2 (n:Fin 6) (p:PV) (hd:d5RectDegree n=2) :
    ppavIncidenceDeck (M (d5RectBlockDegree n)×M (d5RectBlockDegree n)) :=
  ppavIncidenceDeckDescend (ppavRectCoeffSurjective p) (ppavRectFiberPairSection n p)
    (ppavRectPairLift n p) (ppavRectPairLift_value n p) (fun L=>d5RectPairDeck n L p)
    (ppavRectFiberPair_congr n p) (d5RectPairDeck_zero n p) (fun L K=>d5RectPairDeck_add hd L K p)
    (fun a=>d5RectPairDeck_evenX n a p) (fun a=>d5RectPairDeck_evenY n a p)

private theorem ppavIncidencePositive4_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=4)
    (L:LL) (x:d5BlockSection n p) :
    (ppavIncidencePositive4 n p hd).T L (ppavRectFiberSection _ p x)=
      ppavRectFiberSection _ p (d5RectGermDeck n L p x) :=
  ppavFiberInducedMap_value (ppavRectCoeffSurjective p) (ppavRectFiberSection _ p)
    (ppavRectLiftGerm _ p) (ppavRectLiftGerm_value _ p) (d5RectGermDeck n L p)
    (fun _ _ h=>Subtype.ext (d5RectDeck_value_congr n L p (congrArg Subtype.val h))) x

private theorem ppavIncidencePositive2_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=2)
    (L:LL) (x:d5BlockSection n p×d5BlockSection n p) :
    (ppavIncidencePositive2 n p hd).T L (ppavRectFiberPairSection n p x)=
      ppavRectFiberPairSection n p (d5RectPairDeck n L p x) :=
  ppavFiberInducedMap_value (ppavRectCoeffSurjective p) (ppavRectFiberPairSection n p)
    (ppavRectPairLift n p) (ppavRectPairLift_value n p) (d5RectPairDeck n L p)
    (ppavRectFiberPair_congr n p L) x


private def ppavRectConjBackMap (d:Fin 3→ℤ) : M (-d)→ₛₗ[starRingEnd ℂ]M d where
  toFun:=ppavRectConjBack d
  map_add' _ _:=by
    apply Subtype.ext
    funext v
    exact map_add (starRingEnd ℂ) _ _
  map_smul' _ _:=by
    apply Subtype.ext
    funext v
    exact map_mul (starRingEnd ℂ) _ _

private theorem ppavRectConjBackMap_left (d:Fin 3→ℤ) (x:M d) :
    ppavRectConjBackMap d (ppavRectConj d x)=x :=
  Subtype.ext (funext fun v=>Complex.conj_conj (x.val v))

private theorem ppavRectConjBackMap_right (d:Fin 3→ℤ) (x:M (-d)) :
    ppavRectConj d (ppavRectConjBackMap d x)=x :=
  ppavRectConjBack_inverse d x

private def ppavConjugateFiberMap {V W:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (C:V→ₛₗ[starRingEnd ℂ]W) (B:W→ₛₗ[starRingEnd ℂ]V) (T:V→ₗ[ℂ]V) : W→ₗ[ℂ]W where
  toFun x:=C (T (B x))
  map_add' _ _:=by rw [map_add,map_add,map_add]
  map_smul' a x:=by
    rw [map_smulₛₗ,map_smul,map_smulₛₗ]
    change conj (conj a) • C (T (B x))=a • C (T (B x))
    rw [Complex.conj_conj]

private def ppavIncidenceDeck.conjugate {V W:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A:ppavIncidenceDeck V) (C:V→ₛₗ[starRingEnd ℂ]W) (B:W→ₛₗ[starRingEnd ℂ]V)
    (hB:∀ x,B (C x)=x) (hC:∀ x,C (B x)=x) : ppavIncidenceDeck W where
  T L:=ppavConjugateFiberMap C B (A.T L)
  zero x:=by change C (A.T 0 (B x))=x;rw [A.zero,hC]
  add L K x:=by change C (A.T L (B (C (A.T K (B x)))))=C (A.T (L+K) (B x));rw [hB,A.add]
  evenX a x:=by change C (A.T (d5LatticeEvenX a) (B x))=x;rw [A.evenX,hC]
  evenY a x:=by change C (A.T (d5LatticeEvenY a) (B x))=x;rw [A.evenY,hC]

private def ppavRectConjPair (d:Fin 3→ℤ) : (M d×M d)→ₛₗ[starRingEnd ℂ](M (-d)×M (-d)) where
  toFun x:=(ppavRectConj d x.1,ppavRectConj d x.2)
  map_add' _ _:=Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _:=Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)

private def ppavRectConjBackPair (d:Fin 3→ℤ) : (M (-d)×M (-d))→ₛₗ[starRingEnd ℂ](M d×M d) where
  toFun x:=(ppavRectConjBackMap d x.1,ppavRectConjBackMap d x.2)
  map_add' _ _:=Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _:=Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)

private def ppavIncidenceNegative4 (n:Fin 6) (p:PV) (hd:d5RectDegree n=4) :
    ppavIncidenceDeck (M (-(d5RectBlockDegree n))) :=
  (ppavIncidencePositive4 n p hd).conjugate (ppavRectConj _) (ppavRectConjBackMap _)
    (ppavRectConjBackMap_left _) (ppavRectConjBackMap_right _)

private def ppavIncidenceNegative2 (n:Fin 6) (p:PV) (hd:d5RectDegree n=2) :
    ppavIncidenceDeck (M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))) :=
  (ppavIncidencePositive2 n p hd).conjugate (ppavRectConjPair _) (ppavRectConjBackPair _)
    (fun x=>Prod.ext (ppavRectConjBackMap_left _ x.1) (ppavRectConjBackMap_left _ x.2))
    (fun x=>Prod.ext (ppavRectConjBackMap_right _ x.1) (ppavRectConjBackMap_right _ x.2))

private def ppavRectScalarDeck (n:Fin 6) (p:PV) (L:LL) : M (d5RectBlockDegree n)→ₗ[ℂ]M (d5RectBlockDegree n) :=
  ppavFiberInducedMap (ppavRectCoeffSurjective p) (ppavRectFiberSection _ p) (ppavRectLiftGerm _ p)
    (ppavRectLiftGerm_value _ p) (d5RectGermDeck n L p)
    (fun _ _ h=>Subtype.ext (d5RectDeck_value_congr n L p (congrArg Subtype.val h)))

private theorem ppavRectScalarDeck_value (n:Fin 6) (p:PV) (L:LL) (f:M (d5RectBlockDegree n)) (v:PV) :
    (ppavRectScalarDeck n p L f).val v=d5RectDeckScalar n L v*f.val (v+ppavZCoord L.val) := by
  change d5RectValue _ p (d5RectGermDeck n L p (ppavRectLiftGerm _ p f)) v=_
  rw [d5RectValue_deck]
  rfl

private def ppavRectNegativeScalarDeck (n:Fin 6) (p:PV) (L:LL) :
    M (-(d5RectBlockDegree n))→ₗ[ℂ]M (-(d5RectBlockDegree n)) :=
  ppavConjugateFiberMap (ppavRectConj _) (ppavRectConjBackMap _) (ppavRectScalarDeck n p L)

private theorem ppavRectNegativeScalarDeck_value (n:Fin 6) (p:PV) (L:LL)
    (f:M (-(d5RectBlockDegree n))) (v:PV) :
    (ppavRectNegativeScalarDeck n p L f).val v=conj (d5RectDeckScalar n L v)*f.val (v+ppavZCoord L.val) := by
  change conj ((ppavRectScalarDeck n p L (ppavRectConjBackMap _ f)).val v)=_
  rw [ppavRectScalarDeck_value,map_mul]
  change conj (d5RectDeckScalar n L v)*conj (conj (f.val (v+ppavZCoord L.val)))=_
  rw [Complex.conj_conj]

private theorem ppavIncidencePositive4_T (n:Fin 6) (p:PV) (hd:d5RectDegree n=4) (L:LL) :
    (ppavIncidencePositive4 n p hd).T L=ppavRectScalarDeck n p L:=rfl

private theorem ppavIncidenceNegative4_T (n:Fin 6) (p:PV) (hd:d5RectDegree n=4) (L:LL) :
    (ppavIncidenceNegative4 n p hd).T L=ppavRectNegativeScalarDeck n p L:=rfl

private theorem ppavIncidencePositive2_T (n:Fin 6) (p:PV) (hd:d5RectDegree n=2) (L:LL)
    (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)) :
    (ppavIncidencePositive2 n p hd).T L f=
      if ppavLatticeS L (d5ProbeDir n)%2=0 then
        (ppavRectScalarDeck n p L f.1,(-1:ℂ)^(ppavLatticeM L (d5ProbeDir n)) • ppavRectScalarDeck n p L f.2)
      else ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n)) • ppavRectScalarDeck n p L f.2,ppavRectScalarDeck n p L f.1) := by
  change ppavRectFiberPairSection n p (d5RectPairDeck n L p (ppavRectPairLift n p f))=_
  unfold d5RectPairDeck
  by_cases h:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [h,ite_true,LinearMap.coe_mk,AddHom.coe_mk]
    apply Prod.ext
    · rfl
    · change ppavRectFiberSection _ p (d5RectParity n L p • _) = _
      rw [map_smulₛₗ,show d5RectParity n L p=d5RectConstScalar p ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) from rfl,
        d5RectValue_constScalar]
      rfl
  · simp only [h,ite_false,LinearMap.coe_mk,AddHom.coe_mk]
    apply Prod.ext
    · change ppavRectFiberSection _ p (d5RectParity n L p • _) = _
      rw [map_smulₛₗ,show d5RectParity n L p=d5RectConstScalar p ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) from rfl,
        d5RectValue_constScalar]
      rfl
    · rfl

private theorem ppavIncidenceNegative2_T (n:Fin 6) (p:PV) (hd:d5RectDegree n=2) (L:LL)
    (f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))) :
    (ppavIncidenceNegative2 n p hd).T L f=
      if ppavLatticeS L (d5ProbeDir n)%2=0 then
        (ppavRectNegativeScalarDeck n p L f.1,conj ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) • ppavRectNegativeScalarDeck n p L f.2)
      else (conj ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) • ppavRectNegativeScalarDeck n p L f.2,ppavRectNegativeScalarDeck n p L f.1) := by
  change ppavRectConjPair _ ((ppavIncidencePositive2 n p hd).T L (ppavRectConjBackPair _ f))=_
  rw [ppavIncidencePositive2_T]
  by_cases h:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [h,ite_true]
    apply Prod.ext
    · rfl
    · change ppavRectConj _ (_ • ppavRectScalarDeck n p L (ppavRectConjBackMap _ f.2))=_
      rw [map_smulₛₗ]
      rfl
  · simp only [h,ite_false]
    apply Prod.ext
    · change ppavRectConj _ (_ • ppavRectScalarDeck n p L (ppavRectConjBackMap _ f.2))=_
      rw [map_smulₛₗ]
      rfl
    · rfl

private theorem ppavRectNegativeScalarDeck_D (n:Fin 6) (p:PV) (b:Fin 3→ℂ) (L:LL) (a:Fin 3)
    (f:M (-(d5RectBlockDegree n))) :
    D _ b a (ppavRectNegativeScalarDeck n p L f)=ppavRectNegativeScalarDeck n p L (D _ b a f) := by
  apply Subtype.ext
  funext v
  rw [ppavRectNegativeScalarDeck_value,ppavFixedRectD_apply]
  rw [show (ppavRectNegativeScalarDeck n p L f).val=
    fun w=>conj (d5RectDeckScalar n L w)*f.val (w+ppavZCoord L.val) from
      funext (ppavRectNegativeScalarDeck_value n p L f),ppavFixedRectD_apply]
  exact ppavNegDeck_D n b L a f.val f.property.1 v

private theorem ppavRectScalarDeck_D (n:Fin 6) (p:PV) (L:LL) (a:Fin 3)
    (f:M (d5RectBlockDegree n)) :
    let b:=fun j=>d5BlockWeight n j p
    D _ b a (ppavRectScalarDeck n p L f)=ppavRectScalarDeck n p L (D _ b a f) := by
  let x:=ppavRectLiftGerm (d5RectBlockDegree n) p f
  have hE (x:d5BlockSection n p):ppavRectFiberSection _ p (d5BlockGermD n p a x)=
      D _ (fun j=>d5BlockWeight n j p) a (ppavRectFiberSection _ p x) :=
    ppavRectFiberSection_D _ p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) a x
  change D _ (fun j=>d5BlockWeight n j p) a (ppavRectFiberSection _ p (d5RectGermDeck n L p x))=_
  rw [←hE,←d5BlockGermD_deck,←ppavFiberInducedMap_value (ppavRectCoeffSurjective p) (ppavRectFiberSection _ p)
    (ppavRectLiftGerm _ p) (ppavRectLiftGerm_value _ p) (d5RectGermDeck n L p)
    (fun _ _ h=>Subtype.ext (d5RectDeck_value_congr n L p (congrArg Subtype.val h))),hE,ppavRectLiftGerm_value]
  rfl


private theorem ppavIncidencePositive4_comm (n:Fin 6) (p:PV) (hd:d5RectDegree n=4)
    (L:LL) (a:Fin 3) (f:M (d5RectBlockDegree n)) :
    let b:=fun j=>d5BlockWeight n j p
    D _ b a ((ppavIncidencePositive4 n p hd).T L f)=(ppavIncidencePositive4 n p hd).T L (D _ b a f) :=
  ppavRectScalarDeck_D n p L a f

private theorem ppavIncidenceNegative4_comm (n:Fin 6) (p:PV) (hd:d5RectDegree n=4)
    (b:Fin 3→ℂ) (L:LL) (a:Fin 3) (f:M (-(d5RectBlockDegree n))) :
    D _ b a ((ppavIncidenceNegative4 n p hd).T L f)=(ppavIncidenceNegative4 n p hd).T L (D _ b a f) :=
  ppavRectNegativeScalarDeck_D n p b L a f

private theorem ppavIncidencePositive2_comm (n:Fin 6) (p:PV) (hd:d5RectDegree n=2)
    (L:LL) (a:Fin 3) (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n)) :
    let X:=d5PairMap (D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j p) a)
    X ((ppavIncidencePositive2 n p hd).T L f)=(ppavIncidencePositive2 n p hd).T L (X f) := by
  dsimp only
  rw [ppavIncidencePositive2_T,ppavIncidencePositive2_T]
  by_cases h:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [h,ite_true]
    apply Prod.ext
    · exact ppavRectScalarDeck_D n p L a f.1
    · change D _ _ a (_ • ppavRectScalarDeck n p L f.2)=_
      rw [map_smul,ppavRectScalarDeck_D]
      rfl
  · simp only [h,ite_false]
    apply Prod.ext
    · change D _ _ a (_ • ppavRectScalarDeck n p L f.2)=_
      rw [map_smul,ppavRectScalarDeck_D]
      rfl
    · exact ppavRectScalarDeck_D n p L a f.1

private theorem ppavIncidenceNegative2_comm (n:Fin 6) (p:PV) (hd:d5RectDegree n=2)
    (b:Fin 3→ℂ) (L:LL) (a:Fin 3) (f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))) :
    let X:=d5PairMap (D (-(d5RectBlockDegree n)) b a)
    X ((ppavIncidenceNegative2 n p hd).T L f)=(ppavIncidenceNegative2 n p hd).T L (X f) := by
  dsimp only
  rw [ppavIncidenceNegative2_T,ppavIncidenceNegative2_T]
  by_cases h:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [h,ite_true]
    apply Prod.ext
    · exact ppavRectNegativeScalarDeck_D n p b L a f.1
    · change D _ b a (_ • ppavRectNegativeScalarDeck n p L f.2)=_
      rw [map_smul,ppavRectNegativeScalarDeck_D]
      rfl
  · simp only [h,ite_false]
    apply Prod.ext
    · change D _ b a (_ • ppavRectNegativeScalarDeck n p L f.2)=_
      rw [map_smul,ppavRectNegativeScalarDeck_D]
      rfl
    · exact ppavRectNegativeScalarDeck_D n p b L a f.1

private theorem ppavIncidenceMean_value {R X V:Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup V] [Module ℂ V] {σ:R→+*ℂ} (E:X→ₛₗ[σ]V)
    (A:ppavIncidenceDeck V) (T:LL→X→ₗ[R]X) (c:R) (hc:σ c=1/2)
    (hT:∀ L x,A.T L (E x)=E (T L x)) (x:X) :
    E (d5GaussianDeckMean c T x)=A.mean (E x) := by
  have h (L:LL) (x:X):E (d5InvolutionMean c (T L) x)=d5InvolutionMean (1/2:ℂ) (A.T L) (E x):=by
    rw [d5InvolutionMean_apply,d5InvolutionMean_apply,map_smulₛₗ,map_add,←hT,hc]
  simp only [ppavIncidenceDeck.mean,d5GaussianDeckMean,d5ThreeDeckMean,LinearMap.comp_apply,h]

private theorem ppavIncidencePositive4_mean_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=4) (x:d5BlockSection n p) :
    ppavRectFiberSection _ p (d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectGermDeck n L p) x)=
      (ppavIncidencePositive4 n p hd).mean (ppavRectFiberSection _ p x) :=
  ppavIncidenceMean_value _ _ _ _ (d5RectValue_constScalar p (1/2)) (ppavIncidencePositive4_value n p hd) x

private theorem ppavIncidencePositive2_mean_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=2)
    (x:d5BlockSection n p×d5BlockSection n p) :
    ppavRectFiberPairSection n p (d5GaussianDeckMean (d5RectHalfScalar p) (fun L=>d5RectPairDeck n L p) x)=
      (ppavIncidencePositive2 n p hd).mean (ppavRectFiberPairSection n p x) :=
  ppavIncidenceMean_value _ _ _ _ (d5RectValue_constScalar p (1/2)) (ppavIncidencePositive2_value n p hd) x

private theorem ppavIncidencePositive4_kernel (r n:Fin 6) (hd:d5RectDegree n=4)
    (f:M (d5RectBlockDegree n))
    (hF:(ppavIncidencePositive4 n (d5NodePointB r) hd).mean f=f)
    (hf:∀ i,D _ (fun j=>d5BlockWeight n j (d5NodePointB r)) i f=0) :
    (¬(n=r∨n=d5NodeNext r)→f=0) ∧ ∃ a:ℂ,f=a • ppavGBlock r n (d5RowStart n) (d5RowStart_label n) := by
  let p:=d5NodePointB r
  let d:=d5RectBlockDegree n
  let b:=fun j=>d5BlockWeight n j p
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  have hk:d k=0:=d5RectBlockDegree_flat n k (Ne.symm hjk)
  have hl:d l=0:=d5RectBlockDegree_flat n l (Ne.symm hjl)
  by_cases hK:∃ mk:ℤ×ℤ,b k+d5DoubleModeLinear mk=0
  · by_cases hL:∃ ml:ℤ×ℤ,b l+d5DoubleModeLinear ml=0
    · obtain ⟨mk,hmk⟩:=hK
      obtain ⟨ml,hml⟩:=hL
      let T:=fun L=>d5RectGermDeck n L p
      let Q:=d5GaussianDeckMean (d5RectHalfScalar p) T
      let x₀:=ppavRectLiftGerm d p f
      let x:↥(d5FixedSubmodule Q):=⟨Q x₀,d5GaussianDeckMean_idem _ (d5RectHalfScalar_add p) T
        (d5RectGermDeck_zero n p) (fun L K=>d5RectGermDeck_add_degree4 hd L K p)
        (fun a=>d5RectGermDeck_evenX n a p) (fun a=>d5RectGermDeck_evenY n a p) x₀⟩
      let y₀:=ppavRectLiftGerm d p (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))
      let y:↥(d5FixedSubmodule Q):=⟨y₀,ppavGBlock4_fixed r n hd⟩
      have hxF:ppavRectFiberSection d p x.val=f:=by
        change ppavRectFiberSection d p (Q x₀)=f
        rw [ppavIncidencePositive4_mean_value n p hd,ppavRectLiftGerm_value,hF]
      have hx₀ (i:Fin 3):d5RectValue d p (d5BlockGermD n p i x₀)=0:=
        ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) f hf i
      have hx (i:Fin 3):d5RectValue d p (d5BlockGermD n p i x.val)=0:=
        ppavMeanClosed4 n p i x₀ (hx₀ i)
      have hy (i:Fin 3):d5RectValue d p (d5BlockGermD n p i y.val)=0:=
        ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n)
          _ (ppavGBlock_closed r n (d5RowStart n) (d5RowStart_label n)) i
      have hk':d5BlockShiftWeight (d5BlockWeight n) k l mk ml k p=0:=
        (d5ShiftedBlockWeight_left _ _ _ hkl _ _ _).trans hmk
      have hl':d5BlockShiftWeight (d5BlockWeight n) k l mk ml l p=0:=
        (d5ShiftedBlockWeight_right _ _ _ hkl _ _ _).trans hml
      have hLine:=ppavActualPositive4_fibers n p k l hjk hjl hkl hk hl (d5BlockWeight n) mk ml Set.univ
        isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) hd hk' hl' x y hx hy
      have hzero (hn:¬(n=r∨n=d5NodeNext r)):f=0:=by
        rw [←hxF]
        exact Subtype.ext (hLine.1 (ppavNonincidentSign r n k l hjk hjl hkl mk ml hmk hml hn))
      refine ⟨hzero,?_⟩
      by_cases hn:n=r∨n=d5NodeNext r
      · obtain ⟨a,ha⟩:=hLine.2 (ppavGNormalized_nonzero r n hn)
        refine ⟨a,?_⟩
        rw [←hxF]
        exact Subtype.ext ha
      · exact ⟨0,by rw [hzero hn,zero_smul]⟩
    · have hf₀:=ppavFixedRectD_kernel_nonresonant d b l hl (fun m h=>hL ⟨m,h⟩) f (hf l)
      exact ⟨fun _=>hf₀,⟨0,by rw [hf₀,zero_smul]⟩⟩
  · have hf₀:=ppavFixedRectD_kernel_nonresonant d b k hk (fun m h=>hK ⟨m,h⟩) f (hf k)
    exact ⟨fun _=>hf₀,⟨0,by rw [hf₀,zero_smul]⟩⟩

private theorem ppavIncidencePositive2_kernel (r n:Fin 6) (hd:d5RectDegree n=2)
    (f:M (d5RectBlockDegree n)×M (d5RectBlockDegree n))
    (hF:(ppavIncidencePositive2 n (d5NodePointB r) hd).mean f=f)
    (hf:∀ i,d5PairMap (D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) i) f=0) :
    (¬(n=r∨n=d5NodeNext r)→f=0) ∧
    ∃ a:ℂ,f=a • (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)) := by
  let p:=d5NodePointB r
  let d:=d5RectBlockDegree n
  let b:=fun j=>d5BlockWeight n j p
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  have hk:d k=0:=d5RectBlockDegree_flat n k (Ne.symm hjk)
  have hl:d l=0:=d5RectBlockDegree_flat n l (Ne.symm hjl)
  have hf₁ (i:Fin 3):D d b i f.1=0:=congrArg Prod.fst (hf i)
  have hf₂ (i:Fin 3):D d b i f.2=0:=congrArg Prod.snd (hf i)
  by_cases hK:∃ mk:ℤ×ℤ,b k+d5DoubleModeLinear mk=0
  · by_cases hL:∃ ml:ℤ×ℤ,b l+d5DoubleModeLinear ml=0
    · obtain ⟨mk,hmk⟩:=hK
      obtain ⟨ml,hml⟩:=hL
      let T:=fun L=>d5RectPairDeck n L p
      let Q:=d5GaussianDeckMean (d5RectHalfScalar p) T
      let x₀:=ppavRectPairLift n p f
      let x:↥(d5FixedSubmodule Q):=⟨Q x₀,d5GaussianDeckMean_idem _ (d5RectHalfScalar_add p) T
        (d5RectPairDeck_zero n p) (fun L K=>d5RectPairDeck_add hd L K p)
        (fun a=>d5RectPairDeck_evenX n a p) (fun a=>d5RectPairDeck_evenY n a p) x₀⟩
      let g:=(ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
        ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
      let y₀:=ppavRectPairLift n p g
      let y:↥(d5FixedSubmodule Q):=⟨y₀,ppavGBlock2_fixed r n hd⟩
      have hxF:ppavRectFiberPairSection n p x.val=f:=by
        change ppavRectFiberPairSection n p (Q x₀)=f
        rw [ppavIncidencePositive2_mean_value n p hd,ppavRectPairLift_value,hF]
      have hx₀ (i:Fin 3):d5RectPairValue n p (d5BlockPairD n p i x₀)=0:=
        Prod.ext (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) f.1 hf₁ i)
          (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) f.2 hf₂ i)
      have hx (i:Fin 3):d5RectPairValue n p (d5BlockPairD n p i x.val)=0:=
        ppavMeanClosed2 n p i x₀ (hx₀ i)
      have hy (i:Fin 3):d5RectPairValue n p (d5BlockPairD n p i y.val)=0:=
        Prod.ext (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) _
          (ppavGBlock_closed r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)) i)
          (ppavGermLift_D_zero d p (d5BlockWeight n) Set.univ isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) _
          (ppavGBlock_closed r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)) i)
      have hk':d5BlockShiftWeight (d5BlockWeight n) k l mk ml k p=0:=
        (d5ShiftedBlockWeight_left _ _ _ hkl _ _ _).trans hmk
      have hl':d5BlockShiftWeight (d5BlockWeight n) k l mk ml l p=0:=
        (d5ShiftedBlockWeight_right _ _ _ hkl _ _ _).trans hml
      have hLine:=ppavActualPositive2_fibers n p k l hjk hjl hkl hk hl (d5BlockWeight n) mk ml Set.univ
        isOpen_univ (Set.mem_univ p) (d5BlockWeight_smooth n) hd hk' hl' x y hx hy
      have hzero (hn:¬(n=r∨n=d5NodeNext r)):f=0:=by
        rw [←hxF]
        have h:=hLine.1 (ppavNonincidentSign r n k l hjk hjl hkl mk ml hmk hml hn)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
      refine ⟨hzero,?_⟩
      by_cases hn:n=r∨n=d5NodeNext r
      · obtain ⟨a,ha⟩:=hLine.2 (fun he=>ppavGNormalized_nonzero r n hn (congrArg Prod.fst he))
        refine ⟨a,?_⟩
        rw [←hxF]
        exact Prod.ext (Subtype.ext (congrArg Prod.fst ha)) (Subtype.ext (congrArg Prod.snd ha))
      · exact ⟨0,by rw [hzero hn,zero_smul]⟩
    · have h₁:=ppavFixedRectD_kernel_nonresonant d b l hl (fun m h=>hL ⟨m,h⟩) f.1 (hf₁ l)
      have h₂:=ppavFixedRectD_kernel_nonresonant d b l hl (fun m h=>hL ⟨m,h⟩) f.2 (hf₂ l)
      have hz:f=0:=Prod.ext h₁ h₂
      exact ⟨fun _=>hz,⟨0,by rw [hz,zero_smul]⟩⟩
  · have h₁:=ppavFixedRectD_kernel_nonresonant d b k hk (fun m h=>hK ⟨m,h⟩) f.1 (hf₁ k)
    have h₂:=ppavFixedRectD_kernel_nonresonant d b k hk (fun m h=>hK ⟨m,h⟩) f.2 (hf₂ k)
    have hz:f=0:=Prod.ext h₁ h₂
    exact ⟨fun _=>hz,⟨0,by rw [hz,zero_smul]⟩⟩


private theorem ppavIncidenceMean_natural {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (X Y Z:V→ₗ[ℂ]V)
    (hX:∀ L x,A.T L (X x)=X (A.T L x))
    (hY:∀ L x,A.T L (Y x)=Y (A.T L x))
    (hZ:∀ L x,A.T L (Z x)=Z (A.T L x)) :
    (∀ x,d5OpKoszul0 X Y Z (A.mean x)=d5TripleMap A.mean (d5OpKoszul0 X Y Z x)) ∧
    (∀ x,d5OpKoszul1 X Y Z (d5TripleMap A.mean x)=d5TripleMap A.mean (d5OpKoszul1 X Y Z x)) ∧
    ∀ x,d5OpKoszul2 X Y Z (d5TripleMap A.mean x)=A.mean (d5OpKoszul2 X Y Z x) :=
  d5OpKoszul_natural X Y Z X Y Z A.mean
    (fun x=>(A.mean_comm X hX x).symm) (fun x=>(A.mean_comm Y hY x).symm)
    (fun x=>(A.mean_comm Z hZ x).symm)

private theorem ppavIncidenceMean_idem {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (x:V):A.mean (A.mean x)=A.mean x :=
  (A.fixed_iff _).mpr (A.mean_fixed x)

private theorem ppavIncidenceMean_triple_idem {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (x:V×V×V):d5TripleMap A.mean (d5TripleMap A.mean x)=d5TripleMap A.mean x :=
  Prod.ext (ppavIncidenceMean_idem A x.1)
    (Prod.ext (ppavIncidenceMean_idem A x.2.1) (ppavIncidenceMean_idem A x.2.2))

private theorem ppavIncidenceMean_rep1 {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (X Y Z:V→ₗ[ℂ]V)
    (hX:∀ L x,A.T L (X x)=X (A.T L x))
    (hY:∀ L x,A.T L (Y x)=Y (A.T L x))
    (hZ:∀ L x,A.T L (Z x)=Z (A.T L x))
    (u:V×V×V) (hu:d5TripleMap A.mean u=u) (w a c:V)
    (hw:u-d5OpKoszul0 X Y Z w=(0,a,c)) :
    u-d5OpKoszul0 X Y Z (A.mean w)=(0,A.mean a,A.mean c) := by
  have h:=congrArg (d5TripleMap A.mean) hw
  rw [map_sub,hu,←(ppavIncidenceMean_natural A X Y Z hX hY hZ).1] at h
  simpa [d5TripleMap] using h

private theorem ppavIncidenceMean_rep2 {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (X Y Z:V→ₗ[ℂ]V)
    (hX:∀ L x,A.T L (X x)=X (A.T L x))
    (hY:∀ L x,A.T L (Y x)=Y (A.T L x))
    (hZ:∀ L x,A.T L (Z x)=Z (A.T L x))
    (u:V×V×V) (hu:d5TripleMap A.mean u=u) (w:V×V×V) (a:V)
    (hw:u-d5OpKoszul1 X Y Z w=(0,0,a)) :
    u-d5OpKoszul1 X Y Z (d5TripleMap A.mean w)=(0,0,A.mean a) := by
  have h:=congrArg (d5TripleMap A.mean) hw
  rw [map_sub,hu,←(ppavIncidenceMean_natural A X Y Z hX hY hZ).2.1] at h
  simpa [d5TripleMap] using h

private theorem ppavIncidenceMean_exact2 {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (X Y Z:V→ₗ[ℂ]V)
    (hX:∀ L x,A.T L (X x)=X (A.T L x))
    (hY:∀ L x,A.T L (Y x)=Y (A.T L x))
    (hZ:∀ L x,A.T L (Z x)=Z (A.T L x))
    (u:V×V×V) (hu:d5TripleMap A.mean u=u) (w:V×V×V)
    (hw:d5OpKoszul1 X Y Z w=u) :
    d5OpKoszul1 X Y Z (d5TripleMap A.mean w)=u := by
  rw [(ppavIncidenceMean_natural A X Y Z hX hY hZ).2.1,hw,hu]

private theorem ppavIncidenceChooseScalar {V:Type} [AddCommGroup V] [Module ℂ V]
    (inc:Prop) [Decidable inc] (f G:V)
    (h:(¬inc→f=0) ∧ ∃ a:ℂ,f=a • G) :
    ∃ a:ℂ,f=a • G ∧ (¬inc→a=0) := by
  by_cases hi:inc
  · obtain ⟨a,ha⟩:=h.2
    exact ⟨a,ha,fun hn=>(hn hi).elim⟩
  · exact ⟨0,by rw [h.1 hi,zero_smul],fun _=>rfl⟩

private theorem ppavIncidencePositive4_representatives (r n:Fin 6) (hd:d5RectDegree n=4) :
    let d:=d5RectBlockDegree n
    let p:=d5NodePointB r
    let A:=ppavIncidencePositive4 n p hd
    let b:=fun a=>d5BlockWeight n a p
    let j:=d5ProbeDir n
    let k:=j+1
    let l:=j+2
    let G:=ppavGBlock r n (d5RowStart n) (d5RowStart_label n)
    (∀ u,ppavRectD1 d b j k l u=0→d5TripleMap A.mean u=u→
      ∃ w:M d,A.mean w=w∧∃ a c:ℂ,(¬(n=r∨n=d5NodeNext r)→a=0∧c=0)∧
        u-ppavRectD0 d b j k l w=(0,a • G,c • G)) ∧
    ∀ u,ppavRectD2 d b j k l u=0→d5TripleMap A.mean u=u→
      ∃ w:M d×M d×M d,d5TripleMap A.mean w=w∧∃ a:ℂ,(¬(n=r∨n=d5NodeNext r)→a=0)∧
        u-ppavRectD1 d b j k l w=(0,0,a • G) := by
  intro d p A b j k l G
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  have hk:d k=0:=d5RectBlockDegree_flat n k (Ne.symm hjk)
  have hl:d l=0:=d5RectBlockDegree_flat n l (Ne.symm hjl)
  have hpos:0<d j:=by change 0<d5RectBlockDegree n (d5ProbeDir n);rw [d5RectBlockDegree_active];exact d5RectDegree_pos n
  have hrep:=ppavRectPositiveRepresentatives d b j k l hjk hjl hkl hpos hk hl
  have hcomm (i:Fin 3) (L:LL) (f:M d):A.T L (D d b i f)=D d b i (A.T L f):=
    (ppavIncidencePositive4_comm n p hd L i f).symm
  have hkernel (f:M d) (hf:∀ i,D d b i f=0) :
      ∃ a:ℂ,A.mean f=a • G ∧ (¬(n=r∨n=d5NodeNext r)→a=0) := by
    refine ppavIncidenceChooseScalar (n=r∨n=d5NodeNext r) (A.mean f) G ?_
    refine ppavIncidencePositive4_kernel r n hd (A.mean f) (ppavIncidenceMean_idem A f) ?_
    intro i
    rw [←A.mean_comm _ (hcomm i),hf i,map_zero]
  constructor
  · intro u hu hfix
    obtain ⟨w,a,c,ha,hc,hw⟩:=hrep.1 u hu
    obtain ⟨s,hs,hns⟩:=hkernel a ha
    obtain ⟨t,ht,hnt⟩:=hkernel c hc
    refine ⟨A.mean w,ppavIncidenceMean_idem A w,s,t,fun h=>⟨hns h,hnt h⟩,?_⟩
    change u-d5OpKoszul0 (D d b j) (D d b k) (D d b l) (A.mean w)=(0,s • G,t • G)
    rw [ppavIncidenceMean_rep1 A (D d b j) (D d b k) (D d b l) (hcomm j) (hcomm k) (hcomm l) u hfix w a c hw,hs,ht]
  · intro u hu hfix
    obtain ⟨w,a,ha,hw⟩:=hrep.2 u hu
    obtain ⟨s,hs,hns⟩:=hkernel a ha
    refine ⟨d5TripleMap A.mean w,ppavIncidenceMean_triple_idem A w,s,hns,?_⟩
    change u-d5OpKoszul1 (D d b j) (D d b k) (D d b l) (d5TripleMap A.mean w)=(0,0,s • G)
    rw [ppavIncidenceMean_rep2 A (D d b j) (D d b k) (D d b l) (hcomm j) (hcomm k) (hcomm l) u hfix w a hw,hs]

private def ppavPairTripleFst {V:Type} (u:(V×V)×(V×V)×(V×V)) : V×V×V :=
  (u.1.1,u.2.1.1,u.2.2.1)

private def ppavPairTripleSnd {V:Type} (u:(V×V)×(V×V)×(V×V)) : V×V×V :=
  (u.1.2,u.2.1.2,u.2.2.2)

private def ppavTriplePair {V:Type} (u v:V×V×V) : (V×V)×(V×V)×(V×V) :=
  ((u.1,v.1),(u.2.1,v.2.1),(u.2.2,v.2.2))

private theorem ppavPairTriple_ext {V:Type} {u v:(V×V)×(V×V)×(V×V)}
    (h₁:ppavPairTripleFst u=ppavPairTripleFst v) (h₂:ppavPairTripleSnd u=ppavPairTripleSnd v) : u=v :=
  Prod.ext (Prod.ext (congrArg (fun x:V×V×V=>x.1) h₁) (congrArg (fun x:V×V×V=>x.1) h₂))
    (Prod.ext (Prod.ext (congrArg (fun x:V×V×V=>x.2.1) h₁) (congrArg (fun x:V×V×V=>x.2.1) h₂))
      (Prod.ext (congrArg (fun x:V×V×V=>x.2.2) h₁) (congrArg (fun x:V×V×V=>x.2.2) h₂)))

private theorem ppavIncidencePositive2_representatives (r n:Fin 6) (hd:d5RectDegree n=2) :
    let d:=d5RectBlockDegree n
    let p:=d5NodePointB r
    let A:=ppavIncidencePositive2 n p hd
    let b:=fun a=>d5BlockWeight n a p
    let j:=d5ProbeDir n
    let k:=j+1
    let l:=j+2
    let X:=d5PairMap (D d b j)
    let Y:=d5PairMap (D d b k)
    let Z:=d5PairMap (D d b l)
    let G:=(ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
    (∀ u,d5OpKoszul1 X Y Z u=0→d5TripleMap A.mean u=u→
      ∃ w:M d×M d,A.mean w=w∧∃ a c:ℂ,(¬(n=r∨n=d5NodeNext r)→a=0∧c=0)∧
        u-d5OpKoszul0 X Y Z w=(0,a • G,c • G)) ∧
    ∀ u,d5OpKoszul2 X Y Z u=0→d5TripleMap A.mean u=u→
      ∃ w:(M d×M d)×(M d×M d)×(M d×M d),d5TripleMap A.mean w=w∧∃ a:ℂ,(¬(n=r∨n=d5NodeNext r)→a=0)∧
        u-d5OpKoszul1 X Y Z w=(0,0,a • G) := by
  intro d p A b j k l X Y Z G
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  have hk:d k=0:=d5RectBlockDegree_flat n k (Ne.symm hjk)
  have hl:d l=0:=d5RectBlockDegree_flat n l (Ne.symm hjl)
  have hpos:0<d j:=by change 0<d5RectBlockDegree n (d5ProbeDir n);rw [d5RectBlockDegree_active];exact d5RectDegree_pos n
  have hrep:=ppavRectPositiveRepresentatives d b j k l hjk hjl hkl hpos hk hl
  have hcomm (i:Fin 3) (L:LL) (f:M d×M d):
      A.T L (d5PairMap (D d b i) f)=d5PairMap (D d b i) (A.T L f):=
    (ppavIncidencePositive2_comm n p hd L i f).symm
  have hkernel (f:M d×M d) (hf:∀ i,d5PairMap (D d b i) f=0) :
      ∃ a:ℂ,A.mean f=a • G ∧ (¬(n=r∨n=d5NodeNext r)→a=0) := by
    refine ppavIncidenceChooseScalar (n=r∨n=d5NodeNext r) (A.mean f) G ?_
    refine ppavIncidencePositive2_kernel r n hd (A.mean f) (ppavIncidenceMean_idem A f) ?_
    intro i
    rw [←A.mean_comm _ (hcomm i),hf i,map_zero]
  constructor
  · intro u hu hfix
    have h₁:ppavRectD1 d b j k l (ppavPairTripleFst u)=0:=congrArg ppavPairTripleFst hu
    have h₂:ppavRectD1 d b j k l (ppavPairTripleSnd u)=0:=congrArg ppavPairTripleSnd hu
    obtain ⟨w₁,a₁,c₁,ha₁,hc₁,hw₁⟩:=hrep.1 _ h₁
    obtain ⟨w₂,a₂,c₂,ha₂,hc₂,hw₂⟩:=hrep.1 _ h₂
    have hw:u-d5OpKoszul0 X Y Z (w₁,w₂)=(0,(a₁,a₂),(c₁,c₂)):=
      ppavPairTriple_ext hw₁ hw₂
    obtain ⟨s,hs,hns⟩:=hkernel (a₁,a₂) (fun i=>Prod.ext (ha₁ i) (ha₂ i))
    obtain ⟨t,ht,hnt⟩:=hkernel (c₁,c₂) (fun i=>Prod.ext (hc₁ i) (hc₂ i))
    refine ⟨A.mean (w₁,w₂),ppavIncidenceMean_idem A _,s,t,fun h=>⟨hns h,hnt h⟩,?_⟩
    rw [ppavIncidenceMean_rep1 A X Y Z (hcomm j) (hcomm k) (hcomm l) u hfix (w₁,w₂) (a₁,a₂) (c₁,c₂) hw,hs,ht]
  · intro u hu hfix
    have h₁:ppavRectD2 d b j k l (ppavPairTripleFst u)=0:=congrArg Prod.fst hu
    have h₂:ppavRectD2 d b j k l (ppavPairTripleSnd u)=0:=congrArg Prod.snd hu
    obtain ⟨w₁,a₁,ha₁,hw₁⟩:=hrep.2 _ h₁
    obtain ⟨w₂,a₂,ha₂,hw₂⟩:=hrep.2 _ h₂
    have hw:u-d5OpKoszul1 X Y Z (ppavTriplePair w₁ w₂)=(0,0,(a₁,a₂)):=
      ppavPairTriple_ext hw₁ hw₂
    obtain ⟨s,hs,hns⟩:=hkernel (a₁,a₂) (fun i=>Prod.ext (ha₁ i) (ha₂ i))
    refine ⟨d5TripleMap A.mean (ppavTriplePair w₁ w₂),ppavIncidenceMean_triple_idem A _,s,hns,?_⟩
    rw [ppavIncidenceMean_rep2 A X Y Z (hcomm j) (hcomm k) (hcomm l) u hfix (ppavTriplePair w₁ w₂) (a₁,a₂) hw,hs]


private theorem ppavIncidenceNegative4_fixed_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=4)
    (u:M (-(d5RectBlockDegree n))) (hu:(ppavIncidenceNegative4 n p hd).mean u=u) (L:LL) (v:PV) :
    d5RectDeckScalar n L v*conj (u.val (v+ppavZCoord L.val))=conj (u.val v) := by
  have h:=((ppavIncidenceNegative4 n p hd).fixed_iff u).mp hu L
  rw [ppavIncidenceNegative4_T] at h
  have he:=congrArg (fun f:M (-(d5RectBlockDegree n))=>conj (f.val v)) h
  rwa [ppavRectNegativeScalarDeck_value,map_mul,Complex.conj_conj] at he

private theorem ppavIncidenceNegative2_fixed_value (n:Fin 6) (p:PV) (hd:d5RectDegree n=2)
    (u:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))
    (hu:(ppavIncidenceNegative2 n p hd).mean u=u) (L:LL) :
    d5RectPairDeckFun n L (fun v=>conj (u.1.val v)) (fun v=>conj (u.2.val v))=
      ((fun v=>conj (u.1.val v)),(fun v=>conj (u.2.val v))) := by
  have h:=((ppavIncidenceNegative2 n p hd).fixed_iff u).mp hu L
  rw [ppavIncidenceNegative2_T] at h
  unfold d5RectPairDeckFun
  by_cases hs:ppavLatticeS L (d5ProbeDir n)%2=0
  · simp only [hs,ite_true] at h ⊢
    apply Prod.ext <;> funext v
    · have he:=congrArg (fun f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))=>conj (f.1.val v)) h
      rwa [ppavRectNegativeScalarDeck_value,map_mul,Complex.conj_conj] at he
    · have he:=congrArg (fun f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))=>conj (f.2.val v)) h
      change conj (conj ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) * (ppavRectNegativeScalarDeck n p L u.2).val v)=_ at he
      rw [map_mul,Complex.conj_conj,ppavRectNegativeScalarDeck_value,map_mul,Complex.conj_conj] at he
      exact he
  · simp only [hs,ite_false] at h ⊢
    apply Prod.ext <;> funext v
    · have he:=congrArg (fun f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))=>conj (f.1.val v)) h
      change conj (conj ((-1:ℂ)^(ppavLatticeM L (d5ProbeDir n))) * (ppavRectNegativeScalarDeck n p L u.2).val v)=_ at he
      rw [map_mul,Complex.conj_conj,ppavRectNegativeScalarDeck_value,map_mul,Complex.conj_conj] at he
      exact he
    · have he:=congrArg (fun f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))=>conj (f.2.val v)) h
      rwa [ppavRectNegativeScalarDeck_value,map_mul,Complex.conj_conj] at he

private def ppavIncidenceTrace (d:Fin 3→ℤ) (j k l:Fin 3) (h:M d) : M (-d)→ₗ[ℂ]ℂ :=
  let L : M (-d) →ₗ[ℂ] M (0:Fin 3→ℤ) :=
    { toFun:=fun u=>ppavTraceProduct d u h
      map_add':=fun _ _=>Subtype.ext (funext fun v=>add_mul _ _ _)
      map_smul':=fun a u=>Subtype.ext (funext fun v=>by
        change (a*u.val v)*h.val v=a*(u.val v*h.val v)
        ring) }
  (ppavTraceMean j k l).comp L

private def ppavIncidencePairTrace (d:Fin 3→ℤ) (j k l:Fin 3) (h:M d×M d) :
    (M (-d)×M (-d))→ₗ[ℂ]ℂ :=
  (ppavIncidenceTrace d j k l h.1).comp (LinearMap.fst _ _ _)+
    (ppavIncidenceTrace d j k l h.2).comp (LinearMap.snd _ _ _)

private theorem ppavIncidenceDual4 (r n:Fin 6) (hd:d5RectDegree n=4)
    (u:M (-(d5RectBlockDegree n))) (hu:(ppavIncidenceNegative4 n (d5NodePointB r) hd).mean u=u)
    (hzero: (n=r∨n=d5NodeNext r)→
      ppavIncidenceTrace (d5RectBlockDegree n) (d5ProbeDir n) (d5ProbeDir n+1) (d5ProbeDir n+2)
        (ppavGBlock r n (d5RowStart n) (d5RowStart_label n)) u=0)
    (h:M (d5RectBlockDegree n)) (hh:∀ i,D _ (fun a=>d5BlockWeight n a (d5NodePointB r)) i h=0) :
    ppavIncidenceTrace (d5RectBlockDegree n) (d5ProbeDir n) (d5ProbeDir n+1) (d5ProbeDir n+2) h u=0 := by
  let d:=d5RectBlockDegree n
  let p:=d5NodePointB r
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  let A:=ppavIncidencePositive4 n p hd
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  let F:=ppavTraceEval d p j k l u
  let T:=fun L=>d5RectGermDeck n L p
  let x:=ppavRectLiftGerm d p h
  have he:=ppavTraceEval_average p F T
    (ppavTraceEval_deck4 n p j k l hjk hjl hkl u (ppavIncidenceNegative4_fixed_value n p hd u hu)) x
  change ppavRectTraceMoment d j k l u (ppavRectFiberSection d p (d5GaussianDeckMean (d5RectHalfScalar p) T x))=
    ppavRectTraceMoment d j k l u (ppavRectFiberSection d p x) at he
  rw [ppavIncidencePositive4_mean_value n p hd,ppavRectLiftGerm_value] at he
  have hclosed (i:Fin 3):D d (fun a=>d5BlockWeight n a p) i (A.mean h)=0:=by
    rw [←A.mean_comm _ (fun L f=>(ppavIncidencePositive4_comm n p hd L i f).symm),hh i,map_zero]
  have hline:=ppavIncidencePositive4_kernel r n hd (A.mean h) (ppavIncidenceMean_idem A h) hclosed
  change ppavRectTraceMoment d j k l u h=0
  rw [←he]
  by_cases hn:n=r∨n=d5NodeNext r
  · obtain ⟨a,ha⟩:=hline.2
    rw [ha,map_smul]
    change a • ppavIncidenceTrace d j k l (ppavGBlock r n (d5RowStart n) (d5RowStart_label n)) u=0
    rw [hzero hn,smul_zero]
  · rw [hline.1 hn,map_zero]

private theorem ppavIncidenceDual2 (r n:Fin 6) (hd:d5RectDegree n=2)
    (u:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))
    (hu:(ppavIncidenceNegative2 n (d5NodePointB r) hd).mean u=u)
    (hzero:(n=r∨n=d5NodeNext r)→
      ppavIncidencePairTrace (d5RectBlockDegree n) (d5ProbeDir n) (d5ProbeDir n+1) (d5ProbeDir n+2)
        (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
          ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)) u=0)
    (h:M (d5RectBlockDegree n)×M (d5RectBlockDegree n))
    (hh:∀ i,d5PairMap (D (d5RectBlockDegree n) (fun a=>d5BlockWeight n a (d5NodePointB r)) i) h=0) :
    ppavIncidencePairTrace (d5RectBlockDegree n) (d5ProbeDir n) (d5ProbeDir n+1) (d5ProbeDir n+2) h u=0 := by
  let d:=d5RectBlockDegree n
  let p:=d5NodePointB r
  let j:=d5ProbeDir n
  let k:=j+1
  let l:=j+2
  let A:=ppavIncidencePositive2 n p hd
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  let F:=ppavTraceEvalPair n p j k l u.1 u.2
  let T:=fun L=>d5RectPairDeck n L p
  let x:=ppavRectPairLift n p h
  have he:=ppavTraceEval_average p F T
    (ppavTraceEvalPair_deck n p j k l hjk hjl hkl u.1 u.2 (ppavIncidenceNegative2_fixed_value n p hd u hu)) x
  change ppavIncidencePairTrace d j k l (ppavRectFiberPairSection n p (d5GaussianDeckMean (d5RectHalfScalar p) T x)) u=
    ppavIncidencePairTrace d j k l (ppavRectFiberPairSection n p x) u at he
  rw [ppavIncidencePositive2_mean_value n p hd,ppavRectPairLift_value] at he
  have hclosed (i:Fin 3):d5PairMap (D d (fun a=>d5BlockWeight n a p) i) (A.mean h)=0:=by
    rw [←A.mean_comm _ (fun L f=>(ppavIncidencePositive2_comm n p hd L i f).symm),hh i,map_zero]
  have hline:=ppavIncidencePositive2_kernel r n hd (A.mean h) (ppavIncidenceMean_idem A h) hclosed
  change ppavIncidencePairTrace d j k l h u=0
  rw [←he]
  by_cases hn:n=r∨n=d5NodeNext r
  · obtain ⟨a,ha⟩:=hline.2
    rw [ha]
    change ppavRectTraceMoment d j k l u.1 (a • ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0))+
      ppavRectTraceMoment d j k l u.2 (a • ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))=0
    rw [map_smul,map_smul,←smul_add]
    change a • (ppavIncidencePairTrace d j k l
      (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)) u)=0
    rw [hzero hn,smul_zero]
  · rw [hline.1 hn]
    change ppavRectTraceMoment d j k l u.1 0+ppavRectTraceMoment d j k l u.2 0=0
    rw [map_zero,map_zero,add_zero]


private def ppavIncidenceNegative4_moment (r n:Fin 6) :
    M (-(d5RectBlockDegree n))→ₗ[ℂ]ℂ :=
  ppavIncidenceTrace (d5RectBlockDegree n) (d5ProbeDir n) (d5ProbeDir n+1) (d5ProbeDir n+2)
    (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))

private def ppavIncidenceNegative2_moment (r n:Fin 6) (hd:d5RectDegree n=2) :
    (M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))→ₗ[ℂ]ℂ :=
  ppavIncidencePairTrace (d5RectBlockDegree n) (d5ProbeDir n) (d5ProbeDir n+1) (d5ProbeDir n+2)
    (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))

private def ppavIncidenceTwoMoments {V:Type} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] ℂ) : (V × V × V) →ₗ[ℂ] (ℂ × ℂ) where
  toFun u:=(F u.1,F u.2.1)
  map_add' _ _:=Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _:=Prod.ext (map_smul _ _ _) (map_smul _ _ _)

private theorem ppavIncidenceNegative4_boundary (r n:Fin 6) (w:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))) :
    let d:=d5RectBlockDegree n
    let b:=fun a=>d5BlockWeight n a (d5NodePointB r)
    let j:=d5ProbeDir n
    ppavIncidenceTwoMoments (ppavIncidenceNegative4_moment r n) (ppavRectD1 (-d) (-b) j (j+1) (j+2) w)=0 := by
  intro d b j
  let k:=j+1;let l:=j+2
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  let F:=ppavIncidenceNegative4_moment r n
  have h (i:Fin 3) (f:M (-d)):F (D (-d) (-b) i f)=0 :=
    ppavTraceProduct_boundary_left d b j k l hjk hjl hkl i
      (ppavGBlock r n (d5RowStart n) (d5RowStart_label n))
      (ppavGBlock_closed r n (d5RowStart n) (d5RowStart_label n) i) f
  apply Prod.ext
  · change F (D (-d) (-b) j w.2.1-D (-d) (-b) k w.1)=0
    rw [map_sub,h,h,sub_self]
  · change F (D (-d) (-b) j w.2.2-D (-d) (-b) l w.1)=0
    rw [map_sub,h,h,sub_self]

private theorem ppavIncidenceNegative2_boundary (r n:Fin 6) (hd:d5RectDegree n=2)
    (w:(M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))×
      (M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))×
      (M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))) :
    let d:=d5RectBlockDegree n
    let b:=fun a=>d5BlockWeight n a (d5NodePointB r)
    let j:=d5ProbeDir n
    let X:=d5PairMap (D (-d) (-b) j)
    let Y:=d5PairMap (D (-d) (-b) (j+1))
    let Z:=d5PairMap (D (-d) (-b) (j+2))
    ppavIncidenceTwoMoments (ppavIncidenceNegative2_moment r n hd) (d5OpKoszul1 X Y Z w)=0 := by
  intro d b j X Y Z
  let k:=j+1;let l:=j+2
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  let F:=ppavIncidenceNegative2_moment r n hd
  have h (i:Fin 3) (f:M (-d)×M (-d)):F (d5PairMap (D (-d) (-b) i) f)=0 := by
    change ppavTraceMean j k l (ppavTraceProduct d (D (-d) (-b) i f.1)
      (ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0)))+
      ppavTraceMean j k l (ppavTraceProduct d (D (-d) (-b) i f.2)
      (ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1)))=0
    rw [ppavTraceProduct_boundary_left d b j k l hjk hjl hkl i _ (ppavGBlock_closed r n _ (d5RowPairIndex_label n hd 0) i),
      ppavTraceProduct_boundary_left d b j k l hjk hjl hkl i _ (ppavGBlock_closed r n _ (d5RowPairIndex_label n hd 1) i),add_zero]
  apply Prod.ext
  · change F (X w.2.1-Y w.1)=0
    rw [map_sub,h,h,sub_self]
  · change F (X w.2.2-Z w.1)=0
    rw [map_sub,h,h,sub_self]

/-- The two moments give an injective map out of the actual negative
degree-two cohomology. For a nonincident block all such cochains are
exact, with a deck-invariant primitive. -/
private theorem ppavIncidenceNegative4_exact (r n:Fin 6) (hd:d5RectDegree n=4) :
    let d:=d5RectBlockDegree n
    let p:=d5NodePointB r
    let A:=ppavIncidenceNegative4 n p hd
    let b:=fun a=>d5BlockWeight n a p
    let j:=d5ProbeDir n
    let k:=j+1
    let l:=j+2
    ∀ u,ppavRectD2 (-d) (-b) j k l u=0→d5TripleMap A.mean u=u→
      (¬(n=r∨n=d5NodeNext r)∨ppavIncidenceTwoMoments (ppavIncidenceNegative4_moment r n) u=0)→
      ∃ w,d5TripleMap A.mean w=w ∧ ppavRectD1 (-d) (-b) j k l w=u := by
  intro d p A b j k l u hu hfix hz
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  have hk:(-d) k=0:=by simp [d,d5RectBlockDegree_flat n k (Ne.symm hjk)]
  have hl:(-d) l=0:=by simp [d,d5RectBlockDegree_flat n l (Ne.symm hjl)]
  have hneg:(-d) j<0:=by change -(d5RectBlockDegree n (d5ProbeDir n))<0;rw [d5RectBlockDegree_active];exact neg_neg_of_pos (d5RectDegree_pos n)
  have h₁:A.mean u.1=u.1:=congrArg Prod.fst hfix
  have h₂:A.mean u.2.1=u.2.1:=congrArg (fun x:M (-d)×M (-d)×M (-d)=>x.2.1) hfix
  have hzero₁ (hn:n=r∨n=d5NodeNext r):ppavIncidenceNegative4_moment r n u.1=0:=by
    rcases hz with h|h
    · exact (h hn).elim
    · exact congrArg Prod.fst h
  have hzero₂ (hn:n=r∨n=d5NodeNext r):ppavIncidenceNegative4_moment r n u.2.1=0:=by
    rcases hz with h|h
    · exact (h hn).elim
    · exact congrArg Prod.snd h
  obtain ⟨w,hw⟩:=ppavRectNegativeH2_exact_of_dual (-d) (-b) j k l hjk hjl hkl hneg hk hl u hu
    (fun H hH=>by
      let h:=ppavRectNegNeg d H
      have hh:=ppavRectNegNeg_closed d b H hH
      constructor
      · change ppavTraceMean j k l (ppavTraceProduct (-d) H u.1)=0
        rw [ppavRectNegNeg_product]
        exact ppavIncidenceDual4 r n hd u.1 h₁ hzero₁ h hh
      · change ppavTraceMean j k l (ppavTraceProduct (-d) H u.2.1)=0
        rw [ppavRectNegNeg_product]
        exact ppavIncidenceDual4 r n hd u.2.1 h₂ hzero₂ h hh)
  have hcomm (i:Fin 3) (L:LL) (f:M (-d)):A.T L (D (-d) (-b) i f)=D (-d) (-b) i (A.T L f):=
    (ppavIncidenceNegative4_comm n p hd (-b) L i f).symm
  exact ⟨d5TripleMap A.mean w,ppavIncidenceMean_triple_idem A w,
    ppavIncidenceMean_exact2 A (D (-d) (-b) j) (D (-d) (-b) k) (D (-d) (-b) l)
      (hcomm j) (hcomm k) (hcomm l) u hfix w hw⟩

private theorem ppavIncidenceNegative2_exact (r n:Fin 6) (hd:d5RectDegree n=2) :
    let d:=d5RectBlockDegree n
    let p:=d5NodePointB r
    let A:=ppavIncidenceNegative2 n p hd
    let b:=fun a=>d5BlockWeight n a p
    let j:=d5ProbeDir n
    let k:=j+1
    let l:=j+2
    let X:=d5PairMap (D (-d) (-b) j)
    let Y:=d5PairMap (D (-d) (-b) k)
    let Z:=d5PairMap (D (-d) (-b) l)
    ∀ u,d5OpKoszul2 X Y Z u=0→d5TripleMap A.mean u=u→
      (¬(n=r∨n=d5NodeNext r)∨ppavIncidenceTwoMoments (ppavIncidenceNegative2_moment r n hd) u=0)→
      ∃ w,d5TripleMap A.mean w=w ∧ d5OpKoszul1 X Y Z w=u := by
  intro d p A b j k l X Y Z u hu hfix hz
  have hjk:j≠k:=(by decide : ∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide : ∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide : ∀ a:Fin 3,a+1≠a+2) j
  have hk:(-d) k=0:=by simp [d,d5RectBlockDegree_flat n k (Ne.symm hjk)]
  have hl:(-d) l=0:=by simp [d,d5RectBlockDegree_flat n l (Ne.symm hjl)]
  have hneg:(-d) j<0:=by change -(d5RectBlockDegree n (d5ProbeDir n))<0;rw [d5RectBlockDegree_active];exact neg_neg_of_pos (d5RectDegree_pos n)
  have h₁:A.mean u.1=u.1:=congrArg Prod.fst hfix
  have h₂:A.mean u.2.1=u.2.1:=congrArg (fun x:(M (-d)×M (-d))×(M (-d)×M (-d))×(M (-d)×M (-d))=>x.2.1) hfix
  have hzero₁ (hn:n=r∨n=d5NodeNext r):ppavIncidenceNegative2_moment r n hd u.1=0:=by
    rcases hz with h|h
    · exact (h hn).elim
    · exact congrArg Prod.fst h
  have hzero₂ (hn:n=r∨n=d5NodeNext r):ppavIncidenceNegative2_moment r n hd u.2.1=0:=by
    rcases hz with h|h
    · exact (h hn).elim
    · exact congrArg Prod.snd h
  have hleft (v:M (-d)×M (-d)) (hv:A.mean v=v)
      (hzero:(n=r∨n=d5NodeNext r)→ppavIncidenceNegative2_moment r n hd v=0)
      (H:M (-(-d))) (hH:∀ i,D (-(-d)) (-(-b)) i H=0) :
      ppavRectTraceMoment (-d) j k l H v.1=0 ∧ ppavRectTraceMoment (-d) j k l H v.2=0 := by
    let h:=ppavRectNegNeg d H
    have hh:=ppavRectNegNeg_closed d b H hH
    have hz₁:=ppavIncidenceDual2 r n hd v hv hzero (h,0) (fun i=>Prod.ext (hh i) (map_zero _))
    have hz₂:=ppavIncidenceDual2 r n hd v hv hzero (0,h) (fun i=>Prod.ext (map_zero _) (hh i))
    change ppavRectTraceMoment d j k l v.1 h+ppavRectTraceMoment d j k l v.2 0=0 at hz₁
    change ppavRectTraceMoment d j k l v.1 0+ppavRectTraceMoment d j k l v.2 h=0 at hz₂
    rw [map_zero,add_zero] at hz₁
    rw [map_zero,zero_add] at hz₂
    constructor
    · change ppavTraceMean j k l (ppavTraceProduct (-d) H v.1)=0
      rw [ppavRectNegNeg_product]
      exact hz₁
    · change ppavTraceMean j k l (ppavTraceProduct (-d) H v.2)=0
      rw [ppavRectNegNeg_product]
      exact hz₂
  have hu₁:ppavRectD2 (-d) (-b) j k l (ppavPairTripleFst u)=0:=congrArg Prod.fst hu
  have hu₂:ppavRectD2 (-d) (-b) j k l (ppavPairTripleSnd u)=0:=congrArg Prod.snd hu
  obtain ⟨w₁,hw₁⟩:=ppavRectNegativeH2_exact_of_dual (-d) (-b) j k l hjk hjl hkl hneg hk hl _ hu₁
    (fun H hH=>⟨(hleft u.1 h₁ hzero₁ H hH).1,(hleft u.2.1 h₂ hzero₂ H hH).1⟩)
  obtain ⟨w₂,hw₂⟩:=ppavRectNegativeH2_exact_of_dual (-d) (-b) j k l hjk hjl hkl hneg hk hl _ hu₂
    (fun H hH=>⟨(hleft u.1 h₁ hzero₁ H hH).2,(hleft u.2.1 h₂ hzero₂ H hH).2⟩)
  have hw:d5OpKoszul1 X Y Z (ppavTriplePair w₁ w₂)=u:=ppavPairTriple_ext hw₁ hw₂
  have hcomm (i:Fin 3) (L:LL) (f:M (-d)×M (-d)):
      A.T L (d5PairMap (D (-d) (-b) i) f)=d5PairMap (D (-d) (-b) i) (A.T L f):=
    (ppavIncidenceNegative2_comm n p hd (-b) L i f).symm
  exact ⟨d5TripleMap A.mean (ppavTriplePair w₁ w₂),ppavIncidenceMean_triple_idem A _,
    ppavIncidenceMean_exact2 A X Y Z (hcomm j) (hcomm k) (hcomm l) u hfix _ hw⟩

end ActualFiberDeck

end
end TruthMines.Results.WeakSemiregularityObstruction
