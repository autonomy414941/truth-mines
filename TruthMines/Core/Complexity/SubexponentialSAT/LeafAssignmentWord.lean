module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafFlags
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionRadixFramed
public import TruthMines.Core.Complexity.SubexponentialSAT.PrefixCopy

/-! Binary words of exactly the actual group cardinality enumerate
all and only the assignments to that group's variables. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary GroupLabel
open scoped Classical BigOperators

def wordAssignment {σ : Type} {m : ℕ} (e : σ≃Fin m) (xs : List ℕ) (v : σ) : Bool :=
  decide (xs[(e v).val]?.getD 0=1)

def assignmentWord {σ : Type} {m : ℕ} (e : σ≃Fin m) (x : σ→Bool) : List ℕ :=
  List.ofFn (fun i => (x (e.symm i)).toNat)

theorem wordAssignment_assignmentWord {σ : Type} {m : ℕ} (e : σ≃Fin m) (x : σ→Bool) :
    wordAssignment e (assignmentWord e x)=x := by
  funext v
  have hlt : (e v).val<(assignmentWord e x).length := by simp [assignmentWord]
  rw [wordAssignment,List.getElem?_eq_getElem hlt,Option.getD_some]
  simp only [assignmentWord,List.getElem_ofFn]
  have he : (⟨(e v).val,by exact (e v).isLt⟩ : Fin m)=e v := rfl
  rw [he,Equiv.symm_apply_apply]
  cases x v <;> decide

theorem assignmentWord_length {σ : Type} {m : ℕ} (e : σ≃Fin m) (x : σ→Bool) :
    (assignmentWord e x).length=m := by simp [assignmentWord]

theorem assignmentWord_valid {σ : Type} {m : ℕ} (e : σ≃Fin m) (x : σ→Bool) :
    radixValid 2 (assignmentWord e x) := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  cases x (e.symm i) <;> decide

theorem assignmentWord_of_valid {σ : Type} {m : ℕ} (e : σ≃Fin m) (xs : List ℕ)
    (hL : xs.length=m) (hV : radixValid 2 xs) :
    assignmentWord e (wordAssignment e xs)=xs := by
  apply List.ext_getElem
  · simp [assignmentWord,hL]
  · intro i hi hix
    simp only [assignmentWord,List.getElem_ofFn,wordAssignment,Equiv.apply_symm_apply]
    rw [List.getElem?_eq_getElem hix,Option.getD_some]
    have h := hV _ (List.getElem_mem hix)
    by_cases he : xs[i]=1
    · simp [he]
    · have hz : xs[i]=0 := by omega
      simp [hz]

theorem assignmentWords_eq {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} (e : σ≃Fin m) :
    (univ.image (assignmentWord e) : Finset (List ℕ))=validRadixWords 2 m m := by
  ext xs
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_validRadixWords.mpr ⟨assignmentWord_valid e x,assignmentWord_length e x,
      (radixWeight_le_length _).trans_eq (assignmentWord_length e x)⟩
  · intro h
    obtain ⟨hv,hl,_⟩ := mem_validRadixWords.mp h
    exact mem_image.mpr ⟨wordAssignment e xs,mem_univ _,assignmentWord_of_valid e xs hl hv⟩

theorem sum_assignmentWords {σ V : Type} [Fintype σ] [DecidableEq σ] [AddCommMonoid V] {m : ℕ} (e : σ≃Fin m)
    (f : (σ→Bool)→V) :
    (∑ xs∈validRadixWords 2 m m,f (wordAssignment e xs))=∑ x,f x := by
  rw [←assignmentWords_eq e,sum_image]
  · simp only [wordAssignment_assignmentWord]
  · intro a _ b _ h
    have he := congrArg (wordAssignment e) h
    simpa [wordAssignment_assignmentWord] using he

def groupSize {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) (a : Fin g) : ℕ :=
  bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode C.hd C.vs) (Q*d) (addressedGroup t a)

noncomputable def groupWordEquiv {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) (a : Fin g) :
    GroupVariables (fun v => C.vs v t) a ≃ Fin (groupSize C t a) :=
  groupRankEquiv C.hd C.hg C.vs t a

theorem groupSize_le {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) (a : Fin g) :
    groupSize C t a≤d := groupCount_le C.hd C.hg C.vs t a

def wordSuffix {d : ℕ} (ys : List ℕ) (v : Fin d) : Bool :=
  decide (ys[v.val]?.getD 0=1)

theorem paddedGroupBit_of_prefix {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) (a : Fin g)
    (xs ys : List ℕ) (hx : xs.length=groupSize C t a) (hY : ys.length=d)
    (hv : ∀ z∈ys,z≤1) (hpre : ∀ j<xs.length,ys[j]?.getD 0=xs[j]?.getD 0) :
    ArraySpec (paddedGroupBit C.hd C.hg C.vs t a
      (wordAssignment (groupWordEquiv C t a) xs) (wordSuffix ys)) ys := by
  refine ⟨hY,?_⟩
  intro i
  have hi : i.val<ys.length := by rw [hY]; exact i.isLt
  have hb := hv _ (List.getElem_mem hi)
  have hval : (decide (ys[i.val]?.getD 0=1)).toNat=ys[i.val]?.getD 0 := by
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    by_cases he : ys[i.val]=1
    · simp [he]
    · have hz : ys[i.val]=0 := by omega
      simp [hz]
  unfold paddedGroupBit
  split
  · rename_i hh
    have hh' : i.val<xs.length := by rw [hx]; exact hh
    rw [wordAssignment]
    change ys[i.val]?.getD 0=(decide (xs[(groupWordEquiv C t a ((groupRankEquiv C.hd C.hg C.vs t a).symm ⟨i.val,hh⟩)).val]?.getD 0=1)).toNat
    have he : groupWordEquiv C t a ((groupRankEquiv C.hd C.hg C.vs t a).symm ⟨i.val,hh⟩)=⟨i.val,hh⟩ :=
      Equiv.apply_symm_apply _ _
    rw [he,←hpre i.val hh']
    exact hval.symm
  · exact hval.symm

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
