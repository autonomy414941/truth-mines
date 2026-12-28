module

public import TruthMines.Core.Complexity.SubexponentialSAT.LabelRankEquiv

/-! Bridge the physical rectangular addresses and their scan ranks to
the original incidence layout. Every occupied address is a genuine
literal, and the scan gives a deterministic injective placement. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification
open scoped BigOperators Classical

def rectVariable {d k : ℕ} (hd : 0 < d) (i : Fin ((clauseBase (2*d))^k*(2*d))) : Fin d := by
  have hm : 0 < 2*d := by omega
  exact ⟨(i.val%(2*d))/2,by
    have h := Nat.mod_lt i.val hm
    omega⟩

def rectFactor {d k : ℕ} (_hd : 0 < d) (i : Fin ((clauseBase (2*d))^k*(2*d))) :
    Fin ((clauseBase (2*d))^k) :=
  ⟨i.val/(2*d),Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)⟩

def rectActive {d k : ℕ} (G : ClauseFamily (Fin d×Bool))
    (i : Fin ((clauseBase (2*d))^k*(2*d))) : Bool := decide (slotBit k (indexedFamily G) i.val=1)

theorem rectActive_equiv {d k : ℕ} (G : ClauseFamily (Fin d×Bool))
    (i : Fin ((clauseBase (2*d))^k*(2*d))) :
    rectActive (k:=k) G i=true ↔ slotBit k (indexedFamily G) i.val=1 := by simp [rectActive]

theorem rectVariable_incidence {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (i : LiteralIndex G) :
    rectVariable hd (incidenceSlot (k:=k) hd G hw i).val=(familyIncidences G).variableOf i := by
  apply Fin.ext
  have hm : 0 < 2*d := by omega
  let c := factorCode G hw i.1
  let l := signedIndex d i.2.1
  change ((c.val*(2*d)+l.val)%(2*d))/2=i.2.1.1.val
  rw [Nat.add_comm,Nat.mul_comm c.val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt]
  change (2*i.2.1.1.val+i.2.1.2.toNat)/2=i.2.1.1.val
  have hb : i.2.1.2.toNat < 2 := by cases i.2.1.2 <;> decide
  omega

theorem rectFactor_incidence {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (i : LiteralIndex G) :
    rectFactor hd (incidenceSlot (k:=k) hd G hw i).val=factorCode G hw i.1 := by
  apply Fin.ext
  have hm : 0 < 2*d := by omega
  let c := factorCode G hw i.1
  let l := signedIndex d i.2.1
  change (c.val*(2*d)+l.val)/(2*d)=c.val
  rw [Nat.add_comm,Nat.mul_comm c.val,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt l.isLt,zero_add]

def rectLabel {d k Q g : ℕ} (hd : 0 < d) (hg : 0 < g)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (i : Fin ((clauseBase (2*d))^k*(2*d))) : Fin ((g*g)^Q) :=
  labelPack hg (fun t => (vs (rectVariable hd i) t,es (rectFactor hd i) t))

theorem rectLabel_incidence {d k Q g : ℕ} (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g) (i : LiteralIndex G) :
    rectLabel hd hg vs es (incidenceSlot (k:=k) hd G hw i).val=
      labelPack hg (fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t)) := by
  unfold rectLabel
  rw [rectVariable_incidence hd G hw i,rectFactor_incidence hd G hw i]

noncomputable def rectActiveEquiv {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) :
    LiteralIndex G≃{i : Fin ((clauseBase (2*d))^k*(2*d)) // rectActive (k:=k) G i=true} :=
  (incidenceSlotEquiv hd G hw).trans
    (Equiv.subtypeEquivRight (fun i => (rectActive_equiv (k:=k) G i).symm))

theorem rectActiveEquiv_val {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (i : LiteralIndex G) :
    (rectActiveEquiv (k:=k) hd G hw i).val=(incidenceSlot (k:=k) hd G hw i).val := rfl

noncomputable def scanIncidenceLayout {d k Q g B : ℕ} (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a, bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤B) :
    IncidenceLayout (familyIncidences G).variableOf (familyIncidences G).clauseOf Q B (Fin g) := by
  let e := rectActiveEquiv (k:=k) hd G hw
  let code := rectLabel hd hg vs es
  let active := rectActive (k:=k) G
  let rank (i : LiteralIndex G) : Fin B :=
    ⟨bucketPrefix active code (e i).val.val (code (e i).val),
      (bucketRank_lt active code (e i).val (e i).prop).trans_le (hCounts _)⟩
  refine ⟨vs,fun c => es (factorCode G hw c),rank,?_⟩
  intro i j h
  have he := congrArg (fun a => (a.1.val,labelPack hg a.2)) h
  have hi := rectLabel_incidence hd hg G hw vs es i
  have hj := rectLabel_incidence hd hg G hw vs es j
  change code (e i).val=_ at hi
  change code (e j).val=_ at hj
  change (bucketPrefix active code (e i).val.val (code (e i).val),
      labelPack hg (fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t)))=
    (bucketPrefix active code (e j).val.val (code (e j).val),
      labelPack hg (fun t => (vs ((familyIncidences G).variableOf j) t,es (factorCode G hw j.1) t))) at he
  rw [← hi,← hj] at he
  exact e.injective (bucketRank_injective active code he)

theorem rectBucket_card {d k Q g : ℕ} (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g) (a : Fin ((g*g)^Q)) :
    bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a =
    (univ.filter fun i : LiteralIndex G =>
      labelPack hg (fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t))=a).card := by
  classical
  let e := rectActiveEquiv (k:=k) hd G hw
  let code := rectLabel hd hg vs es
  let active := rectActive (k:=k) G
  rw [← bucketFiber_card active code a,← Fintype.card_subtype]
  let e' : BucketFiber active code a ≃ {i : LiteralIndex G //
      labelPack hg (fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t))=a} :=
    { toFun := fun s =>
        ⟨e.symm ⟨s.val,s.prop.1⟩,by
          have hi := rectLabel_incidence hd hg G hw vs es (e.symm ⟨s.val,s.prop.1⟩)
          change code (e (e.symm ⟨s.val,s.prop.1⟩)).val=_ at hi
          rw [Equiv.apply_symm_apply] at hi
          exact hi.symm.trans s.prop.2⟩
      invFun := fun i =>
        ⟨(e i.val).val,⟨(e i.val).prop,by
          have hi := rectLabel_incidence hd hg G hw vs es i.val
          change code (e i.val).val=_ at hi
          exact hi.trans i.prop⟩⟩
      left_inv := fun s => by apply Subtype.ext; change (e (e.symm ⟨s.val,s.prop.1⟩)).val=s.val; simp
      right_inv := fun i => by apply Subtype.ext; change e.symm (e i.val)=i.val; simp }
  exact Fintype.card_congr e'

theorem labelPack_surjective {g Q : ℕ} (hg : 0 < g) :
    Function.Surjective (labelPack (Q:=Q) hg) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨labelPack_injective hg,by simp [ArrayLabel]⟩).2

/-- The balancing theorem's fiber estimates give the exact integer
scan-count estimates, with no floating-point test. -/
theorem rectBucket_balanced {d k Q g : ℕ} (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hb : ∀ a : ArrayLabel (Fin Q) (Fin g),bucketSize
      (fun i : LiteralIndex G => fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t)) a≤
        2*(Fintype.card (LiteralIndex G) : ℝ)/Fintype.card (ArrayLabel (Fin Q) (Fin g))) :
    ∀ a, bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a *
      ((g*g)^Q) ≤ 2*Fintype.card (LiteralIndex G) := by
  intro a
  obtain ⟨b,hb'⟩ := labelPack_surjective hg a
  subst a
  rw [rectBucket_card hd hg G hw vs es]
  have hh := hb b
  rw [bucketSize_eq_card] at hh
  have hCard : Fintype.card (ArrayLabel (Fin Q) (Fin g))=(g*g)^Q := by simp [ArrayLabel]
  rw [hCard] at hh
  have hp : (0 : ℝ)<((g*g)^Q : ℕ) := by exact_mod_cast (by positivity : 0 < (g*g)^Q)
  have hi := (le_div_iff₀ hp).mp hh
  have hset : (univ.filter fun i : LiteralIndex G =>
        labelPack hg (fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t))=labelPack hg b)=
      (univ.filter fun i : LiteralIndex G => (fun t => (vs ((familyIncidences G).variableOf i) t,es (factorCode G hw i.1) t))=b) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact (labelPack_injective hg).eq_iff
  rw [hset]
  exact_mod_cast hi

end TruthMines.Core.Complexity.SubexponentialSAT
