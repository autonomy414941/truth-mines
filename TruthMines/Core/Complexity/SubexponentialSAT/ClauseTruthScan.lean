module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScanIncidenceLayout

/-! Truth evaluation by a single scan of the actual rectangular
incidences and a per-clause marker. Inactive addresses never set a
marker, including the code of an empty clause. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification

def rectSign {d k : ℕ} (i : Fin ((clauseBase (2*d))^k*(2*d))) : Bool :=
  decide (i.val%(2*d)%2=1)

theorem rectSign_bool_incidence {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (i : LiteralIndex G) :
    rectSign (incidenceSlot (k:=k) hd G hw i).val=(familyIncidences G).positive i := by
  have hm : 0 < 2*d := by omega
  let c := factorCode G hw i.1
  let l := signedIndex d i.2.1
  unfold rectSign
  change decide ((c.val*(2*d)+l.val)%(2*d)%2=1)=i.2.1.2
  rw [Nat.add_comm,Nat.mul_comm c.val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt]
  change decide ((2*i.2.1.1.val+i.2.1.2.toNat)%2=1)=i.2.1.2
  generalize hb : i.2.1.2=b
  cases b <;> simp

def slotTruth {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (x : Fin d→Bool) (i : Fin ((clauseBase (2*d))^k*(2*d))) : Bool :=
  rectActive (k:=k) G i && (x (rectVariable hd i)==rectSign i)

def truthPrefix {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool)
    (j : ℕ) (c : Fin ((clauseBase (2*d))^k)) : Prop :=
  ∃ i : Fin ((clauseBase (2*d))^k*(2*d)),i.val < j ∧ rectFactor hd i=c ∧ slotTruth hd G x i=true

instance {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool)
    (j : ℕ) (c : Fin ((clauseBase (2*d))^k)) : Decidable (truthPrefix hd G x j c) := by
  unfold truthPrefix
  infer_instance

theorem truthPrefix_zero {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool)
    (c : Fin ((clauseBase (2*d))^k)) : ¬truthPrefix hd G x 0 c := by
  rintro ⟨i,hi,_,_⟩
  omega

theorem truthPrefix_succ {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool)) (x : Fin d→Bool)
    (j : ℕ) (hj : j < (clauseBase (2*d))^k*(2*d)) (c : Fin ((clauseBase (2*d))^k)) :
    truthPrefix hd G x (j+1) c ↔ truthPrefix hd G x j c ∨
      (rectFactor hd ⟨j,hj⟩=c ∧ slotTruth hd G x ⟨j,hj⟩=true) := by
  constructor
  · rintro ⟨i,hi,hc,ht⟩
    by_cases he : i.val=j
    · right
      have h' : i=⟨j,hj⟩ := Fin.ext he
      subst i
      exact ⟨hc,ht⟩
    · exact Or.inl ⟨i,by omega,hc,ht⟩
  · rintro (⟨i,hi,hc,ht⟩|⟨hc,ht⟩)
    · exact ⟨i,by omega,hc,ht⟩
    · exact ⟨⟨j,hj⟩,by simp,hc,ht⟩

theorem truthPrefix_full_iff {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (x : Fin d→Bool) (c : ClauseIndex G) :
    truthPrefix hd G x ((clauseBase (2*d))^k*(2*d)) (factorCode G hw c) ↔
      ∃ l∈c.val,l∈trueLiterals x := by
  constructor
  · rintro ⟨i,_,hc,ht⟩
    have hpair : rectActive (k:=k) G i=true ∧ x (rectVariable hd i)=rectSign i := by simpa [slotTruth] using ht
    have hactive := hpair.1
    let s : ActiveSlot k (indexedFamily G) := ⟨i,(rectActive_equiv G i).1 hactive⟩
    let e := incidenceSlotEquiv (k:=k) hd G hw
    let j := e.symm s
    have hJ : (incidenceSlot (k:=k) hd G hw j).val=i := congrArg Subtype.val (e.apply_symm_apply s)
    have hcf := rectFactor_incidence hd G hw j
    rw [hJ,hc] at hcf
    have hje := (factorCode G hw).injective hcf.symm
    have hVar := rectVariable_incidence hd G hw j
    have hSign := rectSign_bool_incidence hd G hw j
    rw [hJ] at hVar hSign
    have hTruth := hpair.2
    have hbit : x ((familyIncidences G).variableOf j)=(familyIncidences G).positive j := by
      simpa [hVar,hSign] using hTruth
    rcases j with ⟨u,l⟩
    change u=c at hje
    subst u
    exact ⟨l.val,l.prop,mem_filter.mpr ⟨mem_univ _,hbit⟩⟩
  · rintro ⟨l,hl,ht⟩
    let j : LiteralIndex G := ⟨c,⟨l,hl⟩⟩
    let i := incidenceSlot (k:=k) hd G hw j
    refine ⟨i.val,i.val.isLt,rectFactor_incidence hd G hw j,?_⟩
    have hactive := (rectActive_equiv (k:=k) G i.val).2 i.prop
    have hbit := (mem_filter.mp ht).2
    simp only [slotTruth,hactive,Bool.true_and,beq_iff_eq]
    change x (rectVariable hd (incidenceSlot (k:=k) hd G hw j).val)=rectSign (incidenceSlot (k:=k) hd G hw j).val
    rw [rectVariable_incidence hd G hw j,rectSign_bool_incidence hd G hw j]
    exact hbit

theorem covers_iff_truthMarkers {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) (x : Fin d→Bool) :
    Covers G (trueLiterals x) ↔ ∀ c : Fin ((clauseBase (2*d))^k), c.val∈familyCodes k (indexedFamily G) →
      truthPrefix hd G x ((clauseBase (2*d))^k*(2*d)) c := by
  constructor
  · intro h c hc
    obtain ⟨C,hC,hcod⟩ := mem_image.mp hc
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
    let e : ClauseIndex G := ⟨D,hD⟩
    have he : factorCode G hw e=c := Fin.ext hcod
    rw [← he,truthPrefix_full_iff hd G hw x e]
    exact h D hD
  · intro h c hc
    let e : ClauseIndex G := ⟨c,hc⟩
    apply (truthPrefix_full_iff hd G hw x e).mp
    apply h
    exact mem_image.mpr ⟨c.map (signedIndex d).toEmbedding,mem_image.mpr ⟨c,hc,rfl⟩,rfl⟩

end TruthMines.Core.Complexity.SubexponentialSAT
