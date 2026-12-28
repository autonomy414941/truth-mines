module

public import TruthMines.Core.Complexity.SubexponentialSAT.NativeRecords
public import TruthMines.Core.Complexity.SubexponentialSAT.NativeCNF
public import TruthMines.Core.Complexity.SubexponentialSAT.FamilyBits

/-! A polynomial-size rectangular incidence-address space. Only slots
whose clause bit is set and whose literal is actually present are
active. These slots are exactly the incidences of the true family,
not dummy incidences counted by the analytic rate bound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped Classical
open Finset Sparsification

def indexedFamily {d : ℕ} (G : ClauseFamily (Fin d×Bool)) : ClauseFamily (Fin (2*d)) :=
  G.image fun c => c.map (signedIndex d).toEmbedding

theorem indexedFamily_width {d k : ℕ} {G : ClauseFamily (Fin d×Bool)}
    (h : ∀ c∈G,c.card ≤ k) : ∀ c∈indexedFamily G,c.card ≤ k := by
  intro c hc
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hc
  simpa using h D hD

def unindexedFamily {d : ℕ} (F : ClauseFamily (Fin (2*d))) : ClauseFamily (Fin d×Bool) :=
  F.image fun c => c.map (signedIndex d).symm.toEmbedding

@[simp] theorem indexed_unindexed {d : ℕ} (F : ClauseFamily (Fin (2*d))) :
    indexedFamily (unindexedFamily F)=F := by
  unfold indexedFamily unindexedFamily
  rw [image_image]
  have h (c : Finset (Fin (2*d))) : (c.map (signedIndex d).symm.toEmbedding).map (signedIndex d).toEmbedding=c := by
    ext x
    simp
  change image (fun c : Finset (Fin (2*d)) => (c.map (signedIndex d).symm.toEmbedding).map (signedIndex d).toEmbedding) F=F
  rw [show (fun c : Finset (Fin (2*d)) => (c.map (signedIndex d).symm.toEmbedding).map (signedIndex d).toEmbedding)=id from funext h,image_id]

@[simp] theorem unindexed_indexed {d : ℕ} (G : ClauseFamily (Fin d×Bool)) :
    unindexedFamily (indexedFamily G)=G := by
  unfold indexedFamily unindexedFamily
  rw [image_image]
  have h (c : Finset (Fin d×Bool)) : (c.map (signedIndex d).toEmbedding).map (signedIndex d).symm.toEmbedding=c := by
    ext x
    simp
  change image (fun c : Finset (Fin d×Bool) => (c.map (signedIndex d).toEmbedding).map (signedIndex d).symm.toEmbedding) G=G
  rw [show (fun c : Finset (Fin d×Bool) => (c.map (signedIndex d).toEmbedding).map (signedIndex d).symm.toEmbedding)=id from funext h,image_id]

def slotBit {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (i : ℕ) : ℕ :=
  if i/m∈familyCodes k F ∧ i%m+1∈positionalDigits (clauseBase m) k (i/m) then 1 else 0

abbrev ActiveSlot {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) :=
  {i : Fin ((clauseBase m)^k*m) // slotBit k F i.val=1}

noncomputable def factorCode {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card ≤ k) :
    ClauseIndex G ↪ Fin ((clauseBase (2*d))^k) where
  toFun c := ⟨clauseCode k (c.1.map (signedIndex d).toEmbedding),clauseCode_bound (by simpa using hw c.1 c.2)⟩
  inj' := by
    intro c e h
    apply Subtype.ext
    have he := clauseCode_injective_on (show (c.1.map (signedIndex d).toEmbedding).card ≤ k by simpa using hw c.1 c.2)
      (show (e.1.map (signedIndex d).toEmbedding).card ≤ k by simpa using hw e.1 e.2)
      (congrArg Fin.val h)
    exact Finset.map_injective _ he

noncomputable def incidenceSlot {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card ≤ k) (i : LiteralIndex G) : ActiveSlot k (indexedFamily G) := by
  let c := factorCode G hw i.1
  let l := signedIndex d i.2.1
  have hm : 0 < 2*d := by omega
  have hlt : c.val*(2*d)+l.val < (clauseBase (2*d))^k*(2*d) := by
    have hh := Nat.mul_le_mul_right (2*d) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.succ_mul] at hh
    have := l.isLt
    omega
  have hdiv : (c.val*(2*d)+l.val)/(2*d)=c.val := by
    rw [Nat.add_comm,Nat.mul_comm c.val,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt l.isLt,zero_add]
  have hmod : (c.val*(2*d)+l.val)%(2*d)=l.val := by
    rw [Nat.add_comm,Nat.mul_comm c.val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt]
  refine ⟨⟨c.val*(2*d)+l.val,hlt⟩,?_⟩
  simp only [slotBit,hdiv,hmod,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · exact mem_image.mpr ⟨i.1.1.map (signedIndex d).toEmbedding,mem_image.mpr ⟨i.1.1,i.1.2,rfl⟩,rfl⟩
  · change l.val+1∈positionalDigits (clauseBase (2*d)) k (clauseCode k (i.1.1.map (signedIndex d).toEmbedding))
    have he : l∈i.1.1.map (signedIndex d).toEmbedding := mem_map.mpr ⟨i.2.1,i.2.2,rfl⟩
    have hwidth : (i.1.1.map (signedIndex d).toEmbedding).card ≤ k := by simpa using hw i.1.1 i.1.2
    rw [← decodeClause_clauseCode hwidth] at he
    exact (mem_filter.mp he).2

theorem incidenceSlot_injective {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card ≤ k) : Function.Injective (incidenceSlot (k := k) hd G hw) := by
  intro i j h
  have hm : 0 < 2*d := by omega
  have hh := congrArg (fun s : ActiveSlot k (indexedFamily G) => s.val.val) h
  change (factorCode G hw i.1).val*(2*d)+(signedIndex d i.2.1).val=
    (factorCode G hw j.1).val*(2*d)+(signedIndex d j.2.1).val at hh
  have hc (z : LiteralIndex G) : ((factorCode G hw z.1).val*(2*d)+(signedIndex d z.2.1).val)/(2*d)=
      (factorCode G hw z.1).val := by
    rw [Nat.add_comm,Nat.mul_comm (factorCode G hw z.1).val,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt (signedIndex d z.2.1).isLt,zero_add]
  have hl (z : LiteralIndex G) : ((factorCode G hw z.1).val*(2*d)+(signedIndex d z.2.1).val)%(2*d)=
      (signedIndex d z.2.1).val := by
    rw [Nat.add_comm,Nat.mul_comm (factorCode G hw z.1).val,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (signedIndex d z.2.1).isLt]
  have hci := congrArg (fun x => x/(2*d)) hh
  have hli := congrArg (fun x => x%(2*d)) hh
  simp only [hc] at hci
  simp only [hl] at hli
  have hce := (factorCode G hw).injective (Fin.ext hci)
  have hle := (signedIndex d).injective (Fin.ext hli)
  rcases i with ⟨c,l⟩
  rcases j with ⟨e,v⟩
  change c=e at hce
  subst e
  have he : l=v := Subtype.ext hle
  subst v
  rfl

theorem incidenceSlot_surjective {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card ≤ k) : Function.Surjective (incidenceSlot (k := k) hd G hw) := by
  intro s
  have hm : 0 < 2*d := by omega
  let l : Fin (2*d) := ⟨s.val.val%(2*d),Nat.mod_lt _ hm⟩
  have hs := s.prop
  simp only [slotBit,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at hs
  obtain ⟨hc,hl⟩ := hs
  obtain ⟨C,hC,hcode⟩ := mem_image.mp hc
  obtain ⟨c,hc,he⟩ := mem_image.mp hC
  subst C
  have hw' : (c.map (signedIndex d).toEmbedding).card ≤ k := by simpa using hw c hc
  have hMem : l∈decodeClause (2*d) k (clauseCode k (c.map (signedIndex d).toEmbedding)) := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [hcode]; exact hl⟩
  rw [decodeClause_clauseCode hw'] at hMem
  obtain ⟨v,hv,hev⟩ := mem_map.mp hMem
  let i : LiteralIndex G := ⟨⟨c,hc⟩,⟨v,hv⟩⟩
  refine ⟨i,Subtype.ext (Fin.ext ?_)⟩
  change (factorCode G hw i.1).val*(2*d)+(signedIndex d i.2.1).val=s.val.val
  rw [show (factorCode G hw i.1).val=s.val.val/(2*d) from hcode]
  rw [show signedIndex d i.2.1=l from hev]
  change (s.val.val/(2*d))*(2*d)+s.val.val%(2*d)=s.val.val
  rw [Nat.mul_comm (s.val.val/(2*d)),Nat.add_comm]
  exact Nat.mod_add_div _ _

noncomputable def incidenceSlotEquiv {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card ≤ k) : LiteralIndex G ≃ ActiveSlot k (indexedFamily G) :=
  Equiv.ofBijective _ ⟨incidenceSlot_injective hd G hw,incidenceSlot_surjective hd G hw⟩

end TruthMines.Core.Complexity.SubexponentialSAT
