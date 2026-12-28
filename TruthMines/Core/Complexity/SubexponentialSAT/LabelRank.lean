module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixPack
public import TruthMines.Core.Complexity.SubexponentialSAT.IncidenceSlots

/-! Numeric labels for the constant-size paired array, and the concrete
ordering of occupied positions inside each label fiber. A single
left-to-right scan constructs the injection into copies. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification
open scoped BigOperators

def pairedDigit {g : ℕ} (a : Fin g×Fin g) : Fin (g*g) :=
  ⟨a.1.val*g+a.2.val,by
    have hh := Nat.mul_le_mul_right g (Nat.succ_le_of_lt a.1.isLt)
    rw [Nat.succ_mul] at hh
    have := a.2.isLt
    omega⟩

theorem pairedDigit_injective {g : ℕ} (hg : 0 < g) : Function.Injective (pairedDigit (g:=g)) := by
  intro a b h
  apply Prod.ext
  · apply Fin.ext
    have hh := congrArg (fun i : Fin (g*g) => i.val/g) h
    change (a.1.val*g+a.2.val)/g=(b.1.val*g+b.2.val)/g at hh
    rw [Nat.add_comm (a.1.val*g),Nat.add_comm (b.1.val*g),Nat.mul_comm a.1.val g,Nat.mul_comm b.1.val g,
      Nat.add_mul_div_left _ _ hg,Nat.add_mul_div_left _ _ hg,Nat.div_eq_of_lt a.2.isLt,
      Nat.div_eq_of_lt b.2.isLt,zero_add,zero_add] at hh
    exact hh
  · apply Fin.ext
    have hh := congrArg (fun i : Fin (g*g) => i.val%g) h
    change (a.1.val*g+a.2.val)%g=(b.1.val*g+b.2.val)%g at hh
    rw [Nat.add_comm (a.1.val*g),Nat.add_comm (b.1.val*g),Nat.mul_comm a.1.val g,Nat.mul_comm b.1.val g,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.2.isLt,Nat.mod_eq_of_lt b.2.isLt] at hh
    exact hh

def labelPack {g Q : ℕ} (hg : 0 < g) (a : ArrayLabel (Fin Q) (Fin g)) : Fin ((g*g)^Q) := by
  let xs := List.ofFn fun t => (pairedDigit (a t)).val
  have hxs : radixValid (g*g) xs := by
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    rw [← hi]
    exact (pairedDigit (a i)).isLt
  exact ⟨radixValue (g*g) xs,by simpa [xs] using radixValue_bound (Nat.mul_pos hg hg) hxs⟩

theorem labelPack_injective {g Q : ℕ} (hg : 0 < g) :
    Function.Injective (labelPack (Q:=Q) hg) := by
  intro a b h
  funext t
  apply pairedDigit_injective hg
  apply Fin.ext
  have hval := congrArg Fin.val h
  change radixValue (g*g) (List.ofFn fun i => (pairedDigit (a i)).val)=
    radixValue (g*g) (List.ofFn fun i => (pairedDigit (b i)).val) at hval
  have hvalid (c : ArrayLabel (Fin Q) (Fin g)) : radixValid (g*g) (List.ofFn fun i => (pairedDigit (c i)).val) := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (pairedDigit (c i)).isLt
  have ha := radixValue_div_mod (Nat.mul_pos hg hg) (hvalid a) t.val (by simp)
  have hb := radixValue_div_mod (Nat.mul_pos hg hg) (hvalid b) t.val (by simp)
  rw [hval] at ha
  simpa [List.getElem_ofFn] using ha.symm.trans hb

/-- The count at a label after the first j physical addresses. -/
def bucketPrefix {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (j : ℕ) (a : Fin D) : ℕ :=
  (univ.filter fun i : Fin n => i.val < j ∧ active i=true ∧ labels i=a).card

theorem bucketPrefix_mono {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D)
    (a : Fin D) {i j : ℕ} (h : i≤j) : bucketPrefix active labels i a≤bucketPrefix active labels j a := by
  apply card_le_card
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx ⊢
  exact ⟨hx.1.trans_le h,hx.2⟩

theorem bucketPrefix_le {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (j : ℕ) (a : Fin D) :
    bucketPrefix active labels j a≤n := (card_filter_le _ _).trans_eq (by simp)

theorem bucketPrefix_succ {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D)
    (i : ℕ) (hi : i < n) (a : Fin D) :
    bucketPrefix active labels (i+1) a=bucketPrefix active labels i a+
      if active ⟨i,hi⟩=true ∧ labels ⟨i,hi⟩=a then 1 else 0 := by
  let x : Fin n := ⟨i,hi⟩
  by_cases h : active x=true ∧ labels x=a
  · have he : (univ.filter fun y : Fin n => y.val < i+1 ∧ active y=true ∧ labels y=a)=
      insert x (univ.filter fun y : Fin n => y.val < i ∧ active y=true ∧ labels y=a) := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro hy
        by_cases hx : y=x
        · exact Or.inl hx
        · right
          have hne : y.val≠i := fun hh => hx (Fin.ext hh)
          exact ⟨by omega,hy.2⟩
      · rintro (rfl|hy)
        · exact ⟨by simp [x],h⟩
        · exact ⟨by omega,hy.2⟩
    rw [bucketPrefix,he,card_insert_of_notMem (by simp [x])]
    simp [bucketPrefix,x,h]
  · have he : (univ.filter fun y : Fin n => y.val < i+1 ∧ active y=true ∧ labels y=a)=
      (univ.filter fun y : Fin n => y.val < i ∧ active y=true ∧ labels y=a) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro hy
        have hne : y.val≠i := by
          intro he
          have hyx : y=x := Fin.ext he
          subst y
          exact h hy.2
        exact ⟨by omega,hy.2⟩
      · intro hy; exact ⟨by omega,hy.2⟩
    rw [bucketPrefix,he]
    simp [bucketPrefix,x,h]

theorem bucketRank_injective {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) :
    Function.Injective (fun i : {i : Fin n // active i=true} =>
      (bucketPrefix active labels i.val.val (labels i.val),labels i.val)) := by
  intro i j h
  have hl := congrArg Prod.snd h
  have hr := congrArg Prod.fst h
  change labels i.val=labels j.val at hl
  change bucketPrefix active labels i.val.val (labels i.val)=bucketPrefix active labels j.val.val (labels j.val) at hr
  by_contra hn
  have hne : i.val.val≠j.val.val := fun he => hn (Subtype.ext (Fin.ext he))
  rcases lt_or_gt_of_ne hne with hij|hji
  · have hh := bucketPrefix_succ active labels i.val.val i.val.isLt (labels i.val)
    simp [i.prop] at hh
    have hm := bucketPrefix_mono active labels (labels i.val) (show i.val.val+1 ≤ j.val.val by omega)
    rw [hh,hl] at hm
    simp only [hl] at hr
    omega
  · have hh := bucketPrefix_succ active labels j.val.val j.val.isLt (labels j.val)
    simp [j.prop] at hh
    have hm := bucketPrefix_mono active labels (labels j.val) (show j.val.val+1 ≤ i.val.val by omega)
    rw [hh,← hl] at hm
    simp only [← hl] at hr
    omega

theorem bucketRank_lt {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D)
    (i : Fin n) (hi : active i=true) :
    bucketPrefix active labels i.val (labels i) < bucketPrefix active labels n (labels i) := by
  have hh := bucketPrefix_succ active labels i.val i.isLt (labels i)
  simp [hi] at hh
  have hm := bucketPrefix_mono active labels (labels i) (Nat.succ_le_of_lt i.isLt)
  rw [hh] at hm
  omega

end TruthMines.Core.Complexity.SubexponentialSAT
