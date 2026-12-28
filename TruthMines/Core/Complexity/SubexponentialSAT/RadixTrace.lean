module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixWord

/-! The finite mathematical trace of the radix carry. Proof sets
count the work; the actual successor uses only a digit array and
one unused-capacity counter. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped Classical
open Finset

def radixDigits {D q : ℕ} (f : Fin D → Fin q) : List ℕ :=
  List.ofFn fun i => (f i).val

theorem radixDigits_length {D q : ℕ} (f : Fin D → Fin q) : (radixDigits f).length=D := by
  simp [radixDigits]

theorem radixDigits_valid {D q : ℕ} (f : Fin D → Fin q) : radixValid q (radixDigits f) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (f i).isLt

theorem exists_radixDigits {D q : ℕ} (xs : List ℕ) (hl : xs.length=D) (hv : radixValid q xs) :
    ∃ f : Fin D → Fin q, radixDigits f=xs := by
  let f : Fin D → Fin q := fun i => ⟨xs[i.val]'(by rw [hl]; exact i.isLt),hv _ (List.getElem_mem _)⟩
  refine ⟨f,?_⟩
  apply List.ext_getElem
  · simp [radixDigits,hl]
  · intro i hi hi'; simp [radixDigits,f]

def validRadixWords (q D R : ℕ) : Finset (List ℕ) :=
  ((univ : Finset (Fin D → Fin q)).image radixDigits).filter fun xs => radixWeight xs≤R

theorem mem_validRadixWords {q D R : ℕ} {xs : List ℕ} :
    xs∈validRadixWords q D R ↔ radixValid q xs ∧ xs.length=D ∧ radixWeight xs≤R := by
  constructor
  · intro h
    obtain ⟨h,hw⟩ := mem_filter.mp h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact ⟨radixDigits_valid f,radixDigits_length f,hw⟩
  · rintro ⟨hv,hl,hw⟩
    obtain ⟨f,hf⟩ := exists_radixDigits xs hl hv
    exact mem_filter.mpr ⟨mem_image.mpr ⟨f,mem_univ _,hf⟩,hw⟩

theorem validRadixWords_card_le (q D R : ℕ) : (validRadixWords q D R).card≤q^D := by
  unfold validRadixWords
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

def radixSuffix (q D R : ℕ) (xs : List ℕ) : Finset (List ℕ) :=
  (validRadixWords q D R).filter fun ys => radixValue q xs≤radixValue q ys

theorem radixSuffix_successor {q D R : ℕ} (hq : 1<q) {xs ys : List ℕ} {r : ℕ}
    (hx : xs∈validRadixWords q D R)
    (hs : radixSuccessor q (R-radixWeight xs) xs=some (ys,r)) :
    ys∈validRadixWords q D R ∧ radixSuffix q D R xs=insert xs (radixSuffix q D R ys) ∧
      xs∉radixSuffix q D R ys := by
  obtain ⟨hxv,hxl,hxw⟩ := mem_validRadixWords.mp hx
  have h := radixSuccessor_correct q hq xs hxv (R-radixWeight xs)
  rw [hs,Nat.add_sub_of_le hxw] at h
  obtain ⟨hyv,hyl,hyw,hlt,hmin⟩ := h
  have hy : ys∈validRadixWords q D R := mem_validRadixWords.mpr ⟨hyv,hyl.trans hxl,by omega⟩
  refine ⟨hy,?_,?_⟩
  · ext z
    simp only [radixSuffix,mem_filter,mem_insert]
    constructor
    · intro hz
      by_cases he : z=xs
      · exact Or.inl he
      · obtain ⟨hzv,hzl,hzw⟩ := mem_validRadixWords.mp hz.1
        have hh : radixValue q xs<radixValue q z := by
          rcases lt_or_eq_of_le hz.2 with hh|hh
          · exact hh
          · exact False.elim (he (radixValue_injective hzv hxv (hzl.trans hxl.symm) hh.symm))
        exact Or.inr ⟨hz.1,hmin z hzv (hzl.trans hxl.symm) hzw hh⟩
    · rintro (rfl|hz)
      · exact ⟨hx,le_rfl⟩
      · exact ⟨hz.1,hlt.le.trans hz.2⟩
  · simp [radixSuffix,hlt.not_ge]

theorem radixSuffix_last {q D R : ℕ} (hq : 1<q) {xs : List ℕ}
    (hx : xs∈validRadixWords q D R)
    (hs : radixSuccessor q (R-radixWeight xs) xs=none) :
    radixSuffix q D R xs={xs} := by
  obtain ⟨hxv,hxl,hxw⟩ := mem_validRadixWords.mp hx
  have h := radixSuccessor_correct q hq xs hxv (R-radixWeight xs)
  rw [hs,Nat.add_sub_of_le hxw] at h
  ext z
  simp only [radixSuffix,mem_filter,mem_singleton]
  constructor
  · intro hz
    obtain ⟨hzv,hzl,hzw⟩ := mem_validRadixWords.mp hz.1
    exact radixValue_injective hzv hxv (hzl.trans hxl.symm)
      (le_antisymm (h z hzv (hzl.trans hxl.symm) hzw) hz.2)
  · rintro rfl; exact ⟨hx,le_rfl⟩

inductive RadixTrace (q R : ℕ) : List ℕ → List (List ℕ) → Prop
  | last {xs} : radixSuccessor q (R-radixWeight xs) xs=none → RadixTrace q R xs [xs]
  | next {xs ys r tail} : radixSuccessor q (R-radixWeight xs) xs=some (ys,r) →
      RadixTrace q R ys tail → RadixTrace q R xs (xs::tail)

theorem exists_radixTrace {q D R : ℕ} (hq : 1<q) {xs : List ℕ}
    (hx : xs∈validRadixWords q D R) :
    ∃ l, RadixTrace q R xs l ∧ l.Nodup ∧ l.toFinset=radixSuffix q D R xs := by
  generalize hn : (radixSuffix q D R xs).card=n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases hs : radixSuccessor q (R-radixWeight xs) xs with
    | none =>
      refine ⟨[xs],.last hs,by simp,?_⟩
      rw [radixSuffix_last hq hx hs]; simp
    | some pair =>
      rcases pair with ⟨ys,r⟩
      obtain ⟨hy,hset,hnot⟩ := radixSuffix_successor hq hx hs
      have hc : n=(radixSuffix q D R ys).card+1 := by rw [← hn,hset,card_insert_of_notMem hnot]
      obtain ⟨l,hl,hnd,hls⟩ := ih (radixSuffix q D R ys).card (by omega) hy rfl
      refine ⟨xs::l,.next hs hl,?_,?_⟩
      · apply List.nodup_cons.mpr; refine ⟨?_,hnd⟩
        intro he
        exact hnot (hls ▸ List.mem_toFinset.mpr he)
      · simp [hls,hset]

@[simp] theorem radixWeight_replicate_zero (D : ℕ) : radixWeight (List.replicate D 0)=0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp [List.replicate_succ,radixWeight,digitWeight,ih]

@[simp] theorem radixValue_replicate_zero (q D : ℕ) : radixValue q (List.replicate D 0)=0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp [List.replicate_succ,radixValue,ih]

theorem exists_complete_radixTrace (q D R : ℕ) (hq : 1<q) :
    ∃ l, RadixTrace q R (List.replicate D 0) l ∧ l.Nodup ∧ l.toFinset=validRadixWords q D R ∧
      l.length=(validRadixWords q D R).card := by
  have hx : List.replicate D 0∈validRadixWords q D R := by
    rw [mem_validRadixWords]
    refine ⟨?_,by simp,by simp⟩
    intro x hx
    have he := List.eq_of_mem_replicate hx
    omega
  obtain ⟨l,ht,hnd,hset⟩ := exists_radixTrace hq hx
  have h : radixSuffix q D R (List.replicate D 0)=validRadixWords q D R := by
    ext xs; simp [radixSuffix]
  rw [h] at hset
  exact ⟨l,ht,hnd,hset,by rw [← List.toFinset_card_of_nodup hnd,hset]⟩

end TruthMines.Core.Complexity.SubexponentialSAT
