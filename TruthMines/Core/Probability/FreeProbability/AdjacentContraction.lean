/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Noncrossing

/-! # Adjacent-point contraction and expansion of noncrossing partitions -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [LinearOrder α] {s : Finset α}

def adjacentIn (s : Finset α) (i j : α) : Prop :=
  i∈s ∧ j∈s ∧ i<j ∧ ∀ z∈s, z≤i ∨ j≤z

noncomputable def mergeLabel (P : Finpartition s) (i j x : α) : Finset α :=
  if P.part x=P.part j then P.part i else P.part x

theorem mergeLabel_eq_iff (P : Finpartition s) (i j x y : α) :
    mergeLabel P i j x=mergeLabel P i j y ↔ P.part x=P.part y ∨
      (P.part x=P.part i ∨ P.part x=P.part j) ∧ (P.part y=P.part i ∨ P.part y=P.part j) := by
  unfold mergeLabel
  split_ifs <;> aesop

theorem mergeLabel_i (P : Finpartition s) (i j : α) : mergeLabel P i j i=P.part i := by
  simp [mergeLabel]
theorem mergeLabel_j (P : Finpartition s) (i j : α) : mergeLabel P i j j=P.part i := by
  simp [mergeLabel]

theorem interval_const_mergeLabel (P : Finpartition s) (hP : IsNoncrossing P) {i j : α}
    (hij : adjacentIn s i j) {a b x y : α} (ha : a∈s) (hb : b∈s) (hx : x∈s) (hy : y∈s)
    (hab : a<b) (hAB : P.part a=P.part b)
    (hXY : mergeLabel P i j x=mergeLabel P i j y)
    (hneq : mergeLabel P i j a≠mergeLabel P i j x)
    (hxi : a<x ∧ x<b) : a<y ∧ y<b := by
  have hneq' : P.part a≠P.part x :=
    fun h => hneq ((mergeLabel_eq_iff P i j a x).2 (Or.inl h))
  rcases (mergeLabel_eq_iff P i j x y).1 hXY with h|⟨hX,hY⟩
  · exact nc_interval_const P hP ha hb hx hy hab hAB h hneq' hxi
  · have hXi : mergeLabel P i j x=P.part i := by
      rw [← mergeLabel_i P i j]
      exact (mergeLabel_eq_iff P i j x i).2 (Or.inr ⟨hX,Or.inl rfl⟩)
    have hneqI : P.part a≠P.part i := by
      intro h
      apply hneq
      rw [hXi,← mergeLabel_i P i j]
      exact (mergeLabel_eq_iff P i j a i).2 (Or.inl h)
    have hneqJ : P.part a≠P.part j := by
      intro h
      apply hneq
      rw [hXi,← mergeLabel_j P i j]
      exact (mergeLabel_eq_iff P i j a j).2 (Or.inl h)
    have hinside : (a<i ∧ i<b) ↔ (a<j ∧ j<b) := by
      have hai : a≠i := fun h => hneqI (congrArg P.part h)
      have haj : a≠j := fun h => hneqJ (congrArg P.part h)
      have hbi : b≠i := fun h => hneqI (hAB.trans (congrArg P.part h))
      have hbj : b≠j := fun h => hneqJ (hAB.trans (congrArg P.part h))
      constructor
      · intro hi
        refine ⟨hi.1.trans hij.2.2.1,?_⟩
        rcases hij.2.2.2 b hb with h|h
        · exact False.elim ((not_le_of_gt hi.2) h)
        · exact lt_of_le_of_ne h hbj.symm
      · intro hj
        refine ⟨?_,hij.2.2.1.trans hj.2⟩
        rcases hij.2.2.2 a ha with h|h
        · exact lt_of_le_of_ne h hai
        · exact False.elim ((not_le_of_gt hj.1) h)
    have hi : a<i ∧ i<b := by
      rcases hX with hi|hj
      · exact nc_interval_const P hP ha hb hx hij.1 hab hAB hi hneq' hxi
      · exact hinside.mpr (nc_interval_const P hP ha hb hx hij.2.1 hab hAB hj hneq' hxi)
    rcases hY with hi'|hj'
    · exact nc_interval_const P hP ha hb hij.1 hy hab hAB hi'.symm hneqI hi
    · exact nc_interval_const P hP ha hb hij.2.1 hy hab hAB hj'.symm hneqJ (hinside.mp hi)

noncomputable def collapse (P : Finpartition s) (i j : α) : Finpartition (s.erase j) := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (mergeLabel P i j)) (s.erase j)

theorem collapse_part_eq_iff (P : Finpartition s) (i j : α) {x y : α}
    (hx : x∈s.erase j) (hy : y∈s.erase j) :
    (collapse P i j).part x=(collapse P i j).part y ↔ mergeLabel P i j x=mergeLabel P i j y := by
  classical
  unfold collapse
  rw [← Finpartition.mem_part_iff_part_eq_part _ hx hy,
    Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [hx,hy,eq_comm]

theorem nc_collapse (P : Finpartition s) (hP : IsNoncrossing P) {i j : α}
    (hij : adjacentIn s i j) : IsNoncrossing (collapse P i j) := by
  intro a b c d ha hb hc hd hab hbc hcd hac hbd
  have sa := (mem_erase.mp ha).2
  have sb := (mem_erase.mp hb).2
  have sc := (mem_erase.mp hc).2
  have sd := (mem_erase.mp hd).2
  have hac' := (collapse_part_eq_iff P i j ha hc).1 hac
  have hbd' := (collapse_part_eq_iff P i j hb hd).1 hbd
  apply (collapse_part_eq_iff P i j ha hb).2
  by_contra hn
  by_cases he : P.part a=P.part c
  · have hi := interval_const_mergeLabel P hP hij sa sc sb sd (hab.trans hbc) he hbd' hn ⟨hab,hbc⟩
    exact (not_lt_of_gt hcd) hi.2
  · have hz := (mergeLabel_eq_iff P i j a c).1 hac'
    rcases hz with h|⟨hA,hC⟩
    · exact he h
    · have hba : P.part b≠P.part i ∧ P.part b≠P.part j := by
        constructor <;> intro h <;> apply hn <;> apply (mergeLabel_eq_iff P i j a b).2
        · exact Or.inr ⟨hA,Or.inl h⟩
        · exact Or.inr ⟨hA,Or.inr h⟩
      have hbd'' : P.part b=P.part d := by
        rcases (mergeLabel_eq_iff P i j b d).1 hbd' with hh|hh
        · exact hh
        · exact False.elim (hh.1.elim hba.1 hba.2)
      have hi := interval_const_mergeLabel P hP hij sb sd sc sa (hbc.trans hcd) hbd''
        hac'.symm (fun e => hn (hac'.trans e.symm)) ⟨hbc,hcd⟩
      exact (not_lt_of_gt hab) hi.1

private theorem part_le_iff (P Q : Finpartition s) :
    P≤Q ↔ ∀ ⦃a b : α⦄, a∈s → b∈s → P.part a=P.part b → Q.part a=Q.part b := by
  constructor
  · intro h a b ha hb hab
    obtain ⟨c,hc,hsub⟩ := h (P.part_mem.mpr ha)
    have h1 : Q.part a=c := Q.part_eq_of_mem hc (hsub (P.mem_part ha))
    have h2 : Q.part b=c := Q.part_eq_of_mem hc (hsub (hab.symm ▸ P.mem_part hb))
    exact h1.trans h2.symm
  · intro h p hp
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hp
    have haS := P.subset hp ha
    refine ⟨Q.part a,Q.part_mem.mpr haS,?_⟩
    intro b hb
    have hbS := P.subset hp hb
    have hab := (P.part_eq_of_mem hp ha).trans (P.part_eq_of_mem hp hb).symm
    rw [h haS hbS hab]
    exact Q.mem_part hbS

/-- The adjacent-point retraction is the standard function update of
the identity. -/
abbrev retractAt (i j x : α) : α := Function.update id j i x

theorem retractAt_mem {i j x : α} (hij : adjacentIn s i j) (hx : x∈s) :
    retractAt i j x∈s.erase j := by
  by_cases h : x=j
  · simp [retractAt,h,hij.1,hij.2.2.1.ne]
  · simp [retractAt,h,hx]

theorem retractAt_mono {i j x y : α} (hij : adjacentIn s i j)
    (hx : x∈s) (hxy : x<y) : retractAt i j x≤retractAt i j y := by
  by_cases ex : x=j
  · subst x
    have hyj : y≠j := ne_of_gt hxy
    simp only [retractAt,Function.update_self,Function.update_of_ne hyj,id_eq]
    exact (hij.2.2.1.trans hxy).le
  · by_cases ey : y=j
    · subst y
      simp only [retractAt,Function.update_self,Function.update_of_ne ex,id_eq]
      rcases hij.2.2.2 x hx with h|h
      · exact h
      · exact False.elim ((not_le_of_gt hxy) h)
    · simp only [retractAt,Function.update_of_ne ex,Function.update_of_ne ey,id_eq]
      exact hxy.le

noncomputable def expand {j : α} (Q : Finpartition (s.erase j)) (i j : α) : Finpartition s := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (Q.part ∘ retractAt i j)) s

theorem expand_part_eq_iff {j : α} (Q : Finpartition (s.erase j)) (i : α) {x y : α}
    (hx : x∈s) (hy : y∈s) :
    (expand Q i j).part x=(expand Q i j).part y ↔ Q.part (retractAt i j x)=Q.part (retractAt i j y) := by
  classical
  unfold expand
  rw [← Finpartition.mem_part_iff_part_eq_part _ hx hy,Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [hx,hy,eq_comm,Function.comp_def]

theorem nc_expand {i j : α} (Q : Finpartition (s.erase j)) (hQ : IsNoncrossing Q)
    (hij : adjacentIn s i j) : IsNoncrossing (expand Q i j) := by
  intro a b c d ha hb hc hd hab hbc hcd hac hbd
  have hac' := (expand_part_eq_iff Q i ha hc).1 hac
  have hbd' := (expand_part_eq_iff Q i hb hd).1 hbd
  apply (expand_part_eq_iff Q i ha hb).2
  by_contra hn
  have hab' : retractAt i j a<retractAt i j b :=
    lt_of_le_of_ne (retractAt_mono hij ha hab) (fun e => hn (congrArg Q.part e))
  have hbc' : retractAt i j b<retractAt i j c :=
    lt_of_le_of_ne (retractAt_mono hij hb hbc) (fun e => hn (hac'.trans (congrArg Q.part e).symm))
  have hcd' : retractAt i j c<retractAt i j d :=
    lt_of_le_of_ne (retractAt_mono hij hc hcd) (fun e => hn (hac'.trans ((congrArg Q.part e).trans hbd'.symm)))
  exact hn (hQ (retractAt_mem hij ha) (retractAt_mem hij hb) (retractAt_mem hij hc)
    (retractAt_mem hij hd) hab' hbc' hcd' hac' hbd')

theorem mergeLabel_retractAt (P : Finpartition s) (i j x : α) :
    mergeLabel P i j (retractAt i j x)=mergeLabel P i j x := by
  by_cases h : x=j
  · simp [h,retractAt,mergeLabel_i,mergeLabel_j]
  · simp [retractAt,h]

theorem collapse_le_iff (P : Finpartition s) {i j : α} (Q : Finpartition (s.erase j))
    (hij : adjacentIn s i j) :
    collapse P i j≤Q ↔ P≤expand Q i j := by
  rw [part_le_iff,part_le_iff]
  constructor
  · intro h a b ha hb he
    apply (expand_part_eq_iff Q i ha hb).2
    have hra := retractAt_mem hij ha
    have hrb := retractAt_mem hij hb
    apply h hra hrb
    apply (collapse_part_eq_iff P i j hra hrb).2
    rw [mergeLabel_retractAt,mergeLabel_retractAt]
    exact (mergeLabel_eq_iff P i j a b).2 (Or.inl he)
  · intro h a b ha hb he
    have haS := (mem_erase.mp ha).2
    have hbS := (mem_erase.mp hb).2
    have hap : a≠j := (mem_erase.mp ha).1
    have hbp : b≠j := (mem_erase.mp hb).1
    have hrel {x y : α} (hx : x∈s) (hy : y∈s) (hh : P.part x=P.part y) :
        Q.part (retractAt i j x)=Q.part (retractAt i j y) :=
      (expand_part_eq_iff Q i hx hy).1 (h hx hy hh)
    have hXi {x : α} (hx : x∈s.erase j)
        (hh : P.part x=P.part i ∨ P.part x=P.part j) : Q.part x=Q.part i := by
      rcases hh with hh|hh
      · simpa [retractAt,(mem_erase.mp hx).1,hij.2.2.1.ne] using hrel (mem_erase.mp hx).2 hij.1 hh
      · simpa [retractAt,(mem_erase.mp hx).1] using hrel (mem_erase.mp hx).2 hij.2.1 hh
    rcases (mergeLabel_eq_iff P i j a b).1 ((collapse_part_eq_iff P i j ha hb).1 he) with hh|⟨h1,h2⟩
    · simpa [retractAt,hap,hbp] using hrel haS hbS hh
    · exact (hXi ha h1).trans (hXi hb h2).symm


/-- Adjacent contraction, as a map of genuine noncrossing partitions. -/
def collapseNC (P : NCPartition s) {i j : α} (hij : adjacentIn s i j) :
    NCPartition (s.erase j) :=
  ⟨collapse P.val i j,nc_collapse P.val P.property hij⟩

/-- Insert a copy of an adjacent point into its existing block. -/
def expandNC {i j : α} (Q : NCPartition (s.erase j)) (hij : adjacentIn s i j) : NCPartition s :=
  ⟨expand Q.val i j,nc_expand Q.val Q.property hij⟩

theorem collapseNC_le_iff (P : NCPartition s) {i j : α} (Q : NCPartition (s.erase j))
    (hij : adjacentIn s i j) : collapseNC P hij≤Q ↔ P≤expandNC Q hij :=
  collapse_le_iff P.val Q.val hij

theorem collapseNC_top {i j : α} (hij : adjacentIn s i j) :
    collapseNC (⊤ : NCPartition s) hij=⊤ := by
  apply le_antisymm le_top
  change (⊤ : Finpartition (s.erase j))≤collapse (⊤ : Finpartition s) i j
  rw [part_le_iff]
  intro a b ha hb _
  apply (collapse_part_eq_iff _ _ _ ha hb).2
  apply (mergeLabel_eq_iff _ _ _ _ _).2
  left
  exact Finpartition.parts_top_subsingleton s
    ((⊤ : Finpartition s).part_mem.mpr (mem_erase.mp ha).2)
    ((⊤ : Finpartition s).part_mem.mpr (mem_erase.mp hb).2)

/-- If identifying adjacent points turns the partition into the top
partition, every original block contains one of those two points. -/
theorem collapseNC_top_part (P : NCPartition s) {i j : α} (hij : adjacentIn s i j)
    (hP : collapseNC P hij=⊤) (x : α) (hx : x∈s) :
    P.val.part x=P.val.part i ∨ P.val.part x=P.val.part j := by
  by_cases h : x=j
  · exact Or.inr (congrArg P.val.part h)
  · have hxe : x∈s.erase j := mem_erase.mpr ⟨h,hx⟩
    have hie : i∈s.erase j := mem_erase.mpr ⟨hij.2.2.1.ne,hij.1⟩
    have he : collapse P.val i j=(⊤ : Finpartition (s.erase j)) := congrArg Subtype.val hP
    have hp : (collapse P.val i j).part x=(collapse P.val i j).part i := by
      rw [he]
      exact Finpartition.parts_top_subsingleton _
        ((⊤ : Finpartition (s.erase j)).part_mem.mpr hxe)
        ((⊤ : Finpartition (s.erase j)).part_mem.mpr hie)
    rcases (mergeLabel_eq_iff _ _ _ _ _).1 ((collapse_part_eq_iff _ _ _ hxe hie).1 hp) with hh|hh
    · exact Or.inl hh
    · exact hh.1

end TruthMines.Core.Probability.FreeProbability
