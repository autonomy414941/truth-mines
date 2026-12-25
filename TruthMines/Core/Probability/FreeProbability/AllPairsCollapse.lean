/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.KrewerasConnectivity

/-! # Simultaneous contraction of adjacent pairs

The equivalence closure of edges of the noncrossing partition together
with the adjacent pair identifications is noncrossing. Contraction and
paired inflation satisfy the exact refinement relation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem eqvGen_change {γ : Type*} {E : γ → γ → Prop} (q : γ → Prop)
    {a b : γ} (h : Relation.EqvGen E a b) :
    ¬(q a ↔ q b) → ∃ x y,E x y ∧ Relation.EqvGen E a x ∧ Relation.EqvGen E a y ∧ ¬(q x ↔ q y) := by
  classical
  induction h with
  | rel a b h => intro hn; exact ⟨a,b,h,Relation.EqvGen.refl a,Relation.EqvGen.rel a b h,hn⟩
  | refl a => intro hn; exact False.elim (hn Iff.rfl)
  | symm a b h ih =>
    intro hn
    obtain ⟨x,y,hxy,hax,hay,hne⟩ := ih (fun he=>hn he.symm)
    exact ⟨x,y,hxy,Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hax,
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hay,hne⟩
  | trans a b c hab hbc ih₁ ih₂ =>
    intro hn
    by_cases he : q a ↔ q b
    · obtain ⟨x,y,hxy,hbx,hby,hne⟩ := ih₂ (fun h=>hn (he.trans h))
      exact ⟨x,y,hxy,Relation.EqvGen.trans _ _ _ hab hbx,Relation.EqvGen.trans _ _ _ hab hby,hne⟩
    · exact ih₁ he

private theorem eqvGen_ordered_change {γ : Type*} [LinearOrder γ] {E : γ → γ → Prop}
    (hSym : Symmetric E) (q : γ → Prop) {a b : γ} (h : Relation.EqvGen E a b) (hn : ¬(q a ↔ q b)) :
    ∃ x y,E x y ∧ Relation.EqvGen E a x ∧ Relation.EqvGen E a y ∧ x < y ∧ ¬(q x ↔ q y) := by
  obtain ⟨x,y,hxy,hax,hay,hne⟩ := eqvGen_change q h hn
  have hnxy : x≠y := fun he=>hne (he ▸ Iff.rfl)
  rcases lt_or_gt_of_ne hnxy with hlt|hgt
  · exact ⟨x,y,hxy,hax,hay,hlt,hne⟩
  · exact ⟨y,x,hSym hxy,hay,hax,hgt,fun he=>hne he.symm⟩

private theorem changed_interval_cross {γ : Type*} [LinearOrder γ] {b d x y : γ}
    (hbd : b < d) (hxy : x < y) (hxb : x≠b) (hxd : x≠d) (hyb : y≠b) (hyd : y≠d)
    (h : ¬((b < x ∧ x < d) ↔ (b < y ∧ y < d))) :
    (x < b ∧ b < y ∧ y < d) ∨ (b < x ∧ x < d ∧ d < y) := by
  classical
  by_cases hx : b < x ∧ x < d
  · have hy : ¬(b < y ∧ y < d) := fun he=>h ⟨fun _=>he,fun _=>hx⟩
    refine Or.inr ⟨hx.1,hx.2,?_⟩
    exact lt_of_le_of_ne (le_of_not_gt (fun he=>hy ⟨hx.1.trans hxy,he⟩)) hyd.symm
  · have hy : b < y ∧ y < d := by by_contra he; exact h ⟨fun h=>False.elim (hx h),fun h=>False.elim (he h)⟩
    refine Or.inl ⟨?_,hy.1,hy.2⟩
    exact lt_of_le_of_ne (le_of_not_gt (fun he=>hx ⟨he,hxy.trans hy.2⟩)) hxb

/-- Equivalence closure of edges with no crossing between different
components is again noncrossing. The two paths crossing an interval
must contain a pair of crossing edges. -/
private theorem eqvGen_noncrossing {γ : Type*} [LinearOrder γ] {E : γ → γ → Prop}
    (hSym : Symmetric E)
    (hCross : ∀ ⦃a b c d⦄,a < b → b < c → c < d → E a c → E b d → Relation.EqvGen E a b)
    {a b c d : γ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : Relation.EqvGen E a c) (hbd : Relation.EqvGen E b d) : Relation.EqvGen E a b := by
  by_contra hne
  have hfirst : ¬((b < a ∧ a < d) ↔ (b < c ∧ c < d)) :=
    fun h=>lt_asymm hab (h.mpr ⟨hbc,hcd⟩).1
  obtain ⟨x,y,hxy,hax,hay,hxlt,hdiff⟩ := eqvGen_ordered_change hSym (fun z=>b < z ∧ z < d) hac hfirst
  have haB (z : γ) (hz : Relation.EqvGen E a z) : z≠b ∧ z≠d := by
    constructor
    · intro he; rw [he] at hz; exact hne hz
    · intro he; rw [he] at hz; exact hne (Relation.EqvGen.trans _ _ _ hz (Relation.EqvGen.symm _ _ hbd))
  have hxy' := changed_interval_cross (hbc.trans hcd) hxlt (haB x hax).1 (haB x hax).2
    (haB y hay).1 (haB y hay).2 hdiff
  have hsecond : ¬((x < b ∧ b < y) ↔ (x < d ∧ d < y)) := by
    intro he
    rcases hxy' with ⟨hxb,hby,hyd⟩|⟨hbx,hxd,hdy⟩
    · exact lt_asymm hyd (he.mp ⟨hxb,hby⟩).2
    · exact lt_asymm hbx (he.mpr ⟨hxd,hdy⟩).1
  obtain ⟨u,v,huv,hbu,hbv,hult,hudiff⟩ := eqvGen_ordered_change hSym (fun z=>x < z ∧ z < y) hbd hsecond
  have hneq' (w z : γ) (hw : Relation.EqvGen E b w) (hz : Relation.EqvGen E a z) : w≠z := by
    intro he
    rw [he] at hw
    exact hne (Relation.EqvGen.trans _ _ _ hz (Relation.EqvGen.symm _ _ hw))
  rcases changed_interval_cross hxlt hult (hneq' u x hbu hax) (hneq' u y hbu hay)
    (hneq' v x hbv hax) (hneq' v y hbv hay) hudiff with
      ⟨hux,hxv,hvy⟩|⟨hxu,huy,hyv⟩
  · have he := hCross hux hxv hvy huv hxy
    exact hne (Relation.EqvGen.trans _ _ _ hax
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ he) (Relation.EqvGen.symm _ _ hbu)))
  · have he := hCross hxu huy hyv hxy huv
    exact hne (Relation.EqvGen.trans _ _ _ hax (Relation.EqvGen.trans _ _ _ he (Relation.EqvGen.symm _ _ hbu)))

def pairedMergeEdge (R : Finpartition (alternatingSet s)) (x y : AlternatingIndex α) : Prop :=
  x∈alternatingSet s ∧ y∈alternatingSet s ∧
    (R.part x=R.part y ∨ (ofLex x).1=(ofLex y).1)

theorem pairedMergeEdge_symm (R : Finpartition (alternatingSet s)) : Symmetric (pairedMergeEdge R) := by
  rintro x y ⟨hx,hy,h⟩
  exact ⟨hy,hx,h.elim (fun he=>Or.inl he.symm) (fun he=>Or.inr he.symm)⟩

private theorem no_between_same_first {x y z : AlternatingIndex α} (hxy : x < y) (hyz : y < z)
    (he : (ofLex x).1=(ofLex z).1) : False := by
  have h₁ := Prod.Lex.monotone_fst_ofLex hxy.le
  have h₂ := Prod.Lex.monotone_fst_ofLex hyz.le
  have hxy' : (ofLex x).1=(ofLex y).1 := le_antisymm h₁ (he.symm ▸ h₂)
  have hyz' : (ofLex y).1=(ofLex z).1 := hxy'.symm.trans he
  have ht₁ := (Prod.Lex.lt_iff.mp hxy).resolve_left (not_lt_of_ge hxy'.ge)
  have ht₂ := (Prod.Lex.lt_iff.mp hyz).resolve_left (not_lt_of_ge hyz'.ge)
  have hf : ∀ a b c : Bool, ¬(a < b ∧ b < c) := by decide
  exact hf _ _ _ ⟨ht₁.2,ht₂.2⟩

theorem pairedMergeEdge_cross (R : NCPartition (alternatingSet s))
    {a b c d : AlternatingIndex α} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : pairedMergeEdge R.val a c) (hbd : pairedMergeEdge R.val b d) :
    Relation.EqvGen (pairedMergeEdge R.val) a b := by
  obtain ⟨ha,hc,hp⟩ := hac
  obtain ⟨hb,hd,hq⟩ := hbd
  rcases hp with hp|hp
  · rcases hq with hq|hq
    · exact Relation.EqvGen.rel _ _ ⟨ha,hb,Or.inl (R.property ha hb hc hd hab hbc hcd hp hq)⟩
    · exact False.elim (no_between_same_first hbc hcd hq)
  · exact False.elim (no_between_same_first hab hbc hp)

theorem pairedMergeEdge_noncrossing (R : NCPartition (alternatingSet s))
    {a b c d : AlternatingIndex α} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : Relation.EqvGen (pairedMergeEdge R.val) a c) (hbd : Relation.EqvGen (pairedMergeEdge R.val) b d) :
    Relation.EqvGen (pairedMergeEdge R.val) a b :=
  eqvGen_noncrossing (pairedMergeEdge_symm R.val) (fun {_ _ _ _}=>pairedMergeEdge_cross R) hab hbc hcd hac hbd

def collapseSetoid (R : Finpartition (alternatingSet s)) : Setoid α where
  r a b := Relation.EqvGen (pairedMergeEdge R) (sideEmb false a) (sideEmb false b)
  iseqv := ⟨fun _=>Relation.EqvGen.refl _,fun h=>Relation.EqvGen.symm _ _ h,
    fun h₁ h₂=>Relation.EqvGen.trans _ _ _ h₁ h₂⟩

def allPairsCollapse (R : Finpartition (alternatingSet s)) : Finpartition s := by
  classical
  exact Finpartition.ofSetSetoid (collapseSetoid R) s

theorem allPairsCollapse_part_eq (R : Finpartition (alternatingSet s)) {i j : α}
    (hi : i∈s) (hj : j∈s) :
    (allPairsCollapse R).part i=(allPairsCollapse R).part j ↔
      Relation.EqvGen (pairedMergeEdge R) (sideEmb false i) (sideEmb false j) := by
  classical
  unfold allPairsCollapse
  rw [← Finpartition.mem_part_iff_part_eq_part _ hi hj,Finpartition.mem_part_ofSetSetoid_iff_rel]
  change j∈s ∧ i∈s ∧ Relation.EqvGen (pairedMergeEdge R) (sideEmb false j) (sideEmb false i) ↔ _
  simp only [hi,hj,true_and]
  exact ⟨Relation.EqvGen.symm _ _,Relation.EqvGen.symm _ _⟩

def allPairsCollapseNC (R : NCPartition (alternatingSet s)) : NCPartition s :=
  ⟨allPairsCollapse R.val,by
    intro a b c d ha hb hc hd hab hbc hcd hac hbd
    rw [allPairsCollapse_part_eq _ ha hc] at hac
    rw [allPairsCollapse_part_eq _ hb hd] at hbd
    rw [allPairsCollapse_part_eq _ ha hb]
    exact pairedMergeEdge_noncrossing R ((sideEmb false).strictMono hab)
      ((sideEmb false).strictMono hbc) ((sideEmb false).strictMono hcd) hac hbd⟩

def inflatePartition (P : Finpartition s) : Finpartition (alternatingSet s) := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (fun x : AlternatingIndex α=>P.part (ofLex x).1)) (alternatingSet s)

theorem inflatePartition_part_eq (P : Finpartition s) {i j : AlternatingIndex α}
    (hi : i∈alternatingSet s) (hj : j∈alternatingSet s) :
    (inflatePartition P).part i=(inflatePartition P).part j ↔ P.part (ofLex i).1=P.part (ofLex j).1 := by
  classical
  unfold inflatePartition
  rw [← Finpartition.mem_part_iff_part_eq_part _ hi hj,Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [hi,hj,eq_comm]

def inflateNC (P : NCPartition s) : NCPartition (alternatingSet s) :=
  ⟨inflatePartition P.val,by
    intro a b c d ha hb hc hd hab hbc hcd hac hbd
    rw [inflatePartition_part_eq _ ha hc] at hac
    rw [inflatePartition_part_eq _ hb hd] at hbd
    rw [inflatePartition_part_eq _ ha hb]
    have hab' := Prod.Lex.monotone_fst_ofLex hab.le
    have hbc' := Prod.Lex.monotone_fst_ofLex hbc.le
    have hcd' := Prod.Lex.monotone_fst_ofLex hcd.le
    by_cases he₁ : (ofLex a).1=(ofLex b).1
    · rw [he₁]
    by_cases he₂ : (ofLex b).1=(ofLex c).1
    · rwa [he₂]
    by_cases he₃ : (ofLex c).1=(ofLex d).1
    · rw [he₃] at hac; exact hac.trans hbd.symm
    exact P.property (mem_alternatingSet.mp ha) (mem_alternatingSet.mp hb)
      (mem_alternatingSet.mp hc) (mem_alternatingSet.mp hd)
      (lt_of_le_of_ne hab' he₁) (lt_of_le_of_ne hbc' he₂) (lt_of_le_of_ne hcd' he₃) hac hbd⟩

theorem pairedMerge_left (R : Finpartition (alternatingSet s)) {x : AlternatingIndex α}
    (hx : x∈alternatingSet s) :
    Relation.EqvGen (pairedMergeEdge R) (sideEmb false (ofLex x).1) x :=
  Relation.EqvGen.rel _ _ ⟨sideEmb_mem false (mem_alternatingSet.mp hx),hx,Or.inr rfl⟩

theorem allPairsCollapse_le_iff (R : NCPartition (alternatingSet s)) (P : NCPartition s) :
    allPairsCollapseNC R ≤ P ↔ R ≤ inflateNC P := by
  constructor
  · intro h
    apply partition_le_of_part_imp
    intro x hx y hy hxy
    change (inflatePartition P.val).part x=(inflatePartition P.val).part y
    rw [inflatePartition_part_eq _ hx hy]
    have hMerge := Relation.EqvGen.trans _ _ _ (pairedMerge_left R.val hx)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hx,hy,Or.inl hxy⟩)
        (Relation.EqvGen.symm _ _ (pairedMerge_left R.val hy)))
    have hcollapsed := (allPairsCollapse_part_eq _ (mem_alternatingSet.mp hx) (mem_alternatingSet.mp hy)).mpr hMerge
    exact samePart_refines h (mem_alternatingSet.mp hx) (mem_alternatingSet.mp hy) hcollapsed
  · intro h
    apply partition_le_of_part_imp
    intro a ha b hb hab
    have hm := (allPairsCollapse_part_eq _ ha hb).mp hab
    have helper {x y : AlternatingIndex α} (hm : Relation.EqvGen (pairedMergeEdge R.val) x y) :
        P.val.part (ofLex x).1=P.val.part (ofLex y).1 := by
      induction hm with
      | rel x y he =>
        obtain ⟨hx,hy,he⟩ := he
        rcases he with he|he
        · exact (inflatePartition_part_eq P.val hx hy).mp (samePart_refines h hx hy he)
        · rw [he]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact helper hm

theorem inflatePartition_part (P : Finpartition s) {x : AlternatingIndex α}
    (hx : x∈alternatingSet s) :
    (inflatePartition P).part x=alternatingSet (P.part (ofLex x).1) := by
  ext y
  rw [mem_alternatingSet]
  constructor
  · intro hy
    have hyS := (inflatePartition P).subset ((inflatePartition P).part_mem.mpr hx) hy
    have he := (inflatePartition_part_eq P hyS hx).mp ((inflatePartition P).part_eq_of_mem
      ((inflatePartition P).part_mem.mpr hx) hy)
    rw [← he]
    exact P.mem_part (mem_alternatingSet.mp hyS)
  · intro hy
    have hyS := P.subset (P.part_mem.mpr (mem_alternatingSet.mp hx)) hy
    have he := P.part_eq_of_mem (P.part_mem.mpr (mem_alternatingSet.mp hx)) hy
    have hyAlt := mem_alternatingSet.mpr hyS
    have hp := (inflatePartition_part_eq P hyAlt hx).mpr he
    rw [← hp]
    exact (inflatePartition P).mem_part hyAlt

theorem inflatePartition_parts (P : Finpartition s) :
    (inflatePartition P).parts=P.parts.image alternatingSet := by
  ext B
  rw [mem_image]
  constructor
  · intro hB
    obtain ⟨x,hx⟩ := (inflatePartition P).nonempty_of_mem_parts hB
    have hxS := (inflatePartition P).subset hB hx
    exact ⟨P.part (ofLex x).1,P.part_mem.mpr (mem_alternatingSet.mp hxS),
      (inflatePartition_part P hxS).symm.trans ((inflatePartition P).part_eq_of_mem hB hx)⟩
  · rintro ⟨C,hC,rfl⟩
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hC
    have haS := P.subset hC ha
    have he := inflatePartition_part P (sideEmb_mem false haS)
    rw [show (ofLex (sideEmb false a)).1=a by rfl,P.part_eq_of_mem hC ha] at he
    rw [← he]
    exact (inflatePartition P).part_mem.mpr (sideEmb_mem false haS)

theorem alternatingSet_injective : Function.Injective (alternatingSet (α:=α)) := by
  intro s t h
  ext a
  have hh : sideEmb false a∈alternatingSet s ↔ sideEmb false a∈alternatingSet t := by rw [h]
  simpa [mem_alternatingSet,sideEmb_apply] using hh

theorem inflate_momentPart (φ : A →ₗ[ℂ] ℂ) (a b : α → A) (P : NCPartition s) :
    momentPart φ (alternatingWord a b) (inflateNC P)=momentPart φ (fun i=>a i*b i) P := by
  classical
  unfold momentPart
  change (∏ B∈(inflatePartition P.val).parts,φ (wordProd B (alternatingWord a b)))=_
  rw [inflatePartition_parts,Finset.prod_image alternatingSet_injective.injOn]
  simp_rw [wordProd_alternating]


theorem allPairsMerge_to_join (P Q : Finpartition s) {x y : AlternatingIndex α}
    (h : Relation.EqvGen (pairedMergeEdge (alternatingUnion P Q)) x y) :
    Relation.EqvGen (joinEdge P Q) (ofLex x).1 (ofLex y).1 := by
  induction h with
  | rel x y h =>
    obtain ⟨hx,hy,h⟩ := h
    rcases h with h|h
    · rw [alternatingUnion_part_eq P Q hx hy] at h
      have hxS := mem_alternatingSet.mp hx
      have hyS := mem_alternatingSet.mp hy
      apply Relation.EqvGen.rel
      refine ⟨hxS,hyS,?_⟩
      obtain ⟨⟨a,ta⟩,rfl⟩ := toLex.surjective x
      obtain ⟨⟨b,tb⟩,rfl⟩ := toLex.surjective y
      cases ta <;> cases tb <;> simp [alternatingLabel] at h ⊢
      · exact Or.inl h
      · exact Or.inr h
    · rw [h]
      exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem join_to_allPairsMerge (P Q : Finpartition s) {a b : α}
    (h : Relation.EqvGen (joinEdge P Q) a b) :
    Relation.EqvGen (pairedMergeEdge (alternatingUnion P Q)) (sideEmb false a) (sideEmb false b) := by
  induction h with
  | rel a b h =>
    obtain ⟨ha,hb,h⟩ := h
    have haL := sideEmb_mem false ha
    have hbL := sideEmb_mem false hb
    have haR := sideEmb_mem true ha
    have hbR := sideEmb_mem true hb
    rcases h with h|h
    · exact Relation.EqvGen.rel _ _ ⟨haL,hbL,Or.inl
        ((alternatingUnion_part_eq P Q haL hbL).mpr (by simpa [sideEmb_apply,alternatingLabel] using h))⟩
    · have haLR := pairedMerge_left (alternatingUnion P Q) haR
      have hbLR := pairedMerge_left (alternatingUnion P Q) hbR
      have he : (alternatingUnion P Q).part (sideEmb true a)=(alternatingUnion P Q).part (sideEmb true b) :=
        (alternatingUnion_part_eq P Q haR hbR).mpr (by simpa [sideEmb_apply,alternatingLabel] using h)
      exact Relation.EqvGen.trans _ _ _ haLR
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨haR,hbR,Or.inl he⟩)
          (Relation.EqvGen.symm _ _ hbLR))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem allPairsCollapse_alternating_top_iff (P Q : NCPartition s) (h : GapCompatible P.val Q.val) :
    allPairsCollapseNC (⟨alternatingUnion P.val Q.val,(alternatingUnion_nc_iff P Q).mpr h⟩ : NCPartition (alternatingSet s))=⊤
      ↔ JoinConnected P.val Q.val := by
  let U : NCPartition (alternatingSet s) := ⟨alternatingUnion P.val Q.val,(alternatingUnion_nc_iff P Q).mpr h⟩
  have he (a b : α) (ha : a∈s) (hb : b∈s) :
      (allPairsCollapseNC U).val.part a=(allPairsCollapseNC U).val.part b ↔ Relation.EqvGen (joinEdge P.val Q.val) a b := by
    rw [show (allPairsCollapseNC U).val.part a=(allPairsCollapseNC U).val.part b ↔
      Relation.EqvGen (pairedMergeEdge (alternatingUnion P.val Q.val)) (sideEmb false a) (sideEmb false b) from
        allPairsCollapse_part_eq U.val ha hb]
    exact ⟨allPairsMerge_to_join P.val Q.val,join_to_allPairsMerge P.val Q.val⟩
  have htop (a b : α) (ha : a∈s) (hb : b∈s) :
      (⊤ : Finpartition s).part a=(⊤ : Finpartition s).part b :=
    Finpartition.parts_top_subsingleton s ((⊤ : Finpartition s).part_mem.mpr ha) ((⊤ : Finpartition s).part_mem.mpr hb)
  constructor
  · intro htop'
    intro a ha b hb
    apply (he a b ha hb).mp
    change allPairsCollapseNC U=⊤ at htop'
    rw [htop']
    exact htop a b ha hb
  · intro hc
    apply Subtype.ext
    apply partition_eq_of_part_iff
    intro a ha b hb
    exact ⟨fun _=>htop a b ha hb,fun _=>(he a b ha hb).mpr (hc a ha b hb)⟩

end TruthMines.Core.Probability.FreeProbability
