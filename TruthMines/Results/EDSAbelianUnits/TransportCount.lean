module

public import TruthMines.Results.EDSAbelianUnits.LocalCount
public import TruthMines.Results.EDSAbelianUnits.Refined

/-! Transport the finite return-node budget of every chart
to the single chosen Abelian target atlas. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.TransportCount

open TruthMines.Results.EDSStrongLogLinear.Routing
open TruthMines.Results.EDSAbelianUnits.Refined
open TruthMines.Results.EDSAbelianUnits.ChartAtlas
open TruthMines.Results.EDSAbelianUnits.LocalCount
open scoped BigOperators

variable {P C I D A G Q J : Type*} [CommGroup G] [AddCommGroup D]
variable (M : Model P C I D A) (T : Atlas G Q J D)
variable [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I]

abbrev Fibre (c : C) := {x : P // M.part x = c}

structure Transport (c : C) where
  point : Fibre M c ≃ Q
  name : I ≃ J
  eq_read : ∀ (x y : Fibre M c) (i : I),
    T.act.read (point x) (name i) = T.act.read (point y) (name i) ↔ M.read x.val i = M.read y.val i

abbrev Local (c : C) := Σ i : ↥(activeCoords M c), ↥(components M c i.val)

noncomputable def rep {c : C} (n : Local M c) : Fibre M c :=
  let h := Finset.mem_image.mp n.2.property
  ⟨Classical.choose h, (Finset.mem_filter.mp (Classical.choose_spec h).1).2⟩

omit [AddCommGroup D] in
theorem rep_spec {c : C} (n : Local M c) :
    component M c n.1.val (rep M n).val = n.2.val :=
  (Classical.choose_spec (Finset.mem_image.mp n.2.property)).2

omit [AddCommGroup D] [DecidableEq P] in
theorem live_of_active {c : C} (S : Transport M T c) (i : ↥(activeCoords M c)) :
    LiveName T (S.name i.val) := by
  obtain ⟨d,hd,e,he,hne⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp i.property).2
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
  let p : Fibre M c := ⟨x,(Finset.mem_filter.mp hx).2⟩
  let q : Fibre M c := ⟨y,(Finset.mem_filter.mp hy).2⟩
  exact ⟨S.point p,S.point q, fun he => hne ((S.eq_read p q i.val).1 he)⟩

omit [AddCommGroup D] [Fintype P] [DecidableEq P] [DecidableEq C] [DecidableEq D] [Fintype I] in
theorem pull_path {c : C} (S : Transport M T c) {j : J} {x y : Q}
    (h : (LocalCount.cut T.act j).r x y) :
    AvoidPath M (Inside M c) (S.name.symm j) (S.point.symm x).val (S.point.symm y).val := by
  change Relation.ReflTransGen _ x y at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ he ih =>
    obtain ⟨k,hk,hEq⟩ := he
    apply ih.tail
    refine ⟨S.name.symm k, fun h => hk (S.name.symm.injective h),?_⟩
    refine ⟨(S.point.symm u).property,(S.point.symm v).property,
      (S.point.symm u).property.trans (S.point.symm v).property.symm,fun i hi => ?_⟩
    apply (S.eq_read (S.point.symm u) (S.point.symm v) i).1
    simp only [Equiv.apply_symm_apply]
    exact hEq _ (fun e => hi (by simpa only [Equiv.symm_apply_apply] using congrArg S.name.symm e))

omit [AddCommGroup D] [DecidableEq P] [DecidableEq D] [Fintype I] in
theorem components_equal {c : C} {i : I} {x y : P}
    (h : AvoidPath M (Inside M c) i x y) :
    component M c i x = component M c i y := by
  ext p
  simp only [mem_component]
  exact and_congr_right fun _ => ⟨fun hx => (avoid_symm M h).trans hx, fun hy => h.trans hy⟩

noncomputable def localMap {c : C} (S : Transport M T c) (n : Local M c) : Nodes T.act :=
  ⟨⟨S.name n.1.val,live_of_active M T S n.1⟩,Quotient.mk _ (S.point (rep M n))⟩

omit [AddCommGroup D] in
theorem localMap_injective {c : C} (S : Transport M T c) :
    Function.Injective (localMap M T S) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ H
  have he : i = j := Subtype.ext (S.name.injective (congrArg (fun n : Nodes T.act => n.1.val) H))
  subst j
  have hf : (localMap M T S ⟨i,k⟩).2 = (localMap M T S ⟨i,l⟩).2 :=
    eq_of_heq (Sigma.mk.inj_iff.mp H).2
  have hp := pull_path M T S (Quotient.exact hf)
  simp only [Equiv.symm_apply_apply] at hp
  have hEq := components_equal M hp
  have hK := rep_spec M (c := c) ⟨i,k⟩
  have hL := rep_spec M (c := c) ⟨i,l⟩
  change component M c i.val (rep M ⟨i,k⟩).val = k.val at hK
  change component M c i.val (rep M ⟨i,l⟩).val = l.val at hL
  rw [hK,hL] at hEq
  exact congrArg (Sigma.mk i) (Subtype.ext hEq)

variable [Fintype Q] [Fintype J] [Nonempty J]

theorem bound [Fintype C] (S : ∀ c, Transport M T c) :
    Fintype.card (Refined.Node M) ≤ Fintype.card C * (∑ o : Leaf T, volume T o) := by
  rw [Fintype.card_sigma]
  calc
    (∑ c : C, Fintype.card (Local M c)) ≤ ∑ _c : C, (∑ o : Leaf T, volume T o) := by
      apply Finset.sum_le_sum
      intro c _
      exact (Fintype.card_le_of_injective _ (localMap_injective M T (S c))).trans (count_le T)
    _ = _ := by simp

end TruthMines.Results.EDSAbelianUnits.TransportCount
