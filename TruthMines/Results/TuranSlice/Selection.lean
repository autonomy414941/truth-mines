module

public import TruthMines.Results.TuranSlice.Defect

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [LinearOrder V] {S W H : Finset V}
  {G : SimpleGraph V} {p : ℕ}

omit [LinearOrder V] in
lemma restrict {T U : Finset V} (h : T ⊆ U) (a : G.IsClique (U : Set V)) :
    G.IsClique (T : Set V) :=
  fun _ hx _ hy ne => a (h hx) (h hy) ne

lemma avoid_all (W T : Finset V) (F : V → Finset V) (hp : 0 < p)
    (size : T.card = p) (cheap : ∀ v ∈ T, p * (F v).card < W.card) :
    ∃ x ∈ W, ∀ y ∈ T, x ∉ F y := by
  have tight : p * (T.biUnion F).card < p * W.card := by
    calc
      _ ≤ p * ∑ v ∈ T, (F v).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ v ∈ T, p * (F v).card := mul_sum _ _ _
      _ < ∑ _v ∈ T, W.card :=
        sum_lt_sum_of_nonempty (card_pos.mp (by omega)) cheap
      _ = p * W.card := by rw [sum_const_nat (fun _ _ => rfl), size]
  by_contra! bad
  have sub : W ⊆ T.biUnion F := fun x hx => mem_biUnion.mpr (bad x hx)
  exact tight.not_ge (Nat.mul_le_mul_left _ (card_le_card sub))

lemma heavy_charge (G : SimpleGraph V) (S W : Finset V) (p : ℕ) :
    (heavy G S W p).card * W.card ≤ p * absent G (S \ W) W := by
  let F := fun v => W.filter (fun u => ¬G.Adj v u)
  let H := heavy G S W p
  have sum : H.card * W.card ≤ ∑ v ∈ H, p * (F v).card := by
    rw [← sum_const_nat (s := H) (f := fun _ => W.card) (fun _ _ => rfl)]
    exact sum_le_sum (fun _ hv => (mem_filter.mp hv).2)
  have sub : H ⊆ S \ W := filter_subset _ _
  rw [absent_sum, mul_sum]
  exact sum.trans (sum_le_sum_of_subset sub)

lemma delete_one {T : Finset V} {x : V} (hx : x ∈ T) (ht : T ⊆ S)
    (card : T.card = p+1) (cl : G.IsClique (T : Set V)) :
    Has G (S.filter (G.Adj x)) p := by
  refine ⟨T.erase x, ?_, ?_, restrict (erase_subset _ _) cl⟩
  · intro v hv
    obtain ⟨ne, h⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨ht h, cl hx h ne.symm⟩
  · rw [card_erase_of_mem hx,card,Nat.add_sub_cancel]

lemma prune : Claim.selection := by
  intro V inst G S W p hp sub _ne ind H
  refine ⟨heavy_charge G S W p, ?_⟩
  constructor
  · rintro ⟨T,ht,ct,cl⟩
    by_cases y : ∃ v ∈ T, v ∈ H
    · obtain ⟨v,hv,m⟩ := y
      exact .inr ⟨v,m,delete_one hv ht ct cl⟩
    left
    have one : (T ∩ W).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨ut,uw⟩ := mem_inter.mp hu
      obtain ⟨vt,vw⟩ := mem_inter.mp hv
      exact by_contra (fun ne => ind _ uw _ vw (cl ut vt ne))
    have ge : p ≤ (T \ W).card := by
      have eq := card_sdiff_add_card_inter T W
      omega
    obtain ⟨A,ha,ca⟩ := exists_subset_card_eq ge
    have lt : A ⊆ T := ha.trans sdiff_subset
    refine ⟨A, ?_, ca, restrict lt cl⟩
    intro v hv
    exact mem_sdiff.mpr ⟨ht (lt hv), fun e =>
      (mem_union.mp e).elim (mem_sdiff.mp (ha hv)).2 (fun u => y ⟨v,lt hv,u⟩)⟩
  · rintro (⟨T,ht,ct,cl⟩ | ⟨v,hv,T,ht,ct,cl⟩)
    · let F := fun v => W.filter (fun u => ¬G.Adj v u)
      have cheap : ∀ v ∈ T, p * (F v).card < W.card := by
        intro v hv
        obtain ⟨vs,out⟩ := mem_sdiff.mp (ht hv)
        have vw : v ∉ W := fun e => out (mem_union_left _ e)
        apply lt_of_not_ge
        exact fun ge => out (mem_union_right _ (show v ∈ H from
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨vs,vw⟩,ge⟩))
      obtain ⟨x,hx,all⟩ := avoid_all W T F hp ct cheap
      have edge : ∀ y ∈ T, G.Adj x y := fun y hy => by_contra fun e =>
        all y hy (mem_filter.mpr ⟨hx,fun a => e a.symm⟩)
      have no : x ∉ T := fun e => (edge x e).ne rfl
      refine ⟨insert x T,insert_subset (sub hx) (ht.trans sdiff_subset),
        by rw [card_insert_of_notMem no,ct], ?_⟩
      rw [coe_insert]
      exact cl.insert (fun v hv _ => edge v hv)
    · have vs : v ∈ S := (mem_sdiff.mp (mem_filter.mp hv).1).1
      have no : v ∉ T := fun e => (mem_filter.mp (ht e)).2.ne rfl
      refine ⟨insert v T,insert_subset vs (ht.trans (filter_subset _ _)),
        by rw [card_insert_of_notMem no,ct], ?_⟩
      rw [coe_insert]
      exact cl.insert (fun x hx _ => (mem_filter.mp (ht hx)).2)

end TruthMines.Results.TuranSlice
