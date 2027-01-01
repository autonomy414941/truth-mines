/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalBasis
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Data.List.Perm.Basic
/-! # Choosing a first equation of a local regular zero locus

The conormal basis of a regular ideal shows that every generator of any
equally short generating tuple is primitive. It can thus replace a member
of a regular generating sequence using a unit pivot. No regularity of the
ambient local ring, residue-field infinitude, or reducedness is used. -/
@[expose] public noncomputable section
open Module Submodule IsLocalRing RingTheory.Sequence
open scoped Pointwise
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularZeroGenerators
open NormalDeformation
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem properIdeal (rs : List R) (hr : RingTheory.Sequence.IsRegular R rs) : Ideal.ofList rs ≠ ⊤ := by
  intro e
  exact hr.top_ne_smul (by rw [e]; simp)

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem primitive (rs : List R) (hr : RingTheory.Sequence.IsRegular R rs)
    {n : ℕ} (eqn : rs.length=n) (v : Fin n → Ideal.ofList rs)
    (hv : Ideal.span (Set.range (fun i ↦ (v i).val)) = Ideal.ofList rs) (j : Fin n) :
    ∃ L : Ideal.ofList rs →ₗ[R] R ⧸ Ideal.ofList rs, L (v j) = 1 := by
  classical
  let I := Ideal.ofList rs
  let B := R ⧸ I
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (properIdeal rs hr)
  let old := regularSequenceConormalBasis rs hr.toIsWeaklyRegular
  let w := fun i : Fin n ↦ I.toCotangent (v i)
  have hs : ⊤ ≤ Submodule.span B (Set.range w) := (cotangent_span_of_generators I v hv).ge
  have hc : Fintype.card (Fin n) = finrank B I.Cotangent := by
    rw [finrank_eq_card_basis old]; simp [eqn]
  let b := basisOfTopLeSpanOfCardEqFinrank w hs hc
  have eval : b j = w j := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank w hs hc) j
  refine ⟨((b.coord j).restrictScalars R).comp I.toCotangent,?_⟩
  change b.coord j (w j) = 1
  rw [← eval]; simp

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem generatorValues_span (rs : List R) :
    Submodule.span R (Set.range rs.get) = Ideal.ofList rs := by
  apply congrArg (Submodule.span R)
  ext x
  exact ⟨fun ⟨i,hi⟩ ↦ hi ▸ List.get_mem rs i,fun h ↦ by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,hi⟩,e⟩⟩

omit [IsNoetherianRing R] in
private theorem exists_unit_pivot (rs : List R) (hr : RingTheory.Sequence.IsRegular R rs)
    (a : Ideal.ofList rs) (L : Ideal.ofList rs →ₗ[R] R ⧸ Ideal.ofList rs) (hL : L a = 1) :
    ∃ (c : Fin rs.length → R) (i : Fin rs.length), IsUnit (c i) ∧
      ∑ j : Fin rs.length, c j * rs.get j = a.val := by
  classical
  let I := Ideal.ofList rs
  let g (i : Fin rs.length) : I := ⟨rs.get i,Ideal.subset_span (List.get_mem rs i)⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show a.val ∈ Submodule.span R (Set.range rs.get) by rw [generatorValues_span]; exact a.prop)
  have eq : ∑ j, c j • g j = a := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using hc
  have hmax : I ≤ maximalIdeal R := le_maximalIdeal (properIdeal rs hr)
  let q := Ideal.Quotient.factor hmax
  have ex : ∃ i,IsUnit (c i) := by
    by_contra! hn
    have hzero (j : Fin rs.length) : q (L (c j • g j)) = 0 := by
      rw [map_smul]
      change q (Ideal.Quotient.mk I (c j) * L (g j)) = 0
      rw [map_mul,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem.mpr (hn j : c j ∈ maximalIdeal R),zero_mul]
    have H := congrArg q (congrArg L eq)
    simp only [map_sum,hL,map_one,hzero,Finset.sum_const_zero] at H
    exact zero_ne_one H
  obtain ⟨i,hi⟩ := ex
  exact ⟨c,i,hi,hc⟩


omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem ideal_perm {a b : List R} (h : a.Perm b) : Ideal.ofList a = Ideal.ofList b := by
  apply congrArg Ideal.span; ext x; exact h.mem_iff

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem span_replace (J : Ideal R) (a b u : R) (hu : IsUnit u)
    (he : Ideal.Quotient.mk J a=Ideal.Quotient.mk J (u*b)) :
    Ideal.span {a} ⊔ J = Ideal.span {b} ⊔ J := by
  have hz := Ideal.Quotient.eq.mp he
  apply le_antisymm
  · apply sup_le _ le_sup_right
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hb : b ∈ Ideal.span {b} ⊔ J  := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    have hd : a-u*b ∈ Ideal.span {b} ⊔ J := Submodule.mem_sup_right hz
    simpa only [sub_add_cancel] using (Ideal.span {b} ⊔ J).add_mem hd ((Ideal.span {b} ⊔ J).mul_mem_left u hb)
  · apply sup_le _ le_sup_right
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have ha : a ∈ Ideal.span {a} ⊔ J  := Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
    have hd : a-u*b ∈ Ideal.span {a} ⊔ J := Submodule.mem_sup_right hz
    have hub : u*b ∈ Ideal.span {a} ⊔ J := by simpa only [sub_sub_cancel] using (Ideal.span {a} ⊔ J).sub_mem ha hd
    obtain ⟨v,rfl⟩ := hu
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using (Ideal.span {a} ⊔ J).mul_mem_left (↑v⁻¹:R) hub

/-- A primitive local equation extends to a generating regular sequence of
the prescribed length; the remaining generators are selected from the
original regular tuple, not assumed independently to be regular. -/
theorem complete_at_generator (rs : List R) (hr : RingTheory.Sequence.IsRegular R rs)
    {n : ℕ} (eqn : rs.length=n) (v : Fin n → Ideal.ofList rs)
    (hv : Ideal.span (Set.range fun i ↦ (v i).val) = Ideal.ofList rs) (j : Fin n) :
    ∃ t : List R, t.length+1=n ∧ RingTheory.Sequence.IsRegular R ((v j).val::t) ∧
      Ideal.ofList ((v j).val::t) = Ideal.ofList rs := by
  classical
  obtain ⟨L,hL⟩ := primitive rs hr eqn v hv j
  obtain ⟨c,i,hu,hs⟩ := exists_unit_pivot rs hr (v j) L hL
  let t := rs.eraseIdx i.val
  let J := Ideal.ofList t
  let b := rs.get i
  let a := (v j).val
  have perm : (b::t).Perm rs := List.getElem_cons_eraseIdx_perm i.isLt
  have eq : Ideal.Quotient.mk J a = Ideal.Quotient.mk J (c i * b) := by
    rw [show a = ∑ k, c k * rs.get k from hs.symm,map_sum,Finset.sum_eq_single i]
    · intro k _ hk
      have hm : rs.get k ∈ t := List.mem_eraseIdx_iff_getElem.mpr ⟨k.val,k.isLt,Fin.val_ne_of_ne hk,rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left _ (Ideal.subset_span hm))
    · simp
  have eI : Ideal.ofList (a::t) = Ideal.ofList rs := by
    rw [←ideal_perm perm,Ideal.ofList_cons,Ideal.ofList_cons]
    exact span_replace J a b (c i) hu eq
  have hp := perm.symm.trans (List.perm_append_singleton b t).symm
  have old := IsLocalRing.isRegular_of_perm hr hp
  have := (isWeaklyRegular_append_iff' R t [b]).mp old.toIsWeaklyRegular
  obtain ⟨hrest,hb⟩ := this
  let N := R ⧸ (Ideal.ofList t • (⊤ : Ideal R))
  change IsWeaklyRegular N ([b].map (Ideal.Quotient.mk J)) at hb
  rw [List.map_singleton,isWeaklyRegular_singleton_iff] at hb
  have ha : IsSMulRegular N (Ideal.Quotient.mk J a) := by
    rw [eq,map_mul]
    exact ((hu.map (Ideal.Quotient.mk J)).isSMulRegular (M:=N)).smul hb
  have hw : IsWeaklyRegular R (t++[a]) := by
    apply (isWeaklyRegular_append_iff' R t [a]).mpr
    exact ⟨hrest,by simpa only [List.map_singleton,isWeaklyRegular_singleton_iff] using ha⟩
  have proper : Ideal.ofList (t++[a]) ≠ ⊤ := by
    rw [ideal_perm (List.perm_append_singleton a t),eI]
    exact properIdeal rs hr
  have hfinal : RingTheory.Sequence.IsRegular R (t++[a]) :=
    ⟨hw,by simpa using proper.symm⟩
  exact ⟨t,(List.length_eraseIdx_add_one i.isLt).trans eqn,
    IsLocalRing.isRegular_of_perm hfinal (List.perm_append_singleton a t),eI⟩

/-- In the hypersurface stalk defined by one member of a generating frame,
the image of the whole zero ideal is generated by a regular sequence with
one fewer entry. The quotient ring may be specified by an actual stalk map. -/
theorem regular_on_hypersurface {T : Type*} [CommRing T] (f : R →+* T) (hf : Function.Surjective f)
    (rs : List R) (hr : RingTheory.Sequence.IsRegular R rs) {n : ℕ} (eqn : rs.length=n+1)
    (v : Fin (n+1) → Ideal.ofList rs) (hv : Ideal.span (Set.range fun i ↦ (v i).val)=Ideal.ofList rs)
    (j : Fin (n+1)) (hk : RingHom.ker f=Ideal.span {(v j).val}) :
    ∃ l : List T, l.length=n ∧ RingTheory.Sequence.IsRegular T l ∧ Ideal.ofList l=(Ideal.ofList rs).map f := by
  obtain ⟨t,ht,reg,eI⟩ := complete_at_generator rs hr eqn v hv j
  let a := (v j).val
  have kill : f a = 0 := by
    apply RingHom.mem_ker.mp
    rw [hk]; exact Ideal.mem_span_singleton_self _
  let J : Ideal R := a • (⊤ : Ideal R)
  have hJ : J=RingHom.ker f := by rw [hk]; simp [J,←Submodule.ideal_span_singleton_smul,a]
  let e := (Ideal.quotEquivOfEq hJ).trans (RingHom.quotientKerEquivOfSurjective hf)
  have em (x : R) : e (Ideal.Quotient.mk J x) = f x := rfl
  have h0 := ((isRegular_cons_iff R a t).mp reg).2
  have equiv : RingTheory.Sequence.IsRegular (QuotSMulTop a R) t ↔ RingTheory.Sequence.IsRegular T (t.map f) := by
    apply e.toAddEquiv.isRegular_congr
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro c hc x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I:=J) x
    change e (Ideal.Quotient.mk J (c*y))=f c * e (Ideal.Quotient.mk J y)
    rw [em,em,map_mul]
  refine ⟨t.map f,by simp only [List.length_map]; omega,equiv.mp h0,?_⟩
  rw [← eI,Ideal.map_ofList,List.map_cons,Ideal.ofList_cons,kill]
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularZeroGenerators
