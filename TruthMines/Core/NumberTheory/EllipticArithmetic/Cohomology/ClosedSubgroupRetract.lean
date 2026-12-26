/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.InductionCosetDecomposition
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Order.Zorn

/-! Continuous transversals for closed subgroups of profinite groups.
The compactness-Zorn proof uses nested closed partial transversals and
finite-quotient refinement, rather than a countable inverse system.
Reference: Luis Ribes, Introduction to Profinite Groups, Proposition 1.4.2. -/

@[expose] public noncomputable section

open Set Function
open scoped Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]

set_option backward.isDefEq.respectTransparency false

private abbrev TransversalStage (G : Type u) [Group G] :=
  (Subgroup G)ᵒᵈ × (Set G)ᵒᵈ

private structure IsTransversalStage (H T : Subgroup G) (R : Set G) : Prop where
  le : T ≤ H
  closedSubgroup : IsClosed (T : Set G)
  closedSet : IsClosed R
  covers : ∀ x : G, ∃ y ∈ R, y*x⁻¹ ∈ H
  saturated : ∀ x ∈ R, ∀ t ∈ T, t*x ∈ R
  uniqueModulo : ∀ x ∈ R, ∀ y ∈ R, y*x⁻¹ ∈ H → y*x⁻¹ ∈ T

private theorem initialStage (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsTransversalStage H H (univ : Set G) where
  le := le_rfl
  closedSubgroup := hH
  closedSet := isClosed_univ
  covers x := ⟨x, mem_univ x, by simp⟩
  saturated := by simp
  uniqueModulo := by intros; assumption

private theorem stageChain (H : Subgroup G) (hH : IsClosed (H : Set G))
    (c : Set (TransversalStage G))
    (hc : ∀ p ∈ c, IsTransversalStage H p.1 p.2)
    (hchain : IsChain (· ≤ ·) c) (a : TransversalStage G) (ha : a ∈ c) :
    ∃ p : TransversalStage G, IsTransversalStage H p.1 p.2 ∧ ∀ q ∈ c, q ≤ p := by
  let T : Subgroup G := ⨅ p : c, (OrderDual.ofDual p.val.1 : Subgroup G)
  let R : Set G := ⋂ p : c, (p.val.2 : Set G)
  have hT : (T : Set G) = ⋂ p : c, ((OrderDual.ofDual p.val.1 : Subgroup G) : Set G) := by
    ext t
    simp [T]
  refine ⟨(T,R), ⟨?_,?_,?_,?_,?_,?_⟩, ?_⟩
  · exact le_trans (iInf_le _ (⟨a,ha⟩ : c)) (hc a ha).le
  · rw [hT]
    exact isClosed_iInter (fun p => (hc p.val p.property).closedSubgroup)
  · exact isClosed_iInter (fun p => (hc p.val p.property).closedSet)
  · intro x
    let F (p : c) : Set G := p.val.2 ∩ {y | y*x⁻¹ ∈ H}
    have hclosed (p : c) : IsClosed (F p) :=
      (hc p.val p.property).closedSet.inter (hH.preimage (continuous_id.mul continuous_const))
    let _ : Nonempty c := ⟨⟨a,ha⟩⟩
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      rcases hchain.total i.property j.property with hij | hji
      · exact ⟨j, fun y hy => ⟨hij.2 hy.1,hy.2⟩, subset_rfl⟩
      · exact ⟨i, subset_rfl, fun y hy => ⟨hji.2 hy.1,hy.2⟩⟩
    have hn (p : c) : (F p).Nonempty := by
      obtain ⟨y,hy,hyH⟩ := (hc p.val p.property).covers x
      exact ⟨y,hy,hyH⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hd hn
      (fun p => (hclosed p).isCompact) hclosed
    rw [mem_iInter] at hy
    exact ⟨y, mem_iInter.2 (fun p => (hy p).1), (hy ⟨a,ha⟩).2⟩
  · intro x hx t ht
    rw [mem_iInter] at hx ⊢
    have ht' : ∀ p : c, t ∈ (OrderDual.ofDual p.val.1 : Subgroup G) := Subgroup.mem_iInf.mp ht
    exact fun p => (hc p.val p.property).saturated x (hx p) t (ht' p)
  · intro x hx y hy hxy
    apply Subgroup.mem_iInf.mpr
    exact fun p => (hc p.val p.property).uniqueModulo x (mem_iInter.1 hx p)
      y (mem_iInter.1 hy p) hxy
  · intro q hq
    change T ≤ (OrderDual.ofDual q.1 : Subgroup G) ∧ R ⊆ (OrderDual.ofDual q.2 : Set G)
    exact ⟨iInf_le _ (⟨q,hq⟩ : c), iInter_subset _ (⟨q,hq⟩ : c)⟩

/-- Refinement of a closed stage by a finite quotient: choose one
image representative for each right coset of the image of T. -/
private theorem stageRefine (H T : Subgroup G) (R : Set G)
    (h : IsTransversalStage H T R) (U : OpenNormalSubgroup G) :
    ∃ R' ⊆ R, IsTransversalStage H (T ⊓ U.toSubgroup) R' := by
  let Q := G ⧸ U.toSubgroup
  let p := QuotientGroup.mk' U.toSubgroup
  let B : Subgroup Q := T.map p
  let P : Set G := {x | inductionCosetCoordinate B (p x) = 1}
  have hP : IsClosed P := by
    change IsClosed (p ⁻¹' {q : Q | inductionCosetCoordinate B q = 1})
    exact (isClosed_discrete _).preimage (show Continuous p from QuotientGroup.continuous_mk)
  refine ⟨R ∩ P, inter_subset_left, ⟨inf_le_left.trans h.le,
    h.closedSubgroup.inter U.toOpenSubgroup.isClosed, h.closedSet.inter hP, ?_,?_,?_⟩⟩
  · intro x
    obtain ⟨y,hy,hyH⟩ := h.covers x
    obtain ⟨t,ht,hpt⟩ := Subgroup.mem_map.mp ((inductionCosetCoordinate B (p y))⁻¹).property
    have ht' : (⟨p t,Subgroup.mem_map_of_mem p ht⟩ : B) = (inductionCosetCoordinate B (p y))⁻¹ :=
      Subtype.ext hpt
    have hcoord : inductionCosetCoordinate B (p (t*y)) = 1 := by
      rw [map_mul]
      change inductionCosetCoordinate B (((⟨p t,Subgroup.mem_map_of_mem p ht⟩ : B) : Q) * p y) = 1
      rw [inductionCosetCoordinate_mul, ht', inv_mul_cancel]
    refine ⟨t*y, ⟨h.saturated y hy t ht,hcoord⟩, ?_⟩
    rw [mul_assoc]
    exact H.mul_mem (h.le ht) hyH
  · intro x hx t ht
    refine ⟨h.saturated x hx.1 t ht.1,?_⟩
    change inductionCosetCoordinate B (p (t*x)) = 1
    have htq : p t = 1 := (QuotientGroup.eq_one_iff t).2 ht.2
    rw [map_mul, htq, one_mul]
    exact hx.2
  · intro x hx y hy hxy
    have ht : y*x⁻¹ ∈ T := h.uniqueModulo x hx.1 y hy.1 hxy
    refine ⟨ht, (QuotientGroup.eq_one_iff _).1 ?_⟩
    let t' : B := ⟨p (y*x⁻¹),Subgroup.mem_map_of_mem p ht⟩
    have hh : inductionCosetCoordinate B (p y) = t' * inductionCosetCoordinate B (p x) := by
      rw [← inductionCosetCoordinate_mul]
      change inductionCosetCoordinate B (p y) = inductionCosetCoordinate B (p (y*x⁻¹)*p x)
      rw [← map_mul, inv_mul_cancel_right]
    have hx' : inductionCosetCoordinate B (p x) = 1 := hx.2
    have hy' : inductionCosetCoordinate B (p y) = 1 := hy.2
    rw [hy',hx',mul_one] at hh
    exact congrArg Subtype.val hh.symm

/-- Every closed subgroup of an arbitrary profinite group has a
closed right transversal (one point of each orbit for left
multiplication by the subgroup). -/
theorem exists_closed_subgroup_transversal (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ R : Set G, IsClosed R ∧ ∀ x : G, ∃! y : G, y ∈ R ∧ y*x⁻¹ ∈ H := by
  let S : Set (TransversalStage G) := {p | IsTransversalStage H p.1 p.2}
  let p₀ : TransversalStage G := (H, univ)
  have hp₀ : p₀ ∈ S := initialStage H hH
  obtain ⟨m,hm₀,hmax⟩ := zorn_le_nonempty₀ S (fun c hcs hchain a ha => by
    obtain ⟨p,hp,hle⟩ := stageChain H hH c (fun q hq => hcs hq) hchain a ha
    exact ⟨p,hp,hle⟩) p₀ hp₀
  let T : Subgroup G := m.1
  let R : Set G := m.2
  have hm : IsTransversalStage H T R := hmax.1
  have hTU (U : OpenNormalSubgroup G) : T ≤ U.toSubgroup := by
    obtain ⟨R',hRR',hR'⟩ := stageRefine H T R hm U
    let T' : Subgroup G := T ⊓ U.toSubgroup
    let m' : TransversalStage G := (OrderDual.toDual T',OrderDual.toDual R')
    have hle : m ≤ m' := ⟨show T' ≤ T from inf_le_left,hRR'⟩
    have hm' : m' ∈ S := hR'
    have hrev : m' ≤ m := hmax.2 hm' hle
    have hTT' : T ≤ T' := hrev.1
    exact hTT'.trans inf_le_right
  have hTb : T ≤ ⊥ := by
    intro t ht
    change t = 1
    by_contra hne
    let O : Set G := {t}ᶜ
    have hO : IsOpen O := isClosed_singleton.isOpen_compl
    have h1 : (1:G) ∈ O := by simpa [O,ne_comm] using hne
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
    have htO : t ∈ O := hU (hTU U ht)
    exact htO rfl
  refine ⟨R,hm.closedSet,fun x => ?_⟩
  obtain ⟨y,hy,hyH⟩ := hm.covers x
  refine ⟨y,⟨hy,hyH⟩,fun z hz => ?_⟩
  have hzH : z*y⁻¹ ∈ H := by
    have hh : z*y⁻¹ = (z*x⁻¹)*(y*x⁻¹)⁻¹ := by simp [mul_inv_rev,mul_assoc]
    rw [hh]
    exact H.mul_mem hz.2 (H.inv_mem hyH)
  have he : z*y⁻¹ = 1 := hTb (hm.uniqueModulo y hy z hz.1 hzH)
  exact mul_inv_eq_one.mp he

/-- The subgroup factor of the closed transversal yields a genuine
continuous equivariant retract, normalized to be the identity on
the subgroup itself. -/
theorem exists_closed_subgroup_retract (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ r : C(G,H), (∀ (h : H) x, r ((h : G)*x) = h*r x) ∧ ∀ h : H, r h = h := by
  obtain ⟨R,hR,hfiber⟩ := exists_closed_subgroup_transversal H hH
  let F : H × R → G := fun z => (z.1 : G)*z.2
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      have hxy : (b.2 : G)*(a.2 : G)⁻¹ ∈ H := by
        change (a.1 : G)*a.2 = (b.1 : G)*b.2 at hab
        have hh : (b.2 : G)*(a.2 : G)⁻¹ = (b.1 : G)⁻¹*(a.1 : G) := by
          rw [← mul_left_cancel_iff (a := (b.1 : G))]
          rw [← mul_assoc, ← hab, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
        rw [hh]
        exact H.mul_mem (H.inv_mem b.1.property) a.1.property
      have ha : (a.2 : G) ∈ R ∧ (a.2 : G)*(a.2 : G)⁻¹ ∈ H := ⟨a.2.property,by simp⟩
      have hb : (b.2 : G) ∈ R ∧ (b.2 : G)*(a.2 : G)⁻¹ ∈ H := ⟨b.2.property,hxy⟩
      obtain ⟨z,hz,hu⟩ := hfiber (a.2 : G)
      have he : a.2 = b.2 := Subtype.ext ((hu _ ha).trans (hu _ hb).symm)
      change (a.1 : G)*a.2 = (b.1 : G)*b.2 at hab
      rw [he] at hab
      exact Prod.ext (Subtype.ext (mul_right_cancel hab)) he
    · intro x
      obtain ⟨y,hy,_⟩ := hfiber x
      refine ⟨(⟨x*y⁻¹, ?_⟩,⟨y,hy.1⟩), ?_⟩
      · simpa using H.inv_mem hy.2
      · change x*y⁻¹*y = x
        simp
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let _ : CompactSpace R := isCompact_iff_compactSpace.mp hR.isCompact
  let e₀ := Equiv.ofBijective F hF
  have he₀ : Continuous e₀ := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  let e := he₀.homeoOfEquivCompactToT2
  let r₀ : C(G,H) := ⟨fun x => (e.symm x).1,continuous_fst.comp e.symm.continuous⟩
  have he (z : H × R) : e z = (z.1 : G)*z.2 := rfl
  have hr₀ (h : H) (x : G) : r₀ ((h : G)*x) = h*r₀ x := by
    have hh : e (h*(e.symm x).1,(e.symm x).2) = (h : G)*x := by
      rw [he]
      change (h : G)*((e.symm x).1 : G)*(e.symm x).2 = _
      rw [mul_assoc, ← he, Homeomorph.apply_symm_apply]
    have hcoord := congrArg e.symm hh
    rw [Homeomorph.symm_apply_apply] at hcoord
    exact (congrArg Prod.fst hcoord).symm
  let r : C(G,H) := ⟨fun x => r₀ x*(r₀ 1)⁻¹, r₀.continuous.mul continuous_const⟩
  refine ⟨r,fun h x => ?_,fun h => ?_⟩
  · change r₀ ((h : G)*x)*(r₀ 1)⁻¹ = h*(r₀ x*(r₀ 1)⁻¹)
    rw [hr₀,mul_assoc]
  · change r₀ (h : G)*(r₀ 1)⁻¹ = h
    rw [← mul_one (h : G),hr₀,mul_assoc,mul_inv_cancel,mul_one]

/-- The ordinary topological quotient projection of a profinite
group by an arbitrary closed subgroup has a continuous section,
normalized at the identity coset. No normality is required. -/
theorem exists_closed_subgroup_quotient_section (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ s : C(G ⧸ H,G), (∀ q, (QuotientGroup.mk (s q) : G ⧸ H) = q) ∧
      s (QuotientGroup.mk 1) = 1 := by
  obtain ⟨r,hr,hrH⟩ := exists_closed_subgroup_retract H hH
  let f : G → G := fun x => x*(r x⁻¹ : G)
  have hf : Continuous f := continuous_id.mul
    (continuous_subtype_val.comp (r.continuous.comp continuous_inv))
  have heq (a b : G) (hab : QuotientGroup.leftRel H a b) : f a = f b := by
    let h : H := ⟨a⁻¹*b, QuotientGroup.leftRel_apply.1 hab⟩
    have hb : b = a*(h : G) := by simp [h]
    have hi : b⁻¹ = (h⁻¹ : H)*(a⁻¹ : G) := by rw [hb,mul_inv_rev]; rfl
    change a*(r a⁻¹ : G) = b*(r b⁻¹ : G)
    rw [hi,hr h⁻¹ a⁻¹,hb]
    change a*(r a⁻¹ : G) = a*(h : G)*((h : G)⁻¹*(r a⁻¹ : G))
    simp [mul_assoc]
  let s₀ : G ⧸ H → G := Quotient.lift f heq
  let s : C(G ⧸ H,G) := ⟨s₀,(QuotientGroup.isQuotientMap_mk H).continuous_iff.2 hf⟩
  refine ⟨s,fun q => ?_,?_⟩
  · induction q using Quotient.inductionOn with
    | _ a =>
      change (QuotientGroup.mk (a*(r a⁻¹ : G)) : G ⧸ H) = QuotientGroup.mk a
      symm
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.2
      simp
  · change (1:G)*(r (1:G)⁻¹ : G) = 1
    rw [inv_one,one_mul]
    exact congrArg Subtype.val (hrH 1)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
