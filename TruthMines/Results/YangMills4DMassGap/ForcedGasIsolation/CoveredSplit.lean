/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.MandatoryCoverPolynomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Exact forced-core and residual-gas partition

A mandatory-cover family is split by actual intersection with the bad
sites. Its bad-meeting part already covers the bad sites, and the
remaining independent family has supports outside the union of that
part. The split is a bijection, including empty families.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

open Finset
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Core.Probability.StatMech

variable {P X R : Type*} [DecidableEq X]

/-- Genuine independent families of nonempty polymers covering the bad set. -/
def coverFamilies (polymers : Finset P) (support : P → Finset X) (bad : Finset X) :
    Finset (Finset P) := by
  classical
  exact polymers.powerset.filter (fun F =>
    (supportGraph support).IsIndepSet (F : Set P) ∧ bad ⊆ covered support F)

/-- The members of a family meeting the bad set. -/
def meetingPart (support : P → Finset X) (bad : Finset X) (F : Finset P) : Finset P := by
  classical
  exact F.filter (fun p => ¬Disjoint (support p) bad)

/-- The mandatory core: every selected polymer meets the bad set. -/
def forcedCores (polymers : Finset P) (support : P → Finset X) (bad : Finset X) :
    Finset (Finset P) := by
  classical
  exact (coverFamilies polymers support bad).filter (fun F => ∀ p ∈ F, ¬Disjoint (support p) bad)

/-- Polymers entirely outside the union of the fixed core. -/
def available (polymers : Finset P) (support : P → Finset X) (F : Finset P) : Finset P := by
  classical
  exact polymers.filter (fun p => Disjoint (support p) (covered support F))

/-- Independent residual families. -/
def residualFamilies (polymers : Finset P) (support : P → Finset X) (F : Finset P) :
    Finset (Finset P) := by
  classical
  exact (available polymers support F).powerset.filter
    (fun G => (supportGraph support).IsIndepSet (G : Set P))

theorem mem_coverFamilies {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F : Finset P} :
    F ∈ coverFamilies polymers support bad ↔ F ⊆ polymers ∧
      (supportGraph support).IsIndepSet (F : Set P) ∧ bad ⊆ covered support F := by
  classical
  simp [coverFamilies]

theorem mem_forcedCores {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F : Finset P} :
    F ∈ forcedCores polymers support bad ↔
      F ∈ coverFamilies polymers support bad ∧ ∀ p ∈ F, ¬Disjoint (support p) bad := by
  classical
  simp [forcedCores]

theorem mem_residualFamilies {polymers : Finset P} {support : P → Finset X}
    {F G : Finset P} :
    G ∈ residualFamilies polymers support F ↔ G ⊆ polymers ∧
      (supportGraph support).IsIndepSet (G : Set P) ∧
        ∀ p ∈ G, Disjoint (support p) (covered support F) := by
  classical
  simp only [residualFamilies, mem_filter, mem_powerset, available, subset_iff, mem_filter]
  constructor
  · rintro ⟨hs,hi⟩
    exact ⟨fun p hp => (hs hp).1,hi,fun p hp => (hs hp).2⟩
  · rintro ⟨hs,hi,hd⟩
    exact ⟨fun p hp => ⟨hs hp,hd p hp⟩,hi⟩

theorem meetingPart_mem_forcedCores {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F : Finset P} (hF : F ∈ coverFamilies polymers support bad) :
    meetingPart support bad F ∈ forcedCores polymers support bad := by
  classical
  obtain ⟨hsub,hind,hcov⟩ := mem_coverFamilies.mp hF
  have hm : meetingPart support bad F ⊆ F := filter_subset _ _
  refine mem_forcedCores.mpr ⟨mem_coverFamilies.mpr ⟨hm.trans hsub,hind.mono hm,?_⟩,?_⟩
  · intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp (hcov hx)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,fun hd => disjoint_left.mp hd hxp hx⟩,hxp⟩
  · intro p hp
    exact (mem_filter.mp hp).2

/-- Disjointness of different members is precisely the native
incompatibility predicate. -/
theorem support_disjoint_of_indep {support : P → Finset X} {F : Finset P}
    (hF : (supportGraph support).IsIndepSet (F : Set P))
    {p q : P} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) :
    Disjoint (support p) (support q) := by
  rw [SimpleGraph.isIndepSet_iff] at hF
  by_contra hd
  exact hF hp hq hne ⟨hne,hd⟩

open Classical in
theorem residual_part_mem {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F : Finset P} (hF : F ∈ coverFamilies polymers support bad) :
    F \ meetingPart support bad F ∈ residualFamilies polymers support (meetingPart support bad F) := by
  classical
  obtain ⟨hsub,hind,_⟩ := mem_coverFamilies.mp hF
  refine mem_residualFamilies.mpr ⟨sdiff_subset.trans hsub,hind.mono sdiff_subset,?_⟩
  intro p hp
  obtain ⟨hpF,hpn⟩ := mem_sdiff.mp hp
  refine disjoint_left.mpr fun x hxp hx => ?_
  obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (support_disjoint_of_indep hind hpF (mem_filter.mp hq).1
    (fun e => hpn (e ▸ hq))) hxp hxq

theorem core_residual_disjoint {support : P → Finset X} {F G : Finset P}
    (hn : ∀ p, (support p).Nonempty)
    (hG : ∀ p ∈ G, Disjoint (support p) (covered support F)) :
    Disjoint F G := by
  classical
  refine disjoint_left.mpr fun p hpF hpG => ?_
  obtain ⟨x,hx⟩ := hn p
  exact disjoint_left.mp (hG p hpG) hx (mem_biUnion.mpr ⟨p,hpF,hx⟩)

open Classical in
theorem core_residual_union_mem {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F G : Finset P} (hF : F ∈ forcedCores polymers support bad)
    (hG : G ∈ residualFamilies polymers support F) :
    F ∪ G ∈ coverFamilies polymers support bad := by
  classical
  obtain ⟨hsubF,hindF,hcov⟩ := mem_coverFamilies.mp (mem_forcedCores.mp hF).1
  obtain ⟨hsubG,hindG,hdis⟩ := mem_residualFamilies.mp hG
  refine mem_coverFamilies.mpr ⟨union_subset hsubF hsubG,?_,?_⟩
  · rw [SimpleGraph.isIndepSet_iff] at hindF hindG ⊢
    intro p hp q hq hne hadj
    rcases mem_union.mp hp with hpF|hpG <;> rcases mem_union.mp hq with hqF|hqG
    · exact hindF hpF hqF hne hadj
    · exact hadj.2 (disjoint_left.mpr fun x hxp hxq =>
        disjoint_left.mp (hdis q hqG) hxq (mem_biUnion.mpr ⟨p,hpF,hxp⟩))
    · exact hadj.2 (disjoint_left.mpr fun x hxp hxq =>
        disjoint_left.mp (hdis p hpG) hxp (mem_biUnion.mpr ⟨q,hqF,hxq⟩))
    · exact hindG hpG hqG hne hadj
  · intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp (hcov hx)
    exact mem_biUnion.mpr ⟨p,mem_union_left _ hp,hxp⟩

open Classical in
theorem meetingPart_union_eq {polymers : Finset P} {support : P → Finset X}
    {bad : Finset X} {F G : Finset P} (hF : F ∈ forcedCores polymers support bad)
    (hG : G ∈ residualFamilies polymers support F) :
    meetingPart support bad (F ∪ G) = F := by
  classical
  obtain ⟨hFc,hmeet⟩ := mem_forcedCores.mp hF
  have hcov := (mem_coverFamilies.mp hFc).2.2
  have hdis := (mem_residualFamilies.mp hG).2.2
  ext p
  simp only [meetingPart,mem_filter,mem_union]
  constructor
  · rintro ⟨hp|hp,hpmeet⟩
    · exact hp
    · exact (hpmeet (disjoint_left.mpr fun x hxp hxb =>
        disjoint_left.mp (hdis p hp) hxp (hcov hxb))).elim
  · intro hp
    exact ⟨Or.inl hp,hmeet p hp⟩

/-- The actual forced-gas splitting identity. Each core contributes its
weights times the unrestricted partition on the actual available polymers. -/
theorem mandatoryGas_split [CommRing R] (polymers : Finset P) (support : P → Finset X)
    (bad : Finset X) (K : P → R) (hn : ∀ p, (support p).Nonempty) :
    mandatoryGas polymers support bad K =
      ∑ F ∈ forcedCores polymers support bad,
        (∏ p ∈ F, K p) * polymerPartition (supportGraph support) (available polymers support F) K := by
  classical
  change (∑ F ∈ coverFamilies polymers support bad, ∏ p ∈ F, K p) = _
  have hprod (F : Finset P) :
      (∏ p ∈ F, K p) * polymerPartition (supportGraph support) (available polymers support F) K =
        ∑ G ∈ residualFamilies polymers support F, (∏ p ∈ F,K p) * ∏ p ∈ G,K p := by
    rw [polymerPartition,mul_sum]
    rfl
  simp_rw [hprod]
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hF,hG⟩ := mem_sigma.mp hx
    exact core_residual_union_mem hF hG
  · intro x hx y hy he
    obtain ⟨hxF,hxG⟩ := mem_sigma.mp hx
    obtain ⟨hyF,hyG⟩ := mem_sigma.mp hy
    have h₁ := meetingPart_union_eq hxF hxG
    have h₂ := meetingPart_union_eq hyF hyG
    rw [he,h₂] at h₁
    have hdisx := core_residual_disjoint hn (mem_residualFamilies.mp hxG).2.2
    have hdisy := core_residual_disjoint hn (mem_residualFamilies.mp hyG).2.2
    have hrestx : (x.1 ∪ x.2) \ x.1 = x.2 := by
      rw [union_sdiff_distrib,Finset.sdiff_self,empty_union,Finset.sdiff_eq_self_iff_disjoint]
      exact hdisx.symm
    have hresty : (y.1 ∪ y.2) \ y.1 = y.2 := by
      rw [union_sdiff_distrib,Finset.sdiff_self,empty_union,Finset.sdiff_eq_self_iff_disjoint]
      exact hdisy.symm
    have heq2 : x.2 = y.2 := by rw [← hrestx,he,← h₁,hresty]
    cases x; cases y
    simp_all
  · intro F hF
    refine ⟨⟨meetingPart support bad F,F \ meetingPart support bad F⟩,
      mem_sigma.mpr ⟨meetingPart_mem_forcedCores hF,residual_part_mem hF⟩,?_⟩
    change meetingPart support bad F ∪ (F \ meetingPart support bad F) = F
    exact union_sdiff_of_subset (filter_subset _ _)
  · intro x hx
    have hd := core_residual_disjoint hn (mem_residualFamilies.mp (mem_sigma.mp hx).2).2.2
    exact (prod_union hd).symm

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
