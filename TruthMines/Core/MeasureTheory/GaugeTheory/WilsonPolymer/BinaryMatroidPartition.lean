module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupportAlgebra
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryIncidence
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.ForestCumulants

/-! # Actual binary components of an even plaquette support

The multiplicative stabilizer of the native face parity kernel
partitions the original plaquettes into even components. The total
link surplus is the sum of internal surpluses and the excess number
of distinct component incidences on shared links.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]
variable (A : Finset (Plaquette4D L)) (hA : (1 : A → ZMod 2) ∈ binaryKernel A)

/-- Native components of the actual binary face kernel. -/
abbrev MatroidComponents := Components (binaryKernel A) hA

/-- The true original faces of one binary component. -/
def matroidPart (c : MatroidComponents A hA) : Finset (Plaquette4D L) := by
  classical
  exact A.filter (fun p => ∃ hp : p ∈ A,
    componentOf (binaryKernel A) hA ⟨p,hp⟩ = c)

omit [∀ i : Fin 4,NeZero (L i)] in
theorem mem_matroidPart {p : Plaquette4D L} {c : MatroidComponents A hA} :
    p ∈ matroidPart A hA c ↔ ∃ hp : p ∈ A,
      componentOf (binaryKernel A) hA ⟨p,hp⟩ = c := by
  classical
  simp only [matroidPart,mem_filter]
  exact ⟨And.right,fun h => ⟨h.choose,h⟩⟩

omit [∀ i : Fin 4,NeZero (L i)] in
theorem matroidPart_subset (c : MatroidComponents A hA) : matroidPart A hA c ⊆ A :=
  fun _ hp => ((mem_matroidPart A hA).mp hp).choose

omit [∀ i : Fin 4,NeZero (L i)] in
theorem matroidPart_nonempty (c : MatroidComponents A hA) : (matroidPart A hA c).Nonempty := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep c
  exact ⟨p.val,(mem_matroidPart A hA).mpr ⟨p.property,hp⟩⟩

omit [∀ i : Fin 4,NeZero (L i)] in
theorem matroidPart_disjoint {c d : MatroidComponents A hA} (hcd : c ≠ d) :
    Disjoint (matroidPart A hA c) (matroidPart A hA d) := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨hpA,hpc⟩ := (mem_matroidPart A hA).mp hp
  obtain ⟨hqA,hpd⟩ := (mem_matroidPart A hA).mp hq
  exact hcd (hpc.symm.trans hpd)

omit [∀ i : Fin 4,NeZero (L i)] in
theorem matroidParts_union :
    Finset.univ.biUnion (matroidPart A hA) = A := by
  classical
  ext p
  rw [mem_biUnion]
  constructor
  · rintro ⟨c,_,hp⟩
    exact matroidPart_subset A hA c hp
  · intro hp
    exact ⟨componentOf (binaryKernel A) hA ⟨p,hp⟩,mem_univ _,
      (mem_matroidPart A hA).mpr ⟨hp,rfl⟩⟩

omit [∀ i : Fin 4,NeZero (L i)] in
theorem sum_card_matroidParts :
    (∑ c : MatroidComponents A hA,(matroidPart A hA c).card) = A.card := by
  classical
  rw [← card_biUnion]
  · rw [matroidParts_union A hA]
  · intro c _ d _ hn
    exact matroidPart_disjoint A hA hn

omit [∀ i : Fin 4,NeZero (L i)] in
theorem faceMask_matroidPart (c : MatroidComponents A hA) :
    faceMask A (matroidPart A hA c) = componentIndicator (binaryKernel A) hA c := by
  classical
  funext p
  have he : p.val ∈ matroidPart A hA c ↔ componentOf (binaryKernel A) hA p = c := by
    constructor
    · rintro hp
      exact ((mem_matroidPart A hA).mp hp).choose_spec
    · intro hp
      exact (mem_matroidPart A hA).mpr ⟨p.property,hp⟩
  simp [faceMask,componentIndicator,he]

omit [∀ i : Fin 4,NeZero (L i)] in
/-- Each binary component separately has even link incidences. -/
theorem matroidPart_even (c : MatroidComponents A hA) :
    (1 : matroidPart A hA c → ZMod 2) ∈ binaryKernel (matroidPart A hA c) := by
  apply (one_mem_binaryKernel_iff _).mpr
  apply (faceMask_mem_binaryKernel_iff (matroidPart_subset A hA c)).mp
  rw [faceMask_matroidPart A hA c]
  exact componentIndicator_mem_kernel (binaryKernel A) hA c

omit [∀ i : Fin 4,NeZero (L i)] in
/-- Dimension of the binary stabilizer equals the number of actual
components. -/
theorem finrank_binaryStabilizer :
    Module.finrank (ZMod 2) (stabilizer (binaryKernel A) hA) =
      Fintype.card (MatroidComponents A hA) := finrank_stabilizer _ _

omit [∀ i : Fin 4,NeZero (L i)] in
/-- Actual component subkernels add up to the binary nullity. -/
theorem finrank_binaryKernel_eq_sum :
    Module.finrank (ZMod 2) (binaryKernel A) =
      ∑ c : MatroidComponents A hA,
        Module.finrank (ZMod 2) (componentKernel (binaryKernel A) hA c) :=
  finrank_kernel_eq_sum _ _

/-- The number of distinct components touching an actual link. -/
def linkComponentCount (e : Link4D L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun c : MatroidComponents A hA =>
    e ∈ occupiedLinks (matroidPart A hA c))).card

theorem occupiedLinks_matroidPart_subset (c : MatroidComponents A hA) :
    occupiedLinks (matroidPart A hA c) ⊆ occupiedLinks A :=
  fun _ he => by
    obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp he
    exact mem_occupiedLinks.mpr ⟨p,matroidPart_subset A hA c hp,i,hi⟩

theorem linkComponentCount_pos {e : Link4D L} (he : e ∈ occupiedLinks A) :
    0 < linkComponentCount A hA e := by
  classical
  obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp he
  let c := componentOf (binaryKernel A) hA ⟨p,hp⟩
  have hpc : p ∈ matroidPart A hA c := (mem_matroidPart A hA).mpr ⟨hp,rfl⟩
  exact card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,mem_occupiedLinks.mpr ⟨p,hpc,i,hi⟩⟩⟩

/-- The extra component incidences on shared links, counting each link
touching t distinct components exactly t−1 times. -/
def interComponentSurplus : ℕ :=
  ∑ e ∈ occupiedLinks A,(linkComponentCount A hA e-1)

theorem sum_matroidPart_link_card :
    (∑ c : MatroidComponents A hA,(occupiedLinks (matroidPart A hA c)).card) =
      ∑ e ∈ occupiedLinks A,linkComponentCount A hA e := by
  classical
  calc
    _ = ∑ c : MatroidComponents A hA, ∑ e ∈ occupiedLinks A,
        if e ∈ occupiedLinks (matroidPart A hA c) then 1 else 0 := by
      apply sum_congr rfl
      intro c _
      rw [← card_filter]
      congr 1
      ext e
      rw [mem_filter]
      exact ⟨fun he => ⟨occupiedLinks_matroidPart_subset A hA c he,he⟩,And.right⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      exact (card_filter _ _).symm

theorem occupiedLinks_card_le_twice_faces (hL : ∀ i,4 ≤ L i)
    (A : Finset (Plaquette4D L)) (hA : (1 : A → ZMod 2) ∈ binaryKernel A) :
    (occupiedLinks A).card ≤ 2*A.card := by
  have h : (∑ e ∈ occupiedLinks A,2) ≤ ∑ e ∈ occupiedLinks A,edgeMultiplicity A e := by
    apply sum_le_sum
    intro e he
    rcases evenMultiplicity_cases A hA he with h | h | h <;> omega
  rw [sum_const,smul_eq_mul,sum_edgeMultiplicity hL A] at h
  omega

theorem surplus_add_links_eq_twice_faces (hL : ∀ i,4 ≤ L i)
    (A : Finset (Plaquette4D L)) (hA : (1 : A → ZMod 2) ∈ binaryKernel A) :
    singularitySurplus A+(occupiedLinks A).card = 2*A.card := by
  unfold singularitySurplus
  exact Nat.sub_add_cancel (occupiedLinks_card_le_twice_faces hL A hA)

/-- Exact internal / inter-component surplus identity. -/
theorem singularitySurplus_eq_components (hL : ∀ i,4 ≤ L i) :
    singularitySurplus A =
      (∑ c : MatroidComponents A hA,singularitySurplus (matroidPart A hA c))+
        interComponentSurplus A hA := by
  have h0 := surplus_add_links_eq_twice_faces hL A hA
  have h1 : (∑ c : MatroidComponents A hA,
      (singularitySurplus (matroidPart A hA c)+(occupiedLinks (matroidPart A hA c)).card)) =
      ∑ c : MatroidComponents A hA,2*(matroidPart A hA c).card := by
    exact sum_congr rfl fun c _ => surplus_add_links_eq_twice_faces hL _
      (matroidPart_even A hA c)
  rw [sum_add_distrib,sum_matroidPart_link_card,← mul_sum,sum_card_matroidParts] at h1
  have h2 : interComponentSurplus A hA+(occupiedLinks A).card =
      ∑ e ∈ occupiedLinks A,linkComponentCount A hA e := by
    unfold interComponentSurplus
    rw [← show (∑ e ∈ occupiedLinks A,1) = (occupiedLinks A).card by simp,← sum_add_distrib]
    exact sum_congr rfl fun e he => Nat.sub_add_cancel (linkComponentCount_pos A hA he)
  omega

/-- Shared links of one genuine component and its complement. -/
def componentCut (c : MatroidComponents A hA) : Finset (Link4D L) :=
  occupiedLinks (matroidPart A hA c) ∩ occupiedLinks (A \ matroidPart A hA c)

theorem componentCut_card_ge_four (hL : ∀ i,4 ≤ L i) (β : ℝ)
    (hcount : 2 ≤ Fintype.card (MatroidComponents A hA))
    (hne : fundamentalCumulant β A ≠ 0) (c : MatroidComponents A hA) :
    4 ≤ (componentCut A hA c).card := by
  classical
  let : Nontrivial (MatroidComponents A hA) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨d,hd⟩ := exists_ne c
  obtain ⟨p,hp⟩ := matroidPart_nonempty A hA d
  have hn : p ∉ matroidPart A hA c :=
    fun hpc => Finset.disjoint_left.mp (matroidPart_disjoint A hA hd) hp hpc
  have hT : (A \ matroidPart A hA c).Nonempty :=
    ⟨p,mem_sdiff.mpr ⟨matroidPart_subset A hA d hp,hn⟩⟩
  have hu : matroidPart A hA c ∪ (A \ matroidPart A hA c) = A := by
    ext q
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hh => matroidPart_subset A hA c hh) And.left,
      fun h => by by_cases hh : q ∈ matroidPart A hA c
                  · exact Or.inl hh
                  · exact Or.inr ⟨h,hh⟩⟩
  unfold componentCut
  exact fundamentalCumulant_cut_card_ge_four hL β _ _ (matroidPart_nonempty A hA c)
    hT (by rw [disjoint_left]; intro p hp hq; exact (mem_sdiff.mp hq).2 hp) (by rwa [hu])

private theorem componentCut_subset (c : MatroidComponents A hA) :
    componentCut A hA c ⊆ occupiedLinks A :=
  fun _ h => occupiedLinks_matroidPart_subset A hA c (mem_inter.mp h).1

private theorem two_le_linkComponentCount_of_mem_cut (c : MatroidComponents A hA)
    {e : Link4D L} (he : e ∈ componentCut A hA c) :
    2 ≤ linkComponentCount A hA e := by
  classical
  obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp (mem_inter.mp he).2
  obtain ⟨hpA,hpc⟩ := mem_sdiff.mp hp
  let d := componentOf (binaryKernel A) hA ⟨p,hpA⟩
  have hpd : p ∈ matroidPart A hA d := (mem_matroidPart A hA).mpr ⟨hpA,rfl⟩
  have hdc : d ≠ c := fun h => hpc (h ▸ hpd)
  have hde : e ∈ occupiedLinks (matroidPart A hA d) := mem_occupiedLinks.mpr ⟨p,hpd,i,hi⟩
  unfold linkComponentCount
  have hsub : ({c,d} : Finset (MatroidComponents A hA)) ⊆
      Finset.univ.filter (fun c => e ∈ occupiedLinks (matroidPart A hA c)) := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp he).1⟩
    · exact mem_filter.mpr ⟨mem_univ _,hde⟩
  simpa [hdc.symm] using card_le_card hsub

private theorem count_componentCuts_le (e : Link4D L) :
    (Finset.univ.filter (fun c => e ∈ componentCut A hA c)).card ≤
      2*(linkComponentCount A hA e-1) := by
  classical
  by_cases h : 2 ≤ linkComponentCount A hA e
  · have hc : (Finset.univ.filter (fun c => e ∈ componentCut A hA c)).card ≤
        linkComponentCount A hA e := by
      apply card_le_card
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (mem_filter.mp hc).2).1⟩
    omega
  · have heq : (Finset.univ.filter (fun c => e ∈ componentCut A hA c)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact h (two_le_linkComponentCount_of_mem_cut A hA c (mem_filter.mp hc).2)
    simp [heq]

/-- Nonzero native fundamental cumulants force at least two shared-link
surplus units per component whenever there is more than one component. -/
theorem interComponentSurplus_ge_two_components (hL : ∀ i,4 ≤ L i) (β : ℝ)
    (hcount : 2 ≤ Fintype.card (MatroidComponents A hA))
    (hne : fundamentalCumulant β A ≠ 0) :
    2*Fintype.card (MatroidComponents A hA) ≤ interComponentSurplus A hA := by
  classical
  have hlo : (∑ c : MatroidComponents A hA,4) ≤
      ∑ c : MatroidComponents A hA,(componentCut A hA c).card :=
    sum_le_sum fun c _ => componentCut_card_ge_four A hA hL β hcount hne c
  have hswap : (∑ c : MatroidComponents A hA,(componentCut A hA c).card) =
      ∑ e ∈ occupiedLinks A,(Finset.univ.filter (fun c => e ∈ componentCut A hA c)).card := by
    calc
      _ = ∑ c : MatroidComponents A hA,∑ e ∈ occupiedLinks A,
          if e ∈ componentCut A hA c then 1 else 0 := by
        apply sum_congr rfl
        intro c _
        rw [← card_filter]
        congr 1
        ext e
        rw [mem_filter]
        exact ⟨fun he => ⟨componentCut_subset A hA c he,he⟩,And.right⟩
      _ = _ := by rw [sum_comm]; simp only [card_filter]
  rw [hswap,sum_const,smul_eq_mul,card_univ] at hlo
  have hhi : (∑ e ∈ occupiedLinks A,(Finset.univ.filter
      (fun c => e ∈ componentCut A hA c)).card) ≤
      ∑ e ∈ occupiedLinks A,2*(linkComponentCount A hA e-1) :=
    sum_le_sum fun e _ => count_componentCuts_le A hA e
  rw [← mul_sum] at hhi
  change _ ≤ 2*interComponentSurplus A hA at hhi
  omega

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
