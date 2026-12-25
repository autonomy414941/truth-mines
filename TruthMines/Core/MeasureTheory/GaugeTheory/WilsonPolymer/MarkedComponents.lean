module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.GrowthBound

/-! # Marked occupied components and the compatible background

An arbitrary occupied set has a unique part consisting of all
components which meet a specified root set, with the remaining
occupied vertices in the complement of the root set and the closed
neighborhood of this part. This exact finite decomposition is the
one needed to insert a local observable into the native Haar
expansion.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset SimpleGraph Set
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem unionPolymers_mono {I J : Finset (ConnectedPolymer G)} (h : I⊆J) :
    unionPolymers G I⊆unionPolymers G J := by
  intro p hp
  obtain ⟨P,hP,he⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨P,h hP,he⟩

private theorem unionPolymers_union (I J : Finset (ConnectedPolymer G)) :
    unionPolymers G (I∪J)=unionPolymers G I∪unionPolymers G J := by
  classical
  ext p
  simp only [unionPolymers,Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨P,h|h,hp⟩
    · exact Or.inl ⟨P,h,hp⟩
    · exact Or.inr ⟨P,h,hp⟩
  · rintro (⟨P,hP,hp⟩|⟨P,hP,hp⟩)
    · exact ⟨P,Or.inl hP,hp⟩
    · exact ⟨P,Or.inr hP,hp⟩

private theorem separated_mono {A B C D : Finset V}
    (h : separated G A B) (hC : C⊆A) (hD : D⊆B) :
    separated G C D := ⟨h.1.mono hC hD,fun p hp q hq=>h.2 p (hC hp) q (hD hq)⟩

private theorem component_subset {A : Finset V} {P : ConnectedPolymer G}
    (h : P∈connectedComponents G A) : P.val⊆A := by
  rw [←union_connectedComponents G A]
  exact polymer_subset_union G h

private theorem components_union_of_separated {B C : Finset V} (h : separated G B C) :
    connectedComponents G (B∪C)=connectedComponents G B∪connectedComponents G C := by
  classical
  let I := connectedComponents G B∪connectedComponents G C
  have hI : (incompatGraph G).IsIndepSet (I : Set (ConnectedPolymer G)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro P hP Q hQ hne
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hP) with hPB|hPC <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hQ) with hQB|hQC
    · have hi := connectedComponents_indep G B
      rw [SimpleGraph.isIndepSet_iff] at hi
      exact hi hPB hQB hne
    · exact fun he=>he.2 (separated_mono G h (component_subset G hPB) (component_subset G hQC))
    · exact fun he=>he.2 (separated_mono G (separated_symm G h)
        (component_subset G hPC) (component_subset G hQB))
    · have hi := connectedComponents_indep G C
      rw [SimpleGraph.isIndepSet_iff] at hi
      exact hi hPC hQC hne
  have hU : unionPolymers G I=B∪C := by
    dsimp [I]
    rw [unionPolymers_union,union_connectedComponents,union_connectedComponents]
  rw [←hU,connectedComponents_union G hI]

/-- Two supports are separated exactly when the second misses the
closed neighborhood of the first. -/
theorem separated_iff_disjoint_closedNeighbor {B C : Finset V} :
    separated G B C ↔ Disjoint (closedNeighborSet G B) C := by
  rw [separated,Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · rintro ⟨hD,hAdj⟩ c hc hC
    obtain ⟨b,hB,hc'⟩ := Finset.mem_biUnion.mp hc
    rcases Finset.mem_insert.mp hc' with hb|hadj
    · exact hD (hb.symm▸hB) hC
    · exact hAdj b hB c hC ((G.mem_neighborFinset b c).mp hadj)
  · intro h
    refine ⟨fun b hb hc=>h (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_insert_self _ _⟩) hc,?_⟩
    intro b hb c hc hadj
    exact h (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_insert_of_mem
      ((G.mem_neighborFinset b c).mpr hadj)⟩) hc

/-- All occupied supports whose every connected component meets the
marked root set. The empty support is included. -/
def markedSets (U R : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun B=>∀ P∈connectedComponents G B,¬Disjoint P.val R)

/-- Compatible remaining domain after reserving the marked components
and the root set. -/
def outsideDomain (U R B : Finset V) : Finset V :=
  U\(R∪closedNeighborSet G B)

private def selectedComponents (R A : Finset V) : Finset (ConnectedPolymer G) :=
  (connectedComponents G A).filter (fun P=>¬Disjoint P.val R)

private def otherComponents (R A : Finset V) : Finset (ConnectedPolymer G) :=
  (connectedComponents G A).filter (fun P=>Disjoint P.val R)

private def markedUnion (R A : Finset V) : Finset V :=
  unionPolymers G (selectedComponents G R A)

private def otherUnion (R A : Finset V) : Finset V :=
  unionPolymers G (otherComponents G R A)

private theorem component_selected (R A : Finset V) :
    connectedComponents G (markedUnion G R A)=selectedComponents G R A :=
  connectedComponents_union G ((connectedComponents_indep G A).mono
    (fun _ hp=>Finset.mem_filter.mp hp |>.1))

private theorem component_other (R A : Finset V) :
    connectedComponents G (otherUnion G R A)=otherComponents G R A :=
  connectedComponents_union G ((connectedComponents_indep G A).mono
    (fun _ hp=>Finset.mem_filter.mp hp |>.1))

private theorem selected_union_other (R A : Finset V) :
    selectedComponents G R A∪otherComponents G R A=connectedComponents G A := by
  classical
  ext P
  simp [selectedComponents,otherComponents,Finset.mem_union]
  tauto

private theorem marked_union_other (R A : Finset V) :
    markedUnion G R A∪otherUnion G R A=A := by
  rw [markedUnion,otherUnion,←unionPolymers_union,selected_union_other,union_connectedComponents]

private theorem marked_subset (R A : Finset V) : markedUnion G R A⊆A := by
  calc
    _⊆unionPolymers G (connectedComponents G A) :=
      unionPolymers_mono G (Finset.filter_subset _ _)
    _=A := union_connectedComponents G A

private theorem other_subset (R A : Finset V) : otherUnion G R A⊆A := by
  calc
    _⊆unionPolymers G (connectedComponents G A) :=
      unionPolymers_mono G (Finset.filter_subset _ _)
    _=A := union_connectedComponents G A

private theorem other_disjoint_root (R A : Finset V) : Disjoint R (otherUnion G R A) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨P,hP,hpP⟩ := Finset.mem_biUnion.mp hq
  exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hP).2 : Disjoint P.val R) hpP hp

private theorem separated_marked_other (R A : Finset V) :
    separated G (markedUnion G R A) (otherUnion G R A) := by
  have hs (p q : V) (hp : p∈markedUnion G R A) (hq : q∈otherUnion G R A) :
      ∃ P Q : ConnectedPolymer G, p∈P.val ∧ q∈Q.val ∧ separated G P.val Q.val := by
    obtain ⟨P,hP,hpP⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨Q,hQ,hqQ⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hP,hPR⟩ := Finset.mem_filter.mp hP
    obtain ⟨hQ,hQR⟩ := Finset.mem_filter.mp hQ
    have hne : P≠Q := fun he=>hPR (he.symm▸hQR)
    exact ⟨P,Q,hpP,hqQ,separated_of_indep G (connectedComponents_indep G A) hP hQ hne⟩
  refine ⟨Finset.disjoint_left.mpr fun p hp hq=>?_,fun p hp q hq hadj=>?_⟩
  · obtain ⟨P,Q,hP,hQ,hsep⟩ := hs p p hp hq
    exact Finset.disjoint_left.mp hsep.1 hP hQ
  · obtain ⟨P,Q,hP,hQ,hsep⟩ := hs p q hp hq
    exact hsep.2 p hP q hQ hadj

private theorem marked_mem {U R A : Finset V} (hA : A⊆U) :
    markedUnion G R A∈markedSets G U R := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((marked_subset G R A).trans hA),?_⟩
  rw [component_selected]
  exact fun _ hP=>(Finset.mem_filter.mp hP).2

private theorem other_mem {U R A : Finset V} (hA : A⊆U) :
    otherUnion G R A⊆outsideDomain G U R (markedUnion G R A) := by
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨hA (other_subset G R A hp),?_⟩
  rw [Finset.mem_union,not_or]
  exact ⟨fun h=>Finset.disjoint_left.mp (other_disjoint_root G R A) h hp,
    fun h=>Finset.disjoint_left.mp ((separated_iff_disjoint_closedNeighbor G).mp
      (separated_marked_other G R A)) h hp⟩

private theorem marked_of_union {U R B C : Finset V} (hB : B∈markedSets G U R)
    (hC : C⊆outsideDomain G U R B) :
    markedUnion G R (B∪C)=B ∧ otherUnion G R (B∪C)=C := by
  classical
  have hSep : separated G B C := (separated_iff_disjoint_closedNeighbor G).mpr
    (Finset.disjoint_left.mpr fun p hN hp=>(Finset.mem_sdiff.mp (hC hp)).2 (Finset.mem_union_right _ hN))
  have hR : Disjoint R C :=
    Finset.disjoint_left.mpr fun p hr hp=>(Finset.mem_sdiff.mp (hC hp)).2 (Finset.mem_union_left _ hr)
  have hBroot := (Finset.mem_filter.mp hB).2
  have hCroot (P : ConnectedPolymer G) (hP : P∈connectedComponents G C) : Disjoint P.val R :=
    hR.symm.mono_left (component_subset G hP)
  have hselect : selectedComponents G R (B∪C)=connectedComponents G B := by
    rw [selectedComponents,components_union_of_separated G hSep]
    ext P
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,hNon⟩
      · exact h
      · exact False.elim (hNon (hCroot P h))
    · exact fun h=>⟨Or.inl h,hBroot P h⟩
  have hother : otherComponents G R (B∪C)=connectedComponents G C := by
    rw [otherComponents,components_union_of_separated G hSep]
    ext P
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,hDis⟩
      · exact False.elim (hBroot P h hDis)
      · exact h
    · exact fun h=>⟨Or.inr h,hCroot P h⟩
  rw [markedUnion,otherUnion,hselect,hother,union_connectedComponents,union_connectedComponents]
  exact ⟨rfl,rfl⟩

/-- Exact decomposition of the occupied-set sum into the marked
components and an arbitrary occupied set in their compatible
outside domain. This is an equality, with no truncation. -/
theorem sum_occupied_marked {E : Type*} [AddCommMonoid E]
    (U R : Finset V) (w : Finset V→E) :
    ∑ A∈U.powerset,w A=∑ B∈markedSets G U R,∑ C∈(outsideDomain G U R B).powerset,w (B∪C) := by
  classical
  rw [Finset.sum_sigma' (σ:=fun _ : Finset V=>Finset V) (markedSets G U R)
    (fun B=>(outsideDomain G U R B).powerset) (fun B C=>w (B∪C))]
  refine Finset.sum_bij (fun A _=>⟨markedUnion G R A,otherUnion G R A⟩) ?_ ?_ ?_ ?_
  · intro A ha
    exact Finset.mem_sigma.mpr ⟨marked_mem G (Finset.mem_powerset.mp ha),
      Finset.mem_powerset.mpr (other_mem G (Finset.mem_powerset.mp ha))⟩
  · intro A ha A' ha' he
    have hB := congrArg (fun p : Σ _ : Finset V,Finset V=>p.1) he
    have hC := congrArg (fun p : Σ _ : Finset V,Finset V=>p.2) he
    change markedUnion G R A=markedUnion G R A' at hB
    change otherUnion G R A=otherUnion G R A' at hC
    rw [←marked_union_other G R A,←marked_union_other G R A',hB,hC]
  · intro p hp
    obtain ⟨hB,hC⟩ := Finset.mem_sigma.mp hp
    have hC := Finset.mem_powerset.mp hC
    have hBU := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have hCU : p.2⊆U := fun x hx=>(Finset.mem_sdiff.mp (hC hx)).1
    obtain ⟨h₁,h₂⟩ := marked_of_union G hB hC
    refine ⟨p.1∪p.2,Finset.mem_powerset.mpr (Finset.union_subset hBU hCU),?_⟩
    cases p
    simp [h₁,h₂]
  · intro A _
    rw [marked_union_other G R A]

private theorem card_component_sum (B : Finset V) :
    B.card=∑ P∈connectedComponents G B,P.val.card := by
  calc
    _=(unionPolymers G (connectedComponents G B)).card :=
      congrArg Finset.card (union_connectedComponents G B).symm
    _=_ := by
      rw [unionPolymers,Finset.card_biUnion]
      exact fun P hP Q hQ hne=>
        (separated_of_indep G (connectedComponents_indep G B) hP hQ hne).1

private def rootedFamily (R : Finset V) : Finset (ConnectedPolymer G) :=
  Finset.univ.filter (fun P=>¬Disjoint P.val R)

/-- A marked support is a distinct compatible family of rooted
components. Removing compatibility for an upper bound gives a
product of one-plus-weights and then the geometric rooted estimate. -/
theorem marked_weight_sum_le (D : ℕ) (hD : ∀ p,G.degree p≤D) (U R : Finset V)
    (q : ℝ) (hq : 0≤q) (hSmall : (D:ℝ)^2*q<1) :
    ∑ B∈markedSets G U R,q^B.card≤Real.exp ((R.card:ℝ)*(q/(1-(D:ℝ)^2*q))) := by
  classical
  let F := rootedFamily G R
  let I := (markedSets G U R).image (connectedComponents G)
  have hInj : Function.Injective (connectedComponents G) := fun B C h=>by
    rw [←union_connectedComponents G B,h,union_connectedComponents]
  have hIF : I⊆F.powerset := by
    intro J hJ
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hJ
    refine Finset.mem_powerset.mpr fun P hP=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact (Finset.mem_filter.mp hB).2 P hP
  have hRoot (P : ConnectedPolymer G) (hP : P∈F) : ∃ p∈R,p∈P.val := by
    have h := (Finset.mem_filter.mp hP).2
    rw [Finset.disjoint_left] at h
    push_neg at h
    obtain ⟨p,hp,hR⟩ := h
    exact ⟨p,hR,hp⟩
  calc
    _=∑ J∈I,∏ P∈J,q^P.val.card := by
      dsimp [I]
      rw [Finset.sum_image (fun _ _ _ _ h=>hInj h)]
      exact Finset.sum_congr rfl fun B _=>by
        rw [Finset.prod_pow_eq_pow_sum,←card_component_sum G B]
    _≤∑ J∈F.powerset,∏ P∈J,q^P.val.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hIF (fun J _ _=>Finset.prod_nonneg
        (fun P _=>pow_nonneg hq _))
    _=∏ P∈F,(1+q^P.val.card) := (Finset.prod_one_add (f:=fun P : ConnectedPolymer G=>q^P.val.card) F).symm
    _≤∏ P∈F,Real.exp (q^P.val.card) := by
      refine Finset.prod_le_prod₀ (fun P _=>by positivity) ?_
      intro P _
      linarith [Real.add_one_le_exp (q^P.val.card)]
    _=Real.exp (∑ P∈F,q^P.val.card) := by rw [Real.exp_sum]
    _≤_ := Real.exp_le_exp.mpr (weight_sum_le_of_touches G D hD F R hRoot q hq hSmall)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
