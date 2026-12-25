module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.RootedWalk
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.PartitionFunction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Exact connected-occupied-set to polymer decomposition

Connected induced subsets of the link-neighbor face graph are the
polymers. Pairwise compatibility means disjointness and no cross edge.
Taking induced connected components and taking disjoint union are
inverse, with no spanning-tree or labelled enumeration surrogate.
This is the combinatorial identification needed by the actual Wilson
Haar partition expansion.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set SimpleGraph
open scoped BigOperators
open TruthMines.Core.Probability.StatMech

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A nonempty connected occupied vertex set, with its real induced graph. -/
abbrev ConnectedPolymer := {A : Finset V // (G.induce (A : Set V)).Connected}

noncomputable instance : Fintype (ConnectedPolymer G) := Fintype.ofFinite _

def separated (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a∈A,∀ b∈B,¬G.Adj a b

theorem separated_symm {A B : Finset V} (h : separated G A B) : separated G B A :=
  ⟨h.1.symm,fun b hb a ha hab=>h.2 a ha b hb hab.symm⟩

/-- The actual incompatibility graph; equal polymers are excluded by
independent sets as usual, and distinct neighboring or overlapping
polymers are adjacent. -/
def incompatGraph : SimpleGraph (ConnectedPolymer G) where
  Adj A B := A≠B ∧ ¬separated G A.val B.val
  symm := ⟨fun _ _ h=>⟨h.1.symm,fun h' =>h.2 (separated_symm G h')⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem separated_of_indep {I : Finset (ConnectedPolymer G)}
    (hI : (incompatGraph G).IsIndepSet (I : Set (ConnectedPolymer G)))
    {P Q : ConnectedPolymer G} (hP : P∈I) (hQ : Q∈I) (hne : P≠Q) :
    separated G P.val Q.val := by
  by_contra h
  rw [SimpleGraph.isIndepSet_iff] at hI
  exact hI hP hQ hne ⟨hne,h⟩

/-- The underlying (unlabelled) vertex set of one connected component
of the occupied induced graph. -/
def componentFaces (A : Finset V) (c : (G.induce (A : Set V)).ConnectedComponent) : Finset V := by
  classical
  exact ((Finset.univ : Finset A).filter (fun x=> (G.induce (A : Set V)).connectedComponentMk x=c)).image Subtype.val

theorem mem_componentFaces {A : Finset V} {c : (G.induce (A : Set V)).ConnectedComponent}
    {v : V} :
    v∈componentFaces G A c ↔ ∃ hv : v∈A,(G.induce (A : Set V)).connectedComponentMk ⟨v,hv⟩=c := by
  classical
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x.property,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨hv,hc⟩
    exact Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩

theorem componentFaces_subset {A : Finset V} (c : (G.induce (A : Set V)).ConnectedComponent) :
    componentFaces G A c⊆A :=
  fun _ hv=>(mem_componentFaces G).mp hv |>.choose

/-- A genuine component is connected as a subset of the original
vertex type, by transporting the canonical component graph. -/
theorem connected_componentFaces (A : Finset V) (c : (G.induce (A : Set V)).ConnectedComponent) :
    (G.induce (componentFaces G A c : Set V)).Connected := by
  let f : c.toSimpleGraph →g G.induce (componentFaces G A c : Set V) :=
    { toFun := fun x=>⟨x.val.val,(mem_componentFaces G).mpr ⟨x.val.property,x.property⟩⟩
      map_rel' := fun h=>h }
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨hx,hc⟩ := (mem_componentFaces G).mp x.property
    exact ⟨⟨⟨x.val,hx⟩,hc⟩,Subtype.ext rfl⟩
  exact c.connected_toSimpleGraph.map f hf

def componentPolymer (A : Finset V) (c : (G.induce (A : Set V)).ConnectedComponent) :
    ConnectedPolymer G :=
  ⟨componentFaces G A c,connected_componentFaces G A c⟩

def connectedComponents (A : Finset V) : Finset (ConnectedPolymer G) := by
  classical
  letI : Fintype (G.induce (A : Set V)).ConnectedComponent := Fintype.ofFinite _
  exact Finset.univ.image (componentPolymer G A)

theorem mem_connectedComponents {A : Finset V} {P : ConnectedPolymer G} :
    P∈connectedComponents G A ↔ ∃ c,componentPolymer G A c=P := by
  classical
  simp [connectedComponents]

theorem polymer_nonempty (P : ConnectedPolymer G) : P.val.Nonempty := by
  obtain ⟨p⟩ := P.property.nonempty
  exact ⟨p.val,p.property⟩

theorem componentPolymer_injective (A : Finset V) : Function.Injective (componentPolymer G A) := by
  intro c d h
  obtain ⟨p,hp⟩ := polymer_nonempty G (componentPolymer G A c)
  change p∈componentFaces G A c at hp
  have he := congrArg Subtype.val h
  have hp' : p∈componentFaces G A d := by
    change componentFaces G A c=componentFaces G A d at he
    rwa [←he]
  obtain ⟨ha,hc⟩ := (mem_componentFaces G).mp hp
  obtain ⟨hb,hd⟩ := (mem_componentFaces G).mp hp'
  exact hc.symm.trans hd

theorem separated_components {A : Finset V} {c d : (G.induce (A : Set V)).ConnectedComponent}
    (hne : c≠d) : separated G (componentFaces G A c) (componentFaces G A d) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro v hv hw
    obtain ⟨ha,hc⟩ := (mem_componentFaces G).mp hv
    obtain ⟨hb,hd⟩ := (mem_componentFaces G).mp hw
    exact hne (hc.symm.trans hd)
  · intro v hv w hw hadj
    obtain ⟨ha,hc⟩ := (mem_componentFaces G).mp hv
    obtain ⟨hb,hd⟩ := (mem_componentFaces G).mp hw
    have he : (G.induce (A : Set V)).connectedComponentMk ⟨v,ha⟩=
        (G.induce (A : Set V)).connectedComponentMk ⟨w,hb⟩ :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hne (hc.symm.trans (he.trans hd))

/-- The components of any occupied set are genuinely pairwise
compatible in the polymer incompatibility graph. -/
theorem connectedComponents_indep (A : Finset V) :
    (incompatGraph G).IsIndepSet (connectedComponents G A : Set (ConnectedPolymer G)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro P hP Q hQ hne
  obtain ⟨c,rfl⟩ := (mem_connectedComponents G).mp hP
  obtain ⟨d,rfl⟩ := (mem_connectedComponents G).mp hQ
  have hcd : c≠d := fun he=>hne (congrArg (componentPolymer G A) he)
  exact fun h=>h.2 (separated_components G hcd)

def unionPolymers (I : Finset (ConnectedPolymer G)) : Finset V := I.biUnion Subtype.val

theorem union_connectedComponents (A : Finset V) :
    unionPolymers G (connectedComponents G A)=A := by
  ext v
  constructor
  · intro hv
    obtain ⟨P,hP,hv'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨c,rfl⟩ := (mem_connectedComponents G).mp hP
    exact componentFaces_subset G c hv'
  · intro hv
    let c := (G.induce (A : Set V)).connectedComponentMk ⟨v,hv⟩
    exact Finset.mem_biUnion.mpr ⟨componentPolymer G A c,
      (mem_connectedComponents G).mpr ⟨c,rfl⟩,(mem_componentFaces G).mpr ⟨hv,rfl⟩⟩

theorem polymer_subset_union {I : Finset (ConnectedPolymer G)}
    {P : ConnectedPolymer G} (hp : P∈I) : P.val⊆unionPolymers G I :=
  fun _ hv=>Finset.mem_biUnion.mpr ⟨P,hp,hv⟩

/-- A polymer in a compatible family is exactly the connected component
of any one of its vertices in the occupied union. -/
theorem component_union_eq {I : Finset (ConnectedPolymer G)}
    (hI : (incompatGraph G).IsIndepSet (I : Set (ConnectedPolymer G)))
    {P : ConnectedPolymer G} (hp : P∈I) {p : V} (hpv : p∈P.val) :
    componentPolymer G (unionPolymers G I)
      ((G.induce (unionPolymers G I : Set V)).connectedComponentMk ⟨p,polymer_subset_union G hp hpv⟩)=P := by
  let A := unionPolymers G I
  let GA := G.induce (A : Set V)
  let root : A := ⟨p,polymer_subset_union G hp hpv⟩
  let c := GA.connectedComponentMk root
  let S : Set A := {x | x.val∈P.val}
  have closed (x : A) (hx : x∈S) (y : A) (hxy : GA.Adj x y) : y∈S := by
    have hv : y.val∈unionPolymers G I := y.property
    obtain ⟨Q,hQ,hvQ⟩ := Finset.mem_biUnion.mp hv
    by_cases he : P=Q
    · subst Q
      exact hvQ
    · exact False.elim ((separated_of_indep G hI hp hQ he).2 x.val hx y.val hvQ hxy)
  have included : componentFaces G A c⊆P.val := by
    intro v hv
    obtain ⟨hvA,hvC⟩ := (mem_componentFaces G).mp hv
    have hr : GA.Reachable root ⟨v,hvA⟩ := ConnectedComponent.exact hvC.symm
    exact hr.mem_subgraphVerts (H:=(⊤ : GA.Subgraph).induce S)
      (fun x hx y hxy=>⟨hx,closed x hx y hxy,hxy⟩) hpv
  have includes : P.val⊆componentFaces G A c := by
    intro v hv
    let f : G.induce (P.val : Set V) →g GA :=
      { toFun := fun x=>⟨x.val,polymer_subset_union G hp x.property⟩
        map_rel' := fun h=>h }
    have hr := (P.property.preconnected ⟨v,hv⟩ ⟨p,hpv⟩).map f
    exact (mem_componentFaces G).mpr ⟨polymer_subset_union G hp hv,ConnectedComponent.sound hr⟩
  apply Subtype.ext
  exact Finset.Subset.antisymm included includes

/-- The canonical component family of a compatible union is the
original family, including no duplicate or unlabelled multiplicity. -/
theorem connectedComponents_union {I : Finset (ConnectedPolymer G)}
    (hI : (incompatGraph G).IsIndepSet (I : Set (ConnectedPolymer G))) :
    connectedComponents G (unionPolymers G I)=I := by
  ext P
  constructor
  · intro hp
    obtain ⟨c,rfl⟩ := (mem_connectedComponents G).mp hp
    obtain ⟨v,hv⟩ := polymer_nonempty G (componentPolymer G (unionPolymers G I) c)
    obtain ⟨hvA,hvc⟩ := (mem_componentFaces G).mp hv
    obtain ⟨Q,hQ,hvQ⟩ := Finset.mem_biUnion.mp hvA
    have he := component_union_eq G hI hQ hvQ
    rw [hvc] at he
    exact he.symm ▸ hQ
  · intro hp
    obtain ⟨v,hv⟩ := polymer_nonempty G P
    exact (mem_connectedComponents G).mpr ⟨_,component_union_eq G hI hp hv⟩

/-- Restriction to a finite occupied domain selects exactly the polymers
whose support is contained in that domain. -/
def polymersIn (A : Finset V) : Finset (ConnectedPolymer G) :=
  Finset.univ.filter (fun P=>P.val⊆A)

theorem unionPolymers_subset {I : Finset (ConnectedPolymer G)} {A : Finset V} :
    unionPolymers G I⊆A ↔ I⊆polymersIn G A := by
  constructor
  · intro h P hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(polymer_subset_union G hp).trans h⟩
  · intro h v hv
    obtain ⟨P,hP,hvP⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp (h hP)).2 hvP

/-- The occupied-set expansion, once weights factor over the actual
connected components, is exactly the existing compatible polymer
partition on those connected subsets. -/
theorem sum_occupied_eq_polymerPartition {R : Type*} [CommSemiring R]
    (A : Finset V) (w : Finset V→R)
    (hw : ∀ B,w B=∏ P∈connectedComponents G B,w P.val) :
    ∑ B∈A.powerset,w B=polymerPartition (incompatGraph G) (polymersIn G A) (fun P=>w P.val) := by
  classical
  letI : DecidableEq (ConnectedPolymer G) := fun a b=>Classical.propDecidable (a=b)
  letI : DecidableRel (incompatGraph G).Adj := fun a b=>Classical.propDecidable ((incompatGraph G).Adj a b)
  rw [polymerPartition]
  refine Finset.sum_bij (fun B _=>connectedComponents G B) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr ?_,connectedComponents_indep G B⟩
    rw [←unionPolymers_subset,union_connectedComponents]
    exact Finset.mem_powerset.mp hB
  · intro B hB C hC hEq
    rw [←union_connectedComponents G B,hEq,union_connectedComponents]
  · intro I hI
    rw [Finset.mem_filter] at hI
    obtain ⟨hSub,hInd⟩ := hI
    exact ⟨unionPolymers G I,Finset.mem_powerset.mpr ((unionPolymers_subset G).mpr (Finset.mem_powerset.mp hSub)),
      connectedComponents_union G hInd⟩
  · intro B hB
    exact hw B

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
