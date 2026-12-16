import TruthMines.AffinePartitionHardness.Optimum

set_option autoImplicit false

namespace AffinePartitionConstruction
open AffinePartitionIncidence AffinePartitionGeometry AffinePartitionGraphBridge
  AffinePartitionMixed AffinePartitionOptimum

def incident (v : Nat) (e : Nat × Nat) : Bool :=
  (v == e.1) || (v == e.2)

def deg (edges : List (Nat × Nat)) (v : Nat) : Nat := edges.countP (incident v)

structure GraphInput where
  vertices : List Nat
  edges : List (Nat × Nat)
  vertices_nodup : vertices.Nodup
  edges_nodup : edges.Nodup
  edges_ordered : ∀ e ∈ edges, e.1 < e.2
  subcubic : ∀ v ∈ vertices, deg edges v ≤ 3

def edgeCoord (e : Nat × Nat) : GraphCoord := .edge e.1 e.2

def edgeCoordinates (A : GraphInput) : List GraphCoord := A.edges.map edgeCoord

def privateAt (A : GraphInput) (v : Nat) : List GraphCoord :=
  (List.range (3 - deg A.edges v)).map (GraphCoord.privateTag v)

def privateCoordinates (A : GraphInput) : List GraphCoord :=
  A.vertices.flatMap (privateAt A)

def coordinates (A : GraphInput) : List GraphCoord :=
  edgeCoordinates A ++ privateCoordinates A

theorem private_mem (A : GraphInput) {v : Nat} {q : GraphCoord}
    (h : q ∈ privateAt A v) : ∃ j, q = .privateTag v j := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨j,rfl⟩

theorem privateAt_nodup (A : GraphInput) (v : Nat) : (privateAt A v).Nodup :=
  map_nodup_of_injective _ _ (fun {_ _} h => (GraphCoord.privateTag.inj h).2) List.nodup_range

theorem privateCoordinates_nodup (A : GraphInput) : (privateCoordinates A).Nodup := by
  change List.Pairwise (· ≠ ·) (A.vertices.flatMap (privateAt A))
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => privateAt_nodup A v, ?_⟩
  apply A.vertices_nodup.imp
  intro a b hne q hq z hz he
  obtain ⟨i,rfl⟩ := private_mem A hq
  obtain ⟨j,rfl⟩ := private_mem A hz
  exact hne (GraphCoord.privateTag.inj he).1

theorem coordinates_nodup (A : GraphInput) : (coordinates A).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨map_nodup_of_injective _ _ ?_ A.edges_nodup, privateCoordinates_nodup A, ?_⟩
  · intro a b he
    obtain ⟨h1,h2⟩ := GraphCoord.edge.inj he
    exact Prod.ext h1 h2
  · intro a ha b hb he
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,rfl⟩ := private_mem A hv
    contradiction

theorem edge_mem_coordinates (A : GraphInput) (u v : Nat) :
    GraphCoord.edge u v ∈ coordinates A ↔ (u,v) ∈ A.edges := by
  constructor
  · intro he
    rcases List.mem_append.mp he with he | hp
    · obtain ⟨e,he,hq⟩ := List.mem_map.mp he
      obtain ⟨h1,h2⟩ := GraphCoord.edge.inj hq
      have h : e = (u,v) := Prod.ext h1 h2
      simpa [h] using he
    · obtain ⟨a,_,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨j,hj⟩ := private_mem A hp
      contradiction
  · intro he
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(u,v),he,rfl⟩)

def graphCoordinates (A : GraphInput) : GraphCoordinates (coordinates A).length where
  coord := fun i => (coordinates A)[i.val]
  injective := by
    intro i j h
    exact Fin.ext ((coordinates_nodup A).getElem_inj.mp h)
  ordered := by
    intro i u v hi
    have he : GraphCoord.edge u v ∈ coordinates A :=
      List.mem_iff_getElem.mpr ⟨i.val,i.isLt,hi⟩
    exact A.edges_ordered (u,v) ((edge_mem_coordinates A u v).mp he)

def originalAdjacent (A : GraphInput) (u v : Nat) : Prop :=
  (u,v) ∈ A.edges ∨ (v,u) ∈ A.edges

theorem adjacent_constructed (A : GraphInput) (u v : Nat) :
    adjacent (graphCoordinates A) u v ↔ originalAdjacent A u v := by
  constructor
  · rintro ⟨i,hi⟩
    cases hq : (graphCoordinates A).coord i with
    | privateTag a j => simp [hq,edgeHasEndpoints] at hi
    | edge a b =>
      have he : GraphCoord.edge a b ∈ coordinates A :=
        List.mem_iff_getElem.mpr ⟨i.val,i.isLt,hq⟩
      have hab := (edge_mem_coordinates A a b).mp he
      simp only [hq,edgeHasEndpoints] at hi
      rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl hab
      · exact Or.inr hab
  · intro h
    rcases h with h | h
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((edge_mem_coordinates A u v).mpr h)
      exact ⟨⟨i,hi⟩,by change edgeHasEndpoints u v (coordinates A)[i]; rw [he]; exact Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((edge_mem_coordinates A v u).mpr h)
      exact ⟨⟨i,hi⟩,by change edgeHasEndpoints u v (coordinates A)[i]; rw [he]; exact Or.inr ⟨rfl,rfl⟩⟩

theorem privateAt_count (A : GraphInput) (u v : Nat) :
    (privateAt A v).countP (supports u) = if u = v then 3 - deg A.edges v else 0 := by
  by_cases h : u = v
  · subst u
    simp [privateAt, List.countP_map, Function.comp_def, supports]
  · simp [privateAt, List.countP_map, Function.comp_def, supports, beq_false_of_ne h,h]

theorem privateCoordinates_count_aux (A : GraphInput) (vertices : List Nat)
    (hn : vertices.Nodup) (u : Nat) :
    (vertices.flatMap (privateAt A)).countP (supports u) =
      if u ∈ vertices then 3 - deg A.edges u else 0 := by
  classical
  induction vertices with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    simp only [List.flatMap_cons,List.countP_append,privateAt_count,ih hnd,List.mem_cons]
    by_cases he : u = v
    · subst u
      simp [hnot]
    · simp [he]

theorem coordinate_weight_three (A : GraphInput) (u : Nat) (hu : u ∈ A.vertices) :
    rowCount (vertexPoint (graphCoordinates A) u) = 3 := by
  have hc : ((List.finRange (coordinates A).length).map (graphCoordinates A).coord) = coordinates A := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def,graphCoordinates]
    exact List.ofFn_getElem
  unfold rowCount vertexPoint
  have hh := congrArg (List.countP (supports u)) hc
  simp only [List.countP_map,Function.comp_def] at hh
  rw [hh]
  rw [coordinates,List.countP_append]
  have hpriv := privateCoordinates_count_aux A A.vertices A.vertices_nodup u
  simp only [hu, ↓reduceIte] at hpriv
  change (edgeCoordinates A).countP (supports u) +
    (A.vertices.flatMap (privateAt A)).countP (supports u) = 3
  rw [hpriv]
  simp only [edgeCoordinates,List.countP_map,Function.comp_def,edgeCoord,supports]
  change deg A.edges u + (3 - deg A.edges u) = 3
  have hd := A.subcubic u hu
  omega


def OriginalIndependent (A : GraphInput) (vs : List Nat) : Prop :=
  vs.Nodup ∧ ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → ¬ originalAdjacent A u v

def OriginalNoCliqueFour (A : GraphInput) : Prop :=
  ∀ a b c d, FourDistinct a b c d → ¬
    (originalAdjacent A a b ∧ originalAdjacent A a c ∧ originalAdjacent A a d ∧
      originalAdjacent A b c ∧ originalAdjacent A b d ∧ originalAdjacent A c d)

theorem independent_constructed (A : GraphInput) (vs : List Nat) :
    Independent (graphCoordinates A) vs ↔ OriginalIndependent A vs := by
  simp only [Independent,OriginalIndependent,adjacent_constructed]

theorem noClique_constructed (A : GraphInput) :
    NoCliqueFour (graphCoordinates A) ↔ OriginalNoCliqueFour A := by
  simp only [NoCliqueFour,OriginalNoCliqueFour,adjacent_constructed]

theorem privateCoordinates_length_le (A : GraphInput) (vs : List Nat) :
    (vs.flatMap (privateAt A)).length ≤ 3 * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons,List.length_append,privateAt,List.length_map,
      List.length_range,List.length_cons]
    omega

theorem coordinates_length_le (A : GraphInput) :
    (coordinates A).length ≤ A.edges.length + 3 * A.vertices.length := by
  have h := privateCoordinates_length_le A A.vertices
  simpa [coordinates,edgeCoordinates,privateCoordinates] using
    (Nat.add_le_add_left h A.edges.length)

/-- The graph-to-point-list threshold reduction on a concrete ordered
simple subcubic graph encoding. K4 components are excluded at the input;
their removal and the external independent-set complexity theorem are
outside this statement. -/
theorem concrete_reduction (A : GraphInput) (hno : OriginalNoCliqueFour A)
    (threshold : Nat) :
    (∃ bs, IsLabelPartition (graphCoordinates A)
      (pointLabels (coordinates A).length A.vertices) bs ∧ bs.length ≤ threshold) ↔
    (∃ vs : List Nat, OriginalIndependent A vs ∧ (∀ v ∈ vs, v ∈ A.vertices) ∧
      (A.vertices.length + (coordinates A).length + 1) / 2 ≤ threshold + vs.length) := by
  have h := graph_list_partition_threshold (graphCoordinates A) A.vertices A.vertices_nodup
    (coordinate_weight_three A) ((noClique_constructed A).mpr hno) threshold
  simpa only [independent_constructed] using h


def pairingBaseline (A : GraphInput) : Nat :=
  (A.vertices.length + (coordinates A).length + 1) / 2

/-- Standard many-one threshold on the mathematical encodings. The size
bound and coordinate definitions are checked separately; no machine model
or complexity class is built into this statement. -/
theorem concrete_decision_reduction (A : GraphInput) (hno : OriginalNoCliqueFour A)
    (target : Nat) (ht : target ≤ pairingBaseline A) :
    (∃ bs, IsLabelPartition (graphCoordinates A)
      (pointLabels (coordinates A).length A.vertices) bs ∧
      bs.length ≤ pairingBaseline A - target) ↔
    (∃ vs : List Nat, OriginalIndependent A vs ∧ (∀ v ∈ vs, v ∈ A.vertices) ∧
      target ≤ vs.length) := by
  rw [concrete_reduction A hno]
  constructor
  · rintro ⟨vs,hi,hvs,hlen⟩
    change pairingBaseline A ≤ pairingBaseline A - target + vs.length at hlen
    exact ⟨vs,hi,hvs,by omega⟩
  · rintro ⟨vs,hi,hvs,hlen⟩
    refine ⟨vs,hi,hvs,?_⟩
    change pairingBaseline A ≤ pairingBaseline A - target + vs.length
    omega

#print axioms concrete_decision_reduction
#print axioms concrete_reduction
#print axioms coordinates_length_le
#print axioms coordinates_nodup
#print axioms adjacent_constructed
#print axioms coordinate_weight_three

end AffinePartitionConstruction
