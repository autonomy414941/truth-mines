import TruthMines.AffinePartitionHardness.Mixed

set_option autoImplicit false

namespace AffinePartitionOptimum
open AffinePartitionIncidence AffinePartitionGeometry AffinePartitionGraphBridge
  AffinePartitionMixed

def Owns {n : Nat} (G : GraphCoordinates n) (v : Nat) (b : List (PointLabel n)) : Prop :=
  ∀ p, p ∈ b ↔ designatedPlane G v p

theorem owner_in_block {n : Nat} (G : GraphCoordinates n) (v : Nat)
    (b : List (PointLabel n)) (h : Owns G v b) :
    PointLabel.vertex v ∈ b :=
  (h (.vertex v)).mpr rfl

theorem classified_block_owner {n : Nat} (G : GraphCoordinates n)
    (V : Nat → Prop) (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    (hno : NoCliqueFour G) (b : List (PointLabel n)) (hlen : b.length = 4)
    (hn : b.Nodup) (hv : ∀ p ∈ b, ValidLabel V p)
    (hz : xorLabels G b = zeroVec) :
    ∃ v, V v ∧ Owns G v b := by
  have hval : ∀ p ∈ b, ∀ v, p = .vertex v → rowCount (vertexPoint G v) = 3 := by
    intro p hp v he
    exact hthree v (hv p hp v he)
  obtain ⟨v,i,j,k,hperm,hs⟩ := zero_xor_labels_classified G b hlen hn hval hno hz
  refine ⟨v, hv _ (hperm.mem_iff.mpr (by simp)) _ rfl, ?_⟩
  intro p
  rw [hperm.mem_iff]
  cases p with
  | vertex u => simp [designatedPlane]
  | unit t => simpa [designatedPlane] using (hs t).symm

def Independent {n : Nat} (G : GraphCoordinates n) (vs : List Nat) : Prop :=
  vs.Nodup ∧ ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → ¬ adjacent G u v

/-- Extract the vertex owners of a collection of disjoint planes.
The shared-point argument uses actual membership in the input blocks. -/
theorem extract_independent {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (bs : List (List (PointLabel n))) (hn : bs.flatten.Nodup)
    (ho : ∀ b ∈ bs, ∃ v, V v ∧ Owns G v b) :
    ∃ vs : List Nat, vs.length = bs.length ∧ Independent G vs ∧
      (∀ v ∈ vs, V v) ∧
      (∀ v ∈ vs, ∃ b ∈ bs, Owns G v b) := by
  induction bs with
  | nil => exact ⟨[],rfl,by simp [Independent],by simp,by simp⟩
  | cons b bs ih =>
    have hparts := List.nodup_append.mp (by simpa only [List.flatten_cons] using hn)
    obtain ⟨vs,hl,⟨hvN,hInd⟩,hv,hw⟩ := ih hparts.2.1 (fun x hx => ho x (by simp [hx]))
    obtain ⟨v,hv₀,own⟩ := ho b (by simp)
    have disj : ∀ u ∈ vs, v ≠ u ∧ ¬adjacent G v u := by
      intro u hu
      obtain ⟨b',hb',own'⟩ := hw u hu
      have hsep : ∀ p ∈ b, p ∉ b' := by
        intro p hp hp'
        exact hparts.2.2 p hp p (List.mem_flatten.mpr ⟨b',hb',hp'⟩) rfl
      have hne : v ≠ u := by
        intro he
        subst u
        exact hsep _ (owner_in_block G v b own) (owner_in_block G v b' own')
      exact ⟨hne,fun he => by
        obtain ⟨p,hp,hp'⟩ := (designated_planes_intersect G hne).mpr he
        exact hsep p ((own p).mpr hp) ((own' p).mpr hp')⟩
    refine ⟨v :: vs, by simp [hl], ⟨?_,?_⟩,?_,?_⟩
    · exact List.nodup_cons.mpr ⟨fun hv => (disj v hv).1 rfl,hvN⟩
    · intro u hu w hw' hne he
      rcases List.mem_cons.mp hu with huv | hu
      · subst u
        rcases List.mem_cons.mp hw' with hwv | hw'
        · exact hne hwv.symm
        · exact (disj w hw').2 he
      · rcases List.mem_cons.mp hw' with hwv | hw'
        · subst w
          obtain ⟨p,hp,hw''⟩ := (designated_planes_intersect G hne).mpr he
          exact (disj u hu).2 ((designated_planes_intersect G (Ne.symm hne)).mp ⟨p,hw'',hp⟩)
        · exact hInd u hu w hw' hne he
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv₀
      · exact hv u hu
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨b,by simp,own⟩
      · obtain ⟨x,hx,hxo⟩ := hw u hu
        exact ⟨x,by simp [hx],hxo⟩

theorem extract_from_planes {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (bs : List (List (PointLabel n))) (hn : bs.flatten.Nodup)
    (hvalid : ∀ p ∈ bs.flatten, ValidLabel V p)
    (hplane : ∀ b ∈ bs, b.length = 4 ∧ xorLabels G b = zeroVec) :
    ∃ vs : List Nat, vs.length = bs.length ∧ Independent G vs ∧ (∀ v ∈ vs, V v) := by
  have hown : ∀ b ∈ bs, ∃ v, V v ∧ Owns G v b := by
    intro b hb
    obtain ⟨hlen,hz⟩ := hplane b hb
    have hbn : b.Nodup := hn.sublist (List.infix_of_mem_flatten hb).sublist
    exact classified_block_owner G V hthree hno b hlen hbn
      (fun p hp => hvalid p (List.mem_flatten.mpr ⟨b,hb,hp⟩)) hz
  obtain ⟨vs,hl,hi,hv,_⟩ := extract_independent G V bs hn hown
  exact ⟨vs,hl,hi,hv⟩


def ports {n : Nat} (G : GraphCoordinates n) (v : Nat) : List (Fin n) :=
  (List.finRange n).filter (vertexPoint G v)

def designatedBlock {n : Nat} (G : GraphCoordinates n) (v : Nat) : List (PointLabel n) :=
  .vertex v :: (ports G v).map PointLabel.unit

theorem designatedBlock_owned {n : Nat} (G : GraphCoordinates n) (v : Nat) :
    Owns G v (designatedBlock G v) := by
  intro p
  cases p <;> simp [designatedBlock,ports,designatedPlane]

theorem map_nodup_of_injective {α β : Type} (f : α → β) (xs : List α)
    (hf : ∀ ⦃a b⦄, f a = f b → a = b) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ht⟩
    intro hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    exact ha (hf he ▸ hz)

theorem ports_nodup {n : Nat} (G : GraphCoordinates n) (v : Nat) :
    (ports G v).Nodup :=
  (List.nodup_finRange n).sublist List.filter_sublist

theorem designatedBlock_nodup {n : Nat} (G : GraphCoordinates n) (v : Nat) :
    (designatedBlock G v).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,map_nodup_of_injective _ _ (fun {_ _} h => PointLabel.unit.inj h) (ports_nodup G v)⟩
  simp

theorem length_three_rep {α : Type} (xs : List α) (h : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  rcases xs with _ | ⟨a,xs⟩
  · simp at h
  rcases xs with _ | ⟨b,xs⟩
  · simp at h
  rcases xs with _ | ⟨c,xs⟩
  · simp at h
  rcases xs with _ | ⟨d,xs⟩
  · exact ⟨a,b,c,rfl⟩
  · simp at h

theorem designatedBlock_plane {n : Nat} (G : GraphCoordinates n) (v : Nat)
    (h : rowCount (vertexPoint G v) = 3) :
    (designatedBlock G v).length = 4 ∧ xorLabels G (designatedBlock G v) = zeroVec := by
  have hl : (ports G v).length = 3 := by simpa [ports,rowCount,List.countP_eq_length_filter] using h
  obtain ⟨i,j,k,hs⟩ := length_three_rep (ports G v) hl
  have hn := ports_nodup G v
  rw [hs] at hn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or] at hn
  have supportsTrue (a : Fin n) (ha : a ∈ ports G v) : vertexPoint G v a = true :=
    (List.mem_filter.mp ha).2
  have hzero := (designated_plane_geometry G v h i j k hn.1.1 hn.1.2 hn.2.1
    (supportsTrue i (by simp [hs])) (supportsTrue j (by simp [hs]))
    (supportsTrue k (by simp [hs]))).2
  simp only [designatedBlock,hs,List.map_cons,List.map_nil,List.length_cons,List.length_nil]
  exact ⟨by decide,(xorLabels_four G _ _ _ _).trans hzero⟩

theorem designatedBlocks_disjoint {n : Nat} (G : GraphCoordinates n)
    (vs : List Nat) (h : Independent G vs) :
    (vs.map (designatedBlock G)).flatten.Nodup := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    obtain ⟨hnd,hind⟩ := h
    obtain ⟨ha,hvs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons,List.flatten_cons,List.nodup_append]
    refine ⟨designatedBlock_nodup G a, ih ⟨hvs,?_⟩,?_⟩
    · intro u hu v hv huv
      exact hind u (by simp [hu]) v (by simp [hv]) huv
    · intro p hp q hq he
      subst q
      obtain ⟨b,hb,hpb⟩ := List.mem_flatten.mp hq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      have hne : a ≠ v := by
        intro h
        exact ha (h ▸ hv)
      have he' := (designated_planes_intersect G hne).mp
        ⟨p,(designatedBlock_owned G a p).mp hp,(designatedBlock_owned G v p).mp hpb⟩
      exact hind a (by simp) v (by simp [hv]) hne he'

/-- The opposite direction, including the actual list of disjoint plane
blocks and the equality between the two objective counts. -/
theorem build_from_independent {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3)
    (vs : List Nat) (hi : Independent G vs) (hv : ∀ v ∈ vs, V v) :
    ∃ bs : List (List (PointLabel n)), bs.length = vs.length ∧ bs.flatten.Nodup ∧
      (∀ p ∈ bs.flatten, ValidLabel V p) ∧
      (∀ b ∈ bs, b.length = 4 ∧ xorLabels G b = zeroVec) := by
  refine ⟨vs.map (designatedBlock G),by simp,designatedBlocks_disjoint G vs hi,?_,?_⟩
  · intro p hp u hu
    obtain ⟨b,hb,hpb⟩ := List.mem_flatten.mp hp
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hb
    subst p
    have hu' := (designatedBlock_owned G v (.vertex u)).mp hpb
    change u = v at hu'
    simpa [hu'] using hv v hv'
  · intro b hb
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hb
    exact designatedBlock_plane G v (hthree v (hv v hv'))


theorem flatten_filter_nodup {α : Type} (p : List α → Bool) (bs : List (List α))
    (h : bs.flatten.Nodup) : (bs.filter p).flatten.Nodup := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hp := List.nodup_append.mp (by simpa only [List.flatten_cons] using h)
    cases he : p b
    · simpa [he] using ih hp.2.1
    · simp only [List.filter_cons, he, ↓reduceIte, List.flatten_cons, List.nodup_append]
      refine ⟨hp.1, ih hp.2.1, ?_⟩
      intro a ha z hz
      obtain ⟨l,hl,hlz⟩ := List.mem_flatten.mp hz
      exact hp.2.2 a ha z (List.mem_flatten.mpr ⟨l,(List.mem_filter.mp hl).1,hlz⟩)

theorem exists_residual {α : Type} (packed points : List α)
    (hp : packed.Nodup) (hs : points.Nodup)
    (hsub : ∀ a ∈ packed, a ∈ points) :
    ∃ rest : List α, (packed ++ rest).Perm points := by
  classical
  let rest := points.filter (fun x => decide (x ∉ packed))
  refine ⟨rest, ?_⟩
  have hrn : rest.Nodup := hs.sublist List.filter_sublist
  have hn : (packed ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨hp,hrn,?_⟩
    intro a ha b hb he
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha
  apply (List.perm_ext_iff_of_nodup hn hs).mpr
  intro a
  rw [List.mem_append]
  constructor
  · rintro (ha|ha)
    · exact hsub a ha
    · exact (List.mem_filter.mp ha).1
  · intro ha
    by_cases hm : a ∈ packed
    · exact Or.inl hm
    · exact Or.inr (List.mem_filter.mpr ⟨ha,decide_eq_true hm⟩)

def IsLabelPartition {n : Nat} (G : GraphCoordinates n)
    (points : List (PointLabel n)) (bs : List (List (PointLabel n))) : Prop :=
  bs.flatten.Perm points ∧ (∀ b ∈ bs, ValidBlock (fun b => xorLabels G b = zeroVec) b)

/-- On the represented point set, the optimal admissible partition cost
is the pairing baseline minus the maximum independent set size, stated
as an exact threshold equivalence and without a natural-subtraction
edge case. The set is supplied as a duplicate-free enumeration of all
vertex labels in V and all unit labels. -/
theorem partition_threshold {n : Nat} (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (points : List (PointLabel n)) (hn : points.Nodup)
    (hpoints : ∀ p, p ∈ points ↔ ValidLabel V p) (threshold : Nat) :
    (∃ bs, IsLabelPartition G points bs ∧ bs.length ≤ threshold) ↔
    (∃ vs : List Nat, Independent G vs ∧ (∀ v ∈ vs, V v) ∧
      (points.length + 1) / 2 ≤ threshold + vs.length) := by
  constructor
  · rintro ⟨bs,⟨hp,hv⟩,hsize⟩
    let planes := bs.filter (fun b => b.length == 4)
    have hpn : planes.flatten.Nodup :=
      flatten_filter_nodup _ _ (hp.nodup_iff.mpr hn)
    have hvalid : ∀ p ∈ planes.flatten, ValidLabel V p := by
      intro p hp'
      obtain ⟨b,hb,hpb⟩ := List.mem_flatten.mp hp'
      exact (hpoints p).mp (hp.mem_iff.mp
        (List.mem_flatten.mpr ⟨b,(List.mem_filter.mp hb).1,hpb⟩))
    have hplane : ∀ b ∈ planes, b.length = 4 ∧ xorLabels G b = zeroVec := by
      intro b hb
      obtain ⟨hb',hh⟩ := List.mem_filter.mp hb
      have h4 : b.length = 4 := beq_iff_eq.mp hh
      rcases hv b hb' with h1 | h2 | h4'
      · omega
      · omega
      · exact h4'
    obtain ⟨vs,hl,hi,hs⟩ := extract_from_planes G V hthree hno planes hpn hvalid hplane
    have hcnt : countFour bs = planes.length := List.countP_eq_length_filter
    have hp' := partition_lower bs (fun b hb => by
      rcases hv b hb with h1 | h2 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h4.1))
    rw [hp.length_eq,hcnt,← hl] at hp'
    exact ⟨vs,hi,hs,by omega⟩
  · rintro ⟨vs,hi,hv,hsize⟩
    obtain ⟨bs,hl,hbn,hvalid,hplane⟩ := build_from_independent G V hthree vs hi hv
    obtain ⟨rest,hp⟩ := exists_residual bs.flatten points hbn hn
      (fun p hp => (hpoints p).mpr (hvalid p hp))
    obtain ⟨blocks,hperm,hvalid',hcount⟩ := build_partition _ points rest bs hplane hp
    exact ⟨blocks,⟨hperm,hvalid'⟩,by omega⟩


def pointLabels (n : Nat) (vertices : List Nat) : List (PointLabel n) :=
  vertices.map PointLabel.vertex ++ (List.finRange n).map PointLabel.unit

theorem pointLabels_valid (n : Nat) (vertices : List Nat) (p : PointLabel n) :
    p ∈ pointLabels n vertices ↔ ValidLabel (fun v => v ∈ vertices) p := by
  cases p with
  | vertex v =>
    constructor
    · intro hp u hu
      cases hu
      simpa [pointLabels] using hp
    · intro hv
      simpa [pointLabels] using hv v rfl
  | unit i =>
    have hm : PointLabel.unit i ∈ pointLabels n vertices := by simp [pointLabels]
    exact ⟨fun _ _ he => by contradiction,fun _ => hm⟩

theorem pointLabels_nodup (n : Nat) (vertices : List Nat) (hn : vertices.Nodup) :
    (pointLabels n vertices).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨map_nodup_of_injective _ _ (fun {_ _} h => PointLabel.vertex.inj h) hn,
    map_nodup_of_injective _ _ (fun {_ _} h => PointLabel.unit.inj h) (List.nodup_finRange n),
    fun a ha b hb he => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      contradiction⟩

/-- A concrete-list, discrete threshold form of the reduction; the
graph-coordinate list is the remaining external input construction. -/
theorem graph_list_partition_threshold {n : Nat} (G : GraphCoordinates n)
    (vertices : List Nat) (hn : vertices.Nodup)
    (hthree : ∀ v ∈ vertices, rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (threshold : Nat) :
    (∃ bs, IsLabelPartition G (pointLabels n vertices) bs ∧ bs.length ≤ threshold) ↔
    (∃ vs : List Nat, Independent G vs ∧ (∀ v ∈ vs, v ∈ vertices) ∧
      (vertices.length + n + 1) / 2 ≤ threshold + vs.length) := by
  have h := partition_threshold G (fun v => v ∈ vertices) hthree hno
    (pointLabels n vertices) (pointLabels_nodup n vertices hn)
    (pointLabels_valid n vertices) threshold
  simpa [pointLabels] using h

#print axioms graph_list_partition_threshold
#print axioms partition_threshold
#print axioms build_from_independent
#print axioms classified_block_owner
#print axioms extract_from_planes

end AffinePartitionOptimum
