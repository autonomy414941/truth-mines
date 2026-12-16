import TruthMines.AffinePartitionHardness.Construction
import TruthMines.AffinePartitionHardness.CompressedGeometry

set_option autoImplicit false

namespace AffinePartitionEndToEnd
open AffinePartitionCore AffinePartitionGeometry AffinePartitionGraphBridge
  AffinePartitionMixed AffinePartitionOptimum AffinePartitionConstruction
  AffinePartitionTruthTable AffinePartitionTransfer AffinePartitionCompressedGeometry

def bitLabel {n : Nat} (G : GraphCoordinates n) (p : PointLabel n) : List Bool :=
  bitsOf (point G p)

theorem relabel_block {n : Nat} (G : GraphCoordinates n) (b : List (PointLabel n)) :
    ValidBlock (fun x => xorLabels G x = zeroVec) b ↔ SmallBlock (b.map (bitLabel G)) := by
  have hf : b.length = 4 →
      (xorLabels G b = zeroVec ↔ SmallBlock (b.map (bitLabel G))) := by
    intro hlen
    obtain ⟨a,c,d,e,rfl⟩ := length_four_rep b hlen
    have hbit := bits_zero_iff (xor4 (point G a) (point G c) (point G d) (point G e))
    rw [bitsOf_xor4] at hbit
    rw [xorLabels_four]
    unfold SmallBlock
    constructor
    · intro hz
      exact Or.inr (Or.inr ⟨bitLabel G a,bitLabel G c,bitLabel G d,bitLabel G e,by simp,hbit.mpr hz⟩)
    · intro hs
      rcases hs with h1 | h2 | ⟨p,q,r,s,hl,hz⟩
      · simp at h1
      · simp at h2
      · simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hl
        obtain ⟨h1,h2,h3,h4⟩ := hl
        rw [← h1,← h2,← h3,← h4] at hz
        exact hbit.mp hz
  constructor
  · rintro (h1|h2|⟨h4,hz⟩)
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (Or.inl (by simpa using h2))
    · exact (hf h4).mp hz
  · intro hs
    rcases hs with h1 | h2 | ⟨a,c,d,e,hl,hz⟩
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (Or.inl (by simpa using h2))
    · have h4 : b.length = 4 := by simpa using congrArg List.length hl
      exact Or.inr (Or.inr ⟨h4,(hf h4).mpr (Or.inr (Or.inr ⟨a,c,d,e,hl,hz⟩))⟩)

noncomputable def liftLabel {n : Nat} (f : PointLabel n → List Bool)
    (xs : List (PointLabel n)) (b : List Bool) : PointLabel n := by
  classical
  exact if h : ∃ p, p ∈ xs ∧ f p = b then Classical.choose h else .vertex 0

theorem liftLabel_spec {n : Nat} (f : PointLabel n → List Bool)
    (xs : List (PointLabel n)) (b : List Bool) (h : b ∈ xs.map f) :
    liftLabel f xs b ∈ xs ∧ f (liftLabel f xs b) = b := by
  classical
  have hh := List.mem_map.mp h
  simpa [liftLabel,hh] using Classical.choose_spec hh

theorem bit_label_injective {n : Nat} (G : GraphCoordinates n) (vertices : List Nat)
    (hthree : ∀ v ∈ vertices, rowCount (vertexPoint G v) = 3) {a b : PointLabel n}
    (ha : a ∈ pointLabels n vertices) (hb : b ∈ pointLabels n vertices)
    (he : bitLabel G a = bitLabel G b) : a = b :=
  encoded_points_distinct G (fun v => v ∈ vertices) hthree a b
    ((pointLabels_valid n vertices a).mp ha) ((pointLabels_valid n vertices b).mp hb)
    (bitsOf_inj he)

theorem label_partition_iff_bits {n : Nat} (G : GraphCoordinates n) (vertices : List Nat)
    (hthree : ∀ v ∈ vertices, rowCount (vertexPoint G v) = 3) (k : Nat) :
    (∃ bs, IsLabelPartition G (pointLabels n vertices) bs ∧ bs.length ≤ k) ↔
      AdmissibleCost (graphBits G vertices) k := by
  let f := bitLabel G
  let xs := pointLabels n vertices
  let g := liftLabel f xs
  have hgf (p : PointLabel n) (hp : p ∈ xs) : g (f p) = p := by
    have hs := liftLabel_spec f xs (f p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact bit_label_injective G vertices hthree hs.1 hp hs.2
  change (∃ bs, IsLabelPartition G xs bs ∧ bs.length ≤ k) ↔ AdmissibleCost (xs.map f) k
  constructor
  · rintro ⟨bs,⟨hp,hv⟩,hk⟩
    refine ⟨bs.map (List.map f),⟨?_,?_⟩,by simpa using hk⟩
    · rw [← List.map_flatten]
      exact hp.map f
    · intro b hb
      obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp hb
      exact (relabel_block G orig).mp (hv orig hm)
  · rintro ⟨bs,⟨hp,hv⟩,hk⟩
    refine ⟨bs.map (List.map g),⟨?_,?_⟩,by simpa using hk⟩
    · rw [← List.map_flatten]
      have he : (xs.map f).map g = xs := by
        rw [List.map_map]
        calc
          xs.map (g ∘ f) = xs.map id := List.map_congr_left hgf
          _ = xs := List.map_id xs
      simpa only [he] using hp.map g
    · intro b hb
      obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp hb
      have he : (orig.map g).map f = orig := by
        rw [List.map_map]
        calc
          orig.map (f ∘ g) = orig.map id := List.map_congr_left (fun p hpm =>
            (liftLabel_spec f xs p (hp.mem_iff.mp
              (List.mem_flatten.mpr ⟨orig,hm,hpm⟩))).2)
          _ = orig := List.map_id orig
      apply (relabel_block G (orig.map g)).mpr
      change SmallBlock ((orig.map g).map f)
      rw [he]
      exact hv orig hm

theorem binaryRows_complete (a : List Bool) : a ∈ binaryRows a.length := by
  induction a with
  | nil => simp [binaryRows]
  | cons x xs ih =>
    cases x <;> simp [binaryRows,ih]

theorem binaryRows_width (t : Nat) (a : List Bool) (ha : a ∈ binaryRows t) :
    a.length = t := by
  induction t generalizing a with
  | zero => simpa [binaryRows] using ha
  | succ t ih =>
    simp only [binaryRows,List.mem_append] at ha
    rcases ha with h | h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      simp [ih b hb]
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      simp [ih b hb]

/-- One mathematical object joins the concrete ordered subcubic graph,
partition decision threshold, and Boolean indicator table. The
conditional-expectation runtime and external source complexity theorem
are deliberately outside this statement. -/
theorem graph_to_boolean_table (A : GraphInput) (hno : OriginalNoCliqueFour A)
    (hverts : A.vertices ≠ []) :
    ∃ rs : List (List Bool),
      let ys := (graphBits (graphCoordinates A) A.vertices).map (rowImage rs)
      (tableOf rs.length ys).length ≤
        2 * ((A.vertices.length + (coordinates A).length)^2 +
          (A.vertices.length + (coordinates A).length)^4) ∧
      (∀ k, k ≤ pairingBaseline A →
        ((∃ vs : List Nat, OriginalIndependent A vs ∧ (∀ v ∈ vs, v ∈ A.vertices) ∧ k ≤ vs.length) ↔
          AdmissibleCost ys (pairingBaseline A - k))) ∧
      (∀ o u v w : Vec rs.length,
        (∀ s, bitsOf (atFrame o u v w s) ∈ ys) →
        (∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) → False) := by
  let G := graphCoordinates A
  have hthree := coordinate_weight_three A
  have hn : graphBits G A.vertices ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [graphBits,pointLabels,List.length_map,List.length_append,List.length_finRange,
      List.length_nil] at hh
    exact hverts (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨rs,hlen,hcost,hflat⟩ := compressed_graph_no_three_frame G A.vertices
    hthree ((noClique_constructed A).mpr hno) hn
  refine ⟨rs, ?_,?_,hflat⟩
  · simpa [graphBits,pointLabels] using hlen
  · intro k hk
    exact (concrete_decision_reduction A hno k hk).symm.trans
      ((label_partition_iff_bits G A.vertices hthree _).trans (hcost _))

#print axioms graph_to_boolean_table
#print axioms label_partition_iff_bits

end AffinePartitionEndToEnd
