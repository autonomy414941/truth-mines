import TruthMines.AffinePartitionHardness.PairCharge

set_option autoImplicit false

namespace AffinePartitionPairSharp
open AffinePartitionCore AffinePartitionGeometry AffinePartitionPairSums
  AffinePartitionPairCount AffinePartitionPairCapacity AffinePartitionPairCharge
  AffinePartitionCompressedGeometry AffinePartitionTruthTable AffinePartitionEndToEnd

theorem filter_pair {α : Type} (s : α → Bool) (xs : List α) (a b : α)
    (hp : (a,b) ∈ orderedPairs xs) (ha : s a = true) (hb : s b = true) :
    (a,b) ∈ orderedPairs (xs.filter s) := by
  induction xs with
  | nil => simp [orderedPairs] at hp
  | cons x xs ih =>
    simp only [orderedPairs,List.mem_append] at hp
    cases hx : s x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])]
      rcases hp with hm|hm
      · obtain ⟨z,_,he⟩ := List.mem_map.mp hm
        cases he
        simp [hx] at ha
      · exact ih hm
    | true =>
      rw [List.filter_cons_of_pos hx,orderedPairs,List.mem_append]
      rcases hp with hm|hm
      · obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
        cases he
        exact .inl (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hz,hb⟩,rfl⟩)
      · exact .inr (ih hm)

theorem plus_cancel_zero_iff {n : Nat} (a b : Vec n) :
    plus a b = zeroVec ↔ a = b := by
  constructor
  · intro h
    funext i
    have hh := congrFun h i
    change (a i ^^ b i) = false at hh
    simpa using hh
  · rintro rfl
    funext i
    simp [plus,zeroVec]

theorem sharp_bound_of_plane_cover {n t : Nat} (xs : List (Vec n)) (hn : xs.Nodup)
    (f : Vec n → Vec t) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hzero : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
      xor4 (f a) (f b) (f c) (f d) = zeroVec → xor4 a b c d = zeroVec)
    (hplane : ∀ a b c d e g, a ∈ xs → b ∈ xs → c ∈ xs → d ∈ xs → e ∈ xs → g ∈ xs →
      FourDistinct a b c d → FourDistinct a b e g →
      xor4 a b c d = zeroVec → xor4 a b e g = zeroVec → SamePair c d e g)
    (planes : List (List (Vec n))) (hlen : ∀ b ∈ planes, b.length = 4)
    (hcover : ∀ a b c d, a ∈ xs → b ∈ xs → c ∈ xs → d ∈ xs →
      FourDistinct a b c d → xor4 a b c d = zeroVec →
      ∃ q ∈ planes, a ∈ q ∧ b ∈ q) :
    2 * (orderedPairs xs).length + 2 ≤ 2 * 2^t + 6 * planes.length := by
  classical
  let ps := orderedPairs xs
  let value := fun p : Vec n × Vec n => bitsOf (plus (f p.1) (f p.2))
  let palette := (binaryRows t).erase (bitsOf (@zeroVec t))
  let items := fun q : List (Vec n) => orderedPairs (xs.filter (fun z => decide (z ∈ q)))
  let charge := fun p => decide (∃ q ∈ planes, p ∈ items q)
  have hp : ps.Nodup := orderedPairs_nodup xs hn
  have distinct (a : Vec n × Vec n) (ha : a ∈ ps) : a.1 ≠ a.2 := by
    cases a
    exact orderedPairs_distinct xs hn _ _ ha
  have sum_eq (a b : Vec n × Vec n) (ha : a ∈ ps) (hb : b ∈ ps)
      (he : value a = value b) : plus a.1 a.2 = plus b.1 b.2 := by
    have ha' := orderedPairs_mem xs a ha
    have hb' := orderedPairs_mem xs b hb
    exact (plus_cancel_zero_iff _ _).mp (hzero _ ha'.1 _ ha'.2 _ hb'.1 _ hb'.2
      (pair_collision_xor4 (bitsOf_inj he)))
  have different (a b : Vec n × Vec n) (ha : a ∈ ps) (hb : b ∈ ps) (he : a ≠ b) :
      ¬ SamePair a.1 a.2 b.1 b.2 := fun hh => he (unordered_eq_of_canonical hn ha hb hh)
  have hcap (y : List Bool) : ps.countP (fun z => value z == y) ≤ 2 := by
    apply at_most_two_of_no_three _ _ hp
    intro a b c ha hb hc hy₁ hy₂ hy₃ hab hac hbc
    have ha' := orderedPairs_mem xs a ha
    have hb' := orderedPairs_mem xs b hb
    have hc' := orderedPairs_mem xs c hc
    exact no_three_pair_representatives (· ∈ xs) hplane _ _ _ _ _ _
      ha'.1 ha'.2 hb'.1 hb'.2 hc'.1 hc'.2
      (distinct a ha) (distinct b hb) (distinct c hc)
      (different a b ha hb hab) (different a c ha hc hac) (different b c hb hc hbc)
      (sum_eq a b ha hb ((beq_iff_eq.mp hy₁).trans (beq_iff_eq.mp hy₂).symm))
      (sum_eq a c ha hc ((beq_iff_eq.mp hy₁).trans (beq_iff_eq.mp hy₃).symm))
  have hvalue (a : Vec n × Vec n) (ha : a ∈ ps) : value a ∈ palette := by
    have ha' := orderedPairs_mem xs a ha
    have hne : value a ≠ bitsOf (@zeroVec t) := fun he =>
      distinct a ha (hinj _ ha'.1 _ ha'.2 ((plus_cancel_zero_iff _ _).mp (bitsOf_inj he)))
    have hb : value a ∈ binaryRows t := by simpa [value,bitsOf_width] using binaryRows_complete (value a)
    exact List.mem_erase_of_ne hne |>.mpr hb
  have hdup (a : Vec n × Vec n) (ha : a ∈ ps) (b : Vec n × Vec n) (hb : b ∈ ps)
      (hne : a ≠ b) (he : value a = value b) : charge a = true := by
    have ha' := orderedPairs_mem xs a ha
    have hb' := orderedPairs_mem xs b hb
    have hs := sum_eq a b ha hb he
    obtain ⟨q,hq,h₁,h₂⟩ := hcover _ _ _ _ ha'.1 ha'.2 hb'.1 hb'.2
      (pairs_disjoint (distinct a ha) (distinct b hb) (different a b ha hb hne) hs)
      (pair_collision_xor4 hs)
    cases a with
    | mk x y =>
      exact decide_eq_true ⟨q,hq,filter_pair _ _ _ _ ha (decide_eq_true h₁) (decide_eq_true h₂)⟩
  have hcount := charge_double_fibers ps palette value charge hp hvalue hcap hdup
  have hcharge := six_per_block ps hp planes items charge
    (fun x _ h => of_decide_eq_true h) (fun b hb => by
      have hsub : (xs.filter (fun z => decide (z ∈ b))).length ≤ 4 := by
        rw [← hlen b hb]
        exact (hn.sublist List.filter_sublist).length_le_of_subset (fun z hz =>
          of_decide_eq_true (List.mem_filter.mp hz).2)
      unfold items
      have hh := orderedPairs_length (xs.filter (fun z => decide (z ∈ b)))
      have hm : (xs.filter (fun z => decide (z ∈ b))).length *
          ((xs.filter (fun z => decide (z ∈ b))).length - 1) ≤ 4*3 :=
        Nat.mul_le_mul hsub (Nat.sub_le_sub_right hsub 1)
      omega)
  have hpal : palette.length = 2^t - 1 := by
    unfold palette
    rw [List.length_erase_of_mem, truth_table_size]
    simpa [bitsOf_width] using binaryRows_complete (bitsOf (@zeroVec t))
  have ht : 0 < 2^t := Nat.two_pow_pos _
  rw [hpal] at hcount
  change 2 * (orderedPairs xs).length ≤ _ at hcount
  omega


open AffinePartitionGraphBridge AffinePartitionMixed AffinePartitionOptimum
  AffinePartitionPairGraph

theorem graph_plane_pair_cover {n : Nat} (G : GraphCoordinates n) (vs : List Nat)
    (hthree : ∀ v ∈ vs, rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (a b c d : Vec n)
    (ha : encodedSupport G (· ∈ vs) a) (hb : encodedSupport G (· ∈ vs) b)
    (hc : encodedSupport G (· ∈ vs) c) (hd : encodedSupport G (· ∈ vs) d)
    (hp : FourDistinct a b c d) (hz : xor4 a b c d = zeroVec) :
    ∃ q ∈ vs.map (fun v => (designatedBlock G v).map (point G)), a ∈ q ∧ b ∈ q := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  obtain ⟨c,hc,rfl⟩ := hc
  obtain ⟨d,hd,rfl⟩ := hd
  have hv : ∀ p ∈ [a,b,c,d], ValidLabel (· ∈ vs) p := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨v,hv',he⟩ := classified_block_owner G (· ∈ vs) hthree hno [a,b,c,d] rfl
    (nodup_labels_of_points G a b c d hp) hv (by rwa [xorLabels_four])
  refine ⟨_, List.mem_map.mpr ⟨v,hv',rfl⟩,?_⟩
  exact ⟨List.mem_map.mpr ⟨a,(designatedBlock_owned G v a).mpr ((he a).mp (by simp)),rfl⟩,
    List.mem_map.mpr ⟨b,(designatedBlock_owned G v b).mpr ((he b).mp (by simp)),rfl⟩⟩

/-- Sharp finite counting lower bound. The forward preservation of old
planes is not required for this lower bound: reflection and injectivity suffice. -/
theorem sharp_graph_reencoding_bound {n t : Nat}
    (G : GraphCoordinates n) (vs : List Nat)
    (hthree : ∀ v ∈ vs, rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (xs : List (Vec n)) (hn : xs.Nodup) (hs : ∀ x ∈ xs, encodedSupport G (· ∈ vs) x)
    (f : Vec n → Vec t) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hzero : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
      xor4 (f a) (f b) (f c) (f d) = zeroVec → xor4 a b c d = zeroVec) :
    xs.length * (xs.length-1) + 2 ≤ 2 * 2^t + 6 * vs.length := by
  rw [← orderedPairs_length]
  let planes := vs.map (fun v => (designatedBlock G v).map (point G))
  have hlen : ∀ b ∈ planes, b.length = 4 := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    simpa using (designatedBlock_plane G v (hthree v hv)).1
  have h := sharp_bound_of_plane_cover xs hn f hinj hzero
    (fun a b c d e g ha hb hc hd he hg =>
      graph_unique_plane_completion G (· ∈ vs) hthree hno a b c d e g
        (hs a ha) (hs b hb) (hs c hc) (hs d hd) (hs e he) (hs g hg))
    planes hlen
    (fun a b c d ha hb hc hd =>
      graph_plane_pair_cover G vs hthree hno a b c d (hs a ha) (hs b hb) (hs c hc) (hs d hd))
  simpa [planes] using h

#print axioms sharp_bound_of_plane_cover
#print axioms sharp_graph_reencoding_bound
end AffinePartitionPairSharp
