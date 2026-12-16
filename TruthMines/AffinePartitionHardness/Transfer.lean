import TruthMines.AffinePartitionHardness.TruthTable

set_option autoImplicit false

namespace AffinePartitionTransfer
open AffinePartitionCore AffinePartitionTruthTable

def SmallBlock (b : List (List Bool)) : Prop :=
  b.length = 1 ∨ b.length = 2 ∨
    ∃ a c d e, b = [a,c,d,e] ∧ (xorFour a c d e).any id = false

def SmallPartition (xs : List (List Bool)) (bs : List (List (List Bool))) : Prop :=
  bs.flatten.Perm xs ∧ ∀ b ∈ bs, SmallBlock b

def AdmissibleCost (xs : List (List Bool)) (k : Nat) : Prop :=
  ∃ bs, SmallPartition xs bs ∧ bs.length ≤ k

def HasPairTest (f : List Bool → List Bool) (xs : List (List Bool)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs,
    (xorVector (f a) (f b)).any id = (xorVector a b).any id

def HasPlaneTest (f : List Bool → List Bool) (xs : List (List Bool)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
    (xorFour (f a) (f b) (f c) (f d)).any id = (xorFour a b c d).any id

theorem vector_xor_zero_iff (a b : List Bool) (hlen : a.length = b.length) :
    (xorVector a b).any id = false ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [xorVector]
    | cons q b => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using hlen
      cases x <;> cases y <;> simp [xorVector, ih ys hl]

theorem pair_test_injective (f : List Bool → List Bool) (xs : List (List Bool))
    (d : Nat) (width : ∀ a ∈ xs, a.length = d) (hp : HasPairTest f xs)
    {a b : List Bool} (ha : a ∈ xs) (hb : b ∈ xs) (he : f a = f b) : a = b := by
  apply (vector_xor_zero_iff a b ((width a ha).trans (width b hb).symm)).mp
  rw [← hp a ha b hb, he]
  exact (vector_xor_zero_iff (f b) (f b) rfl).mpr rfl

theorem forward_block (f : List Bool → List Bool) (xs b : List (List Bool))
    (hf : HasPlaneTest f xs) (hmem : ∀ p ∈ b, p ∈ xs) (hb : SmallBlock b) :
    SmallBlock (b.map f) := by
  rcases hb with h1 | h2 | ⟨a,c,d,e,rfl,hzero⟩
  · exact Or.inl (by simpa using h1)
  · exact Or.inr (Or.inl (by simpa using h2))
  · refine Or.inr (Or.inr ⟨f a,f c,f d,f e,by simp,?_⟩)
    rw [hf a (hmem a (by simp)) c (hmem c (by simp)) d (hmem d (by simp))
      e (hmem e (by simp))]
    exact hzero

noncomputable def preimageOn (f : List Bool → List Bool) (xs : List (List Bool))
    (y : List Bool) : List Bool := by
  classical
  exact if h : ∃ x, x ∈ xs ∧ f x = y then Classical.choose h else []

theorem preimageOn_spec (f : List Bool → List Bool) (xs : List (List Bool))
    (y : List Bool) (h : y ∈ xs.map f) :
    preimageOn f xs y ∈ xs ∧ f (preimageOn f xs y) = y := by
  classical
  have he := List.mem_map.mp h
  simpa [preimageOn, he] using Classical.choose_spec he

theorem inverse_of_image (f : List Bool → List Bool) (xs : List (List Bool)) (d : Nat)
    (width : ∀ p ∈ xs, p.length = d) (hpair : HasPairTest f xs) (p : List Bool)
    (hp : p ∈ xs) : preimageOn f xs (f p) = p := by
  have hs := preimageOn_spec f xs (f p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact pair_test_injective f xs d width hpair hs.1 hp hs.2

theorem backward_block (f : List Bool → List Bool) (xs b : List (List Bool))
    (hf : HasPlaneTest f xs) (hmem : ∀ p ∈ b, p ∈ xs.map f) (hb : SmallBlock b) :
    SmallBlock (b.map (preimageOn f xs)) := by
  rcases hb with h1 | h2 | ⟨a,c,d,e,rfl,hzero⟩
  · exact Or.inl (by simpa using h1)
  · exact Or.inr (Or.inl (by simpa using h2))
  · let g := preimageOn f xs
    refine Or.inr (Or.inr ⟨g a,g c,g d,g e,by simp [g],?_⟩)
    have ha := preimageOn_spec f xs a (hmem a (by simp))
    have hc := preimageOn_spec f xs c (hmem c (by simp))
    have hd := preimageOn_spec f xs d (hmem d (by simp))
    have he := preimageOn_spec f xs e (hmem e (by simp))
    change _ ∧ f (g a) = a at ha
    change _ ∧ f (g c) = c at hc
    change _ ∧ f (g d) = d at hd
    change _ ∧ f (g e) = e at he
    rw [← hf (g a) ha.1 (g c) hc.1 (g d) hd.1 (g e) he.1, ha.2,hc.2,hd.2,he.2]
    exact hzero

/-- The same threshold in the original and compressed point sets. This
directly transports whole partitions in both directions without a
surjectivity assumption on the complement of the support. -/
theorem partition_cost_invariant (f : List Bool → List Bool) (xs : List (List Bool))
    (d k : Nat) (width : ∀ a ∈ xs, a.length = d) (hpair : HasPairTest f xs)
    (hplane : HasPlaneTest f xs) :
    AdmissibleCost xs k ↔ AdmissibleCost (xs.map f) k := by
  constructor
  · rintro ⟨bs,⟨hp,hvalid⟩,hsize⟩
    refine ⟨bs.map (List.map f),⟨?_,?_⟩,by simpa using hsize⟩
    · rw [← List.map_flatten]
      exact hp.map f
    · intro b hb
      obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp hb
      exact forward_block f xs orig hplane
        (fun p hpm => hp.mem_iff.mp (List.mem_flatten.mpr ⟨orig,hm,hpm⟩))
        (hvalid orig hm)
  · rintro ⟨bs,⟨hp,hvalid⟩,hsize⟩
    let g := preimageOn f xs
    refine ⟨bs.map (List.map g),⟨?_,?_⟩,by simpa using hsize⟩
    · rw [← List.map_flatten]
      have hi := hp.map g
      have he : (xs.map f).map g = xs := by
        rw [List.map_map]
        calc
          xs.map (g ∘ f) = xs.map id := List.map_congr_left (fun p hp =>
            inverse_of_image f xs d width hpair p hp)
          _ = xs := List.map_id xs
      simpa only [he] using hi
    · intro b hb
      obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp hb
      exact backward_block f xs orig hplane
        (fun p hpm => hp.mem_iff.mp (List.mem_flatten.mpr ⟨orig,hm,hpm⟩))
        (hvalid orig hm)

theorem compression_preserves_cost (d : Nat) (xs : List (List Bool))
    (nonempty : xs ≠ []) (width : ∀ a ∈ xs, a.length = d) :
    ∃ rs : List (List Bool),
      (tableOf rs.length (xs.map (rowImage rs))).length ≤ 2 * (xs.length^2 + xs.length^4) ∧
      ∀ k, AdmissibleCost xs k ↔ AdmissibleCost (xs.map (rowImage rs)) k := by
  obtain ⟨rs,hlen,hpair,hplane⟩ := polynomial_table_compression d xs nonempty width
  exact ⟨rs,hlen, fun k => partition_cost_invariant (rowImage rs) xs d k width hpair hplane⟩

#print axioms partition_cost_invariant
#print axioms compression_preserves_cost

end AffinePartitionTransfer
