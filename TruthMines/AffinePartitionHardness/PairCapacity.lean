import TruthMines.AffinePartitionHardness.PairCount
import TruthMines.AffinePartitionHardness.EndToEnd

set_option autoImplicit false

namespace AffinePartitionPairCapacity
open AffinePartitionCore AffinePartitionGeometry AffinePartitionPairSums AffinePartitionPairCount
  AffinePartitionCompressedGeometry AffinePartitionTruthTable AffinePartitionEndToEnd

theorem unordered_eq_of_canonical {α : Type} {xs : List α} (hn : xs.Nodup)
    {p q : α × α} (hp : p ∈ orderedPairs xs) (hq : q ∈ orderedPairs xs)
    (h : SamePair p.1 p.2 q.1 q.2) : p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · cases h₁; cases h₂; rfl
  · cases h₁; cases h₂; exact (orderedPairs_no_reverse xs hn _ _ hp hq).elim

theorem at_most_two_of_no_three {α : Type} (xs : List α) (p : α → Bool) (hn : xs.Nodup)
    (h : ∀ a b c, a ∈ xs → b ∈ xs → c ∈ xs →
      p a = true → p b = true → p c = true → a ≠ b → a ≠ c → b ≠ c → False) :
    xs.countP p ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have hnd := hn.sublist (List.filter_sublist (p := p) (l := xs))
  cases hl : xs.filter p with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l =>
        have ha := List.mem_filter.mp (show a ∈ xs.filter p by simp [hl])
        have hb := List.mem_filter.mp (show b ∈ xs.filter p by simp [hl])
        have hc := List.mem_filter.mp (show c ∈ xs.filter p by simp [hl])
        rw [hl] at hnd
        have hab : a ≠ b := fun he => (List.nodup_cons.mp hnd).1 (by simp [he])
        have hac : a ≠ c := fun he => (List.nodup_cons.mp hnd).1 (by simp [he])
        have hbc : b ≠ c := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [he])
        exact (h a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 hab hac hbc).elim

theorem lower_bound_of_unique_completion {t : Nat} (xs : List (Vec t)) (hn : xs.Nodup)
    (hplane : ∀ a b c d e f, a ∈ xs → b ∈ xs → c ∈ xs → d ∈ xs → e ∈ xs → f ∈ xs →
      FourDistinct a b c d → FourDistinct a b e f →
      xor4 a b c d = zeroVec → xor4 a b e f = zeroVec → SamePair c d e f) :
    xs.length * (xs.length-1) ≤ 4 * 2^t := by
  let f := fun p : Vec t × Vec t => bitsOf (plus p.1 p.2)
  have h := fiber_capacity (orderedPairs xs) (binaryRows t) f 2
    (fun p _ => by simpa [bitsOf_width,f] using binaryRows_complete (f p))
    (fun y _ => at_most_two_of_no_three (orderedPairs xs) _
      (orderedPairs_nodup xs hn) (fun a b c ha hb hc hfa hfb hfc hab hac hbc => by
        have ha' := orderedPairs_mem xs a ha
        have hb' := orderedPairs_mem xs b hb
        have hc' := orderedPairs_mem xs c hc
        have hs₁ : plus a.1 a.2 = plus b.1 b.2 :=
          bitsOf_inj ((beq_iff_eq.mp hfa).trans (beq_iff_eq.mp hfb).symm)
        have hs₂ : plus a.1 a.2 = plus c.1 c.2 :=
          bitsOf_inj ((beq_iff_eq.mp hfa).trans (beq_iff_eq.mp hfc).symm)
        exact no_three_pair_representatives (· ∈ xs) hplane _ _ _ _ _ _
          ha'.1 ha'.2 hb'.1 hb'.2 hc'.1 hc'.2
          (orderedPairs_distinct xs hn _ _ ha)
          (orderedPairs_distinct xs hn _ _ hb)
          (orderedPairs_distinct xs hn _ _ hc)
          (fun he => hab (unordered_eq_of_canonical hn ha hb he))
          (fun he => hac (unordered_eq_of_canonical hn ha hc he))
          (fun he => hbc (unordered_eq_of_canonical hn hb hc he)) hs₁ hs₂))
  rw [truth_table_size] at h
  rw [← orderedPairs_length]
  omega

theorem lower_bound_for_reencoding {n t : Nat} (xs : List (Vec n)) (hn : xs.Nodup)
    (f : Vec n → Vec t) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hzero : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
      xor4 (f a) (f b) (f c) (f d) = zeroVec → xor4 a b c d = zeroVec)
    (hplane : ∀ a b c d e g, a ∈ xs → b ∈ xs → c ∈ xs → d ∈ xs → e ∈ xs → g ∈ xs →
      FourDistinct a b c d → FourDistinct a b e g →
      xor4 a b c d = zeroVec → xor4 a b e g = zeroVec → SamePair c d e g) :
    xs.length * (xs.length-1) ≤ 4 * 2^t := by
  have hnd : (xs.map f).Nodup := by
    clear hzero hplane
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hn' := List.nodup_cons.mp hn
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_, ih hn'.2 (fun a ha b hb he => hinj a (by simp [ha]) b (by simp [hb]) he)⟩
      intro hx
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hx
      exact hn'.1 ((hinj z (by simp [hz]) x (by simp) he) ▸ hz)
  have hh := lower_bound_of_unique_completion (xs.map f) hnd ?_
  · simpa using hh
  intro a b c d e g ha hb hc hd he hg hd₁ hd₂ hz₁ hz₂
  obtain ⟨a,ha0,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hb0,rfl⟩ := List.mem_map.mp hb
  obtain ⟨c,hc0,rfl⟩ := List.mem_map.mp hc
  obtain ⟨d,hd0,rfl⟩ := List.mem_map.mp hd
  obtain ⟨e,he0,rfl⟩ := List.mem_map.mp he
  obtain ⟨g,hg0,rfl⟩ := List.mem_map.mp hg
  have pull (a b c d : Vec n) (h : FourDistinct (f a) (f b) (f c) (f d)) :
      FourDistinct a b c d := by
    unfold FourDistinct at *
    grind
  have h := hplane a b c d e g ha0 hb0 hc0 hd0 he0 hg0 (pull _ _ _ _ hd₁) (pull _ _ _ _ hd₂)
    (hzero a ha0 b hb0 c hc0 d hd0 hz₁) (hzero a ha0 b hb0 e he0 g hg0 hz₂)
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨congrArg f h₁,congrArg f h₂⟩
  · exact .inr ⟨congrArg f h₁,congrArg f h₂⟩

open AffinePartitionGraphBridge AffinePartitionMixed AffinePartitionPairGraph in
theorem quadratic_bound_for_graph_reencoding {n t : Nat}
    (G : GraphCoordinates n) (V : Nat → Prop)
    (hthree : ∀ v, V v → rowCount (vertexPoint G v) = 3) (hno : NoCliqueFour G)
    (xs : List (Vec n)) (hn : xs.Nodup) (hs : ∀ x ∈ xs, encodedSupport G V x)
    (f : Vec n → Vec t) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hzero : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
      xor4 (f a) (f b) (f c) (f d) = zeroVec → xor4 a b c d = zeroVec) :
    xs.length * (xs.length-1) ≤ 4 * 2^t :=
  lower_bound_for_reencoding xs hn f hinj hzero
    (fun a b c d e g ha hb hc hd he hg =>
      graph_unique_plane_completion G V hthree hno a b c d e g
        (hs a ha) (hs b hb) (hs c hc) (hs d hd) (hs e he) (hs g hg))

#print axioms lower_bound_of_unique_completion
#print axioms lower_bound_for_reencoding
#print axioms quadratic_bound_for_graph_reencoding
end AffinePartitionPairCapacity
