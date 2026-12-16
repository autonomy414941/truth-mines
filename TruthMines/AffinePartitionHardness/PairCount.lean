import TruthMines.AffinePartitionHardness.PairGraph

set_option autoImplicit false

namespace AffinePartitionPairCount

/-- Enumerate each unordered pair once, using the source-list order. -/
def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (fun b => (a,b)) ++ orderedPairs as

theorem orderedPairs_mem {α : Type} (xs : List α) (p : α × α)
    (hp : p ∈ orderedPairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [orderedPairs] at hp
  | cons a as ih =>
    simp only [orderedPairs,List.mem_append] at hp
    rcases hp with hm|hm
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      simp [hb]
    · have h := ih hm
      simp [h]

theorem orderedPairs_nodup {α : Type} (xs : List α) (hn : xs.Nodup) :
    (orderedPairs xs).Nodup := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons a as ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [orderedPairs,List.nodup_append]
    refine ⟨AffinePartitionOptimum.map_nodup_of_injective _ _ (fun {_ _} he =>
      congrArg Prod.snd he) hn,ih hn,?_⟩
    intro p hp q hq heq
    subst q
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact ha (orderedPairs_mem as (a,b) hq).1

theorem orderedPairs_distinct {α : Type} (xs : List α) (hn : xs.Nodup)
    (a b : α) (hp : (a,b) ∈ orderedPairs xs) : a ≠ b := by
  induction xs with
  | nil => simp [orderedPairs] at hp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    simp only [orderedPairs,List.mem_append] at hp
    rcases hp with hm|hm
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
      cases he
      exact fun h => hx (h.symm ▸ hz)
    · exact ih hn hm

theorem orderedPairs_no_reverse {α : Type} (xs : List α) (hn : xs.Nodup)
    (a b : α) (hp : (a,b) ∈ orderedPairs xs) (hq : (b,a) ∈ orderedPairs xs) : False := by
  induction xs with
  | nil => simp [orderedPairs] at hp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    simp only [orderedPairs,List.mem_append] at hp hq
    rcases hp with hp|hp <;> rcases hq with hq|hq
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hp
      obtain ⟨z,hz,hf⟩ := List.mem_map.mp hq
      grind
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hp
      cases he
      exact hx (orderedPairs_mem xs _ hq).2
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp hq
      cases he
      exact hx (orderedPairs_mem xs _ hp).2
    · exact ih hn hp hq

theorem orderedPairs_length {α : Type} (xs : List α) :
    2 * (orderedPairs xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons a as ih =>
    simp only [orderedPairs,List.length_append,List.length_map,List.length_cons,Nat.add_sub_cancel]
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons,Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ih ⊢
      omega

theorem fiber_capacity {α β : Type} [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (f : α → β) (k : Nat)
    (hcover : ∀ x ∈ xs, f x ∈ ys) (hcap : ∀ y ∈ ys, xs.countP (fun x => f x == y) ≤ k) :
    xs.length ≤ k * ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => have hx := hcover x (by simp); simp at hx
  | cons y ys ih =>
    let p := fun x => f x == y
    let zs := xs.filter (fun x => !p x)
    have hsplit : xs.length = xs.countP p + zs.length := by
      rw [List.countP_eq_length_filter]
      simpa only [List.countP_true,zs] using
        (List.countP_eq_countP_filter_add xs (fun _ => true) p)
    have hb : zs.length ≤ k * ys.length := ih zs
      (fun x hx => by
        have hh := List.mem_filter.mp hx
        rcases List.mem_cons.mp (hcover x hh.1) with he|he
        · simp [p,he] at hh
        · exact he)
      (fun z hz => Nat.le_trans (by
        rw [List.countP_filter]
        exact List.countP_mono_left (by intro x _ hx; simp only [Bool.and_eq_true] at hx; exact hx.1))
        (hcap z (by simp [hz])))
    have hc := hcap y (by simp)
    change xs.countP p ≤ k at hc
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

#print axioms orderedPairs_length
#print axioms fiber_capacity
end AffinePartitionPairCount
