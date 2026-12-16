import Std

set_option autoImplicit false

namespace AffinePartitionSparse

/-- Smallest palette member not on the prohibited list. -/
def avoid (k : Nat) (bad : List Nat) : Nat :=
  ((List.range (k+1)).find? (fun x => !bad.contains x)).getD 0

theorem avoid_spec (k : Nat) (bad : List Nat) (h : bad.length ≤ k) :
    avoid k bad < k+1 ∧ avoid k bad ∉ bad := by
  unfold avoid
  cases he : (List.range (k+1)).find? (fun x => !bad.contains x) with
  | none =>
    have hsub : ∀ x ∈ List.range (k+1), x ∈ bad := by
      intro x hx
      have hh := List.find?_eq_none.mp he x hx
      simpa using hh
    have hlen := List.nodup_range.length_le_of_subset hsub
    simp only [List.length_range] at hlen
    omega
  | some x =>
    have hm := List.mem_of_find?_eq_some he
    have hh := List.find?_some he
    exact ⟨List.mem_range.mp hm,by simpa using hh⟩

/-- A constraint in bucket i consists of the coordinates earlier than
i in a nonzero support. Its last coordinate i is kept out of the list. -/
def evaluate (assignment : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => assignment x ^^^ evaluate assignment xs

def update (assignment : Nat → Nat) (i value : Nat) : Nat → Nat :=
  fun j => if j = i then value else assignment j

def badValues (buckets : Nat → List (List Nat)) (i : Nat) (assignment : Nat → Nat) :
    List Nat := (buckets i).map (evaluate assignment)

def assign (k : Nat) (buckets : Nat → List (List Nat)) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | d+1 =>
    let a := assign k buckets d
    update a d (avoid k (badValues buckets d a))

theorem eval_below_update (a : Nat → Nat) (i v : Nat) (xs : List Nat)
    (h : ∀ j ∈ xs, j < i) :
    evaluate (update a i v) xs = evaluate a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ i := Nat.ne_of_lt (h x (by simp))
    simp [evaluate,update,hx,ih (fun y hy => h y (by simp [hy]))]

theorem xor_ne_zero_of_ne (a b : Nat) (h : a ≠ b) : (a ^^^ b) ≠ 0 := by
  intro he
  apply h
  calc
    a = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    _ = b := by rw [he,Nat.zero_xor]

theorem bucket_step (k : Nat) (B : Nat → List (List Nat))
    (i : Nat) (a : Nat → Nat) (hlen : (B i).length ≤ k)
    (hprefix : ∀ xs ∈ B i, ∀ j ∈ xs, j < i) :
    ∀ xs ∈ B i,
      let next := update a i (avoid k (badValues B i a))
      (next i ^^^ evaluate next xs) ≠ 0 := by
  intro xs hx
  dsimp only
  rw [eval_below_update a i _ xs (hprefix xs hx)]
  unfold update
  simp only [ite_true]
  apply xor_ne_zero_of_ne
  intro he
  have hs := avoid_spec k (badValues B i a) (by simpa [badValues] using hlen)
  exact hs.2 (by rw [he]; exact List.mem_map.mpr ⟨xs,hx,rfl⟩)

theorem assign_correct (k d : Nat) (B : Nat → List (List Nat))
    (hlen : ∀ i, (B i).length ≤ k)
    (hprefix : ∀ i, ∀ xs ∈ B i, ∀ j ∈ xs, j < i) :
    ∀ i < d, ∀ xs ∈ B i, (assign k B d i ^^^ evaluate (assign k B d) xs) ≠ 0 := by
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    intro i hi xs hx
    by_cases he : i = d
    · subst i
      exact bucket_step k B d (assign k B d) (hlen d) (hprefix d) xs hx
    · have hid : i < d := by omega
      simp only [assign]
      rw [eval_below_update _ _ _ xs (fun j hj => Nat.lt_trans (hprefix i xs hx j hj) hid)]
      simp only [update,he,ite_false]
      exact ih i hid xs hx

theorem assign_range (k d : Nat) (B : Nat → List (List Nat))
    (hlen : ∀ i, (B i).length ≤ k) (i : Nat) :
    assign k B d i < k+1 := by
  induction d with
  | zero => simp [assign]
  | succ d ih =>
    simp only [assign,update]
    split
    · exact (avoid_spec k (badValues B d (assign k B d))
        (by simpa [badValues] using hlen d)).1
    · exact ih

/-- The destination has one more value than the largest local bucket,
rounded above to a power of two. -/
theorem assign_binary_range (k d : Nat) (B : Nat → List (List Nat))
    (hlen : ∀ i, (B i).length ≤ k) (i : Nat) :
    assign k B d i < 2^(k.log2+1) :=
  Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (assign_range k d B hlen i)) Nat.lt_log2_self


structure Constraint where
  earlier : List Nat
  last : Nat

def bucket (cs : List Constraint) (i : Nat) : List (List Nat) :=
  (cs.filter (fun c => c.last == i)).map Constraint.earlier

theorem mem_bucket (cs : List Constraint) (i : Nat) (earlier : List Nat) :
    earlier ∈ bucket cs i ↔ ∃ c ∈ cs, c.last = i ∧ c.earlier = earlier := by
  simp [bucket, List.mem_map,List.mem_filter, and_assoc]

def compressSupports (k d : Nat) (cs : List Constraint) : Nat → Nat :=
  assign k (bucket cs) d

theorem compressSupports_preserves (k d : Nat) (cs : List Constraint)
    (hlen : ∀ i, (bucket cs i).length ≤ k)
    (hgood : ∀ c ∈ cs, c.last < d ∧ ∀ j ∈ c.earlier, j < c.last) :
    ∀ c ∈ cs,
      (compressSupports k d cs c.last ^^^ evaluate (compressSupports k d cs) c.earlier) ≠ 0 := by
  have hprefix : ∀ i, ∀ xs ∈ bucket cs i, ∀ j ∈ xs, j < i := by
    intro i xs hx j hj
    obtain ⟨c,hc,hil,hxl⟩ := (mem_bucket cs i xs).mp hx
    subst i
    subst xs
    exact (hgood c hc).2 j hj
  intro c hc
  exact assign_correct k d (bucket cs) hlen hprefix c.last (hgood c hc).1 c.earlier
    ((mem_bucket cs c.last c.earlier).mpr ⟨c,hc,rfl,rfl⟩)

theorem sparse_table_bound (k : Nat) (h : k ≠ 0) :
    2 ^ (k.log2 + 1) ≤ 2*k := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le h)


def tuples {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | d+1 => xs.flatMap (fun a => (tuples xs d).map (a :: ·))

theorem sum_constant {α : Type} (xs : List α) (m : Nat) :
    (xs.map (fun _ => m)).sum = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul, ih]
    omega

theorem tuples_length {α : Type} (xs : List α) (d : Nat) :
    (tuples xs d).length = xs.length^d := by
  induction d with
  | zero => simp [tuples]
  | succ d ih =>
    simp [tuples,List.length_flatMap, sum_constant, ih, Nat.pow_succ, Nat.mul_comm]

theorem sum_if {α : Type} (xs : List α) (p : α → Bool) (a b : Nat) :
    (xs.map (fun x => if p x then a else b)).sum =
      xs.countP p * a + xs.countP (fun x => !p x) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    cases hx : p x <;> simp [Nat.add_mul] <;> omega

def hits {α : Type} (xs : List α) (p : α → Bool) (d : Nat) : Nat :=
  (tuples xs d).countP (fun ts => ts.any p)

theorem hits_recurrence {α : Type} (xs : List α) (p : α → Bool) (d : Nat) :
    hits xs p (d+1) =
      xs.countP p * xs.length^d + xs.countP (fun x => !p x) * hits xs p d := by
  unfold hits
  simp only [tuples,List.countP_flatMap,Function.comp_def,List.countP_map,List.any_cons]
  have h (a : α) :
      (tuples xs d).countP (fun ts => p a || ts.any p) =
        if p a then xs.length^d else (tuples xs d).countP (fun ts => ts.any p) := by
    cases ha : p a with
    | false => simp
    | true => simp [tuples_length]
  rw [List.map_congr_left (fun a _ => h a),sum_if]

/-- Ordered d+1 tuples hitting a marked coordinate: the union bound over
the d+1 slots, with no assumptions on duplicate elements. -/
theorem hits_bound {α : Type} (xs : List α) (p : α → Bool) (d : Nat) :
    hits xs p (d+1) ≤ (d+1) * xs.countP p * xs.length^d := by
  induction d with
  | zero =>
    rw [hits_recurrence]
    simp [hits,tuples]
  | succ d ih =>
    rw [hits_recurrence]
    have hn : xs.countP (fun x => !p x) ≤ xs.length := List.countP_le_length
    have hm : xs.countP (fun x => !p x) * hits xs p (d+1) ≤
        xs.length * ((d+1) * xs.countP p * xs.length^d) :=
      Nat.mul_le_mul hn ih
    refine Nat.le_trans (Nat.add_le_add_left hm _) ?_
    calc
      xs.countP p * xs.length^(d+1) + xs.length * ((d+1) * xs.countP p * xs.length^d) =
          xs.countP p * xs.length^(d+1) + (d+1) * xs.countP p * xs.length^(d+1) := by
        simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      _ ≤ (d+1+1) * xs.countP p * xs.length^(d+1) := by
        simp [Nat.add_mul]
        omega

/-- Ordered two- and four-tuples give a direct cubic incidence bound.
Using unordered distinct tuples improves the constant, not the exponent. -/
theorem cubic_incidence_bound {α : Type} (xs : List α) (p : α → Bool) (h : xs.countP p ≤ 3) :
    hits xs p 2 + hits xs p 4 ≤ 6 * xs.length + 12 * xs.length^3 := by
  have h2 := hits_bound xs p 1
  have h4 := hits_bound xs p 3
  simp only [Nat.reduceAdd,Nat.pow_one] at h2 h4
  have hm2 : 2 * xs.countP p * xs.length ≤ 6 * xs.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hm4 : 4 * xs.countP p * xs.length^3 ≤ 12 * xs.length^3 :=
    Nat.mul_le_mul_right _ (by omega)
  omega


theorem filterMap_bucket_count {α : Type} (items : List α)
    (emit : α → Option Constraint) (p : α → Bool) (i : Nat)
    (h : ∀ a ∈ items, ∀ c, emit a = some c → c.last = i → p a = true) :
    (bucket (items.filterMap emit) i).length ≤ items.countP p := by
  unfold bucket
  rw [List.length_map, ← List.countP_eq_length_filter]
  induction items with
  | nil => simp
  | cons a items ih =>
    have hi := ih (fun z hz c he hc => h z (by simp [hz]) c he hc)
    cases he : emit a with
    | none =>
      rw [List.filterMap_cons_none he,List.countP_cons]
      omega
    | some c =>
      rw [List.filterMap_cons_some he,List.countP_cons,List.countP_cons]
      by_cases hc : c.last = i
      · have ha := h a (by simp) c he hc
        simp [hc,ha]
        omega
      · simp [beq_false_of_ne hc]
        omega

/-- If a candidate's bucket coordinate must occur in at least one of
its constituent points, coordinate frequency at most three gives a
cubic bucket bound even for the ordered (duplicate) enumeration. -/
theorem generated_cubic_buckets {α : Type} (xs : List α)
    (emit : List α → Option Constraint) (touch : Nat → α → Bool)
    (hf : ∀ i, xs.countP (touch i) ≤ 3)
    (hs : ∀ ts, ∀ c, emit ts = some c → ts.any (touch c.last) = true) :
    ∀ i, (bucket ((tuples xs 2 ++ tuples xs 4).filterMap emit) i).length ≤
      6 * xs.length + 12 * xs.length^3 := by
  intro i
  have hh := filterMap_bucket_count (tuples xs 2 ++ tuples xs 4) emit
    (fun ts => ts.any (touch i)) i (fun ts _ c he hc => by
      rw [← hc]
      exact hs ts c he)
  rw [List.countP_append] at hh
  exact Nat.le_trans hh (cubic_incidence_bound xs (touch i) (hf i))


/-- The sparse palette guarantee, for any emission routine that gives
an exact support as an earlier-coordinate list and its final coordinate.
The output function is defined by the checked deterministic allocator. -/
theorem cubic_palette_of_emission {α : Type} (xs : List α) (d : Nat)
    (emit : List α → Option Constraint) (touch : Nat → α → Bool)
    (hf : ∀ i, xs.countP (touch i) ≤ 3)
    (hs : ∀ ts, ∀ c, emit ts = some c → ts.any (touch c.last) = true)
    (hordered : ∀ ts, ∀ c, emit ts = some c →
      c.last < d ∧ ∀ j ∈ c.earlier, j < c.last) :
    let k := 6 * xs.length + 12 * xs.length^3
    let cs := (tuples xs 2 ++ tuples xs 4).filterMap emit
    let output := compressSupports k d cs
    (∀ i, output i < 2^(k.log2+1)) ∧
      (∀ c ∈ cs, (output c.last ^^^ evaluate output c.earlier) ≠ 0) := by
  intro k cs output
  have hlen := generated_cubic_buckets xs emit touch hf hs
  have hgood : ∀ c ∈ cs, c.last < d ∧ ∀ j ∈ c.earlier, j < c.last := by
    intro c hc
    obtain ⟨ts,_,he⟩ := List.mem_filterMap.mp hc
    exact hordered ts c he
  exact ⟨fun i => assign_binary_range k d (bucket cs) hlen i,
    compressSupports_preserves k d cs hlen hgood⟩

#print axioms cubic_palette_of_emission
#print axioms generated_cubic_buckets
#print axioms cubic_incidence_bound
#print axioms compressSupports_preserves
#print axioms sparse_table_bound
#print axioms avoid_spec
#print axioms assign_correct
#print axioms assign_binary_range

end AffinePartitionSparse
