import TruthMines.AffinePartitionHardness.Core

set_option autoImplicit false

namespace AffinePartitionTruthTable
open AffinePartitionCore

def rowImage (rs : List (List Bool)) (x : List Bool) : List Bool :=
  rs.map (fun r => parityDot r x)

def xorFour (a b c d : List Bool) : List Bool :=
  xorVector (xorVector a b) (xorVector c d)

def sumCandidates (xs : List (List Bool)) : List (List Bool) :=
  (xs.flatMap (fun a => xs.map (xorVector a))) ++
  (xs.flatMap (fun a => xs.flatMap (fun b => xs.flatMap
    (fun c => xs.map (xorFour a b c)))))

def nonzeroSums (xs : List (List Bool)) : List (List Bool) :=
  (sumCandidates xs).filter (fun v => v.any id)

theorem vector_length (a b : List Bool) (h : a.length = b.length) :
    (xorVector a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [xorVector] at h ⊢
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      simp [xorVector, ih b h]

theorem rowImage_length (rs : List (List Bool)) (a : List Bool) :
    (rowImage rs a).length = rs.length := by
  simp [rowImage]

theorem linear_image (rs : List (List Bool)) (a b : List Bool) (h : a.length = b.length) :
    rowImage rs (xorVector a b) = xorVector (rowImage rs a) (rowImage rs b) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rowImage,List.map_cons,xorVector]
    rw [parity_linear r a b h]
    simp only [rowImage] at ih
    rw [ih]

theorem linear_image_four (rs : List (List Bool)) (a b c d : List Bool)
    (hab : a.length = b.length) (hac : a.length = c.length) (had : a.length = d.length) :
    rowImage rs (xorFour a b c d) = xorFour (rowImage rs a) (rowImage rs b)
      (rowImage rs c) (rowImage rs d) := by
  have hcd := hac.symm.trans had
  unfold xorFour
  rw [linear_image rs _ _ (by rw [vector_length _ _ hab,vector_length _ _ hcd,hac]),
    linear_image rs _ _ hab,linear_image rs _ _ hcd]

theorem dot_zero (r a : List Bool) (h : a.any id = false) : parityDot r a = false := by
  induction r generalizing a with
  | nil => rfl
  | cons r rs ih =>
    cases a with
    | nil => rfl
    | cons a as =>
      cases a with
      | true => simp at h
      | false =>
        have ht : as.any id = false := by simpa using h
        simp [parityDot,ih as ht]


theorem row_image_zero_preserved (rs : List (List Bool)) (a : List Bool)
    (h : a.any id = false) : (rowImage rs a).any id = false := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [rowImage,List.map_cons,List.any_cons,id_eq]
    rw [dot_zero r a h]
    exact ih

theorem length_candidate (d : Nat) (xs : List (List Bool))
    (h : ∀ a ∈ xs, a.length = d) (v : List Bool) (hv : v ∈ sumCandidates xs) :
    v.length = d := by
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    exact (vector_length _ _ ((h a ha).trans (h b hb).symm)).trans (h a ha)
  · obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hv
    obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨c,hc,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
    unfold xorFour
    have hab := (vector_length _ _ ((h a ha).trans (h b hb).symm)).trans (h a ha)
    have hce := (vector_length _ _ ((h c hc).trans (h e he).symm)).trans (h c hc)
    exact (vector_length _ _ (hab.trans hce.symm)).trans hab

theorem pair_mem (xs : List (List Bool)) (a b : List Bool) (ha : a ∈ xs) (hb : b ∈ xs) :
    xorVector a b ∈ sumCandidates xs :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

theorem four_mem (xs : List (List Bool)) (a b c d : List Bool)
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs) :
    xorFour a b c d ∈ sumCandidates xs :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
    ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩⟩)

theorem compression_rows (t d : Nat) (xs : List (List Bool))
    (h : ∀ a ∈ xs, a.length = d) (ht : (nonzeroSums xs).length < 2^t) :
    ∃ rs : List (List Bool), rs.length = t ∧
      ∀ v ∈ sumCandidates xs, (rowImage rs v).any id = v.any id := by
  have hvs : ∀ v ∈ nonzeroSums xs, v.length = d ∧ v.any id = true := by
    intro v hv
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hv
    exact ⟨length_candidate d xs h v hm,hv⟩
  obtain ⟨rs,hr,_,hz⟩ := separates_all t d _ hvs ht
  refine ⟨rs,hr,?_⟩
  intro v hv
  cases hzero : v.any id with
  | false => exact row_image_zero_preserved rs v hzero
  | true =>
    have hm : v ∈ nonzeroSums xs := List.mem_filter.mpr ⟨hv,hzero⟩
    obtain ⟨r,hr,hpar⟩ := row_detects rs _ hz v hm
    exact List.any_eq_true.mpr ⟨parityDot r v,List.mem_map.mpr ⟨r,hr,rfl⟩,hpar⟩

theorem row_length_bound (α : Type) (xs : List α) (f : α → List α)
    (k : Nat) (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h x (by simp),
      ih (fun y hy => h y (by simp [hy])),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem candidate_count (xs : List (List Bool)) :
    (sumCandidates xs).length = xs.length^2 + xs.length^4 := by
  unfold sumCandidates
  rw [List.length_append, row_length_bound _ _ _ xs.length (fun a _ => List.length_map _),
    row_length_bound _ _ _ (xs.length^3) ?_]
  · simp [Nat.pow_succ,Nat.mul_comm]
  · intro a _
    rw [row_length_bound _ _ _ (xs.length^2) ?_]
    · simp [Nat.pow_succ,Nat.mul_assoc]
    · intro b _
      rw [row_length_bound _ _ _ xs.length (fun c _ => List.length_map _)]
      simp [Nat.pow_succ]

theorem truth_table_size (t : Nat) : (binaryRows t).length = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [binaryRows,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

def tableOf (t : Nat) (xs : List (List Bool)) : List Bool :=
  (binaryRows t).map (fun r => xs.any (fun x => x == r))

theorem tableOf_length (t : Nat) (xs : List (List Bool)) :
    (tableOf t xs).length = 2^t := by
  simp [tableOf,truth_table_size]


theorem tableOf_entry (t : Nat) (xs : List (List Bool)) (i : Fin (binaryRows t).length) :
    (tableOf t xs)[i.val]'(by simp [tableOf]) = true ↔
      (binaryRows t)[i.val] ∈ xs := by
  simp [tableOf, List.any_eq_true, beq_iff_eq]

/-- The compression has no spurious XOR relations on pairs or quartets,
and its full indicator truth table has at most quadratic-plus-quartic
polynomial length. This is a size/correctness theorem, not a runtime
formalization of deterministic conditional expectation. -/
theorem polynomial_table_compression (d : Nat) (xs : List (List Bool))
    (nonempty : xs ≠ []) (h : ∀ a ∈ xs, a.length = d) :
    ∃ rs : List (List Bool),
      (tableOf rs.length (xs.map (rowImage rs))).length ≤ 2 * (xs.length^2 + xs.length^4) ∧
      (∀ a ∈ xs, ∀ b ∈ xs,
        (xorVector (rowImage rs a) (rowImage rs b)).any id = (xorVector a b).any id) ∧
      (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ e ∈ xs,
        (xorFour (rowImage rs a) (rowImage rs b) (rowImage rs c) (rowImage rs e)).any id =
          (xorFour a b c e).any id) := by
  let m := xs.length^2 + xs.length^4
  have hm : m ≠ 0 := by
    have hx : xs.length ≠ 0 := by
      intro e
      exact nonempty (List.eq_nil_of_length_eq_zero e)
    dsimp [m]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pow_pos (Nat.pos_of_ne_zero hx)) _)
  let t := m.log2 + 1
  have hsmall : (nonzeroSums xs).length < 2^t := by
    have hh : (nonzeroSums xs).length ≤ m := by
      dsimp [m]
      rw [← candidate_count xs]
      exact List.length_filter_le _ _
    exact Nat.lt_of_le_of_lt hh (Nat.lt_log2_self)
  obtain ⟨rs,hr,hsep⟩ := compression_rows t d xs h hsmall
  refine ⟨rs,?_ , ?_, ?_⟩
  · rw [tableOf_length,hr]
    change 2 ^ (m.log2 + 1) ≤ 2 * m
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hm)
  · intro a ha b hb
    rw [← linear_image rs a b ((h a ha).trans (h b hb).symm)]
    exact hsep _ (pair_mem xs a b ha hb)
  · intro a ha b hb c hc e he
    rw [← linear_image_four rs a b c e ((h a ha).trans (h b hb).symm)
      ((h a ha).trans (h c hc).symm) ((h a ha).trans (h e he).symm)]
    exact hsep _ (four_mem xs a b c e ha hb hc he)

#print axioms polynomial_table_compression
#print axioms tableOf_entry
#print axioms compression_rows
#print axioms linear_image_four
#print axioms candidate_count
#print axioms tableOf_length

end AffinePartitionTruthTable
