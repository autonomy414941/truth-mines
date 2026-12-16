import Std

set_option autoImplicit false

namespace AffinePartitionCore

/-- Four quadrant counts come from splitting an affine 3-flat by two
independent linear forms. The three displayed cuts are actual 2-flats. -/
theorem noThreeFlat (n00 n01 n10 n11 : Nat)
    (firstZero : n00 + n01 = 1) (firstOne : n10 + n11 = 1)
    (secondZero : n00 + n10 = 1) (parityZero : n00 + n11 = 1) : False := by
  omega

/-- The weight of the XOR of three triples is at least three when only
pairwise edge coincidences can cancel, and at most three edges cancel. -/
theorem threeTripleWeight (w internalEdges : Nat)
    (count : w + 2 * internalEdges = 9) (maxEdges : internalEdges ≤ 3) :
    3 ≤ w := by
  omega

/-- A block-count model for a point set with no contained 3-flat:
an arbitrary partition with p planes cannot beat the pairing baseline. -/
theorem partitionBound (M p l s : Nat) (h : M = 4 * p + 2 * l + s) :
    (M + 1) / 2 ≤ p + (p + l + s) := by
  omega

/-- Pair every remaining pair of points and leave one singleton if needed. -/
theorem partitionAttained (M p : Nat) (h : 4 * p ≤ M) :
    ∃ l s : Nat, s ≤ 1 ∧ M = 4 * p + 2 * l + s ∧
      (M + 1) / 2 = p + (p + l + s) := by
  refine ⟨(M - 4 * p) / 2, (M - 4 * p) % 2, ?_, ?_, ?_⟩ <;> omega

/-- On the construction, the cost difference controls the independent-set
error whenever the source optimum alpha bounds all plane packings. -/
theorem approximationError (M alpha p l s optimum : Nat)
    (h : M = 4 * p + 2 * l + s) (hp : p ≤ alpha)
    (hopt : (M + 1) / 2 = alpha + optimum) :
    alpha - p ≤ p + l + s - optimum := by
  omega

inductive RowTree where
  | leaf (cost : Nat)
  | branch (left right : RowTree)

def leaves : RowTree → Nat
  | .leaf _ => 1
  | .branch l r => leaves l + leaves r

def total : RowTree → Nat
  | .leaf c => c
  | .branch l r => total l + total r

def choose : RowTree → Nat → Nat
  | .leaf c, _ => c
  | .branch l r, bound =>
    if total l ≤ leaves l * bound then choose l bound else choose r bound

/-- Deterministic conditional expectation, in the row-selection tree.
The hypothesis is an exact total over its equally likely leaves. -/
theorem choose_bound (t : RowTree) (bound : Nat)
    (h : total t ≤ leaves t * bound) : choose t bound ≤ bound := by
  induction t with
  | leaf c => simpa [choose, total, leaves] using h
  | branch l r ihl ihr =>
    simp only [total, leaves, Nat.add_mul] at h
    unfold choose
    split
    next hl => exact ihl hl
    next hl => exact ihr (by omega)


def binaryRows : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryRows n).map (false :: ·) ++ (binaryRows n).map (true :: ·)

def parityDot : List Bool → List Bool → Bool
  | a :: r, b :: v => ((a && b) ^^ parityDot r v)
  | _, _ => false

theorem count_complement {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p + xs.countP (fun x => !p x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [hx] <;> omega

theorem half_rows (v : List Bool) (hv : v.any id = true) :
    2 * (binaryRows v.length).countP (fun r => parityDot r v) =
      (binaryRows v.length).length := by
  induction v with
  | nil => simp at hv
  | cons b v ih =>
    simp only [List.length_cons, binaryRows, List.countP_append, List.countP_map,
      List.length_append, List.length_map, Function.comp_def, parityDot]
    cases b with
    | false =>
      have h : v.any id = true := by simpa using hv
      simp
      have hh := ih h
      omega
    | true =>
      simp
      have hh := count_complement (fun r => parityDot r v) (binaryRows v.length)
      omega


def crossingCost (vs : List (List Bool)) (r : List Bool) : Nat :=
  vs.countP (fun v => parityDot r v)

theorem sum_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_indicator {α : Type} (f : α → Bool) (xs : List α) :
    (xs.map (fun x => if f x then 1 else 0)).sum = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    omega

theorem sum_count_columns (rs vs : List (List Bool)) :
    (rs.map (crossingCost vs)).sum =
      (vs.map (fun v => rs.countP (fun r => parityDot r v))).sum := by
  induction rs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    induction vs with
    | nil => rfl
    | cons v vs ih => simpa [List.sum_cons] using ih
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [sum_map_add, sum_map_indicator, ih]
    unfold crossingCost
    exact Nat.add_comm _ _

theorem sum_map_twice {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map (fun x => 2 * f x)).sum = 2 * (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem rows_positive (d : Nat) : 0 < (binaryRows d).length := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [binaryRows, List.length_append, List.length_map]
    omega

theorem row_average (d : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) :
    2 * ((binaryRows d).map (crossingCost vs)).sum = (binaryRows d).length * vs.length := by
  rw [sum_count_columns]
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := h v (by simp)
    have hh := half_rows v hv.2
    rw [hv.1] at hh
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    rw [Nat.mul_add, hh, ih (fun w hw => h w (by simp [hw])), Nat.add_comm]

theorem exists_above_average (α : Type) (x : α) (xs : List α) (f : α → Nat) (n : Nat)
    (h : (x :: xs).length * n ≤ ((x :: xs).map f).sum) :
    ∃ y ∈ x :: xs, n ≤ f y := by
  induction xs generalizing x with
  | nil => exact ⟨x, by simp, by simpa using h⟩
  | cons z xs ih =>
    by_cases hx : n ≤ f x
    · exact ⟨x, by simp, hx⟩
    · apply Exists.imp (p := fun y => y ∈ z :: xs ∧ n ≤ f y)
        (fun y hy => ⟨by simp [hy.1], hy.2⟩)
      apply ih z
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul] at h ⊢
      omega

theorem exists_separating_row (d : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) :
    ∃ r ∈ binaryRows d, (vs.length + 1) / 2 ≤ crossingCost vs r := by
  have ha := row_average d vs h
  have hp := rows_positive d
  cases hh : binaryRows d with
  | nil => simp [hh] at hp
  | cons r rs =>
    rw [hh] at ha
    have hprod : (r :: rs).length * vs.length ≤
        ((r :: rs).map (fun row => 2 * crossingCost vs row)).sum := by
      rw [sum_map_twice, ha]
      exact Nat.le_refl _
    obtain ⟨row, hrow, hcost⟩ := exists_above_average _ r rs _ _ hprod
    exact ⟨row, hrow, by omega⟩


def activeVectors (rs vs : List (List Bool)) : List (List Bool) :=
  vs.filter (fun v => !(rs.any (fun r => parityDot r v)))

theorem active_cons (r : List Bool) (rs vs : List (List Bool)) :
    activeVectors (r :: rs) vs =
      activeVectors rs (vs.filter (fun v => !parityDot r v)) := by
  simp only [activeVectors, List.any_cons, Bool.not_or, List.filter_filter, Bool.and_comm]

theorem exists_short_separating_rows (t d : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) :
    ∃ rs : List (List Bool), rs.length = t ∧
      (∀ r ∈ rs, r ∈ binaryRows d) ∧
      2 ^ t * (activeVectors rs vs).length ≤ vs.length := by
  induction t generalizing vs with
  | zero => exact ⟨[], rfl, by simp, by simpa [activeVectors] using (List.length_filter_le (p := fun _ : List Bool => true) (l := vs))⟩
  | succ t ih =>
    obtain ⟨r, hr, hc⟩ := exists_separating_row d vs h
    let ws := vs.filter (fun v => !parityDot r v)
    have hw : ∀ v ∈ ws, v.length = d ∧ v.any id = true := by
      intro v hv
      exact h v ((List.mem_filter.mp hv).1)
    obtain ⟨rs, hl, hrs, hm⟩ := ih ws hw
    have hs : 2 * ws.length ≤ vs.length := by
      have he := count_complement (fun v => parityDot r v) vs
      rw [List.countP_eq_length_filter (p := fun v => !parityDot r v)] at he
      change crossingCost vs r + ws.length = vs.length at he
      omega
    refine ⟨r :: rs, by simp [hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · simpa [hx] using hr
      · exact hrs x hx
    · rw [active_cons, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hm) hs

theorem separates_all (t d : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true)
    (ht : vs.length < 2 ^ t) :
    ∃ rs : List (List Bool), rs.length = t ∧
      (∀ r ∈ rs, r ∈ binaryRows d) ∧ activeVectors rs vs = [] := by
  obtain ⟨rs, hl, hr, hm⟩ := exists_short_separating_rows t d vs h
  refine ⟨rs, hl, hr, ?_⟩
  cases ha : activeVectors rs vs with
  | nil => rfl
  | cons v vss =>
    rw [ha] at hm
    have hpos : 1 ≤ (v :: vss).length := by simp
    have hbad := Nat.le_trans (Nat.mul_le_mul_left (2 ^ t) hpos) hm
    simp only [Nat.mul_one] at hbad
    omega


def xorVector : List Bool → List Bool → List Bool
  | a :: xs, b :: ys => (a ^^ b) :: xorVector xs ys
  | _, _ => []

theorem parity_linear (r x y : List Bool) (h : x.length = y.length) :
    parityDot r (xorVector x y) = (parityDot r x ^^ parityDot r y) := by
  induction r generalizing x y with
  | nil => rfl
  | cons a r ih =>
    cases x with
    | nil =>
      cases y with
      | nil => rfl
      | cons b y => simp at h
    | cons b x =>
      cases y with
      | nil => simp at h
      | cons c y =>
        have h' : x.length = y.length := by simpa using h
        have hh := ih x y h'
        cases a <;> cases b <;> cases c <;>
          simp [parityDot, xorVector, hh]

theorem row_detects (rs vs : List (List Bool)) (h : activeVectors rs vs = [])
    (v : List Bool) (hv : v ∈ vs) :
    ∃ r ∈ rs, parityDot r v = true := by
  apply List.any_eq_true.mp
  cases hh : rs.any (fun r => parityDot r v) with
  | true => rfl
  | false =>
    have hbad : v ∈ activeVectors rs vs := List.mem_filter.mpr ⟨hv, by simp [hh]⟩
    rw [h] at hbad
    simp at hbad

theorem row_images_differ (rs vs : List (List Bool)) (h : activeVectors rs vs = [])
    (x y : List Bool) (hxy : x.length = y.length)
    (hv : xorVector x y ∈ vs) :
    rs.map (fun r => parityDot r x) ≠ rs.map (fun r => parityDot r y) := by
  obtain ⟨r, hr, hd⟩ := row_detects rs vs h _ hv
  rw [parity_linear r x y hxy] at hd
  intro he
  have eq_at : ∀ l : List (List Bool), r ∈ l →
      l.map (fun q => parityDot q x) = l.map (fun q => parityDot q y) →
      parityDot r x = parityDot r y := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro hm hm'
      simp only [List.map_cons, List.cons.injEq] at hm'
      rcases List.mem_cons.mp hm with hq | hl
      · simpa [hq] using hm'.1
      · exact ih hl hm'.2
  rw [eq_at rs hr he] at hd
  simp at hd

#print axioms parity_linear
#print axioms row_images_differ
#print axioms separates_all
#print axioms exists_separating_row

#print axioms half_rows

#print axioms noThreeFlat
#print axioms threeTripleWeight
#print axioms partitionBound
#print axioms partitionAttained
#print axioms approximationError
#print axioms choose_bound

end AffinePartitionCore
