import TruthMines.AffinePartitionHardness.EndToEnd

set_option autoImplicit false

namespace AffinePartitionGreedy
open AffinePartitionCore AffinePartitionTruthTable AffinePartitionConstruction
  AffinePartitionTransfer AffinePartitionCompressedGeometry AffinePartitionGeometry
  AffinePartitionEndToEnd

abbrev State := Bool × List Bool

/-- One remaining constraint after the chosen prefix: the accumulated
parity and the unread suffix of its vector. -/
def next (b : Bool) (s : State) : State :=
  match s.2 with
  | [] => s
  | a :: as => (s.1 ^^ (b && a), as)

def expectedTwice (s : State) : Nat :=
  if s.2.any id then 1 else if s.1 then 0 else 2

def potential (ss : List State) : Nat := (ss.map expectedTwice).sum

def advance (b : Bool) (ss : List State) : List State := ss.map (next b)

def pickBit (ss : List State) : Bool :=
  decide (potential (advance true ss) < potential (advance false ss))

def greedyRow : Nat → List State → List Bool
  | 0, _ => []
  | d+1, ss => let b := pickBit ss; b :: greedyRow d (advance b ss)

def completed (r : List Bool) (s : State) : Bool := s.1 ^^ parityDot r s.2

def remaining (r : List Bool) (ss : List State) : Nat :=
  ss.countP (fun s => !completed r s)

theorem item_average (s : State) :
    expectedTwice (next false s) + expectedTwice (next true s) =
      2 * expectedTwice s := by
  obtain ⟨p, v⟩ := s
  cases v with
  | nil => cases p <;> decide
  | cons a as =>
    cases ha : as.any id <;> cases p <;> cases a <;>
      simp [next,expectedTwice,List.any_cons,ha]

theorem potential_average (ss : List State) :
    potential (advance false ss) + potential (advance true ss) = 2 * potential ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hi := item_average s
    simp only [potential,advance,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem chosen_nonincrease (ss : List State) :
    potential (advance (pickBit ss) ss) ≤ potential ss := by
  have h := potential_average ss
  unfold pickBit
  by_cases he : potential (advance true ss) < potential (advance false ss)
  · simp only [he, decide_true]
    omega
  · simp only [he, decide_false]
    omega

theorem completed_after (b : Bool) (r : List Bool) (s : State) :
    completed r (next b s) = completed (b :: r) s := by
  obtain ⟨p,v⟩ := s
  cases v with
  | nil => cases r <;> rfl
  | cons a as =>
    change ((p ^^ (b && a)) ^^ parityDot r as) =
      (p ^^ ((b && a) ^^ parityDot r as))
    exact Bool.xor_assoc _ _ _

theorem remaining_recurse (b : Bool) (r : List Bool) (ss : List State) :
    remaining (b :: r) ss = remaining r (advance b ss) := by
  unfold remaining advance
  rw [List.countP_map]
  apply List.countP_congr
  intro s _
  simp [completed_after]

theorem next_width (b : Bool) (s : State) (d : Nat) (h : s.2.length = d+1) :
    (next b s).2.length = d := by
  obtain ⟨p,v⟩ := s
  cases v with
  | nil => simp at h
  | cons a as => simpa [next] using h

theorem advance_width (ss : List State) (b : Bool) (d : Nat)
    (h : ∀ s ∈ ss, s.2.length = d+1) :
    ∀ s ∈ advance b ss, s.2.length = d := by
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  exact next_width b p d (h p hp)

theorem base_cost (ss : List State)
    (h : ∀ s ∈ ss, s.2.length = 0) : 2 * remaining [] ss = potential ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hv := List.eq_nil_of_length_eq_zero (h s (by simp))
    have ht := ih (fun p hp => h p (by simp [hp]))
    simp only [potential,remaining,List.map_cons,List.sum_cons,List.countP_cons] at ht ⊢
    obtain ⟨p,v⟩ := s
    change v = [] at hv
    subst v
    cases p <;> simp [expectedTwice,completed,parityDot] at ht ⊢ <;> omega

theorem greedyRow_length (d : Nat) (ss : List State) : (greedyRow d ss).length = d := by
  induction d generalizing ss with
  | zero => rfl
  | succ d ih =>
    simp [greedyRow,ih]

theorem greedy_bound (d : Nat) (ss : List State)
    (h : ∀ s ∈ ss, s.2.length = d) :
    2 * remaining (greedyRow d ss) ss ≤ potential ss := by
  induction d generalizing ss with
  | zero => exact Nat.le_of_eq (base_cost ss h)
  | succ d ih =>
    simp only [greedyRow]
    rw [remaining_recurse]
    exact Nat.le_trans (ih _ (advance_width ss _ _ h)) (chosen_nonincrease ss)

def start (vs : List (List Bool)) : List State := vs.map (fun v => (false,v))

theorem start_cost (vs : List (List Bool)) (h : ∀ v ∈ vs, v.any id = true) :
    potential (start vs) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ht := ih (fun w hw => h w (by simp [hw]))
    have hv := h v (by simp)
    simp only [potential,start,List.map_cons,List.sum_cons] at ht ⊢
    rw [ht]
    simp [expectedTwice,hv,Nat.add_comm]

theorem start_width (d : Nat) (vs : List (List Bool)) (h : ∀ v ∈ vs,v.length=d) :
    ∀ s ∈ start vs, s.2.length = d := by
  intro s hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  exact h v hv

def survived (r : List Bool) (vs : List (List Bool)) : List (List Bool) :=
  vs.filter (fun v => !parityDot r v)

def fastRow (d : Nat) (vs : List (List Bool)) : List Bool :=
  greedyRow d (start vs)

theorem fastRow_halves (d : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) :
    2 * (survived (fastRow d vs) vs).length ≤ vs.length := by
  have hh := greedy_bound d (start vs) (start_width d vs (fun v hv => (h v hv).1))
  rw [start_cost vs (fun v hv => (h v hv).2)] at hh
  simp only [remaining,start,List.countP_map,Function.comp_def,completed,Bool.false_xor] at hh
  rw [List.countP_eq_length_filter] at hh
  exact hh


def fastRows (d : Nat) : Nat → List (List Bool) → List (List Bool)
  | 0, _ => []
  | t+1, vs => let r := fastRow d vs; r :: fastRows d t (survived r vs)

theorem fastRows_length (d t : Nat) (vs : List (List Bool)) :
    (fastRows d t vs).length = t := by
  induction t generalizing vs with
  | zero => rfl
  | succ t ih => simp [fastRows,ih]

theorem fastRows_halves (d t : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) :
    2^t * (activeVectors (fastRows d t vs) vs).length ≤ vs.length := by
  induction t generalizing vs with
  | zero =>
    simpa [fastRows,activeVectors] using
      (List.length_filter_le (fun _ : List Bool => true) vs)
  | succ t ih =>
    let r := fastRow d vs
    let vs' := survived r vs
    have h' : ∀ v ∈ vs', v.length = d ∧ v.any id = true := by
      intro v hv
      exact h v (List.mem_filter.mp hv).1
    have hs : 2 * vs'.length ≤ vs.length := fastRow_halves d vs h
    change 2^(t+1) * (activeVectors (r :: fastRows d t vs') vs).length ≤ vs.length
    rw [active_cons]
    change 2^(t+1) * (activeVectors (fastRows d t vs') vs').length ≤ vs.length
    rw [Nat.pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih vs' h')) hs

theorem fastRows_separate (d t : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) (ht : vs.length < 2^t) :
    activeVectors (fastRows d t vs) vs = [] := by
  have hh := fastRows_halves d t vs h
  cases he : activeVectors (fastRows d t vs) vs with
  | nil => rfl
  | cons v as =>
    rw [he] at hh
    have hl : 1 ≤ (v :: as).length := by simp
    have hbad := Nat.le_trans (Nat.mul_le_mul_left (2^t) hl) hh
    simp only [Nat.mul_one] at hbad
    omega

/-- An explicit upper-charge model: advancing and evaluating each of the
two possible next-bit states costs at most d+2 state/bit units per row
constraint at a level with d+1 unread coordinates. It does not pretend
to be a machine-checked bound on Lean evaluator or bit-machine time. -/
def rowCharge : Nat → List State → Nat
  | 0, _ => 0
  | d+1, ss => 2 * ss.length * (d+2) + rowCharge d (advance (pickBit ss) ss)

theorem rowCharge_bound (d : Nat) (ss : List State) :
    rowCharge d ss ≤ 2 * ss.length * (d * (d+1)) := by
  induction d generalizing ss with
  | zero => simp [rowCharge]
  | succ d ih =>
    have hs := ih (advance (pickBit ss) ss)
    simp only [advance,List.length_map] at hs
    change 2 * ss.length * (d+2) + rowCharge d (advance (pickBit ss) ss) ≤
      2 * ss.length * ((d+1)*(d+2))
    apply Nat.le_trans (Nat.add_le_add_left hs _)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    calc
      (d+2) + d*(d+1) ≤ 2*(d+1) + d*(d+1) := by omega
      _ = (d+1)*(d+2) := by
        rw [Nat.mul_comm (d+1) (d+2), Nat.add_mul, Nat.add_comm]


def compressionCharge (d : Nat) : Nat → List (List Bool) → Nat
  | 0, _ => 0
  | t+1, vs => rowCharge d (start vs) + compressionCharge d t (survived (fastRow d vs) vs)

theorem compressionCharge_bound (d t : Nat) (vs : List (List Bool))
    (h : ∀ v ∈ vs, v.length = d ∧ v.any id = true) :
    compressionCharge d t vs ≤ 4 * vs.length * (d * (d+1)) := by
  induction t generalizing vs with
  | zero => simp [compressionCharge]
  | succ t ih =>
    let ws := survived (fastRow d vs) vs
    have hp : ∀ v ∈ ws, v.length = d ∧ v.any id = true :=
      fun v hv => h v (List.mem_filter.mp hv).1
    have hh : 2 * ws.length ≤ vs.length := fastRow_halves d vs h
    have hcost := rowCharge_bound d (start vs)
    simp only [start,List.length_map] at hcost
    have hmul : 4 * ws.length ≤ 2 * vs.length := by omega
    have hsum := Nat.add_le_add hcost
      (Nat.le_trans (ih ws hp) (Nat.mul_le_mul_right _ hmul))
    change rowCharge d (start vs) + compressionCharge d t ws ≤ 4 * vs.length * (d*(d+1))
    exact Nat.le_trans hsum (by
      rw [← Nat.add_mul]
      have he : 2 * vs.length + 2 * vs.length = 4 * vs.length := by omega
      rw [he]; exact Nat.le_refl _)

def fastCompressionRows (d : Nat) (xs : List (List Bool)) : List (List Bool) :=
  let vs := nonzeroSums xs
  fastRows d (vs.length.log2+1) vs

def fastTable (d : Nat) (xs : List (List Bool)) : List Bool :=
  let rs := fastCompressionRows d xs
  tableOf rs.length (xs.map (rowImage rs))

theorem fast_compression_correct (d : Nat) (xs : List (List Bool))
    (h : ∀ a ∈ xs, a.length = d) :
    ∀ v ∈ sumCandidates xs,
      (rowImage (fastCompressionRows d xs) v).any id = v.any id := by
  have hvs : ∀ v ∈ nonzeroSums xs, v.length = d ∧ v.any id = true := by
    intro v hv
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hv
    exact ⟨length_candidate d xs h v hm,hv⟩
  have hz := fastRows_separate d ((nonzeroSums xs).length.log2+1) (nonzeroSums xs)
    hvs Nat.lt_log2_self
  intro v hv
  cases hzero : v.any id with
  | false => exact row_image_zero_preserved _ v hzero
  | true =>
    have hm : v ∈ nonzeroSums xs := List.mem_filter.mpr ⟨hv,hzero⟩
    obtain ⟨r,hr,hpar⟩ := row_detects _ _ hz v hm
    exact List.any_eq_true.mpr ⟨parityDot r v,List.mem_map.mpr ⟨r,hr,rfl⟩,hpar⟩

theorem fast_table_bound (d : Nat) (xs : List (List Bool)) (hne : xs ≠ []) :
    (fastTable d xs).length ≤ 2 * (xs.length^2 + xs.length^4) := by
  let vc := (nonzeroSums xs).length
  have hvc : vc ≤ xs.length^2 + xs.length^4 := by
    rw [← candidate_count xs]
    exact List.length_filter_le _ _
  have htotal : 0 < xs.length^2 + xs.length^4 := by
    have hx : 0 < xs.length := List.length_pos_iff.mpr hne
    exact Nat.add_pos_left (Nat.pow_pos hx) _
  simp only [fastTable,tableOf_length,fastCompressionRows,fastRows_length]
  change 2 ^ (vc.log2+1) ≤ 2 * (xs.length^2 + xs.length^4)
  rw [Nat.pow_succ,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  by_cases hv : vc = 0
  · rw [hv]
    simpa using (Nat.succ_le_of_lt htotal)
  · exact Nat.le_trans (Nat.log2_self_le hv) hvc


theorem fast_graph_table (A : GraphInput) (hno : OriginalNoCliqueFour A)
    (hverts : A.vertices ≠ []) :
    let d := (coordinates A).length
    let xs := graphBits (graphCoordinates A) A.vertices
    let rs := fastCompressionRows d xs
    let ys := xs.map (rowImage rs)
    (fastTable d xs).length ≤ 2 * ((A.vertices.length+d)^2 + (A.vertices.length+d)^4) ∧
    (∀ k, k ≤ pairingBaseline A →
      ((∃ vs : List Nat, OriginalIndependent A vs ∧ (∀ v ∈ vs, v ∈ A.vertices) ∧ k ≤ vs.length) ↔
        AdmissibleCost ys (pairingBaseline A - k))) ∧
    (∀ o u v w : Vec rs.length, (∀ s, bitsOf (atFrame o u v w s) ∈ ys) →
      (∀ ⦃a b⦄, atFrame o u v w a = atFrame o u v w b → a = b) → False) := by
  intro d xs rs ys
  have hthree := coordinate_weight_three A
  have hn : xs ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [xs,graphBits,AffinePartitionOptimum.pointLabels,List.length_map,List.length_append,
      List.length_finRange,List.length_nil] at hh
    exact hverts (List.eq_nil_of_length_eq_zero (by omega))
  have hw : ∀ a ∈ xs, a.length = d := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact bitsOf_width _
  have hsep := fast_compression_correct d xs hw
  have hpair : HasPairTest (rowImage rs) xs := by
    intro a ha b hb
    rw [← linear_image rs a b ((hw a ha).trans (hw b hb).symm)]
    exact hsep _ (pair_mem xs a b ha hb)
  have hplane : HasPlaneTest (rowImage rs) xs := by
    intro a ha b hb c hc e he
    rw [← linear_image_four rs a b c e ((hw a ha).trans (hw b hb).symm)
      ((hw a ha).trans (hw c hc).symm) ((hw a ha).trans (hw e he).symm)]
    exact hsep _ (four_mem xs a b c e ha hb hc he)
  refine ⟨?_,?_,?_⟩
  · simpa only [xs,d,graphBits,AffinePartitionOptimum.pointLabels,List.length_map,
      List.length_append,List.length_finRange] using fast_table_bound d xs hn
  · intro k hk
    exact (concrete_decision_reduction A hno k hk).symm.trans
      ((label_partition_iff_bits (graphCoordinates A) A.vertices hthree _).trans
        (partition_cost_invariant (rowImage rs) xs d _ hw hpair hplane))
  · intro o u v w hin hj
    exact no_new_three_frame xs (markBits (graphCoordinates A) A.vertices) (rowImage rs)
      hplane (graph_bits_marks _ _ hthree ((noClique_constructed A).mpr hno)) o u v w hin hj

#print axioms fast_graph_table
#print axioms fast_compression_correct
#print axioms fast_table_bound
#print axioms compressionCharge_bound
#print axioms fastRows_separate
#print axioms rowCharge_bound
#print axioms greedy_bound
#print axioms fastRow_halves

end AffinePartitionGreedy
