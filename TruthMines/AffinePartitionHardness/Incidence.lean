import Std

set_option autoImplicit false

namespace AffinePartitionIncidence

/-- One coordinate across the four selected point supports. Missing
triple points in the two- and three-point cases are padded with zero. -/
structure Incidence where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def indicator (b : Bool) : Nat := if b then 1 else 0

def weight (q : Incidence) : Nat :=
  indicator q.a + indicator q.b + indicator q.c + indicator q.d

def pairScore (q : Incidence) : Nat :=
  indicator (q.a && q.b) + indicator (q.a && q.c) + indicator (q.a && q.d) +
  indicator (q.b && q.c) + indicator (q.b && q.d) + indicator (q.c && q.d)

def parity (q : Incidence) : Nat := weight q % 2

def sumBy (f : Incidence → Nat) (cs : List Incidence) : Nat := (cs.map f).sum

theorem coordinate_count (q : Incidence) (h : weight q ≤ 2) :
    parity q + 2 * pairScore q = weight q := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [weight, parity, pairScore, indicator] at h ⊢

theorem total_count (cs : List Incidence)
    (h : ∀ q ∈ cs, weight q ≤ 2) :
    sumBy parity cs + 2 * sumBy pairScore cs = sumBy weight cs := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    have hq := coordinate_count q (h q (by simp))
    have hc := ih (fun z hz => h z (by simp [hz]))
    simp only [sumBy, List.map_cons, List.sum_cons] at hc ⊢
    omega

theorem sumBy_add (f g : Incidence → Nat) (cs : List Incidence) :
    sumBy (fun q => f q + g q) cs = sumBy f cs + sumBy g cs := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    simp only [sumBy, List.map_cons, List.sum_cons] at ih ⊢
    omega

def ab (cs : List Incidence) : Nat := sumBy (fun q => indicator (q.a && q.b)) cs
def ac (cs : List Incidence) : Nat := sumBy (fun q => indicator (q.a && q.c)) cs
def ad (cs : List Incidence) : Nat := sumBy (fun q => indicator (q.a && q.d)) cs
def bc (cs : List Incidence) : Nat := sumBy (fun q => indicator (q.b && q.c)) cs
def bd (cs : List Incidence) : Nat := sumBy (fun q => indicator (q.b && q.d)) cs
def cd (cs : List Incidence) : Nat := sumBy (fun q => indicator (q.c && q.d)) cs

theorem pair_sum (cs : List Incidence) :
    sumBy pairScore cs = ab cs + ac cs + ad cs + bc cs + bd cs + cd cs := by
  unfold pairScore ab ac ad bc bd cd
  simp only [sumBy_add]

/-- Two distinct weight-three vectors sharing at most one coordinate
cannot be cancelled by two units. -/
theorem two_triples (cs : List Incidence)
    (h : ∀ q ∈ cs, weight q ≤ 2)
    (ht : sumBy weight cs = 6)
    (hab : ab cs ≤ 1)
    (hac : ac cs = 0) (had : ad cs = 0)
    (hbc : bc cs = 0) (hbd : bd cs = 0) (hcd : cd cs = 0) :
    4 ≤ sumBy parity cs := by
  have ht' := total_count cs h
  rw [pair_sum] at ht'
  omega

/-- Three distinct weight-three vectors with pairwise intersection at
most one cannot be cancelled by one unit. -/
theorem three_triples (cs : List Incidence)
    (h : ∀ q ∈ cs, weight q ≤ 2)
    (ht : sumBy weight cs = 9)
    (hab : ab cs ≤ 1) (hac : ac cs ≤ 1) (hbc : bc cs ≤ 1)
    (had : ad cs = 0) (hbd : bd cs = 0) (hcd : cd cs = 0) :
    3 ≤ sumBy parity cs := by
  have ht' := total_count cs h
  rw [pair_sum] at ht'
  omega

/-- Four distinct weight-three vectors can XOR to zero only when all
six different pairs share one coordinate. For vertex incidence triples
this forces a K4; subcubic graphs have no such component after removal. -/
theorem four_triples (cs : List Incidence)
    (h : ∀ q ∈ cs, weight q ≤ 2)
    (ht : sumBy weight cs = 12) (hz : sumBy parity cs = 0)
    (hab : ab cs ≤ 1) (hac : ac cs ≤ 1) (had : ad cs ≤ 1)
    (hbc : bc cs ≤ 1) (hbd : bd cs ≤ 1) (hcd : cd cs ≤ 1) :
    ab cs = 1 ∧ ac cs = 1 ∧ ad cs = 1 ∧ bc cs = 1 ∧ bd cs = 1 ∧ cd cs = 1 := by
  have ht' := total_count cs h
  rw [pair_sum] at ht'
  omega

theorem absent_pair_rules_out_four (cs : List Incidence)
    (h : ∀ q ∈ cs, weight q ≤ 2) (ht : sumBy weight cs = 12)
    (hab : ab cs ≤ 1) (hac : ac cs ≤ 1) (had : ad cs ≤ 1)
    (hbc : bc cs ≤ 1) (hbd : bd cs ≤ 1) (hcd : cd cs ≤ 1)
    (hAbsent : ab cs = 0 ∨ ac cs = 0 ∨ ad cs = 0 ∨ bc cs = 0 ∨ bd cs = 0 ∨ cd cs = 0) :
    sumBy parity cs ≠ 0 := by
  intro hz
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := four_triples cs h ht hz hab hac had hbc hbd hcd
  omega


def xorCoordinate (q : Incidence) : Bool := q.a ^^ q.b ^^ q.c ^^ q.d

theorem parity_is_xor (q : Incidence) :
    parity q = indicator (xorCoordinate q) := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem count_occurrences (f : Incidence → Bool) (cs : List Incidence) :
    sumBy (fun q => indicator (f q)) cs = cs.countP f := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    simp only [sumBy, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih]
    unfold indicator
    exact Nat.add_comm _ _

theorem parity_counts_xor (cs : List Incidence) :
    sumBy parity cs = cs.countP xorCoordinate := by
  have h : parity = (fun q => indicator (xorCoordinate q)) := funext parity_is_xor
  rw [h, count_occurrences]

theorem counts_vertex_supports (cs : List Incidence) :
    sumBy weight cs = cs.countP Incidence.a + cs.countP Incidence.b +
      cs.countP Incidence.c + cs.countP Incidence.d := by
  unfold weight
  simp only [sumBy_add, count_occurrences]

inductive GraphCoord where
  | edge (u v : Nat)
  | privateTag (v tag : Nat)

def supports (v : Nat) (q : GraphCoord) : Bool :=
  match q with
  | .edge a b => (v == a) || (v == b)
  | .privateTag a _ => v == a

def asIncidence (a b c d : Nat) (q : GraphCoord) : Incidence :=
  ⟨supports a q, supports b q, supports c q, supports d q⟩

def edgeHasEndpoints (u v : Nat) (q : GraphCoord) : Prop :=
  match q with
  | .edge a b => (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  | .privateTag _ _ => False

theorem private_or_edge_shared (u v : Nat) (q : GraphCoord) (h : u ≠ v) :
    (supports u q && supports v q) = true ↔ edgeHasEndpoints u v q := by
  cases q with
  | edge a b =>
    simp only [supports, edgeHasEndpoints, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq]
    constructor
    · rintro ⟨hu|hu,hv|hv⟩ <;> grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  | privateTag a tag =>
    simp only [supports, edgeHasEndpoints, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h' => h (h'.1.trans h'.2.symm), False.elim⟩

theorem two_endpoints_bound (a b c d : Nat) (q : GraphCoord)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    weight (asIncidence a b c d q) ≤ 2 := by
  cases q <;> simp only [weight, asIncidence, supports, indicator, Bool.or_eq_true,
    beq_iff_eq] <;> grind


inductive Arity where
  | zero | one | two | three | four

def triplePart (k : Arity) (q : Incidence) : Incidence :=
  match k with
  | .zero => ⟨false,false,false,false⟩
  | .one => ⟨q.a,false,false,false⟩
  | .two => ⟨q.a,q.b,false,false⟩
  | .three => ⟨q.a,q.b,q.c,false⟩
  | .four => q

def unitPart (k : Arity) (q : Incidence) : Incidence :=
  match k with
  | .zero => q
  | .one => ⟨false,q.b,q.c,q.d⟩
  | .two => ⟨false,false,q.c,q.d⟩
  | .three => ⟨false,false,false,q.d⟩
  | .four => ⟨false,false,false,false⟩

def arityValue (k : Arity) : Nat :=
  match k with
  | .zero => 0 | .one => 1 | .two => 2 | .three => 3 | .four => 4

theorem parity_split (k : Arity) (q : Incidence) (h : parity q = 0) :
    parity (triplePart k q) = parity (unitPart k q) := by
  obtain ⟨a,b,c,d⟩ := q
  cases k <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [parity, triplePart, unitPart, weight, indicator] at h ⊢

theorem parity_eq_weight_of_at_most_one (q : Incidence) (h : weight q ≤ 1) :
    parity q = weight q := by
  unfold parity
  omega

theorem sumBy_map (f : Incidence → Nat) (m : Incidence → Incidence)
    (cs : List Incidence) : sumBy f (cs.map m) = sumBy (fun q => f (m q)) cs := by
  simp [sumBy, List.map_map, Function.comp_def]

theorem sumBy_congr (f g : Incidence → Nat) (cs : List Incidence)
    (h : ∀ q ∈ cs, f q = g q) : sumBy f cs = sumBy g cs := by
  induction cs with
  | nil => rfl
  | cons q cs ih =>
    simp only [sumBy, List.map_cons, List.sum_cons] at ih ⊢
    rw [h q (by simp), ih (fun z hz => h z (by simp [hz]))]

theorem balanced_parts (k : Arity) (cs : List Incidence)
    (hzero : ∀ q ∈ cs, parity q = 0)
    (hu : ∀ q ∈ cs, weight (unitPart k q) ≤ 1) :
    sumBy parity (cs.map (triplePart k)) = sumBy weight (cs.map (unitPart k)) := by
  simp only [sumBy_map]
  apply sumBy_congr
  intro q hq
  rw [parity_split k q (hzero q hq), parity_eq_weight_of_at_most_one _ (hu q hq)]

theorem sumBy_zero (cs : List Incidence) : sumBy (fun _ => 0) cs = 0 := by
  induction cs with
  | nil => rfl
  | cons q cs ih => simpa [sumBy, List.sum_cons] using ih

/-- At the support-table level, a zero XOR among four distinct constructed
points has exactly one triple column. The hypotheses express exactly the
row weights of triples and units, pairwise simple-graph incidence, and
absence of a clique on four selected triple vertices. -/
theorem exactly_one_triple (k : Arity) (cs : List Incidence)
    (hzero : ∀ q ∈ cs, parity q = 0)
    (hu : ∀ q ∈ cs, weight (unitPart k q) ≤ 1)
    (ht : ∀ q ∈ cs, weight (triplePart k q) ≤ 2)
    (hw : sumBy weight (cs.map (triplePart k)) = 3 * arityValue k)
    (huw : sumBy weight (cs.map (unitPart k)) = 4 - arityValue k)
    (hab : ab (cs.map (triplePart k)) ≤ 1)
    (hac : ac (cs.map (triplePart k)) ≤ 1)
    (had : ad (cs.map (triplePart k)) ≤ 1)
    (hbc : bc (cs.map (triplePart k)) ≤ 1)
    (hbd : bd (cs.map (triplePart k)) ≤ 1)
    (hcd : cd (cs.map (triplePart k)) ≤ 1)
    (hm : ab (cs.map (triplePart k)) = 0 ∨ ac (cs.map (triplePart k)) = 0 ∨
      ad (cs.map (triplePart k)) = 0 ∨ bc (cs.map (triplePart k)) = 0 ∨
      bd (cs.map (triplePart k)) = 0 ∨ cd (cs.map (triplePart k)) = 0) : k = .one := by
  have hb := balanced_parts k cs hzero hu
  rw [huw] at hb
  have ht' : ∀ q ∈ cs.map (triplePart k), weight q ≤ 2 := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ht z hz
  cases k with
  | zero =>
    simp [sumBy_map, triplePart, parity, weight, indicator, sumBy_zero, arityValue] at hb
  | one => rfl
  | two =>
    have hh := two_triples (cs.map (triplePart .two)) ht' hw hab
      (by simp [ac, sumBy_map, triplePart, indicator, sumBy_zero])
      (by simp [ad, sumBy_map, triplePart, indicator, sumBy_zero])
      (by simp [bc, sumBy_map, triplePart, indicator, sumBy_zero])
      (by simp [bd, sumBy_map, triplePart, indicator, sumBy_zero])
      (by simp [cd, sumBy_map, triplePart, indicator, sumBy_zero])
    simp [arityValue] at hb
    omega
  | three =>
    have hh := three_triples (cs.map (triplePart .three)) ht' hw hab hac hbc
      (by simp [ad, sumBy_map, triplePart, indicator, sumBy_zero])
      (by simp [bd, sumBy_map, triplePart, indicator, sumBy_zero])
      (by simp [cd, sumBy_map, triplePart, indicator, sumBy_zero])
    simp [arityValue] at hb
    omega
  | four =>
    have hh := absent_pair_rules_out_four (cs.map (triplePart .four)) ht' hw
      hab hac had hbc hbd hcd hm
    exact (hh hb).elim

theorem one_triple_support (q : Incidence) (h : parity q = 0)
    (hu : weight (unitPart .one q) ≤ 1) :
    q.a = (q.b || q.c || q.d) := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [parity, weight, unitPart, indicator] at h hu ⊢

#print axioms exactly_one_triple
#print axioms one_triple_support
#print axioms parity_counts_xor
#print axioms counts_vertex_supports
#print axioms private_or_edge_shared
#print axioms two_endpoints_bound
#print axioms two_triples
#print axioms three_triples
#print axioms four_triples
#print axioms absent_pair_rules_out_four

end AffinePartitionIncidence
