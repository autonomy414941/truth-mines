import TruthMines.EvasivenessTenVertices.Refutation

/-!
# Graph complexes on ten vertices and the conditions of a certificate

A set of graphs on the vertices 0, …, 9 is given by `Δ : Graph → Bool`. `GraphComplex Δ`
says that it is invariant under renaming the vertices, closed under taking subgraphs,
contains the graph without edges and does not contain the complete graph.

`eulerSum Δ 1 base orbits` is the sum of `(-1)^k` over all choices of `k` of the listed
edge sets whose union with `base` is in `Δ`. For orbits of a group on the edges, the empty
choice contributes 1 when `base` is in `Δ`, and the other choices contribute minus the Euler
characteristic of the fixed point set of the group: on `Δ` itself, on the link of an edge
that the group fixes (the edge is `base`), or on the deletion of such an edge (its orbit is
left out). So the sum is 1 minus that Euler characteristic when `base` is in `Δ`, and 0
when it is not, because then every term is 0. The fixed point theorems of Oliver say for
which groups the sum is 0, or 0 modulo a prime, when the complex is nonevasive. These
statements are not proved here: `State.Holds` is the form in which a theorem takes them as
hypotheses.

A `Certificate` lists such states with the isomorphism class of every graph that occurs.
`Certificate.sat` turns the hypotheses into a system of conditions on the 0/1 values of the
classes, and `Certificate.values` reads forced values from refutation trees.
-/

namespace TruthMines.EvasivenessTenVertices

/-- A graph on the vertices 0, …, 9, given by its adjacency relation. -/
abbrev Graph := Fin 10 → Fin 10 → Bool

/-- Bit `10 * a + b` of `m`. The basic operations are written out so that the kernel
evaluates them directly. -/
def adj (m a b : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m (Nat.add (Nat.mul 10 a) b)) 1) 1

/-- The graph of a number: `a` and `b` are adjacent when bit `10 * a + b` of `m` is set. -/
def ofMask (m : Nat) : Graph := fun a b => adj m a.val b.val

/-- `Δ` is the set of faces of a nontrivial complex of graphs. -/
structure GraphComplex (Δ : Graph → Bool) : Prop where
  /-- Renaming the vertices by an injective map does not change membership. -/
  invariant : ∀ (π : Fin 10 → Fin 10) (g : Graph), (∀ a b, π a = π b → a = b) →
    Δ (fun a b => g (π a) (π b)) = Δ g
  /-- A subgraph of a face is a face. -/
  monotone : ∀ g h : Graph, (∀ a b, h a b = true → g a b = true) → Δ g = true → Δ h = true
  /-- The graph without edges is a face. -/
  empty : Δ (fun _ _ => false) = true
  /-- The complete graph is no face. -/
  complete : Δ (fun a b => a != b) = false

/-- Digit `a` of `p`, counted from the last decimal digit. -/
def digit (p a : Nat) : Nat := Nat.mod (Nat.div p (Nat.pow 10 a)) 10

/-- The map of the vertices that a number encodes: `a` goes to digit `a` of `p`. -/
def image (p : Nat) (a : Fin 10) : Fin 10 := ⟨digit p a.val, Nat.mod_lt _ (by decide)⟩

/-- `allBelow n f` is `true` when `f a` is `true` for every `a < n`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem allBelow_spec {f : Nat → Bool} :
    ∀ {n : Nat}, allBelow n f = true → ∀ a, a < n → f a = true
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | n + 1, h, a, ha => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases h1 : a = n
    · rw [h1]
      exact h.1
    · exact allBelow_spec h.2 a (by omega)

/-- Whether two truth values are equal. -/
def same : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem eq_of_same : ∀ {x y : Bool}, same x y = true → x = y
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => by cases h
  | false, true, h => by cases h

/-- A number whose map undoes the map of `p` when that map is a permutation. -/
def inverse (p : Nat) : Nat :=
  (List.range 10).foldl (fun q a => q + a * 10 ^ digit p a) 0

/-- A test that the map of `p` is injective: the map of `inverse p` undoes it. -/
def isInjective (p : Nat) : Bool :=
  allBelow 10 fun a => Nat.beq (digit (inverse p) (digit p a)) a

theorem injective_of_isInjective {p : Nat} (h : isInjective p = true) :
    ∀ a b : Fin 10, image p a = image p b → a = b := by
  intro a b hab
  have ha : digit (inverse p) (digit p a.val) = a.val :=
    Nat.eq_of_beq_eq_true (allBelow_spec h a.val a.isLt)
  have hb : digit (inverse p) (digit p b.val) = b.val :=
    Nat.eq_of_beq_eq_true (allBelow_spec h b.val b.isLt)
  have hv : digit p a.val = digit p b.val := congrArg Fin.val hab
  apply Fin.ext
  rw [← ha, ← hb, hv]

/-- The map of `p` is injective and maps the graph of `m` onto the graph of `r`. -/
def mapsOnto (p m r : Nat) : Bool :=
  isInjective p &&
    allBelow 10 fun a => allBelow 10 fun b => same (adj r (digit p a) (digit p b)) (adj m a b)

/-- The map of `p` is injective and maps the graph of `small` into the graph of `big`. -/
def mapsInto (p small big : Nat) : Bool :=
  isInjective p &&
    allBelow 10 fun a => allBelow 10 fun b => !adj small a b || adj big (digit p a) (digit p b)

/-- The graph of `m` has no edges. -/
def isEmptyGraph (m : Nat) : Bool := allBelow 10 fun a => allBelow 10 fun b => !adj m a b

/-- The graph of `m` is the complete graph. -/
def isCompleteGraph (m : Nat) : Bool :=
  allBelow 10 fun a => allBelow 10 fun b => same (adj m a b) (!Nat.beq a b)

theorem pair_of_allBelow {f : Nat → Nat → Bool}
    (h : (allBelow 10 fun a => allBelow 10 fun b => f a b) = true) (a b : Fin 10) :
    f a.val b.val = true :=
  allBelow_spec (allBelow_spec h a.val a.isLt) b.val b.isLt

theorem face_of_mapsOnto {Δ : Graph → Bool} (hΔ : GraphComplex Δ) {p m r : Nat}
    (h : mapsOnto p m r = true) : Δ (ofMask m) = Δ (ofMask r) := by
  unfold mapsOnto at h
  have h' := Bool.and_eq_true_iff.mp h
  have e : (fun a b => ofMask r (image p a) (image p b)) = ofMask m := by
    funext a b
    exact eq_of_same (pair_of_allBelow h'.2 a b)
  rw [← e]
  exact hΔ.invariant (image p) (ofMask r) (injective_of_isInjective h'.1)

theorem face_of_mapsInto {Δ : Graph → Bool} (hΔ : GraphComplex Δ) {p small big : Nat}
    (h : mapsInto p small big = true) (hb : Δ (ofMask big) = true) :
    Δ (ofMask small) = true := by
  unfold mapsInto at h
  have h' := Bool.and_eq_true_iff.mp h
  have e := hΔ.invariant (image p) (ofMask big) (injective_of_isInjective h'.1)
  refine hΔ.monotone (fun a b => ofMask big (image p a) (image p b)) (ofMask small) ?_
    (e.trans hb)
  intro a b hab
  have hp := pair_of_allBelow h'.2 a b
  have hab' : adj small a.val b.val = true := hab
  rw [hab'] at hp
  exact hp

theorem face_of_isEmptyGraph {Δ : Graph → Bool} (hΔ : GraphComplex Δ) {m : Nat}
    (h : isEmptyGraph m = true) : Δ (ofMask m) = true := by
  unfold isEmptyGraph at h
  have e : ofMask m = fun _ _ => false := by
    funext a b
    have hp := pair_of_allBelow h a b
    show adj m a.val b.val = false
    cases hv : adj m a.val b.val
    · rfl
    · rw [hv] at hp
      exact absurd hp (by decide)
  rw [e]
  exact hΔ.empty

theorem not_beq_val (a b : Fin 10) : (!Nat.beq a.val b.val) = (a != b) := by
  by_cases hab : a = b
  · subst hab
    rw [Nat.beq_refl]
    simp
  · have h1 : Nat.beq a.val b.val = false := by
      cases hb : Nat.beq a.val b.val
      · rfl
      · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) hab
    have h2 : (a != b) = true := bne_iff_ne.mpr hab
    rw [h1, h2]
    rfl

theorem not_face_of_isCompleteGraph {Δ : Graph → Bool} (hΔ : GraphComplex Δ) {m : Nat}
    (h : isCompleteGraph m = true) : Δ (ofMask m) = false := by
  unfold isCompleteGraph at h
  have e : ofMask m = fun a b => a != b := by
    funext a b
    have hp : adj m a.val b.val = !Nat.beq a.val b.val := eq_of_same (pair_of_allBelow h a b)
    show adj m a.val b.val = (a != b)
    rw [hp]
    exact not_beq_val a b
  rw [e]
  exact hΔ.complete

attribute [irreducible] mapsOnto mapsInto isEmptyGraph isCompleteGraph isInjective

/-- `eulerSum Δ s base [o₁, …, oₙ]` is the sum of `s * (-1)^k` over all choices of `k` of
the edge sets `o₁, …, oₙ` whose union with `base` is a face. Edge sets are numbers as in
`ofMask`, and `|||` is their union. -/
def eulerSum (Δ : Graph → Bool) : Int → Nat → List Nat → Int
  | s, base, [] => if Δ (ofMask base) = true then s else 0
  | s, base, o :: rest => eulerSum Δ s base rest + eulerSum Δ (-s) (base ||| o) rest

/-- The signs and graphs of the terms of `eulerSum`, in the order of its recursion. -/
def eulerTerms : Int → Nat → List Nat → List (Int × Nat)
  | s, base, [] => [(s, base)]
  | s, base, o :: rest => eulerTerms s base rest ++ eulerTerms (-s) (base ||| o) rest

/-- The sum of the signs of the listed graphs that are faces. -/
def gsum (Δ : Graph → Bool) : List (Int × Nat) → Int
  | [] => 0
  | (s, m) :: rest => (if Δ (ofMask m) = true then s else 0) + gsum Δ rest

theorem gsum_append (Δ : Graph → Bool) :
    ∀ l₁ l₂ : List (Int × Nat), gsum Δ (l₁ ++ l₂) = gsum Δ l₁ + gsum Δ l₂
  | [], l₂ => by simp [gsum]
  | (s, m) :: rest, l₂ => by
    simp only [List.cons_append, gsum, gsum_append Δ rest l₂, Int.add_assoc]

theorem eulerSum_eq_gsum (Δ : Graph → Bool) : ∀ (orbits : List Nat) (s : Int) (base : Nat),
    eulerSum Δ s base orbits = gsum Δ (eulerTerms s base orbits)
  | [], s, base => by simp [eulerSum, eulerTerms, gsum]
  | o :: rest, s, base => by
    simp only [eulerSum, eulerTerms, gsum_append, eulerSum_eq_gsum Δ rest]

/-- The value of class `c`: 1 when its representative is a face, otherwise 0. The
representatives are numbers as in `ofMask`. -/
def classValue (Δ : Graph → Bool) (reps : List Nat) (c : Nat) : Int :=
  bit (Δ (ofMask (reps.getD c 0)))

/-- Replaces the graphs of signed terms by classes. An entry `(c, p)` of the second list
says that the map of `p` maps the graph of the term onto the representative of class `c`.
The result is `none` when an entry is wrong or the lists differ in length. -/
def classTerms (reps : List Nat) :
    List (Int × Nat) → List (Nat × Nat) → Option (List (Int × Nat))
  | [], [] => some []
  | (s, m) :: ts, (c, p) :: ds =>
    if mapsOnto p m (reps.getD c 0) = true then
      match classTerms reps ts ds with
      | some l => some ((s, c) :: l)
      | none => none
    else none
  | [], _ :: _ => none
  | _ :: _, [] => none

theorem gsum_eq_wsum {Δ : Graph → Bool} (hΔ : GraphComplex Δ) (reps : List Nat) :
    ∀ (ts : List (Int × Nat)) (ds : List (Nat × Nat)) (l : List (Int × Nat)),
      classTerms reps ts ds = some l → gsum Δ ts = wsum (classValue Δ reps) l
  | [], [], l, h => by
    simp only [classTerms, Option.some.injEq] at h
    subst h
    rfl
  | [], _ :: _, l, h => by simp [classTerms] at h
  | _ :: _, [], l, h => by simp [classTerms] at h
  | (s, m) :: ts, (c, p) :: ds, l, h => by
    simp only [classTerms] at h
    split at h
    · next hm =>
      cases hr : classTerms reps ts ds with
      | none => simp [hr] at h
      | some l' =>
        simp only [hr, Option.some.injEq] at h
        subst h
        have ih := gsum_eq_wsum hΔ reps ts ds l' hr
        have hf := face_of_mapsOnto hΔ hm
        simp only [gsum, wsum, classValue, ih, hf]
        cases Δ (ofMask (reps.getD c 0)) <;> simp [bit]
    · simp at h

/-- Adds `k` to the coefficient of `c`. -/
def addTerm (k : Int) (c : Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [(k, c)]
  | (k', c') :: rest =>
    if c' = c then (k' + k, c') :: rest else (k', c') :: addTerm k c rest

theorem wsum_addTerm (x : Nat → Int) (k : Int) (c : Nat) :
    ∀ l : List (Int × Nat), wsum x (addTerm k c l) = k * x c + wsum x l
  | [] => by simp [addTerm, wsum]
  | (k', c') :: rest => by
    simp only [addTerm]
    split
    · next h =>
      subst h
      simp only [wsum, Int.add_mul]
      omega
    · simp only [wsum, wsum_addTerm x k c rest]
      omega

/-- Collects the terms of every class into one term. -/
def collect : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | (k, c) :: rest => addTerm k c (collect rest)

theorem wsum_collect (x : Nat → Int) : ∀ l : List (Int × Nat), wsum x (collect l) = wsum x l
  | [] => rfl
  | (k, c) :: rest => by simp only [collect, wsum_addTerm, wsum, wsum_collect x rest]

/-- A state with its group: the edges `base` that were answered "yes" (the group fixes
them), the orbits of the group on the undecided edges, the modulus (0 when the fixed point
theorem gives the Euler characteristic exactly, a prime `q` when it gives it modulo `q`),
and for every term of the sum the class of its graph with a map onto the representative. -/
structure State where
  modulus : Nat
  base : Nat
  orbits : List Nat
  terms : List (Nat × Nat)

/-- What the fixed point theorem says about a state: the sum is 0, or 0 modulo the
modulus. -/
def State.Holds (Δ : Graph → Bool) (e : State) : Prop :=
  if e.modulus = 0 then eulerSum Δ 1 e.base e.orbits = 0
  else eulerSum Δ 1 e.base e.orbits % (e.modulus : Int) = 0

/-- A condition that always holds. -/
def Cond.trivial : Cond := .eq 0 []

/-- The condition of a state on the values of the classes; the trivial condition when the
listed classes are not justified. -/
def State.cond (reps : List Nat) (e : State) : Cond :=
  match classTerms reps (eulerTerms 1 e.base e.orbits) e.terms with
  | some l => if e.modulus = 0 then .eq 0 (collect l) else .mod e.modulus 0 (collect l)
  | none => .trivial

theorem State.holds_cond {Δ : Graph → Bool} (hΔ : GraphComplex Δ) (reps : List Nat) (e : State)
    (h : e.Holds Δ) : (e.cond reps).Holds (classValue Δ reps) := by
  unfold State.cond
  split
  · next l hl =>
    have h1 := eulerSum_eq_gsum Δ e.orbits 1 e.base
    have h2 := gsum_eq_wsum hΔ reps _ _ l hl
    have h3 := wsum_collect (classValue Δ reps) l
    unfold State.Holds at h
    by_cases hm : e.modulus = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
      show wsum (classValue Δ reps) (collect l) = 0
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      show (wsum (classValue Δ reps) (collect l) - 0) % (e.modulus : Int) = 0
      rw [h3, ← h2, ← h1, Int.sub_zero]
      exact h
  · rfl

/-- The data of a certificate: representatives of the classes (numbers as in `ofMask`),
the classes of the graph without edges and of the complete graph, covers `(big, small, p)`
(the map of `p` maps the representative of `small` into that of `big`), and states. -/
structure Certificate where
  reps : List Nat
  empty : Nat
  complete : Nat
  covers : List (Nat × Nat × Nat)
  states : List State

/-- The conditions of a certificate on the values of the classes. An entry whose data do
not justify its condition gives the trivial condition. -/
def Certificate.conditions (C : Certificate) : List Cond :=
  (if isEmptyGraph (C.reps.getD C.empty 0) = true then .eq 1 [(1, C.empty)] else .trivial) ::
  (if isCompleteGraph (C.reps.getD C.complete 0) = true then .eq 0 [(1, C.complete)]
    else .trivial) ::
  ((C.covers.map fun e =>
      if mapsInto e.2.2 (C.reps.getD e.2.1 0) (C.reps.getD e.1 0) = true
        then Cond.le e.1 e.2.1 else .trivial) ++
    C.states.map (State.cond C.reps))

/-- The values of the classes satisfy the conditions of a certificate when the complex
satisfies the statement of every state. -/
theorem Certificate.sat (C : Certificate) {Δ : Graph → Bool} (hΔ : GraphComplex Δ)
    (hE : ∀ e, e ∈ C.states → e.Holds Δ) : Sat C.conditions (classValue Δ C.reps) := by
  refine ⟨fun c => ?_, fun cond hc => ?_⟩
  · unfold classValue
    cases Δ (ofMask (C.reps.getD c 0)) <;> simp [bit]
  · simp only [Certificate.conditions, List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with rfl | rfl | ⟨e, _, rfl⟩ | ⟨e, he, rfl⟩
    · by_cases h : isEmptyGraph (C.reps.getD C.empty 0) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hf := face_of_isEmptyGraph hΔ h
        show 1 * classValue Δ C.reps C.empty + 0 = 1
        unfold classValue
        rw [hf]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        rfl
    · by_cases h : isCompleteGraph (C.reps.getD C.complete 0) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hf := not_face_of_isCompleteGraph hΔ h
        show 1 * classValue Δ C.reps C.complete + 0 = 0
        unfold classValue
        rw [hf]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        rfl
    · by_cases h : mapsInto e.2.2 (C.reps.getD e.2.1 0) (C.reps.getD e.1 0) = true
      · simp only [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hf := face_of_mapsInto hΔ h
        show classValue Δ C.reps e.1 ≤ classValue Δ C.reps e.2.1
        unfold classValue
        cases hb : Δ (ofMask (C.reps.getD e.1 0)) with
        | false => cases Δ (ofMask (C.reps.getD e.2.1 0)) <;> decide
        | true =>
          rw [hf hb]
          decide
      · simp only [ite_eq_right_of_eq_false _ _ (eq_false h)]
        rfl
    · exact State.holds_cond hΔ C.reps e (hE e he)

/-- The values that refutation trees read from a certificate. `S` is the list of the
conditions of the certificate. For every entry `(c, b, t)` the representative of class `c`
is a face exactly when `b` is `true`. -/
theorem Certificate.values (C : Certificate) (S : List Cond) (hS : C.conditions = S)
    (entries : List (Nat × Bool × Tree)) (hc : checkAll S entries = true)
    {Δ : Graph → Bool} (hΔ : GraphComplex Δ) (hE : ∀ e, e ∈ C.states → e.Holds Δ) :
    ∀ e, e ∈ entries → Δ (ofMask (C.reps.getD e.1 0)) = e.2.1 := by
  intro e he
  have hsat := C.sat hΔ hE
  rw [hS] at hsat
  have h := values_of_checkAll hsat hc e he
  unfold classValue at h
  cases hb : Δ (ofMask (C.reps.getD e.1 0)) <;> cases hv : e.2.1 <;> rw [hb, hv] at h <;>
    first | rfl | exact absurd h (by decide)

/-- The same with the graphs named: `decided` lists the representative and the value of
every entry. -/
theorem Certificate.decided_values (C : Certificate) (S : List Cond) (hS : C.conditions = S)
    (entries : List (Nat × Bool × Tree)) (decided : List (Nat × Bool))
    (hd : decided = entries.map fun e => (C.reps.getD e.1 0, e.2.1))
    (hc : checkAll S entries = true) {Δ : Graph → Bool} (hΔ : GraphComplex Δ)
    (hE : ∀ e, e ∈ C.states → e.Holds Δ) : ∀ p, p ∈ decided → Δ (ofMask p.1) = p.2 := by
  intro p hp
  rw [hd, List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ := hp
  exact C.values S hS entries hc hΔ hE e he

end TruthMines.EvasivenessTenVertices
