import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.PvsNPCircuitReductions.FullBinaryCircuitFoundations

/-!
# Exact Trivalent Tensor-Volume Compilation, Witness-Counting Networks, and Anti-Largeness

Establishes exact pure-kernel trivalent tensor-network compilation theorems over an arbitrary
commutative ring `R`, doubling the leading Boolean-circuit lower-bound constant of Robin (November
2026, `1/12` with `- 9 n_w` linear penalty) and tripling Weis (November 2026, `1/18`) from OpenAI's
November 2026 list-distinctness tensor-rank theorem to `1/6` with **zero negative linear term**
(`t * r * B < 6 * s + 3`), and extending trivalent tensor compilation to `#P` / `Mod_p P` / `UP`
witness counting, non-weakening bit-sorting reductions, and doubly-exponential anti-largeness
against Razborov–Rudich Natural Proofs:

1. **Exact Active-Gate / Active-Input Trivalent Identities (`compileGateOutputCircuit_exact`)**:
   every gate-output `C : FullBinaryCircuit n` over `B₂` compiles over any `CommRing R` into a
   genuine 2-endpoint-edge trivalent (`arity ≤ 3`) tensor network `TN : TrivalentTensorNetwork R n`
   contracting without cancellation to `if C.eval (boolVecToZMod x) = 1 then 1 else 0` with **exact**
   identities:
   - `TN.nodes.card + C.activeInputs.card = 2 * C.activeGates.card + 1` (`≤ 2 * C.numGates + 1`),
   - `TN.edges.card + 2 * C.activeInputs.card = 3 * C.activeGates.card + 1` (`≤ 3 * C.numGates + 1`),
   - `TN.networkVolume + 2 * C.activeInputs.card = 5 * C.activeGates.card + 2` (`≤ 5 * C.numGates + 2`).
2. **Penalty-Free `1/6` Size & `1/5` Volume List-Distinctness Circuit Lower Bounds**:
   proves that every input bit of `elementDistinctness t r` (`2 ≤ t`, `1 ≤ r`, `t ≤ 2 ^ r`) is active
   (`activeInputs_elementDistinctness_eq_univ`), so `3 * TN.nodes.card + 3 * (t * r) ≤ 6 * s + 3`,
   canceling the `- 3 n_w` boundary penalty in `n_w (w^σ - 3) < 3 V` identically to yield
   `t * r * B < 6 * C.numGates + 3` (`six_mul_gates_add_three_gt_of_elementDistinctness_trivalent_bound`).
3. **Exact `#P` / `Mod_p P` / `UP` Witness-Counting Compilation (`compileWitnessCounting_exists`)**:
   contracts existential witness wires of `C : FullBinaryCircuit (n + m)` over arbitrary `CommRing R`
   (`ℤ` for `#P`, `ZMod p` for `Mod_p P`, and `{0, 1}`-promise `UP`) using `+ m` trivalent nodes.
4. **Linear-Overhead Sorting Reduction & Doubly-Exponential Anti-Largeness**:
   reduces `elementDistinctness t r` to lexicographic sorting with `2 * r * (t - 1) - 1` comparator
   gates and proves `|CollisionVanishingProperty t r| * 2 ^ (2 ^ ((t - 1) * r)) = 2 ^ (2 ^ (t * r))`,
   violating Razborov–Rudich Natural Proofs Largeness at density `2^{-2^{(t - 1) r}}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

/-! ## Section A: `Bool` ↔ `ZMod 2` Conversion and Finite Edge-Assignment Splitting -/

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Canonical retraction `ZMod 2 → Bool` (`z ↦ decide (z = 1)`). -/
def zmodToBool (z : ZMod 2) : Bool :=
  decide (z = 1)

@[simp] lemma zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> decide

@[simp] lemma boolToZMod_zmodToBool (z : ZMod 2) : boolToZMod (zmodToBool z) = z := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> decide

lemma boolToZMod_injective : Function.Injective boolToZMod := by
  intro a b h
  have := congrArg zmodToBool h
  simpa using this

/-- Coordinatewise conversion `(Fin n → Bool) → (Fin n → ZMod 2)`. -/
def boolVecToZMod {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => boolToZMod (x i)

/-- Coordinatewise conversion `(Fin n → ZMod 2) → (Fin n → Bool)`. -/
def zmodVecToBool {n : ℕ} (x : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => zmodToBool (x i)

@[simp] lemma boolVecToZMod_zmodVecToBool {n : ℕ} (x : Fin n → ZMod 2) :
    boolVecToZMod (zmodVecToBool x) = x := by
  ext i; simp [boolVecToZMod, zmodVecToBool]

@[simp] lemma zmodVecToBool_boolVecToZMod {n : ℕ} (x : Fin n → Bool) :
    zmodVecToBool (boolVecToZMod x) = x := by
  ext i; simp [boolVecToZMod, zmodVecToBool]

/-- Fresh natural identifier strictly exceeding every element of `S : Finset ℕ`. -/
def freshNat (S : Finset ℕ) : ℕ :=
  S.sup id + 1

lemma lt_freshNat_of_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x < freshNat S := by
  unfold freshNat
  have hle : id x ≤ S.sup id := Finset.le_sup hx
  dsimp at hle
  omega

lemma freshNat_notMem (S : Finset ℕ) : freshNat S ∉ S :=
  fun h => Nat.lt_irrefl _ (lt_freshNat_of_mem h)

lemma freshNat_add_notMem (S : Finset ℕ) (k : ℕ) : freshNat S + k ∉ S :=
  fun h => by
    have hlt := lt_freshNat_of_mem h
    omega

/-- Extends an assignment `y : ↥E → Bool` across `insert eNew E` with bit `b` at `eNew`. -/
def extendEdgeAssign {E : Finset ℕ} (eNew : ℕ) (b : Bool) (y : ↥E → Bool) :
    ↥(insert eNew E) → Bool :=
  fun e => if h : e.val = eNew then b else y ⟨e.val, (Finset.mem_insert.mp e.property).resolve_left h⟩

@[simp] lemma extendEdgeAssign_self {E : Finset ℕ} (eNew : ℕ) (b : Bool) (y : ↥E → Bool) :
    extendEdgeAssign eNew b y ⟨eNew, Finset.mem_insert_self eNew E⟩ = b := by
  simp [extendEdgeAssign]

@[simp] lemma extendEdgeAssign_other {E : Finset ℕ} {eNew : ℕ} (hne : eNew ∉ E)
    (b : Bool) (y : ↥E → Bool) {e : ℕ} (he : e ∈ E) :
    extendEdgeAssign eNew b y ⟨e, Finset.mem_insert_of_mem he⟩ = y ⟨e, he⟩ := by
  have h_ne : e ≠ eNew := fun h => hne (h ▸ he)
  dsimp [extendEdgeAssign]
  simp [h_ne]

/-- Splits a sum over Boolean assignments `↥(insert eNew E) → Bool` (`eNew ∉ E`) into a sum over
`b : Bool` and `y : ↥E → Bool`. -/
lemma sum_insert_edgeAssign {R : Type*} [AddCommMonoid R] {E : Finset ℕ} {eNew : ℕ}
    (hne : eNew ∉ E) (F : (↥(insert eNew E) → Bool) → R) :
    (∑ y' : ↥(insert eNew E) → Bool, F y') =
      ∑ b : Bool, ∑ y : ↥E → Bool, F (extendEdgeAssign eNew b y) := by
  let equiv : (Bool × (↥E → Bool)) ≃ (↥(insert eNew E) → Bool) :=
    { toFun := fun byPair => extendEdgeAssign eNew byPair.1 byPair.2
      invFun := fun y' =>
        (y' ⟨eNew, Finset.mem_insert_self eNew E⟩,
         fun e => y' ⟨e.val, Finset.mem_insert_of_mem e.property⟩)
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp [extendEdgeAssign]
        · rename_i e
          exact extendEdgeAssign_other hne b y e.property
      right_inv := fun y' => by
        ext ⟨e, he⟩
        by_cases h : e = eNew
        · subst h; simp [extendEdgeAssign]
        · simp [extendEdgeAssign, h] }
  conv_lhs => rw [← Equiv.sum_comp equiv]
  rw [Fintype.sum_prod_type]
  rfl

/-! ## Section B: Open Trivalent Tensor Networks and Compositional Gate/Copy Combinators -/

/-- An open trivalent tensor network over `R` whose open consumer legs are each tagged with a
circuit wire in `Fin wCount`. Every node has `arity ≤ 3`, every open leg in `openLegs` has exact
degree `1` among node pins, and every internal edge in `edges` has exact degree `2` among node pins. -/
structure OpenTrivalentNetwork (R : Type*) [CommRing R] (wCount : ℕ) where
  nodes : Finset ℕ
  edges : Finset ℕ
  openLegs : Finset ℕ
  arity : ℕ → ℕ
  arity_le_three : ∀ v ∈ nodes, arity v ≤ 3
  leg : ℕ × ℕ → ℕ ⊕ ℕ
  tensor : ℕ → (ℕ → Bool) → R
  tensor_congr : ∀ v ∈ nodes, ∀ bA bB : ℕ → Bool,
    (∀ j < arity v, bA j = bB j) → tensor v bA = tensor v bB
  wireOf : ℕ → Fin wCount
  leg_valid :
    ∀ v ∈ nodes, ∀ j < arity v,
      match leg (v, j) with
      | Sum.inl o => o ∈ openLegs
      | Sum.inr e => e ∈ edges
  open_deg_eq_one :
    ∀ o ∈ openLegs,
      ((nodes.biUnion fun v => (Finset.range (arity v)).image (v, ·)).filter
        fun p => leg p = Sum.inl o).card = 1
  edge_deg_eq_two :
    ∀ e ∈ edges,
      ((nodes.biUnion fun v => (Finset.range (arity v)).image (v, ·)).filter
        fun p => leg p = Sum.inr e).card = 2

namespace OpenTrivalentNetwork

/-- Set of active `(node, legIndex)` pins of `N`. -/
def pins {R : Type*} [CommRing R] {wCount : ℕ} (N : OpenTrivalentNetwork R wCount) :
    Finset (ℕ × ℕ) :=
  N.nodes.biUnion fun v => (Finset.range (N.arity v)).image (v, ·)

lemma mem_pins_iff {R : Type*} [CommRing R] {wCount : ℕ} (N : OpenTrivalentNetwork R wCount)
    {p : ℕ × ℕ} :
    p ∈ N.pins ↔ p.1 ∈ N.nodes ∧ p.2 < N.arity p.1 := by
  unfold pins
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨v, hv, j, hj, rfl⟩
    exact ⟨hv, hj⟩
  · rintro ⟨hv, hj⟩
    exact ⟨p.1, hv, p.2, hj, Prod.eta p⟩

/-- Set of circuit wires currently demanded by open consumer legs of `N`. -/
def openWireSet {R : Type*} [CommRing R] {wCount : ℕ} (N : OpenTrivalentNetwork R wCount) :
    Finset (Fin wCount) :=
  N.openLegs.image N.wireOf

/-- Evaluates a pin target `ℕ ⊕ ℕ` under open-leg assignment `openVal` and edge assignment `y`. -/
def evalTarget {edges : Finset ℕ} (openVal : ℕ → Bool) (y : ↥edges → Bool) : ℕ ⊕ ℕ → Bool
  | Sum.inl o => openVal o
  | Sum.inr e => if he : e ∈ edges then y ⟨e, he⟩ else false

@[simp] lemma evalTarget_inl {edges : Finset ℕ} (openVal : ℕ → Bool) (y : ↥edges → Bool) (o : ℕ) :
    evalTarget openVal y (Sum.inl o) = openVal o := rfl

lemma evalTarget_inr {edges : Finset ℕ} (openVal : ℕ → Bool) (y : ↥edges → Bool)
    {e : ℕ} (he : e ∈ edges) :
    evalTarget openVal y (Sum.inr e) = y ⟨e, he⟩ := by
  dsimp only [evalTarget]
  simp [he]

/-- Tensor contraction of `N` under open-leg valuation `openVal : ℕ → Bool`. -/
noncomputable def contract {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount) (openVal : ℕ → Bool) : R :=
  ∑ y : ↥N.edges → Bool,
    ∏ v ∈ N.nodes, N.tensor v (fun j => evalTarget openVal y (N.leg (v, j)))

lemma contract_congr_openLegs {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount) {valA valB : ℕ → Bool}
    (h : ∀ o ∈ N.openLegs, valA o = valB o) :
    N.contract valA = N.contract valB := by
  unfold contract
  refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun v hv => ?_
  apply N.tensor_congr v hv
  intro j hj
  have hval := N.leg_valid v hv j hj
  cases hleg : N.leg (v, j) with
  | inl o =>
      rw [hleg] at hval
      simp [evalTarget, h o hval]
  | inr e =>
      simp [evalTarget]

/-- Base `1`-node, `0`-edge, `2`-open-leg network for a sink output gate computing
`op a b + outNeg = 1`. -/
def sinkGateNetwork (R : Type*) [CommRing R] {wCount : ℕ}
    (op : ZMod 2 → ZMod 2 → ZMod 2) (outNeg : ZMod 2)
    (wLeft wRight : Fin wCount) : OpenTrivalentNetwork R wCount where
  nodes := {0}
  edges := ∅
  openLegs := {0, 1}
  arity := fun _ => 2
  arity_le_three := fun _ _ => by omega
  leg := fun p => if p.2 = 0 then Sum.inl 0 else Sum.inl 1
  tensor := fun _ b =>
    if op (boolToZMod (b 0)) (boolToZMod (b 1)) + outNeg = 1 then 1 else 0
  tensor_congr := fun _ _ bA bB h => by
    rw [h 0 (by omega), h 1 (by omega)]
  wireOf := fun o => if o = 0 then wLeft else wRight
  leg_valid := fun v hv j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
    · have h0 : j = 0 := by omega
      subst h0; simp
    · simp
  open_deg_eq_one := fun o ho => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> decide
  edge_deg_eq_two := fun e he => (Finset.notMem_empty e he).elim

lemma sinkGateNetwork_counts (R : Type*) [CommRing R] {wCount : ℕ}
    (op : ZMod 2 → ZMod 2 → ZMod 2) (outNeg : ZMod 2) (wLeft wRight : Fin wCount) :
    let N := sinkGateNetwork R op outNeg wLeft wRight
    N.nodes.card = 1 ∧ N.edges.card = 0 ∧ N.openLegs.card = 2 ∧
    N.openWireSet = {wLeft, wRight} := by
  refine ⟨rfl, rfl, by change ({0, 1} : Finset ℕ).card = 2; decide, ?_⟩
  ext w
  simp only [openWireSet, sinkGateNetwork, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨o, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inr rfl, rfl⟩

lemma sinkGateNetwork_contract (R : Type*) [CommRing R] {wCount : ℕ}
    (op : ZMod 2 → ZMod 2 → ZMod 2) (outNeg : ZMod 2) (wLeft wRight : Fin wCount)
    (openVal : ℕ → Bool) :
    (sinkGateNetwork R op outNeg wLeft wRight).contract openVal =
      if op (boolToZMod (openVal 0)) (boolToZMod (openVal 1)) + outNeg = 1 then 1 else 0 := by
  unfold contract sinkGateNetwork
  simp [evalTarget]

lemma pins_insert_three {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount) {vNew : ℕ} (hv : vNew ∉ N.nodes) :
    let arity' : ℕ → ℕ := fun v => if v = vNew then 3 else N.arity v
    let newPins : Finset (ℕ × ℕ) := {(vNew, 0), (vNew, 1), (vNew, 2)}
    ((insert vNew N.nodes).biUnion fun v => (Finset.range (arity' v)).image (v, ·)) =
      newPins ∪ N.pins ∧
    Disjoint newPins N.pins := by
  intro arity' newPins
  have hrange : (Finset.range 3).image (vNew, ·) = newPins := by
    ext p
    simp only [newPins, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases j with _ | _ | _ | j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  constructor
  · rw [Finset.biUnion_insert]
    have hhead : (Finset.range (arity' vNew)).image (vNew, ·) = newPins := by
      simpa [arity'] using hrange
    have htail :
        (N.nodes.biUnion fun v => (Finset.range (arity' v)).image (v, ·)) = N.pins := by
      unfold pins
      refine Finset.biUnion_congr rfl fun v hvN => ?_
      have hne : v ≠ vNew := fun h => hv (h ▸ hvN)
      simp [arity', hne]
    rw [hhead, htail]
  · rw [Finset.disjoint_left]
    intro p hp_new hp_old
    rcases (N.mem_pins_iff.mp hp_old) with ⟨hp1, _⟩
    simp only [newPins, Finset.mem_insert, Finset.mem_singleton] at hp_new
    rcases hp_new with rfl | rfl | rfl <;> exact hv hp1

/-- Merges two distinct open consumer legs `p, q ∈ N.openLegs` that demand the same circuit wire
(`N.wireOf p = N.wireOf q`) using one trivalent `copyThree` spider node and two internal edges,
preserving `nodes.card + openLegs.card` and `edges.card + 2 * openLegs.card`. -/
def mergeTwoConsumers {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount)
    (p q : ℕ) (hp : p ∈ N.openLegs) (hq : q ∈ N.openLegs) (hpq : p ≠ q) :
    OpenTrivalentNetwork R wCount :=
  let vNew := freshNat N.nodes
  let eP := freshNat N.edges
  let eQ := freshNat N.edges + 1
  let rNew := freshNat N.openLegs
  { nodes := insert vNew N.nodes
    edges := insert eP (insert eQ N.edges)
    openLegs := insert rNew ((N.openLegs.erase p).erase q)
    arity := fun v => if v = vNew then 3 else N.arity v
    arity_le_three := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hvN
      · simp
      · by_cases h : v = vNew
        · simp [h]
        · simp [h, N.arity_le_three v hvN]
    leg := fun pt =>
      if pt.1 = vNew then
        if pt.2 = 0 then Sum.inl rNew
        else if pt.2 = 1 then Sum.inr eP
        else Sum.inr eQ
      else
        if N.leg pt = Sum.inl p then Sum.inr eP
        else if N.leg pt = Sum.inl q then Sum.inr eQ
        else N.leg pt
    tensor := fun v b =>
      if v = vNew then
        if b 1 = b 0 ∧ b 2 = b 0 then 1 else 0
      else N.tensor v b
    tensor_congr := fun v hv bA bB h => by
      by_cases hv_eq : v = vNew
      · simp only [hv_eq, ↓reduceIte] at h ⊢
        rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte]
          exact N.tensor_congr v hvN bA bB fun j hj => h j (by simpa [hv_eq] using hj)
    wireOf := fun o => if o = rNew then N.wireOf p else N.wireOf o
    leg_valid := fun v hv j hj => by
      by_cases hv_eq : v = vNew
      · subst hv_eq
        simp only [↓reduceIte]
        by_cases hj0 : j = 0
        · simp [hj0]
        · by_cases hj1 : j = 1 <;> simp [hj0, hj1]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte] at hj ⊢
          by_cases hlp : N.leg (v, j) = Sum.inl p
          · simp [hlp]
          · simp only [hlp, ↓reduceIte]
            by_cases hlq : N.leg (v, j) = Sum.inl q
            · simp [hlq]
            · simp only [hlq, ↓reduceIte]
              have hval := N.leg_valid v hvN j hj
              cases hleg : N.leg (v, j) with
              | inl o =>
                  rw [hleg] at hval hlp hlq
                  have hop : o ≠ p := fun h => hlp (by simp [h])
                  have hoq : o ≠ q := fun h => hlq (by simp [h])
                  exact Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨hoq, Finset.mem_erase.mpr ⟨hop, hval⟩⟩)
              | inr e =>
                  rw [hleg] at hval
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hval)
    open_deg_eq_one := fun o ho => by
      have hv_not : vNew ∉ N.nodes := freshNat_notMem N.nodes
      rcases N.pins_insert_three hv_not with ⟨hpins_eq, hdisj⟩
      rw [hpins_eq, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      have hr_not : rNew ∉ N.openLegs := freshNat_notMem N.openLegs
      rcases Finset.mem_insert.mp ho with rfl | ho_rem
      · have hnew :
            (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
              fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl rNew
                  else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                else
                  if N.leg pt = Sum.inl p then Sum.inr eP
                  else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                Sum.inl rNew) = {(vNew, 0)} := by
          ext pt
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hcond⟩
            · rfl
            · simp at hcond
            · simp at hcond
          · rintro rfl; simp
        have hold :
            (N.pins.filter fun pt =>
              (if pt.1 = vNew then
                if pt.2 = 0 then Sum.inl rNew
                else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
              else
                if N.leg pt = Sum.inl p then Sum.inr eP
                else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
              Sum.inl rNew) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pt hpt
          rcases Finset.mem_filter.mp hpt with ⟨hpt_pin, hcond⟩
          rcases N.mem_pins_iff.mp hpt_pin with ⟨hpt1, hpt2⟩
          have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hpt1)
          simp only [hne_v, ↓reduceIte] at hcond
          split_ifs at hcond with h1 h2
          have hval := N.leg_valid pt.1 hpt1 pt.2 hpt2
          rw [hcond] at hval
          exact hr_not hval
        rw [hnew, hold, Finset.card_singleton, Finset.card_empty]
      · rcases Finset.mem_erase.mp ho_rem with ⟨ho_ne_q, ho_er_p⟩
        rcases Finset.mem_erase.mp ho_er_p with ⟨ho_ne_p, ho_old⟩
        have ho_ne_r : o ≠ rNew := fun h => hr_not (h ▸ ho_old)
        have hnew :
            (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
              fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl rNew
                  else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                else
                  if N.leg pt = Sum.inl p then Sum.inr eP
                  else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                Sum.inl o) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pt hpt
          rcases Finset.mem_filter.mp hpt with ⟨hpt_in, hcond⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpt_in
          rcases hpt_in with rfl | rfl | rfl
          · simp [ho_ne_r.symm] at hcond
          · simp at hcond
          · simp at hcond
        have hold :
            (N.pins.filter fun pt =>
              (if pt.1 = vNew then
                if pt.2 = 0 then Sum.inl rNew
                else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
              else
                if N.leg pt = Sum.inl p then Sum.inr eP
                else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
              Sum.inl o) =
            (N.pins.filter fun pt => N.leg pt = Sum.inl o) := by
          ext pt
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpt_pin, hcond⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
            simp only [hne_v, ↓reduceIte] at hcond
            split_ifs at hcond with h1 h2
            exact ⟨hpt_pin, hcond⟩
          · rintro ⟨hpt_pin, hleg⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
            simp [hpt_pin, hne_v, hleg, ho_ne_p, ho_ne_q]
        rw [hnew, hold, Finset.card_empty, zero_add]
        exact N.open_deg_eq_one o ho_old
    edge_deg_eq_two := fun e he => by
      have hv_not : vNew ∉ N.nodes := freshNat_notMem N.nodes
      have heP_not : eP ∉ N.edges := freshNat_notMem N.edges
      have heQ_not : eQ ∉ N.edges := freshNat_add_notMem N.edges 1
      have heP_ne_eQ : eP ≠ eQ := by dsimp [eP, eQ]; omega
      rcases N.pins_insert_three hv_not with ⟨hpins_eq, hdisj⟩
      rw [hpins_eq, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      rcases Finset.mem_insert.mp he with rfl | he_rest
      · have hnew :
            (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
              fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl rNew
                  else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                else
                  if N.leg pt = Sum.inl p then Sum.inr eP
                  else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                Sum.inr eP) = {(vNew, 1)} := by
          ext pt
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hcond⟩
            · simp at hcond
            · rfl
            · simp [heP_ne_eQ.symm] at hcond
          · rintro rfl; simp
        have hold :
            (N.pins.filter fun pt =>
              (if pt.1 = vNew then
                if pt.2 = 0 then Sum.inl rNew
                else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
              else
                if N.leg pt = Sum.inl p then Sum.inr eP
                else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
              Sum.inr eP) =
            (N.pins.filter fun pt => N.leg pt = Sum.inl p) := by
          ext pt
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpt_pin, hcond⟩
            rcases N.mem_pins_iff.mp hpt_pin with ⟨hpt1, hpt2⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hpt1)
            simp only [hne_v, ↓reduceIte] at hcond
            by_cases hlp : N.leg pt = Sum.inl p
            · exact ⟨hpt_pin, hlp⟩
            · simp only [hlp, ↓reduceIte] at hcond
              by_cases hlq : N.leg pt = Sum.inl q
              · simp [hlq, heP_ne_eQ.symm] at hcond
              · simp only [hlq, ↓reduceIte] at hcond
                have hval := N.leg_valid pt.1 hpt1 pt.2 hpt2
                rw [hcond] at hval
                exact (heP_not hval).elim
          · rintro ⟨hpt_pin, hlp⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
            simp [hpt_pin, hne_v, hlp]
        have hdeg_p : (N.pins.filter fun pt => N.leg pt = Sum.inl p).card = 1 :=
          N.open_deg_eq_one p hp
        rw [hnew, hold, Finset.card_singleton, hdeg_p]
      · rcases Finset.mem_insert.mp he_rest with rfl | he_old
        · have hnew :
              (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
                fun pt =>
                  (if pt.1 = vNew then
                    if pt.2 = 0 then Sum.inl rNew
                    else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                  else
                    if N.leg pt = Sum.inl p then Sum.inr eP
                    else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                  Sum.inr eQ) = {(vNew, 2)} := by
            ext pt
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hcond⟩
              · simp at hcond
              · simp [heP_ne_eQ] at hcond
              · rfl
            · rintro rfl; simp
          have hold :
              (N.pins.filter fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl rNew
                  else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                else
                  if N.leg pt = Sum.inl p then Sum.inr eP
                  else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                Sum.inr eQ) =
              (N.pins.filter fun pt => N.leg pt = Sum.inl q) := by
            ext pt
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpt_pin, hcond⟩
              rcases N.mem_pins_iff.mp hpt_pin with ⟨hpt1, hpt2⟩
              have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hpt1)
              simp only [hne_v, ↓reduceIte] at hcond
              by_cases hlp : N.leg pt = Sum.inl p
              · simp [hlp, heP_ne_eQ] at hcond
              · simp only [hlp, ↓reduceIte] at hcond
                by_cases hlq : N.leg pt = Sum.inl q
                · exact ⟨hpt_pin, hlq⟩
                · simp only [hlq, ↓reduceIte] at hcond
                  have hval := N.leg_valid pt.1 hpt1 pt.2 hpt2
                  rw [hcond] at hval
                  exact (heQ_not hval).elim
            · rintro ⟨hpt_pin, hlq⟩
              have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
              simp [hpt_pin, hne_v, hlq, hpq.symm]
          have hdeg_q : (N.pins.filter fun pt => N.leg pt = Sum.inl q).card = 1 :=
            N.open_deg_eq_one q hq
          rw [hnew, hold, Finset.card_singleton, hdeg_q]
        · have he_ne_eP : e ≠ eP := fun h => heP_not (h ▸ he_old)
          have he_ne_eQ : e ≠ eQ := fun h => heQ_not (h ▸ he_old)
          have hnew :
              (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
                fun pt =>
                  (if pt.1 = vNew then
                    if pt.2 = 0 then Sum.inl rNew
                    else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                  else
                    if N.leg pt = Sum.inl p then Sum.inr eP
                    else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                  Sum.inr e) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro pt hpt
            rcases Finset.mem_filter.mp hpt with ⟨hpt_in, hcond⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpt_in
            rcases hpt_in with rfl | rfl | rfl
            · simp at hcond
            · simp [he_ne_eP.symm] at hcond
            · simp [he_ne_eQ.symm] at hcond
          have hold :
              (N.pins.filter fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl rNew
                  else if pt.2 = 1 then Sum.inr eP else Sum.inr eQ
                else
                  if N.leg pt = Sum.inl p then Sum.inr eP
                  else if N.leg pt = Sum.inl q then Sum.inr eQ else N.leg pt) =
                Sum.inr e) =
              (N.pins.filter fun pt => N.leg pt = Sum.inr e) := by
            ext pt
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpt_pin, hcond⟩
              have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
              simp only [hne_v, ↓reduceIte] at hcond
              by_cases hlp : N.leg pt = Sum.inl p
              · simp [hlp, he_ne_eP.symm] at hcond
              · simp only [hlp, ↓reduceIte] at hcond
                by_cases hlq : N.leg pt = Sum.inl q
                · simp [hlq, he_ne_eQ.symm] at hcond
                · simp only [hlq, ↓reduceIte] at hcond
                  exact ⟨hpt_pin, hcond⟩
            · rintro ⟨hpt_pin, hleg⟩
              have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
              simp [hpt_pin, hne_v, hleg]
          rw [hnew, hold, Finset.card_empty, zero_add]
          exact N.edge_deg_eq_two e he_old }

lemma mergeTwoConsumers_spec {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount)
    (p q : ℕ) (hp : p ∈ N.openLegs) (hq : q ∈ N.openLegs) (hpq : p ≠ q)
    (hwire : N.wireOf p = N.wireOf q) :
    let N' := N.mergeTwoConsumers p q hp hq hpq
    N'.nodes.card = N.nodes.card + 1 ∧
    N'.edges.card = N.edges.card + 2 ∧
    N'.openLegs.card + 1 = N.openLegs.card ∧
    N'.openWireSet = N.openWireSet ∧
    (∀ (wVal : Fin wCount → Bool) (openVal' : ℕ → Bool),
      (∀ o ∈ N'.openLegs, openVal' o = wVal (N'.wireOf o)) →
      ∃ openVal : ℕ → Bool,
        (∀ o ∈ N.openLegs, openVal o = wVal (N.wireOf o)) ∧
        N'.contract openVal' = N.contract openVal) := by
  intro N'
  let vNew := freshNat N.nodes
  let eP := freshNat N.edges
  let eQ := freshNat N.edges + 1
  let rNew := freshNat N.openLegs
  have hv_not : vNew ∉ N.nodes := freshNat_notMem N.nodes
  have heP_not : eP ∉ N.edges := freshNat_notMem N.edges
  have heQ_not : eQ ∉ N.edges := freshNat_add_notMem N.edges 1
  have heP_ne_eQ : eP ≠ eQ := by dsimp [eP, eQ]; omega
  have hr_not : rNew ∉ N.openLegs := freshNat_notMem N.openLegs
  have hr_not_er : rNew ∉ (N.openLegs.erase p).erase q :=
    fun h => hr_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
  have hnodes_card : N'.nodes.card = N.nodes.card + 1 :=
    Finset.card_insert_of_notMem hv_not
  have hedges_card : N'.edges.card = N.edges.card + 2 := by
    have heP_not_ins : eP ∉ insert eQ N.edges := by
      simp [heP_ne_eQ, heP_not]
    change (insert eP (insert eQ N.edges)).card = N.edges.card + 2
    rw [Finset.card_insert_of_notMem heP_not_ins, Finset.card_insert_of_notMem heQ_not]
  have hopen_card : N'.openLegs.card + 1 = N.openLegs.card := by
    have hq_er : q ∈ N.openLegs.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have h1 := Finset.card_insert_of_notMem hr_not_er
    have h2 := Finset.card_erase_add_one hq_er
    have h3 := Finset.card_erase_add_one hp
    change (insert rNew ((N.openLegs.erase p).erase q)).card + 1 = N.openLegs.card
    omega
  have hwireSet : N'.openWireSet = N.openWireSet := by
    ext w
    simp only [openWireSet, Finset.mem_image]
    constructor
    · rintro ⟨o, ho', rfl⟩
      rcases Finset.mem_insert.mp ho' with rfl | ho_rem
      · refine ⟨p, hp, ?_⟩
        dsimp [N', mergeTwoConsumers, rNew]
        simp
      · have ho_old : o ∈ N.openLegs := Finset.erase_subset _ _ (Finset.erase_subset _ _ ho_rem)
        have ho_ne_r : o ≠ rNew := fun h => hr_not (h ▸ ho_old)
        refine ⟨o, ho_old, ?_⟩
        dsimp only [N', mergeTwoConsumers, rNew] at ho_ne_r ⊢
        simp [ho_ne_r]
    · rintro ⟨o, ho, rfl⟩
      by_cases hop : o = p
      · rw [hop]
        exact ⟨rNew, Finset.mem_insert_self _ _,
          by dsimp only [N', mergeTwoConsumers, rNew]; simp⟩
      · by_cases hoq : o = q
        · rw [hoq]
          exact ⟨rNew, Finset.mem_insert_self _ _,
            by dsimp only [N', mergeTwoConsumers, rNew]; simp [hwire]⟩
        · have ho_rem : o ∈ (N.openLegs.erase p).erase q :=
            Finset.mem_erase.mpr ⟨hoq, Finset.mem_erase.mpr ⟨hop, ho⟩⟩
          have ho_ne_r : o ≠ rNew := fun h => hr_not (h ▸ ho)
          exact ⟨o, Finset.mem_insert_of_mem ho_rem,
            by dsimp only [N', mergeTwoConsumers, rNew] at ho_ne_r ⊢; simp [ho_ne_r]⟩
  refine ⟨hnodes_card, hedges_card, hopen_card, hwireSet, ?_⟩
  intro wVal openVal' hval'
  let openVal : ℕ → Bool := fun o =>
    if o = p ∨ o = q then openVal' rNew else openVal' o
  refine ⟨openVal, ?_, ?_⟩
  · intro o ho
    by_cases hop : o = p
    · rw [hop]
      have hr_mem : rNew ∈ N'.openLegs := Finset.mem_insert_self _ _
      simp only [openVal, true_or, ↓reduceIte, hval' rNew hr_mem]
      congr 1
      dsimp only [N', mergeTwoConsumers, rNew]
      simp
    · by_cases hoq : o = q
      · rw [hoq]
        have hr_mem : rNew ∈ N'.openLegs := Finset.mem_insert_self _ _
        simp only [openVal, or_true, ↓reduceIte, hval' rNew hr_mem]
        congr 1
        dsimp only [N', mergeTwoConsumers, rNew]
        simp [hwire]
      · have ho_rem : o ∈ N'.openLegs :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hoq, Finset.mem_erase.mpr ⟨hop, ho⟩⟩)
        have ho_ne_r : o ≠ rNew := fun h => hr_not (h ▸ ho)
        simp only [openVal, hop, hoq, or_self, ↓reduceIte, hval' o ho_rem]
        congr 1
        dsimp only [N', mergeTwoConsumers, rNew] at ho_ne_r ⊢
        simp [ho_ne_r]
  · have heP_not_ins : eP ∉ insert eQ N.edges := by simp [heP_ne_eQ, heP_not]
    unfold contract
    change (∑ y'' : ↥(insert eP (insert eQ N.edges)) → Bool,
        ∏ v ∈ insert vNew N.nodes,
          N'.tensor v (fun j => evalTarget openVal' y'' (N'.leg (v, j)))) = _
    rw [sum_insert_edgeAssign heP_not_ins]
    simp_rw [sum_insert_edgeAssign heQ_not]
    have hprod_split :
        ∀ (bP bQ : Bool) (y : ↥N.edges → Bool),
          (∏ v ∈ insert vNew N.nodes,
            N'.tensor v (fun j =>
              evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y)) (N'.leg (v, j)))) =
          (if bP = openVal' rNew ∧ bQ = openVal' rNew then (1 : R) else 0) *
            ∏ v ∈ N.nodes,
              N.tensor v (fun j =>
                evalTarget (fun o => if o = p then bP else if o = q then bQ else openVal' o)
                  y (N.leg (v, j))) := by
      intro bP bQ y
      rw [Finset.prod_insert hv_not]
      congr 1
      · have heP_mem : eP ∈ insert eP (insert eQ N.edges) := Finset.mem_insert_self _ _
        have heQ_mem : eQ ∈ insert eP (insert eQ N.edges) :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hleg0 : N'.leg (vNew, 0) = Sum.inl rNew := by
          change (if vNew = vNew then if (0 : ℕ) = 0 then Sum.inl rNew else _ else _) = Sum.inl rNew
          simp
        have hleg1 : N'.leg (vNew, 1) = Sum.inr eP := by
          change (if vNew = vNew then if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then Sum.inr eP else _ else _) = Sum.inr eP
          simp
        have hleg2 : N'.leg (vNew, 2) = Sum.inr eQ := by
          change (if vNew = vNew then if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else Sum.inr eQ else _) = Sum.inr eQ
          simp
        have h0 : evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y))
            (N'.leg (vNew, 0)) = openVal' rNew := by rw [hleg0]; rfl
        have h1 : evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y))
            (N'.leg (vNew, 1)) = bP := by
          rw [hleg1, evalTarget_inr _ _ heP_mem, extendEdgeAssign_self]
        have h2 : evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y))
            (N'.leg (vNew, 2)) = bQ := by
          rw [hleg2, evalTarget_inr _ _ heQ_mem,
            extendEdgeAssign_other heP_not_ins bP _ (Finset.mem_insert_self eQ N.edges),
            extendEdgeAssign_self]
        have hten0 :
            N'.tensor vNew (fun j =>
              evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y)) (N'.leg (vNew, j))) =
            if evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y)) (N'.leg (vNew, 1)) =
                evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y)) (N'.leg (vNew, 0)) ∧
               evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y)) (N'.leg (vNew, 2)) =
                evalTarget openVal' (extendEdgeAssign eP bP (extendEdgeAssign eQ bQ y)) (N'.leg (vNew, 0))
            then (1 : R) else 0 := by
          change (if vNew = vNew then _ else _) = _
          simp
        rw [hten0, h0, h1, h2]
      · refine Finset.prod_congr rfl fun v hvN => ?_
        have hne_v : v ≠ vNew := fun h => hv_not (h ▸ hvN)
        have hten : N'.tensor v = N.tensor v := by
          ext b
          dsimp only [N', mergeTwoConsumers, vNew] at hne_v ⊢
          simp [hne_v]
        rw [hten]
        apply N.tensor_congr v hvN
        intro j hj
        have hleg_def :
            N'.leg (v, j) =
              if N.leg (v, j) = Sum.inl p then Sum.inr eP
              else if N.leg (v, j) = Sum.inl q then Sum.inr eQ
              else N.leg (v, j) := by
          dsimp only [N', mergeTwoConsumers, vNew, eP, eQ] at hne_v ⊢
          simp [hne_v]
        rw [hleg_def]
        have heP_mem : eP ∈ insert eP (insert eQ N.edges) := Finset.mem_insert_self _ _
        have heQ_mem : eQ ∈ insert eP (insert eQ N.edges) :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hval := N.leg_valid v hvN j hj
        cases hleg : N.leg (v, j) with
        | inl o =>
            by_cases hop : o = p
            · rw [hop]
              simp only [↓reduceIte, evalTarget_inr _ _ heP_mem, extendEdgeAssign_self,
                evalTarget_inl]
            · by_cases hoq : o = q
              · rw [hoq]
                have hne_qp : (Sum.inl q : ℕ ⊕ ℕ) ≠ Sum.inl p := by simp [hpq.symm]
                simp only [hne_qp, ↓reduceIte, evalTarget_inr _ _ heQ_mem, evalTarget_inl,
                  hpq.symm]
                rw [extendEdgeAssign_other heP_not_ins bP _ (Finset.mem_insert_self eQ N.edges),
                  extendEdgeAssign_self]
              · have hne1 : (Sum.inl o : ℕ ⊕ ℕ) ≠ Sum.inl p := by simp [hop]
                have hne2 : (Sum.inl o : ℕ ⊕ ℕ) ≠ Sum.inl q := by simp [hoq]
                simp [hne1, hne2, hop, hoq]
        | inr e =>
            rw [hleg] at hval
            have he_mem : e ∈ insert eP (insert eQ N.edges) :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hval)
            have he_insQ : e ∈ insert eQ N.edges := Finset.mem_insert_of_mem hval
            simp only [reduceCtorEq, ↓reduceIte, evalTarget_inr _ _ he_mem,
              evalTarget_inr _ _ hval]
            rw [extendEdgeAssign_other heP_not_ins bP _ he_insQ,
              extendEdgeAssign_other heQ_not bQ y hval]
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hbool_sum :
        ∀ G : Bool → Bool → R,
          (∑ bP : Bool, ∑ bQ : Bool,
            (if bP = openVal' rNew ∧ bQ = openVal' rNew then (1 : R) else 0) * G bP bQ) =
          G (openVal' rNew) (openVal' rNew) := by
      intro G
      cases openVal' rNew <;> simp
    rw [hbool_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun v hvN => ?_
    apply N.tensor_congr v hvN
    intro j _
    cases N.leg (v, j) with
    | inl o =>
        dsimp [evalTarget, openVal]
        by_cases hop : o = p
        · simp [hop]
        · by_cases hoq : o = q <;> simp [hop, hoq]
    | inr e => rfl

/-- Attaches an internal gate node of arity `3` (`op`, `wLeft`, `wRight`) to a unique open consumer
leg `p ∈ N.openLegs` (`N.wireOf p = gWire`), replacing `p` with two open consumer legs `oL, oR`
tagged with `wLeft` and `wRight`, and increasing `nodes.card + openLegs.card` by `+2` and
`edges.card + 2 * openLegs.card` by `+3`. -/
def attachGateToConsumer {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount)
    (p : ℕ) (hp : p ∈ N.openLegs)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wLeft wRight : Fin wCount) :
    OpenTrivalentNetwork R wCount :=
  let vNew := freshNat N.nodes
  let eP := freshNat N.edges
  let oL := freshNat N.openLegs
  let oR := freshNat N.openLegs + 1
  { nodes := insert vNew N.nodes
    edges := insert eP N.edges
    openLegs := insert oL (insert oR (N.openLegs.erase p))
    arity := fun v => if v = vNew then 3 else N.arity v
    arity_le_three := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hvN
      · simp
      · by_cases h : v = vNew
        · simp [h]
        · simp [h, N.arity_le_three v hvN]
    leg := fun pt =>
      if pt.1 = vNew then
        if pt.2 = 0 then Sum.inl oL
        else if pt.2 = 1 then Sum.inl oR
        else Sum.inr eP
      else
        if N.leg pt = Sum.inl p then Sum.inr eP
        else N.leg pt
    tensor := fun v b =>
      if v = vNew then
        if boolToZMod (b 2) = op (boolToZMod (b 0)) (boolToZMod (b 1)) then 1 else 0
      else N.tensor v b
    tensor_congr := fun v hv bA bB h => by
      by_cases hv_eq : v = vNew
      · simp only [hv_eq, ↓reduceIte] at h ⊢
        rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte]
          exact N.tensor_congr v hvN bA bB fun j hj => h j (by simpa [hv_eq] using hj)
    wireOf := fun o =>
      if o = oL then wLeft
      else if o = oR then wRight
      else N.wireOf o
    leg_valid := fun v hv j hj => by
      by_cases hv_eq : v = vNew
      · subst hv_eq
        simp only [↓reduceIte]
        by_cases hj0 : j = 0
        · simp [hj0]
        · by_cases hj1 : j = 1 <;> simp [hj0, hj1]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte] at hj ⊢
          by_cases hlp : N.leg (v, j) = Sum.inl p
          · simp [hlp]
          · simp only [hlp, ↓reduceIte]
            have hval := N.leg_valid v hvN j hj
            cases hleg : N.leg (v, j) with
            | inl o =>
                rw [hleg] at hval hlp
                have hop : o ≠ p := fun h => hlp (by simp [h])
                exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hop, hval⟩))
            | inr e =>
                rw [hleg] at hval
                exact Finset.mem_insert_of_mem hval
    open_deg_eq_one := fun o ho => by
      have hv_not : vNew ∉ N.nodes := freshNat_notMem N.nodes
      have hoL_not : oL ∉ N.openLegs := freshNat_notMem N.openLegs
      have hoR_not : oR ∉ N.openLegs := freshNat_add_notMem N.openLegs 1
      have hoL_ne_oR : oL ≠ oR := by dsimp [oL, oR]; omega
      rcases N.pins_insert_three hv_not with ⟨hpins_eq, hdisj⟩
      rw [hpins_eq, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      rcases Finset.mem_insert.mp ho with rfl | ho_rest
      · have hnew :
            (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
              fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl oL
                  else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                Sum.inl oL) = {(vNew, 0)} := by
          ext pt
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hcond⟩
            · rfl
            · simp [hoL_ne_oR.symm] at hcond
            · simp at hcond
          · rintro rfl; simp
        have hold :
            (N.pins.filter fun pt =>
              (if pt.1 = vNew then
                if pt.2 = 0 then Sum.inl oL
                else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
              else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
              Sum.inl oL) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pt hpt
          rcases Finset.mem_filter.mp hpt with ⟨hpt_pin, hcond⟩
          rcases N.mem_pins_iff.mp hpt_pin with ⟨hpt1, hpt2⟩
          have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hpt1)
          simp only [hne_v, ↓reduceIte] at hcond
          split_ifs at hcond with h1
          have hval := N.leg_valid pt.1 hpt1 pt.2 hpt2
          rw [hcond] at hval
          exact hoL_not hval
        rw [hnew, hold, Finset.card_singleton, Finset.card_empty]
      · rcases Finset.mem_insert.mp ho_rest with rfl | ho_er
        · have hnew :
              (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
                fun pt =>
                  (if pt.1 = vNew then
                    if pt.2 = 0 then Sum.inl oL
                    else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                  else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                  Sum.inl oR) = {(vNew, 1)} := by
            ext pt
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hcond⟩
              · simp [hoL_ne_oR] at hcond
              · rfl
              · simp at hcond
            · rintro rfl; simp
          have hold :
              (N.pins.filter fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl oL
                  else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                Sum.inl oR) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro pt hpt
            rcases Finset.mem_filter.mp hpt with ⟨hpt_pin, hcond⟩
            rcases N.mem_pins_iff.mp hpt_pin with ⟨hpt1, hpt2⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hpt1)
            simp only [hne_v, ↓reduceIte] at hcond
            split_ifs at hcond with h1
            have hval := N.leg_valid pt.1 hpt1 pt.2 hpt2
            rw [hcond] at hval
            exact hoR_not hval
          rw [hnew, hold, Finset.card_singleton, Finset.card_empty]
        · rcases Finset.mem_erase.mp ho_er with ⟨ho_ne_p, ho_old⟩
          have ho_ne_L : o ≠ oL := fun h => hoL_not (h ▸ ho_old)
          have ho_ne_R : o ≠ oR := fun h => hoR_not (h ▸ ho_old)
          have hnew :
              (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
                fun pt =>
                  (if pt.1 = vNew then
                    if pt.2 = 0 then Sum.inl oL
                    else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                  else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                  Sum.inl o) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro pt hpt
            rcases Finset.mem_filter.mp hpt with ⟨hpt_in, hcond⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpt_in
            rcases hpt_in with rfl | rfl | rfl
            · simp [ho_ne_L.symm] at hcond
            · simp [ho_ne_R.symm] at hcond
            · simp at hcond
          have hold :
              (N.pins.filter fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl oL
                  else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                Sum.inl o) =
              (N.pins.filter fun pt => N.leg pt = Sum.inl o) := by
            ext pt
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpt_pin, hcond⟩
              have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
              simp only [hne_v, ↓reduceIte] at hcond
              split_ifs at hcond with h1
              exact ⟨hpt_pin, hcond⟩
            · rintro ⟨hpt_pin, hleg⟩
              have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
              simp [hpt_pin, hne_v, hleg, ho_ne_p]
          rw [hnew, hold, Finset.card_empty, zero_add]
          exact N.open_deg_eq_one o ho_old
    edge_deg_eq_two := fun e he => by
      have hv_not : vNew ∉ N.nodes := freshNat_notMem N.nodes
      have heP_not : eP ∉ N.edges := freshNat_notMem N.edges
      rcases N.pins_insert_three hv_not with ⟨hpins_eq, hdisj⟩
      rw [hpins_eq, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      rcases Finset.mem_insert.mp he with rfl | he_old
      · have hnew :
            (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
              fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl oL
                  else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                Sum.inr eP) = {(vNew, 2)} := by
          ext pt
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hcond⟩
            · simp at hcond
            · simp at hcond
            · rfl
          · rintro rfl; simp
        have hold :
            (N.pins.filter fun pt =>
              (if pt.1 = vNew then
                if pt.2 = 0 then Sum.inl oL
                else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
              else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
              Sum.inr eP) =
            (N.pins.filter fun pt => N.leg pt = Sum.inl p) := by
          ext pt
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpt_pin, hcond⟩
            rcases N.mem_pins_iff.mp hpt_pin with ⟨hpt1, hpt2⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hpt1)
            simp only [hne_v, ↓reduceIte] at hcond
            by_cases hlp : N.leg pt = Sum.inl p
            · exact ⟨hpt_pin, hlp⟩
            · simp only [hlp, ↓reduceIte] at hcond
              have hval := N.leg_valid pt.1 hpt1 pt.2 hpt2
              rw [hcond] at hval
              exact (heP_not hval).elim
          · rintro ⟨hpt_pin, hlp⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
            simp [hpt_pin, hne_v, hlp]
        have hdeg_p : (N.pins.filter fun pt => N.leg pt = Sum.inl p).card = 1 :=
          N.open_deg_eq_one p hp
        rw [hnew, hold, Finset.card_singleton, hdeg_p]
      · have he_ne_eP : e ≠ eP := fun h => heP_not (h ▸ he_old)
        have hnew :
            (({(vNew, 0), (vNew, 1), (vNew, 2)} : Finset (ℕ × ℕ)).filter
              fun pt =>
                (if pt.1 = vNew then
                  if pt.2 = 0 then Sum.inl oL
                  else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
                else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
                Sum.inr e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pt hpt
          rcases Finset.mem_filter.mp hpt with ⟨hpt_in, hcond⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpt_in
          rcases hpt_in with rfl | rfl | rfl
          · simp at hcond
          · simp at hcond
          · simp [he_ne_eP.symm] at hcond
        have hold :
            (N.pins.filter fun pt =>
              (if pt.1 = vNew then
                if pt.2 = 0 then Sum.inl oL
                else if pt.2 = 1 then Sum.inl oR else Sum.inr eP
              else if N.leg pt = Sum.inl p then Sum.inr eP else N.leg pt) =
              Sum.inr e) =
            (N.pins.filter fun pt => N.leg pt = Sum.inr e) := by
          ext pt
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpt_pin, hcond⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
            simp only [hne_v, ↓reduceIte] at hcond
            by_cases hlp : N.leg pt = Sum.inl p
            · simp [hlp, he_ne_eP.symm] at hcond
            · simp only [hlp, ↓reduceIte] at hcond
              exact ⟨hpt_pin, hcond⟩
          · rintro ⟨hpt_pin, hleg⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (N.mem_pins_iff.mp hpt_pin).1)
            simp [hpt_pin, hne_v, hleg]
        rw [hnew, hold, Finset.card_empty, zero_add]
        exact N.edge_deg_eq_two e he_old }

lemma attachGateToConsumer_spec {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount)
    (p : ℕ) (hp : p ∈ N.openLegs)
    (huniq : ∀ o ∈ N.openLegs, N.wireOf o = N.wireOf p → o = p)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wLeft wRight : Fin wCount) :
    let N' := N.attachGateToConsumer p hp op wLeft wRight
    N'.nodes.card = N.nodes.card + 1 ∧
    N'.edges.card = N.edges.card + 1 ∧
    N'.openLegs.card = N.openLegs.card + 1 ∧
    N'.openWireSet = (N.openWireSet.erase (N.wireOf p)) ∪ {wLeft, wRight} ∧
    (∀ (wVal : Fin wCount → Bool) (openVal' : ℕ → Bool),
      boolToZMod (wVal (N.wireOf p)) =
        op (boolToZMod (wVal wLeft)) (boolToZMod (wVal wRight)) →
      (∀ o ∈ N'.openLegs, openVal' o = wVal (N'.wireOf o)) →
      ∃ openVal : ℕ → Bool,
        (∀ o ∈ N.openLegs, openVal o = wVal (N.wireOf o)) ∧
        N'.contract openVal' = N.contract openVal) := by
  intro N'
  let vNew := freshNat N.nodes
  let eP := freshNat N.edges
  let oL := freshNat N.openLegs
  let oR := freshNat N.openLegs + 1
  have hv_not : vNew ∉ N.nodes := freshNat_notMem N.nodes
  have heP_not : eP ∉ N.edges := freshNat_notMem N.edges
  have hoL_not : oL ∉ N.openLegs := freshNat_notMem N.openLegs
  have hoR_not : oR ∉ N.openLegs := freshNat_add_notMem N.openLegs 1
  have hoL_ne_oR : oL ≠ oR := by dsimp [oL, oR]; omega
  have hnodes_card : N'.nodes.card = N.nodes.card + 1 :=
    Finset.card_insert_of_notMem hv_not
  have hedges_card : N'.edges.card = N.edges.card + 1 :=
    Finset.card_insert_of_notMem heP_not
  have hopen_card : N'.openLegs.card = N.openLegs.card + 1 := by
    have hoR_not_er : oR ∉ N.openLegs.erase p := fun h => hoR_not (Finset.erase_subset _ _ h)
    have hoL_not_er : oL ∉ N.openLegs.erase p := fun h => hoL_not (Finset.erase_subset _ _ h)
    have hoL_not_ins : oL ∉ insert oR (N.openLegs.erase p) := by
      simp [hoL_ne_oR, hoL_not_er]
    have her := Finset.card_erase_add_one hp
    change (insert oL (insert oR (N.openLegs.erase p))).card = N.openLegs.card + 1
    rw [Finset.card_insert_of_notMem hoL_not_ins, Finset.card_insert_of_notMem hoR_not_er]
    omega
  have hwireSet : N'.openWireSet = (N.openWireSet.erase (N.wireOf p)) ∪ {wLeft, wRight} := by
    ext w
    simp only [openWireSet, Finset.mem_image, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨o, ho', rfl⟩
      rcases Finset.mem_insert.mp ho' with rfl | ho_rest
      · exact Or.inr (Or.inl (by change (if oL = oL then wLeft else _) = wLeft; simp))
      · rcases Finset.mem_insert.mp ho_rest with rfl | ho_er
        · exact Or.inr (Or.inr (by
            change (if oR = oL then wLeft else if oR = oR then wRight else _) = wRight
            simp [hoL_ne_oR.symm]))
        · rcases Finset.mem_erase.mp ho_er with ⟨ho_ne_p, ho_old⟩
          have ho_ne_L : o ≠ oL := fun h => hoL_not (h ▸ ho_old)
          have ho_ne_R : o ≠ oR := fun h => hoR_not (h ▸ ho_old)
          have hw_eq : N'.wireOf o = N.wireOf o := by
            change (if o = oL then wLeft else if o = oR then wRight else N.wireOf o) = N.wireOf o
            simp [ho_ne_L, ho_ne_R]
          rw [hw_eq]
          have hw_ne : N.wireOf o ≠ N.wireOf p := fun h => ho_ne_p (huniq o ho_old h)
          exact Or.inl ⟨hw_ne, o, ho_old, rfl⟩
    · rintro (⟨hw_ne, o, ho_old, rfl⟩ | hwL | hwR)
      · have ho_ne_p : o ≠ p := fun h => hw_ne (h ▸ rfl)
        have ho_ne_L : o ≠ oL := fun h => hoL_not (h ▸ ho_old)
        have ho_ne_R : o ≠ oR := fun h => hoR_not (h ▸ ho_old)
        refine ⟨o, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ho_ne_p, ho_old⟩)), ?_⟩
        dsimp only [N', attachGateToConsumer, oL, oR] at ho_ne_L ho_ne_R ⊢
        simp [ho_ne_L, ho_ne_R]
      · rw [hwL]
        exact ⟨oL, Finset.mem_insert_self _ _,
          by dsimp only [N', attachGateToConsumer, oL]; simp⟩
      · rw [hwR]
        exact ⟨oR, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by dsimp only [N', attachGateToConsumer, oL, oR] at hoL_ne_oR ⊢; simp⟩
  refine ⟨hnodes_card, hedges_card, hopen_card, hwireSet, ?_⟩
  intro wVal openVal' hgate_eq hval'
  let openVal : ℕ → Bool := fun o => if o = p then wVal (N.wireOf p) else openVal' o
  refine ⟨openVal, ?_, ?_⟩
  · intro o ho
    by_cases hop : o = p
    · rw [hop]; simp [openVal]
    · have ho_ne_L : o ≠ oL := fun h => hoL_not (h ▸ ho)
      have ho_ne_R : o ≠ oR := fun h => hoR_not (h ▸ ho)
      have ho' : o ∈ N'.openLegs :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hop, ho⟩))
      simp only [openVal, hop, ↓reduceIte, hval' o ho']
      congr 1
      change (if o = oL then wLeft else if o = oR then wRight else N.wireOf o) = N.wireOf o
      simp [ho_ne_L, ho_ne_R]
  · unfold contract
    change (∑ y' : ↥(insert eP N.edges) → Bool,
        ∏ v ∈ insert vNew N.nodes,
          N'.tensor v (fun j => evalTarget openVal' y' (N'.leg (v, j)))) = _
    rw [sum_insert_edgeAssign heP_not]
    have hoL_val : openVal' oL = wVal wLeft := by
      have h := hval' oL (Finset.mem_insert_self _ _)
      have hwL : N'.wireOf oL = wLeft := by
        change (if oL = oL then wLeft else _) = wLeft; simp
      rwa [hwL] at h
    have hoR_val : openVal' oR = wVal wRight := by
      have h := hval' oR (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hwR : N'.wireOf oR = wRight := by
        change (if oR = oL then wLeft else if oR = oR then wRight else _) = wRight
        simp [hoL_ne_oR.symm]
      rwa [hwR] at h
    have htarget_bit :
        ∀ bP : Bool,
          (boolToZMod bP = op (boolToZMod (openVal' oL)) (boolToZMod (openVal' oR))) ↔
            bP = wVal (N.wireOf p) := by
      intro bP
      rw [hoL_val, hoR_val, ← hgate_eq]
      constructor
      · intro h; exact boolToZMod_injective h
      · intro h; rw [h]
    have hprod_split :
        ∀ (bP : Bool) (y : ↥N.edges → Bool),
          (∏ v ∈ insert vNew N.nodes,
            N'.tensor v (fun j => evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (v, j)))) =
          (if bP = wVal (N.wireOf p) then (1 : R) else 0) *
            ∏ v ∈ N.nodes,
              N.tensor v (fun j =>
                evalTarget (fun o => if o = p then bP else openVal' o) y (N.leg (v, j))) := by
      intro bP y
      rw [Finset.prod_insert hv_not]
      congr 1
      · have heP_mem : eP ∈ insert eP N.edges := Finset.mem_insert_self _ _
        have hleg0 : N'.leg (vNew, 0) = Sum.inl oL := by
          change (if vNew = vNew then if (0 : ℕ) = 0 then Sum.inl oL else _ else _) = Sum.inl oL
          simp
        have hleg1 : N'.leg (vNew, 1) = Sum.inl oR := by
          change (if vNew = vNew then if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then Sum.inl oR else _ else _) = Sum.inl oR
          simp
        have hleg2 : N'.leg (vNew, 2) = Sum.inr eP := by
          change (if vNew = vNew then if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else Sum.inr eP else _) = Sum.inr eP
          simp
        have h0 : evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, 0)) = openVal' oL := by
          rw [hleg0]; rfl
        have h1 : evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, 1)) = openVal' oR := by
          rw [hleg1]; rfl
        have h2 : evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, 2)) = bP := by
          rw [hleg2, evalTarget_inr _ _ heP_mem, extendEdgeAssign_self]
        have hten0 :
            N'.tensor vNew (fun j => evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, j))) =
            if boolToZMod (evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, 2))) =
                op (boolToZMod (evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, 0))))
                   (boolToZMod (evalTarget openVal' (extendEdgeAssign eP bP y) (N'.leg (vNew, 1))))
            then (1 : R) else 0 := by
          change (if vNew = vNew then _ else _) = _
          simp
        rw [hten0, h0, h1, h2]
        simp only [htarget_bit bP]
      · refine Finset.prod_congr rfl fun v hvN => ?_
        have hne_v : v ≠ vNew := fun h => hv_not (h ▸ hvN)
        have hten : N'.tensor v = N.tensor v := by
          ext b
          dsimp only [N', attachGateToConsumer, vNew] at hne_v ⊢
          simp [hne_v]
        rw [hten]
        apply N.tensor_congr v hvN
        intro j hj
        have hleg_def :
            N'.leg (v, j) =
              if N.leg (v, j) = Sum.inl p then Sum.inr eP else N.leg (v, j) := by
          dsimp only [N', attachGateToConsumer, vNew, eP] at hne_v ⊢
          simp [hne_v]
        rw [hleg_def]
        have heP_mem : eP ∈ insert eP N.edges := Finset.mem_insert_self _ _
        have hval := N.leg_valid v hvN j hj
        cases hleg : N.leg (v, j) with
        | inl o =>
            by_cases hop : o = p
            · rw [hop]
              simp only [↓reduceIte, evalTarget_inr _ _ heP_mem, extendEdgeAssign_self,
                evalTarget_inl]
            · have hne1 : (Sum.inl o : ℕ ⊕ ℕ) ≠ Sum.inl p := by simp [hop]
              simp [hne1, hop]
        | inr e =>
            rw [hleg] at hval
            have he_mem : e ∈ insert eP N.edges := Finset.mem_insert_of_mem hval
            simp only [reduceCtorEq, ↓reduceIte, evalTarget_inr _ _ he_mem,
              evalTarget_inr _ _ hval]
            exact extendEdgeAssign_other heP_not bP y hval
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hbool_sum :
        ∀ G : Bool → R,
          (∑ bP : Bool, (if bP = wVal (N.wireOf p) then (1 : R) else 0) * G bP) =
            G (wVal (N.wireOf p)) := by
      intro G
      cases wVal (N.wireOf p) <;> simp
    rw [hbool_sum]

/-- Deduplicates all open consumer legs demanding wire `w ∈ N.openWireSet` down to a single unique
open leg `p ∈ N'.openLegs` while preserving `nodes.card + openLegs.card`,
`edges.card + 2 * openLegs.card`, `openWireSet`, and contraction semantics. -/
lemma dedupTargetWire_exists {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount) {w : Fin wCount} (hw : w ∈ N.openWireSet) :
    ∃ (N' : OpenTrivalentNetwork R wCount) (p : ℕ),
      p ∈ N'.openLegs ∧
      N'.wireOf p = w ∧
      (∀ o ∈ N'.openLegs, N'.wireOf o = w → o = p) ∧
      N'.nodes.card + N'.openLegs.card = N.nodes.card + N.openLegs.card ∧
      N'.edges.card + 2 * N'.openLegs.card = N.edges.card + 2 * N.openLegs.card ∧
      N'.openWireSet = N.openWireSet ∧
      (∀ (wVal : Fin wCount → Bool) (openVal' : ℕ → Bool),
        (∀ o ∈ N'.openLegs, openVal' o = wVal (N'.wireOf o)) →
        ∃ openVal : ℕ → Bool,
          (∀ o ∈ N.openLegs, openVal o = wVal (N.wireOf o)) ∧
          N'.contract openVal' = N.contract openVal) := by
  suffices hmain :
      ∀ (m : ℕ) (M : OpenTrivalentNetwork R wCount),
        (M.openLegs.filter fun o => M.wireOf o = w).card = m →
        w ∈ M.openWireSet →
        ∃ (N' : OpenTrivalentNetwork R wCount) (p : ℕ),
          p ∈ N'.openLegs ∧
          N'.wireOf p = w ∧
          (∀ o ∈ N'.openLegs, N'.wireOf o = w → o = p) ∧
          N'.nodes.card + N'.openLegs.card = M.nodes.card + M.openLegs.card ∧
          N'.edges.card + 2 * N'.openLegs.card = M.edges.card + 2 * M.openLegs.card ∧
          N'.openWireSet = M.openWireSet ∧
          (∀ (wVal : Fin wCount → Bool) (openVal' : ℕ → Bool),
            (∀ o ∈ N'.openLegs, openVal' o = wVal (N'.wireOf o)) →
            ∃ openVal : ℕ → Bool,
              (∀ o ∈ M.openLegs, openVal o = wVal (M.wireOf o)) ∧
              N'.contract openVal' = M.contract openVal) from
    hmain _ N rfl hw
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro M hm hwM
    rcases Finset.mem_image.mp hwM with ⟨o0, ho0, hwo0⟩
    have hpos : 1 ≤ m := by
      rw [← hm]
      exact Finset.card_pos.mpr ⟨o0, Finset.mem_filter.mpr ⟨ho0, hwo0⟩⟩
    by_cases hm1 : m = 1
    · rw [hm1] at hm
      rcases Finset.card_eq_one.mp hm with ⟨p, hp_eq⟩
      have hp_mem_f : p ∈ M.openLegs.filter (fun o => M.wireOf o = w) := by
        rw [hp_eq]; exact Finset.mem_singleton_self p
      rcases Finset.mem_filter.mp hp_mem_f with ⟨hp_open, hp_wire⟩
      refine ⟨M, p, hp_open, hp_wire, ?_, rfl, rfl, rfl,
        fun _ openVal' h => ⟨openVal', h, rfl⟩⟩
      intro o ho hwo
      have hmem : o ∈ M.openLegs.filter (fun o => M.wireOf o = w) :=
        Finset.mem_filter.mpr ⟨ho, hwo⟩
      rw [hp_eq] at hmem
      exact Finset.mem_singleton.mp hmem
    · have hgt : 1 < (M.openLegs.filter fun o => M.wireOf o = w).card := by omega
      rcases Finset.one_lt_card.mp hgt with ⟨p, hp_f, q, hq_f, hpq⟩
      rcases Finset.mem_filter.mp hp_f with ⟨hp, hwp⟩
      rcases Finset.mem_filter.mp hq_f with ⟨hq, hwq⟩
      let M₁ := M.mergeTwoConsumers p q hp hq hpq
      rcases M.mergeTwoConsumers_spec p q hp hq hpq (hwp.trans hwq.symm) with
        ⟨hn₁, he₁, ho₁, hws₁, hsem₁⟩
      have hfilt_lt : (M₁.openLegs.filter fun o => M₁.wireOf o = w).card < m := by
        let rNew := freshNat M.openLegs
        have hr_not : rNew ∉ M.openLegs := freshNat_notMem M.openLegs
        have hsub :
            (M₁.openLegs.filter fun o => M₁.wireOf o = w) ⊆
              insert rNew (((M.openLegs.filter fun o => M.wireOf o = w).erase p).erase q) := by
          intro o ho_f
          rcases Finset.mem_filter.mp ho_f with ⟨ho_m1, hwo_m1⟩
          rcases Finset.mem_insert.mp ho_m1 with rfl | ho_rem
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_erase.mp ho_rem with ⟨ho_neq, ho_erp⟩
            rcases Finset.mem_erase.mp ho_erp with ⟨ho_nep, ho_old⟩
            have ho_ner : o ≠ rNew := fun h => hr_not (h ▸ ho_old)
            have hwo_old : M.wireOf o = w := by
              simpa [M₁, mergeTwoConsumers, rNew, ho_ner] using hwo_m1
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨ho_neq,
                Finset.mem_erase.mpr ⟨ho_nep, Finset.mem_filter.mpr ⟨ho_old, hwo_old⟩⟩⟩)
        have hq_er : q ∈ (M.openLegs.filter fun o => M.wireOf o = w).erase p :=
          Finset.mem_erase.mpr ⟨hpq.symm, hq_f⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_insert_le rNew
          (((M.openLegs.filter fun o => M.wireOf o = w).erase p).erase q)
        have hc3 := Finset.card_erase_add_one hq_er
        have hc4 := Finset.card_erase_add_one hp_f
        omega
      rcases ih _ hfilt_lt M₁ rfl (hws₁.symm ▸ hwM) with
        ⟨N', pFin, hpFin, hwpFin, huniqFin, hnFin, heFin, hwsFin, hsemFin⟩
      dsimp only [M₁] at hn₁ he₁ ho₁ hws₁ hnFin heFin hwsFin
      refine ⟨N', pFin, hpFin, hwpFin, huniqFin, by omega, by omega, hwsFin.trans hws₁, ?_⟩
      intro wVal openVal' hval'
      rcases hsemFin wVal openVal' hval' with ⟨val₁, hval₁, hceq₁⟩
      rcases hsem₁ wVal val₁ hval₁ with ⟨val₀, hval₀, hceq₀⟩
      exact ⟨val₀, hval₀, hceq₁.trans hceq₀⟩

/-- Deduplicates all open consumer legs across every wire in `N.openWireSet` so `N'.wireOf` is
injective on `N'.openLegs` (`N'.openLegs.card = N.openWireSet.card`) while preserving
`nodes.card + openLegs.card` and `edges.card + 2 * openLegs.card`. -/
lemma dedupAllOpenWires_exists {R : Type*} [CommRing R] {wCount : ℕ}
    (N : OpenTrivalentNetwork R wCount) :
    ∃ N' : OpenTrivalentNetwork R wCount,
      Set.InjOn N'.wireOf (N'.openLegs : Set ℕ) ∧
      N'.openLegs.card = N.openWireSet.card ∧
      N'.openWireSet = N.openWireSet ∧
      N'.nodes.card + N'.openLegs.card = N.nodes.card + N.openLegs.card ∧
      N'.edges.card + 2 * N'.openLegs.card = N.edges.card + 2 * N.openLegs.card ∧
      (∀ (wVal : Fin wCount → Bool) (openVal' : ℕ → Bool),
        (∀ o ∈ N'.openLegs, openVal' o = wVal (N'.wireOf o)) →
        ∃ openVal : ℕ → Bool,
          (∀ o ∈ N.openLegs, openVal o = wVal (N.wireOf o)) ∧
          N'.contract openVal' = N.contract openVal) := by
  suffices hmain :
      ∀ (d : ℕ) (M : OpenTrivalentNetwork R wCount),
        M.openLegs.card - M.openWireSet.card = d →
        ∃ N' : OpenTrivalentNetwork R wCount,
          Set.InjOn N'.wireOf (N'.openLegs : Set ℕ) ∧
          N'.openLegs.card = M.openWireSet.card ∧
          N'.openWireSet = M.openWireSet ∧
          N'.nodes.card + N'.openLegs.card = M.nodes.card + M.openLegs.card ∧
          N'.edges.card + 2 * N'.openLegs.card = M.edges.card + 2 * M.openLegs.card ∧
          (∀ (wVal : Fin wCount → Bool) (openVal' : ℕ → Bool),
            (∀ o ∈ N'.openLegs, openVal' o = wVal (N'.wireOf o)) →
            ∃ openVal : ℕ → Bool,
              (∀ o ∈ M.openLegs, openVal o = wVal (M.wireOf o)) ∧
              N'.contract openVal' = M.contract openVal) from
    hmain _ N rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M hd
    have hws_le : M.openWireSet.card ≤ M.openLegs.card := Finset.card_image_le
    by_cases hinj : Set.InjOn M.wireOf (M.openLegs : Set ℕ)
    · have hcard_eq : M.openWireSet.card = M.openLegs.card :=
        Finset.card_image_of_injOn hinj
      exact ⟨M, hinj, hcard_eq.symm, rfl, rfl, rfl, fun _ openVal' h => ⟨openVal', h, rfl⟩⟩
    · have hnot_inj : ∃ p ∈ M.openLegs, ∃ q ∈ M.openLegs, p ≠ q ∧ M.wireOf p = M.wireOf q := by
        by_contra hall
        apply hinj
        intro p hp q hq hwire
        by_contra hpq
        exact hall ⟨p, hp, q, hq, hpq, hwire⟩
      rcases hnot_inj with ⟨p, hp, q, hq, hpq, hwire⟩
      have hcard_lt : M.openWireSet.card < M.openLegs.card := by
        have hsub : M.openWireSet ⊆ (M.openLegs.erase q).image M.wireOf := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨o, ho, rfl⟩
          by_cases hoq : o = q
          · subst hoq
            exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpq, hp⟩, hwire⟩
          · exact Finset.mem_image.mpr ⟨o, Finset.mem_erase.mpr ⟨hoq, ho⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2 : ((M.openLegs.erase q).image M.wireOf).card ≤ (M.openLegs.erase q).card :=
          Finset.card_image_le
        have h3 := Finset.card_erase_add_one hq
        omega
      let M₁ := M.mergeTwoConsumers p q hp hq hpq
      rcases M.mergeTwoConsumers_spec p q hp hq hpq hwire with
        ⟨hn₁, he₁, ho₁, hws₁, hsem₁⟩
      have hd_lt : M₁.openLegs.card - M₁.openWireSet.card < d := by
        rw [← hd]
        dsimp only [M₁] at ho₁ hws₁ ⊢
        rw [hws₁]
        omega
      rcases ih _ hd_lt M₁ rfl with
        ⟨N', hinj', hcard', hws', hn', he', hsem'⟩
      dsimp only [M₁] at hn₁ he₁ ho₁ hws₁ hcard' hws' hn' he'
      refine ⟨N', hinj', hcard'.trans (by rw [hws₁]), hws'.trans hws₁,
        by omega, by omega, ?_⟩
      intro wVal openVal' hval'
      rcases hsem' wVal openVal' hval' with ⟨val₁, hval₁, hceq₁⟩
      rcases hsem₁ wVal val₁ hval₁ with ⟨val₀, hval₀, hceq₀⟩
      exact ⟨val₀, hval₀, hceq₁.trans hceq₀⟩

end OpenTrivalentNetwork

/-! ## Section C: Closed-Boundary `TrivalentTensorNetwork R` and Exact `FullBinaryCircuit` Compilation -/

/-- Genuine 2-endpoint-edge trivalent (`arity ≤ 3`) tensor network over `R` with `numFree`
primary Boolean boundary coordinates (`free_deg_le_one` on `Fin numFree`, `edge_deg_eq_two` on
internal contracted edges). -/
structure TrivalentTensorNetwork (R : Type*) [CommRing R] (numFree : ℕ) where
  nodes : Finset ℕ
  edges : Finset ℕ
  arity : ℕ → ℕ
  arity_le_three : ∀ v ∈ nodes, arity v ≤ 3
  leg : ℕ × ℕ → Fin numFree ⊕ ℕ
  tensor : ℕ → (ℕ → Bool) → R
  tensor_congr : ∀ v ∈ nodes, ∀ bA bB : ℕ → Bool,
    (∀ j < arity v, bA j = bB j) → tensor v bA = tensor v bB
  leg_valid :
    ∀ v ∈ nodes, ∀ j < arity v,
      match leg (v, j) with
      | Sum.inl _ => True
      | Sum.inr e => e ∈ edges
  free_deg_le_one :
    ∀ i : Fin numFree,
      ((nodes.biUnion fun v => (Finset.range (arity v)).image (v, ·)).filter
        fun pt => leg pt = Sum.inl i).card ≤ 1
  edge_deg_eq_two :
    ∀ e ∈ edges,
      ((nodes.biUnion fun v => (Finset.range (arity v)).image (v, ·)).filter
        fun pt => leg pt = Sum.inr e).card = 2

namespace TrivalentTensorNetwork

/-- Set of active `(node, legIndex)` pins of `TN`. -/
def pins {R : Type*} [CommRing R] {numFree : ℕ} (TN : TrivalentTensorNetwork R numFree) :
    Finset (ℕ × ℕ) :=
  TN.nodes.biUnion fun v => (Finset.range (TN.arity v)).image (v, ·)

lemma mem_pins_iff {R : Type*} [CommRing R] {numFree : ℕ}
    (TN : TrivalentTensorNetwork R numFree) {pt : ℕ × ℕ} :
    pt ∈ TN.pins ↔ pt.1 ∈ TN.nodes ∧ pt.2 < TN.arity pt.1 := by
  unfold pins
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨v, hv, j, hj, rfl⟩; exact ⟨hv, hj⟩
  · rintro ⟨hv, hj⟩; exact ⟨pt.1, hv, pt.2, hj, Prod.eta pt⟩

/-- Primary input coordinates in `Fin numFree` attached to an open leg of `TN`. -/
def activeFreeLegs {R : Type*} [CommRing R] {numFree : ℕ}
    (TN : TrivalentTensorNetwork R numFree) : Finset (Fin numFree) :=
  Finset.univ.filter fun i => 1 ≤ (TN.pins.filter fun pt => TN.leg pt = Sum.inl i).card

/-- Trivalent network edge size (`|edges| + |activeFreeLegs|`). -/
def networkSize {R : Type*} [CommRing R] {numFree : ℕ}
    (TN : TrivalentTensorNetwork R numFree) : ℕ :=
  TN.edges.card + TN.activeFreeLegs.card

/-- Total trivalent tensor volume (`|nodes| + |edges| + |activeFreeLegs|`). -/
def networkVolume {R : Type*} [CommRing R] {numFree : ℕ}
    (TN : TrivalentTensorNetwork R numFree) : ℕ :=
  TN.nodes.card + TN.edges.card + TN.activeFreeLegs.card

/-- Evaluates a pin target `Fin numFree ⊕ ℕ` under input `x` and internal edge assignment `y`. -/
def evalLeg {numFree : ℕ} {edges : Finset ℕ}
    (x : Fin numFree → Bool) (y : ↥edges → Bool) : Fin numFree ⊕ ℕ → Bool
  | Sum.inl i => x i
  | Sum.inr e => if he : e ∈ edges then y ⟨e, he⟩ else false

@[simp] lemma evalLeg_inl {numFree : ℕ} {edges : Finset ℕ}
    (x : Fin numFree → Bool) (y : ↥edges → Bool) (i : Fin numFree) :
    evalLeg x y (Sum.inl i) = x i := rfl

lemma evalLeg_inr {numFree : ℕ} {edges : Finset ℕ}
    (x : Fin numFree → Bool) (y : ↥edges → Bool) {e : ℕ} (he : e ∈ edges) :
    evalLeg x y (Sum.inr e) = y ⟨e, he⟩ := by
  dsimp only [evalLeg]
  simp [he]

/-- Full contraction of `TN` on primary Boolean input `x : Fin numFree → Bool`. -/
noncomputable def contract {R : Type*} [CommRing R] {numFree : ℕ}
    (TN : TrivalentTensorNetwork R numFree) (x : Fin numFree → Bool) : R :=
  ∑ y : ↥TN.edges → Bool,
    ∏ v ∈ TN.nodes, TN.tensor v (fun j => evalLeg x y (TN.leg (v, j)))

/-- Constant scalar (`0`-leg, `1`-node, `0`-edge) trivalent tensor network returning `c : R`. -/
def constNetwork (R : Type*) [CommRing R] (numFree : ℕ) (c : R) :
    TrivalentTensorNetwork R numFree where
  nodes := {0}
  edges := ∅
  arity := fun _ => 0
  arity_le_three := fun _ _ => by omega
  leg := fun _ => Sum.inr 0
  tensor := fun _ _ => c
  tensor_congr := fun _ _ _ _ _ => rfl
  leg_valid := fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim
  free_deg_le_one := fun _ => by simp
  edge_deg_eq_two := fun e he => (Finset.notMem_empty e he).elim

lemma constNetwork_spec (R : Type*) [CommRing R] (numFree : ℕ) (c : R) :
    let TN := constNetwork R numFree c
    TN.nodes.card = 1 ∧ TN.edges.card = 0 ∧ TN.activeFreeLegs = ∅ ∧
    ∀ x : Fin numFree → Bool, TN.contract x = c := by
  refine ⟨rfl, rfl, ?_, fun x => ?_⟩
  · ext i; simp [activeFreeLegs, pins, constNetwork]
  · unfold contract constNetwork; simp

/-- Direct single-input (`1`-node, `0`-edge, `1`-free-leg) trivalent tensor network for
`x i₀ + neg = 1`. -/
def singleInputNetwork (R : Type*) [CommRing R] {numFree : ℕ}
    (i₀ : Fin numFree) (neg : ZMod 2) : TrivalentTensorNetwork R numFree where
  nodes := {0}
  edges := ∅
  arity := fun _ => 1
  arity_le_three := fun _ _ => by omega
  leg := fun _ => Sum.inl i₀
  tensor := fun _ b => if boolToZMod (b 0) + neg = 1 then 1 else 0
  tensor_congr := fun _ _ bA bB h => by rw [h 0 (by omega)]
  leg_valid := fun _ _ _ _ => trivial
  free_deg_le_one := fun i => by
    have hpins :
        (({0} : Finset ℕ).biUnion fun v => (Finset.range 1).image (v, ·)) = {(0, 0)} := by
      decide
    rw [hpins]
    by_cases hi : i = i₀
    · subst hi; simp
    · have hemp :
          (({(0, 0)} : Finset (ℕ × ℕ)).filter
            fun _ => (Sum.inl i₀ : Fin numFree ⊕ ℕ) = Sum.inl i) = ∅ := by
        ext pt; simp [Ne.symm hi]
      rw [hemp, Finset.card_empty]; omega
  edge_deg_eq_two := fun e he => (Finset.notMem_empty e he).elim

lemma singleInputNetwork_spec (R : Type*) [CommRing R] {numFree : ℕ}
    (i₀ : Fin numFree) (neg : ZMod 2) :
    let TN := singleInputNetwork R i₀ neg
    TN.nodes.card = 1 ∧ TN.edges.card = 0 ∧ TN.activeFreeLegs = {i₀} ∧
    ∀ x : Fin numFree → Bool,
      TN.contract x = if boolToZMod (x i₀) + neg = 1 then 1 else 0 := by
  refine ⟨rfl, rfl, ?_, fun x => ?_⟩
  · have hpins :
        (({0} : Finset ℕ).biUnion fun v => (Finset.range 1).image (v, ·)) = {(0, 0)} := by
      decide
    ext i
    simp only [activeFreeLegs, pins, singleInputNetwork, hpins, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : i = i₀
    · subst hi; simp
    · have hemp :
          (({(0, 0)} : Finset (ℕ × ℕ)).filter
            fun _ => (Sum.inl i₀ : Fin numFree ⊕ ℕ) = Sum.inl i) = ∅ := by
        ext pt; simp [Ne.symm hi]
      rw [hemp, Finset.card_empty]
      simp [hi]
  · unfold contract singleInputNetwork
    dsimp only
    simp only [Finset.prod_singleton, evalLeg_inl]
    by_cases h : boolToZMod (x i₀) + neg = 1 <;> simp [h]

/-- Converts a deduplicated `OpenTrivalentNetwork R wCount` whose open wires all lie in `< numFree`
into a closed-boundary `TrivalentTensorNetwork R numFree` with identical `nodes` and `edges`. -/
def finalizeOpenNetwork {R : Type*} [CommRing R] {numFree wCount : ℕ}
    (_hbound : numFree ≤ wCount)
    (N : OpenTrivalentNetwork R wCount)
    (hin_only : ∀ o ∈ N.openLegs, (N.wireOf o).val < numFree)
    (hinj : Set.InjOn N.wireOf (N.openLegs : Set ℕ)) :
    TrivalentTensorNetwork R numFree where
  nodes := N.nodes
  edges := N.edges
  arity := N.arity
  arity_le_three := N.arity_le_three
  leg := fun pt =>
    match N.leg pt with
    | Sum.inl o =>
        if ho : o ∈ N.openLegs then
          Sum.inl ⟨(N.wireOf o).val, hin_only o ho⟩
        else Sum.inr 0
    | Sum.inr e => Sum.inr e
  tensor := N.tensor
  tensor_congr := N.tensor_congr
  leg_valid := fun v hv j hj => by
    have hval := N.leg_valid v hv j hj
    cases hleg : N.leg (v, j) with
    | inl o =>
        rw [hleg] at hval
        simp [hval]
    | inr e =>
        rw [hleg] at hval
        exact hval
  free_deg_le_one := fun i => by
    by_cases hex : ∃ o ∈ N.openLegs, (N.wireOf o).val = i.val
    · rcases hex with ⟨o0, ho0, hwo0⟩
      have hfilt_eq :
          (N.pins.filter fun pt =>
            (match N.leg pt with
              | Sum.inl o =>
                  if ho : o ∈ N.openLegs then Sum.inl (⟨(N.wireOf o).val, hin_only o ho⟩ : Fin numFree)
                  else Sum.inr 0
              | Sum.inr e => Sum.inr e) = Sum.inl i) =
          (N.pins.filter fun pt => N.leg pt = Sum.inl o0) := by
        ext pt
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpt, hcond⟩
          rcases N.mem_pins_iff.mp hpt with ⟨hv, hj⟩
          have hval := N.leg_valid pt.1 hv pt.2 hj
          cases hleg : N.leg pt with
          | inl o =>
              rw [hleg] at hval hcond
              simp only [hval, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hcond
              have hw_eq : N.wireOf o = N.wireOf o0 := Fin.ext (hcond.trans hwo0.symm)
              have ho_eq : o = o0 := hinj hval ho0 hw_eq
              exact ⟨hpt, by rw [ho_eq]⟩
          | inr e =>
              rw [hleg] at hcond; simp at hcond
        · rintro ⟨hpt, hleg⟩
          refine ⟨hpt, ?_⟩
          rw [hleg]
          simp only [ho0, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
          exact hwo0
      have hdeg : (N.pins.filter fun pt => N.leg pt = Sum.inl o0).card = 1 :=
        N.open_deg_eq_one o0 ho0
      change (N.pins.filter _).card ≤ 1
      rw [hfilt_eq, hdeg]
    · simp only [not_exists, not_and] at hex
      have hfilt_emp :
          (N.pins.filter fun pt =>
            (match N.leg pt with
              | Sum.inl o =>
                  if ho : o ∈ N.openLegs then Sum.inl (⟨(N.wireOf o).val, hin_only o ho⟩ : Fin numFree)
                  else Sum.inr 0
              | Sum.inr e => Sum.inr e) = Sum.inl i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro pt hpt
        rcases Finset.mem_filter.mp hpt with ⟨hpt_pin, hcond⟩
        rcases N.mem_pins_iff.mp hpt_pin with ⟨hv, hj⟩
        have hval := N.leg_valid pt.1 hv pt.2 hj
        cases hleg : N.leg pt with
        | inl o =>
            rw [hleg] at hval hcond
            simp only [hval, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hcond
            exact hex o hval hcond
        | inr e =>
            rw [hleg] at hcond; simp at hcond
      change (N.pins.filter _).card ≤ 1
      rw [hfilt_emp, Finset.card_empty]; omega
  edge_deg_eq_two := fun e he => by
    have hfilt_eq :
        (N.pins.filter fun pt =>
          (match N.leg pt with
            | Sum.inl o =>
                if ho : o ∈ N.openLegs then Sum.inl (⟨(N.wireOf o).val, hin_only o ho⟩ : Fin numFree)
                else Sum.inr 0
            | Sum.inr e' => Sum.inr e') = Sum.inr e) =
        (N.pins.filter fun pt => N.leg pt = Sum.inr e) := by
      ext pt
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpt, hcond⟩
        rcases N.mem_pins_iff.mp hpt with ⟨hv, hj⟩
        have hval := N.leg_valid pt.1 hv pt.2 hj
        cases hleg : N.leg pt with
        | inl o =>
            rw [hleg] at hval hcond
            simp [hval] at hcond
        | inr e' =>
            rw [hleg] at hcond
            simp only [Sum.inr.injEq] at hcond
            exact ⟨hpt, by rw [hcond]⟩
      · rintro ⟨hpt, hleg⟩
        exact ⟨hpt, by rw [hleg]⟩
    change (N.pins.filter _).card = 2
    rw [hfilt_eq]
    exact N.edge_deg_eq_two e he

lemma finalizeOpenNetwork_spec {R : Type*} [CommRing R] {numFree wCount : ℕ}
    (hbound : numFree ≤ wCount)
    (N : OpenTrivalentNetwork R wCount)
    (hin_only : ∀ o ∈ N.openLegs, (N.wireOf o).val < numFree)
    (hinj : Set.InjOn N.wireOf (N.openLegs : Set ℕ)) :
    let TN := finalizeOpenNetwork hbound N hin_only hinj
    TN.nodes.card = N.nodes.card ∧
    TN.edges.card = N.edges.card ∧
    TN.activeFreeLegs =
      (Finset.univ.filter fun i : Fin numFree => (⟨i.val, by omega⟩ : Fin wCount) ∈ N.openWireSet) ∧
    (∀ x : Fin numFree → Bool,
      TN.contract x =
        N.contract (fun o => if ho : o ∈ N.openLegs then x ⟨(N.wireOf o).val, hin_only o ho⟩ else false)) := by
  intro TN
  refine ⟨rfl, rfl, ?_, fun x => ?_⟩
  · ext i
    simp only [activeFreeLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      OpenTrivalentNetwork.openWireSet, Finset.mem_image]
    constructor
    · intro hpos
      rcases Finset.card_pos.mp hpos with ⟨pt, hpt_f⟩
      rcases Finset.mem_filter.mp hpt_f with ⟨hpt_pin, hcond⟩
      rcases (TN.mem_pins_iff.mp hpt_pin) with ⟨hv, hj⟩
      have hval := N.leg_valid pt.1 hv pt.2 hj
      dsimp only [TN, finalizeOpenNetwork] at hcond
      cases hleg : N.leg pt with
      | inl o =>
          rw [hleg] at hval hcond
          simp only [hval, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hcond
          exact ⟨o, hval, Fin.ext hcond⟩
      | inr e =>
          rw [hleg] at hcond; simp at hcond
    · rintro ⟨o0, ho0, hwo0⟩
      have hdeg0 : (N.pins.filter fun pt => N.leg pt = Sum.inl o0).card = 1 :=
        N.open_deg_eq_one o0 ho0
      rcases Finset.card_pos.mp (by rw [hdeg0]; omega) with ⟨pt, hpt_f⟩
      rcases Finset.mem_filter.mp hpt_f with ⟨hpt_pin, hleg0⟩
      refine Finset.card_pos.mpr ⟨pt, Finset.mem_filter.mpr ⟨hpt_pin, ?_⟩⟩
      dsimp only [TN, finalizeOpenNetwork]
      rw [hleg0]
      have hval_eq : (N.wireOf o0).val = i.val := congrArg Fin.val hwo0
      simp only [ho0, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
      exact hval_eq
  · unfold contract OpenTrivalentNetwork.contract
    refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun v hv => ?_
    apply N.tensor_congr v hv
    intro j hj
    have hval := N.leg_valid v hv j hj
    dsimp only [TN, finalizeOpenNetwork]
    cases hleg : N.leg (v, j) with
    | inl o =>
        rw [hleg] at hval
        simp [hval, evalLeg, OpenTrivalentNetwork.evalTarget]
    | inr e =>
        simp [evalLeg, OpenTrivalentNetwork.evalTarget]

end TrivalentTensorNetwork

/-! ## Section D: Top-Down Exact Circuit-to-Trivalent Compilation and `1/6` / `1/5` Lower Bounds -/

/-- Top-down inductive compilation from gate threshold `t ≤ C.numGates` down to primary inputs. -/
lemma compileTopDownOpen_exists (R : Type*) [CommRing R] {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates)
      (acc : Finset (Fin (n + C.numGates)))
      (N : OpenTrivalentNetwork R (n + C.numGates)),
      N.openWireSet = acc.filter (fun w => w.val < n + t) →
      ∃ N_end : OpenTrivalentNetwork R (n + C.numGates),
        N_end.openWireSet = (C.reachableFromTop t ht acc).filter (fun w => w.val < n) ∧
        N_end.nodes.card + N_end.openLegs.card =
          N.nodes.card + N.openLegs.card +
            2 * ((C.reachableFromTop t ht acc).filter
              fun w => n ≤ w.val ∧ w.val < n + t).card ∧
        N_end.edges.card + 2 * N_end.openLegs.card =
          N.edges.card + 2 * N.openLegs.card +
            3 * ((C.reachableFromTop t ht acc).filter
              fun w => n ≤ w.val ∧ w.val < n + t).card ∧
        (∀ (x : Fin n → ZMod 2) (openVal' : ℕ → Bool),
          (∀ o ∈ N_end.openLegs, openVal' o = zmodToBool (C.wireEval x (N_end.wireOf o))) →
          ∃ openVal : ℕ → Bool,
            (∀ o ∈ N.openLegs, openVal o = zmodToBool (C.wireEval x (N.wireOf o))) ∧
            N_end.contract openVal' = N.contract openVal)
  | 0, ht, acc, N, hws => by
      have hemp :
          ((C.reachableFromTop 0 ht acc).filter fun w => n ≤ w.val ∧ w.val < n + 0) = ∅ := by
        ext w; simp
      refine ⟨N, ?_, ?_, ?_, fun _ openVal' h => ⟨openVal', h, rfl⟩⟩
      · simpa [FullBinaryCircuit.reachableFromTop] using hws
      · rw [hemp, Finset.card_empty, mul_zero, add_zero]
      · rw [hemp, Finset.card_empty, mul_zero, add_zero]
  | k + 1, hk, acc, N, hws => by
      let gWire : Fin (n + C.numGates) := ⟨n + k, by omega⟩
      let g := C.gates ⟨k, hk⟩
      let wL : Fin (n + C.numGates) := ⟨g.left.val, by omega⟩
      let wR : Fin (n + C.numGates) := ⟨g.right.val, by omega⟩
      let hk' : k ≤ C.numGates := Nat.le_of_succ_le hk
      have hwL_lt : wL.val < n + k := g.left.isLt
      have hwR_lt : wR.val < n + k := g.right.isLt
      by_cases hg_in : gWire ∈ acc
      · have hreach_eq :
            C.reachableFromTop (k + 1) hk acc =
              C.reachableFromTop k hk' (acc ∪ {wL, wR}) := by
          simp [FullBinaryCircuit.reachableFromTop, gWire, hg_in, g, wL, wR]
        have hg_open : gWire ∈ N.openWireSet := by
          rw [hws]
          exact Finset.mem_filter.mpr ⟨hg_in, by dsimp [gWire]; omega⟩
        rcases N.dedupTargetWire_exists hg_open with
          ⟨N₁, p, hp, hwp, huniq, hn₁, he₁, hws₁, hsem₁⟩
        let N₂ := N₁.attachGateToConsumer p hp g.op wL wR
        rcases N₁.attachGateToConsumer_spec p hp (fun o ho h => huniq o ho (h.trans hwp))
            g.op wL wR with
          ⟨hn₂, he₂, ho₂, hws₂, hsem₂⟩
        have hws₂_eq : N₂.openWireSet = (acc ∪ {wL, wR}).filter (fun w => w.val < n + k) := by
          rw [hws₂, hwp, hws₁, hws]
          ext w
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro (⟨hw_ne, hw_acc, hw_lt⟩ | rfl | rfl)
            · refine ⟨Or.inl hw_acc, ?_⟩
              have hval_ne : w.val ≠ n + k := fun h => hw_ne (Fin.ext h)
              omega
            · exact ⟨Or.inr (Or.inl rfl), hwL_lt⟩
            · exact ⟨Or.inr (Or.inr rfl), hwR_lt⟩
          · rintro ⟨hw_acc | rfl | rfl, hw_lt⟩
            · have hw_ne : w ≠ gWire := fun h => by rw [h] at hw_lt; dsimp [gWire] at hw_lt; omega
              exact Or.inl ⟨hw_ne, hw_acc, by omega⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        have hrem_split :
            ((C.reachableFromTop (k + 1) hk acc).filter
              fun w => n ≤ w.val ∧ w.val < n + (k + 1)) =
            insert gWire
              ((C.reachableFromTop k hk' (acc ∪ {wL, wR})).filter
                fun w => n ≤ w.val ∧ w.val < n + k) := by
          rw [hreach_eq]
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hw_r, hge, hlt⟩
            by_cases hwk : w.val = n + k
            · exact Or.inl (Fin.ext hwk)
            · exact Or.inr ⟨hw_r, hge, by omega⟩
          · rintro (rfl | ⟨hw_r, hge, hlt⟩)
            · refine ⟨?_, by dsimp [gWire]; omega, by dsimp [gWire]; omega⟩
              exact C.subset_reachableFromTop k hk' (acc ∪ {wL, wR})
                (Finset.mem_union_left _ hg_in)
            · exact ⟨hw_r, hge, by omega⟩
        have hg_not_rem :
            gWire ∉ (C.reachableFromTop k hk' (acc ∪ {wL, wR})).filter
              fun w => n ≤ w.val ∧ w.val < n + k := by
          simp [gWire]
        have hrem_card :
            ((C.reachableFromTop (k + 1) hk acc).filter
              fun w => n ≤ w.val ∧ w.val < n + (k + 1)).card =
            ((C.reachableFromTop k hk' (acc ∪ {wL, wR})).filter
              fun w => n ≤ w.val ∧ w.val < n + k).card + 1 := by
          rw [hrem_split, Finset.card_insert_of_notMem hg_not_rem]
        rcases compileTopDownOpen_exists R C k hk' (acc ∪ {wL, wR}) N₂ hws₂_eq with
          ⟨N_end, hws_end, hn_end, he_end, hsem_end⟩
        dsimp only [N₂] at hn₂ he₂ ho₂ hn_end he_end
        refine ⟨N_end, ?_, ?_, ?_, ?_⟩
        · rw [hreach_eq]; exact hws_end
        · rw [hrem_card]; omega
        · rw [hrem_card]; omega
        · intro x openVal' hval'
          rcases hsem_end x openVal' hval' with ⟨val₂, hval₂, hceq₂⟩
          have hgate_eval :
              boolToZMod (zmodToBool (C.wireEval x (N₁.wireOf p))) =
                g.op (boolToZMod (zmodToBool (C.wireEval x wL)))
                     (boolToZMod (zmodToBool (C.wireEval x wR))) := by
            rw [hwp, boolToZMod_zmodToBool, boolToZMod_zmodToBool, boolToZMod_zmodToBool]
            exact C.wireEval_gate x ⟨k, hk⟩
          rcases hsem₂ (fun w => zmodToBool (C.wireEval x w)) val₂ hgate_eval hval₂ with
            ⟨val₁, hval₁, hceq₁⟩
          rcases hsem₁ (fun w => zmodToBool (C.wireEval x w)) val₁ hval₁ with
            ⟨val₀, hval₀, hceq₀⟩
          exact ⟨val₀, hval₀, hceq₂.trans (hceq₁.trans hceq₀)⟩
      · have hreach_eq :
            C.reachableFromTop (k + 1) hk acc = C.reachableFromTop k hk' acc := by
          simp [FullBinaryCircuit.reachableFromTop, gWire, hg_in]
        have hws_k : N.openWireSet = acc.filter (fun w => w.val < n + k) := by
          rw [hws]
          ext w
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hw_acc, hw_lt⟩
            have hne : w.val ≠ n + k := fun h => hg_in ((Fin.ext h : w = gWire) ▸ hw_acc)
            exact ⟨hw_acc, by omega⟩
          · rintro ⟨hw_acc, hw_lt⟩
            exact ⟨hw_acc, by omega⟩
        have hg_not_reach : gWire ∉ C.reachableFromTop k hk' acc := by
          intro hmem
          rcases (C.reachableFromTop_spec k hk' acc).2 gWire hmem with h_acc | ⟨j, hj_lt, _, hj_par⟩
          · exact hg_in h_acc
          · have hl_lt := (C.gates j).left.isLt
            have hr_lt := (C.gates j).right.isLt
            dsimp [gWire] at hj_par
            omega
        have hrem_eq :
            ((C.reachableFromTop (k + 1) hk acc).filter
              fun w => n ≤ w.val ∧ w.val < n + (k + 1)) =
            ((C.reachableFromTop k hk' acc).filter
              fun w => n ≤ w.val ∧ w.val < n + k) := by
          rw [hreach_eq]
          ext w
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hw_r, hge, hlt⟩
            have hne : w.val ≠ n + k := fun h => hg_not_reach ((Fin.ext h : w = gWire) ▸ hw_r)
            exact ⟨hw_r, hge, by omega⟩
          · rintro ⟨hw_r, hge, hlt⟩
            exact ⟨hw_r, hge, by omega⟩
        rcases compileTopDownOpen_exists R C k hk' acc N hws_k with
          ⟨N_end, hws_end, hn_end, he_end, hsem_end⟩
        refine ⟨N_end, ?_, ?_, ?_, hsem_end⟩
        · rw [hreach_eq]; exact hws_end
        · rw [hrem_eq]; exact hn_end
        · rw [hrem_eq]; exact he_end

lemma reachableFromTop_skip_above {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) {kOut : ℕ} (hk : kOut + 1 ≤ t)
      (acc : Finset (Fin (n + C.numGates))),
      (∀ w ∈ acc, w.val ≤ n + kOut) →
      C.reachableFromTop t ht acc =
        C.reachableFromTop (kOut + 1) (le_trans hk ht) acc
  | 0, _, _, hk, _, _ => (Nat.not_succ_le_zero _ hk).elim
  | m + 1, hm, kOut, hk, acc, hbound => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hkm : kOut = m := by omega
        subst hkm; rfl
      · have hk_m : kOut + 1 ≤ m := by omega
        have hnot_in : (⟨n + m, by omega⟩ : Fin (n + C.numGates)) ∉ acc := by
          intro hmem
          have hb := hbound _ hmem
          dsimp at hb
          omega
        have hstep : C.reachableFromTop (m + 1) hm acc =
            C.reachableFromTop m (Nat.le_of_succ_le hm) acc := by
          simp [FullBinaryCircuit.reachableFromTop, hnot_in]
        rw [hstep]
        exact reachableFromTop_skip_above C m (Nat.le_of_succ_le hm) hk_m acc hbound

/-- **Exact Gate-Output Trivalent Tensor-Network Compilation Theorem**:
Every gate-output `C : FullBinaryCircuit n` (`C.output = OutputPin.wireLit wOut outNeg` with
`n ≤ wOut.val`) compiles over any commutative ring `R` into a genuine 2-endpoint-edge trivalent
tensor network `TN : TrivalentTensorNetwork R n` with **exact** active-gate and active-input
identities:
- `TN.nodes.card + C.activeInputs.card = 2 * C.activeGates.card + 1`,
- `TN.edges.card + 2 * C.activeInputs.card = 3 * C.activeGates.card + 1`,
- `TN.networkVolume + 2 * C.activeInputs.card = 5 * C.activeGates.card + 2`,
- `TN.activeFreeLegs = C.activeInputs`, and
- `∀ x : Fin n → Bool, TN.contract x = if C.eval (boolVecToZMod x) = 1 then 1 else 0`. -/
theorem compileGateOutputCircuit_exact (R : Type*) [CommRing R] {n : ℕ}
    (C : FullBinaryCircuit n) {wOut : Fin (n + C.numGates)} {outNeg : ZMod 2}
    (hout : C.output = OutputPin.wireLit wOut outNeg) (hgate_out : n ≤ wOut.val) :
    ∃ TN : TrivalentTensorNetwork R n,
      TN.activeFreeLegs = C.activeInputs ∧
      TN.nodes.card + C.activeInputs.card = 2 * C.activeGates.card + 1 ∧
      TN.edges.card + 2 * C.activeInputs.card = 3 * C.activeGates.card + 1 ∧
      TN.networkVolume + 2 * C.activeInputs.card = 5 * C.activeGates.card + 2 ∧
      ∀ x : Fin n → Bool,
        TN.contract x = if C.eval (boolVecToZMod x) = 1 then (1 : R) else 0 := by
  let kOut := wOut.val - n
  have hkOut_lt : kOut < C.numGates := by dsimp [kOut]; omega
  have hkOut_le : kOut ≤ C.numGates := le_of_lt hkOut_lt
  have hwOut_eq : wOut = ⟨n + kOut, by omega⟩ := Fin.ext (by dsimp [kOut]; omega)
  let gOut := C.gates ⟨kOut, hkOut_lt⟩
  let wL : Fin (n + C.numGates) := ⟨gOut.left.val, by omega⟩
  let wR : Fin (n + C.numGates) := ⟨gOut.right.val, by omega⟩
  have hwL_lt : wL.val < n + kOut := gOut.left.isLt
  have hwR_lt : wR.val < n + kOut := gOut.right.isLt
  let N₀ := OpenTrivalentNetwork.sinkGateNetwork R gOut.op outNeg wL wR
  rcases OpenTrivalentNetwork.sinkGateNetwork_counts R gOut.op outNeg wL wR with
    ⟨hn₀, he₀, ho₀, hws₀⟩
  let acc₀ : Finset (Fin (n + C.numGates)) := ({wOut} : Finset _) ∪ {wL, wR}
  have hact_eq : C.activeWires = C.reachableFromTop kOut hkOut_le acc₀ := by
    unfold FullBinaryCircuit.activeWires FullBinaryCircuit.outputSeedWires
    rw [hout]
    dsimp only
    rw [reachableFromTop_skip_above C C.numGates le_rfl hkOut_lt {wOut}
      (fun w hw => by rw [Finset.mem_singleton.mp hw]; omega)]
    have hmem_self : (⟨n + kOut, by omega⟩ : Fin (n + C.numGates)) ∈ ({wOut} : Finset _) :=
      Finset.mem_singleton.mpr hwOut_eq.symm
    simp [FullBinaryCircuit.reachableFromTop, hmem_self, gOut, wL, wR, acc₀]
  have hws₀_acc : N₀.openWireSet = acc₀.filter (fun w => w.val < n + kOut) := by
    rw [hws₀]
    ext w
    simp only [acc₀, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hwL_lt⟩
      · exact ⟨Or.inr (Or.inr rfl), hwR_lt⟩
    · rintro ⟨rfl | rfl | rfl, hlt⟩
      · exfalso; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
  rcases compileTopDownOpen_exists R C kOut hkOut_le acc₀ N₀ hws₀_acc with
    ⟨N₁, hws₁, hn₁, he₁, hsem₁⟩
  rw [← hact_eq] at hws₁ hn₁ he₁
  rcases N₁.dedupAllOpenWires_exists with
    ⟨N₂, hinj₂, ho₂, hws₂, hn₂, he₂, hsem₂⟩
  have hin_only₂ : ∀ o ∈ N₂.openLegs, (N₂.wireOf o).val < n := by
    intro o ho
    have hw_mem : N₂.wireOf o ∈ N₂.openWireSet := Finset.mem_image_of_mem _ ho
    rw [hws₂, hws₁] at hw_mem
    exact (Finset.mem_filter.mp hw_mem).2
  let TN := TrivalentTensorNetwork.finalizeOpenNetwork (Nat.le_add_right n C.numGates)
    N₂ hin_only₂ hinj₂
  rcases TrivalentTensorNetwork.finalizeOpenNetwork_spec (Nat.le_add_right n C.numGates)
    N₂ hin_only₂ hinj₂ with ⟨hnTN, heTN, hactTN, hsemTN⟩
  have hact_legs : TN.activeFreeLegs = C.activeInputs := by
    rw [hactTN, hws₂, hws₁]
    ext i
    simp [FullBinaryCircuit.activeInputs]
  have hws₁_card : N₁.openWireSet.card = C.activeInputs.card := by
    rw [hws₁]
    let fIn : Fin n → Fin (n + C.numGates) := fun i => ⟨i.val, by omega⟩
    have hinj_emb : Function.Injective fIn :=
      fun a b h => Fin.ext (by simpa [fIn] using congrArg Fin.val h)
    have himg : C.activeInputs.image fIn = C.activeWires.filter (fun w => w.val < n) := by
      ext w
      simp only [Finset.mem_image, FullBinaryCircuit.activeInputs, Finset.mem_filter,
        Finset.mem_univ, true_and, fIn]
      constructor
      · rintro ⟨i, hi_act, rfl⟩
        exact ⟨hi_act, i.isLt⟩
      · rintro ⟨hw_act, hw_lt⟩
        exact ⟨⟨w.val, hw_lt⟩, hw_act, Fin.ext rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj_emb]
  have hact_upper : ∀ w ∈ C.activeWires, w.val ≤ n + kOut := by
    intro w hw
    rw [hact_eq] at hw
    rcases (C.reachableFromTop_spec kOut hkOut_le acc₀).2 w hw with h_in_acc | ⟨j, hj_lt, _, hj_par⟩
    · simp only [acc₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h_in_acc
      rcases h_in_acc with rfl | rfl | rfl <;> omega
    · have hl := (C.gates j).left.isLt
      have hr := (C.gates j).right.isLt
      omega
  have hwOut_act : wOut ∈ C.activeWires := by
    rw [hact_eq]
    exact C.subset_reachableFromTop kOut hkOut_le acc₀
      (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hrem_gates_card :
      (C.activeWires.filter fun w => n ≤ w.val ∧ w.val < n + kOut).card + 1 =
        C.activeGates.card := by
    let fGate : Fin C.numGates → Fin (n + C.numGates) := fun idx => ⟨n + idx.val, by omega⟩
    have hinj_gEmb : Function.Injective fGate :=
      fun a b h => Fin.ext (by have hv : n + a.val = n + b.val := congrArg Fin.val h; omega)
    have himg_gates :
        C.activeGates.image fGate = C.activeWires.filter (fun w => n ≤ w.val) := by
      ext w
      simp only [Finset.mem_image, FullBinaryCircuit.activeGates, Finset.mem_filter,
        Finset.mem_univ, true_and, fGate]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        exact ⟨hidx, by dsimp; omega⟩
      · rintro ⟨hw_act, hge⟩
        have hup := hact_upper w hw_act
        exact ⟨⟨w.val - n, by omega⟩, by
          have heq : (⟨n + (w.val - n), by omega⟩ : Fin (n + C.numGates)) = w :=
            Fin.ext (by dsimp; omega)
          simpa [heq] using hw_act,
          Fin.ext (by dsimp; omega)⟩
    have hwOut_mem_ge : wOut ∈ C.activeWires.filter (fun w => n ≤ w.val) :=
      Finset.mem_filter.mpr ⟨hwOut_act, hgate_out⟩
    have her_eq :
        (C.activeWires.filter fun w => n ≤ w.val).erase wOut =
          C.activeWires.filter (fun w => n ≤ w.val ∧ w.val < n + kOut) := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hw_act, hge⟩
        have hup := hact_upper w hw_act
        have hval_ne : w.val ≠ n + kOut := fun h => hne (Fin.ext (by dsimp [kOut] at h ⊢; omega))
        exact ⟨hw_act, hge, by omega⟩
      · rintro ⟨hw_act, hge, hlt⟩
        have hne : w ≠ wOut := fun h => by rw [h] at hlt; omega
        exact ⟨hne, hw_act, hge⟩
    have hcard_ge : (C.activeWires.filter fun w => n ≤ w.val).card = C.activeGates.card := by
      rw [← himg_gates, Finset.card_image_of_injective _ hinj_gEmb]
    have her_card := Finset.card_erase_add_one hwOut_mem_ge
    rw [her_eq] at her_card
    omega
  dsimp only [N₀, TN] at hn₀ he₀ ho₀ hn₁ he₁ hnTN heTN hact_legs hsemTN ⊢
  have hn_id : TN.nodes.card + C.activeInputs.card = 2 * C.activeGates.card + 1 := by
    rw [hnTN]
    omega
  have he_id : TN.edges.card + 2 * C.activeInputs.card = 3 * C.activeGates.card + 1 := by
    rw [heTN]
    omega
  have hvol_id : TN.networkVolume + 2 * C.activeInputs.card = 5 * C.activeGates.card + 2 := by
    unfold TrivalentTensorNetwork.networkVolume
    rw [hact_legs]
    omega
  refine ⟨TN, hact_legs, hn_id, he_id, hvol_id, fun x => ?_⟩
  rw [hsemTN x]
  have hval₂ :
      ∀ o ∈ N₂.openLegs,
        (if ho : o ∈ N₂.openLegs then x ⟨(N₂.wireOf o).val, hin_only₂ o ho⟩ else false) =
          zmodToBool (C.wireEval (boolVecToZMod x) (N₂.wireOf o)) := by
    intro o ho
    simp only [ho, ↓reduceDIte]
    have hw_eq : N₂.wireOf o = ⟨(N₂.wireOf o).val, by omega⟩ := Fin.ext rfl
    have hev := C.wireEval_input (boolVecToZMod x) ⟨(N₂.wireOf o).val, hin_only₂ o ho⟩
    rw [← hw_eq] at hev
    rw [hev]
    simp [boolVecToZMod]
  rcases hsem₂ (fun w => zmodToBool (C.wireEval (boolVecToZMod x) w)) _ hval₂ with
    ⟨val₁, hval₁, hceq₁⟩
  rcases hsem₁ (boolVecToZMod x) val₁ hval₁ with
    ⟨val₀, hval₀, hceq₀⟩
  rw [hceq₁, hceq₀, OpenTrivalentNetwork.sinkGateNetwork_contract]
  have h0 : boolToZMod (val₀ 0) = C.wireEval (boolVecToZMod x) wL := by
    have hm0 : (0 : ℕ) ∈ (OpenTrivalentNetwork.sinkGateNetwork R gOut.op outNeg wL wR).openLegs :=
      by simp [OpenTrivalentNetwork.sinkGateNetwork]
    rw [hval₀ 0 hm0, boolToZMod_zmodToBool]
    rfl
  have h1 : boolToZMod (val₀ 1) = C.wireEval (boolVecToZMod x) wR := by
    have hm1 : (1 : ℕ) ∈ (OpenTrivalentNetwork.sinkGateNetwork R gOut.op outNeg wL wR).openLegs :=
      by simp [OpenTrivalentNetwork.sinkGateNetwork]
    rw [hval₀ 1 hm1, boolToZMod_zmodToBool]
    rfl
  rw [h0, h1]
  have hout_eval : C.eval (boolVecToZMod x) = gOut.op (C.wireEval (boolVecToZMod x) wL)
      (C.wireEval (boolVecToZMod x) wR) + outNeg := by
    unfold FullBinaryCircuit.eval
    rw [hout, hwOut_eq]
    dsimp only
    rw [C.wireEval_gate (boolVecToZMod x) ⟨kOut, hkOut_lt⟩]
  rw [← hout_eval]

/-- **Universal `FullBinaryCircuit` Trivalent Compilation Theorem** (covering constant outputs,
direct input passthroughs, and gate outputs uniformly over any `CommRing R`). -/
theorem compileFullBinaryCircuit_exists (R : Type*) [CommRing R] {n : ℕ}
    (C : FullBinaryCircuit n) :
    ∃ TN : TrivalentTensorNetwork R n,
      TN.nodes.card + C.activeInputs.card ≤ 2 * C.numGates + 2 ∧
      (2 ≤ C.activeInputs.card →
        TN.nodes.card + C.activeInputs.card ≤ 2 * C.numGates + 1 ∧
        TN.edges.card + 2 * C.activeInputs.card ≤ 3 * C.numGates + 1 ∧
        TN.networkVolume + 2 * C.activeInputs.card ≤ 5 * C.numGates + 2) ∧
      ∀ x : Fin n → Bool,
        TN.contract x = if C.eval (boolVecToZMod x) = 1 then (1 : R) else 0 := by
  have hgates_le : C.activeGates.card ≤ C.numGates := by
    simpa using Finset.card_le_univ C.activeGates
  cases hout : C.output with
  | constBit b =>
      let c : R := if b = 1 then 1 else 0
      let TN := TrivalentTensorNetwork.constNetwork R n c
      rcases TrivalentTensorNetwork.constNetwork_spec R n c with ⟨hn, _, _, hsem⟩
      have hact_emp : C.activeInputs = ∅ := by
        ext i
        simp only [FullBinaryCircuit.activeInputs, FullBinaryCircuit.activeWires,
          FullBinaryCircuit.outputSeedWires, hout, Finset.mem_filter, Finset.mem_univ, true_and]
        have hzero : ∀ (t : ℕ) (ht : t ≤ C.numGates),
            C.reachableFromTop t ht ∅ = ∅ := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ k ih =>
              intro hk
              simp [FullBinaryCircuit.reachableFromTop, ih (Nat.le_of_succ_le hk)]
        rw [hzero C.numGates le_rfl]
        exact ⟨fun h => (Finset.notMem_empty _ h).elim, fun h => (Finset.notMem_empty _ h).elim⟩
      refine ⟨TN, by rw [hn, hact_emp, Finset.card_empty]; omega,
        fun h2 => by rw [hact_emp, Finset.card_empty] at h2; omega, fun x => ?_⟩
      rw [hsem x]
      simp [FullBinaryCircuit.eval, hout, c]
  | wireLit wOut outNeg =>
      by_cases hlt : wOut.val < n
      · let i₀ : Fin n := ⟨wOut.val, hlt⟩
        let TN := TrivalentTensorNetwork.singleInputNetwork R i₀ outNeg
        rcases TrivalentTensorNetwork.singleInputNetwork_spec R i₀ outNeg with
          ⟨hn, _, _, hsem⟩
        have hact_sub : C.activeInputs ⊆ {i₀} := by
          intro i hi
          simp only [FullBinaryCircuit.activeInputs, Finset.mem_filter, Finset.mem_univ,
            true_and] at hi
          unfold FullBinaryCircuit.activeWires FullBinaryCircuit.outputSeedWires at hi
          rw [hout] at hi
          dsimp only at hi
          have hstay : ∀ (t : ℕ) (ht : t ≤ C.numGates),
              C.reachableFromTop t ht {wOut} = {wOut} := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ k ih =>
                intro hk
                have hne : (⟨n + k, by omega⟩ : Fin (n + C.numGates)) ≠ wOut :=
                  fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
                simp [FullBinaryCircuit.reachableFromTop, hne, ih (Nat.le_of_succ_le hk)]
          rw [hstay C.numGates le_rfl, Finset.mem_singleton] at hi
          exact Finset.mem_singleton.mpr (Fin.ext (by simpa [i₀] using congrArg Fin.val hi))
        have hact_le1 : C.activeInputs.card ≤ 1 :=
          le_trans (Finset.card_le_card hact_sub) (by simp)
        refine ⟨TN, by rw [hn]; omega, fun h2 => by omega, fun x => ?_⟩
        rw [hsem x]
        have hw_eq : wOut = ⟨i₀.val, by omega⟩ := Fin.ext rfl
        have hev : C.eval (boolVecToZMod x) = boolToZMod (x i₀) + outNeg := by
          unfold FullBinaryCircuit.eval
          rw [hout, hw_eq]
          dsimp only
          rw [C.wireEval_input (boolVecToZMod x) i₀]
          rfl
        rw [hev]
      · have hge : n ≤ wOut.val := by omega
        rcases compileGateOutputCircuit_exact R C hout hge with
          ⟨TN, _, hn_id, he_id, hvol_id, hsem⟩
        exact ⟨TN, by omega, fun _ => ⟨by omega, by omega, by omega⟩, hsem⟩

/-- **Penalty-Free `1/6` Leading-Constant Trivalent Rank Lower-Bound Transfer**:
Whenever every trivalent tensor network `TN` over `R` computing `f` on `n` active primary inputs
satisfies the OpenAI / Robin trivalent vertex lower bound `n * B < 3 * TN.nodes.card + 3 * n`
(`2 ≤ n`), every unrestricted `C : FullBinaryCircuit n` over `B₂` computing `f` with all `n`
inputs active satisfies `n * B < 6 * C.numGates + 3` (doubling Robin's `1/12` leading constant
and canceling the `- 9 n` linear penalty identically). -/
theorem six_mul_gates_add_three_gt_of_trivalent_rank_bound
    (R : Type*) [CommRing R] {n B : ℕ} (hn : 2 ≤ n)
    (C : FullBinaryCircuit n)
    (hact : C.activeInputs.card = n)
    (htriv : ∀ TN : TrivalentTensorNetwork R n,
      (∀ x : Fin n → Bool,
        TN.contract x = if C.eval (boolVecToZMod x) = 1 then (1 : R) else 0) →
      n * B < 3 * TN.nodes.card + 3 * n) :
    n * B < 6 * C.numGates + 3 := by
  rcases compileFullBinaryCircuit_exists R C with ⟨TN, _, htwo, hsem⟩
  rcases htwo (by omega) with ⟨hnodes, _, _⟩
  have hbound := htriv TN hsem
  omega

/-- **Penalty-Free `1/5` Leading-Constant Tensor-Volume Lower-Bound Transfer**:
Whenever every trivalent tensor network `TN` over `R` computing `f` on `n` active primary inputs
satisfies `n * V_bound < TN.networkVolume + 2 * n` (`2 ≤ n`), every `C : FullBinaryCircuit n`
computing `f` with all `n` inputs active satisfies `n * V_bound < 5 * C.numGates + 2`. -/
theorem five_mul_gates_add_two_gt_of_volume_bound
    (R : Type*) [CommRing R] {n V_bound : ℕ} (hn : 2 ≤ n)
    (C : FullBinaryCircuit n)
    (hact : C.activeInputs.card = n)
    (hvol : ∀ TN : TrivalentTensorNetwork R n,
      (∀ x : Fin n → Bool,
        TN.contract x = if C.eval (boolVecToZMod x) = 1 then (1 : R) else 0) →
      n * V_bound < TN.networkVolume + 2 * n) :
    n * V_bound < 5 * C.numGates + 2 := by
  rcases compileFullBinaryCircuit_exists R C with ⟨TN, _, htwo, hsem⟩
  rcases htwo (by omega) with ⟨_, _, hvol_le⟩
  have hbound := hvol TN hsem
  omega

/-! ## Section E: `#P` / `Mod_p P` / `UP` Witness-Counting Trivalent Compilation -/

namespace TrivalentTensorNetwork

/-- Appends a single trailing bit `b` to `x : Fin m → Bool`. -/
def snocBool {m : ℕ} (x : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else b

/-- Used-leg branch of `sumOutLastFreeLeg`: attaches a unary `[1, 1]` node along a fresh internal
edge to the unique pin on `Fin.last m`. -/
noncomputable def sumOutLastFreeLegUsed {R : Type*} [CommRing R] {m : ℕ}
    (TN : TrivalentTensorNetwork R (m + 1))
    (hused : (TN.pins.filter fun pt =>
      TN.leg pt = Sum.inl ⟨m, Nat.lt_succ_self m⟩).Nonempty) :
    TrivalentTensorNetwork R m :=
  let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let lastPins := TN.pins.filter fun pt => TN.leg pt = Sum.inl iLast
  let vNew := freshNat TN.nodes
  let eNew := freshNat TN.edges
  { nodes := insert vNew TN.nodes
    edges := insert eNew TN.edges
    arity := fun v => if v = vNew then 1 else TN.arity v
    arity_le_three := fun v hv => by
      by_cases h : v = vNew
      · simp [h]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (h rfl).elim
        · simp [h, TN.arity_le_three v hvN]
    leg := fun pt =>
      if pt.1 = vNew then Sum.inr eNew
      else
        match TN.leg pt with
        | Sum.inl i =>
            if hi : i.val < m then Sum.inl ⟨i.val, hi⟩ else Sum.inr eNew
        | Sum.inr e => Sum.inr e
    tensor := fun v b => if v = vNew then 1 else TN.tensor v b
    tensor_congr := fun v hv bA bB h => by
      by_cases hv_eq : v = vNew
      · simp [hv_eq]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte]
          exact TN.tensor_congr v hvN bA bB fun j hj => h j (by simpa [hv_eq] using hj)
    leg_valid := fun v hv j hj => by
      by_cases hv_eq : v = vNew
      · simp [hv_eq]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte] at hj ⊢
          have hval := TN.leg_valid v hvN j hj
          cases hleg : TN.leg (v, j) with
          | inl i =>
              by_cases hi : i.val < m <;> simp [hi]
          | inr e =>
              rw [hleg] at hval
              exact Finset.mem_insert_of_mem hval
    free_deg_le_one := fun i => by
      have hv_not : vNew ∉ TN.nodes := freshNat_notMem TN.nodes
      have hpins_split :
          ((insert vNew TN.nodes).biUnion fun v =>
            (Finset.range (if v = vNew then 1 else TN.arity v)).image (v, ·)) =
          {(vNew, 0)} ∪ TN.pins := by
        rw [Finset.biUnion_insert]
        have hhead : (Finset.range (if vNew = vNew then 1 else TN.arity vNew)).image (vNew, ·) =
            {(vNew, 0)} := by
          ext pt; simp
        have htail :
            (TN.nodes.biUnion fun v =>
              (Finset.range (if v = vNew then 1 else TN.arity v)).image (v, ·)) = TN.pins := by
          unfold pins
          refine Finset.biUnion_congr rfl fun v hvN => ?_
          have hne : v ≠ vNew := fun h => hv_not (h ▸ hvN)
          simp [hne]
        rw [hhead, htail]
      rw [hpins_split]
      have hsub :
          (({(vNew, 0)} ∪ TN.pins).filter fun pt =>
            (if pt.1 = vNew then Sum.inr eNew
            else match TN.leg pt with
              | Sum.inl i' => if hi : i'.val < m then Sum.inl (⟨i'.val, hi⟩ : Fin m) else Sum.inr eNew
              | Sum.inr e => Sum.inr e) = Sum.inl i) ⊆
          (TN.pins.filter fun pt => TN.leg pt = Sum.inl ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro pt hpt
        rcases Finset.mem_filter.mp hpt with ⟨hpt_un, hcond⟩
        rcases Finset.mem_union.mp hpt_un with hpt_new | hpt_old
        · rw [Finset.mem_singleton.mp hpt_new] at hcond
          simp at hcond
        · have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (TN.mem_pins_iff.mp hpt_old).1)
          simp only [hne_v, ↓reduceIte] at hcond
          cases hleg : TN.leg pt with
          | inl i' =>
              rw [hleg] at hcond
              by_cases hi : i'.val < m
              · simp only [hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hcond
                exact Finset.mem_filter.mpr ⟨hpt_old, by rw [hleg]; congr 1; exact Fin.ext hcond⟩
              · simp [hi] at hcond
          | inr e =>
              rw [hleg] at hcond; simp at hcond
      exact le_trans (Finset.card_le_card hsub)
        (TN.free_deg_le_one ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    edge_deg_eq_two := fun e he => by
      have hv_not : vNew ∉ TN.nodes := freshNat_notMem TN.nodes
      have he_not : eNew ∉ TN.edges := freshNat_notMem TN.edges
      have hdisj : Disjoint ({(vNew, 0)} : Finset (ℕ × ℕ)) TN.pins := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        exact hv_not (TN.mem_pins_iff.mp hmem).1
      have hpins_split :
          ((insert vNew TN.nodes).biUnion fun v =>
            (Finset.range (if v = vNew then 1 else TN.arity v)).image (v, ·)) =
          {(vNew, 0)} ∪ TN.pins := by
        rw [Finset.biUnion_insert]
        have hhead : (Finset.range (if vNew = vNew then 1 else TN.arity vNew)).image (vNew, ·) =
            {(vNew, 0)} := by
          ext pt; simp
        have htail :
            (TN.nodes.biUnion fun v =>
              (Finset.range (if v = vNew then 1 else TN.arity v)).image (v, ·)) = TN.pins := by
          unfold pins
          refine Finset.biUnion_congr rfl fun v hvN => ?_
          have hne : v ≠ vNew := fun h => hv_not (h ▸ hvN)
          simp [hne]
        rw [hhead, htail]
      rw [hpins_split, Finset.filter_union,
        Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
      rcases Finset.mem_insert.mp he with rfl | he_old
      · have hnew :
            (({(vNew, 0)} : Finset (ℕ × ℕ)).filter fun pt =>
              (if pt.1 = vNew then (Sum.inr eNew : Fin m ⊕ ℕ)
              else match TN.leg pt with
                | Sum.inl i' => if hi : i'.val < m then Sum.inl ⟨i'.val, hi⟩ else Sum.inr eNew
                | Sum.inr e' => Sum.inr e') = Sum.inr eNew) = {(vNew, 0)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; simp
        have hold :
            (TN.pins.filter fun pt =>
              (if pt.1 = vNew then (Sum.inr eNew : Fin m ⊕ ℕ)
              else match TN.leg pt with
                | Sum.inl i' => if hi : i'.val < m then Sum.inl ⟨i'.val, hi⟩ else Sum.inr eNew
                | Sum.inr e' => Sum.inr e') = Sum.inr eNew) = lastPins := by
          ext pt
          simp only [lastPins, Finset.mem_filter]
          constructor
          · rintro ⟨hpt_old, hcond⟩
            rcases TN.mem_pins_iff.mp hpt_old with ⟨hv, hj⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ hv)
            simp only [hne_v, ↓reduceIte] at hcond
            have hval := TN.leg_valid pt.1 hv pt.2 hj
            cases hleg : TN.leg pt with
            | inl i' =>
                rw [hleg] at hcond
                by_cases hi : i'.val < m
                · simp [hi] at hcond
                · have hi_eq : i' = iLast := Fin.ext (by have := i'.isLt; dsimp [iLast]; omega)
                  exact ⟨hpt_old, by rw [hi_eq]⟩
            | inr e' =>
                rw [hleg] at hval hcond
                simp only [Sum.inr.injEq] at hcond
                exact (he_not (hcond ▸ hval)).elim
          · rintro ⟨hpt_old, hleg⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (TN.mem_pins_iff.mp hpt_old).1)
            have hnot_lt : ¬ iLast.val < m := Nat.lt_irrefl m
            simp [hpt_old, hne_v, hleg, hnot_lt]
        have hlast_card : lastPins.card = 1 := by
          have hle1 : (TN.pins.filter fun pt => TN.leg pt = Sum.inl iLast).card ≤ 1 :=
            TN.free_deg_le_one iLast
          have hge1 : 1 ≤ lastPins.card := Finset.card_pos.mpr hused
          dsimp only [lastPins] at hge1 ⊢
          omega
        rw [hnew, hold, Finset.card_singleton, hlast_card]
      · have he_ne : e ≠ eNew := fun h => he_not (h ▸ he_old)
        have hnew :
            (({(vNew, 0)} : Finset (ℕ × ℕ)).filter fun pt =>
              (if pt.1 = vNew then (Sum.inr eNew : Fin m ⊕ ℕ)
              else match TN.leg pt with
                | Sum.inl i' => if hi : i'.val < m then Sum.inl ⟨i'.val, hi⟩ else Sum.inr eNew
                | Sum.inr e' => Sum.inr e') = Sum.inr e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro pt hpt
          rcases Finset.mem_filter.mp hpt with ⟨hpt_in, hcond⟩
          rw [Finset.mem_singleton.mp hpt_in] at hcond
          simp [he_ne.symm] at hcond
        have hold :
            (TN.pins.filter fun pt =>
              (if pt.1 = vNew then (Sum.inr eNew : Fin m ⊕ ℕ)
              else match TN.leg pt with
                | Sum.inl i' => if hi : i'.val < m then Sum.inl ⟨i'.val, hi⟩ else Sum.inr eNew
                | Sum.inr e' => Sum.inr e') = Sum.inr e) =
            (TN.pins.filter fun pt => TN.leg pt = Sum.inr e) := by
          ext pt
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpt_old, hcond⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (TN.mem_pins_iff.mp hpt_old).1)
            simp only [hne_v, ↓reduceIte] at hcond
            cases hleg : TN.leg pt with
            | inl i' =>
                rw [hleg] at hcond
                by_cases hi : i'.val < m <;> simp [hi, he_ne.symm] at hcond
            | inr e' =>
                rw [hleg] at hcond
                simp only [Sum.inr.injEq] at hcond
                exact ⟨hpt_old, by rw [hcond]⟩
          · rintro ⟨hpt_old, hleg⟩
            have hne_v : pt.1 ≠ vNew := fun h => hv_not (h ▸ (TN.mem_pins_iff.mp hpt_old).1)
            simp [hpt_old, hne_v, hleg]
        rw [hnew, hold, Finset.card_empty, zero_add]
        exact TN.edge_deg_eq_two e he_old }

/-- Unused-leg branch of `sumOutLastFreeLeg`: inserts an isolated `0`-arity scalar node `2 : R`. -/
noncomputable def sumOutLastFreeLegUnused {R : Type*} [CommRing R] {m : ℕ}
    (TN : TrivalentTensorNetwork R (m + 1))
    (hunused : ¬ (TN.pins.filter fun pt =>
      TN.leg pt = Sum.inl ⟨m, Nat.lt_succ_self m⟩).Nonempty) :
    TrivalentTensorNetwork R m :=
  let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let vNew := freshNat TN.nodes
  { nodes := insert vNew TN.nodes
    edges := TN.edges
    arity := fun v => if v = vNew then 0 else TN.arity v
    arity_le_three := fun v hv => by
      by_cases h : v = vNew
      · simp [h]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (h rfl).elim
        · simp [h, TN.arity_le_three v hvN]
    leg := fun pt =>
      match TN.leg pt with
      | Sum.inl i =>
          if hi : i.val < m then Sum.inl ⟨i.val, hi⟩ else Sum.inr 0
      | Sum.inr e => Sum.inr e
    tensor := fun v b => if v = vNew then 2 else TN.tensor v b
    tensor_congr := fun v hv bA bB h => by
      by_cases hv_eq : v = vNew
      · simp [hv_eq]
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte]
          exact TN.tensor_congr v hvN bA bB fun j hj => h j (by simpa [hv_eq] using hj)
    leg_valid := fun v hv j hj => by
      by_cases hv_eq : v = vNew
      · subst hv_eq; simp at hj
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact (hv_eq rfl).elim
        · simp only [hv_eq, ↓reduceIte] at hj
          have hval := TN.leg_valid v hvN j hj
          cases hleg : TN.leg (v, j) with
          | inl i =>
              by_cases hi : i.val < m
              · simp [hi]
              · exfalso
                have hi_eq : i = iLast := Fin.ext (by have := i.isLt; dsimp [iLast]; omega)
                apply hunused
                refine ⟨(v, j), Finset.mem_filter.mpr ⟨TN.mem_pins_iff.mpr ⟨hvN, hj⟩, ?_⟩⟩
                rw [hleg, hi_eq]
          | inr e =>
              rw [hleg] at hval; exact hval
    free_deg_le_one := fun i => by
      have hv_not : vNew ∉ TN.nodes := freshNat_notMem TN.nodes
      have hpins_eq :
          ((insert vNew TN.nodes).biUnion fun v =>
            (Finset.range (if v = vNew then 0 else TN.arity v)).image (v, ·)) = TN.pins := by
        rw [Finset.biUnion_insert]
        have hhead : (Finset.range (if vNew = vNew then 0 else TN.arity vNew)).image (vNew, ·) = ∅ :=
          by simp
        have htail :
            (TN.nodes.biUnion fun v =>
              (Finset.range (if v = vNew then 0 else TN.arity v)).image (v, ·)) = TN.pins := by
          unfold pins
          refine Finset.biUnion_congr rfl fun v hvN => ?_
          have hne : v ≠ vNew := fun h => hv_not (h ▸ hvN)
          simp [hne]
        rw [hhead, htail, Finset.empty_union]
      rw [hpins_eq]
      have hsub :
          (TN.pins.filter fun pt =>
            (match TN.leg pt with
              | Sum.inl i' => if hi : i'.val < m then Sum.inl (⟨i'.val, hi⟩ : Fin m) else Sum.inr 0
              | Sum.inr e => Sum.inr e) = Sum.inl i) ⊆
          (TN.pins.filter fun pt => TN.leg pt = Sum.inl ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro pt hpt
        rcases Finset.mem_filter.mp hpt with ⟨hpt_pin, hcond⟩
        cases hleg : TN.leg pt with
        | inl i' =>
            rw [hleg] at hcond
            by_cases hi : i'.val < m
            · simp only [hi, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hcond
              exact Finset.mem_filter.mpr ⟨hpt_pin, by rw [hleg]; congr 1; exact Fin.ext hcond⟩
            · simp [hi] at hcond
        | inr e =>
            rw [hleg] at hcond; simp at hcond
      exact le_trans (Finset.card_le_card hsub)
        (TN.free_deg_le_one ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    edge_deg_eq_two := fun e he => by
      have hv_not : vNew ∉ TN.nodes := freshNat_notMem TN.nodes
      have hpins_eq :
          ((insert vNew TN.nodes).biUnion fun v =>
            (Finset.range (if v = vNew then 0 else TN.arity v)).image (v, ·)) = TN.pins := by
        rw [Finset.biUnion_insert]
        have hhead : (Finset.range (if vNew = vNew then 0 else TN.arity vNew)).image (vNew, ·) = ∅ :=
          by simp
        have htail :
            (TN.nodes.biUnion fun v =>
              (Finset.range (if v = vNew then 0 else TN.arity v)).image (v, ·)) = TN.pins := by
          unfold pins
          refine Finset.biUnion_congr rfl fun v hvN => ?_
          have hne : v ≠ vNew := fun h => hv_not (h ▸ hvN)
          simp [hne]
        rw [hhead, htail, Finset.empty_union]
      rw [hpins_eq]
      have hfilt_eq :
          (TN.pins.filter fun pt =>
            (match TN.leg pt with
              | Sum.inl i' => if hi : i'.val < m then Sum.inl (⟨i'.val, hi⟩ : Fin m) else Sum.inr 0
              | Sum.inr e' => Sum.inr e') = Sum.inr e) =
          (TN.pins.filter fun pt => TN.leg pt = Sum.inr e) := by
        ext pt
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpt_pin, hcond⟩
          cases hleg : TN.leg pt with
          | inl i' =>
              rw [hleg] at hcond
              by_cases hi : i'.val < m
              · simp [hi] at hcond
              · exfalso
                have hi_eq : i' = iLast := Fin.ext (by have := i'.isLt; dsimp [iLast]; omega)
                apply hunused
                exact ⟨pt, Finset.mem_filter.mpr ⟨hpt_pin, by rw [hleg, hi_eq]⟩⟩
          | inr e' =>
              rw [hleg] at hcond
              simp only [Sum.inr.injEq] at hcond
              exact ⟨hpt_pin, by rw [hcond]⟩
        · rintro ⟨hpt_pin, hleg⟩
          exact ⟨hpt_pin, by rw [hleg]⟩
      rw [hfilt_eq]
      exact TN.edge_deg_eq_two e he }

/-- Sums out the last free leg `Fin.last m` of `TN : TrivalentTensorNetwork R (m + 1)` using
one additional trivalent node (`arity = 0` scalar `2` if the leg is unused, or `arity = 1`
all-ones vector `[1, 1]` and one internal edge if the leg has degree `1`). -/
noncomputable def sumOutLastFreeLeg {R : Type*} [CommRing R] {m : ℕ}
    (TN : TrivalentTensorNetwork R (m + 1)) : TrivalentTensorNetwork R m :=
  if hused : (TN.pins.filter fun pt =>
      TN.leg pt = Sum.inl ⟨m, Nat.lt_succ_self m⟩).Nonempty then
    TN.sumOutLastFreeLegUsed hused
  else
    TN.sumOutLastFreeLegUnused hused

lemma sumOutLastFreeLeg_spec {R : Type*} [CommRing R] {m : ℕ}
    (TN : TrivalentTensorNetwork R (m + 1)) :
    (TN.sumOutLastFreeLeg).nodes.card = TN.nodes.card + 1 ∧
    ∀ x : Fin m → Bool,
      (TN.sumOutLastFreeLeg).contract x =
        ∑ b : Bool, TN.contract (snocBool x b) := by
  let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let vNew := freshNat TN.nodes
  let eNew := freshNat TN.edges
  have hv_not : vNew ∉ TN.nodes := freshNat_notMem TN.nodes
  have he_not : eNew ∉ TN.edges := freshNat_notMem TN.edges
  unfold sumOutLastFreeLeg
  split_ifs with hused
  · constructor
    · exact Finset.card_insert_of_notMem hv_not
    · intro x
      unfold contract sumOutLastFreeLegUsed
      dsimp only [vNew, eNew] at hv_not he_not ⊢
      rw [sum_insert_edgeAssign he_not]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_insert hv_not]
      simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun v hvN => ?_
      have hne_v : v ≠ freshNat TN.nodes := fun h => hv_not (h ▸ hvN)
      simp only [hne_v, ↓reduceIte]
      apply TN.tensor_congr v hvN
      intro j hj
      have hval := TN.leg_valid v hvN j hj
      cases hleg : TN.leg (v, j) with
      | inl i =>
          by_cases hi : i.val < m
          · simp [snocBool, hi]
          · have he_mem : freshNat TN.edges ∈ insert (freshNat TN.edges) TN.edges :=
              Finset.mem_insert_self _ _
            simp [snocBool, hi, evalLeg_inr _ _ he_mem]
      | inr e =>
          rw [hleg] at hval
          have he_mem : e ∈ insert (freshNat TN.edges) TN.edges := Finset.mem_insert_of_mem hval
          rw [evalLeg_inr _ _ he_mem, evalLeg_inr _ _ hval]
          exact extendEdgeAssign_other he_not b y hval
  · constructor
    · exact Finset.card_insert_of_notMem hv_not
    · intro x
      have hconst_b : ∀ b : Bool, TN.contract (snocBool x b) =
          ∑ y : ↥TN.edges → Bool,
            ∏ v ∈ TN.nodes,
              TN.tensor v (fun j =>
                evalLeg x y
                  (match TN.leg (v, j) with
                    | Sum.inl i => if hi : i.val < m then Sum.inl ⟨i.val, hi⟩ else Sum.inr 0
                    | Sum.inr e => Sum.inr e)) := by
        intro b
        unfold contract
        refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun v hvN => ?_
        apply TN.tensor_congr v hvN
        intro j hj
        cases hleg : TN.leg (v, j) with
        | inl i =>
            by_cases hi : i.val < m
            · simp [snocBool, hi]
            · exfalso
              have hi_eq : i = iLast := Fin.ext (by have := i.isLt; dsimp [iLast]; omega)
              apply hused
              exact ⟨(v, j), Finset.mem_filter.mpr ⟨TN.mem_pins_iff.mpr ⟨hvN, hj⟩,
                by rw [hleg, hi_eq]⟩⟩
        | inr e => rfl
      rw [Fintype.sum_bool, hconst_b true, hconst_b false, ← two_mul]
      unfold contract sumOutLastFreeLegUnused
      dsimp only [vNew] at hv_not ⊢
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_insert hv_not]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun v hvN => ?_
      have hne_v : v ≠ freshNat TN.nodes := fun h => hv_not (h ▸ hvN)
      simp [hne_v]

end TrivalentTensorNetwork

/-- Appends `x : Fin n → Bool` and `y : Fin m → Bool` into `Fin (n + m) → Bool`. -/
def appendBoolVec {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + m) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

/-- Appends `x : Fin n → ZMod 2` and `y : Fin m → ZMod 2` into `Fin (n + m) → ZMod 2`. -/
def appendZModVec {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) : Fin (n + m) → ZMod 2 :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

lemma boolVecToZMod_append {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    boolVecToZMod (appendBoolVec x y) = appendZModVec (boolVecToZMod x) (boolVecToZMod y) := by
  ext i
  unfold boolVecToZMod appendBoolVec appendZModVec
  by_cases h : i.val < n <;> simp [h]

/-- Iteratively sums out `m` trailing witness legs from `TN : TrivalentTensorNetwork R (n + m)`. -/
lemma sumOutWitnessLegs_exists {R : Type*} [CommRing R] (n : ℕ) :
    ∀ (m : ℕ) (TN : TrivalentTensorNetwork R (n + m)),
      ∃ TN_wit : TrivalentTensorNetwork R n,
        TN_wit.nodes.card = TN.nodes.card + m ∧
        ∀ x : Fin n → Bool,
          TN_wit.contract x = ∑ y : Fin m → Bool, TN.contract (appendBoolVec x y)
  | 0, TN => by
      refine ⟨TN, by simp, fun x => ?_⟩
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i : Fin 0 => Fin.elim0 i} := by
        ext y
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
      congr 1
      ext i
      have hi : i.val < n := i.isLt
      simp [appendBoolVec, hi]
  | k + 1, TN => by
      let TN₁ : TrivalentTensorNetwork R ((n + k) + 1) := TN
      rcases TrivalentTensorNetwork.sumOutLastFreeLeg_spec TN₁ with ⟨hn₁, hsem₁⟩
      rcases sumOutWitnessLegs_exists n k TN₁.sumOutLastFreeLeg with ⟨TN_wit, hn_w, hsem_w⟩
      dsimp only [TN₁] at hn₁ hn_w
      refine ⟨TN_wit, by omega, fun x => ?_⟩
      rw [hsem_w x]
      simp_rw [hsem₁]
      let equiv : ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun yb i => if h : i.val < k then yb.1 ⟨i.val, h⟩ else yb.2
          invFun := fun y => (fun j => y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, y ⟨k, Nat.lt_succ_self k⟩)
          left_inv := fun ⟨y, b⟩ => by
            ext
            · rename_i j; simp [j.isLt]
            · simp
          right_inv := fun y => by
            ext i
            by_cases h : i.val < k
            · simp [h]
            · have hi_lt := i.isLt
              have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
              subst hi_eq; simp }
      conv_rhs =>
        rw [← Equiv.sum_comp equiv]
        rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      ext i
      dsimp [TrivalentTensorNetwork.snocBool, appendBoolVec, equiv]
      by_cases h1 : i.val < n + k
      · by_cases h2 : i.val < n
        · simp [h1, h2]
        · have hsub : i.val - n < k := by omega
          simp [h1, h2, hsub]
      · have hnot_n : ¬ i.val < n := by omega
        have hnot_sub : ¬ i.val - n < k := by omega
        simp [h1, hnot_n, hnot_sub]

/-- **Exact `#P` / `Mod_p P` / `UP` Witness-Counting Trivalent Compilation Theorem**:
For any verifier circuit `C : FullBinaryCircuit (n + m)` over `B₂` and any commutative ring `R`
(`ℤ` for `#P`, `ZMod p` for `Mod_p P`, and `{0, 1}`-promise `UP`), `C` compiles into a genuine
2-endpoint-edge trivalent tensor network `TN_wit : TrivalentTensorNetwork R n` with
`TN_wit.nodes.card + C.activeInputs.card ≤ 2 * C.numGates + 2 + m` whose contraction evaluates
without cancellation to the exact witness count in `R`. -/
theorem compileWitnessCounting_exists (R : Type*) [CommRing R] {n m : ℕ}
    (C : FullBinaryCircuit (n + m)) :
    ∃ TN_wit : TrivalentTensorNetwork R n,
      TN_wit.nodes.card + C.activeInputs.card ≤ 2 * C.numGates + 2 + m ∧
      ∀ x : Fin n → Bool,
        TN_wit.contract x =
          (((Finset.univ.filter fun y : Fin m → ZMod 2 =>
              C.eval (appendZModVec (boolVecToZMod x) y) = 1).card : ℕ) : R) := by
  rcases compileFullBinaryCircuit_exists R C with ⟨TN, hnTN, _, hsemTN⟩
  rcases sumOutWitnessLegs_exists n m TN with ⟨TN_wit, hn_wit, hsem_wit⟩
  refine ⟨TN_wit, by omega, fun x => ?_⟩
  rw [hsem_wit x]
  simp_rw [hsemTN, boolVecToZMod_append]
  let vecEquiv : (Fin m → Bool) ≃ (Fin m → ZMod 2) :=
    { toFun := boolVecToZMod
      invFun := zmodVecToBool
      left_inv := zmodVecToBool_boolVecToZMod
      right_inv := boolVecToZMod_zmodVecToBool }
  rw [← Equiv.sum_comp vecEquiv.symm]
  have hsimp :
      (∑ y : Fin m → ZMod 2,
        if C.eval (appendZModVec (boolVecToZMod x) (boolVecToZMod (vecEquiv.symm y))) = 1
        then (1 : R) else 0) =
      ∑ y : Fin m → ZMod 2,
        if C.eval (appendZModVec (boolVecToZMod x) y) = 1 then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [vecEquiv]
  rw [hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## Section F: Element Distinctness, Penalty-Free `1/6` Bound, Sorting Reduction, and Anti-Largeness -/

/-- Extracts the `a`-th `r`-bit block (`a : Fin t`) from `x : Fin (t * r) → ZMod 2`. -/
def elementBlock {t r : ℕ} (x : Fin (t * r) → ZMod 2) (a : Fin t) : Fin r → ZMod 2 :=
  fun j => x ⟨a.val * r + j.val, by
    calc
      a.val * r + j.val < a.val * r + r := Nat.add_lt_add_left j.isLt _
      _ = (a.val + 1) * r := by ring
      _ ≤ t * r := Nat.mul_le_mul_right r a.isLt⟩

/-- Boolean Element Distinctness function on `t` blocks of `r` bits (`1` iff all `t` blocks are
pairwise distinct). -/
def elementDistinctness (t r : ℕ) (x : Fin (t * r) → ZMod 2) : ZMod 2 :=
  if ∀ a b : Fin t, elementBlock x a = elementBlock x b → a = b then 1 else 0

/-- Every one of the `t * r` primary input coordinates of `elementDistinctness t r` (`2 ≤ t`,
`1 ≤ r`, `t ≤ 2 ^ r`) is active in every `FullBinaryCircuit` computing it. -/
lemma activeInputs_elementDistinctness_eq_univ {t r : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hcap : t ≤ 2 ^ r)
    (C : FullBinaryCircuit (t * r))
    (hcomp : ∀ x : Fin (t * r) → ZMod 2, C.eval x = elementDistinctness t r x) :
    C.activeInputs = Finset.univ := by
  ext idx
  simp only [Finset.mem_univ, iff_true]
  by_contra hnot_act
  let a0 : Fin t := ⟨idx.val / r, Nat.div_lt_of_lt_mul (mul_comm t r ▸ idx.isLt)⟩
  let j0 : Fin r := ⟨idx.val % r, Nat.mod_lt _ (by omega)⟩
  have hdecomp : a0.val * r + j0.val = idx.val := by
    dsimp [a0, j0]
    rw [mul_comm]
    exact Nat.div_add_mod idx.val r
  let a1 : Fin t := if a0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ha01 : a0 ≠ a1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a1] at hv
    by_cases hz : a0.val = 0 <;> simp [hz] at hv
  let vZero : Fin r → ZMod 2 := fun _ => 0
  let vFlip : Fin r → ZMod 2 := fun j => if j = j0 then 1 else 0
  have hv_ne : vZero ≠ vFlip := by
    intro h
    have hv := congrFun h j0
    simp [vZero, vFlip] at hv
  let pool : Finset (Fin r → ZMod 2) := ((Finset.univ.erase vZero).erase vFlip)
  have hpool_card : t - 2 ≤ pool.card := by
    have huniv : (Finset.univ : Finset (Fin r → ZMod 2)).card = 2 ^ r := by
      simp [Fintype.card_pi]
    have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ vFlip⟩)
    have h2 := Finset.card_erase_add_one (Finset.mem_univ vZero)
    dsimp [pool]
    omega
  rcases Finset.exists_subset_card_eq hpool_card with ⟨Sub, hSub_pool, hSub_card⟩
  let remIdx : Finset (Fin t) := ((Finset.univ.erase a0).erase a1)
  have hrem_card : remIdx.card = t - 2 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ a1⟩)
    have h2 : (Finset.univ.erase a0).card + 1 = t := by
      simpa [Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ a0)
    dsimp [remIdx]
    omega
  let bij : ↥remIdx ≃ ↥Sub := Fintype.equivOfCardEq (by simp [hrem_card, hSub_card])
  let blockAssign : Fin t → (Fin r → ZMod 2) := fun a =>
    if ha0 : a = a0 then vZero
    else if ha1 : a = a1 then vFlip
    else (bij ⟨a, Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩⟩⟩).val
  let xGood : Fin (t * r) → ZMod 2 := fun k =>
    blockAssign ⟨k.val / r, Nat.div_lt_of_lt_mul (mul_comm t r ▸ k.isLt)⟩
      ⟨k.val % r, Nat.mod_lt _ (by omega)⟩
  have hblock_good : ∀ a : Fin t, elementBlock xGood a = blockAssign a := by
    intro a
    ext j
    dsimp [elementBlock, xGood]
    have hdiv : (a.val * r + j.val) / r = a.val := by
      rw [mul_comm a.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (a.val * r + j.val) % r = j.val := by
      rw [mul_comm a.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have ha_lt : a.val * r + j.val < r * t := by
      rw [mul_comm r t]
      calc
        a.val * r + j.val < a.val * r + r := Nat.add_lt_add_left j.isLt _
        _ = (a.val + 1) * r := by ring
        _ ≤ t * r := Nat.mul_le_mul_right r a.isLt
    have ha_eq : (⟨(a.val * r + j.val) / r, Nat.div_lt_of_lt_mul ha_lt⟩ : Fin t) = a :=
      Fin.ext hdiv
    have hj_eq : (⟨(a.val * r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext hmod
    rw [ha_eq, hj_eq]
  have hgood_one : elementDistinctness t r xGood = 1 := by
    have hgood_prop : ∀ a b : Fin t, elementBlock xGood a = elementBlock xGood b → a = b := by
      intro a b hab
      rw [hblock_good a, hblock_good b] at hab
      have hsub_props :
          ∀ c : ↥remIdx, (bij c).val ≠ vZero ∧ (bij c).val ≠ vFlip := by
        intro c
        have hmem := hSub_pool (bij c).property
        rcases Finset.mem_erase.mp hmem with ⟨hne_flip, her0⟩
        exact ⟨(Finset.mem_erase.mp her0).1, hne_flip⟩
      dsimp [blockAssign] at hab
      by_cases ha0 : a = a0 <;> by_cases hb0 : b = a0
      · exact ha0.trans hb0.symm
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        by_cases hb1 : b = a1
        · simp only [hb1, ↓reduceDIte] at hab
          exact (hv_ne hab).elim
        · simp only [hb1, ↓reduceDIte] at hab
          exact ((hsub_props _).1 hab.symm).elim
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        by_cases ha1 : a = a1
        · simp only [ha1, ↓reduceDIte] at hab
          exact (hv_ne hab.symm).elim
        · simp only [ha1, ↓reduceDIte] at hab
          exact ((hsub_props _).1 hab).elim
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        by_cases ha1 : a = a1 <;> by_cases hb1 : b = a1
        · exact ha1.trans hb1.symm
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          exact ((hsub_props _).2 hab.symm).elim
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          exact ((hsub_props _).2 hab).elim
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          have hinj := bij.injective (Subtype.ext hab)
          exact congrArg Subtype.val hinj
    unfold elementDistinctness
    split_ifs
    rfl
  let xBad : Fin (t * r) → ZMod 2 := fun k => if k = idx then 1 else xGood k
  have hbad_a0 : elementBlock xBad a0 = vFlip := by
    ext j
    dsimp [elementBlock, xBad, vFlip]
    by_cases hj : j = j0
    · subst hj
      have hk_eq : (⟨a0.val * r + j0.val, by
          calc
            a0.val * r + j0.val < a0.val * r + r := Nat.add_lt_add_left j0.isLt _
            _ = (a0.val + 1) * r := by ring
            _ ≤ t * r := Nat.mul_le_mul_right r a0.isLt⟩ : Fin (t * r)) = idx :=
        Fin.ext hdecomp
      simp [hk_eq]
    · have hk_ne : (⟨a0.val * r + j.val, by
          calc
            a0.val * r + j.val < a0.val * r + r := Nat.add_lt_add_left j.isLt _
            _ = (a0.val + 1) * r := by ring
            _ ≤ t * r := Nat.mul_le_mul_right r a0.isLt⟩ : Fin (t * r)) ≠ idx := by
        intro h
        have hv : a0.val * r + j.val = a0.val * r + j0.val :=
          (congrArg Fin.val h).trans hdecomp.symm
        exact hj (Fin.ext (by omega))
      simp only [hk_ne, hj, ↓reduceIte]
      have hbg := congrFun (hblock_good a0) j
      dsimp [elementBlock, blockAssign, vZero] at hbg
      simpa using hbg
  have hbad_a1 : elementBlock xBad a1 = vFlip := by
    ext j
    dsimp [elementBlock, xBad]
    have hk_ne : (⟨a1.val * r + j.val, by
        calc
          a1.val * r + j.val < a1.val * r + r := Nat.add_lt_add_left j.isLt _
          _ = (a1.val + 1) * r := by ring
          _ ≤ t * r := Nat.mul_le_mul_right r a1.isLt⟩ : Fin (t * r)) ≠ idx := by
      intro h
      have hv : a1.val * r + j.val = a0.val * r + j0.val :=
        (congrArg Fin.val h).trans hdecomp.symm
      have hdiv1 : (a1.val * r + j.val) / r = a1.val := by
        rw [mul_comm a1.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
      have hdiv0 : (a0.val * r + j0.val) / r = a0.val := by
        rw [mul_comm a0.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j0.isLt, add_zero]
      have heq_a : a1.val = a0.val := by rw [← hdiv1, hv, hdiv0]
      exact ha01 (Fin.ext heq_a.symm)
    simp only [hk_ne, ↓reduceIte]
    have hbg := congrFun (hblock_good a1) j
    dsimp [elementBlock, blockAssign] at hbg
    simpa [ha01.symm] using hbg
  have hbad_zero : elementDistinctness t r xBad = 0 := by
    have hbad_prop : ¬ (∀ a b : Fin t, elementBlock xBad a = elementBlock xBad b → a = b) :=
      fun hall => ha01 (hall a0 a1 (hbad_a0.trans hbad_a1.symm))
    unfold elementDistinctness
    simp [hbad_prop]
  have heval_eq : C.eval xGood = C.eval xBad := by
    apply C.eval_eq_of_eq_on_activeInputs
    intro k hk_act
    have hkne : k ≠ idx := fun h => hnot_act (h ▸ hk_act)
    simp [xBad, hkne]
  rw [hcomp xGood, hcomp xBad, hgood_one, hbad_zero] at heval_eq
  exact one_ne_zero heval_eq

/-- **Penalty-Free `1/6` Element-Distinctness Boolean Circuit Lower Bound**:
For `2 ≤ t`, `1 ≤ r`, `t ≤ 2 ^ r`, if every trivalent tensor network over `R` computing
`elementDistinctness t r` satisfies the OpenAI / Robin trivalent vertex lower bound
`(t * r) * B < 3 * TN.nodes.card + 3 * (t * r)`, then every unrestricted `C : FullBinaryCircuit (t * r)`
computing `elementDistinctness t r` satisfies `(t * r) * B < 6 * C.numGates + 3`. -/
theorem six_mul_gates_add_three_gt_of_elementDistinctness_trivalent_bound
    (R : Type*) [CommRing R] {t r B : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hcap : t ≤ 2 ^ r)
    (C : FullBinaryCircuit (t * r))
    (hcomp : ∀ x : Fin (t * r) → ZMod 2, C.eval x = elementDistinctness t r x)
    (htriv : ∀ TN : TrivalentTensorNetwork R (t * r),
      (∀ x : Fin (t * r) → Bool,
        TN.contract x = if elementDistinctness t r (boolVecToZMod x) = 1 then (1 : R) else 0) →
      (t * r) * B < 3 * TN.nodes.card + 3 * (t * r)) :
    (t * r) * B < 6 * C.numGates + 3 := by
  have hn : 2 ≤ t * r := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ t * r := Nat.mul_le_mul ht hr
  have hact_univ := activeInputs_elementDistinctness_eq_univ ht hr hcap C hcomp
  have hact_card : C.activeInputs.card = t * r := by
    rw [hact_univ, Finset.card_univ, Fintype.card_fin]
  apply six_mul_gates_add_three_gt_of_trivalent_rank_bound R hn C hact_card
  intro TN hsem
  apply htriv TN
  intro x
  rw [hsem x, hcomp (boolVecToZMod x)]

/-- Multi-output unrestricted fan-in-two Boolean circuit over `B₂` sharing a single `numGates`-gate
DAG across `m` output pins. -/
structure MultiOutputBinaryCircuit (n m : ℕ) where
  numGates : ℕ
  gates : (idx : Fin numGates) → FullBinaryGate n idx.val
  outputs : Fin m → OutputPin (n + numGates)

/-- Evaluates the `k`-th output pin of `M : MultiOutputBinaryCircuit n m`. -/
def MultiOutputBinaryCircuit.evalOut {n m : ℕ} (M : MultiOutputBinaryCircuit n m)
    (x : Fin n → ZMod 2) (k : Fin m) : ZMod 2 :=
  ({ numGates := M.numGates, gates := M.gates, output := M.outputs k } : FullBinaryCircuit n).eval x

/-- Appends one new gate `(op, wL, wR)` at the top of `C : FullBinaryCircuit n` and makes the new
gate the circuit output. -/
def appendTopGate {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2)
    (wL wR : Fin (n + C.numGates)) : FullBinaryCircuit n where
  numGates := C.numGates + 1
  gates := fun idx =>
    if h : idx.val < C.numGates then
      C.gates ⟨idx.val, h⟩
    else
      { op := op
        left := ⟨wL.val, by omega⟩
        right := ⟨wR.val, by omega⟩ }
  output := OutputPin.wireLit ⟨n + C.numGates, by omega⟩ 0

@[simp] lemma appendTopGate_numGates {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wL wR : Fin (n + C.numGates)) :
    (appendTopGate C op wL wR).numGates = C.numGates + 1 := rfl

lemma appendTopGate_gates_lt {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wL wR : Fin (n + C.numGates))
    {t : ℕ} (ht : t < C.numGates) (ht' : t < (appendTopGate C op wL wR).numGates) :
    (appendTopGate C op wL wR).gates ⟨t, ht'⟩ = C.gates ⟨t, ht⟩ := by
  dsimp [appendTopGate]
  simp [ht]

lemma appendTopGate_gates_top {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wL wR : Fin (n + C.numGates))
    (ht' : C.numGates < (appendTopGate C op wL wR).numGates) :
    (appendTopGate C op wL wR).gates ⟨C.numGates, ht'⟩ =
      { op := op, left := wL, right := wR } := by
  dsimp [appendTopGate]
  simp

lemma appendTopGate_prefix_agree {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wL wR : Fin (n + C.numGates))
    (x : Fin n → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (w : Fin (n + t)),
      (appendTopGate C op wL wR).prefixEval x t (Nat.le_succ_of_le ht) w =
        C.prefixEval x t ht w
  | 0, _, _ => rfl
  | t + 1, ht, w => by
      dsimp only [FullBinaryCircuit.prefixEval]
      by_cases hw : w.val < n + t
      · simp only [hw, ↓reduceDIte]
        exact appendTopGate_prefix_agree C op wL wR x t (Nat.le_of_succ_le ht) ⟨w.val, hw⟩
      · simp only [hw, ↓reduceDIte]
        rw [appendTopGate_gates_lt C op wL wR ht (Nat.le_succ_of_le ht)]
        rw [appendTopGate_prefix_agree C op wL wR x t (Nat.le_of_succ_le ht) (C.gates ⟨t, ht⟩).left,
          appendTopGate_prefix_agree C op wL wR x t (Nat.le_of_succ_le ht) (C.gates ⟨t, ht⟩).right]

lemma appendTopGate_wireEval_old {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wL wR : Fin (n + C.numGates))
    (x : Fin n → ZMod 2) (w : Fin (n + C.numGates)) :
    (appendTopGate C op wL wR).wireEval x ⟨w.val, by simp; omega⟩ =
      C.wireEval x w := by
  let C' := appendTopGate C op wL wR
  unfold FullBinaryCircuit.wireEval
  have hle : C.numGates ≤ C'.numGates := Nat.le_succ _
  rw [C'.prefixEval_mono x hle le_rfl w]
  exact appendTopGate_prefix_agree C op wL wR x C.numGates le_rfl w

/-- `prefixEval` depends only on `numGates` and `gates`, never on `output`. -/
lemma prefixEval_mk_eq {n : ℕ} (C : FullBinaryCircuit n)
    (out : OutputPin (n + C.numGates)) (x : Fin n → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (w : Fin (n + t)),
      ({ numGates := C.numGates, gates := C.gates, output := out } : FullBinaryCircuit n).prefixEval
        x t ht w = C.prefixEval x t ht w
  | 0, _, _ => rfl
  | t + 1, ht, w => by
      dsimp only [FullBinaryCircuit.prefixEval]
      by_cases hw : w.val < n + t
      · simp only [hw, ↓reduceDIte]
        exact prefixEval_mk_eq C out x t (Nat.le_of_succ_le ht) ⟨w.val, hw⟩
      · simp only [hw, ↓reduceDIte]
        rw [prefixEval_mk_eq C out x t (Nat.le_of_succ_le ht) (C.gates ⟨t, ht⟩).left,
          prefixEval_mk_eq C out x t (Nat.le_of_succ_le ht) (C.gates ⟨t, ht⟩).right]

/-- `wireEval` depends only on `numGates` and `gates`, never on `output`. -/
@[simp] lemma wireEval_mk_eq {n : ℕ} (C : FullBinaryCircuit n)
    (out : OutputPin (n + C.numGates)) (x : Fin n → ZMod 2) (w : Fin (n + C.numGates)) :
    ({ numGates := C.numGates, gates := C.gates, output := out } : FullBinaryCircuit n).wireEval x w =
      C.wireEval x w :=
  prefixEval_mk_eq C out x C.numGates le_rfl w

lemma appendTopGate_eval {n : ℕ} (C : FullBinaryCircuit n)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (wL wR : Fin (n + C.numGates))
    (x : Fin n → ZMod 2) :
    (appendTopGate C op wL wR).eval x = op (C.wireEval x wL) (C.wireEval x wR) := by
  have hout : (appendTopGate C op wL wR).output =
      OutputPin.wireLit ⟨n + C.numGates, by simp⟩ 0 := rfl
  unfold FullBinaryCircuit.eval
  rw [hout]
  dsimp only
  rw [add_zero]
  unfold FullBinaryCircuit.wireEval
  change (appendTopGate C op wL wR).prefixEval x (C.numGates + 1) le_rfl
      ⟨n + C.numGates, by omega⟩ =
    op (C.prefixEval x C.numGates le_rfl wL) (C.prefixEval x C.numGates le_rfl wR)
  dsimp only [FullBinaryCircuit.prefixEval]
  have hnot : ¬ (n + C.numGates < n + C.numGates) := Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte]
  rw [appendTopGate_gates_top C op wL wR (Nat.lt_succ_self _)]
  dsimp only
  rw [appendTopGate_prefix_agree C op wL wR x C.numGates le_rfl wL,
    appendTopGate_prefix_agree C op wL wR x C.numGates le_rfl wR]

/-- Converts an `OutputPin wCount` of `C` into a `1`-gate wire at the top of `C` evaluating to the
exact bit of `out`. -/
def materializeOutputPin {n : ℕ} (C : FullBinaryCircuit n)
    (out : OutputPin (n + C.numGates)) (hn_pos : 1 ≤ n) : FullBinaryCircuit n :=
  let zWire : Fin (n + C.numGates) := ⟨0, by omega⟩
  match out with
  | OutputPin.constBit b =>
      appendTopGate C (fun _ _ => b) zWire zWire
  | OutputPin.wireLit w neg =>
      appendTopGate C (fun a _ => a + neg) w zWire

@[simp] lemma materializeOutputPin_numGates {n : ℕ} (C : FullBinaryCircuit n)
    (out : OutputPin (n + C.numGates)) (hn_pos : 1 ≤ n) :
    (materializeOutputPin C out hn_pos).numGates = C.numGates + 1 := by
  cases out <;> rfl

lemma materializeOutputPin_spec {n : ℕ} (C : FullBinaryCircuit n)
    (out : OutputPin (n + C.numGates)) (hn_pos : 1 ≤ n) (x : Fin n → ZMod 2) :
    let C' := materializeOutputPin C out hn_pos
    C'.numGates = C.numGates + 1 ∧
    (∀ w : Fin (n + C.numGates),
      C'.wireEval x ⟨w.val, by simp [C']; omega⟩ =
        C.wireEval x w) ∧
    C'.wireEval x ⟨n + C.numGates, by simp [C']⟩ =
      ({ numGates := C.numGates, gates := C.gates, output := out } : FullBinaryCircuit n).eval x := by
  cases out with
  | constBit b =>
      refine ⟨rfl, fun w => appendTopGate_wireEval_old C _ _ _ x w, ?_⟩
      have hev := appendTopGate_eval C (fun _ _ => b) ⟨0, by omega⟩ ⟨0, by omega⟩ x
      have htop :
          (appendTopGate C (fun _ _ => b) ⟨0, by omega⟩ ⟨0, by omega⟩).wireEval x
            ⟨n + C.numGates, by simp⟩ =
          (appendTopGate C (fun _ _ => b) ⟨0, by omega⟩ ⟨0, by omega⟩).eval x := by
        unfold FullBinaryCircuit.eval
        dsimp only [appendTopGate]
        rw [add_zero]
      dsimp only [materializeOutputPin]
      rw [htop, hev]
      rfl
  | wireLit w neg =>
      refine ⟨rfl, fun u => appendTopGate_wireEval_old C _ _ _ x u, ?_⟩
      have hev := appendTopGate_eval C (fun a _ => a + neg) w ⟨0, by omega⟩ x
      have htop :
          (appendTopGate C (fun a _ => a + neg) w ⟨0, by omega⟩).wireEval x
            ⟨n + C.numGates, by simp⟩ =
          (appendTopGate C (fun a _ => a + neg) w ⟨0, by omega⟩).eval x := by
        unfold FullBinaryCircuit.eval
        dsimp only [appendTopGate]
        rw [add_zero]
      dsimp only [materializeOutputPin]
      rw [htop, hev]
      unfold FullBinaryCircuit.eval
      dsimp only
      exact congrArg (· + neg) (wireEval_mk_eq C (OutputPin.wireLit w neg) x w).symm

/-- A multi-output circuit `M : MultiOutputBinaryCircuit (t * r) (t * r)` is a valid block-sorting
circuit if its `t` output `r`-bit blocks are a permutation of the `t` input blocks in nondecreasing
lexicographic/integer order (`val(y_a) ≤ val(y_b)` for `a ≤ b`), so pairwise distinctness of all
`t` blocks is equivalent to adjacent block inequality `y_k ≠ y_{k + 1}` for all `k + 1 < t`. -/
def IsBlockSortingCircuit {t r : ℕ} (M : MultiOutputBinaryCircuit (t * r) (t * r)) : Prop :=
  ∀ x : Fin (t * r) → ZMod 2,
    let y : Fin (t * r) → ZMod 2 := M.evalOut x
    (∀ a b : Fin t, elementBlock x a = elementBlock x b → a = b) ↔
      (∀ k : ℕ, (hk : k + 1 < t) →
        elementBlock y ⟨k, by omega⟩ ≠ elementBlock y ⟨k + 1, hk⟩)

/-- Appends an adjacent-block inequality detector over `B₂` on top of any `IsBlockSortingCircuit`
with strictly linear gate overhead (`≤ M.numGates + 4 * t * r`), transferring any superlinear
circuit lower bound on `elementDistinctness t r` non-weakeningly to block sorting. -/
theorem elementDistinctness_from_sorting_exists {t r : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r)
    (M : MultiOutputBinaryCircuit (t * r) (t * r))
    (hsort : IsBlockSortingCircuit M) :
    ∃ C : FullBinaryCircuit (t * r),
      C.numGates ≤ M.numGates + 4 * (t * r) ∧
      ∀ x : Fin (t * r) → ZMod 2, C.eval x = elementDistinctness t r x := by
  have hn_pos : 1 ≤ t * r := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ t * r := Nat.mul_le_mul (by omega) hr
  let baseC : FullBinaryCircuit (t * r) :=
    { numGates := M.numGates
      gates := M.gates
      output := OutputPin.constBit 1 }
  -- Step 1: materialize all `t * r` sorted output bits as explicit gate wires `n + M.numGates + i`
  have hmat :
      ∀ (m : ℕ) (hm_le : m ≤ t * r),
        ∃ (Cm : FullBinaryCircuit (t * r)) (hgm : Cm.numGates = M.numGates + m),
          ∀ (x : Fin (t * r) → ZMod 2),
            (∀ w : Fin (t * r + M.numGates),
              Cm.wireEval x ⟨w.val, by omega⟩ = baseC.wireEval x w) ∧
            (∀ i : ℕ, (hi : i < m) →
              Cm.wireEval x ⟨t * r + M.numGates + i, by omega⟩ =
                M.evalOut x ⟨i, by omega⟩) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨baseC, by simp [baseC], fun _ => ⟨fun _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, hgk, hsemk⟩
        let outPin : OutputPin (t * r + Ck.numGates) :=
          match M.outputs ⟨k, hk⟩ with
          | OutputPin.constBit b => OutputPin.constBit b
          | OutputPin.wireLit w neg => OutputPin.wireLit ⟨w.val, by omega⟩ neg
        let Cnext := materializeOutputPin Ck outPin hn_pos
        have hg_next : Cnext.numGates = M.numGates + (k + 1) := by
          simp [Cnext, hgk, Nat.add_assoc]
        refine ⟨Cnext, hg_next, fun x => ?_⟩
        rcases materializeOutputPin_spec Ck outPin hn_pos x with ⟨_, hold_n, hnew_n⟩
        rcases hsemk x with ⟨hold_k, hprev_k⟩
        refine ⟨fun w => ?_, fun i hi => ?_⟩
        · have h1 := hold_n ⟨w.val, by omega⟩
          dsimp only [Cnext]
          rw [h1]
          exact hold_k w
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hik
          · have h1 := hold_n ⟨t * r + M.numGates + i, by omega⟩
            dsimp only [Cnext]
            rw [h1]
            exact hprev_k i hlt
          · subst hik
            have hidx : t * r + M.numGates + i = t * r + Ck.numGates := by omega
            have h1 :
                Cnext.wireEval x ⟨t * r + M.numGates + i, by omega⟩ =
                Cnext.wireEval x ⟨t * r + Ck.numGates, by simp [Cnext]⟩ := by
              congr 1; exact Fin.ext hidx
            rw [h1]
            dsimp only [Cnext] at hnew_n ⊢
            rw [hnew_n]
            unfold MultiOutputBinaryCircuit.evalOut FullBinaryCircuit.eval
            dsimp only [outPin]
            cases hout_k : M.outputs ⟨i, hk⟩ with
            | constBit b => rfl
            | wireLit w neg =>
                dsimp only
                rw [wireEval_mk_eq, hold_k w]
                exact (wireEval_mk_eq baseC (OutputPin.wireLit w neg) x w).symm ▸ rfl
  rcases hmat (t * r) le_rfl with ⟨C0, hg0, hsem0⟩
  have hpair :
      ∀ (p : ℕ) (hp_le : p ≤ t - 1),
        ∃ (Cp : FullBinaryCircuit (t * r))
          (hgp : Cp.numGates = C0.numGates + 1 + 2 * p * r)
          (wAcc : Fin (t * r + Cp.numGates)),
          (∀ (x : Fin (t * r) → ZMod 2) (w : Fin (t * r + C0.numGates)),
            Cp.wireEval x ⟨w.val, by omega⟩ = C0.wireEval x w) ∧
          (∀ x : Fin (t * r) → ZMod 2,
            Cp.eval x = Cp.wireEval x wAcc ∧
            Cp.wireEval x wAcc =
              if ∀ k : ℕ, (hk : k < p) →
                  elementBlock (M.evalOut x) ⟨k, by omega⟩ ≠
                    elementBlock (M.evalOut x) ⟨k + 1, by omega⟩
              then 1 else 0) := by
    intro p
    induction p with
    | zero =>
        intro _
        let zWire : Fin (t * r + C0.numGates) := ⟨0, by omega⟩
        let Cinit := appendTopGate C0 (fun _ _ => 1) zWire zWire
        let wInit : Fin (t * r + Cinit.numGates) :=
          ⟨t * r + C0.numGates, by simp [Cinit]⟩
        refine ⟨Cinit, by simp [Cinit], wInit,
          fun x w => appendTopGate_wireEval_old C0 _ _ _ x w, fun x => ?_⟩
        have hev := appendTopGate_eval C0 (fun _ _ => 1) zWire zWire x
        have hwev : Cinit.eval x = Cinit.wireEval x wInit := by
          dsimp [Cinit, appendTopGate, FullBinaryCircuit.eval, wInit]
          simp
        refine ⟨hwev, ?_⟩
        rw [← hwev, hev]
        simp
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, hgk, wAcc, hold_k, heval_k⟩
        have hor :
            ∀ (m : ℕ) (hm_pos : 1 ≤ m) (hm_le : m ≤ r),
              ∃ (Dm : FullBinaryCircuit (t * r))
                (hdm : Dm.numGates + 1 = Ck.numGates + 2 * m)
                (wOr : Fin (t * r + Dm.numGates)),
                (∀ (x : Fin (t * r) → ZMod 2) (w : Fin (t * r + Ck.numGates)),
                  Dm.wireEval x ⟨w.val, by omega⟩ = Ck.wireEval x w) ∧
                (∀ x : Fin (t * r) → ZMod 2,
                  Dm.wireEval x wOr =
                    if ∃ (j : ℕ) (hj : j < m),
                        M.evalOut x ⟨k * r + j, by
                          calc
                            k * r + j < k * r + r := by omega
                            _ = (k + 1) * r := by ring
                            _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩ ≠
                        M.evalOut x ⟨(k + 1) * r + j, by
                          calc
                            (k + 1) * r + j < (k + 1) * r + r := by omega
                            _ = (k + 2) * r := by ring
                            _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩
                    then 1 else 0) := by
          intro m
          induction m with
          | zero => intro h1; omega
          | succ j ih_m =>
              intro _ hj_le
              have hij1 : k * r + j < t * r := by
                calc
                  k * r + j < k * r + r := by omega
                  _ = (k + 1) * r := by ring
                  _ ≤ t * r := Nat.mul_le_mul_right r (by omega)
              have hij2 : (k + 1) * r + j < t * r := by
                calc
                  (k + 1) * r + j < (k + 1) * r + r := by omega
                  _ = (k + 2) * r := by ring
                  _ ≤ t * r := Nat.mul_le_mul_right r (by omega)
              by_cases hj0 : j = 0
              · subst hj0
                let wA : Fin (t * r + Ck.numGates) := ⟨t * r + M.numGates + (k * r + 0), by omega⟩
                let wB : Fin (t * r + Ck.numGates) := ⟨t * r + M.numGates + ((k + 1) * r + 0), by omega⟩
                let D1 := appendTopGate Ck (fun a b => a + b) wA wB
                let wOut1 : Fin (t * r + D1.numGates) :=
                  ⟨t * r + Ck.numGates, by simp [D1]⟩
                refine ⟨D1, by simp [D1], wOut1,
                  fun x w => appendTopGate_wireEval_old Ck _ _ _ x w, fun x => ?_⟩
                have hwev : D1.wireEval x wOut1 = D1.eval x := by
                  dsimp [D1, appendTopGate, FullBinaryCircuit.eval, wOut1]; simp
                rw [hwev, appendTopGate_eval]
                have hA : Ck.wireEval x wA = M.evalOut x ⟨k * r + 0, hij1⟩ := by
                  rw [hold_k x ⟨t * r + M.numGates + (k * r + 0), by omega⟩]
                  exact (hsem0 x).2 (k * r + 0) hij1
                have hB : Ck.wireEval x wB = M.evalOut x ⟨(k + 1) * r + 0, hij2⟩ := by
                  rw [hold_k x ⟨t * r + M.numGates + ((k + 1) * r + 0), by omega⟩]
                  exact (hsem0 x).2 ((k + 1) * r + 0) hij2
                rw [hA, hB]
                have hex_iff :
                    (∃ (j' : ℕ) (hj' : j' < 1),
                      M.evalOut x ⟨k * r + j', by
                        calc
                          k * r + j' < k * r + r := by omega
                          _ = (k + 1) * r := by ring
                          _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩ ≠
                        M.evalOut x ⟨(k + 1) * r + j', by
                          calc
                            (k + 1) * r + j' < (k + 1) * r + r := by omega
                            _ = (k + 2) * r := by ring
                            _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩) ↔
                    M.evalOut x ⟨k * r + 0, hij1⟩ ≠ M.evalOut x ⟨(k + 1) * r + 0, hij2⟩ := by
                  constructor
                  · rintro ⟨j', hj', hne⟩
                    have hj'0 : j' = 0 := by omega
                    subst hj'0; exact hne
                  · intro hne; exact ⟨0, by omega, hne⟩
                simp only [hex_iff]
                rcases zmod_two_eq_zero_or_one (M.evalOut x ⟨k * r + 0, hij1⟩) with ha | ha <;>
                  rcases zmod_two_eq_zero_or_one (M.evalOut x ⟨(k + 1) * r + 0, hij2⟩) with hb | hb <;>
                  rw [ha, hb] <;> decide
              · have hj_pos : 1 ≤ j := by omega
                rcases ih_m hj_pos (Nat.le_of_succ_le hj_le) with
                  ⟨Dj, hgj, wPrev, hold_j, heval_j⟩
                let wA : Fin (t * r + Dj.numGates) := ⟨t * r + M.numGates + (k * r + j), by omega⟩
                let wB : Fin (t * r + Dj.numGates) := ⟨t * r + M.numGates + ((k + 1) * r + j), by omega⟩
                let Dxor := appendTopGate Dj (fun a b => a + b) wA wB
                let wPrevX : Fin (t * r + Dxor.numGates) :=
                  ⟨wPrev.val, by simp [Dxor]; omega⟩
                let wXorX : Fin (t * r + Dxor.numGates) :=
                  ⟨t * r + Dj.numGates, by simp [Dxor]⟩
                let Dor := appendTopGate Dxor (fun a b => a + b + a * b) wPrevX wXorX
                let wOutOr : Fin (t * r + Dor.numGates) :=
                  ⟨t * r + Dxor.numGates, by simp [Dor]⟩
                refine ⟨Dor, by simp [Dor, Dxor]; omega, wOutOr, fun x w => ?_, fun x => ?_⟩
                · have h1 := appendTopGate_wireEval_old Dxor (fun a b => a + b + a * b)
                    wPrevX wXorX x ⟨w.val, by simp [Dxor]; omega⟩
                  have h2 := appendTopGate_wireEval_old Dj (fun a b => a + b)
                    wA wB x ⟨w.val, by omega⟩
                  dsimp only [Dor]
                  rw [h1]
                  dsimp only [Dxor]
                  rw [h2]
                  exact hold_j x w
                · have hwev : Dor.wireEval x wOutOr = Dor.eval x := by
                    dsimp [Dor, appendTopGate, FullBinaryCircuit.eval, wOutOr]; simp
                  rw [hwev, appendTopGate_eval]
                  have hprev_val : Dxor.wireEval x wPrevX = Dj.wireEval x wPrev :=
                    appendTopGate_wireEval_old Dj _ _ _ x wPrev
                  have hxor_val : Dxor.wireEval x wXorX =
                      M.evalOut x ⟨k * r + j, hij1⟩ + M.evalOut x ⟨(k + 1) * r + j, hij2⟩ := by
                    have hxe : Dxor.wireEval x wXorX = Dxor.eval x := by
                      dsimp [Dxor, appendTopGate, FullBinaryCircuit.eval, wXorX]; simp
                    rw [hxe, appendTopGate_eval]
                    have hA : Dj.wireEval x wA = M.evalOut x ⟨k * r + j, hij1⟩ := by
                      rw [hold_j x ⟨t * r + M.numGates + (k * r + j), by omega⟩,
                        hold_k x ⟨t * r + M.numGates + (k * r + j), by omega⟩]
                      exact (hsem0 x).2 (k * r + j) hij1
                    have hB : Dj.wireEval x wB = M.evalOut x ⟨(k + 1) * r + j, hij2⟩ := by
                      rw [hold_j x ⟨t * r + M.numGates + ((k + 1) * r + j), by omega⟩,
                        hold_k x ⟨t * r + M.numGates + ((k + 1) * r + j), by omega⟩]
                      exact (hsem0 x).2 ((k + 1) * r + j) hij2
                    rw [hA, hB]
                  rw [hprev_val, hxor_val, heval_j x]
                  have hex_split :
                      (∃ (j' : ℕ) (hj' : j' < j + 1),
                        M.evalOut x ⟨k * r + j', by
                          calc
                            k * r + j' < k * r + r := by omega
                            _ = (k + 1) * r := by ring
                            _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩ ≠
                          M.evalOut x ⟨(k + 1) * r + j', by
                            calc
                              (k + 1) * r + j' < (k + 1) * r + r := by omega
                              _ = (k + 2) * r := by ring
                              _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩) ↔
                      ((∃ (j' : ℕ) (hj' : j' < j),
                        M.evalOut x ⟨k * r + j', by
                          calc
                            k * r + j' < k * r + r := by omega
                            _ = (k + 1) * r := by ring
                            _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩ ≠
                          M.evalOut x ⟨(k + 1) * r + j', by
                            calc
                              (k + 1) * r + j' < (k + 1) * r + r := by omega
                              _ = (k + 2) * r := by ring
                              _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩) ∨
                        M.evalOut x ⟨k * r + j, hij1⟩ ≠ M.evalOut x ⟨(k + 1) * r + j, hij2⟩) := by
                    constructor
                    · rintro ⟨j', hj', hne⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | hjeq
                      · exact Or.inl ⟨j', hlt, hne⟩
                      · subst hjeq; exact Or.inr hne
                    · rintro (⟨j', hj', hne⟩ | hne)
                      · exact ⟨j', Nat.lt_succ_of_lt hj', hne⟩
                      · exact ⟨j, Nat.lt_succ_self j, hne⟩
                  simp only [hex_split]
                  by_cases hprev_prop :
                      ∃ (j' : ℕ) (hj' : j' < j),
                        M.evalOut x ⟨k * r + j', by
                          calc
                            k * r + j' < k * r + r := by omega
                            _ = (k + 1) * r := by ring
                            _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩ ≠
                          M.evalOut x ⟨(k + 1) * r + j', by
                            calc
                              (k + 1) * r + j' < (k + 1) * r + r := by omega
                              _ = (k + 2) * r := by ring
                              _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩
                  · simp only [hprev_prop, true_or, ↓reduceIte]
                    rcases zmod_two_eq_zero_or_one
                      (M.evalOut x ⟨k * r + j, hij1⟩ + M.evalOut x ⟨(k + 1) * r + j, hij2⟩) with
                      hz | hz <;> rw [hz] <;> decide
                  · simp only [hprev_prop, false_or, ↓reduceIte]
                    rcases zmod_two_eq_zero_or_one (M.evalOut x ⟨k * r + j, hij1⟩) with ha | ha <;>
                      rcases zmod_two_eq_zero_or_one (M.evalOut x ⟨(k + 1) * r + j, hij2⟩) with
                        hb | hb <;> rw [ha, hb] <;> decide
        rcases hor r hr le_rfl with ⟨Dr, hgr, wOr, hold_r, heval_r⟩
        let wAccR : Fin (t * r + Dr.numGates) := ⟨wAcc.val, by omega⟩
        let Cnext := appendTopGate Dr (fun a b => a * b) wAccR wOr
        let wAccNext : Fin (t * r + Cnext.numGates) :=
          ⟨t * r + Dr.numGates, by simp [Cnext]⟩
        refine ⟨Cnext, by
            have hmul : 2 * (k + 1) * r = 2 * k * r + 2 * r := by ring
            simp [Cnext]; omega,
          wAccNext, fun x w => ?_, fun x => ?_⟩
        · have h1 := appendTopGate_wireEval_old Dr (fun a b => a * b) wAccR wOr x
            ⟨w.val, by omega⟩
          dsimp only [Cnext]
          rw [h1, hold_r x ⟨w.val, by omega⟩, hold_k x w]
        · have hwev : Cnext.eval x = Cnext.wireEval x wAccNext := by
            dsimp [Cnext, appendTopGate, FullBinaryCircuit.eval, wAccNext]; simp
          refine ⟨hwev, ?_⟩
          rw [← hwev, appendTopGate_eval]
          have hacc_val : Dr.wireEval x wAccR = Ck.wireEval x wAcc := hold_r x wAcc
          rw [hacc_val, (heval_k x).2, heval_r x]
          have hblock_neq_iff :
              (∃ (j : ℕ) (hj : j < r),
                M.evalOut x ⟨k * r + j, by
                  calc
                    k * r + j < k * r + r := by omega
                    _ = (k + 1) * r := by ring
                    _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩ ≠
                  M.evalOut x ⟨(k + 1) * r + j, by
                    calc
                      (k + 1) * r + j < (k + 1) * r + r := by omega
                      _ = (k + 2) * r := by ring
                      _ ≤ t * r := Nat.mul_le_mul_right r (by omega)⟩) ↔
              elementBlock (M.evalOut x) ⟨k, by omega⟩ ≠
                elementBlock (M.evalOut x) ⟨k + 1, by omega⟩ := by
            constructor
            · rintro ⟨j, hj, hne⟩ hblk
              have hv := congrFun hblk ⟨j, hj⟩
              exact hne hv
            · intro hne_blk
              by_contra hnot
              apply hne_blk
              ext ⟨j, hj⟩
              by_contra hne_j
              exact hnot ⟨j, hj, hne_j⟩
          simp only [hblock_neq_iff]
          have hall_split :
              (∀ k' : ℕ, (hk' : k' < k + 1) →
                elementBlock (M.evalOut x) ⟨k', by omega⟩ ≠
                  elementBlock (M.evalOut x) ⟨k' + 1, by omega⟩) ↔
              ((∀ k' : ℕ, (hk' : k' < k) →
                elementBlock (M.evalOut x) ⟨k', by omega⟩ ≠
                  elementBlock (M.evalOut x) ⟨k' + 1, by omega⟩) ∧
                elementBlock (M.evalOut x) ⟨k, by omega⟩ ≠
                  elementBlock (M.evalOut x) ⟨k + 1, by omega⟩) := by
            constructor
            · intro hall
              exact ⟨fun k' hk' => hall k' (Nat.lt_succ_of_lt hk'),
                hall k (Nat.lt_succ_self k)⟩
            · rintro ⟨hprev, hlast⟩ k' hk'
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | hkeq
              · exact hprev k' hlt
              · subst hkeq; exact hlast
          simp only [hall_split]
          by_cases hp1 :
              ∀ k' : ℕ, (hk' : k' < k) →
                elementBlock (M.evalOut x) ⟨k', by omega⟩ ≠
                  elementBlock (M.evalOut x) ⟨k' + 1, by omega⟩ <;>
            by_cases hp2 :
              elementBlock (M.evalOut x) ⟨k, by omega⟩ ≠
                elementBlock (M.evalOut x) ⟨k + 1, by omega⟩ <;>
            simp [hp1, hp2]
  rcases hpair (t - 1) le_rfl with ⟨Cfin, hg_fin, wFin, _, heval_fin⟩
  have hgates_bound : Cfin.numGates ≤ M.numGates + 4 * (t * r) := by
    have hmul : 2 * (t - 1) * r + 2 * r = 2 * (t * r) := by
      have ht1 : (t - 1) + 1 = t := by omega
      calc
        2 * (t - 1) * r + 2 * r = 2 * ((t - 1 + 1) * r) := by ring
        _ = 2 * (t * r) := by rw [ht1]
    omega
  refine ⟨Cfin, hgates_bound, fun x => ?_⟩
  rw [(heval_fin x).1, (heval_fin x).2]
  unfold elementDistinctness
  have hiff := hsort x
  have hcond_iff :
      (∀ k : ℕ, (hk : k < t - 1) →
        elementBlock (M.evalOut x) ⟨k, by omega⟩ ≠
          elementBlock (M.evalOut x) ⟨k + 1, by omega⟩) ↔
      (∀ k : ℕ, (hk : k + 1 < t) →
        elementBlock (M.evalOut x) ⟨k, by omega⟩ ≠
          elementBlock (M.evalOut x) ⟨k + 1, hk⟩) := by
    constructor
    · intro h1 k hk
      exact h1 k (by omega)
    · intro h2 k hk
      exact h2 k (by omega)
  simp only [hcond_iff, ← hiff]

/-- **Non-Weakening Superlinear Lower-Bound Transfer to Block Sorting Circuits**:
Under the OpenAI / Robin trivalent vertex bound `(t * r) * B < 3 * V + 3 * (t * r)` for
`elementDistinctness t r` (`2 ≤ t`, `1 ≤ r`, `t ≤ 2 ^ r`), every multi-output block-sorting circuit
`M : MultiOutputBinaryCircuit (t * r) (t * r)` over `B₂` satisfies
`(t * r) * B < 6 * M.numGates + 24 * (t * r) + 3`. -/
theorem six_mul_sorting_gates_gt_of_elementDistinctness_trivalent_bound
    (R : Type*) [CommRing R] {t r B : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hcap : t ≤ 2 ^ r)
    (M : MultiOutputBinaryCircuit (t * r) (t * r))
    (hsort : IsBlockSortingCircuit M)
    (htriv : ∀ TN : TrivalentTensorNetwork R (t * r),
      (∀ x : Fin (t * r) → Bool,
        TN.contract x = if elementDistinctness t r (boolVecToZMod x) = 1 then (1 : R) else 0) →
      (t * r) * B < 3 * TN.nodes.card + 3 * (t * r)) :
    (t * r) * B < 6 * M.numGates + 24 * (t * r) + 3 := by
  rcases elementDistinctness_from_sorting_exists ht hr M hsort with ⟨C, hgates, hcomp⟩
  have hlb := six_mul_gates_add_three_gt_of_elementDistinctness_trivalent_bound R ht hr hcap C hcomp htriv
  omega

/-! ## Section G: Doubly-Exponential Anti-Largeness Evading Razborov–Rudich Natural Proofs -/

/-- Set of inputs `x : Fin (t * r) → ZMod 2` (`2 ≤ t`) whose first two `r`-bit blocks collide
(`elementBlock x 0 = elementBlock x 1`). -/
def firstPairCollisionInputs (t r : ℕ) (ht : 2 ≤ t) : Finset (Fin (t * r) → ZMod 2) :=
  Finset.univ.filter fun x =>
    elementBlock x ⟨0, by omega⟩ = elementBlock x ⟨1, by omega⟩

/-- Exact cardinality `|firstPairCollisionInputs t r| = 2 ^ ((t - 1) * r)`. -/
lemma card_firstPairCollisionInputs (t r : ℕ) (ht : 2 ≤ t) :
    (firstPairCollisionInputs t r ht).card = 2 ^ ((t - 1) * r) := by
  have hmul_id : (t - 1) * r + r = t * r := by
    have ht1 : (t - 1) + 1 = t := by omega
    calc
      (t - 1) * r + r = ((t - 1) + 1) * r := by ring
      _ = t * r := by rw [ht1]
  have hr_le : r ≤ (t - 1) * r := by
    have h1 : 1 ≤ t - 1 := by omega
    simpa using Nat.mul_le_mul_right r h1
  let bij : (Fin ((t - 1) * r) → ZMod 2) ≃ ↥(firstPairCollisionInputs t r ht) :=
    { toFun := fun y =>
        ⟨fun i =>
          if hi : i.val < r then y ⟨i.val, by omega⟩
          else y ⟨i.val - r, by omega⟩, by
          simp only [firstPairCollisionInputs, Finset.mem_filter, Finset.mem_univ, true_and]
          ext j
          dsimp [elementBlock]
          have hj_lt : 0 * r + j.val < r := by simp [j.isLt]
          have hj_nlt : ¬ (1 * r + j.val < r) := by omega
          simp only [hj_lt, hj_nlt, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          omega⟩
      invFun := fun x => fun k => x.val ⟨k.val + r, by omega⟩
      left_inv := fun y => by
        ext k
        have hnlt : ¬ (k.val + r < r) := by omega
        simp only [hnlt, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp
        omega
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        by_cases hi : i.val < r
        · simp only [hi, ↓reduceDIte]
          simp only [firstPairCollisionInputs, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          have hj := congrFun hx ⟨i.val, hi⟩
          dsimp [elementBlock] at hj
          have h1 : (⟨1 * r + i.val, by omega⟩ : Fin (t * r)) = ⟨i.val + r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h0 : (⟨0 * r + i.val, by omega⟩ : Fin (t * r)) = i :=
            Fin.ext (by dsimp; omega)
          rw [h0, h1] at hj
          exact hj.symm
        · simp only [hi, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          omega }
  have hcard_type : Fintype.card ↥(firstPairCollisionInputs t r ht) =
      Fintype.card (Fin ((t - 1) * r) → ZMod 2) := Fintype.card_congr bij.symm
  rw [← Fintype.card_coe, hcard_type]
  simp

/-- Combinatorial property `CollisionVanishingProperty t r ht` consisting of all Boolean functions
`f : (Fin (t * r) → ZMod 2) → ZMod 2` vanishing whenever the first two `r`-bit blocks collide. -/
def CollisionVanishingProperty (t r : ℕ) (ht : 2 ≤ t) :
    Finset ((Fin (t * r) → ZMod 2) → ZMod 2) :=
  Finset.univ.filter fun f => ∀ x ∈ firstPairCollisionInputs t r ht, f x = 0

/-- `elementDistinctness t r` belongs to `CollisionVanishingProperty t r ht` (`2 ≤ t`). -/
lemma elementDistinctness_mem_collisionVanishing (t r : ℕ) (ht : 2 ≤ t) :
    elementDistinctness t r ∈ CollisionVanishingProperty t r ht := by
  simp only [CollisionVanishingProperty, firstPairCollisionInputs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  intro x hcol
  have hnot : ¬ (∀ a b : Fin t, elementBlock x a = elementBlock x b → a = b) := by
    intro hall
    have heq := hall ⟨0, by omega⟩ ⟨1, by omega⟩ hcol
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  unfold elementDistinctness
  simp [hnot]

/-- **Doubly-Exponential Anti-Largeness Theorem Evading Razborov–Rudich Natural Proofs**:
The exact truth-table count of `CollisionVanishingProperty t r ht` (`2 ≤ t`) satisfies
`|CollisionVanishingProperty t r ht| * 2 ^ (2 ^ ((t - 1) * r)) = 2 ^ (2 ^ (t * r))`
(density `2 ^ (- 2 ^ ((t - 1) * r)) ≤ 2 ^ (- 2 ^ (N / 2))` for `N = t * r`), strictly violating
the `2 ^ (- N ^ O(1))` Largeness requirement of Razborov–Rudich Natural Proofs. -/
theorem card_collisionVanishingProperty_mul_two_pow (t r : ℕ) (ht : 2 ≤ t) :
    (CollisionVanishingProperty t r ht).card * 2 ^ (2 ^ ((t - 1) * r)) =
      2 ^ (2 ^ (t * r)) := by
  let Cset := firstPairCollisionInputs t r ht
  let Rset := (Finset.univ : Finset (Fin (t * r) → ZMod 2)) \ Cset
  have hC_card : Cset.card = 2 ^ ((t - 1) * r) := card_firstPairCollisionInputs t r ht
  have huniv_card : (Finset.univ : Finset (Fin (t * r) → ZMod 2)).card = 2 ^ (t * r) := by
    simp [Fintype.card_pi]
  have hC_le : Cset.card ≤ 2 ^ (t * r) := by
    rw [← huniv_card]
    exact Finset.card_le_univ Cset
  have hR_card : Rset.card = 2 ^ (t * r) - 2 ^ ((t - 1) * r) := by
    dsimp [Rset]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv_card, hC_card]
  let bij : ↥(CollisionVanishingProperty t r ht) ≃ (↥Rset → ZMod 2) :=
    { toFun := fun f x => f.val x.val
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ Rset then g ⟨x, hx⟩ else 0, by
          simp only [CollisionVanishingProperty, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hxC
          have hx_not_R : x ∉ Rset := fun hxR => (Finset.mem_sdiff.mp hxR).2 hxC
          simp [hx_not_R]⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        ext x
        dsimp only
        by_cases hxR : x ∈ Rset
        · simp [hxR]
        · simp only [hxR, ↓reduceDIte]
          have hxC : x ∈ Cset := by
            by_contra hnotC
            exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnotC⟩)
          simp only [CollisionVanishingProperty, Finset.mem_filter, Finset.mem_univ,
            true_and] at hf
          exact (hf x hxC).symm
      right_inv := fun g => by
        ext ⟨x, hxR⟩
        simp [hxR] }
  have hcard_prop : (CollisionVanishingProperty t r ht).card = 2 ^ Rset.card := by
    have hc : Fintype.card ↥(CollisionVanishingProperty t r ht) =
        Fintype.card (↥Rset → ZMod 2) := Fintype.card_congr bij
    rw [← Fintype.card_coe, hc]
    simp
  rw [hcard_prop, hR_card, ← pow_add]
  congr 1
  rw [← hC_card]
  omega

end TruthMines.PvsNPCircuitReductions

