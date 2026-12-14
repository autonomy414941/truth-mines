import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.SnarkGraph

/-!
# Strict Snark Definitions, Gadget Cut-Mask Bounds, and Cyclic Ring Transitions

Core definitions (`HasClosedTrailOfLength`, `HasGirthAtLeast`, `ContainsCycleIn`,
`IsCyclicallyKEdgeConnected`, `IsStrictSnark` per Fiol–Mazzuoccolo–Steffen 2018 §1.1) together with
decidable gadget cut-mask inequalities on `X` (`8` vertices) and `C` (`9` vertices) and the
`ZMod L` cyclic transition lower bound used in `SnarkCyclicFourConn.lean`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Girth, Cyclic `k`-Edge-Connectivity, and Strict Snark Definitions -/

/-- `G` contains a closed distinct-edge trail of length `m ≥ 1` (`m = 1` captures self-loops,
`m = 2` captures parallel edge pairs, and `m ≥ 3` captures `m`-cycles and closed trails). -/
def HasClosedTrailOfLength {V E : Type} (G : OrientedGraph V E) (m : ℕ) : Prop :=
  ∃ (_ : NeZero m) (v : ZMod m → V) (cEdge : ZMod m → E),
    Function.Injective cEdge ∧
    ∀ j : ZMod m,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)

/-- `G` has **girth at least `g`**: `G` contains no closed distinct-edge trail (hence no loop,
parallel edge pair, or simple cycle) of length `1 ≤ m < g`. -/
def HasGirthAtLeast {V E : Type} (G : OrientedGraph V E) (g : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < g → ¬ HasClosedTrailOfLength G m

/-- The induced subgraph `G[S]` on `S ⊆ V` contains a cycle (a closed distinct-edge trail of length
`m ≥ 1` whose vertices all belong to `S`). -/
def ContainsCycleIn {V E : Type} (G : OrientedGraph V E) (S : Finset V) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (v : ZMod m → V) (cEdge : ZMod m → E),
    1 ≤ m ∧
    (∀ j : ZMod m, v j ∈ S) ∧
    Function.Injective cEdge ∧
    ∀ j : ZMod m,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)

/-- `G` is **cyclically `k`-edge-connected**: every cycle-separating cut `(S, V \ S)` (where both
`G[S]` and `G[V \ S]` contain cycles) satisfies `k ≤ (cutEdges G S).card`. -/
def IsCyclicallyKEdgeConnected {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∀ S : Finset V,
    ContainsCycleIn G S → ContainsCycleIn G (Finset.univ \ S) →
    k ≤ (cutEdges G S).card

/-- `G` is a **strict snark** in the sense of Fiol–Mazzuoccolo–Steffen (2018, §1.1): a connected,
`3`-edge-connected, loopless cubic graph that is cyclically `4`-edge-connected, has girth at least
`5`, and is class `2` (`¬ HasNowhereZeroIntFlow G 4`). -/
def IsStrictSnark {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : Prop :=
  IsLooplessCubic G ∧
  (∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (cutEdges G S).card) ∧
  IsCyclicallyKEdgeConnected G 4 ∧
  HasGirthAtLeast G 5 ∧
  ¬ HasNowhereZeroIntFlow G 4

/-! ### Fast Gadget Cut-Mask Bounds and `ZMod L` Cyclic Transition Lemma -/

def b2n (x : Bool) : ℕ := if x then 1 else 0

lemma b2n_le_one (x : Bool) : b2n x ≤ 1 := by
  cases x <;> decide

def xMaskFast (m0 m1 m2 m3 m4 m5 m6 m7 : Bool) : ℕ :=
  b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 + b2n m6 + b2n m7

def xTermFast (m0 m3 m5 m6 : Bool) : ℕ :=
  b2n m0 + b2n m3 + b2n m5 + b2n m6

def xCutFast (m0 m1 m2 m3 m4 m5 m6 m7 : Bool) : ℕ :=
  b2n (m0 != m1) + b2n (m1 != m2) + b2n (m2 != m3) + b2n (m0 != m4) + b2n (m1 != m5) +
  b2n (m2 != m6) + b2n (m3 != m7) + b2n (m5 != m7) + b2n (m7 != m4) + b2n (m4 != m6)

def cMaskFast (m0 m1 m2 m3 m4 m5 m6 m7 m8 : Bool) : ℕ :=
  b2n m0 + b2n m1 + b2n m2 + b2n m3 + b2n m4 + b2n m5 + b2n m6 + b2n m7 + b2n m8

def cTermFast (m0 m3 m5 m6 m8 : Bool) : ℕ :=
  b2n m0 + b2n m3 + b2n m5 + b2n m6 + b2n m8

def cCutFast (m0 m1 m2 m3 m4 m5 m6 m7 m8 : Bool) : ℕ :=
  b2n (m0 != m1) + b2n (m1 != m8) + b2n (m8 != m2) + b2n (m2 != m3) + b2n (m0 != m4) +
  b2n (m1 != m5) + b2n (m2 != m6) + b2n (m3 != m7) + b2n (m5 != m7) + b2n (m7 != m4) +
  b2n (m4 != m6)

lemma xCutFast_ge_two_of_mixed :
    ∀ m0 m1 m2 m3 m4 m5 m6 m7 : Bool,
      0 < xMaskFast m0 m1 m2 m3 m4 m5 m6 m7 →
      xMaskFast m0 m1 m2 m3 m4 m5 m6 m7 < 8 →
      2 ≤ xCutFast m0 m1 m2 m3 m4 m5 m6 m7 := by
  decide

lemma cCutFast_ge_two_of_mixed :
    ∀ m0 m1 m2 m3 m4 m5 m6 m7 m8 : Bool,
      0 < cMaskFast m0 m1 m2 m3 m4 m5 m6 m7 m8 →
      cMaskFast m0 m1 m2 m3 m4 m5 m6 m7 m8 < 9 →
      2 ≤ cCutFast m0 m1 m2 m3 m4 m5 m6 m7 m8 := by
  decide

lemma xMaskFast_le_one_of_isolated_cut_le_three :
    ∀ m0 m1 m2 m3 m4 m5 m6 m7 : Bool,
      xCutFast m0 m1 m2 m3 m4 m5 m6 m7 + xTermFast m0 m3 m5 m6 ≤ 3 →
      xMaskFast m0 m1 m2 m3 m4 m5 m6 m7 ≤ 1 := by
  decide

lemma cMaskFast_le_one_of_isolated_cut_le_three :
    ∀ m0 m1 m2 m3 m4 m5 m6 m7 m8 : Bool,
      cCutFast m0 m1 m2 m3 m4 m5 m6 m7 m8 + cTermFast m0 m3 m5 m6 m8 ≤ 3 →
      cMaskFast m0 m1 m2 m3 m4 m5 m6 m7 m8 ≤ 1 := by
  decide

def xMaskCard (m : Fin 8 → Bool) : ℕ :=
  ∑ v : Fin 8, b2n (m v)

def cMaskCard (m : Fin 9 → Bool) : ℕ :=
  ∑ v : Fin 9, b2n (m v)

def xIntCutCard (m : Fin 8 → Bool) : ℕ :=
  ∑ e : Fin 10, b2n (m (xSrc e) != m (xDst e))

def cIntCutCard (m : Fin 9 → Bool) : ℕ :=
  ∑ e : Fin 11, b2n (m (cSrc e) != m (cDst e))

lemma xMaskCard_eq (m : Fin 8 → Bool) :
    xMaskCard m = xMaskFast (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
  dsimp [xMaskCard, xMaskFast]
  rw [Fin.sum_univ_eight]

lemma cMaskCard_eq (m : Fin 9 → Bool) :
    cMaskCard m = cMaskFast (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) := by
  dsimp [cMaskCard, cMaskFast]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

lemma xIntCutCard_eq (m : Fin 8 → Bool) :
    xIntCutCard m = xCutFast (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
  dsimp [xIntCutCard, xCutFast]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  dsimp [xSrc, xDst]
  ac_rfl

lemma cIntCutCard_eq (m : Fin 9 → Bool) :
    cIntCutCard m = cCutFast (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) := by
  dsimp [cIntCutCard, cCutFast]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  dsimp [cSrc, cDst]
  ac_rfl

lemma xMaskCard_eq_eight_iff (m : Fin 8 → Bool) :
    xMaskCard m = 8 ↔ ∀ v : Fin 8, m v = true := by
  constructor
  · intro h8 v
    by_contra hnot
    have hfalse : m v = false := by cases hx : m v <;> simp_all
    dsimp [xMaskCard] at h8
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h8
    have hrest : ∑ x ∈ Finset.univ.erase v, b2n (m x) ≤ 7 := by
      calc
        ∑ x ∈ Finset.univ.erase v, b2n (m x)
          ≤ ∑ _x ∈ Finset.univ.erase v, 1 := Finset.sum_le_sum fun w _ => b2n_le_one (m w)
        _ = 7 := by simp
    have hv0 : b2n (m v) = 0 := by simp [hfalse, b2n]
    omega
  · intro hall
    dsimp [xMaskCard]; simp [hall, b2n]

lemma cMaskCard_eq_nine_iff (m : Fin 9 → Bool) :
    cMaskCard m = 9 ↔ ∀ v : Fin 9, m v = true := by
  constructor
  · intro h9 v
    by_contra hnot
    have hfalse : m v = false := by cases hx : m v <;> simp_all
    dsimp [cMaskCard] at h9
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h9
    have hrest : ∑ x ∈ Finset.univ.erase v, b2n (m x) ≤ 8 := by
      calc
        ∑ x ∈ Finset.univ.erase v, b2n (m x)
          ≤ ∑ _x ∈ Finset.univ.erase v, 1 := Finset.sum_le_sum fun w _ => b2n_le_one (m w)
        _ = 8 := by simp
    have hv0 : b2n (m v) = 0 := by simp [hfalse, b2n]
    omega
  · intro hall
    dsimp [cMaskCard]; simp [hall, b2n]

lemma xMaskCard_eq_zero_iff (m : Fin 8 → Bool) :
    xMaskCard m = 0 ↔ ∀ v : Fin 8, m v = false := by
  constructor
  · intro h0 v
    by_contra hnot
    have htrue : m v = true := by cases hx : m v <;> simp_all
    have hle : b2n (m v) ≤ xMaskCard m :=
      Finset.single_le_sum (f := fun w => b2n (m w))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have hv1 : b2n (m v) = 1 := by simp [htrue, b2n]
    omega
  · intro hall; dsimp [xMaskCard]; simp [hall, b2n]

lemma cMaskCard_eq_zero_iff (m : Fin 9 → Bool) :
    cMaskCard m = 0 ↔ ∀ v : Fin 9, m v = false := by
  constructor
  · intro h0 v
    by_contra hnot
    have htrue : m v = true := by cases hx : m v <;> simp_all
    have hle : b2n (m v) ≤ cMaskCard m :=
      Finset.single_le_sum (f := fun w => b2n (m w))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have hv1 : b2n (m v) = 1 := by simp [htrue, b2n]
    omega
  · intro hall; dsimp [cMaskCard]; simp [hall, b2n]

lemma two_le_transitions_of_nonconst {L : ℕ} (hL : 2 ≤ L) [NeZero L]
    (P : ZMod L → Bool) {a b : ZMod L} (hab : P a ≠ P b) :
    2 ≤ ((Finset.univ : Finset (ZMod L)).filter (fun r => P r ≠ P (r + 1))).card := by
  let Trans : Finset (ZMod L) := Finset.univ.filter (fun r => P r ≠ P (r + 1))
  change 2 ≤ Trans.card
  have hconst_walk : ∀ (r₀ : ZMod L) (k : ℕ),
      (∀ s < k, r₀ + (s : ZMod L) ∉ Trans) → P (r₀ + (k : ZMod L)) = P r₀ := by
    intro r₀ k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hno
      have hk_prev := ih (fun s hs => hno s (Nat.lt_succ_of_lt hs))
      have hk_not : r₀ + (k : ZMod L) ∉ Trans := hno k (Nat.lt_succ_self k)
      have hstep_eq : P (r₀ + (k : ZMod L)) = P (r₀ + (k : ZMod L) + 1) := by
        by_contra hne
        exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hcast : r₀ + ((k + 1 : ℕ) : ZMod L) = r₀ + (k : ZMod L) + 1 := by
        push_cast; ring
      rw [hcast, ← hstep_eq, hk_prev]
  by_contra hlt2
  have h01 : Trans.card = 0 ∨ Trans.card = 1 := by omega
  rcases h01 with h0 | h1
  · have hemp : Trans = ∅ := Finset.card_eq_zero.mp h0
    have hall : ∀ x : ZMod L, P x = P 0 := by
      intro x
      have hx := hconst_walk 0 x.val (fun s _ => by simp [hemp])
      simpa [ZMod.natCast_zmod_val] using hx
    exact hab ((hall a).trans (hall b).symm)
  · rcases Finset.card_eq_one.mp h1 with ⟨r₁, hr₁⟩
    have hr₁_mem : r₁ ∈ Trans := hr₁ ▸ Finset.mem_singleton_self r₁
    have hr₁_ne : P r₁ ≠ P (r₁ + 1) := (Finset.mem_filter.mp hr₁_mem).2
    have hno_hit : ∀ s < L - 1, (r₁ + 1) + (s : ZMod L) ∉ Trans := by
      intro s hs hmem
      rw [hr₁, Finset.mem_singleton] at hmem
      have hzero : ((s + 1 : ℕ) : ZMod L) = 0 := by
        calc
          ((s + 1 : ℕ) : ZMod L) = (r₁ + 1 + (s : ZMod L)) - r₁ := by push_cast; ring
          _ = r₁ - r₁ := by rw [hmem]
          _ = 0 := sub_self r₁
      have hv := congrArg ZMod.val hzero
      have hlt_L : s + 1 < L := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_L, ZMod.val_zero] at hv
      omega
    have hwalk := hconst_walk (r₁ + 1) (L - 1) hno_hit
    have hend : r₁ + 1 + ((L - 1 : ℕ) : ZMod L) = r₁ := by
      have hsumL : (1 : ZMod L) + ((L - 1 : ℕ) : ZMod L) = ((L : ℕ) : ZMod L) := by
        have hnat : 1 + (L - 1) = L := by omega
        calc
          (1 : ZMod L) + ((L - 1 : ℕ) : ZMod L) = ((1 + (L - 1) : ℕ) : ZMod L) := by push_cast; rfl
          _ = ((L : ℕ) : ZMod L) := by rw [hnat]
      calc
        r₁ + 1 + ((L - 1 : ℕ) : ZMod L) = r₁ + ((1 : ZMod L) + ((L - 1 : ℕ) : ZMod L)) := by ring
        _ = r₁ + ((L : ℕ) : ZMod L) := by rw [hsumL]
        _ = r₁ := by simp
    rw [hend] at hwalk
    exact hr₁_ne hwalk

end TruthMines.TutteFiveFlowConjecture
