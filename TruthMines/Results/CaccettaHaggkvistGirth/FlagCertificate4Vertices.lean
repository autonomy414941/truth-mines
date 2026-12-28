module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact Integer 4-Vertex Flag-Algebra Certificate for `c₃ = 43299 / 125000`

Kernel-checked finite certificate over all `3⁶ = 729` labeled oriented graphs on four vertices
establishing the pointwise upper bound and monotonicity inequality behind the unconditional
directed-triangle threshold `δ⁺(D) < (43299 / 125000) |V(D)|` (`0.346392 |V(D)|`):

* Every loopless, digon-free oriented graph on `Fin 4` is encoded without division by six edge-state
  digits `d₀, …, d₅ ∈ {0, 1, 2}` (`0` = non-edge, `1` = forward arc `i → j`, `2` = backward arc
  `j → i` for `i < j`).
* On every triangle-free configuration `(d₀, …, d₅)`, the symmetrized four-tuple combination at
  `c⋆ = 43299 / 125000` (scaled by `5 · 125000² = 78125000000`) satisfies:
  1. `scaledFlagCertHarmonicNat ≤ -15312500000000` (`= -196 · 5 · 125000² < 0`), and
  2. `symSlopeSum ≤ 0` (so the combination is non-increasing for all `c₀ ≥ 8661 / 25000`).
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth

/-- State in `{0, 1, 2}` of an ordered vertex pair `(x, y)` in a loopless, digon-free digraph:
`1` if `x → y`, `2` if `y → x`, and `0` if nonadjacent. -/
def pairStateNat (adj : Nat → Nat → Bool) (x y : Nat) : Nat :=
  if adj x y then 1 else if adj y x then 2 else 0

/-- Adjacency relation on `{0, 1, 2, 3}` reconstructed from the six upper-triangular pair states
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def adjFromStatesNat (d₀ d₁ d₂ d₃ d₄ d₅ : Nat) : Nat → Nat → Bool
  | 0, 1 => d₀ == 1
  | 1, 0 => d₀ == 2
  | 0, 2 => d₁ == 1
  | 2, 0 => d₁ == 2
  | 0, 3 => d₂ == 1
  | 3, 0 => d₂ == 2
  | 1, 2 => d₃ == 1
  | 2, 1 => d₃ == 2
  | 1, 3 => d₄ == 1
  | 3, 1 => d₄ == 2
  | 2, 3 => d₅ == 1
  | 3, 2 => d₅ == 2
  | _, _ => false

private theorem pair_roundtrip_fwd {b₁ b₂ : Bool} (h : b₁ = true → b₂ = false) :
    ((if b₁ = true then 1 else if b₂ = true then 2 else 0) == 1) = b₁ := by
  cases b₁ <;> cases b₂ <;> simp_all

private theorem pair_roundtrip_bwd {b₁ b₂ : Bool} (h : b₁ = true → b₂ = false) :
    ((if b₁ = true then 1 else if b₂ = true then 2 else 0) == 2) = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

/-- Lift `adj : Fin 4 → Fin 4 → Bool` to `Nat → Nat → Bool`. -/
def liftAdj4 (adj : Fin 4 → Fin 4 → Bool) (i j : Nat) : Bool :=
  if hi : i < 4 then if hj : j < 4 then adj ⟨i, hi⟩ ⟨j, hj⟩ else false else false

theorem adjFromStatesNat_pairStateNat (adj : Fin 4 → Fin 4 → Bool)
    (hloop : ∀ i, adj i i = false)
    (hdig : ∀ i j, adj i j = true → adj j i = false) :
    ∀ i j : Fin 4,
      adjFromStatesNat
        (pairStateNat (liftAdj4 adj) 0 1) (pairStateNat (liftAdj4 adj) 0 2)
        (pairStateNat (liftAdj4 adj) 0 3) (pairStateNat (liftAdj4 adj) 1 2)
        (pairStateNat (liftAdj4 adj) 1 3) (pairStateNat (liftAdj4 adj) 2 3)
        i.val j.val = adj i j := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [adjFromStatesNat, pairStateNat, liftAdj4, Fin.zero_eta, Fin.mk_one]
    try simp only [hloop]
    try exact pair_roundtrip_fwd (hdig _ _)
    try exact pair_roundtrip_bwd (hdig _ _)

/-- Boolean check that `(a, b, c)` does not form a directed triangle under `adj`. -/
def noDirTriangleNat (adj : Nat → Nat → Bool) (a b c : Nat) : Bool :=
  !(adj a b && adj b c && adj c a)

/-- Boolean check that an oriented graph on `{0, 1, 2, 3}` has no directed triangles. -/
def isTriangleFreeNat4 (adj : Nat → Nat → Bool) : Bool :=
  noDirTriangleNat adj 0 1 2 && noDirTriangleNat adj 0 2 1 &&
  noDirTriangleNat adj 0 1 3 && noDirTriangleNat adj 0 3 1 &&
  noDirTriangleNat adj 0 2 3 && noDirTriangleNat adj 0 3 2 &&
  noDirTriangleNat adj 1 2 3 && noDirTriangleNat adj 1 3 2

theorem isTriangleFreeNat4_eq_true (adj : Nat → Nat → Bool)
    (htri : ∀ a b c : Fin 4, adj a.val b.val = true → adj b.val c.val = true →
      adj c.val a.val = false) :
    isTriangleFreeNat4 adj = true := by
  unfold isTriangleFreeNat4 noDirTriangleNat
  have hchk : ∀ a b c : Fin 4, (!(adj a.val b.val && adj b.val c.val && adj c.val a.val)) = true := by
    intro a b c
    cases hab : adj a.val b.val
    · simp
    · cases hbc : adj b.val c.val
      · simp
      · simp [htri a b c hab hbc]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hchk 0 1 2, hchk 0 2 1⟩, hchk 0 1 3⟩, hchk 0 3 1⟩,
      hchk 0 2 3⟩, hchk 0 3 2⟩, hchk 1 2 3⟩, hchk 1 3 2⟩

/-- Explicit list of all `24` permutations `(p₀, p₁, p₂, p₃)` of `{0, 1, 2, 3}`. -/
def perms4NatList : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

/-- Base-3 index in `0..8` of the extension `(u₀, u₁, u₂)` of an arc `u₀ → u₁`. -/
def kIdx9Nat (adj : Nat → Nat → Bool) (u₀ u₁ u₂ : Nat) : Nat :=
  3 * pairStateNat adj u₀ u₂ + pairStateNat adj u₁ u₂

/-- Base-3 index in `0..26` of an ordered triple `(u₀, u₁, u₂)`. -/
def t3Idx27Nat (adj : Nat → Nat → Bool) (u₀ u₁ u₂ : Nat) : Nat :=
  9 * pairStateNat adj u₀ u₁ + 3 * pairStateNat adj u₀ u₂ + pairStateNat adj u₁ u₂

/-- First integer Cauchy–Schwarz vector in `ℤ⁹` (with `0` at impossible `C₃` slot `7`). -/
def csVec1 : Nat → Int
  | 0 => -14 | 1 => 5 | 2 => 18 | 3 => 18 | 4 => 6 | 5 => -13 | 6 => 6 | 8 => 6 | _ => 0

/-- Second integer Cauchy–Schwarz vector in `ℤ⁹`. -/
def csVec2 : Nat → Int
  | 0 => -133 | 1 => 378 | 2 => -284 | 3 => 264 | 4 => -395 | 5 => 114 | 6 => -507 | 8 => 513
  | _ => 0

/-- Third integer Cauchy–Schwarz vector in `ℤ⁹`. -/
def csVec3 : Nat → Int
  | 0 => -231 | 1 => 120 | 2 => 1860 | 3 => -980 | 4 => 166 | 5 => 1101 | 6 => -1247 | 8 => 39
  | _ => 0

/-- Fourth integer Cauchy–Schwarz vector in `ℤ⁹`. -/
def csVec4 : Nat → Int
  | 0 => -3969 | 1 => -2178 | 2 => -1148 | 3 => -2565 | 4 => 581 | 5 => 387 | 6 => 1342 | 8 => 2939
  | _ => 0

/-- Integer dual multipliers `y ∈ ℤ²⁷` on out-regularity triple identities. -/
def regWeight : Nat → Int
  | 2 => -12065
  | 9 => 15460883
  | 10 => -21682637
  | 11 => 13312216
  | 12 => 12499107
  | 14 => -4311228
  | 18 => 30181883
  | 19 => 49500000
  | 20 => 12252581
  | 21 => 25920774
  | 22 => 32998373
  | 24 => -8094296
  | 26 => -3624850
  | _ => 0

def weightIndT : Int := 40885576
def weightIndV : Int := 10392317
def weightFork : Int := 1096452

/-- `c₀`-independent integer part of the certificate on a single ordered 4-tuple `(p₀, p₁, p₂, p₃)`. -/
def tupleConstTermNat (adj : Nat → Nat → Bool) (p₀ p₁ p₂ p₃ : Nat) : Int :=
  let cs : Int :=
    if adj p₀ p₁ then
      let k₁ := kIdx9Nat adj p₀ p₁ p₂
      let k₂ := kIdx9Nat adj p₀ p₁ p₃
      csVec1 k₁ * csVec1 k₂ + csVec2 k₁ * csVec2 k₂ +
        csVec3 k₁ * csVec3 k₂ + csVec4 k₁ * csVec4 k₂
    else 0
  let regB : Int :=
    if adj p₀ p₃ then regWeight (t3Idx27Nat adj p₀ p₁ p₂) else 0
  let indTA : Int :=
    if adj p₁ p₂ && adj p₁ p₀ && adj p₂ p₀ then
      if adj p₃ p₀ || adj p₃ p₁ || adj p₃ p₂ then 0
      else if adj p₀ p₃ && adj p₁ p₃ && adj p₂ p₃ then 0
      else weightIndT
    else 0
  let indVA : Int :=
    if adj p₁ p₀ && adj p₂ p₀ && !adj p₁ p₂ && !adj p₂ p₁ then
      if adj p₃ p₀ || adj p₃ p₁ || adj p₃ p₂ then 0
      else if adj p₀ p₃ && adj p₁ p₃ && adj p₂ p₃ then 0
      else weightIndV
    else 0
  let fk : Int :=
    if adj p₀ p₁ && adj p₀ p₂ && !adj p₁ p₂ && !adj p₂ p₁ then weightFork else 0
  cs + regB + indTA + indVA + fk

/-- Coefficient multiplying `c₀` on a single ordered 4-tuple `(p₀, p₁, p₂, p₃)`. -/
def tupleSlopeTermNat (adj : Nat → Nat → Bool) (p₀ p₁ p₂ p₃ : Nat) : Int :=
  let regA : Int := -regWeight (t3Idx27Nat adj p₀ p₁ p₂)
  let indTB : Int :=
    if adj p₁ p₂ && adj p₁ p₀ && adj p₂ p₀ then
      if !(adj p₃ p₀ || adj p₃ p₁ || adj p₃ p₂) && (adj p₀ p₃ && adj p₁ p₃ && adj p₂ p₃) then 0
      else -weightIndT
    else 0
  let indVB : Int :=
    if adj p₁ p₀ && adj p₂ p₀ && !adj p₁ p₂ && !adj p₂ p₁ then
      if !(adj p₃ p₀ || adj p₃ p₁ || adj p₃ p₂) && (adj p₀ p₃ && adj p₁ p₃ && adj p₂ p₃) then 0
      else -weightIndV
    else 0
  regA + indTB + indVB

/-- Symmetrized `c₀`-independent integer sum over all `24` permutations of `{0, 1, 2, 3}`. -/
def symConstSumNat (adj : Nat → Nat → Bool) : Int :=
  perms4NatList.foldl (fun acc (p₀, p₁, p₂, p₃) => acc + tupleConstTermNat adj p₀ p₁ p₂ p₃) 0

/-- Symmetrized `c₀`-slope integer sum over all `24` permutations of `{0, 1, 2, 3}`. -/
def symSlopeSumNat (adj : Nat → Nat → Bool) : Int :=
  perms4NatList.foldl (fun acc (p₀, p₁, p₂, p₃) => acc + tupleSlopeTermNat adj p₀ p₁ p₂ p₃) 0

/-- Scaled certificate value at `c⋆ = 43299 / 125000` with the `(6 / 5)` harmonic fork factor
(multiplied by `5 · 125000² = 78125000000`), where
`6 * 24 * (3 * 43299 - 125000)² = 144 * 4897² = 3453207696`. -/
def scaledFlagCertHarmonicNat (adj : Nat → Nat → Bool) : Int :=
  symConstSumNat adj * 78125000000 + symSlopeSumNat adj * 27061875000 - weightFork * 3453207696

/-- Decidable check on a 6-digit configuration `(d₀, …, d₅) ∈ {0, 1, 2}⁶`. -/
def certHoldsOnStatesNat (d₀ d₁ d₂ d₃ d₄ d₅ : Nat) : Bool :=
  let adj := adjFromStatesNat d₀ d₁ d₂ d₃ d₄ d₅
  if isTriangleFreeNat4 adj then
    decide (scaledFlagCertHarmonicNat adj ≤ -15312500000000) && decide (symSlopeSumNat adj ≤ 0)
  else
    true

def states3 : List Nat := [0, 1, 2]

/-- Check `certHoldsOnStatesNat` for fixed `(d₀, d₁)` across all `3⁴ = 81` choices of `(d₂, d₃, d₄, d₅)`. -/
def checkBlock81 (d₀ d₁ : Nat) : Bool :=
  states3.all fun d₂ =>
    states3.all fun d₃ =>
      states3.all fun d₄ =>
        states3.all fun d₅ =>
          certHoldsOnStatesNat d₀ d₁ d₂ d₃ d₄ d₅

theorem checkBlock81_00 : checkBlock81 0 0 = true := by decide
theorem checkBlock81_01 : checkBlock81 0 1 = true := by decide
theorem checkBlock81_02 : checkBlock81 0 2 = true := by decide
theorem checkBlock81_10 : checkBlock81 1 0 = true := by decide
theorem checkBlock81_11 : checkBlock81 1 1 = true := by decide
theorem checkBlock81_12 : checkBlock81 1 2 = true := by decide
theorem checkBlock81_20 : checkBlock81 2 0 = true := by decide
theorem checkBlock81_21 : checkBlock81 2 1 = true := by decide
theorem checkBlock81_22 : checkBlock81 2 2 = true := by decide

theorem checkBlock81_of_mem {d₀ d₁ : Nat} (h₀ : d₀ ∈ states3) (h₁ : d₁ ∈ states3) :
    checkBlock81 d₀ d₁ = true := by
  simp only [states3, List.mem_cons, List.not_mem_nil, or_false] at h₀ h₁
  rcases h₀ with rfl | rfl | rfl <;> rcases h₁ with rfl | rfl | rfl
  · exact checkBlock81_00
  · exact checkBlock81_01
  · exact checkBlock81_02
  · exact checkBlock81_10
  · exact checkBlock81_11
  · exact checkBlock81_12
  · exact checkBlock81_20
  · exact checkBlock81_21
  · exact checkBlock81_22

theorem pairStateNat_mem_states3 (adj : Nat → Nat → Bool) (x y : Nat) :
    pairStateNat adj x y ∈ states3 := by
  unfold pairStateNat states3
  cases adj x y <;> cases adj y x <;> simp

private theorem tupleTerms_congr {adj₁ adj₂ : Nat → Nat → Bool}
    (heq : ∀ i j : Fin 4, adj₁ i.val j.val = adj₂ i.val j.val) :
    symConstSumNat adj₁ = symConstSumNat adj₂ ∧ symSlopeSumNat adj₁ = symSlopeSumNat adj₂ := by
  have h01 := heq 0 1; have h10 := heq 1 0
  have h02 := heq 0 2; have h20 := heq 2 0
  have h03 := heq 0 3; have h30 := heq 3 0
  have h12 := heq 1 2; have h21 := heq 2 1
  have h13 := heq 1 3; have h31 := heq 3 1
  have h23 := heq 2 3; have h32 := heq 3 2
  have h00 := heq 0 0; have h11 := heq 1 1; have h22 := heq 2 2; have h33 := heq 3 3
  simp only [symConstSumNat, symSlopeSumNat, perms4NatList, List.foldl,
    tupleConstTermNat, tupleSlopeTermNat, kIdx9Nat, t3Idx27Nat, pairStateNat]
  simp only [Fin.val_zero, Fin.val_one] at h01 h10 h02 h20 h03 h30 h12 h21 h13 h31 h23 h32 h00 h11 h22 h33
  change adj₁ 0 2 = adj₂ 0 2 at h02; change adj₁ 2 0 = adj₂ 2 0 at h20
  change adj₁ 0 3 = adj₂ 0 3 at h03; change adj₁ 3 0 = adj₂ 3 0 at h30
  change adj₁ 1 2 = adj₂ 1 2 at h12; change adj₁ 2 1 = adj₂ 2 1 at h21
  change adj₁ 1 3 = adj₂ 1 3 at h13; change adj₁ 3 1 = adj₂ 3 1 at h31
  change adj₁ 2 3 = adj₂ 2 3 at h23; change adj₁ 3 2 = adj₂ 3 2 at h32
  change adj₁ 0 0 = adj₂ 0 0 at h00; change adj₁ 1 1 = adj₂ 1 1 at h11
  change adj₁ 2 2 = adj₂ 2 2 at h22; change adj₁ 3 3 = adj₂ 3 3 at h33
  rw [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32]
  exact ⟨rfl, rfl⟩

/-- For every loopless, digon-free, triangle-free oriented graph `adj` on `Fin 4`, the scaled
certificate value at `c⋆ = 43299 / 125000` is at most `-15312500000000` and the `c₀`-slope is `≤ 0`. -/
theorem flag_certificate_bound_of_3Free_fin4 (adj : Fin 4 → Fin 4 → Bool)
    (hloop : ∀ i, adj i i = false)
    (hdig : ∀ i j, adj i j = true → adj j i = false)
    (htri : ∀ a b c, adj a b = true → adj b c = true → adj c a = false) :
    scaledFlagCertHarmonicNat (liftAdj4 adj) ≤ -15312500000000 ∧
      symSlopeSumNat (liftAdj4 adj) ≤ 0 := by
  let adjN := liftAdj4 adj
  have hblk := checkBlock81_of_mem
    (pairStateNat_mem_states3 adjN 0 1) (pairStateNat_mem_states3 adjN 0 2)
  unfold checkBlock81 at hblk
  have h2 := (List.all_eq_true.mp hblk) _ (pairStateNat_mem_states3 adjN 0 3)
  have h3 := (List.all_eq_true.mp h2) _ (pairStateNat_mem_states3 adjN 1 2)
  have h4 := (List.all_eq_true.mp h3) _ (pairStateNat_mem_states3 adjN 1 3)
  have h5 := (List.all_eq_true.mp h4) _ (pairStateNat_mem_states3 adjN 2 3)
  dsimp only [certHoldsOnStatesNat] at h5
  have hrt : ∀ i j : Fin 4,
      adjFromStatesNat
        (pairStateNat adjN 0 1) (pairStateNat adjN 0 2) (pairStateNat adjN 0 3)
        (pairStateNat adjN 1 2) (pairStateNat adjN 1 3) (pairStateNat adjN 2 3)
        i.val j.val = adjN i.val j.val := by
    intro i j
    rw [adjFromStatesNat_pairStateNat adj hloop hdig i j]
    simp [adjN, liftAdj4, i.isLt, j.isLt]
  have htf : isTriangleFreeNat4
      (adjFromStatesNat
        (pairStateNat adjN 0 1) (pairStateNat adjN 0 2) (pairStateNat adjN 0 3)
        (pairStateNat adjN 1 2) (pairStateNat adjN 1 3) (pairStateNat adjN 2 3)) = true := by
    apply isTriangleFreeNat4_eq_true
    intro a b c hab hbc
    rw [hrt a b] at hab
    rw [hrt b c] at hbc
    rw [hrt c a]
    simp only [adjN, liftAdj4, a.isLt, b.isLt, c.isLt, ↓reduceDIte] at hab hbc ⊢
    exact htri a b c hab hbc
  rw [htf] at h5
  simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨hcEq, hsEq⟩ := tupleTerms_congr hrt
  unfold scaledFlagCertHarmonicNat at h5 ⊢
  rw [← hcEq, ← hsEq]
  exact h5

theorem foldl_add_eq_sum {α : Type*} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- Map `Equiv.Perm (Fin 4)` to its tuple of values `((σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val)`. -/
def permToNatQuad (σ : Equiv.Perm (Fin 4)) : Nat × Nat × Nat × Nat :=
  ((σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val)

theorem permToNatQuad_injective : Function.Injective permToNatQuad := by
  intro σ₁ σ₂ h
  simp only [permToNatQuad, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem perms4NatList_nodup : perms4NatList.Nodup := by decide

theorem mem_perms4NatList_permToNatQuad (σ : Equiv.Perm (Fin 4)) :
    permToNatQuad σ ∈ perms4NatList := by
  revert σ
  decide

/-- Summing any tuple function over `(Finset.univ : Finset (Equiv.Perm (Fin 4)))` agrees with
summing over `perms4NatList`. -/
theorem sum_univ_perm_fin4_eq_foldl (g : Nat → Nat → Nat → Nat → Int) :
    (∑ σ : Equiv.Perm (Fin 4), g (σ 0).val (σ 1).val (σ 2).val (σ 3).val) =
      perms4NatList.foldl (fun acc (p₀, p₁, p₂, p₃) => acc + g p₀ p₁ p₂ p₃) 0 := by
  let h : (Nat × Nat × Nat × Nat) → Int := fun (p₀, p₁, p₂, p₃) => g p₀ p₁ p₂ p₃
  rw [foldl_add_eq_sum h perms4NatList 0, zero_add]
  have hfinset : Finset.univ.image permToNatQuad = perms4NatList.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hq
      exact List.mem_toFinset.mpr (mem_perms4NatList_permToNatQuad σ)
    · rw [List.toFinset_card_of_nodup perms4NatList_nodup,
        Finset.card_image_of_injective _ permToNatQuad_injective, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      decide
  have hsum1 : (∑ σ : Equiv.Perm (Fin 4), h (permToNatQuad σ)) =
      ∑ q ∈ Finset.univ.image permToNatQuad, h q :=
    (Finset.sum_image (fun _ _ _ _ hxy => permToNatQuad_injective hxy)).symm
  have hsum2 : (∑ q ∈ perms4NatList.toFinset, h q) = (perms4NatList.map h).sum := by
    rw [← List.sum_toFinset _ perms4NatList_nodup]
  simpa [h, permToNatQuad, hfinset, hsum2] using hsum1

end TruthMines.Results.CaccettaHaggkvistGirth
