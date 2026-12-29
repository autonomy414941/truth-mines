module

public import TruthMines.Results.PlanarUnitDistanceFractionalBound.ForbiddenSubgraphs


/-!
# Pure-Kernel Certificate Virtual Machine for Small-Order Planar Unit-Distance Graphs

This module implements a pure-kernel (`by decide`, zero `native_decide`) certificate checker for
`(7 : 2)`-colorability of star-normalized planar unit-distance graphs on `Fin numV`. Every VM
instruction is packed into a single unboxed scalar `Nat` (`< 2^58`) inside a balanced `CodeBlock`
tree, using only kernel-primitive `Nat` arithmetic (`+`, `-`, `*`, `/`, `%`, `^`, `Nat.beq`,
`Nat.ble`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarUnitDistanceFractionalBound

/-! ## Bounded Boolean quantifiers and counters -/

/-- Returns `true` iff `pred i = true` for all `i < bound`. -/
def allBelow (bound : ℕ) (pred : ℕ → Bool) : Bool :=
  match bound with
  | 0 => true
  | k + 1 => pred k && allBelow k pred

theorem allBelow_true_iff {bound : ℕ} {pred : ℕ → Bool} :
    allBelow bound pred = true ↔ ∀ i < bound, pred i = true := by
  induction bound with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- Counts the number of `i < bound` satisfying `pred i = true`. -/
def countBelow (bound : ℕ) (pred : ℕ → Bool) : ℕ :=
  match bound with
  | 0 => 0
  | k + 1 => (if pred k then 1 else 0) + countBelow k pred

theorem countBelow_eq_card_filter {n : ℕ} (pred : ℕ → Bool) :
    countBelow n pred = ((Finset.univ : Finset (Fin n)).filter (fun i => pred i.val = true)).card := by
  induction n with
  | zero =>
    simp [countBelow]
  | succ k ih =>
    rw [countBelow, ih]
    let S := (Finset.univ : Finset (Fin (k + 1))).filter (fun i => pred i.val = true)
    let S' := (Finset.univ : Finset (Fin k)).filter (fun i => pred i.val = true)
    let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    by_cases hk : pred k = true
    · have hEq : S = insert (Fin.last k) (S'.map emb) := by
        ext x
        simp only [S, S', emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
        · simp [Fin.castSucc_ne_last]
        · simp [Fin.last, hk]
      have hnot : Fin.last k ∉ S'.map emb := by
        simp [emb, Fin.castSucc_ne_last]
      change (if pred k = true then 1 else 0) + S'.card = S.card
      simp only [hk, ↓reduceIte, hEq, Finset.card_insert_of_notMem hnot, Finset.card_map]
      omega
    · have hfk : pred k = false := Bool.eq_false_iff.mpr hk
      have hEq : S = S'.map emb := by
        ext x
        simp only [S, S', emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
        · simp
        · simp only [Fin.last, hfk, Bool.false_eq_true, false_iff]
          rintro ⟨y, _, hy⟩
          exact ne_of_lt y.isLt (congrArg Fin.val hy)
      change (if pred k = true then 1 else 0) + S'.card = S.card
      simp [hfk, hEq, Finset.card_map]

/-! ## Edge bitmasks and graph matching invariant -/

def withStrictNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | p + 1 => f (p + 1)

theorem withStrictNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : withStrictNat x f = f x := by
  cases x <;> rfl

@[inline] def hasBit (m e : ℕ) : Bool :=
  Nat.beq ((m / (2 ^ e)) % 2) 1

@[inline] def setBit (m e : ℕ) : ℕ :=
  let p := 2 ^ e
  if Nat.beq ((m / p) % 2) 0 then m + p else m

theorem hasBit_setBit_eq (m e k : ℕ) :
    hasBit (setBit m e) k = if k = e then true else hasBit m k := by
  unfold hasBit setBit
  dsimp
  by_cases h0 : Nat.beq ((m / 2 ^ e) % 2) 0 = true
  · simp only [h0, ↓reduceIte]
    have hm0 : (m / 2 ^ e) % 2 = 0 := Nat.beq_eq.mp h0
    have hpe : 0 < 2 ^ e := Nat.two_pow_pos e
    by_cases hke : k = e
    · subst hke
      simp only [↓reduceIte, Nat.add_div_right m hpe]
      exact Nat.beq_eq.mpr (by omega)
    · simp only [hke, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hke with hlt | hgt
      · have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
        have hsplit : 2 ^ e = 2 ^ k * (2 * 2 ^ (e - k - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]
          congr 1; omega
        rw [hsplit, Nat.add_mul_div_left m _ hpk]
        congr 1; omega
      · obtain ⟨d, hd⟩ : ∃ d, k = e + (d + 1) := ⟨k - e - 1, by omega⟩
        rw [hd, Nat.pow_add]
        have hdiv1 : (m + 2 ^ e) / (2 ^ e * 2 ^ (d + 1)) = ((m + 2 ^ e) / 2 ^ e) / 2 ^ (d + 1) :=
          (Nat.div_div_eq_div_mul (m + 2 ^ e) (2 ^ e) (2 ^ (d + 1))).symm
        have hdiv2 : m / (2 ^ e * 2 ^ (d + 1)) = (m / 2 ^ e) / 2 ^ (d + 1) :=
          (Nat.div_div_eq_div_mul m (2 ^ e) (2 ^ (d + 1))).symm
        rw [hdiv1, hdiv2, Nat.add_div_right m hpe, Nat.pow_succ']
        have h1 : (m / 2 ^ e + 1) / (2 * 2 ^ d) = ((m / 2 ^ e + 1) / 2) / 2 ^ d :=
          (Nat.div_div_eq_div_mul (m / 2 ^ e + 1) 2 (2 ^ d)).symm
        have h2 : (m / 2 ^ e) / (2 * 2 ^ d) = ((m / 2 ^ e) / 2) / 2 ^ d :=
          (Nat.div_div_eq_div_mul (m / 2 ^ e) 2 (2 ^ d)).symm
        rw [h1, h2]
        have hhalf : (m / 2 ^ e + 1) / 2 = (m / 2 ^ e) / 2 := by omega
        rw [hhalf]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hke : k = e
    · subst hke
      simp only [↓reduceIte]
      have hne0 : (m / 2 ^ k) % 2 ≠ 0 := fun h => h0 (Nat.beq_eq.mpr h)
      have hlt2 : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
      exact Nat.beq_eq.mpr (by omega)
    · simp only [hke, ↓reduceIte]

theorem hasBit_setBit_self (m e : ℕ) : hasBit (setBit m e) e = true := by
  simp [hasBit_setBit_eq]

theorem hasBit_setBit_mono {m e k : ℕ} (h : hasBit m k = true) :
    hasBit (setBit m e) k = true := by
  rw [hasBit_setBit_eq]
  split_ifs with hke
  · rfl
  · exact h
/-- Triangular number `T(v) = v * (v - 1) / 2`. -/
@[inline] def triNum (v : ℕ) : ℕ := v * (v - 1) / 2

theorem triNum_succ (v : ℕ) : triNum (v + 1) = triNum v + v := by
  induction v with
  | zero => rfl
  | succ k ih =>
    have h1 : triNum (k + 2) = (k + 2) * (k + 1) / 2 := rfl
    have h2 : triNum (k + 1) = (k + 1) * k / 2 := rfl
    have hsplit : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h1, h2, hsplit, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem triNum_add_le_of_lt {a b : ℕ} (h : a < b) : triNum a + a ≤ triNum b := by
  induction h with
  | refl => rw [triNum_succ]
  | @step m _ ih =>
    calc triNum a + a ≤ triNum m := ih
      _ ≤ triNum m + m := Nat.le_add_right _ _
      _ = triNum (m + 1) := (triNum_succ m).symm

/-- Canonical edge index `0 .. numV*(numV-1)/2 - 1` for unordered pair `{u, v}`. -/
@[inline] def pairIdx (u v : ℕ) : ℕ :=
  if u < v then triNum v + u else triNum u + v

theorem pairIdx_comm (u v : ℕ) : pairIdx u v = pairIdx v u := by
  unfold pairIdx
  by_cases h1 : u < v
  · have h2 : ¬ v < u := by omega
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : v < u
    · simp only [h1, h2, ↓reduceIte]
    · have hEq : u = v := by omega
      subst hEq; simp

theorem pairIdx_inj {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (h2 : u₂ < v₂)
    (heq : pairIdx u₁ v₁ = pairIdx u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  unfold pairIdx at heq
  simp only [h1, h2, ↓reduceIte] at heq
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · have hle := triNum_add_le_of_lt hlt
    omega
  · exact ⟨by omega, rfl⟩
  · have hle := triNum_add_le_of_lt hgt
    omega

/-- Invariant stating that `G` contains every known edge in `m1` and avoids every known non-edge
in `m0`. -/
def matchesMasks {numV : ℕ} (G : SimpleGraph (Fin numV)) (m1 m0 : ℕ) : Prop :=
  (∀ u v : Fin numV, u.val < v.val → hasBit m1 (pairIdx u.val v.val) = true → G.Adj u v) ∧
  (∀ u v : Fin numV, u.val < v.val → hasBit m0 (pairIdx u.val v.val) = true → ¬ G.Adj u v)

theorem matchesMasks_adj_of_ne {numV : ℕ} {G : SimpleGraph (Fin numV)} {m1 m0 : ℕ}
    (hm : matchesMasks G m1 m0) {u v : Fin numV} (hne : u.val ≠ v.val)
    (hbit : hasBit m1 (pairIdx u.val v.val) = true) : G.Adj u v := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hm.1 u v hlt hbit
  · rw [pairIdx_comm] at hbit
    exact (hm.1 v u hgt hbit).symm

theorem matchesMasks_not_adj_of_ne {numV : ℕ} {G : SimpleGraph (Fin numV)} {m1 m0 : ℕ}
    (hm : matchesMasks G m1 m0) {u v : Fin numV} (hne : u.val ≠ v.val)
    (hbit : hasBit m0 (pairIdx u.val v.val) = true) : ¬ G.Adj u v := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hm.2 u v hlt hbit
  · rw [pairIdx_comm] at hbit
    exact fun hadj => hm.2 v u hgt hbit hadj.symm

theorem matchesMasks_setBit_m1 {numV : ℕ} {G : SimpleGraph (Fin numV)} {m1 m0 : ℕ}
    (hm : matchesMasks G m1 m0) {u₀ v₀ : Fin numV} (hlt₀ : u₀.val < v₀.val)
    (hadj : G.Adj u₀ v₀) : matchesMasks G (setBit m1 (pairIdx u₀.val v₀.val)) m0 := by
  refine ⟨?_, hm.2⟩
  intro u v hlt hbit
  rw [hasBit_setBit_eq] at hbit
  split_ifs at hbit with hEq
  · rcases pairIdx_inj hlt hlt₀ hEq with ⟨hu, hv⟩
    have hu' : u = u₀ := Fin.ext hu
    have hv' : v = v₀ := Fin.ext hv
    subst hu' hv'; exact hadj
  · exact hm.1 u v hlt hbit

theorem matchesMasks_setBit_m0 {numV : ℕ} {G : SimpleGraph (Fin numV)} {m1 m0 : ℕ}
    (hm : matchesMasks G m1 m0) {u₀ v₀ : Fin numV} (hlt₀ : u₀.val < v₀.val)
    (hnadj : ¬ G.Adj u₀ v₀) : matchesMasks G m1 (setBit m0 (pairIdx u₀.val v₀.val)) := by
  refine ⟨hm.1, ?_⟩
  intro u v hlt hbit
  rw [hasBit_setBit_eq] at hbit
  split_ifs at hbit with hEq
  · rcases pairIdx_inj hlt hlt₀ hEq with ⟨hu, hv⟩
    have hu' : u = u₀ := Fin.ext hu
    have hv' : v = v₀ := Fin.ext hv
    subst hu' hv'; exact hnadj
  · exact hm.2 u v hlt hbit

/-! ## `(7 : 2)`-Coloring Leaf Verifier (`OP_COLOR`) -/

/-- Maps color index `0 .. 20` to the 21 ordered pairs `(a, b)` with `0 ≤ a < b < 7`. -/
def pair7 (c : ℕ) : ℕ × ℕ :=
  match c with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5) | 5 => (0, 6)
  | 6 => (1, 2) | 7 => (1, 3) | 8 => (1, 4) | 9 => (1, 5) | 10 => (1, 6)
  | 11 => (2, 3) | 12 => (2, 4) | 13 => (2, 5) | 14 => (2, 6)
  | 15 => (3, 4) | 16 => (3, 5) | 17 => (3, 6)
  | 18 => (4, 5) | 19 => (4, 6)
  | _ => (5, 6)

theorem pair7_lt (c : ℕ) : (pair7 c).1 < (pair7 c).2 ∧ (pair7 c).2 < 7 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => decide
  | _ + 21 => simp [pair7]

@[inline] def getColorIdx (cpack v : ℕ) : ℕ :=
  (cpack / (32 ^ v)) % 32

@[inline] def pairsDisjoint (p q : ℕ × ℕ) : Bool :=
  !Nat.beq p.1 q.1 && !Nat.beq p.1 q.2 && !Nat.beq p.2 q.1 && !Nat.beq p.2 q.2

/-- Checks that the packed coloring `cpack` gives a valid `(7 : 2)`-coloring of the supergraph
`~m0` on `numV` vertices. -/
def checkColoring (numV m0 cpack : ℕ) : Bool :=
  allBelow numV fun v =>
    allBelow v fun u =>
      hasBit m0 (pairIdx u v) || pairsDisjoint (pair7 (getColorIdx cpack u)) (pair7 (getColorIdx cpack v))

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hEq; subst hEq; simp [Nat.beq_refl] at h
  · intro hne; exact Bool.eq_false_iff.mpr fun h => hne (Nat.beq_eq.mp h)

theorem checkColoring_sound {numV : ℕ} {G : SimpleGraph (Fin numV)} {m1 m0 cpack : ℕ}
    (hm : matchesMasks G m1 m0) (hcol : checkColoring numV m0 cpack = true) :
    ∃ col : Fin numV → Finset (Fin 7), HasSevenTwoColoring G col := by
  let col : Fin numV → Finset (Fin 7) := fun v =>
    have hp := pair7_lt (getColorIdx cpack v.val)
    {⟨(pair7 (getColorIdx cpack v.val)).1, by omega⟩,
     ⟨(pair7 (getColorIdx cpack v.val)).2, by omega⟩}
  refine ⟨col, ?_, ?_⟩
  · intro v
    dsimp [col]
    have hp := pair7_lt (getColorIdx cpack v.val)
    rw [Finset.card_pair]
    intro hEq
    have hval := congrArg Fin.val hEq; dsimp at hval; omega
  · intro u v hadj
    have hne : u.val ≠ v.val := fun h => G.ne_of_adj hadj (Fin.ext h)
    have hdisj_pair : ∀ {a b : Fin numV}, a.val < b.val → G.Adj a b →
        Disjoint (col a) (col b) := by
      intro a b hlt hab
      have hrow := (allBelow_true_iff.mp hcol) b.val b.isLt
      have hcell := (allBelow_true_iff.mp hrow) a.val hlt
      rw [Bool.or_eq_true] at hcell
      rcases hcell with hm0_bit | hdisj
      · exact False.elim (hm.2 a b hlt hm0_bit hab)
      · simp only [pairsDisjoint, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff]
          at hdisj
        rcases hdisj with ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩
        rw [Finset.disjoint_left]
        intro c hca hcb
        dsimp [col] at hca hcb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hca hcb
        rcases hca with rfl | rfl <;> rcases hcb with hEq | hEq
        · exact h11 (congrArg Fin.val hEq)
        · exact h12 (congrArg Fin.val hEq)
        · exact h21 (congrArg Fin.val hEq)
        · exact h22 (congrArg Fin.val hEq)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj_pair hlt hadj
    · exact (hdisj_pair hgt hadj.symm).symm
/-! ## Forbidden-Subgraph Witness Verifier (`OP_KILL_FORB` and `OP_PROP_FORB`) -/

@[inline] def getVert (vpack idx : ℕ) : ℕ :=
  (vpack / (16 ^ idx)) % 16

def validDistinctVerts (numV k vpack : ℕ) : Bool :=
  allBelow k fun j =>
    Nat.ble (getVert vpack j + 1) numV &&
    allBelow j fun i => !Nat.beq (getVert vpack i) (getVert vpack j)

theorem validDistinctVerts_lt {numV k vpack : ℕ} (h : validDistinctVerts numV k vpack = true)
    {j : ℕ} (hj : j < k) : getVert vpack j < numV := by
  have hj' := (allBelow_true_iff.mp h) j hj
  rw [Bool.and_eq_true] at hj'
  exact Nat.le_of_ble_eq_true hj'.1

theorem validDistinctVerts_ne {numV k vpack : ℕ} (h : validDistinctVerts numV k vpack = true)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    getVert vpack i ≠ getVert vpack j := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hj' := (allBelow_true_iff.mp h) j hj
    rw [Bool.and_eq_true] at hj'
    have hi' := (allBelow_true_iff.mp hj'.2) i hlt
    rw [Bool.not_eq_true', nat_beq_false_iff] at hi'
    exact hi'
  · have hi' := (allBelow_true_iff.mp h) i hi
    rw [Bool.and_eq_true] at hi'
    have hj' := (allBelow_true_iff.mp hi'.2) j hgt
    rw [Bool.not_eq_true', nat_beq_false_iff] at hj'
    exact fun hEq => hj' hEq.symm

@[inline] def hasPackedEdge (m1 vpack i j : ℕ) : Bool :=
  hasBit m1 (pairIdx (getVert vpack i) (getVert vpack j))

def hasAllPackedEdges (m1 vpack : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  match edges with
  | [] => true
  | (i, j) :: rest => hasPackedEdge m1 vpack i j && hasAllPackedEdges m1 vpack rest

def forbEdges (tag : ℕ) : ℕ × List (ℕ × ℕ) :=
  match tag with
  | 0 => (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
  | 1 => (5, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])
  | 2 => (6, [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(5,1),(5,4)])
  | 3 => (7, [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(5,1),(5,2),(6,5),(6,4)])
  | 4 => (8, [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7)])
  | 5 => (8, [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(6,1),(6,2),(7,4),(7,5),(6,7)])
  | 6 => (10, [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(3,4),(5,6),
               (7,1),(7,2),(8,3),(8,4),(9,5),(9,6),(7,8),(7,9),(8,9)])
  | 7 => (11, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,0),
               (0,2),(1,3),(2,4),(3,5),(4,6),(5,7),(6,8),(7,9),(8,10),(9,0),(10,1)])
  | 8 => (11, [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(2,7),(3,8),(7,8),
               (1,5),(1,6),(5,6),(8,5),(8,6),(4,9),(4,10),(9,10),(7,9),(7,10)])
  | _ => (0, [])

def checkForb (numV m1 tag vpack : ℕ) : Bool :=
  if Nat.ble 9 tag then false
  else
    let (k, edges) := forbEdges tag
    validDistinctVerts numV k vpack && hasAllPackedEdges m1 vpack edges

private lemma adj_of_packedEdge {numV m1 m0 k vpack : ℕ} {G : SimpleGraph (Fin numV)}
    (hm : matchesMasks G m1 m0) (hdist : validDistinctVerts numV k vpack = true)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j)
    (he : hasPackedEdge m1 vpack i j = true) :
    G.Adj ⟨getVert vpack i, validDistinctVerts_lt hdist hi⟩
          ⟨getVert vpack j, validDistinctVerts_lt hdist hj⟩ :=
  matchesMasks_adj_of_ne hm (validDistinctVerts_ne hdist hi hj hne) he

private lemma fin_ne_of_dist {numV k vpack : ℕ} (hdist : validDistinctVerts numV k vpack = true)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    (⟨getVert vpack i, validDistinctVerts_lt hdist hi⟩ : Fin numV) ≠
    ⟨getVert vpack j, validDistinctVerts_lt hdist hj⟩ := fun hEq =>
  validDistinctVerts_ne hdist hi hj hne (congrArg Fin.val hEq)

theorem checkForb_sound {numV : ℕ} {G : SimpleGraph (Fin numV)} {pts : Fin numV → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {m1 m0 tag vpack : ℕ}
    (hm : matchesMasks G m1 m0) (hforb : checkForb numV m1 tag vpack = true) : False := by
  unfold checkForb at hforb
  by_cases h9 : Nat.ble 9 tag = true
  · simp [h9] at hforb
  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hforb
    have hlt9 : tag < 9 := by
      by_contra hge
      exact h9 (Nat.ble_eq.mpr (by omega))
    have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨
        tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- tag 0: K4
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e12, e13, e23, _⟩
      exact udg_k4_free hUDG _ _ _ _
        ⟨adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e13,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23⟩
    · -- tag 1: K23
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e02, e03, e04, e12, e13, e14, _⟩
      exact udg_k23_free hUDG _ _ _ _ _
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        ⟨adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e13,
         adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e14⟩
    · -- tag 2: A6
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e04, e12, e23, e34, e51, e54, _⟩
      exact udg_antipodalPathCap_free hUDG
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e51)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e54)
    · -- tag 3: C7
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e04, e12, e23, e34, e51, e52, e65, e64, _⟩
      exact udg_extendedRhombusCap_free hUDG
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e51)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e52)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e65)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e64)
    · -- tag 4: P7Wheel
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e04, e05, e06, e07, e12, e23, e34, e45, e56, e67, _⟩
      exact udg_p7Wheel_free hUDG
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e05)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e06)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e07)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e45)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e56)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e67)
    · -- tag 5: B8
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e04, e05, e12, e23, e34, e45, e61, e62, e74, e75, e67, _⟩
      exact udg_oppositeRhombusChord_free hUDG
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e05)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e45)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e61)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e62)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e74)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e75)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e67)
    · -- tag 6: T10
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e04, e05, e06, e12, e34, e56,
                      e71, e72, e83, e84, e95, e96, e78, e79, e89, _⟩
      exact udg_tripleDiamondTip_free hUDG
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e71)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e72)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e83)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e84)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e05)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e06)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e56)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e95)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e96)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e78)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e79)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e89)
    · -- tag 7: C11
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e12, e23, e34, e45, e56, e67, e78, e89, e910, e100,
                      e02, e13, e24, e35, e46, e57, e68, e79, e810, e90, e101, _⟩
      let v : Fin 11 → Fin numV := fun i => ⟨getVert vpack i.val, validDistinctVerts_lt hd i.isLt⟩
      have hv : Function.Injective v := by
        intro i j hij
        by_contra hne
        exact fin_ne_of_dist hd i.isLt j.isLt (fun h => hne (Fin.ext h)) hij
      refine udg_circulant11_1_2_free hUDG v hv ?_ ?_
      · intro ⟨i, hi⟩
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e45
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e56
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e67
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e78
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e89
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e910
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e100
      · intro ⟨i, hi⟩
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e13
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e24
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e35
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e46
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e57
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e68
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e79
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e810
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e90
        · exact adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e101
    · -- tag 8: D11
      simp only [forbEdges] at hforb
      rw [Bool.and_eq_true] at hforb; rcases hforb with ⟨hd, he⟩
      simp only [hasAllPackedEdges, Bool.and_eq_true] at he
      rcases he with ⟨e01, e02, e03, e04, e12, e23, e34, e27, e38, e78,
                      e15, e16, e56, e85, e86, e49, e410, e910, e79, e710, _⟩
      exact udg_doubleDiamondBridge_free hUDG
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (fin_ne_of_dist hd (by omega) (by omega) (by omega))
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e01)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e02)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e03)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e04)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e12)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e23)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e34)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e27)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e38)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e78)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e15)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e16)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e56)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e85)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e86)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e49)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e410)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e910)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e79)
        (adj_of_packedEdge hm hd (by omega) (by omega) (by omega) e710)
/-! ## Degree & Non-Neighbor Isolation Rules (`OP_KILL_DEG` and `OP_PROP_DEG`) -/

def checkDegKill (numV d m1 m0 sub u v : ℕ) : Bool :=
  match sub with
  | 0 => Nat.ble (u + 1) v && Nat.ble (v + 1) numV &&
         hasBit m1 (pairIdx u v) && hasBit m0 (pairIdx u v)
  | 1 => Nat.ble 3 numV && Nat.ble (u + 1) numV &&
         Nat.ble (numV - 3) (countBelow numV fun z => !Nat.beq z u && hasBit m0 (pairIdx z u))
  | 2 => Nat.ble (u + 1) numV &&
         Nat.ble (d + 1) (countBelow numV fun z => !Nat.beq z u && hasBit m1 (pairIdx z u))
  | 3 => Nat.ble (d + 1) u && Nat.ble (u + 1) numV &&
         allBelow numV fun z => Nat.ble z d || Nat.beq z u || hasBit m0 (pairIdx z u)
  | _ => false

theorem checkDegKill_sound {n d : ℕ} {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj]
    (hk23 : K23Free G) (hmin : ∀ w : Fin (n + 1), 3 ≤ G.degree w)
    (hmax : ∀ w : Fin (n + 1), G.degree w ≤ d)
    (hstar : ∀ i : Fin (n + 1), i ≠ 0 → (G.Adj 0 i ↔ i.val ≤ d))
    {m1 m0 sub u v : ℕ} (hm : matchesMasks G m1 m0)
    (hk : checkDegKill (n + 1) d m1 m0 sub u v = true) : False := by
  unfold checkDegKill at hk
  match sub with
  | 0 =>
    simp only [Bool.and_eq_true] at hk
    rcases hk with ⟨⟨⟨huv, hvn⟩, hb1⟩, hb0⟩
    have hlt : u < v := Nat.le_of_ble_eq_true huv
    have hv : v < n + 1 := Nat.le_of_ble_eq_true hvn
    have hu : u < n + 1 := lt_trans hlt hv
    exact hm.2 ⟨u, hu⟩ ⟨v, hv⟩ hlt hb0 (hm.1 ⟨u, hu⟩ ⟨v, hv⟩ hlt hb1)
  | 1 =>
    simp only [Bool.and_eq_true] at hk
    rcases hk with ⟨⟨hn3, hun⟩, hcnt⟩
    have hn : 3 ≤ n + 1 := Nat.le_of_ble_eq_true hn3
    have hu : u < n + 1 := Nat.le_of_ble_eq_true hun
    have hle := Nat.le_of_ble_eq_true hcnt
    rw [countBelow_eq_card_filter] at hle
    let uFin : Fin (n + 1) := ⟨u, hu⟩
    let S0 := (Finset.univ : Finset (Fin (n + 1))).filter
      (fun z => (!Nat.beq z.val u && hasBit m0 (pairIdx z.val u)) = true)
    have hdisj : Disjoint (G.neighborFinset uFin) (insert uFin S0) := by
      rw [Finset.disjoint_left]
      intro z hzn hzs
      rw [SimpleGraph.mem_neighborFinset] at hzn
      rcases Finset.mem_insert.mp hzs with rfl | hzS
      · exact G.ne_of_adj hzn rfl
      · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Bool.not_eq_true', nat_beq_false_iff] at hzS
        exact matchesMasks_not_adj_of_ne hm hzS.1 hzS.2 hzn.symm
    have hu_not_S0 : uFin ∉ S0 := by
      simp [S0, uFin]
    have hcard_union : (G.neighborFinset uFin).card + (insert uFin S0).card ≤ n + 1 := by
      calc (G.neighborFinset uFin).card + (insert uFin S0).card
          = (G.neighborFinset uFin ∪ insert uFin S0).card :=
              (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = n + 1 := by simp
    rw [Finset.card_insert_of_notMem hu_not_S0] at hcard_union
    have hdeg_lo : 3 ≤ (G.neighborFinset uFin).card := hmin uFin
    change n + 1 - 3 ≤ S0.card at hle
    omega
  | 2 =>
    simp only [Bool.and_eq_true] at hk
    rcases hk with ⟨hun, hcnt⟩
    have hu : u < n + 1 := Nat.le_of_ble_eq_true hun
    have hle := Nat.le_of_ble_eq_true hcnt
    rw [countBelow_eq_card_filter] at hle
    let uFin : Fin (n + 1) := ⟨u, hu⟩
    let S1 := (Finset.univ : Finset (Fin (n + 1))).filter
      (fun z => (!Nat.beq z.val u && hasBit m1 (pairIdx z.val u)) = true)
    have hsub : S1 ⊆ G.neighborFinset uFin := by
      intro z hz
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true', nat_beq_false_iff] at hz
      rw [SimpleGraph.mem_neighborFinset]
      exact (matchesMasks_adj_of_ne hm hz.1 hz.2).symm
    have hcard_le : S1.card ≤ d :=
      le_trans (Finset.card_le_card hsub) (hmax uFin)
    change d + 1 ≤ S1.card at hle
    omega
  | 3 =>
    simp only [Bool.and_eq_true] at hk
    rcases hk with ⟨⟨hdu, hun⟩, hall⟩
    have hgt : d < u := Nat.le_of_ble_eq_true hdu
    have hu : u < n + 1 := Nat.le_of_ble_eq_true hun
    rcases nonneighbor_exists_adj_gt hk23 hmin hstar ⟨u, hu⟩ hgt with ⟨z, hz_gt, hadj⟩
    have hz_row := (allBelow_true_iff.mp hall) z.val z.isLt
    simp only [Bool.or_eq_true] at hz_row
    rcases hz_row with (hz_le | hz_eq) | hm0_bit
    · have := Nat.le_of_ble_eq_true hz_le; omega
    · have := Nat.beq_eq.mp hz_eq
      exact G.ne_of_adj hadj (Fin.ext this.symm)
    · have hne : z.val ≠ u := fun h => G.ne_of_adj hadj (Fin.ext h.symm)
      exact matchesMasks_not_adj_of_ne hm hne hm0_bit hadj.symm
  | _ + 4 => simp at hk

/-! ## Canonical Relabeling Leaf Verifier (`OP_CANON`) -/

def checkCanon (numV d : ℕ) (fixN0 : Bool) (targets : List (ℕ × ℕ))
    (m1 m0 idx ppack : ℕ) : Bool :=
  if !Nat.ble (idx + 1) targets.length then false
  else
    let (tm1, tm0) := targets.getD idx (0, 0)
    validDistinctVerts numV numV ppack &&
    Nat.beq (getVert ppack 0) 0 &&
    (allBelow numV fun i => Nat.beq (if Nat.ble i d then 1 else 0)
                                    (if Nat.ble (getVert ppack i) d then 1 else 0)) &&
    (!fixN0 || allBelow numV fun i => !Nat.ble i d || Nat.beq (getVert ppack i) i) &&
    (allBelow numV fun j =>
      allBelow j fun i =>
        (!hasBit tm1 (pairIdx i j) || hasBit m1 (pairIdx (getVert ppack i) (getVert ppack j))) &&
        (!hasBit tm0 (pairIdx i j) || hasBit m0 (pairIdx (getVert ppack i) (getVert ppack j))))
/-- Checks that `m` has no bits set on any pair `(u, v)` with `u < v < numV` and `d < v`. -/
def maskSupportedLe (numV d m : ℕ) : Bool :=
  allBelow numV fun v =>
    Nat.ble v d || allBelow v fun u => !hasBit m (pairIdx u v)

/-- Star-normalized planar unit-distance graph invariant on `Fin (n + 1)`. -/
def StarValidUDG (n d : ℕ) (G : SimpleGraph (Fin (n + 1))) : Prop :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  (∃ pts : Fin (n + 1) → ℝ × ℝ, IsUnitDistanceEmbedding G pts) ∧
  (∀ w : Fin (n + 1), 3 ≤ G.degree w) ∧
  (∀ w : Fin (n + 1), G.degree w ≤ d) ∧
  (∀ i : Fin (n + 1), i ≠ 0 → (G.Adj 0 i ↔ i.val ≤ d))

theorem starValidUDG_of_decidable {n d : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (hUDG : ∃ pts : Fin (n + 1) → ℝ × ℝ, IsUnitDistanceEmbedding G pts)
    (hmin : ∀ w : Fin (n + 1), 3 ≤ G.degree w)
    (hmax : ∀ w : Fin (n + 1), G.degree w ≤ d)
    (hstar : ∀ i : Fin (n + 1), i ≠ 0 → (G.Adj 0 i ↔ i.val ≤ d)) :
    StarValidUDG n d G := by
  have hdeg_eq : ∀ w : Fin (n + 1),
      (letI : DecidableRel G.Adj := Classical.decRel G.Adj; G.degree w) = G.degree w := by
    intro w
    simp only [SimpleGraph.degree]
    apply congrArg Finset.card
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  refine ⟨hUDG, fun w => ?_, fun w => ?_, hstar⟩
  · exact hdeg_eq w ▸ hmin w
  · exact hdeg_eq w ▸ hmax w

/-- Semantic obligation discharged by a VM state `(m1, m0)` relative to background `(extra1, extra0)`. -/
def MaskCovered (n d extra1 extra0 m1 m0 : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (n + 1)),
    StarValidUDG n d G →
    matchesMasks G extra1 extra0 →
    matchesMasks G m1 m0 →
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col

theorem checkCanon_sound {n d extra1 extra0 m1 m0 idx ppack : ℕ}
    {fixN0 : Bool} {targets : List (ℕ × ℕ)}
    (hextra : fixN0 = false → extra1 = 0 ∧ extra0 = 0)
    (hsupp : fixN0 = true →
      maskSupportedLe (n + 1) d extra1 = true ∧ maskSupportedLe (n + 1) d extra0 = true)
    (htargets : ∀ p ∈ targets, MaskCovered n d extra1 extra0 p.1 p.2)
    (hc : checkCanon (n + 1) d fixN0 targets m1 m0 idx ppack = true) :
    MaskCovered n d extra1 extra0 m1 m0 := by
  intro G hG hex_m hm
  unfold checkCanon at hc
  by_cases hidx_bad : (!Nat.ble (idx + 1) targets.length) = true
  · simp [hidx_bad] at hc
  · simp only [hidx_bad, Bool.false_eq_true, ↓reduceIte] at hc
    have hidx_lt : idx < targets.length := by
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hidx_bad
      exact Nat.le_of_ble_eq_true hidx_bad
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨hdist, hp0_beq⟩, hband⟩, hfix⟩, hedges⟩
    let pFun : Fin (n + 1) → Fin (n + 1) := fun i =>
      ⟨getVert ppack i.val, validDistinctVerts_lt hdist i.isLt⟩
    have hp_inj : Function.Injective pFun := by
      intro i j hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      exact validDistinctVerts_ne hdist i.isLt j.isLt hval_ne (congrArg Fin.val hij)
    have hp_bij : Function.Bijective pFun :=
      (Fintype.bijective_iff_injective_and_card pFun).mpr ⟨hp_inj, rfl⟩
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective pFun hp_bij
    have he_apply : ∀ i : Fin (n + 1), e i = pFun i := fun _ => rfl
    have he0 : e 0 = 0 := by
      apply Fin.ext
      change getVert ppack 0 = 0
      exact Nat.beq_eq.mp hp0_beq
    let H : SimpleGraph (Fin (n + 1)) := G.comap e
    have hH_valid : StarValidUDG n d H := by
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      let _ : DecidableRel H.Adj := Classical.decRel H.Adj
      rcases hG with ⟨⟨pts, hUDG⟩, hmin, hmax, hstar⟩
      have hdeg_H : ∀ i : Fin (n + 1), H.degree i = G.degree (e i) := by
        intro i
        simp only [SimpleGraph.degree]
        have himg : (H.neighborFinset i).image e = G.neighborFinset (e i) := by
          ext y
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy; exact ⟨e.symm y, by simpa [H] using hy, e.apply_symm_apply y⟩
        rw [← himg, Finset.card_image_of_injective _ e.injective]
      refine ⟨⟨fun i => pts (e i), hUDG.comap_equiv e (fun {_ _} h => h)⟩,
        fun w => by rw [hdeg_H]; exact hmin (e w),
        fun w => by rw [hdeg_H]; exact hmax (e w), ?_⟩
      intro i hi0
      have hei0 : e i ≠ 0 := fun h => hi0 (e.injective (h.trans he0.symm))
      change G.Adj (e 0) (e i) ↔ i.val ≤ d
      rw [he0, hstar (e i) hei0]
      have hb := Nat.beq_eq.mp ((allBelow_true_iff.mp hband) i.val i.isLt)
      by_cases hid : i.val ≤ d
      · have hble1 : Nat.ble i.val d = true := Nat.ble_eq.mpr hid
        rw [hble1] at hb; simp at hb
        exact ⟨fun _ => hid, fun _ => hb⟩
      · have hble1 : Nat.ble i.val d = false := Bool.eq_false_iff.mpr fun h => hid (Nat.le_of_ble_eq_true h)
        rw [hble1] at hb; simp at hb
        exact ⟨fun h => False.elim (by change getVert ppack i.val ≤ d at h; omega),
               fun h => False.elim (hid h)⟩
    have hH_extra : matchesMasks H extra1 extra0 := by
      cases hfx : fixN0
      · rcases hextra hfx with ⟨rfl, rfl⟩
        exact ⟨fun _ _ _ h => by simp [hasBit] at h, fun _ _ _ h => by simp [hasBit] at h⟩
      · rcases hsupp hfx with ⟨hs1, hs0⟩
        rw [hfx] at hfix; simp only [Bool.not_true, Bool.false_or] at hfix
        have hfix_le : ∀ i : Fin (n + 1), i.val ≤ d → e i = i := by
          intro i hid
          have hi := (allBelow_true_iff.mp hfix) i.val i.isLt
          rw [Nat.ble_eq.mpr hid] at hi; simp only [Bool.not_true, Bool.false_or] at hi
          exact Fin.ext (Nat.beq_eq.mp hi)
        refine ⟨?_, ?_⟩
        · intro u v hlt hb1
          have hv_le : v.val ≤ d := by
            have hrow := (allBelow_true_iff.mp hs1) v.val v.isLt
            rw [Bool.or_eq_true] at hrow
            rcases hrow with hle | hall
            · exact Nat.le_of_ble_eq_true hle
            · have hcell := (allBelow_true_iff.mp hall) u.val hlt
              rw [hb1] at hcell; simp at hcell
          change G.Adj (e u) (e v)
          rw [hfix_le u (by omega), hfix_le v hv_le]
          exact hex_m.1 u v hlt hb1
        · intro u v hlt hb0
          have hv_le : v.val ≤ d := by
            have hrow := (allBelow_true_iff.mp hs0) v.val v.isLt
            rw [Bool.or_eq_true] at hrow
            rcases hrow with hle | hall
            · exact Nat.le_of_ble_eq_true hle
            · have hcell := (allBelow_true_iff.mp hall) u.val hlt
              rw [hb0] at hcell; simp at hcell
          change ¬ G.Adj (e u) (e v)
          rw [hfix_le u (by omega), hfix_le v hv_le]
          exact hex_m.2 u v hlt hb0
    let tgt := targets.getD idx (0, 0)
    have htgt_mem : tgt ∈ targets := by
      dsimp [tgt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
      exact List.getElem_mem hidx_lt
    have hH_tgt : matchesMasks H tgt.1 tgt.2 := by
      refine ⟨?_, ?_⟩
      · intro i j hlt hb1
        have hrow := (allBelow_true_iff.mp hedges) j.val j.isLt
        have hcell := (allBelow_true_iff.mp hrow) i.val hlt
        rw [Bool.and_eq_true] at hcell
        have h1 := hcell.1
        change (!hasBit tgt.1 (pairIdx i.val j.val) ||
          hasBit m1 (pairIdx (e i).val (e j).val)) = true at h1
        rw [hb1] at h1; simp only [Bool.not_true, Bool.false_or] at h1
        have hne : (e i).val ≠ (e j).val := fun h =>
          (ne_of_lt hlt) (congrArg Fin.val (e.injective (Fin.ext h)))
        exact matchesMasks_adj_of_ne hm hne h1
      · intro i j hlt hb0
        have hrow := (allBelow_true_iff.mp hedges) j.val j.isLt
        have hcell := (allBelow_true_iff.mp hrow) i.val hlt
        rw [Bool.and_eq_true] at hcell
        have h0 := hcell.2
        change (!hasBit tgt.2 (pairIdx i.val j.val) ||
          hasBit m0 (pairIdx (e i).val (e j).val)) = true at h0
        rw [hb0] at h0; simp only [Bool.not_true, Bool.false_or] at h0
        have hne : (e i).val ≠ (e j).val := fun h =>
          (ne_of_lt hlt) (congrArg Fin.val (e.injective (Fin.ext h)))
        exact matchesMasks_not_adj_of_ne hm hne h0
    rcases htargets tgt htgt_mem H hH_valid hH_extra hH_tgt with ⟨colH, hcolH⟩
    exact ⟨fun v => colH (e.symm v),
      hcolH.comap_equiv e.symm (fun {u v} hadj => by
        change G.Adj (e (e.symm u)) (e (e.symm v))
        simpa using hadj)⟩
/-! ## Balanced Bytecode Tree (`CodeBlock`), Single-Word VM (`execInst`), and Soundness -/

inductive CodeBlock where
  | seq : List ℕ → CodeBlock
  | cat : CodeBlock → CodeBlock → CodeBlock

/-- Executes one packed scalar `Nat` instruction on `(m1, m0)`, returning `some newObligations`
on valid deduction or `none` on failure. -/
def execInst (numV d : ℕ) (fixN0 : Bool) (targets : List (ℕ × ℕ))
    (inst m1 m0 : ℕ) : Option (List (ℕ × ℕ)) :=
  let op := inst % 8
  let arg := inst / 8
  match op with
  | 0 =>
    -- BRANCH u v (u < v < numV)
    let u := arg % 16
    let v := (arg / 16) % 16
    if Nat.ble (u + 1) v && Nat.ble (v + 1) numV then
      let e := pairIdx u v
      some [(setBit m1 e, m0), (m1, setBit m0 e)]
    else none
  | 1 =>
    -- COLOR cpack
    if checkColoring numV m0 arg then some [] else none
  | 2 =>
    -- KILL_DEG sub u v
    let sub := arg % 8
    let u := (arg / 8) % 16
    let v := (arg / 128) % 16
    if checkDegKill numV d m1 m0 sub u v then some [] else none
  | 3 =>
    -- PROP_DEG dir sub u v w
    let dir := arg % 2
    let sub := (arg / 2) % 8
    let u := (arg / 16) % 16
    let v := (arg / 256) % 16
    let w := (arg / 4096) % 16
    if !(Nat.ble (u + 1) v && Nat.ble (v + 1) numV) then none
    else
      let e := pairIdx u v
      if Nat.beq dir 0 then
        if checkDegKill numV d (setBit m1 e) m0 sub w 0 then some [(m1, setBit m0 e)] else none
      else
        if checkDegKill numV d m1 (setBit m0 e) sub w 0 then some [(setBit m1 e, m0)] else none
  | 4 =>
    -- KILL_FORB tag vpack
    let tag := arg % 16
    let vpack := arg / 16
    if checkForb numV m1 tag vpack then some [] else none
  | 5 =>
    -- PROP_FORB u v tag vpack
    let u := arg % 16
    let v := (arg / 16) % 16
    let tag := (arg / 256) % 16
    let vpack := arg / 4096
    if Nat.ble (u + 1) v && Nat.ble (v + 1) numV &&
       checkForb numV (setBit m1 (pairIdx u v)) tag vpack then
      some [(m1, setBit m0 (pairIdx u v))]
    else none
  | 6 =>
    -- CANON idx ppack
    let idx := arg % 128
    let ppack := arg / 128
    if checkCanon numV d fixN0 targets m1 m0 idx ppack then some [] else none
  | _ => none

def runList (numV d : ℕ) (fixN0 : Bool) (targets : List (ℕ × ℕ))
    (code : List ℕ) (stk : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  match code with
  | [] => some stk
  | inst :: rest =>
    match stk with
    | [] => none
    | (m1, m0) :: srest =>
      withStrictNat m1 fun m1' =>
        withStrictNat m0 fun m0' =>
          match execInst numV d fixN0 targets inst m1' m0' with
          | none => none
          | some pushed => runList numV d fixN0 targets rest (pushed ++ srest)

def runBlock (numV d : ℕ) (fixN0 : Bool) (targets : List (ℕ × ℕ))
    (b : CodeBlock) (stk : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  match b with
  | .seq xs => runList numV d fixN0 targets xs stk
  | .cat l r =>
    match runBlock numV d fixN0 targets l stk with
    | none => none
    | some stk' => runBlock numV d fixN0 targets r stk'

def checkBlock (numV d : ℕ) (fixN0 : Bool) (targets : List (ℕ × ℕ))
    (b : CodeBlock) (init : List (ℕ × ℕ)) : Bool :=
  match runBlock numV d fixN0 targets b init with
  | some [] => true
  | _ => false

theorem execInst_sound {n d extra1 extra0 inst m1 m0 : ℕ}
    {fixN0 : Bool} {targets pushed : List (ℕ × ℕ)}
    (hextra : fixN0 = false → extra1 = 0 ∧ extra0 = 0)
    (hsupp : fixN0 = true →
      maskSupportedLe (n + 1) d extra1 = true ∧ maskSupportedLe (n + 1) d extra0 = true)
    (htargets : ∀ p ∈ targets, MaskCovered n d extra1 extra0 p.1 p.2)
    (hexec : execInst (n + 1) d fixN0 targets inst m1 m0 = some pushed)
    (hpushed : ∀ p ∈ pushed, MaskCovered n d extra1 extra0 p.1 p.2) :
    MaskCovered n d extra1 extra0 m1 m0 := by
  unfold execInst at hexec
  have hop_lt : inst % 8 < 8 := Nat.mod_lt _ (by omega)
  generalize inst % 8 = op at hexec hop_lt
  generalize inst / 8 = arg at hexec
  have hcases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- op 0: BRANCH
    simp only at hexec
    split_ifs at hexec with hcond
    injection hexec with hEq; subst hEq
    rw [Bool.and_eq_true] at hcond
    have hlt : arg % 16 < (arg / 16) % 16 := Nat.le_of_ble_eq_true hcond.1
    have hvn : (arg / 16) % 16 < n + 1 := Nat.le_of_ble_eq_true hcond.2
    have hun : arg % 16 < n + 1 := lt_trans hlt hvn
    intro G hG hex_m hm
    by_cases hadj : G.Adj ⟨arg % 16, hun⟩ ⟨(arg / 16) % 16, hvn⟩
    · have hm1 := matchesMasks_setBit_m1 hm hlt hadj
      dsimp only at hm1
      exact hpushed (setBit m1 (pairIdx (arg % 16) ((arg / 16) % 16)), m0) (by simp) G hG hex_m hm1
    · have hm0 := matchesMasks_setBit_m0 hm hlt hadj
      dsimp only at hm0
      exact hpushed (m1, setBit m0 (pairIdx (arg % 16) ((arg / 16) % 16))) (by simp) G hG hex_m hm0
  · -- op 1: COLOR
    simp only at hexec
    split_ifs at hexec with hcol
    injection hexec with hEq; subst hEq
    intro G _ _ hm
    exact checkColoring_sound hm hcol
  · -- op 2: KILL_DEG
    simp only at hexec
    split_ifs at hexec with hk
    injection hexec with hEq; subst hEq
    intro G hG _ hm
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    rcases hG with ⟨⟨pts, hUDG⟩, hmin, hmax, hstar⟩
    exact False.elim (checkDegKill_sound (udg_k23_free hUDG) hmin hmax hstar hm hk)
  · -- op 3: PROP_DEG
    simp only at hexec
    split_ifs at hexec with hbad hdir hk0 hk1
    · injection hexec with hEq; subst hEq
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hbad
      have hlt : (arg / 16) % 16 < (arg / 256) % 16 := Nat.le_of_ble_eq_true hbad.1
      have hvn : (arg / 256) % 16 < n + 1 := Nat.le_of_ble_eq_true hbad.2
      have hun : (arg / 16) % 16 < n + 1 := lt_trans hlt hvn
      intro G hG hex_m hm
      have hnadj : ¬ G.Adj ⟨(arg / 16) % 16, hun⟩ ⟨(arg / 256) % 16, hvn⟩ := by
        intro hadj
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        rcases hG with ⟨⟨pts, hUDG⟩, hmin, hmax, hstar⟩
        have hm1 := matchesMasks_setBit_m1 hm hlt hadj
        dsimp only at hm1
        exact checkDegKill_sound (udg_k23_free hUDG) hmin hmax hstar hm1 hk0
      have hm0 := matchesMasks_setBit_m0 hm hlt hnadj
      dsimp only at hm0
      exact hpushed (m1, setBit m0 (pairIdx ((arg / 16) % 16) ((arg / 256) % 16)))
        (by simp) G hG hex_m hm0
    · injection hexec with hEq; subst hEq
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hbad
      have hlt : (arg / 16) % 16 < (arg / 256) % 16 := Nat.le_of_ble_eq_true hbad.1
      have hvn : (arg / 256) % 16 < n + 1 := Nat.le_of_ble_eq_true hbad.2
      have hun : (arg / 16) % 16 < n + 1 := lt_trans hlt hvn
      intro G hG hex_m hm
      have hadj : G.Adj ⟨(arg / 16) % 16, hun⟩ ⟨(arg / 256) % 16, hvn⟩ := by
        by_contra hnadj
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        rcases hG with ⟨⟨pts, hUDG⟩, hmin, hmax, hstar⟩
        have hm0 := matchesMasks_setBit_m0 hm hlt hnadj
        dsimp only at hm0
        exact checkDegKill_sound (udg_k23_free hUDG) hmin hmax hstar hm0 hk1
      have hm1 := matchesMasks_setBit_m1 hm hlt hadj
      dsimp only at hm1
      exact hpushed (setBit m1 (pairIdx ((arg / 16) % 16) ((arg / 256) % 16)), m0)
        (by simp) G hG hex_m hm1
  · -- op 4: KILL_FORB
    simp only at hexec
    split_ifs at hexec with hf
    injection hexec with hEq; subst hEq
    intro G hG _ hm
    rcases hG with ⟨⟨pts, hUDG⟩, _, _, _⟩
    exact False.elim (checkForb_sound hUDG hm hf)
  · -- op 5: PROP_FORB
    simp only at hexec
    split_ifs at hexec with hf
    injection hexec with hEq; subst hEq
    simp only [Bool.and_eq_true] at hf
    rcases hf with ⟨⟨huv, hvn⟩, hforb⟩
    have hlt : arg % 16 < (arg / 16) % 16 := Nat.le_of_ble_eq_true huv
    have hvn' : (arg / 16) % 16 < n + 1 := Nat.le_of_ble_eq_true hvn
    have hun : arg % 16 < n + 1 := lt_trans hlt hvn'
    intro G hG hex_m hm
    have hnadj : ¬ G.Adj ⟨arg % 16, hun⟩ ⟨(arg / 16) % 16, hvn'⟩ := by
      intro hadj
      rcases hG with ⟨⟨pts, hUDG⟩, _, _, _⟩
      have hm1 := matchesMasks_setBit_m1 hm hlt hadj
      dsimp only at hm1
      exact checkForb_sound hUDG hm1 hforb
    have hm0 := matchesMasks_setBit_m0 hm hlt hnadj
    dsimp only at hm0
    exact hpushed (m1, setBit m0 (pairIdx (arg % 16) ((arg / 16) % 16)))
      (by simp) G hG hex_m hm0
  · -- op 6: CANON
    simp only at hexec
    split_ifs at hexec with hc
    injection hexec with hEq; subst hEq
    exact checkCanon_sound hextra hsupp htargets hc
  · simp at hexec
theorem runList_sound {n d extra1 extra0 : ℕ} {fixN0 : Bool} {targets : List (ℕ × ℕ)}
    (hextra : fixN0 = false → extra1 = 0 ∧ extra0 = 0)
    (hsupp : fixN0 = true →
      maskSupportedLe (n + 1) d extra1 = true ∧ maskSupportedLe (n + 1) d extra0 = true)
    (htargets : ∀ p ∈ targets, MaskCovered n d extra1 extra0 p.1 p.2) :
    ∀ (code : List ℕ) (stk out : List (ℕ × ℕ)),
      runList (n + 1) d fixN0 targets code stk = some out →
      (∀ p ∈ out, MaskCovered n d extra1 extra0 p.1 p.2) →
      (∀ p ∈ stk, MaskCovered n d extra1 extra0 p.1 p.2) := by
  intro code
  induction code with
  | nil =>
    intro stk out hrun hout
    injection hrun with hEq; subst hEq; exact hout
  | cons inst rest ih =>
    intro stk out hrun hout
    cases stk with
    | nil => simp [runList] at hrun
    | cons top srest =>
      dsimp [runList] at hrun
      rw [withStrictNat_eq, withStrictNat_eq] at hrun
      cases hexec : execInst (n + 1) d fixN0 targets inst top.1 top.2 with
      | none => rw [hexec] at hrun; simp at hrun
      | some pushed =>
        rw [hexec] at hrun
        have hall := ih (pushed ++ srest) out hrun hout
        have hpushed : ∀ p ∈ pushed, MaskCovered n d extra1 extra0 p.1 p.2 :=
          fun p hp => hall p (List.mem_append_left _ hp)
        have htop := execInst_sound hextra hsupp htargets hexec hpushed
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact htop
        · exact hall p (List.mem_append_right _ hmem)

theorem runBlock_sound {n d extra1 extra0 : ℕ} {fixN0 : Bool} {targets : List (ℕ × ℕ)}
    (hextra : fixN0 = false → extra1 = 0 ∧ extra0 = 0)
    (hsupp : fixN0 = true →
      maskSupportedLe (n + 1) d extra1 = true ∧ maskSupportedLe (n + 1) d extra0 = true)
    (htargets : ∀ p ∈ targets, MaskCovered n d extra1 extra0 p.1 p.2) :
    ∀ (b : CodeBlock) (stk out : List (ℕ × ℕ)),
      runBlock (n + 1) d fixN0 targets b stk = some out →
      (∀ p ∈ out, MaskCovered n d extra1 extra0 p.1 p.2) →
      (∀ p ∈ stk, MaskCovered n d extra1 extra0 p.1 p.2) := by
  intro b
  induction b with
  | seq xs => exact runList_sound hextra hsupp htargets xs
  | cat l r ihl ihr =>
    intro stk out hrun hout
    dsimp [runBlock] at hrun
    cases hl : runBlock (n + 1) d fixN0 targets l stk with
    | none => rw [hl] at hrun; simp at hrun
    | some mid =>
      rw [hl] at hrun
      exact ihl stk mid hl (ihr mid out hrun hout)

theorem checkBlock_sound {n d extra1 extra0 : ℕ} {fixN0 : Bool} {targets : List (ℕ × ℕ)}
    (hextra : fixN0 = false → extra1 = 0 ∧ extra0 = 0)
    (hsupp : fixN0 = true →
      maskSupportedLe (n + 1) d extra1 = true ∧ maskSupportedLe (n + 1) d extra0 = true)
    (htargets : ∀ p ∈ targets, MaskCovered n d extra1 extra0 p.1 p.2)
    {b : CodeBlock} {init : List (ℕ × ℕ)}
    (hok : checkBlock (n + 1) d fixN0 targets b init = true) :
    ∀ p ∈ init, MaskCovered n d extra1 extra0 p.1 p.2 := by
  unfold checkBlock at hok
  cases hrun : runBlock (n + 1) d fixN0 targets b init with
  | none => rw [hrun] at hok; simp at hok
  | some out =>
    rw [hrun] at hok
    cases out with
    | nil =>
      exact runBlock_sound hextra hsupp htargets b init [] hrun (fun _ h => False.elim (List.not_mem_nil h))
    | cons _ _ => simp at hok

/-! ## Star-Root Initialization and Mask Combination Helpers -/

def maskOr (numEdges mA mB : ℕ) : ℕ :=
  match numEdges with
  | 0 => mA
  | e + 1 =>
    let cur := maskOr e mA mB
    if hasBit mB e then setBit cur e else cur

theorem hasBit_maskOr_of_left {numEdges mA mB k : ℕ} (h : hasBit mA k = true) :
    hasBit (maskOr numEdges mA mB) k = true := by
  induction numEdges with
  | zero => exact h
  | succ e ih =>
    dsimp [maskOr]
    split_ifs
    · exact hasBit_setBit_mono ih
    · exact ih

theorem hasBit_maskOr_of_right {numEdges mA mB k : ℕ} (hk : k < numEdges) (h : hasBit mB k = true) :
    hasBit (maskOr numEdges mA mB) k = true := by
  induction numEdges with
  | zero => omega
  | succ e ih =>
    dsimp [maskOr]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · split_ifs
      · exact hasBit_setBit_mono (ih hlt)
      · exact ih hlt
    · simp only [h, ↓reduceIte]
      exact hasBit_setBit_self _ _

theorem hasBit_maskOr_iff {numEdges mA mB k : ℕ} :
    hasBit (maskOr numEdges mA mB) k = true → (hasBit mA k = true ∨ hasBit mB k = true) := by
  induction numEdges with
  | zero => intro h; exact Or.inl h
  | succ e ih =>
    dsimp [maskOr]
    split_ifs with hB
    · intro hset
      rw [hasBit_setBit_eq] at hset
      split_ifs at hset with hke
      · subst hke; exact Or.inr hB
      · exact ih hset
    · exact ih

theorem matchesMasks_maskOr {numV : ℕ} {G : SimpleGraph (Fin numV)} {mA1 mA0 mB1 mB0 : ℕ}
    (hA : matchesMasks G mA1 mA0) (hB : matchesMasks G mB1 mB0) (numEdges : ℕ) :
    matchesMasks G (maskOr numEdges mA1 mB1) (maskOr numEdges mA0 mB0) := by
  refine ⟨?_, ?_⟩
  · intro u v hlt hb
    rcases hasBit_maskOr_iff hb with h1 | h2
    · exact hA.1 u v hlt h1
    · exact hB.1 u v hlt h2
  · intro u v hlt hb
    rcases hasBit_maskOr_iff hb with h1 | h2
    · exact hA.2 u v hlt h1
    · exact hB.2 u v hlt h2

def starInitGo (d v m1 m0 : ℕ) : ℕ × ℕ :=
  match v with
  | 0 => (m1, m0)
  | k + 1 =>
    if k = 0 then (m1, m0)
    else if k ≤ d then starInitGo d k (setBit m1 (pairIdx 0 k)) m0
    else starInitGo d k m1 (setBit m0 (pairIdx 0 k))

/-- Initial `(m1, m0)` masks encoding `N_G(0) = {1, ..., d}` on `Fin numV`. -/
def starInitMasks (numV d : ℕ) : ℕ × ℕ :=
  starInitGo d numV 0 0

theorem matchesMasks_zero {numV : ℕ} (G : SimpleGraph (Fin numV)) : matchesMasks G 0 0 :=
  ⟨fun _ _ _ h => by simp [hasBit] at h, fun _ _ _ h => by simp [hasBit] at h⟩

theorem matchesMasks_starInit {n d : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hstar : ∀ i : Fin (n + 1), i ≠ 0 → (G.Adj 0 i ↔ i.val ≤ d)) :
    matchesMasks G (starInitMasks (n + 1) d).1 (starInitMasks (n + 1) d).2 := by
  let zFin : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hz0 : zFin = 0 := Fin.ext (Nat.zero_mod (n + 1)).symm
  have hgo : ∀ (v m1 m0 : ℕ), v ≤ n + 1 → matchesMasks G m1 m0 →
      matchesMasks G (starInitGo d v m1 m0).1 (starInitGo d v m1 m0).2 := by
    intro v
    induction v with
    | zero => intro m1 m0 _ hm; exact hm
    | succ k ih =>
      intro m1 m0 hle hm
      rw [starInitGo]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; exact hm
      · simp only [hk0, ↓reduceIte]
        let kFin : Fin (n + 1) := ⟨k, by omega⟩
        have hlt0 : zFin.val < kFin.val := by change 0 < k; omega
        have hne0 : kFin ≠ 0 := by
          rw [← hz0]
          exact fun h => hk0 (congrArg Fin.val h)
        by_cases hkd : k ≤ d
        · simp only [hkd, ↓reduceIte]
          have hadj : G.Adj zFin kFin := by
            rw [hz0]; exact (hstar kFin hne0).mpr hkd
          have hm1 := matchesMasks_setBit_m1 hm hlt0 hadj
          dsimp only [zFin, kFin] at hm1
          exact ih (setBit m1 (pairIdx 0 k)) m0 (by omega) hm1
        · simp only [hkd, ↓reduceIte]
          have hnadj : ¬ G.Adj zFin kFin := by
            rw [hz0]; exact fun hadj => hkd ((hstar kFin hne0).mp hadj)
          have hm0 := matchesMasks_setBit_m0 hm hlt0 hnadj
          dsimp only [zFin, kFin] at hm0
          exact ih m1 (setBit m0 (pairIdx 0 k)) (by omega) hm0
  exact hgo (n + 1) 0 0 (le_refl _) (matchesMasks_zero G)

/-- Direct single-stage certificate theorem (sufficient for small `(n, d)` or canonical batches):
if `checkBlock (n + 1) d false [] b [starInitMasks (n + 1) d] = true`, then every `StarValidUDG n d`
admits a `(7 : 2)`-coloring. -/
theorem starValidUDG_colorable_of_direct {n d : ℕ} {b : CodeBlock}
    (hok : checkBlock (n + 1) d false [] b [starInitMasks (n + 1) d] = true)
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col := by
  have hcov := checkBlock_sound
    (extra1 := 0) (extra0 := 0)
    (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h)
    (fun _ hp => False.elim (List.not_mem_nil hp)) hok
    (starInitMasks (n + 1) d) (by simp)
  exact hcov G hG (matchesMasks_zero G) (matchesMasks_starInit hG.2.2.2)

/-- Discharges all combined `(nh, r)` pair obligations for a slice `nhSlice` via `checkBlock`. -/
theorem pairs_covered_of_checkBlock {n d : ℕ} {nhSlice rTable : List (ℕ × ℕ)} {bPairs : CodeBlock}
    (hPairs : checkBlock (n + 1) d false [] bPairs
      (nhSlice.flatMap fun nh => rTable.map fun r =>
        (maskOr (triNum (n + 1)) nh.1 r.1, maskOr (triNum (n + 1)) nh.2 r.2)) = true) :
    ∀ nh ∈ nhSlice, ∀ r ∈ rTable,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2) := by
  have hPairs_cov := checkBlock_sound
    (extra1 := 0) (extra0 := 0)
    (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h)
    (fun _ hp => False.elim (List.not_mem_nil hp)) hPairs
  intro nh hnh_mem r hr_mem
  exact hPairs_cov (maskOr (triNum (n + 1)) nh.1 r.1, maskOr (triNum (n + 1)) nh.2 r.2) (by
    rw [List.mem_flatMap]
    exact ⟨nh, hnh_mem, List.mem_map.mpr ⟨r, hr_mem, rfl⟩⟩)

/-- Three-stage factored `(S_d × S_r)` certificate theorem with pre-discharged pair coverage
(allowing `nhTable` to be split into fast sub-batches verified by separate `decide` lemmas). -/
theorem starValidUDG_colorable_of_factored_covered {n d : ℕ}
    {nhTable rTable : List (ℕ × ℕ)} {bN bR : CodeBlock}
    (hsupp : (nhTable.all fun nh =>
      maskSupportedLe (n + 1) d nh.1 && maskSupportedLe (n + 1) d nh.2) = true)
    (hPairs_cov : ∀ nh ∈ nhTable, ∀ r ∈ rTable,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2))
    (hR : checkBlock (n + 1) d true rTable bR [starInitMasks (n + 1) d] = true)
    (hN : checkBlock (n + 1) d false nhTable bN [starInitMasks (n + 1) d] = true)
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col := by
  have hnh_cov : ∀ nh ∈ nhTable, MaskCovered n d 0 0 nh.1 nh.2 := by
    intro nh hnh_mem
    have hnh_supp : maskSupportedLe (n + 1) d nh.1 = true ∧
        maskSupportedLe (n + 1) d nh.2 = true := by
      have h1 := List.all_eq_true.mp hsupp nh hnh_mem
      exact (Bool.and_eq_true _ _).mp h1
    have hr_cov : ∀ r ∈ rTable, MaskCovered n d nh.1 nh.2 r.1 r.2 := by
      intro r hr_mem H hH hH_nh hH_r
      exact hPairs_cov nh hnh_mem r hr_mem H hH (matchesMasks_zero H)
        (matchesMasks_maskOr hH_nh hH_r (triNum (n + 1)))
    have hR_cov := checkBlock_sound
      (extra1 := nh.1) (extra0 := nh.2)
      (fun h => by simp at h) (fun _ => hnh_supp) hr_cov hR
      (starInitMasks (n + 1) d) (by simp)
    intro H hH _ hH_nh
    exact hR_cov H hH hH_nh (matchesMasks_starInit hH.2.2.2)
  have hN_cov := checkBlock_sound
    (extra1 := 0) (extra0 := 0)
    (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h) hnh_cov hN
    (starInitMasks (n + 1) d) (by simp)
  exact hN_cov G hG (matchesMasks_zero G) (matchesMasks_starInit hG.2.2.2)

/-- Three-stage factored `(S_d × S_r)` certificate theorem:
- `bN` reduces `(star_m1, star_m0)` onto `nhTable` (each supported on `{0..d}`),
- `bR` reduces `(star_m1, star_m0)` with `fixN0 = true` onto `rTable`,
- `bPairs` discharges every combined pair `maskOr numE nh r` for `nh ∈ nhTable`, `r ∈ rTable`. -/
theorem starValidUDG_colorable_of_factored {n d : ℕ}
    {nhTable rTable : List (ℕ × ℕ)} {bN bR bPairs : CodeBlock}
    (hsupp : (nhTable.all fun nh =>
      maskSupportedLe (n + 1) d nh.1 && maskSupportedLe (n + 1) d nh.2) = true)
    (hPairs : checkBlock (n + 1) d false [] bPairs
      (nhTable.flatMap fun nh => rTable.map fun r =>
        (maskOr (triNum (n + 1)) nh.1 r.1, maskOr (triNum (n + 1)) nh.2 r.2)) = true)
    (hR : checkBlock (n + 1) d true rTable bR [starInitMasks (n + 1) d] = true)
    (hN : checkBlock (n + 1) d false nhTable bN [starInitMasks (n + 1) d] = true)
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col :=
  starValidUDG_colorable_of_factored_covered hsupp (pairs_covered_of_checkBlock hPairs) hR hN hG

/-! ## Multi-Stage Canonical Chain and Slice Composition Combinators -/

theorem maskCovered_step_unfixed {n d : ℕ} {cur nxt : List (ℕ × ℕ)} {b : CodeBlock}
    (hok : checkBlock (n + 1) d false nxt b cur = true)
    (hnxt : ∀ p ∈ nxt, MaskCovered n d 0 0 p.1 p.2) :
    ∀ p ∈ cur, MaskCovered n d 0 0 p.1 p.2 :=
  checkBlock_sound (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h) hnxt hok

theorem maskCovered_end_unfixed {n d : ℕ} {cur : List (ℕ × ℕ)} {b : CodeBlock}
    (hok : checkBlock (n + 1) d false [] b cur = true) :
    ∀ p ∈ cur, MaskCovered n d 0 0 p.1 p.2 :=
  maskCovered_step_unfixed hok (fun _ h => False.elim (List.not_mem_nil h))

theorem maskCovered_step_fixed {n d e1 e0 : ℕ}
    (hsupp : maskSupportedLe (n + 1) d e1 = true ∧ maskSupportedLe (n + 1) d e0 = true)
    {cur nxt : List (ℕ × ℕ)} {b : CodeBlock}
    (hok : checkBlock (n + 1) d true nxt b cur = true)
    (hnxt : ∀ p ∈ nxt, MaskCovered n d e1 e0 p.1 p.2) :
    ∀ p ∈ cur, MaskCovered n d e1 e0 p.1 p.2 :=
  checkBlock_sound (fun h => by simp at h) (fun _ => hsupp) hnxt hok

theorem starValidUDG_colorable_of_init_covered {n d : ℕ}
    (hcov : ∀ p ∈ [starInitMasks (n + 1) d], MaskCovered n d 0 0 p.1 p.2)
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col :=
  hcov (starInitMasks (n + 1) d) (by simp) G hG (matchesMasks_zero G)
    (matchesMasks_starInit hG.2.2.2)

theorem pairs_covered_append_nh {n d : ℕ} {nhA nhB rTable : List (ℕ × ℕ)}
    (hA : ∀ nh ∈ nhA, ∀ r ∈ rTable,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2))
    (hB : ∀ nh ∈ nhB, ∀ r ∈ rTable,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2)) :
    ∀ nh ∈ nhA ++ nhB, ∀ r ∈ rTable,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2) := by
  intro nh hnh r hr
  rcases List.mem_append.mp hnh with h1 | h2
  · exact hA nh h1 r hr
  · exact hB nh h2 r hr

theorem pairs_covered_append_r {n d : ℕ} {nhSlice rA rB : List (ℕ × ℕ)}
    (hA : ∀ nh ∈ nhSlice, ∀ r ∈ rA,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2))
    (hB : ∀ nh ∈ nhSlice, ∀ r ∈ rB,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2)) :
    ∀ nh ∈ nhSlice, ∀ r ∈ rA ++ rB,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2) := by
  intro nh hnh r hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact hA nh hnh r h1
  · exact hB nh hnh r h2

theorem starValidUDG_colorable_of_staged_factored {n d : ℕ}
    {nhTable rTable : List (ℕ × ℕ)}
    (hsupp : (nhTable.all fun nh =>
      maskSupportedLe (n + 1) d nh.1 && maskSupportedLe (n + 1) d nh.2) = true)
    (hPairs_cov : ∀ nh ∈ nhTable, ∀ r ∈ rTable,
      MaskCovered n d 0 0 (maskOr (triNum (n + 1)) nh.1 r.1) (maskOr (triNum (n + 1)) nh.2 r.2))
    (hR_chain : ∀ {e1 e0 : ℕ},
      maskSupportedLe (n + 1) d e1 = true ∧ maskSupportedLe (n + 1) d e0 = true →
      (∀ r ∈ rTable, MaskCovered n d e1 e0 r.1 r.2) →
      ∀ p ∈ [starInitMasks (n + 1) d], MaskCovered n d e1 e0 p.1 p.2)
    (hN_chain : (∀ nh ∈ nhTable, MaskCovered n d 0 0 nh.1 nh.2) →
      ∀ p ∈ [starInitMasks (n + 1) d], MaskCovered n d 0 0 p.1 p.2)
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col := by
  have hnh_cov : ∀ nh ∈ nhTable, MaskCovered n d 0 0 nh.1 nh.2 := by
    intro nh hnh_mem
    have hnh_supp : maskSupportedLe (n + 1) d nh.1 = true ∧
        maskSupportedLe (n + 1) d nh.2 = true := by
      have h1 := List.all_eq_true.mp hsupp nh hnh_mem
      exact (Bool.and_eq_true _ _).mp h1
    have hr_cov : ∀ r ∈ rTable, MaskCovered n d nh.1 nh.2 r.1 r.2 := by
      intro r hr_mem H hH hH_nh hH_r
      exact hPairs_cov nh hnh_mem r hr_mem H hH (matchesMasks_zero H)
        (matchesMasks_maskOr hH_nh hH_r (triNum (n + 1)))
    have hR_init := hR_chain hnh_supp hr_cov (starInitMasks (n + 1) d) (by simp)
    intro H hH _ hH_nh
    exact hR_init H hH hH_nh (matchesMasks_starInit hH.2.2.2)
  exact starValidUDG_colorable_of_init_covered (hN_chain hnh_cov) hG

/-! ## Zero-Overhead Disjoint-Bitmask Addition Combinators (`nh + r`) -/

theorem hasBit_add_of_disjoint {K mA mB : ℕ} (hA : mA < 2 ^ K) (hB : mB % (2 ^ K) = 0) (k : ℕ) :
    hasBit (mA + mB) k = if k < K then hasBit mA k else hasBit mB k := by
  have hmB : mB = 2 ^ K * (mB / 2 ^ K) := by
    have hdm := Nat.div_add_mod mB (2 ^ K)
    omega
  by_cases hk : k < K
  · simp only [hk, ↓reduceIte]
    unfold hasBit
    have hsplit : 2 ^ K = 2 ^ k * (2 * 2 ^ (K - k - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hmul : mA + mB = mA + 2 ^ k * (2 * (2 ^ (K - k - 1) * (mB / 2 ^ K))) := by
      calc mA + mB = mA + 2 ^ K * (mB / 2 ^ K) := by rw [← hmB]
        _ = mA + 2 ^ k * (2 * 2 ^ (K - k - 1)) * (mB / 2 ^ K) := by rw [hsplit]
        _ = mA + 2 ^ k * (2 * (2 ^ (K - k - 1) * (mB / 2 ^ K))) := by ring
    rw [hmul, Nat.add_mul_div_left mA _ (Nat.two_pow_pos k)]
    congr 1; omega
  · simp only [hk, ↓reduceIte]
    unfold hasBit
    have hle : K ≤ k := by omega
    obtain ⟨t, rfl⟩ : ∃ t, k = K + t := ⟨k - K, by omega⟩
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hdiv : (mA + mB) / 2 ^ K = mB / 2 ^ K := by
      conv_lhs => rw [hmB]
      rw [Nat.add_mul_div_left mA _ (Nat.two_pow_pos K), Nat.div_eq_zero_iff.mpr (Or.inr hA), zero_add]
    rw [hdiv]

theorem matchesMasks_add_disjoint {numV K : ℕ} {G : SimpleGraph (Fin numV)}
    {mA1 mA0 mB1 mB0 : ℕ}
    (hA1 : mA1 < 2 ^ K) (hA0 : mA0 < 2 ^ K)
    (hB1 : mB1 % (2 ^ K) = 0) (hB0 : mB0 % (2 ^ K) = 0)
    (hA : matchesMasks G mA1 mA0) (hB : matchesMasks G mB1 mB0) :
    matchesMasks G (mA1 + mB1) (mA0 + mB0) := by
  refine ⟨?_, ?_⟩
  · intro u v hlt hb
    rw [hasBit_add_of_disjoint hA1 hB1] at hb
    split_ifs at hb
    · exact hA.1 u v hlt hb
    · exact hB.1 u v hlt hb
  · intro u v hlt hb
    rw [hasBit_add_of_disjoint hA0 hB0] at hb
    split_ifs at hb
    · exact hA.2 u v hlt hb
    · exact hB.2 u v hlt hb

def nhDisjointOk (numV d : ℕ) (nhTable : List (ℕ × ℕ)) : Bool :=
  let B := 2 ^ triNum (d + 1)
  nhTable.all fun nh =>
    maskSupportedLe numV d nh.1 && maskSupportedLe numV d nh.2 &&
    Nat.ble (nh.1 + 1) B && Nat.ble (nh.2 + 1) B

def rDisjointOk (d : ℕ) (rTable : List (ℕ × ℕ)) : Bool :=
  let B := 2 ^ triNum (d + 1)
  rTable.all fun r => Nat.beq (r.1 % B) 0 && Nat.beq (r.2 % B) 0

theorem pairs_covered_of_checkBlock_add {n d : ℕ} {nhSlice rSlice : List (ℕ × ℕ)} {bPairs : CodeBlock}
    (hPairs : checkBlock (n + 1) d false [] bPairs
      (nhSlice.flatMap fun nh => rSlice.map fun r => (nh.1 + r.1, nh.2 + r.2)) = true) :
    ∀ nh ∈ nhSlice, ∀ r ∈ rSlice, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2) := by
  have hPairs_cov := checkBlock_sound
    (extra1 := 0) (extra0 := 0)
    (fun _ => ⟨rfl, rfl⟩) (fun h => by simp at h)
    (fun _ hp => False.elim (List.not_mem_nil hp)) hPairs
  intro nh hnh_mem r hr_mem
  exact hPairs_cov (nh.1 + r.1, nh.2 + r.2) (by
    rw [List.mem_flatMap]
    exact ⟨nh, hnh_mem, List.mem_map.mpr ⟨r, hr_mem, rfl⟩⟩)

theorem maskCovered_take_drop {n d : ℕ} (k : ℕ) {P : List (ℕ × ℕ)}
    (h1 : ∀ p ∈ P.take k, MaskCovered n d 0 0 p.1 p.2)
    (h2 : ∀ p ∈ P.drop k, MaskCovered n d 0 0 p.1 p.2) :
    ∀ p ∈ P, MaskCovered n d 0 0 p.1 p.2 := by
  intro p hp
  rw [← List.take_append_drop k P] at hp
  rcases List.mem_append.mp hp with ha | hb
  · exact h1 p ha
  · exact h2 p hb

theorem pairs_covered_of_list_covered {n d : ℕ} {nhSlice rSlice : List (ℕ × ℕ)}
    (hcov : ∀ p ∈ (nhSlice.flatMap fun nh => rSlice.map fun r => (nh.1 + r.1, nh.2 + r.2)),
      MaskCovered n d 0 0 p.1 p.2) :
    ∀ nh ∈ nhSlice, ∀ r ∈ rSlice, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2) := by
  intro nh hnh r hr
  exact hcov (nh.1 + r.1, nh.2 + r.2)
    (List.mem_flatMap.mpr ⟨nh, hnh, List.mem_map.mpr ⟨r, hr, rfl⟩⟩)

theorem pairs_covered_append_nh_add {n d : ℕ} {nhA nhB rTable : List (ℕ × ℕ)}
    (hA : ∀ nh ∈ nhA, ∀ r ∈ rTable, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2))
    (hB : ∀ nh ∈ nhB, ∀ r ∈ rTable, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2)) :
    ∀ nh ∈ nhA ++ nhB, ∀ r ∈ rTable, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2) := by
  intro nh hnh r hr
  rcases List.mem_append.mp hnh with h1 | h2
  · exact hA nh h1 r hr
  · exact hB nh h2 r hr

theorem pairs_covered_append_r_add {n d : ℕ} {nhSlice rA rB : List (ℕ × ℕ)}
    (hA : ∀ nh ∈ nhSlice, ∀ r ∈ rA, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2))
    (hB : ∀ nh ∈ nhSlice, ∀ r ∈ rB, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2)) :
    ∀ nh ∈ nhSlice, ∀ r ∈ rA ++ rB, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2) := by
  intro nh hnh r hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact hA nh hnh r h1
  · exact hB nh hnh r h2

theorem starValidUDG_colorable_of_staged_factored_add {n d : ℕ}
    {nhTable rTable : List (ℕ × ℕ)}
    (hnh_ok : nhDisjointOk (n + 1) d nhTable = true)
    (hr_ok : rDisjointOk d rTable = true)
    (hPairs_cov : ∀ nh ∈ nhTable, ∀ r ∈ rTable, MaskCovered n d 0 0 (nh.1 + r.1) (nh.2 + r.2))
    (hR_chain : ∀ {e1 e0 : ℕ},
      maskSupportedLe (n + 1) d e1 = true ∧ maskSupportedLe (n + 1) d e0 = true →
      (∀ r ∈ rTable, MaskCovered n d e1 e0 r.1 r.2) →
      ∀ p ∈ [starInitMasks (n + 1) d], MaskCovered n d e1 e0 p.1 p.2)
    (hN_chain : (∀ nh ∈ nhTable, MaskCovered n d 0 0 nh.1 nh.2) →
      ∀ p ∈ [starInitMasks (n + 1) d], MaskCovered n d 0 0 p.1 p.2)
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col := by
  have hnh_cov : ∀ nh ∈ nhTable, MaskCovered n d 0 0 nh.1 nh.2 := by
    intro nh hnh_mem
    have hnh_all := List.all_eq_true.mp hnh_ok nh hnh_mem
    simp only [Bool.and_eq_true] at hnh_all
    rcases hnh_all with ⟨⟨⟨hs1, hs0⟩, hlt1⟩, hlt0⟩
    have hr_cov : ∀ r ∈ rTable, MaskCovered n d nh.1 nh.2 r.1 r.2 := by
      intro r hr_mem H hH hH_nh hH_r
      have hr_all := List.all_eq_true.mp hr_ok r hr_mem
      simp only [Bool.and_eq_true] at hr_all
      exact hPairs_cov nh hnh_mem r hr_mem H hH (matchesMasks_zero H)
        (matchesMasks_add_disjoint
          (Nat.le_of_ble_eq_true hlt1) (Nat.le_of_ble_eq_true hlt0)
          (Nat.beq_eq.mp hr_all.1) (Nat.beq_eq.mp hr_all.2)
          hH_nh hH_r)
    have hR_init := hR_chain ⟨hs1, hs0⟩ hr_cov (starInitMasks (n + 1) d) (by simp)
    intro H hH _ hH_nh
    exact hR_init H hH hH_nh (matchesMasks_starInit hH.2.2.2)
  exact starValidUDG_colorable_of_init_covered (hN_chain hnh_cov) hG

end TruthMines.Results.PlanarUnitDistanceFractionalBound
