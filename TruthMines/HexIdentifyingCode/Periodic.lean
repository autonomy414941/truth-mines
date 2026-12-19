import TruthMines.HexIdentifyingCode.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Periodic identifying codes: a finite certificate

A periodic code is given by a lattice `⟨(a, 0), (c, d)⟩` of translations (with `a` and
`c + d` even, so that every lattice vector preserves the grid) and a Boolean pattern indexed by
the fundamental domain `[0, a) × [0, d)`. The theorem `isIdentifyingCode_of_check` reduces the
identifying property on the whole infinite grid to a Boolean check over the fundamental domain:
for every vertex `w` of the domain, every pair of distinct vertices of `N[w]` is separated by a
codeword.

The reduction rests on the observation that two vertices with equal (nonempty) traces have a
common neighbour `w` in their closed neighbourhoods, so only pairs inside one closed
neighbourhood need to be checked.
-/

set_option autoImplicit false

namespace TruthMines.HexIdentifyingCode

/-- The vertical neighbour of `p`. -/
def vert (p : ℤ × ℤ) : ℤ × ℤ :=
  if (p.1 + p.2) % 2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1)

/-- The closed neighbourhood of `p` as an explicit list. -/
def nbrList (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [p, (p.1 + 1, p.2), (p.1 - 1, p.2), vert p]

theorem adj_iff {p q : ℤ × ℤ} :
    hexGrid.Adj p q ↔ q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = vert p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [hexGrid, SimpleGraph.fromRel_adj, vert, Int.even_iff, ne_eq, Prod.mk.injEq]
  by_cases h : (x + y) % 2 = 0
  · rw [ite_eq_left h]
    simp only [Prod.mk.injEq]
    omega
  · rw [ite_eq_right h]
    simp only [Prod.mk.injEq]
    omega

theorem mem_closedNbhd_iff {v w : ℤ × ℤ} : w ∈ closedNbhd v ↔ w ∈ nbrList v := by
  simp only [closedNbhd, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, adj_iff, nbrList,
    List.mem_cons, List.not_mem_nil, or_false]

theorem mem_nbrList_comm {v w : ℤ × ℤ} : w ∈ nbrList v ↔ v ∈ nbrList w := by
  rw [← mem_closedNbhd_iff, ← mem_closedNbhd_iff]
  simp only [closedNbhd, Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Translating by a parity-preserving vector translates the closed neighbourhood. -/
theorem mem_nbrList_add {v w t : ℤ × ℤ} (ht : (t.1 + t.2) % 2 = 0) :
    w + t ∈ nbrList (v + t) ↔ w ∈ nbrList v := by
  obtain ⟨x, y⟩ := v
  obtain ⟨x', y'⟩ := w
  obtain ⟨t1, t2⟩ := t
  simp only at ht
  simp only [nbrList, vert, List.mem_cons, List.not_mem_nil, or_false, Prod.mk_add_mk,
    Prod.mk.injEq]
  by_cases h : (x + y) % 2 = 0
  · have h' : (x + t1 + (y + t2)) % 2 = 0 := by omega
    rw [ite_eq_left h, ite_eq_left h']
    simp only [Prod.mk.injEq]
    omega
  · have h' : ¬ (x + t1 + (y + t2)) % 2 = 0 := by omega
    rw [ite_eq_right h, ite_eq_right h']
    simp only [Prod.mk.injEq]
    omega

/-- Index of the cell of `p` in the fundamental domain `[0, a) × [0, d)` of the lattice
`⟨(a, 0), (c, d)⟩`. -/
def cellIndex (a c d : ℤ) (p : ℤ × ℤ) : ℤ :=
  ((p.1 - p.2 / d * c) % a) * d + p.2 % d

/-- The periodic code with lattice `⟨(a, 0), (c, d)⟩` and pattern `pat` on the fundamental
domain (cell `(i, j)` has index `i * d + j`). -/
def inCode (a c d : ℤ) (pat : List Bool) (p : ℤ × ℤ) : Bool :=
  pat.getD (cellIndex a c d p).toNat false

/-- The periodic code as a set of vertices. -/
def periodicCode (a c d : ℤ) (pat : List Bool) : Set (ℤ × ℤ) :=
  {p | inCode a c d pat p = true}

theorem cellIndex_translate (a c d : ℤ) (hd : d ≠ 0) (p : ℤ × ℤ) (m k : ℤ) :
    cellIndex a c d (p + (m * a + k * c, k * d)) = cellIndex a c d p := by
  obtain ⟨x, y⟩ := p
  simp only [cellIndex, Prod.mk_add_mk]
  have h1 : (y + k * d) / d = y / d + k := by
    rw [Int.add_mul_ediv_right _ _ hd]
  have h2 : (y + k * d) % d = y % d := Int.add_mul_emod_self_right y k d
  rw [h1, h2]
  have h3 : x + (m * a + k * c) - (y / d + k) * c = (x - y / d * c) + m * a := by ring
  rw [h3, Int.add_mul_emod_self_right]

/-- Every vertex is a lattice translate of a vertex of the fundamental domain. -/
theorem exists_domain_translate (a c d : ℤ) (ha : 0 < a) (hd : 0 < d) (p : ℤ × ℤ) :
    ∃ i j m k : ℤ, 0 ≤ i ∧ i < a ∧ 0 ≤ j ∧ j < d ∧
      p = (i, j) + (m * a + k * c, k * d) := by
  obtain ⟨x, y⟩ := p
  refine ⟨(x - y / d * c) % a, y % d, (x - y / d * c) / a, y / d,
    Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha, Int.emod_nonneg _ hd.ne',
    Int.emod_lt_of_pos _ hd, ?_⟩
  have e1 := Int.emod_add_ediv_mul (x - y / d * c) a
  have e2 := Int.emod_add_ediv_mul y d
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · linear_combination -e1
  · linear_combination -e2

/-- Boolean check: every closed neighbourhood of the fundamental domain meets the code. -/
def checkDom (a c d : ℤ) (pat : List Bool) : Bool :=
  (List.range a.toNat).all fun i => (List.range d.toNat).all fun j =>
    (nbrList ((i : ℤ), (j : ℤ))).any fun e => inCode a c d pat e

/-- `e` separates `u` from `v`: it is a codeword in exactly one of the two closed
neighbourhoods. -/
def separates (a c d : ℤ) (pat : List Bool) (u v : ℤ × ℤ) : Bool :=
  ((nbrList u).any fun e => !((nbrList v).contains e) && inCode a c d pat e) ||
    ((nbrList v).any fun e => !((nbrList u).contains e) && inCode a c d pat e)

/-- Boolean check: inside every closed neighbourhood of the fundamental domain, every two
distinct vertices are separated by a codeword. -/
def checkSep (a c d : ℤ) (pat : List Bool) : Bool :=
  (List.range a.toNat).all fun i => (List.range d.toNat).all fun j =>
    (nbrList ((i : ℤ), (j : ℤ))).all fun u => (nbrList ((i : ℤ), (j : ℤ))).all fun v =>
      u == v || separates a c d pat u v

section Translate

variable {a c d : ℤ} {pat : List Bool}

theorem inCode_translate (hd : d ≠ 0) (p : ℤ × ℤ) (m k : ℤ) :
    inCode a c d pat (p + (m * a + k * c, k * d)) = inCode a c d pat p := by
  simp only [inCode, cellIndex_translate a c d hd]

theorem translate_parity (ha : a % 2 = 0) (hcd : (c + d) % 2 = 0) (m k : ℤ) :
    ((m * a + k * c, k * d) : ℤ × ℤ).1 + ((m * a + k * c, k * d) : ℤ × ℤ).2 =
      2 * (m * (a / 2) + k * ((c + d) / 2)) := by
  simp only
  have e1 := Int.emod_add_ediv_mul a 2
  have e2 := Int.emod_add_ediv_mul (c + d) 2
  rw [ha] at e1
  rw [hcd] at e2
  linear_combination (-m) * e1 + (-k) * e2

end Translate

/-- The finite check certifies an identifying code of the whole hexagonal grid. -/
theorem isIdentifyingCode_of_check (a c d : ℤ) (pat : List Bool) (ha : 0 < a) (hd : 0 < d)
    (ha2 : a % 2 = 0) (hcd : (c + d) % 2 = 0)
    (hdom : checkDom a c d pat = true) (hsep : checkSep a c d pat = true) :
    IsIdentifyingCode (periodicCode a c d pat) := by
  have hpar : ∀ m k : ℤ, (((m * a + k * c, k * d) : ℤ × ℤ).1 +
      ((m * a + k * c, k * d) : ℤ × ℤ).2) % 2 = 0 := by
    intro m k
    rw [translate_parity ha2 hcd m k]
    omega
  have hdom' : ∀ i j : ℤ, 0 ≤ i → i < a → 0 ≤ j → j < d →
      ∃ e ∈ nbrList (i, j), inCode a c d pat e = true := by
    intro i j hi0 hi hj0 hj
    have := hdom
    simp only [checkDom, List.all_eq_true, List.mem_range, List.any_eq_true] at this
    have hi' : i.toNat < a.toNat := by omega
    have hj' : j.toNat < d.toNat := by omega
    obtain ⟨e, he, hce⟩ := this i.toNat hi' j.toNat hj'
    refine ⟨e, ?_, hce⟩
    rwa [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at he
  have hsep' : ∀ i j : ℤ, 0 ≤ i → i < a → 0 ≤ j → j < d →
      ∀ u ∈ nbrList (i, j), ∀ v ∈ nbrList (i, j), u ≠ v →
        separates a c d pat u v = true := by
    intro i j hi0 hi hj0 hj u hu v hv huv
    have := hsep
    simp only [checkSep, List.all_eq_true, List.mem_range] at this
    have hi' : i.toNat < a.toNat := by omega
    have hj' : j.toNat < d.toNat := by omega
    have h := this i.toNat hi' j.toNat hj'
    rw [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at h
    have h2 := h u hu v hv
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 huv
    · exact h2
  constructor
  · intro v
    obtain ⟨i, j, m, k, hi0, hi, hj0, hj, rfl⟩ := exists_domain_translate a c d ha hd v
    obtain ⟨e, he, hce⟩ := hdom' i j hi0 hi hj0 hj
    refine ⟨e + (m * a + k * c, k * d), ?_, ?_⟩
    · rw [mem_closedNbhd_iff, mem_nbrList_add (hpar m k)]
      exact he
    · show inCode a c d pat _ = true
      rw [inCode_translate hd.ne']
      exact hce
  · intro u v huv
    by_contra hne
    -- a codeword in `N[v]` is a common closed neighbour of `u` and `v`
    obtain ⟨w, hwv, hwC⟩ := (show (closedNbhd v ∩ periodicCode a c d pat).Nonempty from by
      obtain ⟨i, j, m, k, hi0, hi, hj0, hj, rfl⟩ := exists_domain_translate a c d ha hd v
      obtain ⟨e, he, hce⟩ := hdom' i j hi0 hi hj0 hj
      refine ⟨e + (m * a + k * c, k * d), ?_, ?_⟩
      · rw [mem_closedNbhd_iff, mem_nbrList_add (hpar m k)]
        exact he
      · show inCode a c d pat _ = true
        rw [inCode_translate hd.ne']
        exact hce)
    have hwu : w ∈ closedNbhd u := by
      have : w ∈ closedNbhd u ∩ periodicCode a c d pat := by
        rw [huv]
        exact ⟨hwv, hwC⟩
      exact this.1
    obtain ⟨i, j, m, k, hi0, hi, hj0, hj, rfl⟩ := exists_domain_translate a c d ha hd w
    set t : ℤ × ℤ := (m * a + k * c, k * d) with ht_def
    have ht := hpar m k
    rw [mem_closedNbhd_iff, mem_nbrList_comm] at hwu hwv
    -- pull `u` and `v` back to the fundamental domain
    have hu0 : u - t ∈ nbrList (i, j) := by
      have := hwu
      rw [show u = (u - t) + t by abel, mem_nbrList_add ht] at this
      exact this
    have hv0 : v - t ∈ nbrList (i, j) := by
      have := hwv
      rw [show v = (v - t) + t by abel, mem_nbrList_add ht] at this
      exact this
    have hne0 : u - t ≠ v - t := by
      intro h
      exact hne (sub_left_injective h)
    have hs := hsep' i j hi0 hi hj0 hj (u - t) hu0 (v - t) hv0 hne0
    have key : ∀ e : ℤ × ℤ, (e ∈ nbrList (u - t) ∧ inCode a c d pat e = true) ↔
        (e ∈ nbrList (v - t) ∧ inCode a c d pat e = true) := by
      intro e
      have h1 : e + t ∈ closedNbhd u ∩ periodicCode a c d pat ↔
          e + t ∈ closedNbhd v ∩ periodicCode a c d pat := by rw [huv]
      simp only [Set.mem_inter_iff, mem_closedNbhd_iff, periodicCode, Set.mem_ofPred_eq] at h1
      rw [show u = (u - t) + t by abel, show v = (v - t) + t by abel,
        mem_nbrList_add ht, mem_nbrList_add ht, ht_def, inCode_translate hd.ne'] at h1
      exact h1
    simp only [separates, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at hs
    rcases hs with ⟨e, he, hnot, hce⟩ | ⟨e, he, hnot, hce⟩
    · have h3 := ((key e).1 ⟨he, hce⟩).1
      have h4 : (nbrList (v - t)).contains e = true := List.contains_iff_mem.mpr h3
      rw [hnot] at h4
      exact Bool.false_ne_true h4
    · have h3 := ((key e).2 ⟨he, hce⟩).1
      have h4 : (nbrList (u - t)).contains e = true := List.contains_iff_mem.mpr h3
      rw [hnot] at h4
      exact Bool.false_ne_true h4

end TruthMines.HexIdentifyingCode
