import TruthMines.KingLocatingDominating.Ball
import Mathlib.Tactic.LinearCombination

/-!
# Periodic locating-dominating codes of the king grid

A periodic code with period lattice `⟨(a, 0), (c, d)⟩` is described by its pattern on the
fundamental domain `[0, a) × [0, d)`. Two finite Boolean checks certify that it is a
radius-`r` locating-dominating code of the whole king grid:

* every vertex of the fundamental domain is a codeword or sees a codeword within
  Chebyshev distance `r`;
* for every vertex `v` of the fundamental domain and every offset `t ≠ 0` with
  `|t|∞ ≤ 2r`, if neither `v` nor `v + t` is a codeword then some codeword lies in exactly
  one of the two balls.

Pairs further apart need no check: two vertices outside the code with equal (nonempty)
traces share a codeword, so they are within distance `2r`.
-/

set_option autoImplicit false

namespace TruthMines.KingLocatingDominating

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

theorem inCode_translate {a c d : ℤ} {pat : List Bool} (hd : d ≠ 0) (p : ℤ × ℤ) (m k : ℤ) :
    inCode a c d pat (p + (m * a + k * c, k * d)) = inCode a c d pat p := by
  simp only [inCode, cellIndex_translate a c d hd]

/-- Every vertex is a translate of a vertex of the fundamental domain by a period. -/
theorem exists_domain_period {a c d : ℤ} {pat : List Bool} (ha : 0 < a) (hd : 0 < d)
    (v : ℤ × ℤ) :
    ∃ i j : ℤ, ∃ l : ℤ × ℤ, 0 ≤ i ∧ i < a ∧ 0 ≤ j ∧ j < d ∧ v = (i, j) + l ∧
      ∀ p, inCode a c d pat (p + l) = inCode a c d pat p := by
  obtain ⟨i, j, m, k, hi0, hi, hj0, hj, h⟩ := exists_domain_translate a c d ha hd v
  exact ⟨i, j, _, hi0, hi, hj0, hj, h, fun p => inCode_translate hd.ne' p m k⟩

/-- The integers in `[-r, r]`. -/
def ints (r : ℕ) : List ℤ :=
  (List.range (2 * r + 1)).map fun i : ℕ => (i : ℤ) - r

theorem mem_ints {r : ℕ} {x : ℤ} : x ∈ ints r ↔ -(r : ℤ) ≤ x ∧ x ≤ r := by
  unfold ints
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(x + r).toNat, by rw [List.mem_range]; omega, by omega⟩

/-- The offsets `[-r, r]²`. -/
def offsets (r : ℕ) : List (ℤ × ℤ) :=
  (ints r).flatMap fun x => (ints r).map fun y => (x, y)

theorem mem_offsets {r : ℕ} {s : ℤ × ℤ} :
    s ∈ offsets r ↔ -(r : ℤ) ≤ s.1 ∧ s.1 ≤ r ∧ -(r : ℤ) ≤ s.2 ∧ s.2 ≤ r := by
  unfold offsets
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hs⟩
    rw [List.mem_map] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    rw [mem_ints] at hx hy
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨s.1, mem_ints.mpr ⟨h1, h2⟩, List.mem_map.mpr ⟨s.2, mem_ints.mpr ⟨h3, h4⟩, rfl⟩⟩

/-- `q` lies in the radius-`r` ball around `p` (Chebyshev distance at most `r`). -/
def inBall (r : ℕ) (p q : ℤ × ℤ) : Bool :=
  decide (-(r : ℤ) ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ r ∧ -(r : ℤ) ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ r)

/-- Some codeword lies in exactly one of the radius-`r` balls around `u` and `v`. -/
def separates (a c d : ℤ) (pat : List Bool) (r : ℕ) (u v : ℤ × ℤ) : Bool :=
  ((offsets r).any fun s => inCode a c d pat (u + s) && !inBall r v (u + s)) ||
    ((offsets r).any fun s => inCode a c d pat (v + s) && !inBall r u (v + s))

/-- Boolean check: every vertex of the fundamental domain is a codeword or has a codeword
within distance `r`. -/
def checkDom (a c d : ℤ) (pat : List Bool) (r : ℕ) : Bool :=
  (List.range a.toNat).all fun i => (List.range d.toNat).all fun j =>
    inCode a c d pat ((i : ℤ), (j : ℤ)) ||
      (offsets r).any fun s => inCode a c d pat (((i : ℤ), (j : ℤ)) + s)

/-- Boolean check: every vertex `v` of the fundamental domain outside the code is separated
from every vertex `v + t` outside the code with `0 < |t|∞ ≤ 2r`. -/
def checkSep (a c d : ℤ) (pat : List Bool) (r : ℕ) : Bool :=
  (List.range a.toNat).all fun i => (List.range d.toNat).all fun j =>
    (offsets (2 * r)).all fun t =>
      t == (0, 0) || inCode a c d pat ((i : ℤ), (j : ℤ)) ||
        inCode a c d pat (((i : ℤ), (j : ℤ)) + t) ||
          separates a c d pat r ((i : ℤ), (j : ℤ)) (((i : ℤ), (j : ℤ)) + t)

/-- The finite checks certify a radius-`r` locating-dominating code of the king grid. -/
theorem isLocatingDominating_of_check (a c d : ℤ) (pat : List Bool) (r : ℕ) (ha : 0 < a)
    (hd : 0 < d) (hdom : checkDom a c d pat r = true) (hsep : checkSep a c d pat r = true) :
    IsLocatingDominating r (periodicCode a c d pat) := by
  have hdom' : ∀ i j : ℤ, 0 ≤ i → i < a → 0 ≤ j → j < d →
      inCode a c d pat (i, j) = true ∨ ∃ s ∈ offsets r, inCode a c d pat ((i, j) + s) = true := by
    intro i j hi0 hi hj0 hj
    have := hdom
    simp only [checkDom, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      List.any_eq_true] at this
    have hi' : i.toNat < a.toNat := by omega
    have hj' : j.toNat < d.toNat := by omega
    have h := this i.toNat hi' j.toNat hj'
    rwa [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at h
  have hsep' : ∀ i j : ℤ, 0 ≤ i → i < a → 0 ≤ j → j < d → ∀ t ∈ offsets (2 * r),
      t = (0, 0) ∨ inCode a c d pat (i, j) = true ∨ inCode a c d pat ((i, j) + t) = true ∨
        separates a c d pat r (i, j) ((i, j) + t) = true := by
    intro i j hi0 hi hj0 hj t ht
    have := hsep
    simp only [checkSep, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      or_assoc] at this
    have hi' : i.toNat < a.toNat := by omega
    have hj' : j.toNat < d.toNat := by omega
    have h := this i.toNat hi' j.toNat hj'
    rw [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at h
    exact h t ht
  have dom : ∀ v, v ∉ periodicCode a c d pat → (ball r v ∩ periodicCode a c d pat).Nonempty := by
    intro v hv
    obtain ⟨i, j, ⟨l1, l2⟩, hi0, hi, hj0, hj, rfl, hper⟩ :=
      exists_domain_period (pat := pat) ha hd v
    have hv' : inCode a c d pat (i, j) = false := by
      have : inCode a c d pat ((i, j) + (l1, l2)) ≠ true := hv
      rw [hper] at this
      simpa using this
    rcases hdom' i j hi0 hi hj0 hj with h | ⟨⟨s1, s2⟩, hs, hcs⟩
    · rw [hv'] at h
      exact absurd h Bool.false_ne_true
    · refine ⟨(i, j) + (s1, s2) + (l1, l2), ?_, ?_⟩
      · rw [mem_ball_iff]
        rw [mem_offsets] at hs
        simp only [Prod.mk_add_mk, abs_le] at hs ⊢
        omega
      · show inCode a c d pat _ = true
        rw [hper]
        exact hcs
  refine ⟨dom, ?_⟩
  intro u v hu hv huv
  by_contra hne
  obtain ⟨w, hwv, hwC⟩ := dom v hv
  have hwu : w ∈ ball r u := by
    have : w ∈ ball r u ∩ periodicCode a c d pat := by
      rw [huv]
      exact ⟨hwv, hwC⟩
    exact this.1
  obtain ⟨i, j, ⟨l1, l2⟩, hi0, hi, hj0, hj, rfl, hper⟩ :=
    exists_domain_period (pat := pat) ha hd v
  obtain ⟨u1, u2⟩ := u
  obtain ⟨w1, w2⟩ := w
  have hu_eq : ((u1, u2) : ℤ × ℤ) = (i, j) + (u1 - i - l1, u2 - j - l2) + (l1, l2) := by
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  rw [mem_ball_iff] at hwv hwu
  have ht2 : ((u1 - i - l1, u2 - j - l2) : ℤ × ℤ) ∈ offsets (2 * r) := by
    rw [mem_offsets]
    simp only [Prod.mk_add_mk, abs_le] at hwv hwu ⊢
    push_cast
    omega
  have hv0 : inCode a c d pat (i, j) = false := by
    have : inCode a c d pat ((i, j) + (l1, l2)) ≠ true := hv
    rw [hper] at this
    simpa using this
  have hu0 : inCode a c d pat ((i, j) + (u1 - i - l1, u2 - j - l2)) = false := by
    have : inCode a c d pat (u1, u2) ≠ true := hu
    rw [hu_eq, hper] at this
    simpa using this
  have key : ∀ e : ℤ × ℤ, (e + (l1, l2) ∈ ball r ((i, j) + (l1, l2)) ∧
      inCode a c d pat e = true) ↔ (e + (l1, l2) ∈ ball r (u1, u2) ∧
      inCode a c d pat e = true) := by
    intro e
    have h1 : e + (l1, l2) ∈ ball r ((i, j) + (l1, l2)) ∩ periodicCode a c d pat ↔
        e + (l1, l2) ∈ ball r (u1, u2) ∩ periodicCode a c d pat := by rw [huv]
    simp only [Set.mem_inter_iff, periodicCode, Set.mem_ofPred_eq, hper] at h1
    exact h1
  rcases hsep' i j hi0 hi hj0 hj _ ht2 with h | h | h | h
  · apply hne
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
    omega
  · rw [hv0] at h
    exact Bool.false_ne_true h
  · rw [hu0] at h
    exact Bool.false_ne_true h
  · simp only [separates, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨s1, s2⟩, hs, hcs, hnb⟩ | ⟨⟨s1, s2⟩, hs, hcs, hnb⟩
    · have h2 := ((key ((i, j) + (s1, s2))).1 ⟨?_, hcs⟩).1
      · rw [mem_ball_iff] at h2
        simp only [inBall, decide_eq_false_iff_not, Prod.mk_add_mk] at hnb
        simp only [Prod.mk_add_mk, abs_le] at h2
        omega
      · rw [mem_ball_iff]
        rw [mem_offsets] at hs
        simp only [Prod.mk_add_mk, abs_le] at hs ⊢
        omega
    · have h2 := ((key ((i, j) + (u1 - i - l1, u2 - j - l2) + (s1, s2))).2 ⟨?_, hcs⟩).1
      · rw [mem_ball_iff] at h2
        simp only [inBall, decide_eq_false_iff_not, Prod.mk_add_mk] at hnb
        simp only [Prod.mk_add_mk, abs_le] at h2
        omega
      · rw [mem_ball_iff]
        rw [mem_offsets] at hs
        simp only [Prod.mk_add_mk, abs_le] at hs ⊢
        omega

end TruthMines.KingLocatingDominating
