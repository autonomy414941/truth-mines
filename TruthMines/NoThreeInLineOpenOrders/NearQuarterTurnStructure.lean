import TruthMines.NoThreeInLineOpenOrders.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Odd-Grid `rct4` Near-Quarter-Turn Structure and Global Subfamily Obstructions

Formalizes the canonical orbit decomposition of odd-order `rct4` configurations (`n = 2m + 1`)
and establishes two infinite global impossibility theorems:
1. **`rct4 ∩ dia1` (`n = 4k + 1 ≥ 5`, resolving `n = 77`)**: any `2n`-point `rct4`-symmetric
   configuration that is also main-diagonal symmetric (`(r, c) ↔ (c, r)`) decomposes into
   one 2-point main-diagonal orbit, one 4-point axial cross, and `8`-point off-axis `D₄`
   orbits, forcing `S.card ≡ 6 (mod 8)`, contradicting `2 * (4k + 1) = 8k + 2 ≡ 2 (mod 8)`.
2. **Quadrant-centrosymmetric `rct4` (all odd `n ≥ 5`, resolving `n = 75` and `n = 77`)**:
   invariance under `(i, j) ↔ (m - 1 - i, m - 1 - j)` on the upper-left `m × m` quadrant
   forces `m` to be odd with unique diagonal point `t = (m - 1)/2`, which is the midpoint of
   every other quadrant-centrosymmetric pair and leaves row `0` without a valid second point.
-/

namespace TruthMines.NoThreeInLineOpenOrders

open Finset

/-- 180-degree rotation `(r, c) ↦ (n - 1 - r, n - 1 - c)` on `Fin n × Fin n`. -/
def rotHalf (n : ℕ) (p : GridPoint n) : GridPoint n :=
  (⟨n - 1 - p.1.1, by omega⟩, ⟨n - 1 - p.2.1, by omega⟩)

/-- 90-degree clockwise rotation `(r, c) ↦ (c, n - 1 - r)` on `Fin n × Fin n`. -/
def rotQuarter (n : ℕ) (p : GridPoint n) : GridPoint n :=
  (⟨p.2.1, p.2.2⟩, ⟨n - 1 - p.1.1, by omega⟩)

/-- Main-diagonal reflection `(r, c) ↦ (c, r)` on `Fin n × Fin n`. -/
def diagReflect (n : ℕ) (p : GridPoint n) : GridPoint n :=
  (⟨p.2.1, p.2.2⟩, ⟨p.1.1, p.1.2⟩)

theorem rotHalf_involutive (n : ℕ) (p : GridPoint n) : rotHalf n (rotHalf n p) = p := by
  ext <;> simp [rotHalf] <;> omega

theorem rotQuarter_pow_two (n : ℕ) (p : GridPoint n) :
    rotQuarter n (rotQuarter n p) = rotHalf n p := by
  ext <;> simp [rotQuarter, rotHalf]

theorem rotQuarter_inj (n : ℕ) : Function.Injective (rotQuarter n) := by
  intro p q h
  have h1 : p.2.1 = q.2.1 := congrArg (fun x => x.1.1) h
  have h2 : n - 1 - p.1.1 = n - 1 - q.1.1 := congrArg (fun x => x.2.1) h
  have h1' : p.1.1 = q.1.1 := by omega
  exact Prod.ext (Fin.ext h1') (Fin.ext h1)

theorem diagReflect_involutive (n : ℕ) (p : GridPoint n) :
    diagReflect n (diagReflect n p) = p := by
  ext <;> simp [diagReflect]

theorem collinearPts_rotQuarter {n : ℕ} {p q r : GridPoint n}
    (h : CollinearPts (rotQuarter n p) (rotQuarter n q) (rotQuarter n r)) :
    CollinearPts p q r := by
  unfold CollinearPts at h ⊢
  simp only [rotQuarter] at h
  have hp1 : ((n - 1 - p.1.1 : ℕ) : ℤ) = (n - 1 : ℤ) - (p.1.1 : ℤ) := by omega
  have hq1 : ((n - 1 - q.1.1 : ℕ) : ℤ) = (n - 1 : ℤ) - (q.1.1 : ℤ) := by omega
  have hr1 : ((n - 1 - r.1.1 : ℕ) : ℤ) = (n - 1 : ℤ) - (r.1.1 : ℤ) := by omega
  rw [hp1, hq1, hr1] at h
  linarith

theorem isNoThreeInLineSet_rotQuarter {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) :
    IsNoThreeInLineSet (S.image (rotQuarter n)) := by
  intro p' hp' q' hq' r' hr' hpq hpr hqr hcol
  rcases mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases mem_image.mp hq' with ⟨q, hq, rfl⟩
  rcases mem_image.mp hr' with ⟨r, hr, rfl⟩
  exact hS p hp q hq r hr
    (fun h => hpq (congrArg (rotQuarter n) h))
    (fun h => hpr (congrArg (rotQuarter n) h))
    (fun h => hqr (congrArg (rotQuarter n) h))
    (collinearPts_rotQuarter hcol)

/-- Canonical `rct4` symmetry on an odd `n × n` grid: `rot2`-invariant everywhere,
`rot4`-invariant off the main diagonal, and empty on the anti-diagonal `r + c = n - 1`. -/
def IsCanonicalRctFour (n : ℕ) (S : Finset (GridPoint n)) : Prop :=
  (∀ p ∈ S, rotHalf n p ∈ S) ∧
  (∀ p ∈ S, p.1.1 ≠ p.2.1 → rotQuarter n p ∈ S) ∧
  (∀ p ∈ S, p.1.1 + p.2.1 ≠ n - 1)

/-- General `rct4` symmetry on an odd `n × n` grid (either diagonal may be empty). -/
def IsRctFourSym (n : ℕ) (S : Finset (GridPoint n)) : Prop :=
  (∀ p ∈ S, rotHalf n p ∈ S) ∧
  (∀ p ∈ S, p.1.1 ≠ p.2.1 → p.1.1 + p.2.1 ≠ n - 1 → rotQuarter n p ∈ S) ∧
  ((∀ p ∈ S, p.1.1 + p.2.1 ≠ n - 1) ∨ (∀ p ∈ S, p.1.1 ≠ p.2.1))

/-- Main-diagonal reflection symmetry (`dia1`). -/
def IsDiaOneSym (n : ℕ) (S : Finset (GridPoint n)) : Prop :=
  ∀ p ∈ S, diagReflect n p ∈ S

/-- Quadrant-centrosymmetry `(i, j) ↔ (m - 1 - i, m - 1 - j)` on the upper-left `m × m` quadrant. -/
def IsQuadCentroSym (m : ℕ) {n : ℕ} (S : Finset (GridPoint n)) : Prop :=
  ∀ p ∈ S, p.1.1 < m → p.2.1 < m →
    ∃ h1 : m - 1 - p.1.1 < n, ∃ h2 : m - 1 - p.2.1 < n,
      (⟨m - 1 - p.1.1, h1⟩, ⟨m - 1 - p.2.1, h2⟩) ∈ S

theorem isCanonicalRctFour_of_isRctFourSym {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) (hrct : IsRctFourSym n S) :
    ∃ T : Finset (GridPoint n),
      IsNoThreeInLineSet T ∧ T.card = S.card ∧ IsCanonicalRctFour n T ∧
      (IsDiaOneSym n S → IsDiaOneSym n T) := by
  rcases hrct with ⟨hHalf, hQuart, hAnti | hMain⟩
  · refine ⟨S, hS, rfl, ⟨hHalf, ?_, hAnti⟩, id⟩
    intro p hp hne
    exact hQuart p hp hne (hAnti p hp)
  · refine ⟨S.image (rotQuarter n), isNoThreeInLineSet_rotQuarter hS,
      card_image_of_injective S (rotQuarter_inj n), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        exact mem_image_of_mem _ (hHalf p hp)
      · intro q hq hne
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        have hp_anti : p.1.1 + p.2.1 ≠ n - 1 := by
          simp only [rotQuarter] at hne
          omega
        exact mem_image_of_mem _ (hQuart p hp (hMain p hp) hp_anti)
      · intro q hq
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [rotQuarter]
        have hmp := hMain p hp
        omega
    · intro hDia q hq
      rcases mem_image.mp hq with ⟨p, hp, rfl⟩
      have hdp := hDia p hp
      have hp_half := hHalf p hp
      have hdp_half := hHalf _ hdp
      -- diagReflect (rotQuarter p) = rotQuarter (rotHalf (diagReflect p))
      have heq : diagReflect n (rotQuarter n p) = rotQuarter n (rotHalf n (diagReflect n p)) := by
        ext <;> simp [diagReflect, rotQuarter, rotHalf]
        omega
      rw [heq]
      exact mem_image_of_mem _ (hHalf _ hdp)

/-- Every row of a `2n`-point no-three-in-line set has exactly 2 points. -/
theorem card_rowPts_eq_two {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * n) (r : Fin n) :
    (rowPts S r).card = 2 := by
  by_contra hne
  have hle := card_rowPts_le_two hS r
  have hlt : (rowPts S r).card < 2 := by omega
  have hsum : (∑ x : Fin n, (rowPts S x).card) < ∑ _x : Fin n, 2 := by
    apply Finset.sum_lt_sum (fun x _ => card_rowPts_le_two hS x)
    exact ⟨r, mem_univ r, hlt⟩
  rw [sum_card_rowPts, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  omega

/-- Every column of a `2n`-point no-three-in-line set has exactly 2 points. -/
theorem card_colPts_eq_two {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * n) (c : Fin n) :
    (colPts S c).card = 2 := by
  by_contra hne
  have hle := card_colPts_le_two hS c
  have hlt : (colPts S c).card < 2 := by omega
  have hpart : (univ : Finset (Fin n)).biUnion (colPts S) = S := by
    ext p; simp [colPts]
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (colPts S) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro p ha hb
    simp only [colPts, mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  have hsum_eq : (∑ x : Fin n, (colPts S x).card) = S.card := by
    conv_rhs => rw [← hpart]
    rw [card_biUnion hdisj]
  have hsum : (∑ x : Fin n, (colPts S x).card) < ∑ _x : Fin n, 2 := by
    apply Finset.sum_lt_sum (fun x _ => card_colPts_le_two hS x)
    exact ⟨c, mem_univ c, hlt⟩
  rw [hsum_eq, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  omega

/-- Points of `S` on the main diagonal `r = c`. -/
def mainDiagPts {n : ℕ} (S : Finset (GridPoint n)) : Finset (GridPoint n) :=
  S.filter (fun p => p.1.1 = p.2.1)

theorem collinearPts_mainDiag {n : ℕ} {p q r : GridPoint n}
    (hp : p.1.1 = p.2.1) (hq : q.1.1 = q.2.1) (hr : r.1.1 = r.2.1) :
    CollinearPts p q r := by
  unfold CollinearPts
  have h1 : (p.1 : ℤ) = (p.2 : ℤ) := congrArg Nat.cast hp
  have h2 : (q.1 : ℤ) = (q.2 : ℤ) := congrArg Nat.cast hq
  have h3 : (r.1 : ℤ) = (r.2 : ℤ) := congrArg Nat.cast hr
  rw [h1, h2, h3]

theorem card_mainDiagPts_le_two {n : ℕ} {S : Finset (GridPoint n)}
    (hS : IsNoThreeInLineSet S) : (mainDiagPts S).card ≤ 2 := by
  by_contra hgt
  have htwo : 2 < (mainDiagPts S).card := by omega
  rcases one_lt_card.mp (Nat.lt_trans Nat.one_lt_two htwo) with ⟨p, hp, q, hq, hpq⟩
  have hrem_pos : 0 < (((mainDiagPts S).erase p).erase q).card := by
    have hq_mem : q ∈ (mainDiagPts S).erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [card_erase_of_mem hq_mem, card_erase_of_mem hp]
    omega
  rcases card_pos.mp hrem_pos with ⟨w, hw⟩
  rcases mem_erase.mp hw with ⟨hwq, hwp'⟩
  rcases mem_erase.mp hwp' with ⟨hwp, hwr⟩
  simp only [mainDiagPts, mem_filter] at hp hq hwr
  exact hS p hp.1 q hq.1 w hwr.1 hpq (Ne.symm hwp) (Ne.symm hwq)
    (collinearPts_mainDiag hp.2 hq.2 hwr.2)

/-- For `n = 2m + 1`, the 4-element `rotQuarter` orbit of an off-diagonal point `(r, c)`. -/
def quartOrbit (n : ℕ) (p : GridPoint n) : Finset (GridPoint n) :=
  {p, rotQuarter n p, rotHalf n p, rotQuarter n (rotHalf n p)}

theorem mem_quartOrbit_self (n : ℕ) (p : GridPoint n) : p ∈ quartOrbit n p := by
  simp [quartOrbit]

theorem quartOrbit_card_four {m : ℕ} {n : ℕ} (hn : n = 2 * m + 1) {p : GridPoint n}
    (hdiag : p.1.1 ≠ p.2.1) (hanti : p.1.1 + p.2.1 ≠ n - 1) :
    (quartOrbit n p).card = 4 := by
  have h1 : p ≠ rotQuarter n p := by
    intro h
    have hx := congrArg (fun x => x.1.1) h
    simp [rotQuarter] at hx
    exact hdiag hx
  have h2 : p ≠ rotHalf n p := by
    intro h
    have hx := congrArg (fun x => x.1.1) h
    have hy := congrArg (fun x => x.2.1) h
    simp [rotHalf] at hx hy
    omega
  have h3 : p ≠ rotQuarter n (rotHalf n p) := by
    intro h
    have hx := congrArg (fun x => x.1.1) h
    simp [rotQuarter, rotHalf] at hx
    omega
  have h4 : rotQuarter n p ≠ rotHalf n p := by
    intro h
    have hx := congrArg (fun x => x.1.1) h
    simp [rotQuarter, rotHalf] at hx
    omega
  have h5 : rotQuarter n p ≠ rotQuarter n (rotHalf n p) := by
    intro h
    exact h2 (rotQuarter_inj n h)
  have h6 : rotHalf n p ≠ rotQuarter n (rotHalf n p) := by
    intro h
    have hx := congrArg (fun x => x.1.1) h
    simp [rotQuarter, rotHalf] at hx
    omega
  simp [quartOrbit, card_insert_of_notMem, h1, h2, h3, h4, h5, h6]

/-- Off-diagonal points of a canonical `rct4` set have cardinality divisible by 4,
so `mainDiagPts S` has cardinality 2. -/
theorem card_mainDiagPts_eq_two_of_rctFour {m : ℕ} {n : ℕ} (hn : n = 2 * m + 1)
    {S : Finset (GridPoint n)} (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * n)
    (hrct : IsCanonicalRctFour n S) :
    (mainDiagPts S).card = 2 := by
  let off := S.filter (fun p => p.1.1 ≠ p.2.1)
  have hoff_part : off.biUnion (quartOrbit n) = off := by
    ext q
    simp only [mem_biUnion, off, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hpne⟩, hq⟩
      have hanti := hrct.2.2 p hp
      simp only [quartOrbit, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨hp, hpne⟩
      · refine ⟨hrct.2.1 p hp hpne, ?_⟩
        simp [rotQuarter]; omega
      · refine ⟨hrct.1 p hp, ?_⟩
        simp [rotHalf]; omega
      · refine ⟨hrct.2.1 _ (hrct.1 p hp) (by simp [rotHalf]; omega), ?_⟩
        simp [rotQuarter, rotHalf]; omega
    · intro hq
      exact ⟨q, hq, mem_quartOrbit_self n q⟩
  -- Every pair of quartOrbits is either equal or disjoint
  have hmod4 : 4 ∣ off.card := by
    -- Partition `off` by its quotient `off.image (quartOrbit n)`
    have hdisj : ((off.image (quartOrbit n)) : Set (Finset (GridPoint n))).PairwiseDisjoint id := by
      intro A hA B hB hne
      rcases mem_image.mp hA with ⟨p, _, rfl⟩
      rcases mem_image.mp hB with ⟨q, _, rfl⟩
      change Disjoint (quartOrbit n p) (quartOrbit n q)
      rw [Finset.disjoint_left]
      intro x hxp hxq
      apply hne
      -- Any two quartOrbits sharing an element x are equal!
      have orb_eq : ∀ u v : GridPoint n, u ∈ quartOrbit n v → quartOrbit n u = quartOrbit n v := by
        intro u v huv
        simp only [quartOrbit, mem_insert, mem_singleton] at huv
        ext z
        simp only [quartOrbit, mem_insert, mem_singleton]
        rcases huv with rfl | rfl | rfl | rfl <;>
        · constructor <;> rintro (rfl | rfl | rfl | rfl) <;>
          first
          | left; ext <;> simp [rotQuarter, rotHalf] <;> omega
          | right; left; ext <;> simp [rotQuarter, rotHalf] <;> omega
          | right; right; left; ext <;> simp [rotQuarter, rotHalf] <;> omega
          | right; right; right; ext <;> simp [rotQuarter, rotHalf] <;> omega
      exact (orb_eq x p hxp).symm.trans (orb_eq x q hxq)
    have hbi : (off.image (quartOrbit n)).biUnion (fun s => s) = off := by
      ext x
      simp only [mem_biUnion, mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨p, hp, hx⟩
        rw [← hoff_part]; exact mem_biUnion.mpr ⟨p, hp, hx⟩
      · intro hx
        exact ⟨x, hx, mem_quartOrbit_self n x⟩
    have hcard_off : off.card = ∑ A ∈ off.image (quartOrbit n), A.card := by
      conv_lhs => rw [← hbi]
      exact card_biUnion hdisj
    rw [hcard_off]
    have hdvd_sum : ∀ (s : Finset (Finset (GridPoint n))),
        (∀ A ∈ s, 4 ∣ A.card) → 4 ∣ ∑ A ∈ s, A.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert A s hnot ih =>
          rw [sum_insert hnot]
          exact Nat.dvd_add (hs A (mem_insert_self A s))
            (ih (fun B hB => hs B (mem_insert_of_mem hB)))
    apply hdvd_sum
    intro A hA
    rcases mem_image.mp hA with ⟨p, hp, rfl⟩
    simp only [off, mem_filter] at hp
    rw [quartOrbit_card_four hn hp.2 (hrct.2.2 p hp.1)]
  have hsum_split : (mainDiagPts S).card + off.card = S.card := by
    have hdisj : Disjoint (mainDiagPts S) off := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mainDiagPts, off, mem_filter] at hp1 hp2
      exact hp2.2 hp1.2
    have hunion : mainDiagPts S ∪ off = S := by
      ext p
      simp only [mem_union, mainDiagPts, off, mem_filter]
      tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have hle2 := card_mainDiagPts_le_two hS
  omega

/-- Unique main-diagonal pair `(t, t)` and `(2m - t, 2m - t)` in a canonical `rct4` set. -/
theorem mainDiag_pair_of_rctFour {m : ℕ} {n : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m + 1)
    {S : Finset (GridPoint n)} (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * n)
    (hrct : IsCanonicalRctFour n S) :
    ∃ t : ℕ, ∃ (_ : t < m),
      (⟨t, by omega⟩, ⟨t, by omega⟩) ∈ S ∧
      (⟨2 * m - t, by omega⟩, ⟨2 * m - t, by omega⟩) ∈ S ∧
      (∀ p ∈ S, p.1.1 = p.2.1 → p.1.1 = t ∨ p.1.1 = 2 * m - t) := by
  have hdiag2 := card_mainDiagPts_eq_two_of_rctFour hn hS hcard hrct
  have hpos : 0 < (mainDiagPts S).card := by omega
  rcases card_pos.mp hpos with ⟨p, hp⟩
  simp only [mainDiagPts, mem_filter] at hp
  have hp_anti := hrct.2.2 p hp.1
  have hp_ne_m : p.1.1 ≠ m := by omega
  let q := rotHalf n p
  have hq_mem : q ∈ S := hrct.1 p hp.1
  have hq_diag : q.1.1 = q.2.1 := by simp [q, rotHalf, hp.2]
  have hpq : p ≠ q := by
    intro h
    have hx := congrArg (fun x => x.1.1) h
    simp [q, rotHalf] at hx
    omega
  have hsub : {p, q} ⊆ mainDiagPts S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr hp
    · exact mem_filter.mpr ⟨hq_mem, hq_diag⟩
  have hcard_pair : ({p, q} : Finset (GridPoint n)).card = 2 := card_pair hpq
  have h_eq : ({p, q} : Finset (GridPoint n)) = mainDiagPts S :=
    eq_of_subset_of_card_le hsub (by omega)
  by_cases hlt : p.1.1 < m
  · refine ⟨p.1.1, hlt, ?_, ?_, ?_⟩
    · have : (⟨p.1.1, by omega⟩, ⟨p.1.1, by omega⟩) = p :=
        Prod.ext (Fin.ext rfl) (Fin.ext hp.2)
      rw [this]; exact hp.1
    · have : (⟨2 * m - p.1.1, by omega⟩, ⟨2 * m - p.1.1, by omega⟩) = q :=
        Prod.ext (Fin.ext (by simp [q, rotHalf, hn])) (Fin.ext (by simp [q, rotHalf, hn, hp.2]))
      rw [this]; exact hq_mem
    · intro z hz hzd
      have hz_mem : z ∈ mainDiagPts S := mem_filter.mpr ⟨hz, hzd⟩
      rw [← h_eq, mem_insert, mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl
      · left; rfl
      · right; simp [q, rotHalf, hn]
  · have hgt : m < p.1.1 := by omega
    refine ⟨2 * m - p.1.1, by omega, ?_, ?_, ?_⟩
    · have : (⟨2 * m - p.1.1, by omega⟩, ⟨2 * m - p.1.1, by omega⟩) = q :=
        Prod.ext (Fin.ext (by simp [q, rotHalf, hn])) (Fin.ext (by simp [q, rotHalf, hn, hp.2]))
      rw [this]; exact hq_mem
    · have hp1_le : p.1.1 ≤ 2 * m := by
        have := p.1.2
        omega
      have hp2_eq : p.2.1 = p.1.1 := hp.2.symm
      have : (⟨2 * m - (2 * m - p.1.1), by omega⟩, ⟨2 * m - (2 * m - p.1.1), by omega⟩) = p :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      rw [this]; exact hp.1
    · intro z hz hzd
      have hz_mem : z ∈ mainDiagPts S := mem_filter.mpr ⟨hz, hzd⟩
      rw [← h_eq, mem_insert, mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl
      · right; omega
      · left; simp [q, rotHalf, hn]

/-- Axial cross `(m, a), (m, 2m - a), (a, m), (2m - a, m)` in a canonical `rct4` set. -/
theorem axial_cross_of_rctFour {m : ℕ} {n : ℕ} (hm : 2 ≤ m) (hn : n = 2 * m + 1)
    {S : Finset (GridPoint n)} (hS : IsNoThreeInLineSet S) (hcard : S.card = 2 * n)
    (hrct : IsCanonicalRctFour n S) :
    ∃ a : ℕ, ∃ (_ : a < m),
      (⟨m, by omega⟩, ⟨a, by omega⟩) ∈ S ∧
      (⟨m, by omega⟩, ⟨2 * m - a, by omega⟩) ∈ S ∧
      (⟨a, by omega⟩, ⟨m, by omega⟩) ∈ S ∧
      (⟨2 * m - a, by omega⟩, ⟨m, by omega⟩) ∈ S ∧
      (∀ p ∈ S, (p.1.1 = m ∨ p.2.1 = m) →
        p.1.1 = a ∨ p.1.1 = 2 * m - a ∨ p.2.1 = a ∨ p.2.1 = 2 * m - a) := by
  let rm : Fin n := ⟨m, by omega⟩
  have hrow := card_rowPts_eq_two hS hcard rm
  have hpos : 0 < (rowPts S rm).card := by omega
  rcases card_pos.mp hpos with ⟨p, hp⟩
  simp only [rowPts, mem_filter] at hp
  have hp1 : p.1.1 = m := congrArg Fin.val hp.2
  have hp_anti := hrct.2.2 p hp.1
  have hp2_ne : p.2.1 ≠ m := by omega
  let q := rotHalf n p
  have hq_mem : q ∈ S := hrct.1 p hp.1
  have hq1 : q.1.1 = m := by simp [q, rotHalf, hn, hp1]; omega
  have hpq : p ≠ q := by
    intro h
    have hy := congrArg (fun x => x.2.1) h
    simp [q, rotHalf, hn] at hy
    omega
  have hsub : {p, q} ⊆ rowPts S rm := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr hp
    · exact mem_filter.mpr ⟨hq_mem, Fin.ext hq1⟩
  have h_eq : ({p, q} : Finset (GridPoint n)) = rowPts S rm :=
    eq_of_subset_of_card_le hsub (by rw [card_pair hpq, hrow])
  let a := min p.2.1 (2 * m - p.2.1)
  have ha_lt : a < m := by
    have := p.2.2
    omega
  have ha_mem : (⟨m, by omega⟩, ⟨a, by omega⟩) ∈ S := by
    by_cases hlt : p.2.1 < m
    · have ha_eq : a = p.2.1 := by omega
      have hpeq : (⟨m, by omega⟩, ⟨a, by omega⟩) = p :=
        Prod.ext (Fin.ext hp1.symm) (Fin.ext ha_eq)
      rw [hpeq]; exact hp.1
    · have hp2_le : p.2.1 ≤ 2 * m := by
        have := p.2.2
        omega
      have ha_eq : a = 2 * m - p.2.1 := by omega
      have hqeq : (⟨m, by omega⟩, ⟨a, by omega⟩) = q :=
        Prod.ext (Fin.ext (by simp [q, rotHalf, hn, hp1]; omega)) (Fin.ext (by simp [q, rotHalf, hn, ha_eq]))
      rw [hqeq]; exact hq_mem
  have h2ma_mem : (⟨m, by omega⟩, ⟨2 * m - a, by omega⟩) ∈ S := by
    have hreq : (⟨m, by omega⟩, ⟨2 * m - a, by omega⟩) = rotHalf n (⟨m, by omega⟩, ⟨a, by omega⟩) :=
      Prod.ext (Fin.ext (by simp [rotHalf, hn]; omega)) (Fin.ext (by simp [rotHalf, hn]))
    rw [hreq]; exact hrct.1 _ ha_mem
  have hcol1_mem : (⟨a, by omega⟩, ⟨m, by omega⟩) ∈ S := by
    have hne : (⟨m, by omega⟩ : Fin n).1 ≠ (⟨a, by omega⟩ : Fin n).1 := by dsimp; omega
    have hreq : (⟨a, by omega⟩, ⟨m, by omega⟩) = rotQuarter n (⟨m, by omega⟩, ⟨a, by omega⟩) :=
      Prod.ext (Fin.ext rfl) (Fin.ext (by simp [rotQuarter, hn]; omega))
    rw [hreq]; exact hrct.2.1 _ ha_mem hne
  have hcol2_mem : (⟨2 * m - a, by omega⟩, ⟨m, by omega⟩) ∈ S := by
    have hreq : (⟨2 * m - a, by omega⟩, ⟨m, by omega⟩) = rotHalf n (⟨a, by omega⟩, ⟨m, by omega⟩) :=
      Prod.ext (Fin.ext (by simp [rotHalf, hn])) (Fin.ext (by simp [rotHalf, hn]; omega))
    rw [hreq]; exact hrct.1 _ hcol1_mem
  refine ⟨a, ha_lt, ha_mem, h2ma_mem, hcol1_mem, hcol2_mem, ?_⟩
  intro z hz hax
  have hp2_lt := p.2.2
  rcases hax with hr | hc
  · have hz_mem : z ∈ rowPts S rm := mem_filter.mpr ⟨hz, Fin.ext hr⟩
    rw [← h_eq, mem_insert, mem_singleton] at hz_mem
    rcases hz_mem with h1 | h2
    · have := congrArg (fun x => x.2.1) h1
      omega
    · have := congrArg (fun x => x.2.1) h2
      simp [q, rotHalf, hn] at this
      omega
  · have hz_rot := hrct.2.1 z hz (by have := hrct.2.2 z hz; omega)
    have hzr : (rotQuarter n z).1.1 = m := by simp [rotQuarter, hc]
    have hz_mem : rotQuarter n z ∈ rowPts S rm := mem_filter.mpr ⟨hz_rot, Fin.ext hzr⟩
    rw [← h_eq, mem_insert, mem_singleton] at hz_mem
    rcases hz_mem with h1 | h2
    · have h1_eq := congrArg (fun x => x.2.1) h1
      have hz1 := z.1.2
      have hz2 := z.2.2
      simp [rotQuarter, hn] at h1_eq
      dsimp [a]
      omega
    · have h2_eq := congrArg (fun x => x.2.1) h2
      have hq2 : q.2.1 = 2 * m - p.2.1 := by simp [q, rotHalf, hn]
      have hz1 := z.1.2
      have hz2 := z.2.2
      simp [rotQuarter, hn] at h2_eq
      dsimp [a]
      omega

/-- Global obstruction: `rct4 ∩ dia1` is impossible for every `n = 4k + 1 ≥ 5`. -/
theorem rctFour_diaOne_impossible_four_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    ¬∃ S : Finset (GridPoint (4 * k + 1)),
      IsNoThreeInLineSet S ∧ S.card = 2 * (4 * k + 1) ∧
      IsRctFourSym (4 * k + 1) S ∧ IsDiaOneSym (4 * k + 1) S := by
  rintro ⟨S₀, hS₀, hcard₀, hrct₀, hdia₀⟩
  rcases isCanonicalRctFour_of_isRctFourSym hS₀ hrct₀ with ⟨S, hS, hcard, hrct, hdia_fn⟩
  have hdia : IsDiaOneSym (4 * k + 1) S := hdia_fn hdia₀
  rw [hcard₀] at hcard
  let n := 4 * k + 1
  let m := 2 * k
  have hm : 2 ≤ m := by omega
  have hn : n = 2 * m + 1 := by omega
  -- Partition S into: (1) mainDiagPts S (card 2), (2) axialPts (card 4), (3) general D4 orbits (card 8 each)
  let axialPts := S.filter (fun p => p.1.1 ≠ p.2.1 ∧ (p.1.1 = m ∨ p.2.1 = m))
  let genPts := S.filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ m ∧ p.2.1 ≠ m)
  rcases axial_cross_of_rctFour hm hn hS hcard hrct with
    ⟨a, ha_lt, ha1, ha2, ha3, ha4, hax_all⟩
  have haxial_eq : axialPts =
      {(⟨m, by omega⟩, ⟨a, by omega⟩),
       (⟨m, by omega⟩, ⟨2 * m - a, by omega⟩),
       (⟨a, by omega⟩, ⟨m, by omega⟩),
       (⟨2 * m - a, by omega⟩, ⟨m, by omega⟩)} := by
    ext p
    simp only [axialPts, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp, hpne, hax⟩
      have hopts := hax_all p hp hax
      rcases hax with hr | hc
      · rcases hopts with h1 | h2 | h3 | h4 <;>
          try (exfalso; omega)
        · left; exact Prod.ext (Fin.ext hr) (Fin.ext h3)
        · right; left; exact Prod.ext (Fin.ext hr) (Fin.ext h4)
      · rcases hopts with h1 | h2 | h3 | h4 <;>
          try (exfalso; omega)
        · right; right; left; exact Prod.ext (Fin.ext h1) (Fin.ext hc)
        · right; right; right; exact Prod.ext (Fin.ext h2) (Fin.ext hc)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨ha1, by simp; omega, Or.inl rfl⟩
      · exact ⟨ha2, by simp; omega, Or.inl rfl⟩
      · exact ⟨ha3, by simp; omega, Or.inr rfl⟩
      · exact ⟨ha4, by simp; omega, Or.inr rfl⟩
  have haxial_card : axialPts.card = 4 := by
    rw [haxial_eq]
    rw [card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        card_singleton]
  -- Every point in genPts has a D4 orbit of size 8 inside genPts
  let d4Orbit (p : GridPoint n) : Finset (GridPoint n) :=
    quartOrbit n p ∪ quartOrbit n (diagReflect n p)
  have hd4_card : ∀ p ∈ genPts, (d4Orbit p).card = 8 := by
    intro p hp
    simp only [genPts, mem_filter] at hp
    have hanti := hrct.2.2 p hp.1
    have hq1 := quartOrbit_card_four hn hp.2.1 hanti
    have hdp1 : (diagReflect n p).1.1 ≠ (diagReflect n p).2.1 := by simp [diagReflect]; omega
    have hdp2 : (diagReflect n p).1.1 + (diagReflect n p).2.1 ≠ n - 1 := by simp [diagReflect]; omega
    have hq2 := quartOrbit_card_four hn hdp1 hdp2
    have hdisj : Disjoint (quartOrbit n p) (quartOrbit n (diagReflect n p)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [quartOrbit, mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl | rfl <;>
      rcases hz2 with h | h | h | h
      all_goals
        have hx := congrArg (fun x => x.1.1) h
        have hy := congrArg (fun x => x.2.1) h
        simp [diagReflect, rotQuarter, rotHalf] at hx hy
        omega
    rw [card_union_of_disjoint hdisj, hq1, hq2]
  have hgen_part : genPts.biUnion d4Orbit = genPts := by
    ext q
    simp only [mem_biUnion, genPts, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hpne, hpm1, hpm2⟩, hq⟩
      have hanti := hrct.2.2 p hp
      have hdp := hdia p hp
      simp only [d4Orbit, mem_union, quartOrbit, mem_insert, mem_singleton] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact ⟨hp, hpne, hpm1, hpm2⟩
      · exact ⟨hrct.2.1 p hp hpne, by simp [rotQuarter]; omega, by simp [rotQuarter]; omega, by simp [rotQuarter]; omega⟩
      · exact ⟨hrct.1 p hp, by simp [rotHalf]; omega, by simp [rotHalf]; omega, by simp [rotHalf]; omega⟩
      · exact ⟨hrct.2.1 _ (hrct.1 p hp) (by simp [rotHalf]; omega),
          by simp [rotQuarter, rotHalf]; omega, by simp [rotQuarter, rotHalf]; omega, by simp [rotQuarter, rotHalf]; omega⟩
      · exact ⟨hdp, by simp [diagReflect]; omega, by simp [diagReflect]; omega, by simp [diagReflect]; omega⟩
      · exact ⟨hrct.2.1 _ hdp (by simp [diagReflect]; omega),
          by simp [rotQuarter, diagReflect]; omega, by simp [rotQuarter, diagReflect]; omega, by simp [rotQuarter, diagReflect]; omega⟩
      · exact ⟨hrct.1 _ hdp,
          by simp [rotHalf, diagReflect]; omega, by simp [rotHalf, diagReflect]; omega, by simp [rotHalf, diagReflect]; omega⟩
      · exact ⟨hrct.2.1 _ (hrct.1 _ hdp) (by simp [rotHalf, diagReflect]; omega),
          by simp [rotQuarter, rotHalf, diagReflect]; omega, by simp [rotQuarter, rotHalf, diagReflect]; omega, by simp [rotQuarter, rotHalf, diagReflect]; omega⟩
    · intro hq
      exact ⟨q, hq, mem_union_left _ (mem_quartOrbit_self n q)⟩
  -- Pairwise disjointness of distinct D4 orbits
  have hmod8 : 8 ∣ genPts.card := by
    have hrotQ_d4 : ∀ p z : GridPoint n, z ∈ d4Orbit p → rotQuarter n z ∈ d4Orbit p := by
      intro p z hz
      simp only [d4Orbit, mem_union, quartOrbit, mem_insert, mem_singleton] at hz ⊢
      rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · left; right; left; rfl
      · left; right; right; left; exact rotQuarter_pow_two n p
      · left; right; right; right; rfl
      · left; left; ext <;> simp [rotQuarter, rotHalf, n] <;> omega
      · right; right; left; rfl
      · right; right; right; left; exact rotQuarter_pow_two n (diagReflect n p)
      · right; right; right; right; rfl
      · right; left; ext <;> simp [rotQuarter, rotHalf, n] <;> omega
    have hdiag_d4 : ∀ p z : GridPoint n, z ∈ d4Orbit p → diagReflect n z ∈ d4Orbit p := by
      intro p z hz
      simp only [d4Orbit, mem_union, quartOrbit, mem_insert, mem_singleton] at hz ⊢
      have hp1 := p.1.2
      have hp2 := p.2.2
      rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · right; left; rfl
      · right; right; right; right; ext <;> simp [diagReflect, rotQuarter, rotHalf, n]; omega
      · right; right; right; left; ext <;> simp [diagReflect, rotHalf, n]
      · right; right; left; ext <;> simp [diagReflect, rotQuarter, rotHalf, n]; omega
      · left; left; exact diagReflect_involutive n p
      · left; right; right; right; ext <;> simp [diagReflect, rotQuarter, rotHalf, n]; omega
      · left; right; right; left; ext <;> simp [diagReflect, rotHalf, n]
      · left; right; left; ext <;> simp [diagReflect, rotQuarter, rotHalf, n]; omega
    have hd4_sub : ∀ u v : GridPoint n, u ∈ d4Orbit v → d4Orbit u ⊆ d4Orbit v := by
      intro u v huv z hz
      simp only [d4Orbit, mem_union, quartOrbit, mem_insert, mem_singleton] at hz
      rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact huv
      · exact hrotQ_d4 v u huv
      · rw [← rotQuarter_pow_two]; exact hrotQ_d4 v _ (hrotQ_d4 v u huv)
      · exact hrotQ_d4 v _ (by rw [← rotQuarter_pow_two]; exact hrotQ_d4 v _ (hrotQ_d4 v u huv))
      · exact hdiag_d4 v u huv
      · exact hrotQ_d4 v _ (hdiag_d4 v u huv)
      · rw [← rotQuarter_pow_two]; exact hrotQ_d4 v _ (hrotQ_d4 v _ (hdiag_d4 v u huv))
      · exact hrotQ_d4 v _ (by rw [← rotQuarter_pow_two]; exact hrotQ_d4 v _ (hrotQ_d4 v _ (hdiag_d4 v u huv)))
    have orb_eq : ∀ u v : GridPoint n, u ∈ d4Orbit v → d4Orbit u = d4Orbit v := by
      intro u v huv
      apply Subset.antisymm (hd4_sub u v huv)
      apply hd4_sub v u
      -- Since u ∈ d4Orbit v, v ∈ d4Orbit u by symmetry of D4
      simp only [d4Orbit, mem_union, quartOrbit, mem_insert, mem_singleton] at huv ⊢
      have hv1 := v.1.2
      have hv2 := v.2.2
      rcases huv with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · left; left; rfl
      · left; right; right; right; ext <;> simp [rotQuarter, rotHalf, n] <;> omega
      · left; right; right; left; ext <;> simp [rotHalf, n] <;> omega
      · left; right; left; ext <;> simp [rotQuarter, rotHalf, n] <;> omega
      · right; left; ext <;> simp [diagReflect]
      · right; right; left; ext <;> simp [diagReflect, rotQuarter, n]; omega
      · right; right; right; left; ext <;> simp [diagReflect, rotHalf, n] <;> omega
      · right; right; right; right; ext <;> simp [diagReflect, rotQuarter, rotHalf, n] <;> omega
    have hdisj : ((genPts.image d4Orbit) : Set (Finset (GridPoint n))).PairwiseDisjoint id := by
      intro A hA B hB hne
      rcases mem_image.mp hA with ⟨p, _, rfl⟩
      rcases mem_image.mp hB with ⟨q, _, rfl⟩
      change Disjoint (d4Orbit p) (d4Orbit q)
      rw [Finset.disjoint_left]
      intro x hxp hxq
      exact hne ((orb_eq x p hxp).symm.trans (orb_eq x q hxq))
    have hbi : (genPts.image d4Orbit).biUnion (fun s => s) = genPts := by
      ext x
      simp only [mem_biUnion, mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨p, hp, hx⟩
        rw [← hgen_part]; exact mem_biUnion.mpr ⟨p, hp, hx⟩
      · intro hx
        exact ⟨x, hx, mem_union_left _ (mem_quartOrbit_self n x)⟩
    have hcard_gen : genPts.card = ∑ A ∈ genPts.image d4Orbit, A.card := by
      conv_lhs => rw [← hbi]
      exact card_biUnion hdisj
    rw [hcard_gen]
    have hdvd8 : ∀ (s : Finset (Finset (GridPoint n))),
        (∀ A ∈ s, 8 ∣ A.card) → 8 ∣ ∑ A ∈ s, A.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert A s hnot ih =>
          rw [sum_insert hnot]
          exact Nat.dvd_add (hs A (mem_insert_self A s))
            (ih (fun B hB => hs B (mem_insert_of_mem hB)))
    apply hdvd8
    intro A hA
    rcases mem_image.mp hA with ⟨p, hp, rfl⟩
    rw [hd4_card p hp]
  have hdiag2 := card_mainDiagPts_eq_two_of_rctFour hn hS hcard hrct
  have hsplit : (mainDiagPts S).card + axialPts.card + genPts.card = S.card := by
    have hd1 : Disjoint (mainDiagPts S) axialPts := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mainDiagPts, axialPts, mem_filter] at h1 h2; exact h2.2.1 h1.2
    have hd2 : Disjoint (mainDiagPts S ∪ axialPts) genPts := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_union, mainDiagPts, axialPts, genPts, mem_filter] at h1 h2
      rcases h1 with h1 | h1
      · exact h2.2.1 h1.2
      · rcases h1.2.2 with h | h
        · exact h2.2.2.1 h
        · exact h2.2.2.2 h
    have hu : mainDiagPts S ∪ axialPts ∪ genPts = S := by
      ext p
      simp only [mem_union, mainDiagPts, axialPts, genPts, mem_filter]
      tauto
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hu]
  rw [hdiag2, haxial_card, hcard] at hsplit
  rcases hmod8 with ⟨q, hq⟩
  omega

/-- Specialization of `rctFour_diaOne_impossible_four_mul_add_one` to `n = 77` (`k = 19`). -/
theorem rctFour_diaOne_impossible_seventy_seven :
    ¬∃ S : Finset (GridPoint 77),
      IsNoThreeInLineSet S ∧ S.card = 154 ∧
      IsRctFourSym 77 S ∧ IsDiaOneSym 77 S :=
  rctFour_diaOne_impossible_four_mul_add_one (k := 19) (by omega)

/-- Global obstruction: quadrant-centrosymmetric `rct4` is impossible for all odd `n ≥ 5`. -/
theorem rctFour_quad_centro_impossible_odd {m : ℕ} (hm : 2 ≤ m) :
    ¬∃ S : Finset (GridPoint (2 * m + 1)),
      IsNoThreeInLineSet S ∧ S.card = 2 * (2 * m + 1) ∧
      IsCanonicalRctFour (2 * m + 1) S ∧ IsQuadCentroSym m S := by
  rintro ⟨S, hS, hcard, hrct, hquad⟩
  let n := 2 * m + 1
  rcases mainDiag_pair_of_rctFour hm rfl hS hcard hrct with
    ⟨t, ht_lt, ht_mem, _, ht_only⟩
  -- Apply quadrant-centrosymmetry to (t, t): its image (m - 1 - t, m - 1 - t) is also on the main diagonal!
  rcases hquad _ ht_mem ht_lt ht_lt with ⟨h1, h2, hqt_mem⟩
  have hqt_diag : (⟨m - 1 - t, h1⟩ : Fin n).1 = (⟨m - 1 - t, h2⟩ : Fin n).1 := rfl
  rcases ht_only _ hqt_mem hqt_diag with h_eq_t | h_eq_2mt
  · -- Case m - 1 - t = t, so m = 2t + 1 is odd (hence m ≥ 3 and t ≥ 1).
    have hm_odd : m = 2 * t + 1 := by simp at h_eq_t; omega
    have ht_pos : 1 ≤ t := by omega
    -- No other point of S can lie in [0..m-1] × [0..m-1], because (t, t) is its midpoint with its quad-centro partner!
    have hquad_unique : ∀ p ∈ S, p.1.1 < m → p.2.1 < m → p.1.1 = t ∧ p.2.1 = t := by
      intro p hp hp1 hp2
      by_contra hne
      rcases hquad p hp hp1 hp2 with ⟨hq1, hq2, hqp_mem⟩
      let q : GridPoint n := (⟨m - 1 - p.1.1, hq1⟩, ⟨m - 1 - p.2.1, hq2⟩)
      let c : GridPoint n := (⟨t, by omega⟩, ⟨t, by omega⟩)
      have hpc : p ≠ c := by
        intro h
        apply hne
        exact ⟨congrArg (fun x => x.1.1) h, congrArg (fun x => x.2.1) h⟩
      have hqc : q ≠ c := by
        intro h
        apply hne
        have hx := congrArg (fun x => x.1.1) h
        have hy := congrArg (fun x => x.2.1) h
        simp [q, c] at hx hy
        omega
      have hpq : p ≠ q := by
        intro h
        apply hne
        have hx := congrArg (fun x => x.1.1) h
        have hy := congrArg (fun x => x.2.1) h
        simp [q] at hx hy
        omega
      have hcol : CollinearPts p c q := by
        unfold CollinearPts
        simp only [c, q]
        have ha : ((m - 1 - p.1.1 : ℕ) : ℤ) = (2 * t : ℤ) - (p.1.1 : ℤ) := by omega
        have hb : ((m - 1 - p.2.1 : ℕ) : ℤ) = (2 * t : ℤ) - (p.2.1 : ℤ) := by omega
        rw [ha, hb]
        ring
      exact hS p hp c ht_mem q hqp_mem hpc hpq hqc.symm hcol
    -- Now examine row 0: it has 2 points (0, c1) and (0, c2).
    have hrow0 := card_rowPts_eq_two hS hcard ⟨0, by omega⟩
    rcases one_lt_card.mp (by omega : 1 < (rowPts S ⟨0, by omega⟩).card) with
      ⟨p1, hp1, p2, hp2, hp12⟩
    simp only [rowPts, mem_filter] at hp1 hp2
    have hr1 : p1.1.1 = 0 := congrArg Fin.val hp1.2
    have hr2 : p2.1.1 = 0 := congrArg Fin.val hp2.2
    -- Neither p1 nor p2 can have column < m (else in [0..m-1]^2 and row 0 ≠ t).
    have hc1_ge : m ≤ p1.2.1 := by
      by_contra hlt
      have := hquad_unique p1 hp1.1 (by omega) (by omega)
      omega
    have hc2_ge : m ≤ p2.2.1 := by
      by_contra hlt
      have := hquad_unique p2 hp2.1 (by omega) (by omega)
      omega
    -- Since p1 ≠ p2 and both have row 0, their columns are distinct, so at least one has column > m.
    have hne_col : p1.2.1 ≠ p2.2.1 := by
      intro h
      exact hp12 (Prod.ext (Fin.ext (hr1.trans hr2.symm)) (Fin.ext h))
    -- Pick the one with column > m.
    have hex : ∃ p ∈ S, p.1.1 = 0 ∧ m < p.2.1 := by
      by_cases h1 : p1.2.1 = m
      · exact ⟨p2, hp2.1, hr2, by omega⟩
      · exact ⟨p1, hp1.1, hr1, by omega⟩
    rcases hex with ⟨p, hp_mem, hp_r, hp_c⟩
    have hp_anti := hrct.2.2 p hp_mem
    -- rotHalf (rotQuarter p) = (2m - p.2, 0) lies in [0..m-1] × [0..m-1] with col 0 ≠ t!
    have hp_rot3 : rotQuarter n (rotHalf n p) ∈ S :=
      hrct.2.1 _ (hrct.1 p hp_mem) (by simp [rotHalf]; omega)
    have hbad := hquad_unique _ hp_rot3
      (by simp [rotQuarter, rotHalf, n]; omega)
      (by simp [rotQuarter, rotHalf, n, hp_r]; omega)
    simp [rotQuarter, rotHalf, hp_r] at hbad
    omega
  · -- Case m - 1 - t = 2m - t: impossible since m ≥ 2.
    simp at h_eq_2mt
    omega

theorem rctFour_quad_centro_impossible_seventy_five :
    ¬∃ S : Finset (GridPoint 75),
      IsNoThreeInLineSet S ∧ S.card = 150 ∧
      IsCanonicalRctFour 75 S ∧ IsQuadCentroSym 37 S :=
  rctFour_quad_centro_impossible_odd (m := 37) (by omega)

theorem rctFour_quad_centro_impossible_seventy_seven :
    ¬∃ S : Finset (GridPoint 77),
      IsNoThreeInLineSet S ∧ S.card = 154 ∧
      IsCanonicalRctFour 77 S ∧ IsQuadCentroSym 38 S :=
  rctFour_quad_centro_impossible_odd (m := 38) (by omega)

end TruthMines.NoThreeInLineOpenOrders
