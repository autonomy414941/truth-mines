module

public import TruthMines.Results.BinaryQFanoAlphaBounds.SymplecticPolarityBound
public import Mathlib.Data.Finset.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Farkas Dual Tree Soundness, Rank-`4` Polarity on a Non-Spanning Focal Span, and Bit-Coordinate Certificates

This module proves:

1. **Soundness of the Integer Farkas LP Dual Trees** (`no_betaFlat_profile_le_12`,
   `no_patternT2_subset_ge_19`):
   connects `betaFlatFarkasTree12_valid` and `patternT2FarkasTree19_valid` from
   `ShadowDefectCertificates.lean` to their exact primal shadow-defect systems.
2. **Rank-`4` Degenerate Polarity on `F = span(focalPoints 𝒦)`**
   (`exists_rank4_polarity_on_focal_span`):
   whenever `focalPoints 𝒦` does not span `H` and `(nonFocalPoints 𝒦).card ≤ 44`
   (`19 ≤ (focalPoints 𝒦).card`), `F := span (focalPoints 𝒦)` is a `5`-subspace carrying an
   alternating form `ωF` with `1`-dimensional radical `⟨r⟩` (`r ≠ 0`).
3. **Bit-Coordinate Symplectic Automorphisms and Finite `PG(4, 2)` / `PG(3, 2)` Soundness Bridges**
   (`equivOfBit32_spec`, `checkAllSpreadsOf_finset_sound`, `checkAllFourDisjointTI_sound`,
   `checkFiveOutsideLinesExcess_sound`):
   lifts the `30` `Sp(4, 2)` witnesses and `24` Pattern-`t_2` witnesses to `(ZMod 2)`-linear
   equivalences of `Fin 5 → ZMod 2` preserving `e_0` and `sympBit5`, and connects the finite
   plane/line catalogs of `PG(4, 2)` and `PG(3, 2)` to Finset spread and excess predicates.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BinaryQFanoAlphaBounds

open scoped BigOperators Classical

/-! ## Section 1: Soundness of `betaFlatFarkasTree12` and `patternT2FarkasTree19` -/

lemma btree_sumMap_eq_list_sum {α : Type} (f : α → Nat) :
    ∀ t : BTree α, BTree.sumMap f t = (t.toList.map f).sum
  | .empty => rfl
  | .leaf _ => by simp [BTree.sumMap, BTree.toList]
  | .node _ l r => by
      simp [BTree.sumMap, BTree.toList, List.map_append, List.sum_append,
        btree_sumMap_eq_list_sum f l, btree_sumMap_eq_list_sum f r]

lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (f : α → Nat) :
    ∀ (l : List α), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: l, hnd => by
      obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.mp hnd
      have ha_fin : a ∉ l.toFinset := fun h => ha_not (List.mem_toFinset.mp h)
      simp [List.toFinset_cons, Finset.sum_insert ha_fin, list_sum_map_eq_finset_sum f l hl_nd]

lemma btree_sumMap_eq_finset_sum {α : Type} [DecidableEq α] (f : α → Nat)
    (t : BTree α) (hnd : t.toList.Nodup) :
    BTree.sumMap f t = ∑ x ∈ t.toList.toFinset, f x := by
  rw [btree_sumMap_eq_list_sum, list_sum_map_eq_finset_sum f t.toList hnd]

lemma cert_btrees_nodup_and_eq_bool :
    (outsideSpreadTILinesTree.toList == outsideSpreadTILines &&
     nonTILinesPG32Tree.toList == nonTILinesPG32 &&
     outsideSpreadTILines.all (fun (a, b, c) =>
       decide (1 ≤ a) && decide (a < b) && decide (b < c) && decide (c ≤ 15)) &&
     nonTILinesPG32.all (fun (a, b, c) =>
       decide (1 ≤ a) && decide (a < b) && decide (b < c) && decide (c ≤ 15)) &&
     t2QuotientPointsTree.toList == (List.range 15).map (· + 1) &&
     t2EligiblePointsIndexed.toList == (List.range 21).map (fun i => (i, t2EligiblePoints.getD i 0)) &&
     t2OuterDegreesIndexed.toList == (List.range 31).map (fun i => (i, BTree.getD 0 t2PointOuterDegTree (i + 1))) &&
     (t2OuterDegrees.sum == 120) &&
     ((List.range 31).all (fun i => BTree.getD 0 t2PointOuterDegTree (i + 1) == t2OuterDegrees.getD i 0)) &&
     t2CandidateTraces.toList.all (fun (a, b, c) =>
       decide (1 ≤ a) && decide (a < b) && decide (b < c) && decide (c ≤ 31))) = true := by
  decide

lemma outsideSpreadTILines_nodup : outsideSpreadTILines.Nodup := by decide
lemma nonTILinesPG32_nodup : nonTILinesPG32.Nodup := by decide
lemma t2CandidateTraces_nodup : t2CandidateTraces.toList.Nodup := by decide
lemma t2QuotientPointsTree_nodup : t2QuotientPointsTree.toList.Nodup := by decide
private lemma t2OuterDegreesIndexed_nodup : t2OuterDegreesIndexed.toList.Nodup := by decide
private lemma t2EligiblePointsIndexed_nodup : t2EligiblePointsIndexed.toList.Nodup := by decide
lemma t2EligiblePoints_nodup : t2EligiblePoints.Nodup := by decide

private lemma maxPreimageLinesOver_add_perm (x y z a b c : Nat)
    (h0 : (x == 0 || y == 0 || z == 0) = (a == 0 || b == 0 || c == 0))
    (hs : x + y + z = a + b + c) :
    maxPreimageLinesOver x y z = maxPreimageLinesOver a b c := by
  unfold maxPreimageLinesOver
  rw [h0, hs]

lemma maxPreimageLinesOver_sortedTriple (f : Nat → Nat) (a b c : Nat) :
    maxPreimageLinesOver (f (sortedTriple a b c).1) (f (sortedTriple a b c).2.1)
      (f (sortedTriple a b c).2.2) =
    maxPreimageLinesOver (f a) (f b) (f c) := by
  dsimp [sortedTriple]
  split_ifs <;>
    exact maxPreimageLinesOver_add_perm _ _ _ _ _ _
      (by cases f a == 0 <;> cases f b == 0 <;> cases f c == 0 <;> rfl)
      (by dsimp only; try ac_rfl)

lemma sortedTriple_mem_iff_three (a b c p : Nat) :
    (p = (sortedTriple a b c).1 ∨ p = (sortedTriple a b c).2.1 ∨ p = (sortedTriple a b c).2.2) ↔
      (p = a ∨ p = b ∨ p = c) := by
  dsimp [sortedTriple]
  split_ifs <;> tauto

private def spreadStabilizerInvTree : BTree Nat :=
  (.node 60 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 0) (.node 1 (.leaf 1) (.leaf 2))) (.node 2 (.node 1 (.leaf 3) (.leaf 4)) (.node 1 (.leaf 7) (.leaf 6)))) (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 8)) (.node 1 (.leaf 16) (.leaf 72))) (.node 2 (.node 1 (.leaf 112) (.leaf 40)) (.node 1 (.leaf 48) (.leaf 104))))) (.node 7 (.node 3 (.node 1 (.leaf 80) (.node 1 (.leaf 9) (.leaf 17))) (.node 2 (.node 1 (.leaf 77) (.leaf 119)) (.node 1 (.leaf 111) (.leaf 85)))) (.node 4 (.node 2 (.node 1 (.leaf 43) (.leaf 51)) (.node 1 (.leaf 24) (.leaf 29))) (.node 2 (.node 1 (.leaf 36) (.leaf 37)) (.node 1 (.leaf 28) (.leaf 25)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 38) (.node 1 (.leaf 39) (.leaf 32))) (.node 2 (.node 1 (.leaf 35) (.leaf 34)) (.node 1 (.leaf 33) (.leaf 26)))) (.node 4 (.node 2 (.node 1 (.leaf 27) (.leaf 30)) (.node 1 (.leaf 31) (.leaf 12))) (.node 2 (.node 1 (.leaf 118) (.leaf 76)) (.node 1 (.leaf 22) (.leaf 108))))) (.node 7 (.node 3 (.node 1 (.leaf 52) (.node 1 (.leaf 46) (.leaf 86))) (.node 2 (.node 1 (.leaf 13) (.leaf 113)) (.node 1 (.leaf 73) (.leaf 23)))) (.node 4 (.node 2 (.node 1 (.leaf 45) (.leaf 83)) (.node 1 (.leaf 107) (.leaf 55))) (.node 2 (.node 1 (.leaf 56) (.leaf 57)) (.node 1 (.leaf 98) (.leaf 67))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 88) (.node 1 (.leaf 89) (.leaf 66))) (.node 2 (.node 1 (.leaf 99) (.leaf 64)) (.node 1 (.leaf 103) (.leaf 62)))) (.node 4 (.node 2 (.node 1 (.leaf 59) (.leaf 68)) (.node 1 (.leaf 97) (.leaf 90))) (.node 2 (.node 1 (.leaf 95) (.leaf 10)) (.node 1 (.leaf 50) (.leaf 74))))) (.node 7 (.node 3 (.node 1 (.leaf 82) (.node 1 (.leaf 42) (.leaf 18))) (.node 2 (.node 1 (.leaf 106) (.leaf 114)) (.node 1 (.leaf 15) (.leaf 81)))) (.node 4 (.node 2 (.node 1 (.leaf 75) (.leaf 53)) (.node 1 (.leaf 105) (.leaf 21))) (.node 2 (.node 1 (.leaf 47) (.leaf 115)) (.node 1 (.leaf 60) (.leaf 61)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 70) (.node 1 (.leaf 101) (.leaf 92))) (.node 2 (.node 1 (.leaf 93) (.leaf 100)) (.node 1 (.leaf 71) (.leaf 96)))) (.node 4 (.node 2 (.node 1 (.leaf 69) (.leaf 58)) (.node 1 (.leaf 63) (.leaf 94))) (.node 2 (.node 1 (.leaf 91) (.leaf 102)) (.node 1 (.leaf 65) (.leaf 14))))) (.node 7 (.node 3 (.node 1 (.leaf 84) (.node 1 (.leaf 78) (.leaf 54))) (.node 2 (.node 1 (.leaf 44) (.leaf 116)) (.node 1 (.leaf 110) (.leaf 20)))) (.node 4 (.node 2 (.node 1 (.leaf 11) (.leaf 49)) (.node 1 (.leaf 79) (.leaf 87))) (.node 2 (.node 1 (.leaf 109) (.leaf 117)) (.node 1 (.leaf 41) (.leaf 19))))))))

private def checkSpreadStabPairForced (gj : Nat) (g gInv : BTree Nat) : Bool :=
  match g, gInv with
  | .node sg lg rg, .node si li ri =>
      let g0 := BTree.node sg lg rg
      let i0 := BTree.node si li ri
      decide (gj < 120) &&
      ((List.range 15).all (fun k =>
        let p := k + 1
        let gp := BTree.getD 0 g0 p
        decide (1 ≤ gp) && decide (gp ≤ 15) &&
        BTree.getD 0 i0 gp == p &&
        BTree.getD 0 g0 (BTree.getD 0 i0 p) == p)) &&
      outsideSpreadTILines.all (fun (a, b, c) =>
        let t' := sortedTriple (BTree.getD 0 g0 a) (BTree.getD 0 g0 b) (BTree.getD 0 g0 c)
        outsideSpreadTILines.contains t' &&
        sortedTriple (BTree.getD 0 i0 t'.1) (BTree.getD 0 i0 t'.2.1) (BTree.getD 0 i0 t'.2.2) == (a, b, c)) &&
      nonTILinesPG32.all (fun (a, b, c) =>
        let t' := sortedTriple (BTree.getD 0 g0 a) (BTree.getD 0 g0 b) (BTree.getD 0 g0 c)
        nonTILinesPG32.contains t' &&
        sortedTriple (BTree.getD 0 i0 t'.1) (BTree.getD 0 i0 t'.2.1) (BTree.getD 0 i0 t'.2.2) == (a, b, c))
  | _, _ => false

private def checkSpreadStabAt (gi : Nat) : Bool :=
  let gj := BTree.getD 0 spreadStabilizerInvTree gi
  checkSpreadStabPairForced gj
    (BTree.getD .empty spreadStabilizerPerms gi)
    (BTree.getD .empty spreadStabilizerPerms gj)

private lemma spreadStabilizerPerms_firstQuarter :
    ((List.range 30).all (fun i => checkSpreadStabAt i)) = true := by decide
private lemma spreadStabilizerPerms_secondQuarter :
    ((List.range 30).all (fun i => checkSpreadStabAt (i + 30))) = true := by decide
private lemma spreadStabilizerPerms_thirdQuarter :
    ((List.range 30).all (fun i => checkSpreadStabAt (i + 60))) = true := by decide
private lemma spreadStabilizerPerms_fourthQuarter :
    ((List.range 30).all (fun i => checkSpreadStabAt (i + 90))) = true := by decide

private lemma spreadStabilizerPerms_group_bool :
    ((List.range 120).all (fun gi =>
      let gj := BTree.getD 0 spreadStabilizerInvTree gi
      let g := BTree.getD .empty spreadStabilizerPerms gi
      let gInv := BTree.getD .empty spreadStabilizerPerms gj
      decide (gj < 120) &&
      ((List.range 15).all (fun k =>
        let p := k + 1
        let gp := BTree.getD 0 g p
        decide (1 ≤ gp) && decide (gp ≤ 15) &&
        BTree.getD 0 gInv gp == p &&
        BTree.getD 0 g (BTree.getD 0 gInv p) == p)) &&
      outsideSpreadTILines.all (fun (a, b, c) =>
        let t' := sortedTriple (BTree.getD 0 g a) (BTree.getD 0 g b) (BTree.getD 0 g c)
        outsideSpreadTILines.contains t' &&
        sortedTriple (BTree.getD 0 gInv t'.1) (BTree.getD 0 gInv t'.2.1) (BTree.getD 0 gInv t'.2.2) == (a, b, c)) &&
      nonTILinesPG32.all (fun (a, b, c) =>
        let t' := sortedTriple (BTree.getD 0 g a) (BTree.getD 0 g b) (BTree.getD 0 g c)
        nonTILinesPG32.contains t' &&
        sortedTriple (BTree.getD 0 gInv t'.1) (BTree.getD 0 gInv t'.2.1) (BTree.getD 0 gInv t'.2.2) == (a, b, c)))) = true := by
  rw [List.all_eq_true]
  intro gi hgi
  have hlt : gi < 120 := List.mem_range.mp hgi
  have hforced : checkSpreadStabAt gi = true := by
    by_cases h30 : gi < 30
    · exact List.all_eq_true.mp spreadStabilizerPerms_firstQuarter gi (List.mem_range.mpr h30)
    · by_cases h60 : gi < 60
      · have h := List.all_eq_true.mp spreadStabilizerPerms_secondQuarter (gi - 30) (List.mem_range.mpr (by omega))
        simpa [show gi - 30 + 30 = gi by omega] using h
      · by_cases h90 : gi < 90
        · have h := List.all_eq_true.mp spreadStabilizerPerms_thirdQuarter (gi - 60) (List.mem_range.mpr (by omega))
          simpa [show gi - 60 + 60 = gi by omega] using h
        · have h := List.all_eq_true.mp spreadStabilizerPerms_fourthQuarter (gi - 90) (List.mem_range.mpr (by omega))
          simpa [show gi - 90 + 90 = gi by omega] using h
  dsimp [checkSpreadStabAt, checkSpreadStabPairForced] at hforced
  cases hg : BTree.getD .empty spreadStabilizerPerms gi <;>
    cases hi : BTree.getD .empty spreadStabilizerPerms (BTree.getD 0 spreadStabilizerInvTree gi) <;>
    simp_all

/-- Sum of `(y a + y b + y c) * f (a, b, c)` over a Finset of triples `1 ≤ a < b < c ≤ N` equals
`∑ p ∈ Icc 1 N, y p * (∑ t ∈ S with p ∈ t, f t)`. -/
lemma sum_triple_linear_eq_point_sum (N : Nat) (S : Finset (Nat × Nat × Nat))
    (hS : ∀ t ∈ S, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ N)
    (y : Nat → ℤ) (f : (Nat × Nat × Nat) → Nat) :
    ∑ t ∈ S, (y t.1 + y t.2.1 + y t.2.2) * (f t : ℤ) =
      ∑ p ∈ Finset.Icc 1 N,
        y p * (∑ t ∈ S.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2), (f t : ℤ)) := by
  have hpoint : ∀ t ∈ S,
      (y t.1 + y t.2.1 + y t.2.2) * (f t : ℤ) =
        ∑ p ∈ Finset.Icc 1 N,
          if p = t.1 ∨ p = t.2.1 ∨ p = t.2.2 then y p * (f t : ℤ) else 0 := by
    intro t ht
    obtain ⟨h1, h12, h23, h3N⟩ := hS t ht
    rw [← Finset.sum_filter]
    have hflt : (Finset.Icc 1 N).filter (fun p => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) =
        ({t.1, t.2.1, t.2.2} : Finset Nat) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;> tauto
    rw [hflt, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_filter, Finset.mul_sum]

/-- Feasibility predicate for a quotient capacity profile `cap : Nat → Nat` in the `β`-flat (`t_1`)
regime at weight `≤ 12`. -/
def BetaFlatProfileFeasible (cap : Nat → Nat) : Prop :=
  (∀ i, (i = 0 ∨ 15 < i) → cap i = 0) ∧
  (∀ i ∈ Finset.Icc 1 15, cap i ≤ 2) ∧
  (∑ i ∈ Finset.Icc 1 15, cap i ≤ 12) ∧
  ∃ uCnt wCnt : (Nat × Nat × Nat) → Nat,
    (∀ t ∈ outsideSpreadTILines, uCnt t ≤ maxPreimageLinesOver (cap t.1) (cap t.2.1) (cap t.2.2)) ∧
    (∀ t ∈ nonTILinesPG32, wCnt t ≤ maxPreimageLinesOver (cap t.1) (cap t.2.1) (cap t.2.2)) ∧
    (∀ p ∈ Finset.Icc 1 15,
      ∑ t ∈ outsideSpreadTILines.toFinset.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2), uCnt t =
      ∑ t ∈ nonTILinesPG32.toFinset.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2), wCnt t) ∧
    32 ≤ 4 * ((Finset.Icc 1 15).filter (fun i => cap i = 2)).card +
         5 * ∑ t ∈ outsideSpreadTILines.toFinset, uCnt t

private lemma int_mul_le_nat_sub_mul {A B u bnd : Nat} (hub : u ≤ bnd) :
    ((A : ℤ) - (B : ℤ)) * (u : ℤ) ≤ (((A - B) * bnd : Nat) : ℤ) := by
  by_cases hAB : B ≤ A
  · have h1 : (A : ℤ) - (B : ℤ) = ((A - B : Nat) : ℤ) := by omega
    rw [h1]
    exact_mod_cast Nat.mul_le_mul_left (A - B) hub
  · have h0 : A - B = 0 := by omega
    have hneg : (A : ℤ) - (B : ℤ) ≤ 0 := by omega
    have hu0 : (0 : ℤ) ≤ (u : ℤ) := Nat.cast_nonneg u
    have hle0 : ((A : ℤ) - (B : ℤ)) * (u : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hu0
    simpa [h0] using hle0

private lemma int_sub_le_nat_sub (A B : Nat) :
    (A : ℤ) - (B : ℤ) ≤ ((A - B : Nat) : ℤ) := by
  omega

private lemma maxPreimageLinesOver_mono_all {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    maxPreimageLinesOver a₁ b₁ c₁ ≤ maxPreimageLinesOver a₂ b₂ c₂ := by
  unfold maxPreimageLinesOver
  by_cases h1 : (a₁ == 0 || b₁ == 0 || c₁ == 0) = true
  · simp [h1]
  · have h1' : a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ c₁ ≠ 0 := by
      revert h1
      simp only [Bool.or_eq_true, beq_iff_eq]
      tauto
    have h2 : (a₂ == 0 || b₂ == 0 || c₂ == 0) = false := by
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h4₁ h4₂
    all_goals
      try simp only [beq_iff_eq] at *
      omega

/-- An integer Farkas dual certificate `checkFarkasDualPacked d ub pack kMax dScale z = true`
refutes `BetaFlatProfileFeasible cap` for every profile `cap` bounded by `packedCapHi d ub pack`
with `((Icc 1 15).filter (cap · = 2)).card ≤ kMax`. -/
lemma checkFarkasDualPacked_refutes (d ub pack kMax dScale : Nat) (z : BTree Nat)
    (hcert : checkFarkasDualPacked d ub pack kMax dScale z = true)
    (cap : Nat → Nat)
    (hhi : ∀ p ∈ Finset.Icc 1 15, cap p ≤ packedCapHi d ub pack p)
    (hk : ((Finset.Icc 1 15).filter (fun i => cap i = 2)).card ≤ kMax) :
    ¬ BetaFlatProfileFeasible cap := by
  rintro ⟨_, _, _, uCnt, wCnt, hu_le, hw_le, hflow, h32⟩
  unfold checkFarkasDualPacked at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  obtain ⟨⟨hdScale_gt, _hz15⟩, hlt32⟩ := hcert
  have hbt := cert_btrees_nodup_and_eq_bool
  simp only [Bool.and_eq_true, beq_iff_eq] at hbt
  have hti_eq : outsideSpreadTILinesTree.toList = outsideSpreadTILines := hbt.1.1.1.1.1.1.1.1.1
  have hnti_eq : nonTILinesPG32Tree.toList = nonTILinesPG32 := hbt.1.1.1.1.1.1.1.1.2
  have hti_ord_b := hbt.1.1.1.1.1.1.1.2
  have hnti_ord_b := hbt.1.1.1.1.1.1.2
  let y : Nat → ℤ := fun p => ((BTree.getD (0 : Nat) z (p - 1) : Nat) : ℤ) - 1000
  have hti_ord : ∀ t ∈ outsideSpreadTILines.toFinset,
      1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 15 := by
    intro t ht
    have h := List.all_eq_true.mp hti_ord_b t (List.mem_toFinset.mp ht)
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have hnti_ord : ∀ t ∈ nonTILinesPG32.toFinset,
      1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 15 := by
    intro t ht
    have h := List.all_eq_true.mp hnti_ord_b t (List.mem_toFinset.mp ht)
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have hti_sum_eq :
      BTree.sumMap (fun (a, b, c) =>
        let bnd := maxPreimageLinesOver (packedCapHi d ub pack a) (packedCapHi d ub pack b) (packedCapHi d ub pack c)
        let cPos := (5 * dScale + BTree.getD 0 z (a - 1) + BTree.getD 0 z (b - 1) + BTree.getD 0 z (c - 1)) - 3000
        cPos * bnd) outsideSpreadTILinesTree =
      ∑ t ∈ outsideSpreadTILines.toFinset,
        ((5 * dScale + BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1) - 3000) *
          maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2)) := by
    rw [btree_sumMap_eq_finset_sum _ outsideSpreadTILinesTree
      (by rw [hti_eq]; exact outsideSpreadTILines_nodup)]
    simp [hti_eq]
  have hnti_sum_eq :
      BTree.sumMap (fun (a, b, c) =>
        let bnd := maxPreimageLinesOver (packedCapHi d ub pack a) (packedCapHi d ub pack b) (packedCapHi d ub pack c)
        let cPos := 3000 - (BTree.getD 0 z (a - 1) + BTree.getD 0 z (b - 1) + BTree.getD 0 z (c - 1))
        cPos * bnd) nonTILinesPG32Tree =
      ∑ t ∈ nonTILinesPG32.toFinset,
        ((3000 - (BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1))) *
          maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2)) := by
    rw [btree_sumMap_eq_finset_sum _ nonTILinesPG32Tree
      (by rw [hnti_eq]; exact nonTILinesPG32_nodup)]
    simp [hnti_eq]
  rw [hti_sum_eq, hnti_sum_eq] at hlt32
  have hti_lb :
      (5 * (dScale : ℤ)) * (∑ t ∈ outsideSpreadTILines.toFinset, (uCnt t : ℤ)) +
        ∑ t ∈ outsideSpreadTILines.toFinset, (y t.1 + y t.2.1 + y t.2.2) * (uCnt t : ℤ) ≤
      ((∑ t ∈ outsideSpreadTILines.toFinset,
        ((5 * dScale + BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1) - 3000) *
          maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2)) : Nat) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    refine Finset.sum_le_sum (fun t ht => ?_)
    obtain ⟨h1, h12, h23, h3⟩ := hti_ord t ht
    have hub_t : uCnt t ≤ maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2) :=
      (hu_le t (List.mem_toFinset.mp ht)).trans (maxPreimageLinesOver_mono_all
        (hhi t.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hhi t.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hhi t.2.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
    have hlin : 5 * (dScale : ℤ) * (uCnt t : ℤ) + (y t.1 + y t.2.1 + y t.2.2) * (uCnt t : ℤ) =
        (((5 * dScale + BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1) : Nat) : ℤ) - (3000 : ℤ)) * (uCnt t : ℤ) := by
      dsimp [y]; ring
    rw [hlin]
    exact int_mul_le_nat_sub_mul hub_t
  have hnti_lb :
      -(∑ t ∈ nonTILinesPG32.toFinset, (y t.1 + y t.2.1 + y t.2.2) * (wCnt t : ℤ)) ≤
      ((∑ t ∈ nonTILinesPG32.toFinset,
        ((3000 - (BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1))) *
          maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2)) : Nat) : ℤ) := by
    rw [← Finset.sum_neg_distrib, Nat.cast_sum]
    refine Finset.sum_le_sum (fun t ht => ?_)
    obtain ⟨h1, h12, h23, h3⟩ := hnti_ord t ht
    have hwb_t : wCnt t ≤ maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2) :=
      (hw_le t (List.mem_toFinset.mp ht)).trans (maxPreimageLinesOver_mono_all
        (hhi t.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hhi t.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hhi t.2.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
    have hlin : -((y t.1 + y t.2.1 + y t.2.2) * (wCnt t : ℤ)) =
        ((3000 : ℤ) - ((BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1) : Nat) : ℤ)) * (wCnt t : ℤ) := by
      dsimp [y]; ring
    rw [hlin]
    exact int_mul_le_nat_sub_mul hwb_t
  have hcancel :
      ∑ t ∈ outsideSpreadTILines.toFinset, (y t.1 + y t.2.1 + y t.2.2) * (uCnt t : ℤ) =
      ∑ t ∈ nonTILinesPG32.toFinset, (y t.1 + y t.2.1 + y t.2.2) * (wCnt t : ℤ) := by
    rw [sum_triple_linear_eq_point_sum 15 _ hti_ord y uCnt,
      sum_triple_linear_eq_point_sum 15 _ hnti_ord y wCnt]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    congr 1
    exact_mod_cast hflow p hp
  have hk_nat : 4 * dScale * ((Finset.Icc 1 15).filter (fun i => cap i = 2)).card ≤ 4 * dScale * kMax :=
    Nat.mul_le_mul_left (4 * dScale) hk
  have hk_int : (4 * (dScale : ℤ)) * (((Finset.Icc 1 15).filter (fun i => cap i = 2)).card : ℤ) ≤
      ((4 * dScale * kMax : Nat) : ℤ) := by
    exact_mod_cast hk_nat
  have hlt_int :
      ((4 * dScale * kMax : Nat) : ℤ) +
        ((∑ t ∈ outsideSpreadTILines.toFinset,
          ((5 * dScale + BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1) - 3000) *
            maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2)) : Nat) : ℤ) +
        ((∑ t ∈ nonTILinesPG32.toFinset,
          ((3000 - (BTree.getD 0 z (t.1 - 1) + BTree.getD 0 z (t.2.1 - 1) + BTree.getD 0 z (t.2.2 - 1))) *
            maxPreimageLinesOver (packedCapHi d ub pack t.1) (packedCapHi d ub pack t.2.1) (packedCapHi d ub pack t.2.2)) : Nat) : ℤ) <
      32 * (dScale : ℤ) := by
    exact_mod_cast hlt32
  have h32_scaled :
      32 * (dScale : ℤ) ≤
        (4 * (dScale : ℤ)) * (((Finset.Icc 1 15).filter (fun i => cap i = 2)).card : ℤ) +
        (5 * (dScale : ℤ)) * (∑ t ∈ outsideSpreadTILines.toFinset, (uCnt t : ℤ)) := by
    have h32_int : (32 : ℤ) ≤
        4 * (((Finset.Icc 1 15).filter (fun i => cap i = 2)).card : ℤ) +
        5 * (∑ t ∈ outsideSpreadTILines.toFinset, (uCnt t : ℤ)) := by
      exact_mod_cast h32
    have hd0 : (0 : ℤ) ≤ (dScale : ℤ) := Nat.cast_nonneg dScale
    have hmul := mul_le_mul_of_nonneg_right h32_int hd0
    linarith
  linarith

/-! ### Symmetry Dominance and `no_betaFlat_profile_le_12` -/

private def capLexFrom (cap : Nat → Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let idx := 16 - (rem + 1)
      cap idx * 3 ^ rem + capLexFrom cap rem

private lemma capLexFrom_lt (cap : Nat → Nat)
    (h2 : ∀ i ∈ Finset.Icc 1 15, cap i ≤ 2) :
    ∀ rem, rem ≤ 15 → capLexFrom cap rem < 3 ^ rem
  | 0, _ => by simp [capLexFrom]
  | rem + 1, hrem => by
      simp only [capLexFrom]
      have hidx : 16 - (rem + 1) ∈ Finset.Icc 1 15 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc := h2 (16 - (rem + 1)) hidx
      have ih := capLexFrom_lt cap h2 rem (by omega)
      have hpow_pos : 1 ≤ 3 ^ rem := Nat.one_le_pow rem 3 (by decide)
      have hmul : cap (16 - (rem + 1)) * 3 ^ rem ≤ 2 * 3 ^ rem :=
        Nat.mul_le_mul_right (3 ^ rem) hc
      rw [pow_succ']
      omega

private lemma checkSymDominatesPacked_sound (g : BTree Nat) (d ub pack : Nat)
    (hg : ∀ p ∈ Finset.Icc 1 15, BTree.getD 0 g p ∈ Finset.Icc 1 15)
    (cap : Nat → Nat)
    (hcap2 : ∀ p ∈ Finset.Icc 1 15, cap p ≤ 2)
    (hlo : ∀ p ∈ Finset.Icc 1 15, packedCapLo d pack p ≤ cap p)
    (hhi : ∀ p ∈ Finset.Icc 1 15, cap p ≤ packedCapHi d ub pack p) :
    ∀ (rem idx : Nat), rem ≤ 15 → idx + rem = 16 →
      checkSymDominatesPacked g d ub pack rem idx = true →
      let cap' := fun i => if 1 ≤ i ∧ i ≤ 15 then cap (BTree.getD 0 g i) else 0
      capLexFrom cap rem < capLexFrom cap' rem
  | 0, _, _, _, h => by simp [checkSymDominatesPacked] at h
  | rem + 1, idx, hrem, hsum, h => by
      intro cap'
      have hidx_eq : idx = 16 - (rem + 1) := by omega
      have hidx_mem : idx ∈ Finset.Icc 1 15 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hidx_1_15 : 1 ≤ idx ∧ idx ≤ 15 := Finset.mem_Icc.mp hidx_mem
      have hgIdx_mem : BTree.getD 0 g idx ∈ Finset.Icc 1 15 := hg idx hidx_mem
      have hcap'_idx : cap' idx = cap (BTree.getD 0 g idx) := by simp [cap', hidx_1_15]
      unfold checkSymDominatesPacked at h
      dsimp only at h
      split_ifs at h with hlt heq
      · have h1 : cap idx ≤ packedCapHi d ub pack idx := hhi idx hidx_mem
        have h2 : packedCapLo d pack (BTree.getD 0 g idx) ≤ cap' idx := by
          rw [hcap'_idx]
          exact hlo _ hgIdx_mem
        have hlt_cap : cap idx + 1 ≤ cap' idx := by omega
        have hlt_rem : capLexFrom cap rem < 3 ^ rem :=
          capLexFrom_lt cap hcap2 rem (by omega)
        simp only [capLexFrom, ← hidx_eq]
        have hmul : (cap idx + 1) * 3 ^ rem ≤ cap' idx * 3 ^ rem :=
          Nat.mul_le_mul_right (3 ^ rem) hlt_cap
        rw [add_mul, one_mul] at hmul
        omega
      · simp only [Bool.and_eq_true, beq_iff_eq] at heq
        have h1_lo : packedCapLo d pack idx ≤ cap idx := hlo idx hidx_mem
        have h1_hi : cap idx ≤ packedCapHi d ub pack idx := hhi idx hidx_mem
        have h2_lo : packedCapLo d pack (BTree.getD 0 g idx) ≤ cap' idx := by
          rw [hcap'_idx]; exact hlo _ hgIdx_mem
        have h2_hi : cap' idx ≤ packedCapHi d ub pack (BTree.getD 0 g idx) := by
          rw [hcap'_idx]; exact hhi _ hgIdx_mem
        have hsame : cap idx = cap' idx := by omega
        have ih := checkSymDominatesPacked_sound g d ub pack hg cap hcap2 hlo hhi
          rem (idx + 1) (by omega) (by omega) h
        dsimp only at ih
        simp only [capLexFrom, ← hidx_eq, hsame]
        exact Nat.add_lt_add_left ih _

private lemma betaFlatProfileFeasible_perm (gi : Nat) (hgi : gi < 120)
    (cap : Nat → Nat) (hfeas : BetaFlatProfileFeasible cap) :
    let g := BTree.getD .empty spreadStabilizerPerms gi
    BetaFlatProfileFeasible (fun i => if 1 ≤ i ∧ i ≤ 15 then cap (BTree.getD 0 g i) else 0) := by
  intro g
  obtain ⟨h0_out, hcap2, hsum12, uCnt, wCnt, hu_le, hw_le, hflow, h32⟩ := hfeas
  have hgrp := List.all_eq_true.mp spreadStabilizerPerms_group_bool gi (List.mem_range.mpr hgi)
  dsimp only at hgrp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrp
  obtain ⟨⟨⟨hgj_lt, hpts_b⟩, hti_b⟩, hnti_b⟩ := hgrp
  let gj := BTree.getD 0 spreadStabilizerInvTree gi
  let gInv := BTree.getD .empty spreadStabilizerPerms gj
  have hg_pt : ∀ p ∈ Finset.Icc 1 15,
      BTree.getD 0 g p ∈ Finset.Icc 1 15 ∧
      BTree.getD 0 gInv (BTree.getD 0 g p) = p ∧
      BTree.getD 0 g (BTree.getD 0 gInv p) = p := by
    intro p hp
    obtain ⟨hp1, hp15⟩ := Finset.mem_Icc.mp hp
    have hk := List.all_eq_true.mp hpts_b (p - 1) (List.mem_range.mpr (by omega))
    have hsub : p - 1 + 1 = p := by omega
    simp only [hsub, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    exact ⟨Finset.mem_Icc.mpr ⟨hk.1.1.1, hk.1.1.2⟩, hk.1.2, hk.2⟩
  have hgrp_inv := List.all_eq_true.mp spreadStabilizerPerms_group_bool gj (List.mem_range.mpr hgj_lt)
  dsimp only at hgrp_inv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrp_inv
  obtain ⟨⟨⟨_, hpts_inv_b⟩, hti_inv_b⟩, hnti_inv_b⟩ := hgrp_inv
  have hgInv_pt : ∀ q ∈ Finset.Icc 1 15, BTree.getD 0 gInv q ∈ Finset.Icc 1 15 := by
    intro q hq
    obtain ⟨hq1, hq15⟩ := Finset.mem_Icc.mp hq
    have hk := List.all_eq_true.mp hpts_inv_b (q - 1) (List.mem_range.mpr (by omega))
    have hsub : q - 1 + 1 = q := by omega
    simp only [hsub, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    exact Finset.mem_Icc.mpr ⟨hk.1.1.1, hk.1.1.2⟩
  -- Note: `g` is ALSO the inverse of `gInv` on `Icc 1 15`, so for any triple `s`,
  -- `sortedTriple (g (gInv ...))` equals `s` because `BTree.getD .empty spreadStabilizerPerms (inv gj)` agrees with `g` on `1..15`!
  let gjj := BTree.getD 0 spreadStabilizerInvTree gj
  let gInvInv := BTree.getD .empty spreadStabilizerPerms gjj
  have hgInvInv_eq : ∀ q ∈ Finset.Icc 1 15, BTree.getD 0 gInvInv q = BTree.getD 0 g q := by
    intro q hq
    obtain ⟨hq1, hq15⟩ := Finset.mem_Icc.mp hq
    have hk := List.all_eq_true.mp hpts_inv_b (q - 1) (List.mem_range.mpr (by omega))
    have hsub : q - 1 + 1 = q := by omega
    simp only [hsub, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    -- `gInvInv (gInv (g q)) = g q`? Wait: `hk.1.2` says `BTree.getD 0 gInvInv (BTree.getD 0 gInv q) = q`,
    -- and applying at `BTree.getD 0 g q` where `gInv (g q) = q` gives `gInvInv q = g q`!
    have hgp := (hg_pt q hq).1
    obtain ⟨hgp1, hgp15⟩ := Finset.mem_Icc.mp hgp
    have hk2 := List.all_eq_true.mp hpts_inv_b (BTree.getD 0 g q - 1) (List.mem_range.mpr (by omega))
    have hsub2 : BTree.getD 0 g q - 1 + 1 = BTree.getD 0 g q := by omega
    simp only [hsub2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk2
    have heq1 := hk2.1.2
    rw [(hg_pt q hq).2.1] at heq1
    exact heq1
  have hbt := cert_btrees_nodup_and_eq_bool
  simp only [Bool.and_eq_true, beq_iff_eq] at hbt
  have hti_ord : ∀ t ∈ outsideSpreadTILines,
      1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 15 := by
    intro t ht
    have h := List.all_eq_true.mp hbt.1.1.1.1.1.1.1.2 t ht
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  have hnti_ord : ∀ t ∈ nonTILinesPG32,
      1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 15 := by
    intro t ht
    have h := List.all_eq_true.mp hbt.1.1.1.1.1.1.2 t ht
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  let φg : (Nat × Nat × Nat) → (Nat × Nat × Nat) := fun t =>
    sortedTriple (BTree.getD 0 g t.1) (BTree.getD 0 g t.2.1) (BTree.getD 0 g t.2.2)
  let φInv : (Nat × Nat × Nat) → (Nat × Nat × Nat) := fun t =>
    sortedTriple (BTree.getD 0 gInv t.1) (BTree.getD 0 gInv t.2.1) (BTree.getD 0 gInv t.2.2)
  have hti_bij : ∀ t ∈ outsideSpreadTILines, φg t ∈ outsideSpreadTILines ∧ φInv (φg t) = t := by
    intro t ht
    have h := List.all_eq_true.mp hti_b t ht
    simpa [φg, φInv, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] using h
  have hti_inv_bij : ∀ s ∈ outsideSpreadTILines, φInv s ∈ outsideSpreadTILines ∧ φg (φInv s) = s := by
    intro s hs
    have h := List.all_eq_true.mp hti_inv_b s hs
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    refine ⟨h.1, ?_⟩
    obtain ⟨h1, h12, h23, h3⟩ := hti_ord (φInv s) h.1
    dsimp [φg]
    rw [← hgInvInv_eq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      ← hgInvInv_eq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      ← hgInvInv_eq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    exact h.2
  have hnti_bij : ∀ t ∈ nonTILinesPG32, φg t ∈ nonTILinesPG32 ∧ φInv (φg t) = t := by
    intro t ht
    have h := List.all_eq_true.mp hnti_b t ht
    simpa [φg, φInv, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] using h
  have hnti_inv_bij : ∀ s ∈ nonTILinesPG32, φInv s ∈ nonTILinesPG32 ∧ φg (φInv s) = s := by
    intro s hs
    have h := List.all_eq_true.mp hnti_inv_b s hs
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    refine ⟨h.1, ?_⟩
    obtain ⟨h1, h12, h23, h3⟩ := hnti_ord (φInv s) h.1
    dsimp [φg]
    rw [← hgInvInv_eq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      ← hgInvInv_eq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      ← hgInvInv_eq _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    exact h.2
  let cap' : Nat → Nat := fun i => if 1 ≤ i ∧ i ≤ 15 then cap (BTree.getD 0 g i) else 0
  refine ⟨?_, ?_, ?_, fun t => uCnt (φg t), fun t => wCnt (φg t), ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [cap']
    rcases hi with rfl | hgt
    · simp
    · simp [show ¬ (i ≤ 15) by omega]
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    dsimp only [cap']
    simp only [hi', and_self, ↓reduceIte]
    exact hcap2 _ (hg_pt i hi).1
  · have hsum_eq : ∑ i ∈ Finset.Icc 1 15, cap' i = ∑ j ∈ Finset.Icc 1 15, cap j := by
      refine Finset.sum_bij (fun i _ => BTree.getD 0 g i)
        (fun i hi => (hg_pt i hi).1)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 := (hg_pt i₁ hi₁).2.1
          have h2 := (hg_pt i₂ hi₂).2.1
          rw [heq] at h1
          exact h1.symm.trans h2)
        (fun j hj => ⟨BTree.getD 0 gInv j, hgInv_pt j hj, (hg_pt j hj).2.2⟩)
        (fun i hi => by
          have hi' := Finset.mem_Icc.mp hi
          simp [cap', hi'])
    rw [hsum_eq]
    exact hsum12
  · intro t ht
    obtain ⟨h1, h12, h23, h3⟩ := hti_ord t ht
    have h1m : 1 ≤ t.1 ∧ t.1 ≤ 15 := ⟨by omega, by omega⟩
    have h2m : 1 ≤ t.2.1 ∧ t.2.1 ≤ 15 := ⟨by omega, by omega⟩
    have h3m : 1 ≤ t.2.2 ∧ t.2.2 ≤ 15 := ⟨by omega, by omega⟩
    have hle := hu_le (φg t) (hti_bij t ht).1
    dsimp [φg] at hle
    rw [maxPreimageLinesOver_sortedTriple cap] at hle
    simpa [cap', h1m, h2m, h3m, φg] using hle
  · intro t ht
    obtain ⟨h1, h12, h23, h3⟩ := hnti_ord t ht
    have h1m : 1 ≤ t.1 ∧ t.1 ≤ 15 := ⟨by omega, by omega⟩
    have h2m : 1 ≤ t.2.1 ∧ t.2.1 ≤ 15 := ⟨by omega, by omega⟩
    have h3m : 1 ≤ t.2.2 ∧ t.2.2 ≤ 15 := ⟨by omega, by omega⟩
    have hle := hw_le (φg t) (hnti_bij t ht).1
    dsimp [φg] at hle
    rw [maxPreimageLinesOver_sortedTriple cap] at hle
    simpa [cap', h1m, h2m, h3m, φg] using hle
  · intro p hp
    let q := BTree.getD 0 g p
    have hq : q ∈ Finset.Icc 1 15 := (hg_pt p hp).1
    have hmem_iff : ∀ (t : Nat × Nat × Nat),
        1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 15 →
        ((p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ↔
          (q = (φg t).1 ∨ q = (φg t).2.1 ∨ q = (φg t).2.2)) := by
      intro t ⟨h1, h12, h23, h3⟩
      dsimp [φg]
      rw [sortedTriple_mem_iff_three]
      have hinj : ∀ x ∈ Finset.Icc 1 15, q = BTree.getD 0 g x ↔ p = x := by
        intro x hx
        constructor
        · intro heq
          have h1' := (hg_pt p hp).2.1
          have h2' := (hg_pt x hx).2.1
          dsimp [q] at heq
          rw [heq] at h1'
          exact h1'.symm.trans h2'
        · rintro rfl; rfl
      rw [hinj t.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hinj t.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hinj t.2.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have hsum_u :
        ∑ t ∈ outsideSpreadTILines.toFinset.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2), uCnt (φg t) =
        ∑ s ∈ outsideSpreadTILines.toFinset.filter (fun s => q = s.1 ∨ q = s.2.1 ∨ q = s.2.2), uCnt s := by
      refine Finset.sum_bij (fun t _ => φg t)
        (fun t ht => by
          obtain ⟨htL, hp_t⟩ := Finset.mem_filter.mp ht
          have htL' := List.mem_toFinset.mp htL
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hti_bij t htL').1,
            (hmem_iff t (hti_ord t htL')).mp hp_t⟩)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          have h1 := (hti_bij t₁ (List.mem_toFinset.mp (Finset.mem_filter.mp ht₁).1)).2
          have h2 := (hti_bij t₂ (List.mem_toFinset.mp (Finset.mem_filter.mp ht₂).1)).2
          rw [heq] at h1
          exact h1.symm.trans h2)
        (fun s hs => by
          obtain ⟨hsL, hq_s⟩ := Finset.mem_filter.mp hs
          have hsL' := List.mem_toFinset.mp hsL
          obtain ⟨hinv_mem, hinv_eq⟩ := hti_inv_bij s hsL'
          refine ⟨φInv s, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hinv_mem, ?_⟩, hinv_eq⟩
          rw [hmem_iff (φInv s) (hti_ord (φInv s) hinv_mem), hinv_eq]
          exact hq_s)
        (fun _ _ => rfl)
    have hsum_w :
        ∑ t ∈ nonTILinesPG32.toFinset.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2), wCnt (φg t) =
        ∑ s ∈ nonTILinesPG32.toFinset.filter (fun s => q = s.1 ∨ q = s.2.1 ∨ q = s.2.2), wCnt s := by
      refine Finset.sum_bij (fun t _ => φg t)
        (fun t ht => by
          obtain ⟨htL, hp_t⟩ := Finset.mem_filter.mp ht
          have htL' := List.mem_toFinset.mp htL
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hnti_bij t htL').1,
            (hmem_iff t (hnti_ord t htL')).mp hp_t⟩)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          have h1 := (hnti_bij t₁ (List.mem_toFinset.mp (Finset.mem_filter.mp ht₁).1)).2
          have h2 := (hnti_bij t₂ (List.mem_toFinset.mp (Finset.mem_filter.mp ht₂).1)).2
          rw [heq] at h1
          exact h1.symm.trans h2)
        (fun s hs => by
          obtain ⟨hsL, hq_s⟩ := Finset.mem_filter.mp hs
          have hsL' := List.mem_toFinset.mp hsL
          obtain ⟨hinv_mem, hinv_eq⟩ := hnti_inv_bij s hsL'
          refine ⟨φInv s, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hinv_mem, ?_⟩, hinv_eq⟩
          rw [hmem_iff (φInv s) (hnti_ord (φInv s) hinv_mem), hinv_eq]
          exact hq_s)
        (fun _ _ => rfl)
    rw [hsum_u, hsum_w]
    exact hflow q hq
  · have hk_eq :
        ((Finset.Icc 1 15).filter (fun i => cap' i = 2)).card =
        ((Finset.Icc 1 15).filter (fun j => cap j = 2)).card := by
      refine Finset.card_bij (fun i _ => BTree.getD 0 g i)
        (fun i hi => by
          obtain ⟨hi_m, hi2⟩ := Finset.mem_filter.mp hi
          have hi_b := Finset.mem_Icc.mp hi_m
          simp only [cap', hi_b, and_self, ↓reduceIte] at hi2
          exact Finset.mem_filter.mpr ⟨(hg_pt i hi_m).1, hi2⟩)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 := (hg_pt i₁ (Finset.mem_filter.mp hi₁).1).2.1
          have h2 := (hg_pt i₂ (Finset.mem_filter.mp hi₂).1).2.1
          rw [heq] at h1
          exact h1.symm.trans h2)
        (fun j hj => by
          obtain ⟨hj_m, hj2⟩ := Finset.mem_filter.mp hj
          have hinv_m := hgInv_pt j hj_m
          have hinv_b := Finset.mem_Icc.mp hinv_m
          refine ⟨BTree.getD 0 gInv j, Finset.mem_filter.mpr ⟨hinv_m, ?_⟩, (hg_pt j hj_m).2.2⟩
          simp [cap', hinv_b, (hg_pt j hj_m).2.2, hj2])
    have hu_tot_eq :
        ∑ t ∈ outsideSpreadTILines.toFinset, uCnt (φg t) =
        ∑ s ∈ outsideSpreadTILines.toFinset, uCnt s := by
      refine Finset.sum_bij (fun t _ => φg t)
        (fun t ht => List.mem_toFinset.mpr (hti_bij t (List.mem_toFinset.mp ht)).1)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          have h1 := (hti_bij t₁ (List.mem_toFinset.mp ht₁)).2
          have h2 := (hti_bij t₂ (List.mem_toFinset.mp ht₂)).2
          rw [heq] at h1
          exact h1.symm.trans h2)
        (fun s hs => by
          obtain ⟨hinv_m, hinv_eq⟩ := hti_inv_bij s (List.mem_toFinset.mp hs)
          exact ⟨φInv s, List.mem_toFinset.mpr hinv_m, hinv_eq⟩)
        (fun _ _ => rfl)
    rw [hk_eq, hu_tot_eq]
    exact h32

private lemma pack_update_spec {d pack v : Nat} (hpack : pack < 2 ^ (2 * d + 2)) (hv : v ≤ 2) :
    let p := d + 1
    let pack' := pack ||| (v <<< (2 * p))
    pack' < 2 ^ (2 * p + 2) ∧
    (∀ i ∈ Finset.Icc 1 d, (pack' >>> (2 * i)) &&& 3 = (pack >>> (2 * i)) &&& 3) ∧
    (pack' >>> (2 * p)) &&& 3 = v := by
  intro p pack'
  have h2p : 2 * d + 2 = 2 * p := by dsimp [p]; omega
  rw [h2p] at hpack
  have hv_lt : v < 2 ^ 2 := by omega
  have hv_shift_lt : v <<< (2 * p) < 2 ^ (2 * p + 2) := by
    rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ (2 * p)) (2 ^ 2)]
    exact Nat.mul_lt_mul_of_pos_right hv_lt (Nat.two_pow_pos (2 * p))
  have hpack_lt' : pack < 2 ^ (2 * p + 2) :=
    lt_trans hpack (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpack'_lt : pack' < 2 ^ (2 * p + 2) := Nat.or_lt_two_pow hpack_lt' hv_shift_lt
  have h3_tb : ∀ k, (3 : Nat).testBit k = decide (k < 2) := by
    intro k
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp only [show ¬ (k + 2 < 2) by omega, decide_false]
      exact Nat.testBit_lt_two_pow (by
        calc (3 : Nat) < 2 ^ 2 := by decide
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hpack'_lt, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi1, hid⟩ := Finset.mem_Icc.mp hi
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, h3_tb]
    by_cases hk2 : k < 2
    · simp only [hk2, decide_true, Bool.and_true, Nat.testBit_shiftRight]
      dsimp [pack']
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hnot : ¬ (2 * i + k ≥ 2 * p) := by dsimp [p]; omega
      simp [hnot]
    · simp [hk2]
  · apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, h3_tb]
    by_cases hk2 : k < 2
    · simp only [hk2, decide_true, Bool.and_true, Nat.testBit_shiftRight]
      dsimp [pack']
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : 2 * p + k ≥ 2 * p := by omega
      have hpack_tb : pack.testBit (2 * p + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hpack (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub : 2 * p + k - 2 * p = k := by omega
      simp [hge, hpack_tb, hsub]
    · simp only [hk2, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma verifyFarkasSymTree_sound (cap : Nat → Nat)
    (hfeas : BetaFlatProfileFeasible cap)
    (hdom : ∀ cap' : Nat → Nat,
      (∀ i ∈ Finset.Icc 1 15, cap' i ≤ 2) →
      capLexFrom cap 15 < capLexFrom cap' 15 → ¬ BetaFlatProfileFeasible cap') :
    ∀ (tree : FarkasSymTree) (d used kFixed pack : Nat),
      d ≤ 15 →
      used = ∑ i ∈ Finset.Icc 1 d, cap i →
      kFixed = ((Finset.Icc 1 d).filter (fun i => cap i = 2)).card →
      (∀ i ∈ Finset.Icc 1 d, (pack >>> (2 * i)) &&& 3 = cap i) →
      pack < 2 ^ (2 * d + 2) →
      verifyFarkasSymTree 12 d used kFixed pack tree = true →
      False
  | .prune, d, used, _, _, hd15, hused, _, _, _, h => by
      simp only [verifyFarkasSymTree, decide_eq_true_eq] at h
      have hsub : Finset.Icc 1 d ⊆ Finset.Icc 1 15 :=
        Finset.Icc_subset_Icc_right hd15
      have hle : used ≤ ∑ i ∈ Finset.Icc 1 15, cap i := by
        rw [hused]
        exact Finset.sum_le_sum_of_subset hsub
      have h12 := hfeas.2.2.1
      omega
  | .sym gi, d, used, kFixed, pack, hd15, hused, _, hpack_eq, _, h => by
      unfold verifyFarkasSymTree at h
      have hsub : Finset.Icc 1 d ⊆ Finset.Icc 1 15 := Finset.Icc_subset_Icc_right hd15
      have hused_le : used ≤ 12 := by
        rw [hused]
        exact (Finset.sum_le_sum_of_subset hsub).trans hfeas.2.2.1
      have hnot_gt : ¬ (12 < used) := by omega
      simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hgi_lt, hsym⟩ := h
      let remT := 12 - used
      let ub := if remT < 2 then remT else 2
      have hsplit_sum :
          ∑ i ∈ Finset.Icc 1 15, cap i =
            (∑ i ∈ Finset.Icc 1 d, cap i) + ∑ i ∈ Finset.Icc (d + 1) 15, cap i := by
        have hu : Finset.Icc 1 d ∪ Finset.Icc (d + 1) 15 = Finset.Icc 1 15 := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) 15) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [← hu, Finset.sum_union hdisj]
      have hrem_sum : ∑ i ∈ Finset.Icc (d + 1) 15, cap i ≤ remT := by
        have h12 := hfeas.2.2.1
        omega
      have hlo : ∀ p ∈ Finset.Icc 1 15, packedCapLo d pack p ≤ cap p := by
        intro p hp
        unfold packedCapLo
        split_ifs with hpd
        · rw [hpack_eq p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, hpd⟩)]
        · exact Nat.zero_le _
      have hhi : ∀ p ∈ Finset.Icc 1 15, cap p ≤ packedCapHi d ub pack p := by
        intro p hp
        unfold packedCapHi
        split_ifs with hpd
        · rw [hpack_eq p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, hpd⟩)]
        · have hp_rem : p ∈ Finset.Icc (d + 1) 15 :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hp).2⟩
          have hle_rem : cap p ≤ remT :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_rem).trans hrem_sum
          have hle_2 : cap p ≤ 2 := hfeas.2.1 p hp
          dsimp [ub]
          split_ifs <;> omega
      let g := BTree.getD .empty spreadStabilizerPerms gi
      have hgrp := List.all_eq_true.mp spreadStabilizerPerms_group_bool gi (List.mem_range.mpr hgi_lt)
      dsimp only at hgrp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrp
      have hg_in : ∀ p ∈ Finset.Icc 1 15, BTree.getD 0 g p ∈ Finset.Icc 1 15 := by
        intro p hp
        obtain ⟨hp1, hp15⟩ := Finset.mem_Icc.mp hp
        have hk := List.all_eq_true.mp hgrp.1.1.2 (p - 1) (List.mem_range.mpr (by omega))
        have hsub' : p - 1 + 1 = p := by omega
        simp only [hsub', Bool.and_eq_true, decide_eq_true_eq] at hk
        exact Finset.mem_Icc.mpr ⟨hk.1.1.1, hk.1.1.2⟩
      have hlt_lex := checkSymDominatesPacked_sound g d ub pack hg_in cap hfeas.2.1 hlo hhi
        15 1 (le_refl 15) rfl hsym
      have hfeas' := betaFlatProfileFeasible_perm gi hgi_lt cap hfeas
      exact hdom _ hfeas'.2.1 hlt_lex hfeas'
  | .dual dScale z, d, used, kFixed, pack, hd15, hused, hkFixed, hpack_eq, _, h => by
      unfold verifyFarkasSymTree at h
      have hsub : Finset.Icc 1 d ⊆ Finset.Icc 1 15 := Finset.Icc_subset_Icc_right hd15
      have hused_le : used ≤ 12 := by
        rw [hused]
        exact (Finset.sum_le_sum_of_subset hsub).trans hfeas.2.2.1
      have hnot_gt : ¬ (12 < used) := by omega
      simp only [hnot_gt, ↓reduceIte] at h
      let remT := 12 - used
      let ub := if remT < 2 then remT else 2
      have hsplit_sum :
          ∑ i ∈ Finset.Icc 1 15, cap i =
            (∑ i ∈ Finset.Icc 1 d, cap i) + ∑ i ∈ Finset.Icc (d + 1) 15, cap i := by
        have hu : Finset.Icc 1 d ∪ Finset.Icc (d + 1) 15 = Finset.Icc 1 15 := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) 15) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [← hu, Finset.sum_union hdisj]
      have hrem_sum : ∑ i ∈ Finset.Icc (d + 1) 15, cap i ≤ remT := by
        have h12 := hfeas.2.2.1
        omega
      have hhi : ∀ p ∈ Finset.Icc 1 15, cap p ≤ packedCapHi d ub pack p := by
        intro p hp
        unfold packedCapHi
        split_ifs with hpd
        · rw [hpack_eq p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, hpd⟩)]
        · have hp_rem : p ∈ Finset.Icc (d + 1) 15 :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hp).2⟩
          have hle_rem : cap p ≤ remT :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_rem).trans hrem_sum
          have hle_2 : cap p ≤ 2 := hfeas.2.1 p hp
          dsimp [ub]
          split_ifs <;> omega
      have hk_le : ((Finset.Icc 1 15).filter (fun i => cap i = 2)).card ≤ kFixed + remT / 2 := by
        have hu : Finset.Icc 1 d ∪ Finset.Icc (d + 1) 15 = Finset.Icc 1 15 := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) 15) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [← hu, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ← hkFixed]
        have h2mul : 2 * ((Finset.Icc (d + 1) 15).filter (fun i => cap i = 2)).card ≤
            ∑ i ∈ Finset.Icc (d + 1) 15, cap i := by
          calc 2 * ((Finset.Icc (d + 1) 15).filter (fun i => cap i = 2)).card
              = ∑ i ∈ (Finset.Icc (d + 1) 15).filter (fun i => cap i = 2), cap i := by
                  rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
                  simp [mul_comm]
            _ ≤ ∑ i ∈ Finset.Icc (d + 1) 15, cap i :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      exact checkFarkasDualPacked_refutes d ub pack (kFixed + remT / 2) dScale z h cap hhi hk_le hfeas
  | .branch c0 c1 c2, d, used, kFixed, pack, _, hused, hkFixed, hpack_eq, hpack_lt, h => by
      unfold verifyFarkasSymTree at h
      dsimp only at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hd_lt, hc0⟩, hc1⟩, hc2⟩ := h
      have hp_mem : d + 1 ∈ Finset.Icc 1 15 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcap_p2 : cap (d + 1) ≤ 2 := hfeas.2.1 (d + 1) hp_mem
      have hIcc_succ : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_mem : d + 1 ∉ Finset.Icc 1 d := by simp [Finset.mem_Icc]
      have hused_succ : ∑ i ∈ Finset.Icc 1 (d + 1), cap i = used + cap (d + 1) := by
        rw [hIcc_succ, Finset.sum_insert hnot_mem, ← hused, add_comm]
      have h012 : cap (d + 1) = 0 ∨ cap (d + 1) = 1 ∨ cap (d + 1) = 2 := by omega
      rcases h012 with hp0 | hp1 | hp2
      · obtain ⟨hp_lt', hp_old, hp_new⟩ := pack_update_spec hpack_lt (show 0 ≤ 2 by decide)
        simp only [Nat.zero_shiftLeft, Nat.or_zero] at hp_lt' hp_old hp_new
        have hk_succ : ((Finset.Icc 1 (d + 1)).filter (fun i => cap i = 2)).card = kFixed := by
          rw [hIcc_succ, Finset.filter_insert]
          simp [hp0, hkFixed]
        exact verifyFarkasSymTree_sound cap hfeas hdom c0 (d + 1) used kFixed pack
          (by omega) (by rw [hused_succ, hp0, add_zero]) hk_succ.symm
          (fun i hi => by
            rw [hIcc_succ, Finset.mem_insert] at hi
            rcases hi with rfl | hi'
            · rw [hp0]; exact hp_new
            · exact hpack_eq i hi')
          hp_lt' hc0
      · obtain ⟨hp_lt', hp_old, hp_new⟩ := pack_update_spec hpack_lt (show 1 ≤ 2 by decide)
        have hk_succ : ((Finset.Icc 1 (d + 1)).filter (fun i => cap i = 2)).card = kFixed := by
          rw [hIcc_succ, Finset.filter_insert]
          simp [hp1, hkFixed]
        exact verifyFarkasSymTree_sound cap hfeas hdom c1 (d + 1) (used + 1) kFixed
          (pack ||| (1 <<< (2 * (d + 1))))
          (by omega) (by rw [hused_succ, hp1]) hk_succ.symm
          (fun i hi => by
            rw [hIcc_succ, Finset.mem_insert] at hi
            rcases hi with rfl | hi'
            · rw [hp1]; exact hp_new
            · rw [hp_old i hi']; exact hpack_eq i hi')
          hp_lt' hc1
      · obtain ⟨hp_lt', hp_old, hp_new⟩ := pack_update_spec hpack_lt (show 2 ≤ 2 by decide)
        have hk_succ : ((Finset.Icc 1 (d + 1)).filter (fun i => cap i = 2)).card = kFixed + 1 := by
          rw [hIcc_succ, Finset.filter_insert]
          simp only [hp2, ↓reduceIte]
          have hnot_f : d + 1 ∉ (Finset.Icc 1 d).filter (fun i => cap i = 2) :=
            fun h => hnot_mem (Finset.mem_filter.mp h).1
          rw [Finset.card_insert_of_notMem hnot_f, hkFixed]
        exact verifyFarkasSymTree_sound cap hfeas hdom c2 (d + 1) (used + 2) (kFixed + 1)
          (pack ||| (2 <<< (2 * (d + 1))))
          (by omega) (by rw [hused_succ, hp2]) hk_succ.symm
          (fun i hi => by
            rw [hIcc_succ, Finset.mem_insert] at hi
            rcases hi with rfl | hi'
            · rw [hp2]; exact hp_new
            · rw [hp_old i hi']; exact hpack_eq i hi')
          hp_lt' hc2

/-- **Soundness of `betaFlatFarkasTree12`**: no quotient capacity profile `cap : Nat → Nat` can
satisfy `BetaFlatProfileFeasible cap`. -/
theorem no_betaFlat_profile_le_12 :
    ∀ cap : Nat → Nat, ¬ BetaFlatProfileFeasible cap := by
  have hmain : ∀ m : Nat, ∀ cap : Nat → Nat,
      3 ^ 15 - capLexFrom cap 15 = m → ¬ BetaFlatProfileFeasible cap := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro cap hm hfeas
        refine verifyFarkasSymTree_sound cap hfeas ?_ betaFlatFarkasTree12 0 0 0 0
          (by decide) (by simp) (by simp) (by simp) (by decide) betaFlatFarkasTree12_valid
        intro cap' hcap'2 hlt_lex
        have hlt3 : capLexFrom cap' 15 < 3 ^ 15 := capLexFrom_lt cap' hcap'2 15 (le_refl 15)
        exact ih (3 ^ 15 - capLexFrom cap' 15) (by omega) cap' rfl
  intro cap
  exact hmain (3 ^ 15 - capLexFrom cap 15) cap rfl

/-! ### Soundness of `patternT2FarkasTree19` (`no_patternT2_subset_ge_19`) -/

private lemma checkT2ExactFarkasDual_refutes (aMask dScale : Nat) (z : BTree Nat)
    (hcert : checkT2ExactFarkasDual aMask dScale z = true)
    (trSet : Finset (Nat × Nat × Nat))
    (htr_sub : trSet ⊆ t2CandidateTraces.toList.toFinset)
    (hdeg : ∀ p ∈ Finset.Icc 1 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
        BTree.getD 0 t2PointOuterDegTree p)
    (hallowed : ∀ t ∈ trSet,
      (isT2TraceTI t.1 t.2.1 t.2.2 ||
        ((aMask &&& ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2))) == 0)) = true)
    (h64 : 64 ≤ t2ConstRhs aMask + ∑ t ∈ trSet, t2TraceWeight aMask t.1 t.2.1 t.2.2) :
    False := by
  unfold checkT2ExactFarkasDual at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  obtain ⟨⟨hdScale_gt, _hz31⟩, hlt_dual⟩ := hcert
  have hbt := cert_btrees_nodup_and_eq_bool
  simp only [Bool.and_eq_true, beq_iff_eq] at hbt
  have hdeg_idx_eq : t2OuterDegreesIndexed.toList =
      (List.range 31).map (fun i => (i, BTree.getD 0 t2PointOuterDegTree (i + 1))) :=
    hbt.1.1.1.2
  have hcand_ord_b := hbt.2
  have htr_ord : ∀ t ∈ trSet, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 31 := by
    intro t ht
    have h := List.all_eq_true.mp hcand_ord_b t (List.mem_toFinset.mp (htr_sub ht))
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  -- Express `zDotDeg` as a sum over `p ∈ Finset.Icc 1 31`.
  have hzDot_eq :
      BTree.sumMap (fun (i, deg) => BTree.getD 0 z i * deg) t2OuterDegreesIndexed =
        ∑ p ∈ Finset.Icc 1 31, BTree.getD 0 z (p - 1) * BTree.getD 0 t2PointOuterDegTree p := by
    rw [btree_sumMap_eq_finset_sum _ t2OuterDegreesIndexed t2OuterDegreesIndexed_nodup]
    refine Finset.sum_bij (fun x _ => x.1 + 1)
      (fun x hx => by
        rw [List.mem_toFinset, hdeg_idx_eq, List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hilt : i < 31 := List.mem_range.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        rw [List.mem_toFinset, hdeg_idx_eq, List.mem_map] at hx₁ hx₂
        obtain ⟨i₁, _, rfl⟩ := hx₁
        obtain ⟨i₂, _, rfl⟩ := hx₂
        have hi : i₁ = i₂ := by omega
        subst hi; rfl)
      (fun p hp => by
        obtain ⟨hp1, hp31⟩ := Finset.mem_Icc.mp hp
        refine ⟨(p - 1, BTree.getD 0 t2PointOuterDegTree p), ?_, by omega⟩
        rw [List.mem_toFinset, hdeg_idx_eq, List.mem_map]
        refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
        have hsub : p - 1 + 1 = p := by omega
        simp [hsub])
      (fun x hx => by
        rw [List.mem_toFinset, hdeg_idx_eq, List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        dsimp only
        rw [Nat.add_sub_cancel])
  have hdeg120 : ∑ p ∈ Finset.Icc 1 31, BTree.getD 0 t2PointOuterDegTree p = 120 := by
    have heq_list :
        ((List.range 31).map (fun i => BTree.getD 0 t2PointOuterDegTree (i + 1))).sum = 120 := by
      decide
    rw [← heq_list]
    have hmap_eq :
        (List.range 31).map (fun i => BTree.getD 0 t2PointOuterDegTree (i + 1)) =
          ((List.range 31).map (· + 1)).map (fun p => BTree.getD 0 t2PointOuterDegTree p) := by
      rw [List.map_map]; rfl
    rw [hmap_eq, list_sum_map_eq_finset_sum _ _
      (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h31⟩
      exact ⟨p - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by omega⟩
  let slackFn : (Nat × Nat × Nat) → Nat := fun (a, b, c) =>
    let tMask := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
    let allowed := isT2TraceTI a b c || ((aMask &&& tMask) == 0)
    if !allowed then 0
    else
      let w := t2TraceWeight aMask a b c
      (dScale * w + 3000) -
        (BTree.getD 0 z (a - 1) + BTree.getD 0 z (b - 1) + BTree.getD 0 z (c - 1))
  have hslack_ge : ∑ t ∈ trSet, slackFn t ≤ BTree.sumMap slackFn t2CandidateTraces := by
    rw [btree_sumMap_eq_finset_sum _ t2CandidateTraces t2CandidateTraces_nodup]
    exact Finset.sum_le_sum_of_subset htr_sub
  let y : Nat → ℤ := fun p => ((BTree.getD (0 : Nat) z (p - 1) : Nat) : ℤ) - 1000
  have hslack_int :
      (dScale : ℤ) * (∑ t ∈ trSet, (t2TraceWeight aMask t.1 t.2.1 t.2.2 : ℤ)) -
        ∑ t ∈ trSet, (y t.1 + y t.2.1 + y t.2.2) ≤
      ((∑ t ∈ trSet, slackFn t : Nat) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    refine Finset.sum_le_sum (fun t ht => ?_)
    have hall_t := hallowed t ht
    dsimp [slackFn]
    rw [hall_t]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hlin :
        (dScale : ℤ) * (t2TraceWeight aMask t.1 t.2.1 t.2.2 : ℤ) - (y t.1 + y t.2.1 + y t.2.2) =
          (((dScale * t2TraceWeight aMask t.1 t.2.1 t.2.2 + 3000 : Nat) : ℤ) -
            ((BTree.getD (0 : Nat) z (t.1 - 1) + BTree.getD (0 : Nat) z (t.2.1 - 1) + BTree.getD (0 : Nat) z (t.2.2 - 1) : Nat) : ℤ)) := by
      dsimp [y]; ring
    rw [hlin]
    exact int_sub_le_nat_sub _ _
  have hy_sum :
      ∑ t ∈ trSet, (y t.1 + y t.2.1 + y t.2.2) =
        ((BTree.sumMap (fun (i, deg) => BTree.getD 0 z i * deg) t2OuterDegreesIndexed : Nat) : ℤ) -
          120000 := by
    have h1 := sum_triple_linear_eq_point_sum 31 trSet htr_ord y (fun _ => 1)
    simp only [Nat.cast_one, mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    rw [h1, hzDot_eq, Nat.cast_sum]
    have hdeg' : ∀ p ∈ Finset.Icc 1 31,
        y p * ((trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card : ℤ) =
          ((BTree.getD (0 : Nat) z (p - 1) * BTree.getD (0 : Nat) t2PointOuterDegTree p : Nat) : ℤ) -
            1000 * ((BTree.getD (0 : Nat) t2PointOuterDegTree p : Nat) : ℤ) := by
      intro p hp
      rw [hdeg p hp]
      dsimp [y]; ring
    rw [Finset.sum_congr rfl hdeg', Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h120_int : (∑ x ∈ Finset.Icc 1 31, ((BTree.getD (0 : Nat) t2PointOuterDegTree x : Nat) : ℤ)) = 120 := by
      rw [← Nat.cast_sum, hdeg120]; rfl
    rw [h120_int]
    ring
  have hslack_ge_int : ((∑ t ∈ trSet, slackFn t : Nat) : ℤ) ≤
      ((BTree.sumMap slackFn t2CandidateTraces : Nat) : ℤ) := by
    exact_mod_cast hslack_ge
  have hlt_int :
      (dScale : ℤ) * (t2ConstRhs aMask : ℤ) +
        ((BTree.sumMap (fun (i, deg) => BTree.getD 0 z i * deg) t2OuterDegreesIndexed : Nat) : ℤ) +
        ((BTree.sumMap slackFn t2CandidateTraces : Nat) : ℤ) <
      64 * (dScale : ℤ) + 120000 := by
    exact_mod_cast hlt_dual
  have h64_scaled :
      64 * (dScale : ℤ) ≤
        (dScale : ℤ) * (t2ConstRhs aMask : ℤ) +
        (dScale : ℤ) * (∑ t ∈ trSet, (t2TraceWeight aMask t.1 t.2.1 t.2.2 : ℤ)) := by
    have h64_int : (64 : ℤ) ≤
        (t2ConstRhs aMask : ℤ) + ∑ t ∈ trSet, (t2TraceWeight aMask t.1 t.2.1 t.2.2 : ℤ) := by
      exact_mod_cast h64
    have hd0 : (0 : ℤ) ≤ (dScale : ℤ) := Nat.cast_nonneg dScale
    have hmul := mul_le_mul_of_nonneg_left h64_int hd0
    linarith
  linarith

private lemma sum_decreasing_pow2_lt_and_testBit (P : Nat → Bool) :
    ∀ (pts : List Nat),
      List.Pairwise (· > ·) pts →
      (∀ ub, (∀ pt ∈ pts, pt < ub) →
        (pts.map (fun pt => if P pt then 1 <<< pt else 0)).sum < 2 ^ ub) ∧
      (∀ q, ((pts.map (fun pt => if P pt then 1 <<< pt else 0)).sum).testBit q =
        (pts.contains q && P q))
  | [], _ => ⟨fun ub _ => by simp, fun q => by simp⟩
  | pt :: rest, hpw => by
      obtain ⟨hgt_all, hpw_rest⟩ := List.pairwise_cons.mp hpw
      obtain ⟨ih_lt, ih_tb⟩ := sum_decreasing_pow2_lt_and_testBit P rest hpw_rest
      have hrest_lt : (rest.map (fun x => if P x then 1 <<< x else 0)).sum < 2 ^ pt :=
        ih_lt pt (fun x hx => hgt_all x hx)
      have hshift_eq : (1 <<< pt) = 2 ^ pt := by rw [Nat.shiftLeft_eq, one_mul]
      refine ⟨?_, ?_⟩
      · intro ub hub
        have hpt_lt : pt < ub := hub pt List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, hshift_eq]
        have hle : (if P pt = true then 2 ^ pt else 0) ≤ 2 ^ pt := by split_ifs <;> omega
        have hpow_le : 2 ^ (pt + 1) ≤ 2 ^ ub := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ'] at hpow_le
        omega
      · intro q
        simp only [List.map_cons, List.sum_cons, hshift_eq]
        have hor_eq :
            (if P pt = true then 2 ^ pt else 0) +
              (rest.map (fun x => if P x then 1 <<< x else 0)).sum =
            (if P pt = true then 2 ^ pt else 0) |||
              (rest.map (fun x => if P x then 1 <<< x else 0)).sum := by
          split_ifs with hP
          · simpa only [mul_one] using Nat.two_pow_add_eq_or_of_lt hrest_lt 1
          · simp
        rw [hor_eq, Nat.testBit_or, ih_tb q]
        by_cases hP : P pt = true
        · simp only [hP, ↓reduceIte, Nat.testBit_two_pow]
          by_cases hqp : pt = q
          · subst hqp
            have hnot_m : pt ∉ rest := fun hm => Nat.lt_irrefl pt (hgt_all pt hm)
            simp [hP, hnot_m]
          · simp [hqp, Ne.symm hqp]
        · have hPf : P pt = false := Bool.eq_false_iff.mpr hP
          by_cases hqp : pt = q
          · subst hqp; simp [hPf]
          · simp [hPf, Ne.symm hqp]

private lemma t2EligiblePoints_reverse_gt :
    List.Pairwise (· > ·) t2EligiblePoints.reverse := by decide

private lemma verifyT2FarkasTree_sound (Aset : Finset Nat)
    (hA_sub : Aset ⊆ t2EligiblePoints.toFinset)
    (hA19 : 19 ≤ Aset.card)
    (trSet : Finset (Nat × Nat × Nat))
    (htr_sub : trSet ⊆ t2CandidateTraces.toList.toFinset)
    (hdeg : ∀ p ∈ Finset.Icc 1 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
        BTree.getD 0 t2PointOuterDegTree p)
    (hallowed_set : ∀ t ∈ trSet,
      isT2TraceTI t.1 t.2.1 t.2.2 = true ∨ (t.1 ∉ Aset ∧ t.2.1 ∉ Aset ∧ t.2.2 ∉ Aset))
    (h64_mask : ∀ aMask : Nat,
      (∀ q : Nat, aMask.testBit q = decide (q ∈ Aset)) →
      64 ≤ t2ConstRhs aMask + ∑ t ∈ trSet, t2TraceWeight aMask t.1 t.2.1 t.2.2) :
    ∀ (tree : BinaryFarkasTree) (d dropped oneMask : Nat),
      d ≤ 21 →
      dropped = ((Finset.range d).filter (fun i => t2EligiblePoints.getD i 0 ∉ Aset)).card →
      oneMask < 2 ^ d →
      (∀ i < d, oneMask.testBit i = decide (t2EligiblePoints.getD i 0 ∈ Aset)) →
      verifyT2FarkasTree d dropped oneMask tree = true →
      False
  | .prune, d, dropped, _, hd21, hdrop, _, _, h => by
      simp only [verifyT2FarkasTree, decide_eq_true_eq] at h
      have hdrop_le :
          dropped ≤ ((Finset.range 21).filter (fun i => t2EligiblePoints.getD i 0 ∉ Aset)).card := by
        rw [hdrop]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hd21))
      -- `Finset.range 21` bijects with `t2EligiblePoints.toFinset` via `i ↦ t2EligiblePoints.getD i 0`.
      have helig_len : t2EligiblePoints.length = 21 := by decide
      have hbij21 :
          ((Finset.range 21).filter (fun i => t2EligiblePoints.getD i 0 ∈ Aset)).card = Aset.card := by
        apply Finset.card_bij (fun i _ => t2EligiblePoints.getD i 0)
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁ < t2EligiblePoints.length := by
            rw [helig_len]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
          have h2 : i₂ < t2EligiblePoints.length := by
            rw [helig_len]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
          simp only [List.getD, h1, h2, List.getElem?_eq_getElem, Option.getD_some] at heq
          exact (List.Nodup.getElem_inj_iff t2EligiblePoints_nodup).mp heq
        · intro pt hpt
          have hmem : pt ∈ t2EligiblePoints := List.mem_toFinset.mp (hA_sub hpt)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
          have hi21 : i < 21 := helig_len ▸ hi
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi21, ?_⟩, ?_⟩
          · simpa [List.getD, hi] using hpt
          · simp [List.getD, hi]
      have hpart21 := Finset.card_filter_add_card_filter_not
        (s := Finset.range 21) (p := fun i => t2EligiblePoints.getD i 0 ∈ Aset)
      rw [hbij21, Finset.card_range] at hpart21
      omega
  | .dual dScale z, d, dropped, oneMask, hd21, hdrop, _, htb, h => by
      unfold verifyT2FarkasTree at h
      by_cases hgt2 : 2 < dropped
      · have helig_len : t2EligiblePoints.length = 21 := by decide
        have hdrop_le :
            dropped ≤ ((Finset.range 21).filter (fun i => t2EligiblePoints.getD i 0 ∉ Aset)).card := by
          rw [hdrop]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hd21))
        have hbij21 :
            ((Finset.range 21).filter (fun i => t2EligiblePoints.getD i 0 ∈ Aset)).card = Aset.card := by
          apply Finset.card_bij (fun i _ => t2EligiblePoints.getD i 0)
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 : i₁ < t2EligiblePoints.length := by
              rw [helig_len]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
            have h2 : i₂ < t2EligiblePoints.length := by
              rw [helig_len]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
            simp only [List.getD, h1, h2, List.getElem?_eq_getElem, Option.getD_some] at heq
            exact (List.Nodup.getElem_inj_iff t2EligiblePoints_nodup).mp heq
          · intro pt hpt
            have hmem : pt ∈ t2EligiblePoints := List.mem_toFinset.mp (hA_sub hpt)
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
            have hi21 : i < 21 := helig_len ▸ hi
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi21, ?_⟩, ?_⟩
            · simpa [List.getD, hi] using hpt
            · simp [List.getD, hi]
        have hpart21 := Finset.card_filter_add_card_filter_not
          (s := Finset.range 21) (p := fun i => t2EligiblePoints.getD i 0 ∈ Aset)
        rw [hbij21, Finset.card_range] at hpart21
        omega
      · simp only [hgt2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hd21_eq, hdual⟩ := h
        subst hd21_eq
        let aMask := BTree.sumMap (fun (idx, pt) =>
          if ((oneMask >>> idx) &&& 1) != 0 then 1 <<< pt else 0) t2EligiblePointsIndexed
        have hbt := cert_btrees_nodup_and_eq_bool
        simp only [Bool.and_eq_true, beq_iff_eq] at hbt
        have helig_idx_eq : t2EligiblePointsIndexed.toList =
            (List.range 21).map (fun i => (i, t2EligiblePoints.getD i 0)) := hbt.1.1.1.1.2
        have haMask_eq :
            aMask = (t2EligiblePoints.reverse.map (fun pt =>
              if decide (pt ∈ Aset) then 1 <<< pt else 0)).sum := by
          dsimp [aMask]
          rw [btree_sumMap_eq_list_sum, helig_idx_eq, List.map_map]
          have hlen21 : t2EligiblePoints.length = 21 := by decide
          have hlist_eq :
              (List.range 21).map ((fun (idx, pt) =>
                if ((oneMask >>> idx) &&& 1) != 0 then 1 <<< pt else 0) ∘
                fun i => (i, t2EligiblePoints.getD i 0)) =
              t2EligiblePoints.map (fun pt => if decide (pt ∈ Aset) then 1 <<< pt else 0) := by
            apply List.ext_getElem
            · simp [hlen21]
            · intro i hi1 hi2
              simp only [List.length_map, List.length_range] at hi1
              have hi_el : i < t2EligiblePoints.length := by simpa using hi2
              simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
              have htb_i := htb i hi1
              have hbit_eq : (((oneMask >>> i) &&& 1) != 0) = oneMask.testBit i := by
                simp only [Nat.testBit, Nat.and_comm 1]
              have hgd : t2EligiblePoints.getD i 0 = t2EligiblePoints[i]'hi_el := by
                simp [List.getD, List.getElem?_eq_getElem hi_el]
              rw [hbit_eq, htb_i, hgd]
          rw [hlist_eq, List.map_reverse, List.sum_reverse]
        have haMask_tb : ∀ q : Nat, aMask.testBit q = decide (q ∈ Aset) := by
          intro q
          rw [haMask_eq,
            (sum_decreasing_pow2_lt_and_testBit (fun pt => decide (pt ∈ Aset))
              t2EligiblePoints.reverse t2EligiblePoints_reverse_gt).2 q]
          rw [List.contains_reverse]
          by_cases hqA : q ∈ Aset
          · have hqM : q ∈ t2EligiblePoints := List.mem_toFinset.mp (hA_sub hqA)
            simp [hqA, hqM]
          · simp [hqA]
        have hallowed : ∀ t ∈ trSet,
            (isT2TraceTI t.1 t.2.1 t.2.2 ||
              ((aMask &&& ((1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2))) == 0)) = true := by
          intro t ht
          rcases hallowed_set t ht with hti | ⟨hna, hnb, hnc⟩
          · simp [hti]
          · rw [Bool.or_eq_true]
            right
            rw [beq_iff_eq]
            apply Nat.eq_of_testBit_eq
            intro q
            simp only [Nat.testBit_and, Nat.zero_testBit, haMask_tb q, Nat.testBit_or,
              Nat.testBit_shiftLeft]
            have h1_tb : ∀ s : Nat, (1 : Nat).testBit s = decide (s = 0) := by
              intro s
              rcases s with _ | s
              · rfl
              · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
                exact Nat.testBit_lt_two_pow (Nat.one_lt_pow (Nat.succ_ne_zero s) (by decide))
            simp only [h1_tb]
            by_cases hq1 : q = t.1
            · subst hq1; simp [hna]
            · by_cases hq2 : q = t.2.1
              · subst hq2; simp [hnb]
              · by_cases hq3 : q = t.2.2
                · subst hq3; simp [hnc]
                · cases decide (q ∈ Aset)
                  · simp
                  · simp; omega
        exact checkT2ExactFarkasDual_refutes aMask dScale z hdual trSet htr_sub hdeg
          hallowed (h64_mask aMask haMask_tb)
  | .branch cDrop cKeep, d, dropped, oneMask, _, hdrop, hmask_lt, htb, h => by
      unfold verifyT2FarkasTree at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd_lt, hcDrop⟩, hcKeep⟩ := h
      have hnot_r : d ∉ Finset.range d := Finset.notMem_range_self
      by_cases hd_in : t2EligiblePoints.getD d 0 ∈ Aset
      · refine verifyT2FarkasTree_sound Aset hA_sub hA19 trSet htr_sub hdeg hallowed_set h64_mask
          cKeep (d + 1) dropped (oneMask ||| (1 <<< d)) (by omega) ?_ ?_ ?_ hcKeep
        · rw [Finset.range_add_one, Finset.filter_insert]
          simp only [hd_in, not_true_eq_false, ↓reduceIte, hdrop]
        · apply Nat.or_lt_two_pow
          · exact lt_trans hmask_lt (Nat.pow_lt_pow_right (by decide) (by omega))
          · rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by decide) (by omega)
        · intro i hi
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          rcases (by omega : i < d ∨ i = d) with hilt | hi_eq
          · have hnot : ¬ (i ≥ d) := by omega
            simp [hnot, htb i hilt]
          · rw [hi_eq, Nat.testBit_lt_two_pow hmask_lt, decide_eq_true hd_in]
            simp only [le_refl, Nat.sub_self, Bool.false_or]
            decide
      · refine verifyT2FarkasTree_sound Aset hA_sub hA19 trSet htr_sub hdeg hallowed_set h64_mask
          cDrop (d + 1) (dropped + 1) oneMask (by omega) ?_ ?_ ?_ hcDrop
        · rw [Finset.range_add_one, Finset.filter_insert]
          simp only [hd_in, not_false_eq_true, ↓reduceIte]
          have hnot_f : d ∉ (Finset.range d).filter (fun i => t2EligiblePoints.getD i 0 ∉ Aset) :=
            fun hm => hnot_r (Finset.mem_filter.mp hm).1
          rw [Finset.card_insert_of_notMem hnot_f, hdrop]
        · exact lt_trans hmask_lt (Nat.pow_lt_pow_right (by decide) (by omega))
        · intro i hi
          rcases (by omega : i < d ∨ i = d) with hilt | hi_eq
          · exact htb i hilt
          · rw [hi_eq, Nat.testBit_lt_two_pow hmask_lt, decide_eq_false hd_in]

/-- **Soundness of `patternT2FarkasTree19`**: no subset `Aset ⊆ t2EligiblePoints` of size
`19 ≤ Aset.card` and outer trace set `trSet ⊆ t2CandidateTraces` can satisfy the Pattern-`t_2`
degree, isotropy, and shadow-defect (`64 ≤ ...`) constraints. -/
theorem no_patternT2_subset_ge_19
    (Aset : Finset Nat)
    (hA_sub : Aset ⊆ t2EligiblePoints.toFinset)
    (hA19 : 19 ≤ Aset.card)
    (trSet : Finset (Nat × Nat × Nat))
    (htr_sub : trSet ⊆ t2CandidateTraces.toList.toFinset)
    (hdeg : ∀ p ∈ Finset.Icc 1 31,
      (trSet.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card =
        BTree.getD 0 t2PointOuterDegTree p)
    (hallowed_set : ∀ t ∈ trSet,
      isT2TraceTI t.1 t.2.1 t.2.2 = true ∨ (t.1 ∉ Aset ∧ t.2.1 ∉ Aset ∧ t.2.2 ∉ Aset))
    (h64_mask : ∀ aMask : Nat,
      (∀ q : Nat, aMask.testBit q = decide (q ∈ Aset)) →
      64 ≤ t2ConstRhs aMask + ∑ t ∈ trSet, t2TraceWeight aMask t.1 t.2.1 t.2.2) :
    False :=
  verifyT2FarkasTree_sound Aset hA_sub hA19 trSet htr_sub hdeg hallowed_set h64_mask
    patternT2FarkasTree19 0 0 0 (by decide) (by simp) (by decide) (by simp)
    patternT2FarkasTree19_valid

/-! ## Section 2: Rank-`4` Degenerate Polarity on a Non-Spanning Focal Subspace -/

/-- **Lemma 6.1 (Degenerate Symplectic Polarity on `F = span(𝒜'_H)`)**:
whenever `focalPoints 𝒦` does not span `H` and `(nonFocalPoints 𝒦).card ≤ 44`
(equivalently `19 ≤ (focalPoints 𝒦).card`), `F := Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H)`
has `finrank F = 5` and carries an alternating form `ωF : AltForm F` of rank `4`
(`finrank ωF.radical = 1`, `ωF.radical = span {r}` with `r ≠ 0`) such that
`ωF.orth ⟨q, hqF⟩ = (betaFlatOfFocus 𝒦 hq).comap F.subtype` for every `q ∈ focalPoints 𝒦`. -/
theorem exists_rank4_polarity_on_focal_span {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hns : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) ≠ ⊤)
    (hle44 : (nonFocalPoints 𝒦).card ≤ 44) :
    let F := Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H)
    Module.finrank (ZMod 2) F = 5 ∧
    ∃ (ωF : AltForm F) (r : F),
      r ≠ 0 ∧
      ωF.radical = Submodule.span (ZMod 2) ({r} : Set F) ∧
      ∀ q (hq : q ∈ focalPoints 𝒦),
        ωF.orth ⟨q, Submodule.subset_span hq⟩ =
          (betaFlatOfFocus 𝒦 hq).comap F.subtype := by
  let F := Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H)
  have hsum63 := card_nonFocalPoints_add_card_focalPoints 𝒦
  have hfoc19 : 19 ≤ (focalPoints 𝒦).card := by omega
  have hF_lt6 : Module.finrank (ZMod 2) F < 6 := by
    have hlt_top : F < ⊤ := lt_top_iff_ne_top.mpr hns
    have hlt := Submodule.finrank_lt_finrank_of_lt hlt_top
    rwa [finrank_top, 𝒦.dim_eq_6] at hlt
  have hF_ge5 : 5 ≤ Module.finrank (ZMod 2) F := by
    have hsub : focalPoints 𝒦 ⊆ (Finset.univ.erase (0 : H)).filter (· ∈ F) := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(betaFlatOfFocus_spec 𝒦 hq).2.1, Finset.mem_univ q⟩,
          Submodule.subset_span hq⟩
    have hle := (Finset.card_le_card hsub).trans (card_submodule_nonzero F).le
    by_contra hlt5
    push Not at hlt5
    have hp : 2 ^ Module.finrank (ZMod 2) F ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hF5 : Module.finrank (ZMod 2) F = 5 := by omega
  refine ⟨hF5, ?_⟩
  let SF : Set F := {x : F | (x : H) ∈ focalPoints 𝒦}
  have hspan_SF : Submodule.span (ZMod 2) SF = ⊤ := by
    apply Submodule.map_injective_of_injective F.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have himg : F.subtype '' SF = (focalPoints 𝒦 : Set H) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, Submodule.subset_span hy⟩, hy, rfl⟩
    rw [himg]
  have hcomap_codim : ∀ (q : H) (hq : q ∈ focalPoints 𝒦),
      betaFlatOfFocus 𝒦 hq ≠ F →
      Module.finrank (ZMod 2) ((betaFlatOfFocus 𝒦 hq).comap F.subtype) + 1 =
        Module.finrank (ZMod 2) F := by
    intro q hq hne
    let G := betaFlatOfFocus 𝒦 hq
    have hG5 : Module.finrank (ZMod 2) G = 5 := (betaFlatOfFocus_spec 𝒦 hq).1
    have hnot_le : ¬ G ≤ F := fun hle => hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hG5, hF5]))
    have hsup : G ⊔ F = ⊤ := sup_eq_top_of_not_le_of_finrank_codim_one 𝒦.dim_eq_6 hF5 hnot_le
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq G F
    rw [hsup, finrank_top, 𝒦.dim_eq_6, hG5, hF5] at hgrass
    have hinf4 : Module.finrank (ZMod 2) (G ⊓ F : Submodule (ZMod 2) H) = 4 := by omega
    have hmap : (G.comap F.subtype).map F.subtype = G ⊓ F := by
      ext z
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨w, hwG, hwz⟩ => ⟨hwz ▸ hwG, hwz ▸ w.2⟩,
        fun ⟨hzG, hzF⟩ => ⟨⟨z, hzF⟩, hzG, rfl⟩⟩
    have hcom4 : Module.finrank (ZMod 2) (G.comap F.subtype) = 4 := by
      rw [← F.finrank_map_subtype_eq (G.comap F.subtype), hmap, hinf4]
    rw [hcom4, hF5]
  let aF : ∀ x ∈ SF, (F →ₗ[ZMod 2] ZMod 2) := fun x hx =>
    if hGF : betaFlatOfFocus 𝒦 hx = F then 0
    else linearFormOfHyperplane (hcomap_codim x.1 hx hGF)
  have haF_ker : ∀ (x : F) (hx : x ∈ SF),
      LinearMap.ker (aF x hx) = (betaFlatOfFocus 𝒦 hx).comap F.subtype := by
    intro x hx
    dsimp [aF]
    split_ifs with hGF
    · rw [hGF]
      ext y
      simp
    · exact linearFormOfHyperplane_ker (hcomap_codim x.1 hx hGF)
  have hdiag : ∀ x (hx : x ∈ SF), aF x hx x = 0 := by
    intro x hx
    rw [← LinearMap.mem_ker, haF_ker x hx, Submodule.mem_comap]
    exact (betaFlatOfFocus_spec 𝒦 hx).2.2.1
  have hsym : ∀ x (hx : x ∈ SF) y (hy : y ∈ SF), aF x hx y = aF y hy x := by
    intro x hx y hy
    rw [zmod2_eq_iff_zero_iff, ← LinearMap.mem_ker, ← LinearMap.mem_ker,
      haF_ker x hx, haF_ker y hy, Submodule.mem_comap, Submodule.mem_comap]
    change (y : H) ∈ betaFlatOfFocus 𝒦 hx ↔ (x : H) ∈ betaFlatOfFocus 𝒦 hy
    have hx0 : (x : H) ≠ 0 := (betaFlatOfFocus_spec 𝒦 hx).2.1
    have hy0 : (y : H) ≠ 0 := (betaFlatOfFocus_spec 𝒦 hy).2.1
    rw [mem_betaFlatOfFocus_iff 𝒦 hx hy0, mem_betaFlatOfFocus_iff 𝒦 hy hx0]
    constructor
    · rintro (heq | ⟨B, hBk, hxB, hyB⟩)
      · exact Or.inl heq.symm
      · exact Or.inr ⟨B, hBk, hyB, hxB⟩
    · rintro (heq | ⟨B, hBk, hyB, hxB⟩)
      · exact Or.inl heq.symm
      · exact Or.inr ⟨B, hBk, hxB, hyB⟩
  obtain ⟨ωF, hωF⟩ := exists_altForm_of_spanning_symmetric_forms SF hspan_SF aF hdiag hsym
  have horth : ∀ q (hq : q ∈ focalPoints 𝒦),
      ωF.orth ⟨q, Submodule.subset_span hq⟩ = (betaFlatOfFocus 𝒦 hq).comap F.subtype := by
    intro q hq
    dsimp [AltForm.orth]
    rw [hωF ⟨q, Submodule.subset_span hq⟩ hq]
    exact haF_ker ⟨q, Submodule.subset_span hq⟩ hq
  have hev := even_finrank_sub_radical ωF
  rw [hF5] at hev
  have hrad_le5 : Module.finrank (ZMod 2) ωF.radical ≤ 5 := by
    rw [← hF5]; exact Submodule.finrank_le ωF.radical
  let RH : Submodule (ZMod 2) H := ωF.radical.map F.subtype
  have hRH_dim : Module.finrank (ZMod 2) RH = Module.finrank (ZMod 2) ωF.radical :=
    F.finrank_map_subtype_eq ωF.radical
  have hRH_le_G : ∀ q (hq : q ∈ focalPoints 𝒦), RH ≤ betaFlatOfFocus 𝒦 hq := by
    intro q hq z hz
    obtain ⟨w, hw_rad, rfl⟩ := Submodule.mem_map.mp hz
    have hw_orth : w ∈ ωF.orth ⟨q, Submodule.subset_span hq⟩ := by
      rw [AltForm.orth, LinearMap.mem_ker, ωF.symm]
      exact (ωF.mem_radical_iff.mp hw_rad) _
    rw [horth q hq, Submodule.mem_comap] at hw_orth
    exact hw_orth
  have hfoc_le_hyp : (focalPoints 𝒦).card ≤ 2 ^ (6 - Module.finrank (ZMod 2) ωF.radical) - 1 := by
    calc (focalPoints 𝒦).card
        ≤ (Finset.univ.filter (fun G : Submodule (ZMod 2) H =>
            Module.finrank (ZMod 2) G = 5 ∧ RH ≤ G)).card := by
          apply Finset.card_le_card_of_injOn (fun q =>
            if hq : q ∈ focalPoints 𝒦 then betaFlatOfFocus 𝒦 hq else ⊥)
          · intro q hq
            rw [Finset.mem_coe] at hq
            simp only [hq, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (betaFlatOfFocus_spec 𝒦 hq).1, hRH_le_G q hq⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            rw [Finset.mem_coe] at hq₁ hq₂
            simp only [hq₁, hq₂, ↓reduceDIte] at heq
            have hs₁ := betaFlatOfFocus_spec 𝒦 hq₁
            have hs₂ := betaFlatOfFocus_spec 𝒦 hq₂
            rw [heq] at hs₁
            exact betaFlat_focus_unique 𝒦 hs₁ hs₂
      _ ≤ 2 ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) RH) - 1 :=
          card_hyperplanes_containing_le 𝒦.dim_eq_6 RH
      _ = 2 ^ (6 - Module.finrank (ZMod 2) ωF.radical) - 1 := by rw [𝒦.dim_eq_6, hRH_dim]
  have hrad_dim1 : Module.finrank (ZMod 2) ωF.radical = 1 := by
    obtain ⟨m, hm⟩ := hev
    have hpow_pos : 1 ≤ 2 ^ (6 - Module.finrank (ZMod 2) ωF.radical) :=
      Nat.one_le_pow _ 2 (by decide)
    have hge20 : 20 ≤ 2 ^ (6 - Module.finrank (ZMod 2) ωF.radical) := by omega
    have hgt4 : 4 < 6 - Module.finrank (ZMod 2) ωF.radical := by
      by_contra hle4
      push Not at hle4
      have hp : 2 ^ (6 - Module.finrank (ZMod 2) ωF.radical) ≤ 2 ^ 4 :=
        Nat.pow_le_pow_right (by decide) hle4
      omega
    omega
  have hrad_nt : Nontrivial ωF.radical :=
    Module.nontrivial_of_finrank_pos (R := ZMod 2) (M := ωF.radical) (by omega)
  obtain ⟨⟨r, hr_mem⟩, hr_sub_ne⟩ := exists_ne (0 : ωF.radical)
  have hr0 : r ≠ 0 := fun h => hr_sub_ne (Subtype.ext h)
  have hrad_eq : ωF.radical = Submodule.span (ZMod 2) ({r} : Set F) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem r ωF.radical).mpr hr_mem
    · rw [finrank_span_singleton hr0, hrad_dim1]
  exact ⟨ωF, r, hr0, hrad_eq, horth⟩

/-! ### Subsection 2b: Bit-Coordinate Automorphisms and Finite `PG(4, 2)` / `PG(3, 2)` Certificates -/

def liftSp4To32 (g4 : List Nat) : List Nat :=
  (List.range 32).map (fun x => ((g4.getD (x >>> 1) 0) <<< 1) ||| (x &&& 1))

def validBit32Aut (g : List Nat) : Bool :=
  g.length == 32 &&
  g.getD 0 0 == 0 &&
  g.getD 1 0 == 1 &&
  (List.range 31).all (fun i =>
    let gx := g.getD (i + 1) 0
    decide (1 ≤ gx) && decide (gx ≤ 31)) &&
  let b0 := g.getD 1 0
  let b1 := g.getD 2 0
  let b2 := g.getD 4 0
  let b3 := g.getD 8 0
  let b4 := g.getD 16 0
  (List.range 32).all (fun x =>
    decide (g.getD x 0 < 32) &&
    let lin :=
      (if (x &&& 1) != 0 then b0 else 0) ^^^
      (if (x &&& 2) != 0 then b1 else 0) ^^^
      (if (x &&& 4) != 0 then b2 else 0) ^^^
      (if (x &&& 8) != 0 then b3 else 0) ^^^
      (if (x &&& 16) != 0 then b4 else 0)
    g.getD x 0 == lin &&
    (List.range 32).all (fun y =>
      sympBit5 (g.getD x 0) (g.getD y 0) == sympBit5 x y))

lemma liftSp4To32_valid_and_quotient_bool :
    (fourDisjointTIWitnessPerms.all (fun g4 =>
      let g := liftSp4To32 g4
      validBit32Aut g &&
      (List.range 32).all (fun x =>
        (g.getD x 0) >>> 1 == g4.getD (x >>> 1) 0 &&
        ((g.getD x 0) &&& 1) == (x &&& 1)))) = true := by decide

lemma t2B5WitnessPerms_bit32_valid :
    t2B5WitnessPerms.all validBit32Aut = true := by decide

def linMapOfBit32 (g : List Nat) : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun v :=
    v 0 • bit5ToVec (g.getD 1 0) +
    v 1 • bit5ToVec (g.getD 2 0) +
    v 2 • bit5ToVec (g.getD 4 0) +
    v 3 • bit5ToVec (g.getD 8 0) +
    v 4 • bit5ToVec (g.getD 16 0)
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

lemma vecToBit5_lt32 (v : Fin 5 → ZMod 2) : vecToBit5 v < 32 := by
  have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
  have h1 : (v 1).val < 2 := ZMod.val_lt (v 1)
  have h2 : (v 2).val < 2 := ZMod.val_lt (v 2)
  have h3 : (v 3).val < 2 := ZMod.val_lt (v 3)
  have h4 : (v 4).val < 2 := ZMod.val_lt (v 4)
  dsimp [vecToBit5]
  omega

lemma vecToBit5_inj (u v : Fin 5 → ZMod 2) (h : vecToBit5 u = vecToBit5 v) : u = v := by
  have hu := vecToBit5_roundtrip.1 u
  have hv := vecToBit5_roundtrip.1 v
  rw [h] at hu
  exact hu.symm.trans hv

lemma vecToBit5_single_zero : vecToBit5 (Pi.single 0 (1 : ZMod 2)) = 1 := by decide

private lemma vecToBit5_smul_bit5ToVec (c : ZMod 2) (b : Nat) (hb : b < 32) :
    vecToBit5 (c • bit5ToVec b) = if c = 1 then b else 0 := by
  rcases zmod2_smul_cases c with rfl | rfl
  · simp [vecToBit5_roundtrip.2.2.2]
  · simpa using vecToBit5_roundtrip.2.1 ⟨b, hb⟩

private lemma vecToBit5_bit_iff_fin32 :
    ∀ k : Fin 32,
      (((k.val &&& 1) != 0) = decide (bit5ToVec k.val 0 = 1)) ∧
      (((k.val &&& 2) != 0) = decide (bit5ToVec k.val 1 = 1)) ∧
      (((k.val &&& 4) != 0) = decide (bit5ToVec k.val 2 = 1)) ∧
      (((k.val &&& 8) != 0) = decide (bit5ToVec k.val 3 = 1)) ∧
      (((k.val &&& 16) != 0) = decide (bit5ToVec k.val 4 = 1)) := by decide

private lemma vecToBit5_bit_iff (v : Fin 5 → ZMod 2) :
    (((vecToBit5 v &&& 1) != 0) = decide (v 0 = 1)) ∧
    (((vecToBit5 v &&& 2) != 0) = decide (v 1 = 1)) ∧
    (((vecToBit5 v &&& 4) != 0) = decide (v 2 = 1)) ∧
    (((vecToBit5 v &&& 8) != 0) = decide (v 3 = 1)) ∧
    (((vecToBit5 v &&& 16) != 0) = decide (v 4 = 1)) := by
  have hk := vecToBit5_bit_iff_fin32 ⟨vecToBit5 v, vecToBit5_lt32 v⟩
  dsimp only at hk
  rw [vecToBit5_roundtrip.1 v] at hk
  exact hk

private lemma linMapOfBit32_vecToBit5 {g : List Nat} (hg : validBit32Aut g = true)
    (v : Fin 5 → ZMod 2) :
    vecToBit5 (linMapOfBit32 g v) = g.getD (vecToBit5 v) 0 := by
  unfold validBit32Aut at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  have hall32 := hg.2
  have hlt_b : ∀ k : Nat, k < 32 → g.getD k 0 < 32 := by
    intro k hk
    have hk_row := List.all_eq_true.mp hall32 k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_row
    exact hk_row.1
  have hv_lt : vecToBit5 v < 32 := vecToBit5_lt32 v
  have hv_lin : g.getD (vecToBit5 v) 0 =
      (if (vecToBit5 v &&& 1) != 0 then g.getD 1 0 else 0) ^^^
      (if (vecToBit5 v &&& 2) != 0 then g.getD 2 0 else 0) ^^^
      (if (vecToBit5 v &&& 4) != 0 then g.getD 4 0 else 0) ^^^
      (if (vecToBit5 v &&& 8) != 0 then g.getD 8 0 else 0) ^^^
      (if (vecToBit5 v &&& 16) != 0 then g.getD 16 0 else 0) := by
    have hv_row := List.all_eq_true.mp hall32 (vecToBit5 v) (List.mem_range.mpr hv_lt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hv_row
    exact hv_row.2.1
  change vecToBit5 (v 0 • bit5ToVec (g.getD 1 0) + v 1 • bit5ToVec (g.getD 2 0) +
    v 2 • bit5ToVec (g.getD 4 0) + v 3 • bit5ToVec (g.getD 8 0) +
    v 4 • bit5ToVec (g.getD 16 0)) = g.getD (vecToBit5 v) 0
  rw [vecToBit5_roundtrip.2.2.1, vecToBit5_roundtrip.2.2.1,
    vecToBit5_roundtrip.2.2.1, vecToBit5_roundtrip.2.2.1,
    vecToBit5_smul_bit5ToVec (v 0) _ (hlt_b 1 (by decide)),
    vecToBit5_smul_bit5ToVec (v 1) _ (hlt_b 2 (by decide)),
    vecToBit5_smul_bit5ToVec (v 2) _ (hlt_b 4 (by decide)),
    vecToBit5_smul_bit5ToVec (v 3) _ (hlt_b 8 (by decide)),
    vecToBit5_smul_bit5ToVec (v 4) _ (hlt_b 16 (by decide)), hv_lin]
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := vecToBit5_bit_iff v
  rw [hb0, hb1, hb2, hb3, hb4]
  simp

lemma linMapOfBit32_injective {g : List Nat} (hg : validBit32Aut g = true) :
    Function.Injective (linMapOfBit32 g) := by
  intro u v huv
  have hsub : linMapOfBit32 g (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hbit0 : g.getD (vecToBit5 (u - v)) 0 = 0 := by
    rw [← linMapOfBit32_vecToBit5 hg (u - v), hsub, vecToBit5_roundtrip.2.2.2]
  have hw0 : vecToBit5 (u - v) = 0 := by
    by_contra hne
    have hlt : vecToBit5 (u - v) < 32 := vecToBit5_lt32 (u - v)
    unfold validBit32Aut at hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    have hge1 := List.all_eq_true.mp hg.1.2 (vecToBit5 (u - v) - 1)
      (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hge1
    have hidx : vecToBit5 (u - v) - 1 + 1 = vecToBit5 (u - v) := by omega
    rw [hidx, hbit0] at hge1
    omega
  have huv0 : u - v = 0 :=
    vecToBit5_inj (u - v) 0 (hw0.trans vecToBit5_roundtrip.2.2.2.symm)
  exact sub_eq_zero.mp huv0

noncomputable def equivOfBit32 {g : List Nat} (hg : validBit32Aut g = true) :
    (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
  LinearEquiv.ofBijective (linMapOfBit32 g)
    ((Fintype.bijective_iff_injective_and_card (linMapOfBit32 g)).mpr
      ⟨linMapOfBit32_injective hg, rfl⟩)

lemma equivOfBit32_spec {g : List Nat} (hg : validBit32Aut g = true) :
    (∀ v : Fin 5 → ZMod 2, vecToBit5 (equivOfBit32 hg v) = g.getD (vecToBit5 v) 0) ∧
    equivOfBit32 hg (Pi.single 0 1) = Pi.single 0 1 ∧
    (∀ u v : Fin 5 → ZMod 2,
      sympBit5 (vecToBit5 (equivOfBit32 hg u)) (vecToBit5 (equivOfBit32 hg v)) =
        sympBit5 (vecToBit5 u) (vecToBit5 v)) := by
  have hvb : ∀ v : Fin 5 → ZMod 2, vecToBit5 (equivOfBit32 hg v) = g.getD (vecToBit5 v) 0 :=
    linMapOfBit32_vecToBit5 hg
  unfold validBit32Aut at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  refine ⟨hvb, ?_, ?_⟩
  · apply vecToBit5_inj
    rw [hvb, vecToBit5_single_zero, hg.1.1.2]
  · intro u v
    rw [hvb u, hvb v]
    have hx := List.all_eq_true.mp hg.2 (vecToBit5 u) (List.mem_range.mpr (vecToBit5_lt32 u))
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    have hy := List.all_eq_true.mp hx.2.2 (vecToBit5 v) (List.mem_range.mpr (vecToBit5_lt32 v))
    exact beq_iff_eq.mp hy

def tripleBitMask (t : Nat × Nat × Nat) : Nat :=
  (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)

def allLinesPG42 : List (Nat × Nat × Nat) :=
  (List.range 31).flatMap (fun i =>
    (List.range 31).filterMap (fun j =>
      let a := i + 1
      let b := j + 1
      let c := a ^^^ b
      if decide (a < b) && decide (b < c) then some (a, b, c) else none))

def projTriple (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  sortedTriple (t.1 >>> 1) (t.2.1 >>> 1) (t.2.2 >>> 1)

def liftPlaneOfLine32 (t : Nat × Nat × Nat) : List Nat :=
  [1, 2 * t.1, (2 * t.1) ^^^ 1, 2 * t.2.1, (2 * t.2.1) ^^^ 1, 2 * t.2.2, (2 * t.2.2) ^^^ 1]

def canonicalM4InnerPlanes : List (List Nat) :=
  canonicalT2InnerFirstFour ++ [canonicalT2B5]

def canonicalM5InnerPlanes : List (List Nat) :=
  canonicalW2Spread.map liftPlaneOfLine32

def isCanonicalPlaneBasis (p0 p1 p2 : Nat) : Bool :=
  decide (1 ≤ p0) && decide (p0 < p1) && decide (p1 < p2) && decide (p2 ≤ 31) &&
  (p2 != (p0 ^^^ p1)) &&
  decide (p0 < (p0 ^^^ p1)) && decide (p0 < (p0 ^^^ p2)) &&
  decide (p0 < (p1 ^^^ p2)) && decide (p0 < (p0 ^^^ p1 ^^^ p2)) &&
  decide (p1 < (p0 ^^^ p1)) && decide (p1 < (p0 ^^^ p2)) &&
  decide (p1 < (p1 ^^^ p2)) && decide (p1 < (p0 ^^^ p1 ^^^ p2)) &&
  decide (p2 < (p0 ^^^ p2)) && decide (p2 < (p1 ^^^ p2)) &&
  decide (p2 < (p0 ^^^ p1 ^^^ p2))

lemma canonicalPlaneBasis_in_allPlanesPG42_bool :
    (let planeMasks := allPlanesPG42.map (fun pl =>
       (pl.foldl (fun m x => m ||| (1 <<< x)) 0, pl))
     (List.range 31).all (fun i0 =>
      let p0 := i0 + 1
      (List.range 31).all (fun i1 =>
        let p1 := i1 + 1
        if p1 ≤ p0 then true
        else
          (List.range 31).all (fun i2 =>
            let p2 := i2 + 1
            if p2 ≤ p1 then true
            else if isCanonicalPlaneBasis p0 p1 p2 then
              let pts := [p0, p1, p2, p0 ^^^ p1, p0 ^^^ p2, p1 ^^^ p2, p0 ^^^ p1 ^^^ p2]
              let pm := pts.foldl (fun m x => m ||| (1 <<< x)) 0
              decide pts.Nodup &&
              planeMasks.any (fun (m, pl) =>
                m == pm && pts.all (pl.contains ·) && pl.all (pts.contains ·))
            else true)))) = true := by decide

lemma allPlanesPG42_props_bool :
    (allPlanesPG42.all (fun pl =>
      pl.length == 7 &&
      decide pl.Nodup &&
      pl.all (fun x => decide (1 ≤ x) && decide (x ≤ 31)) &&
      if pl.contains 1 then
        let t := (pl.getD 1 0 >>> 1, pl.getD 3 0 >>> 1, pl.getD 5 0 >>> 1)
        allLinesPG32.contains t &&
        pl == liftPlaneOfLine32 t &&
        if sympBit4 t.1 t.2.1 == 0 then
          allTILinesW2.contains t &&
          pl.all (fun q => pl.all (fun x => sympBit5 q x == 0))
        else
          nonTILinesPG32.contains t &&
          ((pl.erase 1).filter (fun q => pl.all (fun x => sympBit5 q x == 0))).isEmpty
      else
        decide (((pl.filter (fun q => pl.all (fun x => sympBit5 q x == 0))).length) ≤ 1))) = true := by
  decide

lemma pg32MixedSpreadsObstruction :
    checkAllSpreadsOf allLinesPG32
      (fun sp =>
        let nti := sp.filter (fun (a, b, _) => sympBit4 a b == 1)
        let ti := sp.filter (fun (a, b, _) => sympBit4 a b == 0)
        nti.length == 0 ||
        decide (4 ≤ nti.length) ||
        (nti.length == 2 && ti.length == 3 &&
          let ntiPts := nti.flatMap (fun (a, b, c) => [a, b, c])
          let tiPts := ti.flatMap (fun (a, b, c) => [a, b, c])
          ntiPts.any (fun u =>
            let vs := tiPts.filter (fun v => sympBit4 u v == 0 && !tiPts.contains (u ^^^ v))
            decide (3 ≤ vs.length))))
      6 0 [] = true := by decide

lemma fifth_disjoint_spread_line_bool :
    (allLinesPG32.all (fun t =>
      if (canonicalW2Spread.take 4).all (fun s =>
          (tripleBitMask t &&& tripleBitMask s) == 0) then
        t == (7, 9, 14)
      else true)) = true := by decide

lemma canonicalM4_M5_planes_props_bool :
    (canonicalM4InnerPlanes.length == 5 &&
     decide canonicalM4InnerPlanes.Nodup &&
     canonicalM4InnerPlanes.all (allPlanesPG42.contains ·) &&
     canonicalM5InnerPlanes.length == 5 &&
     decide canonicalM5InnerPlanes.Nodup &&
     canonicalM5InnerPlanes.all (allPlanesPG42.contains ·) &&
     ((canonicalW2Spread.take 4).map liftPlaneOfLine32 == canonicalT2InnerFirstFour) &&
     (List.range 31).all (fun i =>
       let p := i + 1
       (5 - (canonicalM4InnerPlanes.filter (·.contains p)).length ==
         BTree.getD 0 t2PointOuterDegTree p) &&
       (5 - (canonicalM5InnerPlanes.filter (·.contains p)).length ==
         (if p == 1 then 0 else 4)) &&
       (if p != 1 && canonicalM4InnerPlanes.any (·.contains p) &&
           canonicalM4InnerPlanes.all (fun pl =>
             if pl.contains p then pl.all (fun x => sympBit5 p x == 0) else true) then
         t2EligiblePoints.contains p
       else true)) &&
     allLinesPG42.all (fun t =>
       (canonicalM4InnerPlanes.all (fun pl =>
         decide (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length ≤ 1)) ==
         t2CandidateTraces.toList.contains t) &&
       (canonicalM5InnerPlanes.all (fun pl =>
         decide (([t.1, t.2.1, t.2.2].filter (pl.contains ·)).length ≤ 1)) ==
         (t.1 != 1 && t.2.1 != 1 && t.2.2 != 1 &&
           !canonicalW2Spread.contains (projTriple t))))) = true := by decide

private def checkStrictIncKey {α : Type} (key : α → Nat) : Nat → List α → Bool
  | _, [] => true
  | prev, x :: xs =>
      let kx := key x
      decide (prev < kx) && checkStrictIncKey key kx xs

private lemma nodup_of_checkStrictIncKey {α : Type} (key : α → Nat) :
    ∀ (l : List α) (prev : Nat),
      checkStrictIncKey key prev l = true →
      (∀ x ∈ l, prev < key x) ∧ l.Nodup
  | [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
  | x :: xs, prev, h => by
      dsimp [checkStrictIncKey] at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hpx, hrest⟩ := h
      obtain ⟨hgt, hnd⟩ := nodup_of_checkStrictIncKey key xs (key x) hrest
      refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl _ (hgt x hmem), hnd⟩⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hpx
      · exact lt_trans hpx (hgt y hmem)

def checkOneLinePG42Prop (t : Nat × Nat × Nat) : Bool :=
  decide (1 ≤ t.1) && decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) &&
  decide (t.2.2 ≤ 31) && (t.2.2 == (t.1 ^^^ t.2.1)) &&
  (if !isT2TraceTI t.1 t.2.1 t.2.2 then
    t.1 != 1 && t.2.1 != 1 && t.2.2 != 1 &&
    sympBit5 t.1 t.2.1 == 1 && sympBit5 t.1 t.2.2 == 1 && sympBit5 t.2.1 t.2.2 == 1 &&
    !isT2TraceLambda10 t.1 t.2.1 t.2.2 && !isT2TraceL5 t.1 t.2.1 t.2.2 &&
    nonTILinesPG32.contains (projTriple t)
  else if t.1 == 1 || t.2.1 == 1 || t.2.2 == 1 then
    t.1 == 1 && (t.2.2 == (t.2.1 ^^^ 1)) && (t.2.1 == 2 * (t.2.1 >>> 1)) &&
    decide (1 ≤ (t.2.1 >>> 1)) && decide ((t.2.1 >>> 1) ≤ 15) &&
    !isT2TraceLambda10 t.1 t.2.1 t.2.2 && !isT2TraceL5 t.1 t.2.1 t.2.2
  else
    allTILinesW2.contains (projTriple t) &&
    (isT2TraceLambda10 t.1 t.2.1 t.2.2 == outsideSpreadTILines.contains (projTriple t)) &&
    (isT2TraceL5 t.1 t.2.1 t.2.2 == canonicalW2Spread.contains (projTriple t)) &&
    (isT2TraceLambda10 t.1 t.2.1 t.2.2 || canonicalW2Spread.contains (projTriple t)))

lemma allLinesPG42_nodup : allLinesPG42.Nodup := by
  have h : checkStrictIncKey (fun t : Nat × Nat × Nat => t.1 * 1024 + t.2.1 * 32 + t.2.2)
      0 allLinesPG42 = true := by decide
  exact (nodup_of_checkStrictIncKey _ allLinesPG42 0 h).2

lemma allLinesPG42_props_bool :
    ((allLinesPG42.take 80).all checkOneLinePG42Prop &&
     (allLinesPG42.drop 80).all checkOneLinePG42Prop &&
     (List.range 15).all (fun ui =>
       let u := ui + 1
       let p1 := 2 * u
       let p2 := (2 * u) ^^^ 1
       let linesP1 := allLinesPG42.filter (fun t =>
         t.1 != 1 && (p1 == t.1 || p1 == t.2.1 || p1 == t.2.2))
       let linesP2 := allLinesPG42.filter (fun t =>
         t.1 != 1 && (p2 == t.1 || p2 == t.2.1 || p2 == t.2.2))
       let lu := outsideSpreadTILines.filter (fun (a, b, c) => u == a || u == b || u == c)
       lu.length == 2 && (lu.getD 0 (0, 0, 0) != lu.getD 1 (0, 0, 0)) &&
       lu.all (fun q =>
         decide ((linesP1.filter (fun t => projTriple t == q)).length ≤ 2) &&
         decide ((linesP2.filter (fun t => projTriple t == q)).length ≤ 2)) &&
       linesP1.all (fun t1 =>
         linesP2.all (fun t2 =>
           if projTriple t1 == projTriple t2 then
             [t1.1, t1.2.1, t1.2.2].any (fun z => z == t2.1 || z == t2.2.1 || z == t2.2.2)
           else true)))) = true := by decide

lemma allLinesPG42_all_props :
    ∀ t ∈ allLinesPG42, checkOneLinePG42Prop t = true := by
  have h := allLinesPG42_props_bool
  simp only [Bool.and_eq_true] at h
  have hall : allLinesPG42.all checkOneLinePG42Prop = true := by
    rw [← List.take_append_drop 80 allLinesPG42, List.all_append, Bool.and_eq_true]
    exact h.1
  exact List.all_eq_true.mp hall

lemma preimage_four_lines_of_pg32_bool :
    (allLinesPG32.all (fun (a, b, c) =>
      let lifts : List (Nat × Nat × Nat) :=
        [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].map (fun (ba, bb, bc) =>
          sortedTriple ((2 * a) ^^^ ba) ((2 * b) ^^^ bb) ((2 * c) ^^^ bc))
      decide lifts.Nodup &&
      allLinesPG42.filter (fun t => t.1 != 1 && projTriple t == (a, b, c)) == lifts)) = true := by
  decide

lemma mask64_preimage_bound_bool :
    ((List.range 4).all (fun ma =>
      (List.range 4).all (fun mb =>
        (List.range 4).all (fun mc =>
          let ca := (ma &&& 1) + ((ma >>> 1) &&& 1)
          let cb := (mb &&& 1) + ((mb >>> 1) &&& 1)
          let cc := (mc &&& 1) + ((mc >>> 1) &&& 1)
          let cnt := ([(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)].filter (fun (ba, bb, bc) =>
            (((ma >>> ba) &&& 1) == 1) &&
            (((mb >>> bb) &&& 1) == 1) &&
            (((mc >>> bc) &&& 1) == 1))).length
          decide (cnt ≤ maxPreimageLinesOver ca cb cc))))) = true := by decide

lemma allTILinesW2_nodup : allTILinesW2.Nodup := by decide

private lemma nat_or_and_zero_mask {x y z : Nat} (hx : x &&& z = 0) (hy : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 : (x &&& z).testBit k = false := by rw [hx]; exact Nat.zero_testBit k
  have h2 : (y &&& z).testBit k = false := by rw [hy]; exact Nat.zero_testBit k
  rw [Nat.testBit_and] at h1 h2
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rcases Bool.dichotomy (x.testBit k) with hx' | hx' <;>
    rcases Bool.dichotomy (y.testBit k) with hy' | hy' <;>
    rcases Bool.dichotomy (z.testBit k) with hz' | hz' <;>
    simp_all

private lemma nat_and_zero_of_or_and_zero_mask {x y z : Nat} (h : (x ||| y) &&& z = 0) :
    x &&& z = 0 ∧ y &&& z = 0 := by
  constructor <;>
  · apply Nat.eq_of_testBit_eq
    intro k
    have hk : ((x ||| y) &&& z).testBit k = false := by rw [h]; exact Nat.zero_testBit k
    rw [Nat.testBit_and, Nat.testBit_or] at hk
    rw [Nat.testBit_and, Nat.zero_testBit]
    rcases Bool.dichotomy (x.testBit k) with hx' | hx' <;>
      rcases Bool.dichotomy (y.testBit k) with hy' | hy' <;>
      rcases Bool.dichotomy (z.testBit k) with hz' | hz' <;>
      simp_all

lemma one_shift_tb_self (p : Nat) : (1 <<< p).testBit p = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp

lemma tripleBitMask_and_shift_ne_zero (t : Nat × Nat × Nat) (p : Nat)
    (hp : p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) :
    (tripleBitMask t &&& (1 <<< p)) ≠ 0 := by
  intro h0
  have htb : (tripleBitMask t &&& (1 <<< p)).testBit p = false := by
    rw [h0]; exact Nat.zero_testBit p
  rw [Nat.testBit_and, one_shift_tb_self, Bool.and_true] at htb
  dsimp [tripleBitMask] at htb
  rw [Nat.testBit_or, Nat.testBit_or] at htb
  rcases hp with rfl | rfl | rfl <;>
  · rw [one_shift_tb_self] at htb; simp at htb

lemma checkAllSpreadsOf_finset_sound (lines : List (Nat × Nat × Nat))
    (pred : List (Nat × Nat × Nat) → Bool) :
    ∀ (fuel mask : Nat) (chosen : List (Nat × Nat × Nat))
      (rem : Finset (Nat × Nat × Nat)),
      rem.card < fuel →
      chosen.Nodup →
      Disjoint rem chosen.toFinset →
      (∀ t ∈ rem, t ∈ lines ∧ 1 ≤ t.1 ∧ t.1 ≤ 15) →
      (∀ t ∈ rem, (mask &&& tripleBitMask t) = 0) →
      (∀ t₁ ∈ rem, ∀ t₂ ∈ rem, t₁ ≠ t₂ → (tripleBitMask t₁ &&& tripleBitMask t₂) = 0) →
      (∀ i ∈ List.range 15, (mask &&& (1 <<< (i + 1))) = 0 →
        ∃ t ∈ rem, i + 1 = t.1 ∨ i + 1 = t.2.1 ∨ i + 1 = t.2.2) →
      checkAllSpreadsOf lines pred fuel mask chosen = true →
      ∃ sp : List (Nat × Nat × Nat),
        sp.Nodup ∧ sp.toFinset = chosen.toFinset ∪ rem ∧ pred sp = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ rem hlt
      exact absurd hlt (Nat.not_lt_zero _)
  | succ fuel ih =>
      intro mask chosen rem hlt hch_nd hdisj_rc hsub hmask hdisj hcov hchk
      by_cases hre : rem = ∅
      · subst hre
        have hall_cov : (List.range 15).find? (fun i => (mask &&& (1 <<< (i + 1))) == 0) = none := by
          rw [List.find?_eq_none]
          intro i hi h0
          rw [beq_iff_eq] at h0
          obtain ⟨t, ht, _⟩ := hcov i hi h0
          simp at ht
        unfold checkAllSpreadsOf at hchk
        by_cases hm : (mask == 0xFFFE) = true
        · simp only [hm, ↓reduceIte] at hchk
          exact ⟨chosen, hch_nd, by simp, hchk⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, hall_cov] at hchk
          exact ⟨chosen, hch_nd, by simp, hchk⟩
      · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hre
        obtain ⟨_, ht₀_lo, ht₀_hi⟩ := hsub t₀ ht₀
        have hm0_t₀ : (mask &&& (1 <<< t₀.1)) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro k
          have hk : (mask &&& tripleBitMask t₀).testBit k = false := by
            rw [hmask t₀ ht₀]; exact Nat.zero_testBit k
          rw [Nat.testBit_and] at hk ⊢
          rw [Nat.zero_testBit]
          by_cases hkt : (1 <<< t₀.1).testBit k = true
          · have htr : (tripleBitMask t₀).testBit k = true := by
              dsimp [tripleBitMask]
              rw [Nat.testBit_or, Nat.testBit_or, hkt]
              simp
            rw [htr, Bool.and_true] at hk
            rw [hk, Bool.false_and]
          · rw [Bool.eq_false_iff.mpr hkt, Bool.and_false]
        have hnot_fffe : (mask == 0xFFFE) = false := by
          rw [beq_eq_false_iff_ne]
          rintro rfl
          have hfffe_tb : ∀ p : Fin 16, p.val ≠ 0 → (0xFFFE : Nat).testBit p.val = true := by
            decide
          have htb : ((0xFFFE : Nat) &&& (1 <<< t₀.1)).testBit t₀.1 = false := by
            rw [hm0_t₀]; exact Nat.zero_testBit _
          rw [Nat.testBit_and, hfffe_tb ⟨t₀.1, by omega⟩ (by dsimp; omega),
            one_shift_tb_self] at htb
          simp at htb
        have hnot_none : (List.range 15).find? (fun i => (mask &&& (1 <<< (i + 1))) == 0) ≠ none := by
          intro hnone
          rw [List.find?_eq_none] at hnone
          have hi : t₀.1 - 1 ∈ List.range 15 := List.mem_range.mpr (by omega)
          have hidx : t₀.1 - 1 + 1 = t₀.1 := by omega
          apply hnone (t₀.1 - 1) hi
          rw [hidx, beq_iff_eq]
          exact hm0_t₀
        unfold checkAllSpreadsOf at hchk
        simp only [hnot_fffe, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hfind : (List.range 15).find? (fun i => (mask &&& (1 <<< (i + 1))) == 0) with
        | none => exact absurd hfind hnot_none
        | some i =>
            simp only [hfind] at hchk
            obtain ⟨hi_pred, as, bs, hrange_eq, _⟩ := List.find?_eq_some_iff_append.mp hfind
            have hi_mem : i ∈ List.range 15 := by
              rw [hrange_eq]; exact List.mem_append_right as List.mem_cons_self
            rw [beq_iff_eq] at hi_pred
            obtain ⟨t, ht_rem, ht_hit⟩ := hcov i hi_mem hi_pred
            have ht_cand : t ∈ lines.filter (fun (a, b, c) =>
                (i + 1 == a || i + 1 == b || i + 1 == c) &&
                (mask &&& ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) == 0) := by
              rw [List.mem_filter]
              refine ⟨(hsub t ht_rem).1, ?_⟩
              rcases t with ⟨a, b, c⟩
              dsimp at ht_hit ⊢
              rw [Bool.and_eq_true, beq_iff_eq]
              refine ⟨?_, hmask (a, b, c) ht_rem⟩
              rcases ht_hit with h1 | h2 | h3
              · simp [h1]
              · simp [h2]
              · simp [h3]
            have hchk' := List.all_eq_true.mp hchk t ht_cand
            rcases t with ⟨a, b, c⟩
            dsimp only at hchk'
            have hmask_assoc : (mask ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) =
                (mask ||| tripleBitMask (a, b, c)) := by
              apply Nat.eq_of_testBit_eq
              intro k
              dsimp [tripleBitMask]
              simp [Nat.testBit_or, Bool.or_assoc]
            rw [hmask_assoc] at hchk'
            have hlt' : (rem.erase (a, b, c)).card < fuel := by
              have hc := Finset.card_erase_of_mem ht_rem
              have hpos : 0 < rem.card := Finset.card_pos.mpr ⟨(a, b, c), ht_rem⟩
              omega
            have hnot_ch : (a, b, c) ∉ chosen := fun hm =>
              Finset.disjoint_left.mp hdisj_rc ht_rem (List.mem_toFinset.mpr hm)
            obtain ⟨sp, hsp_nd, hsp_eq, hsp_pred⟩ :=
              ih (mask ||| tripleBitMask (a, b, c)) ((a, b, c) :: chosen) (rem.erase (a, b, c))
                hlt'
                (List.nodup_cons.mpr ⟨hnot_ch, hch_nd⟩)
                (by
                  rw [List.toFinset_cons, Finset.disjoint_insert_right]
                  exact ⟨Finset.notMem_erase _ _,
                    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj_rc⟩)
                (fun t' ht' => hsub t' (Finset.mem_of_mem_erase ht'))
                (fun t' ht' => by
                  obtain ⟨ht'_ne, ht'_rem⟩ := Finset.mem_erase.mp ht'
                  exact nat_or_and_zero_mask (hmask t' ht'_rem)
                    (hdisj (a, b, c) ht_rem t' ht'_rem ht'_ne.symm))
                (fun t₁ ht₁ t₂ ht₂ hne =>
                  hdisj t₁ (Finset.mem_of_mem_erase ht₁) t₂ (Finset.mem_of_mem_erase ht₂) hne)
                (fun j hj hj0 => by
                  obtain ⟨hj_mask, hj_t⟩ := nat_and_zero_of_or_and_zero_mask hj0
                  obtain ⟨t', ht'_rem, ht'_hit⟩ := hcov j hj hj_mask
                  have ht'_ne : t' ≠ (a, b, c) := by
                    rintro rfl
                    exact tripleBitMask_and_shift_ne_zero (a, b, c) (j + 1) ht'_hit hj_t
                  exact ⟨t', Finset.mem_erase.mpr ⟨ht'_ne, ht'_rem⟩, ht'_hit⟩)
                hchk'
            refine ⟨sp, hsp_nd, ?_, hsp_pred⟩
            rw [hsp_eq, List.toFinset_cons]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ((rfl | hch) | ⟨_, hr⟩)
              · exact Or.inr ht_rem
              · exact Or.inl hch
              · exact Or.inr hr
            · rintro (hch | hr)
              · exact Or.inl (Or.inr hch)
              · by_cases hx : x = (a, b, c)
                · exact Or.inl (Or.inl hx)
                · exact Or.inr ⟨hx, hr⟩

lemma checkAllFourDisjointTI_sound :
    ∀ (lines : List (Nat × Nat × Nat)) (k mask : Nat) (chosen : List (Nat × Nat × Nat))
      (rem : Finset (Nat × Nat × Nat)),
      lines.Nodup →
      rem ⊆ lines.toFinset →
      rem.card = k →
      (∀ t ∈ rem, (mask &&& tripleBitMask t) = 0) →
      (∀ t₁ ∈ rem, ∀ t₂ ∈ rem, t₁ ≠ t₂ → (tripleBitMask t₁ &&& tripleBitMask t₂) = 0) →
      checkAllFourDisjointTI lines k mask chosen = true →
      ∃ g4 ∈ fourDisjointTIWitnessPerms,
        ∀ t ∈ chosen.toFinset ∪ rem,
          sortedTriple (g4.getD t.1 0) (g4.getD t.2.1 0) (g4.getD t.2.2 0) ∈
            canonicalW2Spread.take 4 := by
  intro lines
  induction lines with
  | nil =>
      intro k mask chosen rem _ hsub hcard _ _ hchk
      have hrem0 : rem = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      subst hrem0
      simp only [Finset.card_empty] at hcard
      subst hcard
      unfold checkAllFourDisjointTI at hchk
      rw [List.any_eq_true] at hchk
      obtain ⟨g4, hg4, hall⟩ := hchk
      refine ⟨g4, hg4, ?_⟩
      intro t ht
      simp only [Finset.union_empty, List.mem_toFinset] at ht
      have h := List.all_eq_true.mp hall t ht
      exact List.contains_iff_mem.mp h
  | cons l rest ih =>
      intro k mask chosen rem hnd hsub hcard hmask hdisj hchk
      obtain ⟨hl_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases k with _ | k
      · have hrem0 : rem = ∅ := Finset.card_eq_zero.mp hcard
        subst hrem0
        unfold checkAllFourDisjointTI at hchk
        rw [List.any_eq_true] at hchk
        obtain ⟨g4, hg4, hall⟩ := hchk
        refine ⟨g4, hg4, ?_⟩
        intro t ht
        simp only [Finset.union_empty, List.mem_toFinset] at ht
        have h := List.all_eq_true.mp hall t ht
        exact List.contains_iff_mem.mp h
      · rcases l with ⟨a, b, c⟩
        unfold checkAllFourDisjointTI at hchk
        dsimp only at hchk
        rw [Bool.and_eq_true] at hchk
        obtain ⟨htake, hskip⟩ := hchk
        by_cases hlin : (a, b, c) ∈ rem
        · have hm0 : ((mask &&& ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) == 0) = true :=
            beq_iff_eq.mpr (hmask (a, b, c) hlin)
          simp only [hm0, ↓reduceIte] at htake
          have hsub' : rem.erase (a, b, c) ⊆ rest.toFinset := by
            intro t ht
            obtain ⟨ht_ne, ht_rem⟩ := Finset.mem_erase.mp ht
            have hm := List.mem_toFinset.mp (hsub ht_rem)
            rcases List.mem_cons.mp hm with rfl | hmr
            · exact absurd rfl ht_ne
            · exact List.mem_toFinset.mpr hmr
          have hcard' : (rem.erase (a, b, c)).card = k := by
            have hc := Finset.card_erase_of_mem hlin
            omega
          obtain ⟨g4, hg4, hall⟩ := ih k (mask ||| tripleBitMask (a, b, c))
            ((a, b, c) :: chosen) (rem.erase (a, b, c)) hrest_nd hsub' hcard'
            (fun t' ht' => by
              obtain ⟨ht'_ne, ht'_rem⟩ := Finset.mem_erase.mp ht'
              exact nat_or_and_zero_mask (hmask t' ht'_rem)
                (hdisj (a, b, c) hlin t' ht'_rem ht'_ne.symm))
            (fun t₁ ht₁ t₂ ht₂ hne =>
              hdisj t₁ (Finset.mem_of_mem_erase ht₁) t₂ (Finset.mem_of_mem_erase ht₂) hne)
            htake
          refine ⟨g4, hg4, ?_⟩
          intro t ht
          apply hall t
          rw [List.toFinset_cons]
          rcases Finset.mem_union.mp ht with hch | hrem
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem hch))
          · by_cases hteq : t = (a, b, c)
            · subst hteq
              exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hteq, hrem⟩))
        · have hsub' : rem ⊆ rest.toFinset := by
            intro t ht
            have hm := List.mem_toFinset.mp (hsub ht)
            rcases List.mem_cons.mp hm with rfl | hmr
            · exact absurd ht hlin
            · exact List.mem_toFinset.mpr hmr
          exact ih (k + 1) mask chosen rem hrest_nd hsub' hcard hmask hdisj hskip

lemma checkFiveOutsideLinesExcess_sound :
    ∀ (lines : List (Nat × Nat × Nat)) (k : Nat) (chosen : List (Nat × Nat × Nat))
      (rem : Finset (Nat × Nat × Nat)),
      lines.Nodup →
      chosen.Nodup →
      Disjoint rem chosen.toFinset →
      rem ⊆ lines.toFinset →
      rem.card = k →
      checkFiveOutsideLinesExcess lines k chosen = true →
      let Q := chosen.toFinset ∪ rem
      (∀ p ∈ Finset.Icc 1 15,
        (Q.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card ≤ 2) →
      2 ≤ ((Finset.Icc 1 15).filter (fun p =>
        (Q.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card = 2)).card := by
  intro lines
  induction lines with
  | nil =>
      intro k chosen rem _ hch_nd _ hsub hcard hchk Q hdeg
      have hrem0 : rem = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      subst hrem0
      simp only [Finset.card_empty] at hcard
      subst hcard
      have hQ : Q = chosen.toFinset := by dsimp [Q]; simp
      have hlen_eq : ∀ p : Nat,
          (chosen.filter (fun (a, b, c) => p == a || p == b || p == c)).length =
            (Q.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card := by
        intro p
        rw [hQ, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hch_nd)]
        congr 1
        ext ⟨a, b, c⟩
        simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
      unfold checkFiveOutsideLinesExcess at hchk
      have hok : ((List.range 15).all (fun i =>
          decide ((chosen.filter (fun (a, b, c) =>
            (i + 1) == a || (i + 1) == b || (i + 1) == c)).length ≤ 2))) = true := by
        rw [List.all_eq_true]
        intro i hi
        rw [decide_eq_true_eq, hlen_eq (i + 1)]
        have hi_lt : i < 15 := List.mem_range.mp hi
        exact hdeg (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
      let twoL := (List.range 15).filter (fun i =>
        (chosen.filter (fun (a, b, c) =>
          (i + 1) == a || (i + 1) == b || (i + 1) == c)).length == 2)
      have htwo_nd : twoL.Nodup := List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup htwo_nd] at hchk
      refine hchk.trans (Finset.card_le_card_of_injOn (fun i => i + 1) ?_ ?_)
      · intro i hi
        dsimp only at *
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hi
        have hilt : i < 15 := List.mem_range.mp hi.1
        have heq2 : (Q.filter (fun t => i + 1 = t.1 ∨ i + 1 = t.2.1 ∨ i + 1 = t.2.2)).card = 2 := by
          rw [← hlen_eq (i + 1)]
          exact beq_iff_eq.mp hi.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq2⟩
      · intro i₁ _ i₂ _ h; dsimp only at h; omega
  | cons l rest ih =>
      intro k chosen rem hnd hch_nd hdisj_rc hsub hcard hchk Q hdeg
      obtain ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases k with _ | k
      · have hrem0 : rem = ∅ := Finset.card_eq_zero.mp hcard
        subst hrem0
        have hQ : Q = chosen.toFinset := by dsimp [Q]; simp
        have hlen_eq : ∀ p : Nat,
            (chosen.filter (fun (a, b, c) => p == a || p == b || p == c)).length =
              (Q.filter (fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)).card := by
          intro p
          rw [hQ, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hch_nd)]
          congr 1
          ext ⟨a, b, c⟩
          simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
        unfold checkFiveOutsideLinesExcess at hchk
        have hok : ((List.range 15).all (fun i =>
            decide ((chosen.filter (fun (a, b, c) =>
              (i + 1) == a || (i + 1) == b || (i + 1) == c)).length ≤ 2))) = true := by
          rw [List.all_eq_true]
          intro i hi
          rw [decide_eq_true_eq, hlen_eq (i + 1)]
          have hi_lt : i < 15 := List.mem_range.mp hi
          exact hdeg (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
        let twoL := (List.range 15).filter (fun i =>
          (chosen.filter (fun (a, b, c) =>
            (i + 1) == a || (i + 1) == b || (i + 1) == c)).length == 2)
        have htwo_nd : twoL.Nodup := List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup htwo_nd] at hchk
        refine hchk.trans (Finset.card_le_card_of_injOn (fun i => i + 1) ?_ ?_)
        · intro i hi
          dsimp only at *
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hi
          have hilt : i < 15 := List.mem_range.mp hi.1
          have heq2 : (Q.filter (fun t => i + 1 = t.1 ∨ i + 1 = t.2.1 ∨ i + 1 = t.2.2)).card = 2 := by
            rw [← hlen_eq (i + 1)]
            exact beq_iff_eq.mp hi.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq2⟩
        · intro i₁ _ i₂ _ h; dsimp only at h; omega
      · unfold checkFiveOutsideLinesExcess at hchk
        rw [Bool.and_eq_true] at hchk
        obtain ⟨htake, hskip⟩ := hchk
        by_cases hlin : l ∈ rem
        · have hl_not_ch : l ∉ chosen := fun hm =>
            Finset.disjoint_left.mp hdisj_rc hlin (List.mem_toFinset.mpr hm)
          have hsub' : rem.erase l ⊆ rest.toFinset := by
            intro t ht
            obtain ⟨ht_ne, ht_rem⟩ := Finset.mem_erase.mp ht
            rcases List.mem_cons.mp (List.mem_toFinset.mp (hsub ht_rem)) with rfl | hmr
            · exact absurd rfl ht_ne
            · exact List.mem_toFinset.mpr hmr
          have hcard' : (rem.erase l).card = k := by
            have hc := Finset.card_erase_of_mem hlin
            omega
          have hQ_eq : (l :: chosen).toFinset ∪ rem.erase l = Q := by
            dsimp [Q]
            rw [List.toFinset_cons]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ((rfl | hch) | ⟨_, hr⟩)
              · exact Or.inr hlin
              · exact Or.inl hch
              · exact Or.inr hr
            · rintro (hch | hr)
              · exact Or.inl (Or.inr hch)
              · by_cases hx : x = l
                · exact Or.inl (Or.inl hx)
                · exact Or.inr ⟨hx, hr⟩
          have hres := ih k (l :: chosen) (rem.erase l) hrest_nd
            (List.nodup_cons.mpr ⟨hl_not_ch, hch_nd⟩)
            (by
              rw [List.toFinset_cons, Finset.disjoint_insert_right]
              exact ⟨Finset.notMem_erase _ _,
                Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj_rc⟩)
            hsub' hcard' htake
          dsimp only at hres
          rw [hQ_eq] at hres
          exact hres hdeg
        · have hsub' : rem ⊆ rest.toFinset := by
            intro t ht
            rcases List.mem_cons.mp (List.mem_toFinset.mp (hsub ht)) with rfl | hmr
            · exact absurd ht hlin
            · exact List.mem_toFinset.mpr hmr
          exact ih (k + 1) chosen rem hrest_nd hch_nd hdisj_rc hsub' hcard hskip hdeg

end TruthMines.Results.BinaryQFanoAlphaBounds
