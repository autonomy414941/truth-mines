module

public import TruthMines.Results.FrobergSixVariableQuartics.GradedBounds
public import TruthMines.Core.Algebra.ArtinianMinorEngine.ProjectedMinor
public import TruthMines.Core.Verification.ColumnMinorSoundness
public import TruthMines.Results.FrobergSixVariableQuartics.QuarticEncoding

/-!
# Artinian Monomial Quotient Engine, 24-Bit Packed `GF(2)` Minor Soundness, and Zariski Openness

This module bridges the 24-bit packed `GF(2)` binary-search-tree certificate checker
(`QuarticEncoding.lean`) with the graded Hilbert-function framework on `MvPolynomial (Fin 6) K`
(`GradedBounds.lean`):

1. **Monomial Complete-Intersection & High-Count Regimes (`0 ≤ r ≤ 6` and `r ≥ 126`)**:
   Proves over every field `K` that `(X_0^4, ..., X_{r-1}^4)` attains `frobergPredictedHilbert 6 4 r`
   for `0 ≤ r ≤ 6`, and spanning all `126` quartic monomials attains `frobergPredictedHilbert 6 4 r`
   for all `r ≥ 126`.
2. **Soundness of `verifyMinorCert` (`quotientHilbertFunc_le_of_verifyMinorCert`)**:
   Proves carry-free base-`16` injectivity of `packMon6` on degree-`≤ 15` tuples and shows that
   the separately validated `validQuarticForms forms = true` together with
   `verifyMinorCert s j m forms bTree bst cTree = true` certifies an `m × m` integer Macaulay
   submatrix `N_ℤ` with `B · N_{ZMod 2} = 1`, hence odd integer determinant `det N_ℤ`, forcing
   `det N_K ≠ 0` over every field `K` with `CharZero K ∨ ringChar K = 2` and bounding
   `hilbert (artinianWitnessForms K forms s) j ≤ |A_j| - m`.
3. **One-Example-to-Principal-Zariski-Open Theorem (`zariski_open_froberg_of_witness`)**:
   Extracts nonsingular maximal minors via Schur-complement induction (`Matrix.det_fromBlocks₁₁`)
   to construct a nonzero universal determinant-product polynomial
   `P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) on whose principal Zariski-open locus
   `{c | eval c P ≠ 0}` the Hilbert function equals `frobergPredictedHilbert 6 4 r` in all degrees.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FrobergSixVariableQuartics

open TruthMines.Core.Algebra.ArtinianMinorEngine TruthMines.Core.Verification.IndexedBinaryTree

open MvPolynomial Module
open scoped BigOperators Matrix

/-! ## Section 1: `Mon6` Packing Injectivity and `RowBST` / `ColTree` Verification Soundness -/

noncomputable abbrev mon6ToFinsupp (m : Mon6) : Fin 6 →₀ ℕ := TruthMines.Core.Verification.ExponentTuple.toFinsupp 5 m

theorem isHomogDeg_iff (j : ℕ) (m : Mon6) :
    isHomogDeg j m = true ↔ (mon6ToFinsupp m).degree = j :=
  TruthMines.Core.Verification.ExponentTuple.isHomogDeg_iff 5 j m

theorem isArtinianDeg_iff (j : ℕ) (m : Mon6) :
    isArtinianDeg j m = true ↔
      (mon6ToFinsupp m).degree = j ∧ ∀ k : Fin 6, mon6ToFinsupp m k < 4 :=
  TruthMines.Core.Verification.ExponentTuple.isArtinianDeg_iff 5 4 j m

/-! ### Base-`16` `packMon6` Additivity, Bounded Injectivity, and `RowBST` Soundness -/

theorem packMon6_add (a b : Mon6) : packMon6 (addMon6 a b) = packMon6 a + packMon6 b := by
  unfold packMon6 addMon6
  simp only [TruthMines.Core.Verification.ExponentTuple.add]
  ring

/-- Every coordinate of `m` is `< 16` (carry-free base-`16` domain). -/
def mon6Bounded16 (m : Mon6) : Prop :=
  m.1 < 16 ∧ m.2.1 < 16 ∧ m.2.2.1 < 16 ∧ m.2.2.2.1 < 16 ∧ m.2.2.2.2.1 < 16 ∧ m.2.2.2.2.2 < 16

theorem packMon6_injective {a b : Mon6} (ha : mon6Bounded16 a) (hb : mon6Bounded16 b)
    (h : packMon6 a = packMon6 b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  unfold mon6Bounded16 at ha hb
  unfold packMon6 at h
  dsimp only at ha hb h
  have h5 : a5 = b5 := by omega
  have h4 : a4 = b4 := by omega
  have h3 : a3 = b3 := by omega
  have h2 : a2 = b2 := by omega
  have h1 : a1 = b1 := by omega
  have h0 : a0 = b0 := by omega
  subst h0 h1 h2 h3 h4 h5
  rfl

theorem mon6Bounded16_of_isArtinianDeg {j : ℕ} {m : Mon6} (h : isArtinianDeg j m = true) :
    mon6Bounded16 m := by
  rcases m with ⟨m0, m1, m2, m3, m4, m5⟩
  unfold isArtinianDeg at h
  simp only [TruthMines.Core.Verification.ExponentTuple.isArtinianDeg, TruthMines.Core.Verification.ExponentTuple.allBelow, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold mon6Bounded16
  dsimp only at h ⊢
  omega

theorem mon6Bounded16_addMon6_of_homog {jSub : ℕ} {u t : Mon6}
    (hj : jSub + 4 ≤ 15) (hu : isHomogDeg jSub u = true) (ht : isHomogDeg 4 t = true) :
    mon6Bounded16 (addMon6 u t) := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5⟩
  rcases t with ⟨t0, t1, t2, t3, t4, t5⟩
  unfold isHomogDeg at hu ht
  simp only [TruthMines.Core.Verification.ExponentTuple.isHomogDeg, TruthMines.Core.Verification.ExponentTuple.degree, beq_iff_eq] at hu ht
  unfold mon6Bounded16 addMon6
  simp only [TruthMines.Core.Verification.ExponentTuple.add]
  omega

abbrev optUpperNatOk := TruthMines.Core.Verification.ColumnMinorChecker.optUpperOk (fun a b : Nat => a < b)
abbrev optLowerNatOk := TruthMines.Core.Verification.ColumnMinorChecker.optLowerOk (fun a b : Nat => a < b)

theorem RowBST.validRange_spec (t : RowBST) (j lo hi : ℕ) (upper lower : Option ℕ)
    (hv : t.validRange j lo hi upper lower = true) :
    lo ≤ hi ∧
    (∀ i, lo ≤ i → i < hi →
      isArtinianDeg j (t.atIdx i) = true ∧
      optUpperNatOk (packMon6 (t.atIdx i)) upper ∧
      optLowerNatOk (packMon6 (t.atIdx i)) lower ∧
      t.find? (packMon6 (t.atIdx i)) = some i) ∧
    (∀ k idx, t.find? k = some idx → lo ≤ idx ∧ idx < hi ∧ packMon6 (t.atIdx idx) = k) := by
  obtain ⟨hle, ha, hf⟩ := TruthMines.Core.Verification.ColumnMinorChecker.RowBST.validRange_spec
    compare Prod.snd (fun p : Mon6 × Nat => p.2 == packMon6 p.1 && isArtinianDeg j p.1)
    (fun x y : Nat => x < y) (fun _ _ => Nat.compare_eq_eq)
    (fun _ _ => Nat.compare_eq_lt) (fun _ _ => Nat.compare_eq_gt)
    Nat.lt_trans ((0, 0, 0, 0, 0, 0), 0) t lo hi upper lower hv
  let raw : ℕ → Mon6 × Nat := fun i =>
    TruthMines.Core.Verification.ColumnMinorChecker.RowBST.atIdx ((0, 0, 0, 0, 0, 0), 0) t i
  have hkey (i : ℕ) (hl : lo ≤ i) (hh : i < hi) :
      (raw i).2 = packMon6 (t.atIdx i) ∧ isArtinianDeg j (t.atIdx i) = true := by
    have hk := (ha i hl hh).1
    change ((raw i).2 == packMon6 (raw i).1 && isArtinianDeg j (raw i).1) = true at hk
    simpa only [Bool.and_eq_true, beq_iff_eq] using hk
  refine ⟨hle, ?_, ?_⟩
  · intro i hl hh
    obtain ⟨hk, hdeg⟩ := hkey i hl hh
    obtain ⟨_, hu, hd, hfind⟩ := ha i hl hh
    change optUpperNatOk (raw i).2 upper at hu
    change optLowerNatOk (raw i).2 lower at hd
    change t.find? (raw i).2 = some i at hfind
    rw [hk] at hu hd hfind
    exact ⟨hdeg, hu, hd, hfind⟩
  · intro k idx h
    obtain ⟨hl, hh, hk⟩ := hf k idx h
    change (raw idx).2 = k at hk
    exact ⟨hl, hh, (hkey idx hl hh).1.symm.trans hk⟩

theorem verifyColTree_spec (s jSub : ℕ) (forms : BTree (List (Mon6 × ℕ)))
    (bTree : BTree ℕ) (bst : RowBST) (cTree : ColTree)
    (colIdx endIdx endPow2 : ℕ)
    (hv : verifyColTree s jSub forms bTree bst colIdx (2 ^ colIdx) cTree =
      some (endIdx, endPow2)) :
    endIdx = colIdx + cTree.toList.length ∧ endPow2 = 2 ^ endIdx ∧
    ∀ (p : ℕ) (hp : p < cTree.toList.length),
      let pair := cTree.toList[p]'hp
      pair.1 < s ∧ isHomogDeg jSub pair.2 = true ∧
      xorFormTerms bTree bst (packMon6 pair.2) (forms.getD [] pair.1) 0 = 2 ^ (colIdx + p) := by
  refine TruthMines.Core.Verification.ColumnMinorChecker.verifyColTree_spec (fun f (p : Mon6 × ℕ) => f < s && p.2 == packMon6 p.1 && isHomogDeg jSub p.1)
    (fun f (p : Mon6 × ℕ) => xorFormTerms bTree bst p.2 (forms.getD [] f) 0) Prod.fst
    (fun f u pow => f < s ∧ isHomogDeg jSub u = true ∧
      xorFormTerms bTree bst (packMon6 u) (forms.getD [] f) 0 = pow)
    ?_ cTree colIdx endIdx endPow2 hv
  intro f p pow hv hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨hflt, hk⟩, hdeg⟩
  rw [hk] at hx
  exact ⟨hflt, hdeg, hx⟩

/-! ## Section 2: Partial Artinian Projections, `0 ≤ r ≤ 6` Attainment, and `r ≥ 126` Span -/

noncomputable section

private def checkArtinianPosUpTo18 : Bool :=
  (List.range 19).all fun j => decide (0 < frobergUntruncatedCoeff 6 4 6 j)

private theorem checkArtinianPosUpTo18_ok : checkArtinianPosUpTo18 = true := by decide

theorem card_partialArtinianExponents6_eq_predicted {r : ℕ} (hr : r ≤ 6) (j : ℕ) :
    (partialArtinianExponents 6 4 r j).card = frobergPredictedHilbert 6 4 r j := by
  by_cases hr5 : r ≤ 5
  · have hpos : ∀ m : ℕ, 0 < frobergUntruncatedCoeff 6 4 r m := by
      intro m
      rw [← card_partialArtinianExponents_eq_froberg 6 4 (by decide) (by decide) hr m]
      have hmem : Finsupp.single (5 : Fin 6) m ∈ partialArtinianExponents 6 4 r m := by
        rw [mem_partialArtinianExponents 6 4]
        refine ⟨by simp, fun k hk => ?_⟩
        have hne : (5 : Fin 6) ≠ k := fun h => by
          have : 5 = k.1 := congrArg Fin.val h
          omega
        simp [hne]
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    unfold frobergPredictedHilbert
    have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m := fun m _ => hpos m
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ← card_partialArtinianExponents_eq_froberg 6 4 (by decide) (by decide) hr j]
    simp
  · have hr6 : r = 6 := by omega
    subst hr6
    by_cases hj18 : j ≤ 18
    · have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 6 m := by
        intro m hm
        have hmem : m ∈ List.range 19 := List.mem_range.mpr (by omega)
        exact of_decide_eq_true ((List.all_eq_true.mp checkArtinianPosUpTo18_ok) m hmem)
      unfold frobergPredictedHilbert
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall),
        ← card_partialArtinianExponents_eq_froberg 6 4 (by decide) (by decide) (le_refl 6) j]
      simp
    · have hempty : partialArtinianExponents 6 4 6 j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [mem_partialArtinianExponents 6 4, Finsupp.degree_eq_sum] at hd
        have hle18 : ∑ k : Fin 6, d k ≤ ∑ _k : Fin 6, 3 :=
          Finset.sum_le_sum fun k _ => by have hk := hd.2 k k.isLt; omega
        simp at hle18
        omega
      have hc19 : frobergUntruncatedCoeff 6 4 6 19 ≤ 0 := by decide
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 6 m) := fun hall => by
        have := hall 19 (by omega)
        omega
      rw [hempty, Finset.card_empty]
      unfold frobergPredictedHilbert
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- **Complete-Intersection Attainment (`0 ≤ r ≤ 6`)**: over any field `K` of arbitrary
characteristic, `(X_0^4, ..., X_{r-1}^4)` attains `frobergPredictedHilbert 6 4 r` in every degree. -/
theorem exists_quartic_witness_of_le_6 (K : Type*) [Field K] {r : ℕ} (hr : r ≤ 6) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 6 4 r j :=
  ⟨purePowerForms 6 4 K r hr, purePowerForms_isHomogeneous 6 4 K r hr, fun j => by
    rw [hilbert_purePowerForms 6 4 (by decide) K hr j, card_partialArtinianExponents6_eq_predicted hr j]⟩

/-- **High-Count Full-Span Attainment (`r ≥ 126`)**: over any field `K` of arbitrary
characteristic, enumerating all `126` quartic monomials (padded with `0`) attains
`frobergPredictedHilbert 6 4 r` in every degree. -/
theorem exists_quartic_witness_of_ge_126 (K : Type*) [Field K] {r : ℕ} (hr : 126 ≤ r) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 6 4 r j :=
  exists_witness_of_ge_dim (n := 6) (d := 4) (by decide) (by decide) hr

/-! ## Section 3: Soundness of 24-Bit Packed `verifyMinorCert` over Characteristic `0` and `2` -/

abbrev formOfMonList (K : Type*) [CommSemiring K] (ts : List (Mon6 × ℕ)) :
    MvPolynomial (Fin 6) K := formOfTerms (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) K ts

theorem formOfMonList_isHomogeneous (K : Type*) [CommSemiring K] {ts : List (Mon6 × ℕ)}
    (hts : ts.all (fun p : Mon6 × ℕ => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) = true) :
    (formOfMonList K ts).IsHomogeneous 4 :=
  formOfTerms_isHomogeneous (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) K (fun p : Mon6 × ℕ => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1) hts

theorem coeff_monomial_mul_formOfMonList (K : Type*) [CommRing K] (u r : Mon6)
    (ts : List (Mon6 × ℕ)) :
    (MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) * formOfMonList K ts).coeff
        (mon6ToFinsupp r) =
      (((ts.filter fun t => decide (addMon6 u t.1 = r)).length : ℕ) : K) :=
  coeff_monomial_mul_formOfTerms (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) K u r ts

abbrev artinianWitnessForms (K : Type*) [Field K] (forms : BTree (List (Mon6 × ℕ))) (s : ℕ) :
    Fin (6 + s) → MvPolynomial (Fin 6) K := artinianForms (Prod.fst : Mon6 × ℕ → Mon6) 4 K forms s

theorem artinianWitnessForms_isHomogeneous (K : Type*) [Field K]
    (forms : BTree (List (Mon6 × ℕ))) (s : ℕ)
    (hforms : validQuarticForms forms = true) :
    ∀ i, (artinianWitnessForms K forms s i).IsHomogeneous 4 :=
  artinianForms_isHomogeneous (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) 4 K forms s
    (fun p : Mon6 × ℕ => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1) hforms

theorem artinianWitnessForms_castLE (K : Type*) [Field K]
    (forms : BTree (List (Mon6 × ℕ))) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    (fun i : Fin (6 + s₀) =>
      artinianWitnessForms K forms s (Fin.castLE (Nat.add_le_add_left hs 6) i)) =
      artinianWitnessForms K forms s₀ :=
  artinianForms_castLE (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) 4 K forms hs

private theorem xorFormTerms_zmod2_sum {m : ℕ} (bTree : BTree ℕ) (bst : RowBST)
    (j : ℕ) (hj4 : 4 ≤ j) (hj15 : j ≤ 15)
    (hbst : bst.validRange j 0 m none none = true)
    (i : Fin m) (u : Mon6) (hu : isHomogDeg (j - 4) u = true)
    (ts : List (Mon6 × ℕ))
    (hts : ts.all (fun p => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) = true)
    (acc : ℕ) :
    (if (xorFormTerms bTree bst (packMon6 u) ts acc).testBit i.1 then (1 : ZMod 2) else 0) =
      (if acc.testBit i.1 then (1 : ZMod 2) else 0) +
      ∑ r : Fin m,
        (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
          (((ts.filter fun p => decide (addMon6 u p.1 = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
  obtain ⟨_, ha, hf⟩ := RowBST.validRange_spec bst j 0 m none none hbst
  refine TruthMines.Core.Verification.ColumnMinorChecker.xorTerms_zmod2_sum bTree
    (fun t => bst.find? (packMon6 u + t.2))
    (fun t r => decide (addMon6 u t.1 = bst.atIdx r.1)) i ts acc ?_ ?_
  · intro t ht idx h
    exact (hf _ _ h).2.1
  · intro t ht r
    have hp := (List.all_eq_true.mp hts) t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hkey : packMon6 u + t.2 = packMon6 (addMon6 u t.1) := by rw [hp.2, packMon6_add]
    rw [hkey, decide_eq_true_eq]
    constructor
    · intro h
      have hat := (hf _ _ h).2.2
      exact (packMon6_injective
        (mon6Bounded16_of_isArtinianDeg (ha r.1 (Nat.zero_le _) r.2).1)
        (mon6Bounded16_addMon6_of_homog (by omega) hu hp.1) hat).symm
    · intro h
      rw [h]
      exact (ha r.1 (Nat.zero_le _) r.2).2.2.2

/-- Decode the actual encoding-specific prerequisites and the certified endpoint. -/
theorem verifyMinorCert_spec {s j m : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true) :
    4 ≤ j ∧ j ≤ 15 ∧ bst.validRange j 0 m none none = true ∧
      ∃ endPow2, verifyColTree s (j - 4) forms bTree bst 0 1 cTree = some (m, endPow2) := by
  obtain ⟨hr, hrows, pow, hvc⟩ :=
    TruthMines.Core.Verification.ColumnMinorChecker.verifyMinorCert_spec m
      (4 ≤ j && j ≤ 15) (bst.validRange j 0 m none none)
      (fun f (p : Mon6 × ℕ) => f < s && p.2 == packMon6 p.1 && isHomogDeg (j - 4) p.1)
      (fun f (p : Mon6 × ℕ) => xorFormTerms bTree bst p.2 (forms.getD [] f) 0) cTree hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.1, hr.2, hrows, pow, hvc⟩

/-- **Soundness of `verifyMinorCert`**: over any field `K` of characteristic `0` or `2`, a
certified `m × m` minor on pre-validated `forms` bounds
`hilbert (artinianWitnessForms K forms s) j` above by
`(partialArtinianExponents 6 4 6 j).card - m`. -/
theorem quotientHilbertFunc_le_of_verifyMinorCert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s j m : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hforms : validQuarticForms forms = true)
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true) :
    hilbert (artinianWitnessForms K forms s) j ≤
      (partialArtinianExponents 6 4 6 j).card - m := by
  obtain ⟨hj4, hj15, hbst, endPow2, hvc⟩ := verifyMinorCert_spec hcert
  obtain ⟨_, hbst_at, _⟩ := RowBST.validRange_spec bst j 0 m none none hbst
  obtain ⟨hlen, _, hcol_spec⟩ := verifyColTree_spec s (j - 4) forms bTree bst cTree 0
    m endPow2 hvc
  simp only [zero_add] at hlen hcol_spec
  let cols := cTree.toList
  have hcols_len : cols.length = m := hlen.symm
  let colPair : Fin m → ℕ × Mon6 := fun p => cols[p.1]'(by omega)
  let N_Z : Matrix (Fin m) (Fin m) ℤ := fun r p =>
    (((forms.getD [] (colPair p).1).filter
      (fun t => decide (addMon6 (colPair p).2 t.1 = bst.atIdx r.1))).length : ℤ)
  let B_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) := fun i r =>
    if (bTree.getD 0 r.1).testBit i.1 then 1 else 0
  let N_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).mapMatrix N_Z
  have hBN : B_mod2 * N_mod2 = 1 := by
    ext i p
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨_, hdeg_u, hxor_p⟩ := hcol_spec p.1 (by omega)
    have hts_p := BTree.all_getD _ [] rfl forms hforms (colPair p).1
    have hsum_z2 := xorFormTerms_zmod2_sum bTree bst j hj4 hj15 hbst i (colPair p).2 hdeg_u
      (forms.getD [] (colPair p).1) hts_p 0
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum_z2
    have hcast_eq :
        (∑ r : Fin m, B_mod2 i r * N_mod2 r p) =
        ∑ r : Fin m,
          (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
            ((((forms.getD [] (colPair p).1).filter
              fun t => decide (addMon6 (colPair p).2 t.1 = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      change B_mod2 i r * (Int.castRingHom (ZMod 2)) (N_Z r p) = _
      dsimp only [B_mod2, N_Z]
      simp
    rw [hcast_eq, ← hsum_z2, hxor_p, Nat.testBit_two_pow]
    by_cases hip : i = p
    · subst hip; simp
    · have hne : p.1 ≠ i.1 := fun h => hip (Fin.ext h.symm)
      simp [hip, hne]
  let N_K : Matrix (Fin m) (Fin m) K := (Int.castRingHom K).mapMatrix N_Z
  have hdet_K : N_K.det ≠ 0 := det_cast_ne_zero_of_mod2_left_inverse hchar N_Z B_mod2 hBN
  let F := artinianWitnessForms K forms s
  let rowExp : Fin m → ↥(partialArtinianExponents 6 4 6 j) := fun r =>
    ⟨mon6ToFinsupp (bst.atIdx r.1), by
      rw [mem_partialArtinianExponents 6 4]
      have ha := (isArtinianDeg_iff j (bst.atIdx r.1)).mp
        (hbst_at r.1 (Nat.zero_le _) r.2).1
      exact ⟨ha.1, fun k _ => ha.2 k⟩⟩
  let vSub : Fin m → Piece 6 K j := fun p =>
    ⟨MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K) *
      formOfMonList K (forms.getD [] (colPair p).1), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      obtain ⟨_, hdeg_u, _⟩ := hcol_spec p.1 (by omega)
      have hu : (MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K)).IsHomogeneous (j - 4) :=
        MvPolynomial.isHomogeneous_monomial 1 ((isHomogDeg_iff (j - 4) _).mp hdeg_u)
      have hf : (formOfMonList K (forms.getD [] (colPair p).1)).IsHomogeneous 4 :=
        formOfMonList_isHomogeneous K (BTree.all_getD _ [] rfl forms hforms _)
      simpa [show (j - 4) + 4 = j by omega] using hu.mul hf⟩
  have hvSub_mem : ∀ p : Fin m, vSub p ∈ part F j := by
    intro p
    rw [mem_part]
    obtain ⟨hfp_lt, _, _⟩ := hcol_spec p.1 (by omega)
    have hcp_lt : (colPair p).1 < s := hfp_lt
    let idxF : Fin (6 + s) := ⟨6 + (colPair p).1, by omega⟩
    have hF_eq : F idxF = formOfMonList K (forms.getD [] (colPair p).1) := by
      unfold F artinianWitnessForms artinianForms
      have hnot : ¬ (6 + (colPair p).1) < 6 := by omega
      simp [idxF, hnot]
    change MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K) *
      formOfMonList K (forms.getD [] (colPair p).1) ∈ Ideal.span (Set.range F)
    rw [← hF_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨idxF, rfl⟩)
  have hker_sub : LinearMap.ker (partialArtinianProj 6 4 K 6 j) ≤ part F j := by
    rw [ker_partialArtinianProj_eq 6 4 K (le_refl 6) j]
    intro q hq
    rw [mem_part] at hq ⊢
    refine Ideal.span_mono ?_ hq
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i.1, by omega⟩, ?_⟩
    simp [F, artinianWitnessForms, artinianForms, i.isLt, purePowerForms]
  apply hilbert_le_of_projected_minor (by decide) F hker_sub rowExp vSub hvSub_mem N_K hdet_K
  intro r p
  have hcoeff := coeff_monomial_mul_formOfMonList K (colPair p).2 (bst.atIdx r.1)
    (forms.getD [] (colPair p).1)
  change (((((forms.getD [] (colPair p).1).filter
    fun t => decide (addMon6 (colPair p).2 t.1 = bst.atIdx r.1)).length : ℤ) : K)) =
    (vSub p : MvPolynomial (Fin 6) K).coeff (mon6ToFinsupp (bst.atIdx r.1))
  rw [Int.cast_natCast, ← hcoeff]

/-! ## Section 4: Principal Zariski openness at the numerical cutoff -/

abbrev coeffsOfQuarticTuple {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) R) : Fin r × QuarticMonomial → R :=
  degreeTupleCoeffs F

/-- **One-Example-to-Principal-Zariski-Open Theorem (`r ≥ 7`)**: from any single witness `r`-tuple
`F₀` attaining `frobergPredictedHilbert 6 4 r`, constructs a nonzero universal polynomial
`P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) whose principal Zariski-open locus
`{c | eval c P ≠ 0}` contains `coeffsOfQuarticTuple F₀` and attains `frobergPredictedHilbert 6 4 r`
in **every** degree `j : ℕ`. -/
theorem zariski_open_froberg_of_witness {K : Type*} [Field K] {r : ℕ} (hr : 7 ≤ r)
    (F₀ : Fin r → MvPolynomial (Fin 6) K) (hF₀ : ∀ i, (F₀ i).IsHomogeneous 4)
    (hwit : ∀ j : ℕ, hilbert F₀ j = frobergPredictedHilbert 6 4 r j) :
    ∃ P : MvPolynomial (Fin r × QuarticMonomial) K,
      P ≠ 0 ∧
      MvPolynomial.eval (coeffsOfQuarticTuple F₀) P ≠ 0 ∧
      ∀ c : Fin r × QuarticMonomial → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ,
          hilbert (quarticTupleOfCoeffs c) j =
            frobergPredictedHilbert 6 4 r j :=
  froberg_open_of_witness (n := 6) (d := 4) (q := 11) (by decide) (by decide)
    quarticExpFinset mem_quarticExpFinset (frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 hr (le_refl 11))
    (fun F hF j hprev => froberg_lex_lower_bound_six_quartics hr F hF hprev) F₀ hF₀ hwit

end

end TruthMines.Results.FrobergSixVariableQuartics
