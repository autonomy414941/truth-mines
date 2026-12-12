import TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions

/-!
# Bounded-Support Zero-Evaluation-Path Equation (3) Lower Bounds for Krajíček's `¬PHP_n` Search Trees

In *Pseudo-solutions of polynomial systems and the lower bound problem for `AC⁰[p]`-Frege systems*
(`arXiv:2609.35927`, 28 September 2026, §§4–6), Jan Krajíček reduces size lower bounds `k(n)` for
depth-`ℓ` `F_ℓ(MOD_p)`-refutations of `¬PHP_n` over `𝔽_p` to Theorem 6.1's inverse-polynomial
lower-bound hypothesis Equation (3) (`Pr_{ρ, P}[χ(P, ρ) = 1] ≥ k^{-O(1)}`) on the two-condition
Equation (2) indicator `LemmaFour.krajicekChiEvent` (`lab(P) ∉ D^ρ × R^ρ ∧ 1 ∉ Span(W(P)^ρ)`).

Building directly on the `¬PHP_n` search-tree definitions (`LemmaFour.PhpVar`,
`LemmaFour.PhpRestriction`, `LemmaFour.PhpSearchTree`, `LemmaFour.krajicekChiEvent`), the
all-characteristic division-free three-hole degree-two design
(`LemmaFour.explicitDegreeTwoPhpDesign`,
`LemmaFour.one_not_mem_restrictedPhpPcSubspace_degreeTwo`), and the read-once column-tree upper
bounds (`LemmaFour.readOnceColumnTree`,
`LemmaFour.readOnceColumnTree_krajicekEquationThree_uniform_upper_bound`,
`LemmaFour.readOnceColumnTree_krajicekEquationThree_refined_upper_bound`) established in
`TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions`, this module isolates and proves the
complementary **bounded-support Equation (3) lower bound** directly on `LemmaFour.PhpSearchTree`
and `LemmaFour.krajicekChiEvent` over **every** finite field `Fq`:

1. **Zero-Evaluation-Path Counting Lower Bound (`zeroEvalPath`,
   `krajicekChiEvent_zeroEvalPath_of_avoid`, `krajicekEquationThree_sparsePath_lower_bound`)**:
   For **every** adaptive `(2, e')`-search tree `T : LemmaFour.PhpSearchTree Fq n e'` whose
   zero-evaluation path `zeroEvalPath T` (answering each query `g_t` by `g_t(0)`) touches variables
   inside `U ⊆ [n + 1] × [n]`, combining double-counting for nonzero restricted variables
   (`card_restrictions_nonzeroVar_mul`) with `LemmaFour.one_not_mem_restrictedPhpPcSubspace_degreeTwo`
   yields
   `card Res(n, 2) * ((n + 1) * n) ≤ card {(ρ, P) // χ(P, ρ) = 1} * ((n + 1) * n) +
     card Res(n, 2) * (20 + |U| * (n + 16))`.

2. **Inverse-Polynomial Equation (3) Corollary (`krajicekEquationThree_inversePoly_lower_bound`)**:
   Whenever `2 * (20 + |U| * (n + 16)) ≤ (n + 1) * n`, at least half of all restrictions
   `ρ ∈ Res(n, 2)` satisfy `χ(zeroEvalPath T, ρ) = 1`, giving
   `Pr_{ρ, P}[χ(P, ρ) = 1] ≥ (1 / 2) * |Fq|^{-e'}` (`= k^{-O(1)}` whenever `e' = O(log k)`).

3. **Direct Application to Existing `LemmaFour.readOnceColumnTree` Witnesses
   (`readOnceColumnTree_krajicekEquationThree_twoSided_degreeTwo`,
   `readOnceColumnTree_exists_survivingErrorPath_degreeTwo`)**:
   Because `LemmaFour.readOnceColumnTree Fq he j₀ lab` queries `e'` variables of total support size
   `≤ e'`, `krajicekEquationThree_inversePoly_lower_bound` applies directly to
   `LemmaFour.readOnceColumnTree` whenever `2 * (20 + e' * (n + 16)) ≤ (n + 1) * n`, pairing with
   `LemmaFour.readOnceColumnTree_krajicekEquationThree_uniform_upper_bound` to establish the
   two-sided sandwich `(1 / 2) * |Fq|^{-e'} ≤ Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{5 - e'}` across
   **every** leaf labeling `lab` at `d = 2` (confirming that at constant `d = 2` and
   `e' = O(log k)` with `e' = o(n)`, `LemmaFour.readOnceColumnTree` satisfies Equation (3)'s
   `k^{-O(1)}` bound even while its probability is `o(1)` for `e' = ω(1)`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

open TruthMines.PvsNPBarriers.LemmaFour

/-! ## Section 1: Nonzero Restricted Variable Double-Counting on `LemmaFour.PhpRestriction` -/

/-- Exact double-counting identity for `LemmaFour.restrictedPhpVar Fq ρ p₀ ≠ 0`:
`card {ρ | x_{p₀}^ρ ≠ 0} * ((n + 1) * n) = card (PhpRestriction n m) * ((n - m) + (m + 1) * m)`. -/
theorem card_restrictions_nonzeroVar_mul (Fq : Type*) [CommRing Fq] [Nontrivial Fq] {n m : ℕ}
    (hmn : m ≤ n) (p₀ : LemmaFour.PhpVar n)
    [DecidablePred (fun ρ : LemmaFour.PhpRestriction n m =>
      LemmaFour.restrictedPhpVar Fq ρ p₀ ≠ 0)] :
    ((Finset.univ : Finset (LemmaFour.PhpRestriction n m)).filter
      (fun ρ => LemmaFour.restrictedPhpVar Fq ρ p₀ ≠ 0)).card * ((n + 1) * n) =
      Fintype.card (LemmaFour.PhpRestriction n m) * ((n - m) + (m + 1) * m) := by
  let lhsSet := (Finset.univ : Finset (LemmaFour.PhpRestriction n m)).filter
    (fun ρ => LemmaFour.restrictedPhpVar Fq ρ p₀ ≠ 0)
  change lhsSet.card * ((n + 1) * n) = _
  classical
  let sMatch := (Finset.univ : Finset (LemmaFour.PhpRestriction n m)).filter
    (fun ρ => ρ.toFun p₀.1 = some p₀.2)
  let sLive := (Finset.univ : Finset (LemmaFour.PhpRestriction n m)).filter
    (fun ρ => p₀.1 ∈ LemmaFour.livePigeons ρ ∧ p₀.2 ∈ LemmaFour.liveHoles ρ)
  have hDisj : Disjoint sMatch sLive := by
    rw [Finset.disjoint_left]
    intro ρ hM hL
    have h₁ := (Finset.mem_filter.mp hM).2
    have h₂ := (LemmaFour.mem_livePigeons_iff ρ p₀.1).mp (Finset.mem_filter.mp hL).2.1
    rw [h₁] at h₂
    simp at h₂
  have hUnion : lhsSet = sMatch ∪ sLive := by
    ext ρ
    simp only [lhsSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sMatch, sLive]
    rw [Ne, LemmaFour.restrictedPhpVar_eq_zero_iff]
    tauto
  rw [hUnion, Finset.card_union_of_disjoint hDisj, Nat.add_mul,
    LemmaFour.card_restrictions_matchedPair_mul hmn p₀,
    LemmaFour.card_restrictions_livePair_mul hmn p₀, ← Nat.mul_add]

/-! ## Section 2: Zero-Evaluation-Path Counting Bound and Inverse-Polynomial Corollary -/

/-- Canonical zero-evaluation path `P_const` in `T : LemmaFour.PhpSearchTree Fq n e`, answering
each query `g` by `g(0)` (`MvPolynomial.constantCoeff g`). -/
noncomputable def zeroEvalPath {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ}, LemmaFour.PhpSearchTree Fq n e → (Fin e → Fq)
  | 0, .leaf _ => fun i => i.elim0
  | _ + 1, .query g child =>
      Fin.cons (MvPolynomial.constantCoeff g)
        (zeroEvalPath (child (MvPolynomial.constantCoeff g)))

lemma zeroEvalPath_eq_constantCoeff {Fq : Type*} [CommRing Fq] {n : ℕ} :
    ∀ {e : ℕ} (T : LemmaFour.PhpSearchTree Fq n e) (t : Fin e),
      zeroEvalPath T t =
        MvPolynomial.constantCoeff (LemmaFour.phpPathQueries T (zeroEvalPath T) t)
  | 0, .leaf _, t => t.elim0
  | _ + 1, .query g child, t => by
      refine Fin.cases ?_ (fun j => ?_) t
      · simp [zeroEvalPath, LemmaFour.phpPathQueries]
      · simpa [zeroEvalPath, LemmaFour.phpPathQueries] using
          zeroEvalPath_eq_constantCoeff (child (MvPolynomial.constantCoeff g)) j

lemma applyPhpRestriction_eq_C_constantCoeff_of_vars {Fq : Type*} [CommRing Fq] {n m : ℕ}
    (ρ : LemmaFour.PhpRestriction n m) {g : MvPolynomial (LemmaFour.PhpVar n) Fq}
    {U : Finset (LemmaFour.PhpVar n)}
    (hVars : g.vars ⊆ U) (hZero : ∀ p ∈ U, LemmaFour.restrictedPhpVar Fq ρ p = 0) :
    LemmaFour.applyPhpRestriction Fq ρ g = MvPolynomial.C (MvPolynomial.constantCoeff g) := by
  dsimp only [LemmaFour.applyPhpRestriction]
  simpa [MvPolynomial.algebraMap_eq] using
    (MvPolynomial.aeval_eq_constantCoeff_of_vars (g := LemmaFour.restrictedPhpVar Fq ρ) (p := g)
      (fun p hp => hZero p (hVars hp)))

/-- Whenever `ρ` avoids `lab(zeroEvalPath T) ∈ D^ρ × R^ρ` and sends every variable in `U` to `0`,
**both** conditions of Krajíček's Equation (2) (`LemmaFour.krajicekChiEvent`) hold at
`(ρ, zeroEvalPath T)` (`d = 2, m ≥ 3`), using `LemmaFour.one_not_mem_restrictedPhpPcSubspace_degreeTwo`
from `TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions`. -/
theorem krajicekChiEvent_zeroEvalPath_of_avoid {Fq : Type*} [Field Fq] {n m e : ℕ}
    (hn : 1 ≤ n) (hm : 3 ≤ m) (T : LemmaFour.PhpSearchTree Fq n e)
    (U : Finset (LemmaFour.PhpVar n))
    (hVars : ∀ t : Fin e, (LemmaFour.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U)
    (ρ : LemmaFour.PhpRestriction n m)
    (hLabel : ¬ ((LemmaFour.phpTreeLabel T (zeroEvalPath T)).1 ∈ LemmaFour.livePigeons ρ ∧
      (LemmaFour.phpTreeLabel T (zeroEvalPath T)).2 ∈ LemmaFour.liveHoles ρ))
    (hZeroU : ∀ p ∈ U, LemmaFour.restrictedPhpVar Fq ρ p = 0) :
    LemmaFour.krajicekChiEvent 2 T ρ (zeroEvalPath T) := by
  refine ⟨hLabel, ?_⟩
  have hSub : LemmaFour.phpRestrictedPathSpan 2 ρ T (zeroEvalPath T) ≤
      (LemmaFour.phpPcSubspace Fq n 2).map (LemmaFour.applyPhpRestriction Fq ρ).toLinearMap := by
    dsimp only [LemmaFour.phpRestrictedPathSpan]
    rw [Submodule.map_sup]
    refine sup_le le_rfl ?_
    rw [LinearMap.map_span_le]
    rintro _ ⟨t, rfl⟩
    have hEqZero : (LemmaFour.applyPhpRestriction Fq ρ).toLinearMap
        (LemmaFour.phpPathEquations T (zeroEvalPath T) t) = 0 := by
      change LemmaFour.applyPhpRestriction Fq ρ (LemmaFour.phpPathQueries T (zeroEvalPath T) t -
        MvPolynomial.C (zeroEvalPath T t)) = 0
      rw [map_sub, applyPhpRestriction_eq_C_constantCoeff_of_vars ρ (hVars t) hZeroU,
        zeroEvalPath_eq_constantCoeff T t]
      simp [LemmaFour.applyPhpRestriction]
    rw [hEqZero]
    exact Submodule.zero_mem _
  intro hOneMem
  exact LemmaFour.one_not_mem_restrictedPhpPcSubspace_degreeTwo hn hm ρ (hSub hOneMem)

/-- **Zero-Evaluation-Path Counting Lower Bound in Krajíček's Equation (3) for Bounded-Support
`(2, e')`-Trees**: over every finite field `Fq` and `4 ≤ n` (`n_ρ = 2d = 4`), every adaptive search
tree `T : LemmaFour.PhpSearchTree Fq n e` whose zero-evaluation path touches variables in
`U ⊆ [n + 1] × [n]` satisfies
`card Res(n, 2) * ((n + 1) * n) ≤ card {(ρ, P) // χ(P, ρ) = 1} * ((n + 1) * n) +
  card Res(n, 2) * (20 + |U| * (n + 16))`. -/
theorem krajicekEquationThree_sparsePath_lower_bound {Fq : Type*} [Field Fq] [Fintype Fq]
    {n e : ℕ} (hn : 4 ≤ n) (T : LemmaFour.PhpSearchTree Fq n e)
    (U : Finset (LemmaFour.PhpVar n))
    (hVars : ∀ t : Fin e, (LemmaFour.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U)
    [DecidablePred (fun x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) =>
      LemmaFour.krajicekChiEvent 2 T x.1 x.2)] :
    Fintype.card (LemmaFour.PhpRestriction n 4) * ((n + 1) * n) ≤
      Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
          LemmaFour.krajicekChiEvent 2 T x.1 x.2 } * ((n + 1) * n) +
        Fintype.card (LemmaFour.PhpRestriction n 4) * (20 + U.card * (n + 16)) := by
  classical
  let P₀ := zeroEvalPath T
  let lbl := LemmaFour.phpTreeLabel T P₀
  let badLbl := (Finset.univ : Finset (LemmaFour.PhpRestriction n 4)).filter
    (fun ρ => lbl.1 ∈ LemmaFour.livePigeons ρ ∧ lbl.2 ∈ LemmaFour.liveHoles ρ)
  let badVar (p : LemmaFour.PhpVar n) :=
    (Finset.univ : Finset (LemmaFour.PhpRestriction n 4)).filter
      (fun ρ => LemmaFour.restrictedPhpVar Fq ρ p ≠ 0)
  let goodRho := (Finset.univ : Finset (LemmaFour.PhpRestriction n 4)).filter
    (fun ρ => LemmaFour.krajicekChiEvent 2 T ρ P₀)
  have hCover : (Finset.univ : Finset (LemmaFour.PhpRestriction n 4)) ⊆
      goodRho ∪ (badLbl ∪ U.biUnion badVar) := by
    intro ρ _
    by_cases hLbl : lbl.1 ∈ LemmaFour.livePigeons ρ ∧ lbl.2 ∈ LemmaFour.liveHoles ρ
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hLbl⟩))))
    · by_cases hEx : ∃ p ∈ U, LemmaFour.restrictedPhpVar Fq ρ p ≠ 0
      · rcases hEx with ⟨p, hpU, hpNe⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_biUnion.mpr ⟨p, hpU,
            Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hpNe⟩⟩))))
      · push Not at hEx
        have hChi := krajicekChiEvent_zeroEvalPath_of_avoid (by omega) (by omega) T U hVars ρ hLbl hEx
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hChi⟩))
  have hCardUniv : Fintype.card (LemmaFour.PhpRestriction n 4) ≤
      goodRho.card + badLbl.card + ∑ p ∈ U, (badVar p).card := by
    calc
      Fintype.card (LemmaFour.PhpRestriction n 4) =
          (Finset.univ : Finset (LemmaFour.PhpRestriction n 4)).card :=
        (Finset.card_univ).symm
      _ ≤ (goodRho ∪ (badLbl ∪ U.biUnion badVar)).card := Finset.card_le_card hCover
      _ ≤ goodRho.card + (badLbl ∪ U.biUnion badVar).card := Finset.card_union_le _ _
      _ ≤ goodRho.card + (badLbl.card + (U.biUnion badVar).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ goodRho.card + (badLbl.card + ∑ p ∈ U, (badVar p).card) :=
          Nat.add_le_add_left (Nat.add_le_add_left Finset.card_biUnion_le _) _
      _ = goodRho.card + badLbl.card + ∑ p ∈ U, (badVar p).card := by omega
  have hGoodLe : goodRho.card ≤
      Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
        LemmaFour.krajicekChiEvent 2 T x.1 x.2 } := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun (r : { ρ : LemmaFour.PhpRestriction n 4 // ρ ∈ goodRho }) =>
        (⟨(r.1, P₀), (Finset.mem_filter.mp r.2).2⟩ :
          { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
            LemmaFour.krajicekChiEvent 2 T x.1 x.2 }))
      (fun r₁ r₂ hEq => Subtype.ext (congrArg (fun z => z.1.1) hEq))
  have hBadLblMul : badLbl.card * ((n + 1) * n) =
      Fintype.card (LemmaFour.PhpRestriction n 4) * 20 := by
    simpa using LemmaFour.card_restrictions_livePair_mul (m := 4) hn lbl
  have hBadVarMul : (∑ p ∈ U, (badVar p).card) * ((n + 1) * n) =
      Fintype.card (LemmaFour.PhpRestriction n 4) * (U.card * (n + 16)) := by
    rw [Finset.sum_mul]
    have hEach : ∀ p ∈ U, (badVar p).card * ((n + 1) * n) =
        Fintype.card (LemmaFour.PhpRestriction n 4) * (n + 16) := by
      intro p _
      have hId := card_restrictions_nonzeroVar_mul Fq (m := 4) hn p
      have hArith : (n - 4) + (4 + 1) * 4 = n + 16 := by omega
      rwa [hArith] at hId
    rw [Finset.sum_congr rfl hEach]
    simp only [Finset.sum_const, smul_eq_mul]
    ring
  have hMul := Nat.mul_le_mul_right ((n + 1) * n) hCardUniv
  calc
    Fintype.card (LemmaFour.PhpRestriction n 4) * ((n + 1) * n)
      ≤ (goodRho.card + badLbl.card + ∑ p ∈ U, (badVar p).card) * ((n + 1) * n) := hMul
    _ = goodRho.card * ((n + 1) * n) + badLbl.card * ((n + 1) * n) +
          (∑ p ∈ U, (badVar p).card) * ((n + 1) * n) := by ring
    _ = goodRho.card * ((n + 1) * n) +
          Fintype.card (LemmaFour.PhpRestriction n 4) * (20 + U.card * (n + 16)) := by
        rw [hBadLblMul, hBadVarMul]; ring
    _ ≤ Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
            LemmaFour.krajicekChiEvent 2 T x.1 x.2 } * ((n + 1) * n) +
          Fintype.card (LemmaFour.PhpRestriction n 4) * (20 + U.card * (n + 16)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hGoodLe) _

/-- **Half-Mass Inverse-Polynomial Corollary (`Pr_{ρ, P}[χ(P, ρ) = 1] ≥ (1 / 2) * |Fq|^{-e}`)**
on `LemmaFour.PhpSearchTree` and `LemmaFour.krajicekChiEvent` whenever
`2 * (20 + |U| * (n + 16)) ≤ (n + 1) * n`. -/
theorem krajicekEquationThree_inversePoly_lower_bound {Fq : Type*} [Field Fq] [Fintype Fq]
    {n e : ℕ} (hn : 4 ≤ n) (T : LemmaFour.PhpSearchTree Fq n e)
    (U : Finset (LemmaFour.PhpVar n))
    (hVars : ∀ t : Fin e, (LemmaFour.phpPathQueries T (zeroEvalPath T) t).vars ⊆ U)
    (hSmall : 2 * (20 + U.card * (n + 16)) ≤ (n + 1) * n)
    [DecidablePred (fun x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) =>
      LemmaFour.krajicekChiEvent 2 T x.1 x.2)] :
    Fintype.card (LemmaFour.PhpRestriction n 4 × (Fin e → Fq)) ≤
      2 * (Fintype.card Fq) ^ e *
        Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
          LemmaFour.krajicekChiEvent 2 T x.1 x.2 } := by
  have hBase := krajicekEquationThree_sparsePath_lower_bound hn T U hVars
  have hPosNN : 0 < (n + 1) * n := by omega
  have hTwoGood : Fintype.card (LemmaFour.PhpRestriction n 4) ≤
      2 * Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
        LemmaFour.krajicekChiEvent 2 T x.1 x.2 } := by
    have hScaled : Fintype.card (LemmaFour.PhpRestriction n 4) * ((n + 1) * n) ≤
        (2 * Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
          LemmaFour.krajicekChiEvent 2 T x.1 x.2 }) * ((n + 1) * n) := by
      have hDouble := Nat.mul_le_mul_left 2 hBase
      have hCap := Nat.mul_le_mul_left (Fintype.card (LemmaFour.PhpRestriction n 4)) hSmall
      nlinarith
    exact Nat.le_of_mul_le_mul_right hScaled hPosNN
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    Fintype.card (LemmaFour.PhpRestriction n 4) * (Fintype.card Fq) ^ e
      ≤ (2 * Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
          LemmaFour.krajicekChiEvent 2 T x.1 x.2 }) * (Fintype.card Fq) ^ e :=
        Nat.mul_le_mul_right _ hTwoGood
    _ = 2 * (Fintype.card Fq) ^ e *
          Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
            LemmaFour.krajicekChiEvent 2 T x.1 x.2 } := by ring

/-! ## Section 3: Direct Instantiation on Existing `LemmaFour.readOnceColumnTree` -/

/-- Direct application of `krajicekEquationThree_inversePoly_lower_bound` together with the
existing `LemmaFour.readOnceColumnTree_krajicekEquationThree_uniform_upper_bound` from
`TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions`: whenever
`2 * (20 + e * (n + 16)) ≤ (n + 1) * n` (`4 ≤ n`, `e ≤ n + 1`), **every** leaf labeling `lab` of
`LemmaFour.readOnceColumnTree Fq he j₀ lab` satisfies the two-sided Equation (3) sandwich
`(1 / 2) * |Fq|^{-e} ≤ Pr_{ρ, P}[χ(P, ρ) = 1] ≤ |Fq|^{5 - e}` at `d = 2`. -/
theorem readOnceColumnTree_krajicekEquationThree_twoSided_degreeTwo
    {Fq : Type*} [Field Fq] [Fintype Fq] {n e : ℕ}
    (hn : 4 ≤ n) (he : e ≤ n + 1) (hSmall : 2 * (20 + e * (n + 16)) ≤ (n + 1) * n)
    (j₀ : Fin n) (lab : (Fin e → Fq) → LemmaFour.PhpVar n)
    [DecidablePred (fun x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) =>
      LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ lab) x.1 x.2)] :
    Fintype.card (LemmaFour.PhpRestriction n 4 × (Fin e → Fq)) ≤
        2 * (Fintype.card Fq) ^ e *
          Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
            LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ∧
      Fintype.card { x : LemmaFour.PhpRestriction n 4 × (Fin e → Fq) //
          LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ lab) x.1 x.2 } ≤
        Fintype.card (LemmaFour.PhpRestriction n 4) * (Fintype.card Fq) ^ 5 := by
  classical
  let U : Finset (LemmaFour.PhpVar n) :=
    (Finset.univ : Finset (Fin e)).image (fun t => ((⟨t.1, by omega⟩ : Fin (n + 1)), j₀))
  have hVars : ∀ t : Fin e,
      (LemmaFour.phpPathQueries (LemmaFour.readOnceColumnTree Fq he j₀ lab)
        (zeroEvalPath (LemmaFour.readOnceColumnTree Fq he j₀ lab)) t).vars ⊆ U := by
    intro t p hp
    rw [LemmaFour.readOnceColumnTree, LemmaFour.phpPathQueries_obliviousPhpTree,
      MvPolynomial.vars_X] at hp
    have hpEq : p = ((⟨t.1, by omega⟩ : Fin (n + 1)), j₀) :=
      Finset.mem_singleton.mp hp
    subst hpEq
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
  have hCardU : U.card ≤ e :=
    le_trans Finset.card_image_le (by simp [Fintype.card_fin])
  have hSmallU : 2 * (20 + U.card * (n + 16)) ≤ (n + 1) * n :=
    le_trans (Nat.mul_le_mul_left 2
      (Nat.add_le_add_left (Nat.mul_le_mul_right (n + 16) hCardU) 20)) hSmall
  exact ⟨krajicekEquationThree_inversePoly_lower_bound hn _ U hVars hSmallU,
    LemmaFour.readOnceColumnTree_krajicekEquationThree_uniform_upper_bound hn 2 he j₀ lab⟩

/-- Pointwise existence of a surviving erroneous path on `LemmaFour.readOnceColumnTree` with
constant leaf label `p₀` for **every** `ρ : LemmaFour.PhpRestriction n m` (`1 ≤ n, 3 ≤ m`) avoiding
`p₀ ∈ D^ρ × R^ρ`, evaluated via `LemmaFour.explicitDegreeTwoPhpDesign` from
`TruthMines.PvsNPBarriers.KrajicekLemmaFourObstructions`. -/
theorem readOnceColumnTree_exists_survivingErrorPath_degreeTwo {Fq : Type*} [Field Fq]
    {n m e : ℕ} (hn : 1 ≤ n) (hm : 3 ≤ m) (he : e ≤ n + 1) (j₀ : Fin n)
    (p₀ : LemmaFour.PhpVar n) (ρ : LemmaFour.PhpRestriction n m)
    (hLabel : ¬ (p₀.1 ∈ LemmaFour.livePigeons ρ ∧ p₀.2 ∈ LemmaFour.liveHoles ρ)) :
    ∃ P : Fin e → Fq,
      LemmaFour.krajicekChiEvent 2 (LemmaFour.readOnceColumnTree Fq he j₀ (fun _ => p₀)) ρ P := by
  rcases LemmaFour.exists_three_distinct_liveHoles hm ρ with
    ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, h₀₁, h₀₂, h₁₂⟩
  let L := LemmaFour.explicitDegreeTwoPhpDesign Fq ρ h₀ h₁ h₂
  let P : Fin e → Fq := fun t =>
    L (LemmaFour.applyPhpRestriction Fq ρ (MvPolynomial.X ((⟨t.1, by omega⟩ : Fin (n + 1)), j₀)))
  refine ⟨P, ?_, ?_⟩
  · simpa [LemmaFour.readOnceColumnTree, LemmaFour.phpTreeLabel_obliviousPhpTree] using hLabel
  · intro hOneMem
    have hVanish : ∀ v ∈ LemmaFour.phpRestrictedPathSpan 2 ρ
        (LemmaFour.readOnceColumnTree Fq he j₀ (fun _ => p₀)) P, L v = 0 := by
      intro v hv
      dsimp only [LemmaFour.phpRestrictedPathSpan] at hv
      rw [Submodule.map_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rw [map_add,
        LemmaFour.explicitDegreeTwoPhpDesign_vanishes_on_restrictedPc hn ρ
          hh₀ hh₁ hh₂ h₀₁ h₀₂ h₁₂ hv₁,
        zero_add]
      rw [← LinearMap.mem_ker]
      have hSubKer : (Submodule.span Fq
          (Set.range (LemmaFour.phpPathEquations
            (LemmaFour.readOnceColumnTree Fq he j₀ (fun _ => p₀)) P))).map
          (LemmaFour.applyPhpRestriction Fq ρ).toLinearMap ≤ LinearMap.ker L := by
        rw [LinearMap.map_span_le]
        rintro _ ⟨t, rfl⟩
        rw [LinearMap.mem_ker]
        change L (LemmaFour.applyPhpRestriction Fq ρ
          (LemmaFour.phpPathEquations
            (LemmaFour.readOnceColumnTree Fq he j₀ (fun _ => p₀)) P t)) = 0
        dsimp only [LemmaFour.phpPathEquations, LemmaFour.readOnceColumnTree]
        rw [LemmaFour.phpPathQueries_obliviousPhpTree, map_sub, map_sub]
        have hApplyC : LemmaFour.applyPhpRestriction Fq ρ (MvPolynomial.C (P t)) =
            MvPolynomial.C (P t) := by
          simp [LemmaFour.applyPhpRestriction]
        have hLC : L (MvPolynomial.C (P t)) = P t := by
          have hEq : (MvPolynomial.C (P t) : MvPolynomial (LemmaFour.PhpVar n) Fq) = P t • 1 := by
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
          rw [hEq, map_smul, smul_eq_mul, LemmaFour.explicitDegreeTwoPhpDesign_one, mul_one]
        rw [hApplyC, hLC]
        exact sub_self (P t)
      exact hSubKer hv₂
    have hZero := hVanish 1 hOneMem
    rw [LemmaFour.explicitDegreeTwoPhpDesign_one] at hZero
    exact one_ne_zero hZero

end TruthMines.PvsNPBarriers
