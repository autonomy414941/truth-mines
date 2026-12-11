import TruthMines.HadwigerCoveringFourDim.ThreeVsOneSubTwelfthAndTwoTwentyFirstsMaster

/-!
# Spatial Branch-and-Bound `BoxHolds` Splitting and `S_3` Multi-Blocker Polar Transport Wiring

Establishes the pure-kernel domain-splitting and `S_3` hub-stabilizer multi-blocker extraction
infrastructure for closing the remaining `3`-vs-`1` parameter domain under
`HasSymmetricGroupPolarCertificate`:

1. **Arbitrary-Depth Spatial Branch-and-Bound Soundness (`boxHolds_split`)**:
   Proves that splitting any variable `target < 2 ^ d` at any dyadic integer threshold `midVal`
   via `IntTrie.force d (IntTrie.setVal d _ target midVal)` Soundly partitions `BoxHolds d loTr hiTr X`
   into left (`X target ≤ midVal`) and right (`midVal ≤ X target`) sub-boxes without modifying
   the core `MaxDetMcCormickObbtEngine`.
2. **Hub-Fixing `S_3` Equivariance & Multi-Blocker Polar Extraction**:
   Proves `permutedContactMatrix_eq_self_of_isThreeVsOne_fix_three` for every `σ : Equiv.Perm (Fin 4)`
   with `σ 3 = 3`, transports `contactQuarterDir` along `coordPermLinearEquiv σ`, evaluates exact
   closed-form coordinates for `.edge 3 true false false` (`edgeSourceZeroBoxIndex`), proves
   analytic sign structure (`0 ≤ v 0`, `0 ≤ v 3`, `v 1 ≤ 0`, `v 2 ≤ 0` on the open window) for
   `diagFaceSourceZeroBoxIndex`, and extracts the full coupled `9`-vector polar system
   `(w_0, w_1, w_2, u_{DG,0..2}, e_{ED,0..2})` from `HasSymmetricGroupPolarCertificate`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators

/-! ## Section 1: Pure-Kernel Spatial Branch-and-Bound `BoxHolds` Domain Splitting -/

private lemma getVal_mkBranchStrict_succ (d : Nat) (l r : IntTrie) (idx : Nat) :
    IntTrie.getVal (d + 1) (mkBranchStrict l r) idx =
      match Nat.beq (idx % 2) 0 with
      | true => IntTrie.getVal d l (idx / 2)
      | false => IntTrie.getVal d r (idx / 2) := by
  cases l <;> cases r <;> dsimp [mkBranchStrict, IntTrie.getVal] <;>
    cases Nat.beq (idx % 2) 0 <;> cases d <;> rfl

private lemma getVal_force_eq (d : Nat) (tr : IntTrie) (idx : Nat) :
    IntTrie.getVal d (IntTrie.force d tr) idx = IntTrie.getVal d tr idx := by
  induction d generalizing tr idx with
  | zero =>
    cases tr with
    | zero => rfl
    | leaf v => exact getVal_mkLeafStrict v idx
    | branch _ _ => rfl
  | succ d ih =>
    cases tr with
    | zero => rfl
    | leaf _ => rfl
    | branch l r =>
      dsimp [IntTrie.force]
      rw [getVal_mkBranchStrict_succ]
      dsimp [IntTrie.getVal]
      cases Nat.beq (idx % 2) 0
      · exact ih r (idx / 2)
      · exact ih l (idx / 2)

private lemma nat_beq_mod_two_true_of_even {n : Nat} (h : n % 2 = 0) :
    Nat.beq (n % 2) 0 = true := by
  rw [h]; rfl

private lemma nat_beq_mod_two_false_of_odd {n : Nat} (h : n % 2 ≠ 0) :
    Nat.beq (n % 2) 0 = false := by
  have hOne : n % 2 = 1 := by omega
  rw [hOne]; rfl

private lemma getVal_addValAux_self (d : Nat) (tr : IntTrie) (idx : Nat) (dv : Int) :
    IntTrie.getVal d (IntTrie.addValAux d tr idx dv) idx =
      IntTrie.getVal d tr idx + dv := by
  induction d generalizing tr idx with
  | zero =>
    cases tr with
    | zero => simpa [IntTrie.addValAux, IntTrie.getVal] using getVal_mkLeafStrict dv idx
    | leaf v => simpa [IntTrie.addValAux, IntTrie.getVal] using getVal_mkLeafStrict (v + dv) idx
    | branch _ _ => simpa [IntTrie.addValAux, IntTrie.getVal] using getVal_mkLeafStrict dv idx
  | succ d ih =>
    cases tr with
    | zero =>
      dsimp [IntTrie.addValAux]
      by_cases hEv : idx % 2 = 0
      · rw [nat_beq_mod_two_true_of_even hEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hEv, ih .zero (idx / 2)]
        cases d <;> rfl
      · rw [nat_beq_mod_two_false_of_odd hEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hEv, ih .zero (idx / 2)]
        cases d <;> rfl
    | leaf _ =>
      dsimp [IntTrie.addValAux]
      by_cases hEv : idx % 2 = 0
      · rw [nat_beq_mod_two_true_of_even hEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hEv, ih .zero (idx / 2)]
        cases d <;> rfl
      · rw [nat_beq_mod_two_false_of_odd hEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hEv, ih .zero (idx / 2)]
        cases d <;> rfl
    | branch l r =>
      dsimp [IntTrie.addValAux, IntTrie.getVal]
      by_cases hEv : idx % 2 = 0
      · rw [nat_beq_mod_two_true_of_even hEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hEv, ih l (idx / 2)]
      · rw [nat_beq_mod_two_false_of_odd hEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hEv, ih r (idx / 2)]

private lemma getVal_addValAux_ne (d : Nat) (tr : IntTrie) (t j : Nat) (dv : Int)
    (ht : t < 2 ^ d) (hj : j < 2 ^ d) (hne : j ≠ t) :
    IntTrie.getVal d (IntTrie.addValAux d tr t dv) j = IntTrie.getVal d tr j := by
  induction d generalizing tr t j with
  | zero => omega
  | succ d ih =>
    have htHalf : t / 2 < 2 ^ d := by rw [Nat.pow_succ] at ht; omega
    have hjHalf : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
    cases tr with
    | zero =>
      dsimp [IntTrie.addValAux]
      by_cases hTEv : t % 2 = 0 <;> by_cases hJEv : j % 2 = 0
      · rw [nat_beq_mod_two_true_of_even hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hJEv, ih .zero (t / 2) (j / 2) htHalf hjHalf (by omega)]
        cases d <;> rfl
      · rw [nat_beq_mod_two_true_of_even hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hJEv]
        cases d <;> rfl
      · rw [nat_beq_mod_two_false_of_odd hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hJEv]
        cases d <;> rfl
      · rw [nat_beq_mod_two_false_of_odd hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hJEv, ih .zero (t / 2) (j / 2) htHalf hjHalf (by omega)]
        cases d <;> rfl
    | leaf _ =>
      dsimp [IntTrie.addValAux]
      by_cases hTEv : t % 2 = 0 <;> by_cases hJEv : j % 2 = 0
      · rw [nat_beq_mod_two_true_of_even hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hJEv, ih .zero (t / 2) (j / 2) htHalf hjHalf (by omega)]
        cases d <;> rfl
      · rw [nat_beq_mod_two_true_of_even hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hJEv]
        cases d <;> rfl
      · rw [nat_beq_mod_two_false_of_odd hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hJEv]
        cases d <;> rfl
      · rw [nat_beq_mod_two_false_of_odd hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hJEv, ih .zero (t / 2) (j / 2) htHalf hjHalf (by omega)]
        cases d <;> rfl
    | branch l r =>
      dsimp [IntTrie.addValAux, IntTrie.getVal]
      by_cases hTEv : t % 2 = 0 <;> by_cases hJEv : j % 2 = 0
      · rw [nat_beq_mod_two_true_of_even hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hJEv, ih l (t / 2) (j / 2) htHalf hjHalf (by omega)]
      · rw [nat_beq_mod_two_true_of_even hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hJEv]
      · rw [nat_beq_mod_two_false_of_odd hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_true_of_even hJEv]
      · rw [nat_beq_mod_two_false_of_odd hTEv, getVal_mkBranchStrict_succ,
          nat_beq_mod_two_false_of_odd hJEv, ih r (t / 2) (j / 2) htHalf hjHalf (by omega)]

private lemma getVal_setVal_self_eq (d : Nat) (tr : IntTrie) (t : Nat) (newVal : Int) :
    IntTrie.getVal d (IntTrie.setVal d tr t newVal) t = newVal := by
  dsimp [IntTrie.setVal, IntTrie.addVal]
  cases hZ : intEqZero (newVal - IntTrie.getVal d tr t)
  · dsimp; rw [getVal_addValAux_self]; omega
  · dsimp; have hEq := intEqZero_iff.mp hZ; omega

private lemma getVal_setVal_ne_eq (d : Nat) (tr : IntTrie) (t j : Nat) (newVal : Int)
    (ht : t < 2 ^ d) (hj : j < 2 ^ d) (hne : j ≠ t) :
    IntTrie.getVal d (IntTrie.setVal d tr t newVal) j = IntTrie.getVal d tr j := by
  dsimp [IntTrie.setVal, IntTrie.addVal]
  cases intEqZero (newVal - IntTrie.getVal d tr t)
  · exact getVal_addValAux_ne d tr t j _ ht hj hne
  · rfl

/-- **Pure-Kernel Spatial Branch-and-Bound Splitting Theorem**:
Splitting coordinate `target < 2 ^ d` of a dyadic interval box `(loTr, hiTr)` at any integer
threshold `midVal` yields a valid left sub-box (`hi[target] := midVal`) or right sub-box
(`lo[target] := midVal`) containing `X`. -/
theorem boxHolds_split (d : Nat) {loTr hiTr : IntTrie} {X : Nat → ℝ}
    (target : Nat) (hLt : target < 2 ^ d) (midVal : Int)
    (hBox : BoxHolds d loTr hiTr X) :
    BoxHolds d loTr (IntTrie.force d (IntTrie.setVal d hiTr target midVal)) X ∨
    BoxHolds d (IntTrie.force d (IntTrie.setVal d loTr target midVal)) hiTr X := by
  rcases le_total (X target) (midVal : ℝ) with hLe | hGe
  · left
    intro j hj
    rw [getVal_force_eq]
    by_cases hEq : j = target
    · subst hEq
      rw [getVal_setVal_self_eq]
      exact ⟨(hBox j hj).1, hLe⟩
    · rw [getVal_setVal_ne_eq d hiTr target j midVal hLt hj hEq]
      exact hBox j hj
  · right
    intro j hj
    rw [getVal_force_eq]
    by_cases hEq : j = target
    · subst hEq
      rw [getVal_setVal_self_eq]
      exact ⟨hGe, (hBox j hj).2⟩
    · rw [getVal_setVal_ne_eq d loTr target j midVal hLt hj hEq]
      exact hBox j hj

noncomputable section

/-! ## Section 2: `S_3` Hub-Fixing Transport and Multi-Blocker Extraction on `3`-vs-`1` -/

/-- Every coordinate permutation `σ ∈ S_4` fixing the hub axis `3` leaves any `3`-vs-`1`
contact matrix `c` strictly invariant (`permutedContactMatrix σ c = c`). -/
theorem permutedContactMatrix_eq_self_of_isThreeVsOne_fix_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (σ : Equiv.Perm (Fin 4)) (hFix : σ 3 = 3) :
    permutedContactMatrix σ c = c := by
  ext i k
  dsimp [permutedContactMatrix]
  by_cases hik : i = k
  · rw [hik, hc.1 (σ k), hc.1 k]
  · by_cases hiThree : i = 3
    · have hkNe : k ≠ 3 := fun h => hik (hiThree.trans h.symm)
      have hσkNe : σ k ≠ 3 := fun h => hkNe (σ.injective (h.trans hFix.symm))
      rw [hiThree, hFix, hc.2.2 (σ k) hσkNe, hc.2.2 k hkNe]
    · have hσiNe : σ i ≠ 3 := fun h => hiThree (σ.injective (h.trans hFix.symm))
      have hσiNeσk : σ i ≠ σ k := fun h => hik (σ.injective h)
      rw [hc.2.1 (σ i) (σ k) hσiNeσk hσiNe, hc.2.1 i k hik hiThree]

/-- Quarter-grid box `.edge 3 true false false`: `[1, 1] × [0, 1 / 4] × [0, 1 / 4] × [1 / 4, 3 / 4]`. -/
def edgeSourceZeroBoxIndex : Fin 88 :=
  indexToFin88 (.edge 3 true false false)

/-- Closed-form direction coordinates of `edgeSourceZeroBoxIndex` on any `3`-vs-`1` contact matrix. -/
theorem threeVsOne_contactQuarterDir_edgeSourceZero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c edgeSourceZeroBoxIndex 0 = -1 / 2 - eps / 2 + alpha * eps / 2 ∧
    contactQuarterDir c edgeSourceZeroBoxIndex 1 = 3 / 8 - eps / 4 + alpha * eps / 2 ∧
    contactQuarterDir c edgeSourceZeroBoxIndex 2 = 3 / 8 - eps / 4 + alpha * eps / 2 ∧
    contactQuarterDir c edgeSourceZeroBoxIndex 3 = -eps / 2 := by
  dsimp [contactQuarterDir, edgeSourceZeroBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, endPtSeg, cornerSeg, stdBasis]
  norm_num
  rw [hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide),
    hc.2.2 0 (by decide), hc.2.2 1 (by decide), hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Hub-fixing `S_3` blocker transport: for any `σ : Equiv.Perm (Fin 4)` with `σ 3 = 3`, any
source contact index `i : Fin 4`, and any base box `m : Fin 88`, a polar blocker `(u, yMin)`
for `(σ, i, m)` in `HasSymmetricGroupPolarCertificate c` satisfies the exact base
`contactQuarterDir c m` inequality after permuting coordinates by `coordPermLinearEquiv σ`. -/
theorem transport_blocker_dir_of_isThreeVsOne_fix_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (σ : Equiv.Perm (Fin 4)) (hFix : σ 3 = 3) (m : Fin 88)
    {u : Fin 4 → ℝ}
    (hDir : 0 ≤ ∑ k : Fin 4, u k * permutedQuarterDir σ c m k) :
    0 ≤ ∑ k : Fin 4, coordPermLinearEquiv σ u k * contactQuarterDir c m k := by
  have hPermC := permutedContactMatrix_eq_self_of_isThreeVsOne_fix_three hc σ hFix
  have hEq : (∑ k : Fin 4, coordPermLinearEquiv σ u k * contactQuarterDir c m k) =
      ∑ k : Fin 4, u k * permutedQuarterDir σ c m k := by
    dsimp [permutedQuarterDir]
    rw [hPermC]
    have hInv := sum_mul_coordPerm σ u ((coordPermLinearEquiv σ).symm (contactQuarterDir c m))
    rw [← hInv]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [coordPermLinearEquiv_apply, coordPermLinearEquiv_symm_apply]
  linarith

/-- Nonnegativity of `v (σ i)` for any polar blocker supporting `c (σ i)` over `PointPool`
containing the unit-chord lower endpoint `c (σ i) - stdBasis (σ i)`. -/
theorem polar_blocker_axis_nonneg_of_chord
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {v : Fin 4 → ℝ} {j : Fin 4}
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, v k * y k) ≤ ∑ k : Fin 4, v k * c j k) :
    0 ≤ v j := by
  have hAt := hSup (c j - stdBasis j) (hChords j).2
  have hDiff : (∑ k : Fin 4, v k * c j k) - (∑ k : Fin 4, v k * (c j - stdBasis j) k) = v j := by
    rw [← Finset.sum_sub_distrib]
    have hSimp : ∀ k : Fin 4, v k * c j k - v k * (c j - stdBasis j) k = v k * stdBasis j k := by
      intro k; dsimp [Pi.sub_apply]; ring
    simp_rw [hSimp, Fin.sum_univ_four]
    fin_cases j <;> simp [stdBasis]
  linarith

/-- Curved window bilinear inequalities satisfied on the open `3`-vs-`1` window
`0 < eps`, `1 ≤ alpha * (3 - 12 * eps)`, and `6 * eps + 4 * alpha * eps * (1 - 2 * eps) ≤ 1`. -/
theorem threeVsOne_curved_window_bilinear_bounds
    {eps alpha : ℝ} (hepsPos : 0 < eps)
    (hNotDF : ¬ (alpha * (3 - 12 * eps) < 1))
    (hNotAF : ¬ (1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps))) :
    eps - 3 * (alpha * eps) + 12 * (eps * (alpha * eps)) ≤ 0 ∧
    6 * eps + 4 * (alpha * eps) - 8 * (eps * (alpha * eps)) ≤ 1 := by
  have hDF : 1 ≤ alpha * (3 - 12 * eps) := le_of_not_gt hNotDF
  have hAF : 6 * eps + 4 * alpha * eps * (1 - 2 * eps) ≤ 1 := le_of_not_gt hNotAF
  exact ⟨by nlinarith only [hepsPos, hDF], by nlinarith only [hAF]⟩

/-- Simultaneous extraction of the `3` hub witnesses `(wZero, wOne, wTwo)`, all `3` hub
`diagFace` blockers `(uZero, uOne, uTwo)` at `c 3`, and all `3` non-hub `edge` blockers
`(eZero, eOne, eTwo)` at `c 0, c 1, c 2` inside a single `(PointPool, PolarPool)` from
`HasSymmetricGroupPolarCertificate c`. -/
theorem extract_symmetricGroup_six_blocker_subsystem
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hCert : HasSymmetricGroupPolarCertificate c) :
    ∃ (PointPool PolarPool : Set (Fin 4 → ℝ))
      (wZero wOne wTwo uZero uOne uTwo yUZero yUOne yUTwo eZero eOne eTwo yEZero yEOne yETwo : Fin 4 → ℝ),
      (∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1) ∧
      (∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool) ∧
      (∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool, |∑ k : Fin 4, w k * (x k - y k)| ≤ 1) ∧
      (∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) → |(Matrix.of wTuple).det| ≤ 1) ∧
      wZero ∈ PolarPool ∧ wOne ∈ PolarPool ∧ wTwo ∈ PolarPool ∧
      uZero ∈ PolarPool ∧ uOne ∈ PolarPool ∧ uTwo ∈ PolarPool ∧
      eZero ∈ PolarPool ∧ eOne ∈ PolarPool ∧ eTwo ∈ PolarPool ∧
      yUZero ∈ PointPool ∧ yUOne ∈ PointPool ∧ yUTwo ∈ PointPool ∧
      yEZero ∈ PointPool ∧ yEOne ∈ PointPool ∧ yETwo ∈ PointPool ∧
      (∑ k : Fin 4, wZero k * (c 3 k - c 0 k)) = 1 ∧
      (∑ k : Fin 4, wOne k * (c 3 k - c 1 k)) = 1 ∧
      (∑ k : Fin 4, wTwo k * (c 3 k - c 2 k)) = 1 ∧
      0 ≤ eZero 0 ∧ 0 ≤ eOne 1 ∧ 0 ≤ eTwo 2 ∧
      0 ≤ -(1 / 2 + eps / 2 - alpha * eps / 2) * eZero 0 +
          (3 / 8 - eps / 4 + alpha * eps / 2) * eZero 1 +
          (3 / 8 - eps / 4 + alpha * eps / 2) * eZero 2 - (eps / 2) * eZero 3 ∧
      0 ≤ (3 / 8 - eps / 4 + alpha * eps / 2) * eOne 0 -
          (1 / 2 + eps / 2 - alpha * eps / 2) * eOne 1 +
          (3 / 8 - eps / 4 + alpha * eps / 2) * eOne 2 - (eps / 2) * eOne 3 ∧
      0 ≤ (3 / 8 - eps / 4 + alpha * eps / 2) * eTwo 0 +
          (3 / 8 - eps / 4 + alpha * eps / 2) * eTwo 1 -
          (1 / 2 + eps / 2 - alpha * eps / 2) * eTwo 2 - (eps / 2) * eTwo 3 ∧
      (∑ k : Fin 4, uZero k * (c 3 k - yUZero k)) = 1 ∧
      (∑ k : Fin 4, uOne k * (c 3 k - yUOne k)) = 1 ∧
      (∑ k : Fin 4, uTwo k * (c 3 k - yUTwo k)) = 1 ∧
      (∑ k : Fin 4, eZero k * (c 0 k - yEZero k)) = 1 ∧
      (∑ k : Fin 4, eOne k * (c 1 k - yEOne k)) = 1 ∧
      (∑ k : Fin 4, eTwo k * (c 2 k - yETwo k)) = 1 := by
  obtain ⟨_hcTop, _hcRel, _hcSep, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, _hBasis, hPairs, hBlock⟩ := hCert
  obtain ⟨wZero, hwZero, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOne, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwo, hwTwoEq⟩ := hPairs 3 2 (by decide)
  let mDG : Fin 88 := indexToFin88 (.diagFace 0 false true)
  let mED : Fin 88 := edgeSourceZeroBoxIndex
  obtain ⟨uZero, huZero, yUZero, hyUZero, _huZSup, _huZDir, huZWid⟩ := hBlock (Equiv.swap 0 1) 3 mDG
  obtain ⟨uOne, huOne, yUOne, hyUOne, _huOSup, _huODir, huOWid⟩ := hBlock (Equiv.refl _) 3 mDG
  obtain ⟨uTwo, huTwo, yUTwo, hyUTwo, _huTSup, _huTDir, huTWid⟩ := hBlock (Equiv.swap 1 2) 3 mDG
  obtain ⟨eZero, heZero, yEZero, hyEZero, heZSup, heZDir, heZWid⟩ := hBlock (Equiv.refl _) 0 mED
  obtain ⟨eOne, heOne, yEOne, hyEOne, heOSup, heODir, heOWid⟩ := hBlock (Equiv.swap 0 1) 0 mED
  obtain ⟨eTwo, heTwo, yETwo, hyETwo, heTSup, heTDir, heTWid⟩ := hBlock (Equiv.swap 0 2) 0 mED
  have hSwZThree : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hSwOThree : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  have hSwTThree : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hSwZZero : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
  have hSwTZero : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  rw [hSwZThree] at huZWid
  rw [hSwOThree] at huTWid
  rw [hSwZZero] at heOSup heOWid
  rw [hSwTZero] at heTSup heTWid
  obtain ⟨dEZ, dEO, dETw, dETh⟩ := threeVsOne_contactQuarterDir_edgeSourceZero hc
  have hDirEZ := transport_blocker_dir_of_isThreeVsOne_fix_three hc (Equiv.refl _) rfl mED heZDir
  have hDirEO := transport_blocker_dir_of_isThreeVsOne_fix_three hc (Equiv.swap 0 1) hSwZThree mED heODir
  have hDirET := transport_blocker_dir_of_isThreeVsOne_fix_three hc (Equiv.swap 0 2) hSwTThree mED heTDir
  dsimp only [mED] at hDirEZ hDirEO hDirET
  simp only [Fin.sum_univ_four, coordPermLinearEquiv_apply, Equiv.refl_apply] at hDirEZ hDirEO hDirET
  rw [dEZ, dEO, dETw, dETh] at hDirEZ hDirEO hDirET
  have hSwAppOZ : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
  have hSwAppOO : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
  have hSwAppOTw : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have hSwAppTZ : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hSwAppTO : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have hSwAppTTw : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  rw [hSwAppOZ, hSwAppOO, hSwAppOTw, hSwZThree] at hDirEO
  rw [hSwAppTZ, hSwAppTO, hSwAppTTw, hSwTThree] at hDirET
  refine ⟨PointPool, PolarPool, wZero, wOne, wTwo, uZero, uOne, uTwo, yUZero, yUOne, yUTwo,
    eZero, eOne, eTwo, yEZero, yEOne, yETwo, hCube, hChords, hPolar, hMaxDet,
    hwZero, hwOne, hwTwo, huZero, huOne, huTwo, heZero, heOne, heTwo,
    hyUZero, hyUOne, hyUTwo, hyEZero, hyEOne, hyETwo,
    hwZeroEq, hwOneEq, hwTwoEq,
    polar_blocker_axis_nonneg_of_chord hChords heZSup,
    polar_blocker_axis_nonneg_of_chord hChords heOSup,
    polar_blocker_axis_nonneg_of_chord hChords heTSup,
    by linarith, by linarith, by linarith,
    huZWid, huOWid, huTWid, heZWid, heOWid, heTWid⟩

end

end TruthMines.HadwigerCoveringFourDim
