import TruthMines.KrzyzEighthExact.LaurentSosAndInterpolation
import TruthMines.KrzyzEighthExact.ThreeAtomSosOuterAndTree

/-!
# Pure-Kernel Exclusion of Three-Atom Deficient Support (`N = 3`)

Bridges the Mathlib-free integer certificate checker and kernel-verified tables in
`ThreeAtomCertificateChecker`, `ThreeAtomSosZeroFirst`, `ThreeAtomSosMidFirst`, and
`ThreeAtomSosOuterAndTree` to the analytic Laurent sum-of-squares, `B_2` second-derivative
polynomial-completion, and slab-constrained multilinear `C^2` interpolation theorems in
`TruthMines.KrzyzEighthExact.LaurentSosAndInterpolation`:

* `three_atom_subdiv_tree_exists`: constructs a valid `SubdivTree 3` on `[0, 25 / 8]^3` with
  bound `< 7357 / 10000` purely from `threeAtomBisectionCert_valid`, `allB2MonotoneChain_valid`,
  the four `B_2` interval-band theorems, and the thirty-six Laurent SOS vertex-band theorems,
  without unfolding the underlying certificate literals.
* `three_atom_deficient_support_lt`: proves unconditionally in Lean 4's kernel that every
  three-atom Herglotz configuration (`cfg.N = 3`) satisfying the stationary mass bounds
  `∀ j, 1 / 8 ≤ cfg.mass j` and `8 / 3 ≤ ∑ j, cfg.mass j` obeys
  `‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1` (in fact `< 7357 / 10000 < 2 / e`).
* `krzyz_eighth_of_four_to_seven_trees`: reduces `KrzyzEighthBoundProp` unconditionally in Lean's
  kernel to deficient atom counts `4 ≤ N ≤ 7` (`N = 1, 2, 3, 8`, `N ≥ 9`, and non-atomic Herglotz
  measures are all discharged inside Lean 4's kernel).
-/

set_option autoImplicit false

open scoped BigOperators
open TruthMines.KrzyzUniformBound

namespace TruthMines.KrzyzEighthExact

open ThreeAtomCert

/-! ## Section 1: Arithmetic Equivalences, Strictness Wrappers, and Exact Floor/Ceiling Division -/

private lemma three_mulLo_eq (a b : ℕ) : ThreeAtomCert.mulLo a b = mulLo30 a b := rfl

private lemma three_mulHi_eq (a b : ℕ) : ThreeAtomCert.mulHi a b = mulHi30 a b := rfl

private lemma three_powLoAux_eq : ∀ (fuel m : ℕ), ThreeAtomCert.powLoAux fuel m = powLo30Aux fuel m
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | fuel + 1, m + 1 => by
      simp only [ThreeAtomCert.powLoAux, powLo30Aux, three_powLoAux_eq fuel ((m + 1) / 2),
        three_mulLo_eq, ThreeAtomCert.eloBase, eloBase30]

private lemma three_powHiAux_eq : ∀ (fuel m : ℕ), ThreeAtomCert.powHiAux fuel m = powHi30Aux fuel m
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | fuel + 1, m + 1 => by
      simp only [ThreeAtomCert.powHiAux, powHi30Aux, three_powHiAux_eq fuel ((m + 1) / 2),
        three_mulHi_eq, ThreeAtomCert.ehiBase, ehiBase30]

private lemma three_powLo_eq (m : ℕ) : ThreeAtomCert.powLo m = powLo30 m :=
  three_powLoAux_eq 20 m

private lemma three_powHi_eq (m : ℕ) : ThreeAtomCert.powHi m = powHi30 m :=
  three_powHiAux_eq 20 m

private lemma three_factNat_eq : ∀ k : ℕ, ThreeAtomCert.factNat k = Nat.factorial k
  | 0 => rfl
  | k + 1 => by simp [ThreeAtomCert.factNat, Nat.factorial_succ, three_factNat_eq k]

private lemma three_pIntScaled_eq :
    ∀ (k : ℕ) (m : ℤ), ThreeAtomCert.pIntScaled k m = pIntScaled k m := by
  intro k m
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | n
    · rfl
    · rfl
    · simp only [ThreeAtomCert.pIntScaled, pIntScaled, ih (n + 1) (by omega), ih n (by omega)]
      rfl

private lemma three_pIntEight_eq (k : ℕ) (m : ℤ) :
    ThreeAtomCert.pIntEight k m = pInt8 k m := by
  simp only [ThreeAtomCert.pIntEight, pInt8, three_factNat_eq, three_pIntScaled_eq]
  rfl

private lemma three_sumPrefix_eq :
    ∀ (k : ℕ) (f g : ℕ → ℤ), (∀ j < k, f j = g j) →
      ThreeAtomCert.sumPrefix k f = sumPrefix k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, hfg => by
      simp only [ThreeAtomCert.sumPrefix, sumPrefix]
      rw [three_sumPrefix_eq k f g (fun j hj => hfg j (Nat.lt_succ_of_lt hj)),
        hfg k (Nat.lt_succ_self k)]

private lemma three_dIntEight_eq :
    ∀ (l k : ℕ) (m : ℤ), ThreeAtomCert.dIntEight l k m = dInt8 l k m
  | 0, k, m => three_pIntEight_eq k m
  | l + 1, k, m => by
      simp only [ThreeAtomCert.dIntEight, dInt8, three_dIntEight_eq l k m]
      congr 2
      exact three_sumPrefix_eq k _ _ (fun j _ => three_dIntEight_eq l j m)

private lemma intAbs_cast (x : ℤ) : (ThreeAtomCert.intAbs x : ℝ) = |(x : ℝ)| := by
  unfold ThreeAtomCert.intAbs
  split_ifs with h
  · have hr : (x : ℝ) < 0 := by exact_mod_cast h
    rw [Int.cast_neg, abs_of_neg hr]
  · push Not at h
    have hr : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hr]

private lemma intMax_eq (a b : ℤ) : ThreeAtomCert.intMax a b = max a b := by
  unfold ThreeAtomCert.intMax
  split_ifs with h
  · exact (max_eq_right h).symm
  · push Not at h
    exact (max_eq_left h.le).symm

private lemma intMax_cast (a b : ℤ) :
    (ThreeAtomCert.intMax a b : ℝ) = max (a : ℝ) (b : ℝ) := by
  rw [intMax_eq]
  exact Int.cast_max

private lemma withStrictNat_eq {α : Type} (n : ℕ) (k : ℕ → α) :
    ThreeAtomCert.withStrictNat n k = k n := by
  cases n <;> rfl

private lemma revForceIntList_eq :
    ∀ (xs acc : List ℤ), ThreeAtomCert.revForceIntList xs acc = List.reverseAux xs acc
  | [], _acc => rfl
  | Int.ofNat 0 :: xs, acc => revForceIntList_eq xs (Int.ofNat 0 :: acc)
  | Int.ofNat (m + 1) :: xs, acc => revForceIntList_eq xs (Int.ofNat (m + 1) :: acc)
  | Int.negSucc 0 :: xs, acc => revForceIntList_eq xs (Int.negSucc 0 :: acc)
  | Int.negSucc (m + 1) :: xs, acc => revForceIntList_eq xs (Int.negSucc (m + 1) :: acc)

private lemma forceIntList_eq (xs : List ℤ) : ThreeAtomCert.forceIntList xs = xs := by
  unfold ThreeAtomCert.forceIntList
  rw [revForceIntList_eq, revForceIntList_eq]
  exact List.reverse_reverse xs

private lemma withForcedIntList_eq {α : Type} (xs : List ℤ) (k : List ℤ → α) :
    ThreeAtomCert.withForcedIntList xs k = k xs := by
  unfold ThreeAtomCert.withForcedIntList
  rw [forceIntList_eq]
  cases xs <;> rfl

private lemma revForcePackedRows_eq :
    ∀ (vs acc : List PackedRowVec), ThreeAtomCert.revForcePackedRows vs acc = List.reverseAux vs acc
  | [], _acc => rfl
  | ⟨f, r, s⟩ :: vs, acc => by
      simp only [ThreeAtomCert.revForcePackedRows, withStrictNat_eq]
      exact revForcePackedRows_eq vs (⟨f, r, s⟩ :: acc)

private lemma withForcedPackedRows_eq {α : Type} (vs : List PackedRowVec)
    (k : List PackedRowVec → α) :
    ThreeAtomCert.withForcedPackedRows vs k = k vs := by
  unfold ThreeAtomCert.withForcedPackedRows
  have hrev : ThreeAtomCert.revForcePackedRows (ThreeAtomCert.revForcePackedRows vs []) [] = vs := by
    rw [revForcePackedRows_eq, revForcePackedRows_eq]
    exact List.reverse_reverse vs
  rw [hrev]
  cases vs <;> rfl

/-- Exact floor division `Int.fdiv num (n + 1)` bounds `num / (n + 1)` from below over `ℝ`. -/
private lemma floorDiv_le_div (num : ℤ) (n : ℕ) :
    (ThreeAtomCert.floorDiv num (Int.ofNat (n + 1)) : ℝ) ≤ (num : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hd_pos]
  rcases num with m | m
  · rcases m with _ | k
    · change ((0 : ℤ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((0 : ℤ) : ℝ)
      norm_num
    · have hfdiv : ThreeAtomCert.floorDiv (Int.ofNat (k + 1)) (Int.ofNat (n + 1)) =
          Int.ofNat ((k + 1) / (n + 1)) := rfl
      rw [hfdiv]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hnat : ((k + 1) / (n + 1)) * (n + 1) ≤ k + 1 := Nat.div_mul_le_self (k + 1) (n + 1)
      exact_mod_cast hnat
  · have hfdiv : ThreeAtomCert.floorDiv (Int.negSucc m) (Int.ofNat (n + 1)) =
        Int.negSucc (m / (n + 1)) := rfl
    rw [hfdiv]
    have hdiv_mod := Nat.div_add_mod m (n + 1)
    have hmod_lt : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
    have hnat : m + 1 ≤ (m / (n + 1) + 1) * (n + 1) := by
      have hle : (n + 1) * (m / (n + 1)) + m % (n + 1) + 1 ≤ (n + 1) * (m / (n + 1)) + (n + 1) := by
        omega
      calc
        m + 1 = (n + 1) * (m / (n + 1)) + m % (n + 1) + 1 := by omega
        _ ≤ (n + 1) * (m / (n + 1)) + (n + 1) := hle
        _ = (m / (n + 1) + 1) * (n + 1) := by ring
    have hnat_r : ((m + 1 : ℕ) : ℝ) ≤ ((m / (n + 1) + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hc1 : (Int.negSucc m : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one]
    have hc2 : (Int.negSucc (m / (n + 1)) : ℝ) = -((m / (n + 1) + 1 : ℕ) : ℝ) := by
      simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one]
    rw [hc1, hc2]
    linarith

/-- Exact ceiling division `-Int.fdiv (-num) (n + 1)` bounds `num / (n + 1)` from above over `ℝ`. -/
private lemma div_le_ceilDiv (num : ℤ) (n : ℕ) :
    (num : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (ThreeAtomCert.ceilDiv num (Int.ofNat (n + 1)) : ℝ) := by
  have h := floorDiv_le_div (-num) n
  unfold ThreeAtomCert.ceilDiv
  unfold ThreeAtomCert.floorDiv at h
  rw [Int.cast_neg] at h ⊢
  rw [neg_div] at h
  linarith

private lemma revForceIntMatrix_eq :
    ∀ (mat acc : List (List ℤ)), ThreeAtomCert.revForceIntMatrix mat acc = List.reverseAux mat acc
  | [], _acc => rfl
  | row :: rows, acc => by
      unfold ThreeAtomCert.revForceIntMatrix
      rw [forceIntList_eq row]
      cases row with
      | nil => exact revForceIntMatrix_eq rows ([] :: acc)
      | cons y ys => exact revForceIntMatrix_eq rows ((y :: ys) :: acc)

private lemma withForcedIntMatrix_eq {α : Type} (mat : List (List ℤ))
    (k : List (List ℤ) → α) :
    ThreeAtomCert.withForcedIntMatrix mat k = k mat := by
  unfold ThreeAtomCert.withForcedIntMatrix
  have hrev : ThreeAtomCert.revForceIntMatrix (ThreeAtomCert.revForceIntMatrix mat []) [] = mat := by
    rw [revForceIntMatrix_eq, revForceIntMatrix_eq]
    exact List.reverse_reverse mat
  rw [hrev]
  cases mat <;> rfl

/-! ## Section 2: `B_2` Interval List, Monotone Chain, and Search Tree Soundness -/

private def B2BoundValid (b : B2IntervalBound) : Prop :=
  ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x → x ≤ (b.kb : ℝ) / 128 →
    B2UpperAt x ((b.ubMicro : ℝ) / 1000000)

private lemma sqDiffRankOne_eq (L M : List ℤ) (k : ℕ) :
    ThreeAtomCert.sqDiffRankOne L M k =
      rank1SqDiffInt (fun i : Fin 9 => getListInt L i.1) (fun i : Fin 9 => getListInt M i.1) k :=
  rfl

private lemma sumNine_eq_sumRange9 (f : ℕ → ℤ) :
    ThreeAtomCert.sumNine f = sumRange9 f := rfl

private lemma sumNine_eq_sumFin9 (f : ℕ → ℤ) :
    ThreeAtomCert.sumNine f = sumFin9 (fun i : Fin 9 => f i.1) := rfl

private lemma checkB2IntervalPair_sound {b : B2IntervalBound} {w : B2IntervalWitness}
    (h : checkB2IntervalPair b w = true) : B2BoundValid b := by
  unfold checkB2IntervalPair at h
  by_cases hpre : w.L.length = 9 ∧ w.M.length = 9 ∧ 0 < b.ka ∧ b.ka < b.kb ∧ b.kb < 4096
  · simp only [decide_eq_true hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq, Int.ofNat_eq_natCast] at h
    rcases hpre with ⟨_hL, _hM, hka, hkakb, hkb⟩
    rcases h with ⟨hrem, hlip, htot⟩
    let c : B2Cell 1 :=
      { ka := b.ka
        kb := b.kb
        L := fun _ i => getListInt w.L i.1
        M := fun _ i => getListInt w.M i.1
        r1 := w.remMicro
        r2 := w.lipMicro
        ub6 := b.ubMicro }
    have hc : checkB2Cell c = true := by
      unfold checkB2Cell
      simp only [decide_eq_true_eq, Fin.sum_univ_one]
      refine ⟨hka, hkakb, hkb, ?_, ?_, ?_⟩
      · have hrem' :
            1000000000000 *
                (sumRange9 fun k =>
                  let d2k := dInt8 2 k ((b.ka + b.kb : ℕ) : ℤ)
                  let dk := dkScaleInt * rank1SqDiffInt (c.L 0) (c.M 0) k
                  let u1 := (powLo30 (b.ka + b.kb) : ℤ) * d2k - dk
                  let u2 := (powHi30 (b.ka + b.kb) : ℤ) * d2k - dk
                  max (u1 * u1) (u2 * u2)) ≤
              ((w.remMicro : ℤ) * remDenomInt) ^ 2 := by
          simpa only [sumNine_eq_sumRange9, three_dIntEight_eq, ThreeAtomCert.dkScaleFactor,
            dkScaleInt, sqDiffRankOne_eq, three_powLo_eq, three_powHi_eq, intMax_eq,
            ThreeAtomCert.remDenom, remDenomInt, ThreeAtomCert.fpScale, fpScale30,
            ThreeAtomCert.pDenomEight, pDenom8, Int.ofNat_eq_natCast, c] using hrem
        simpa [c] using hrem'
      · simpa only [sumNine_eq_sumRange9, three_dIntEight_eq, three_powHi_eq,
          ThreeAtomCert.fpScale, fpScale30, ThreeAtomCert.pDenomEight, pDenom8,
          Int.ofNat_eq_natCast, c] using hlip
      · simpa only [sumNine_eq_sumFin9, c] using htot
    intro x hax hxb
    exact b2Cell_sound hc hax hxb
  · simp [decide_eq_false hpre] at h

private lemma checkB2IntervalList_sound :
    ∀ {bs : List B2IntervalBound} {ws : List B2IntervalWitness},
      checkB2IntervalList bs ws = true → ∀ b ∈ bs, B2BoundValid b
  | [], [], _, _, hb => by simp at hb
  | [], _ :: _, h, _, _ => by simp [checkB2IntervalList] at h
  | _ :: _, [], h, _, _ => by simp [checkB2IntervalList] at h
  | b :: bs, w :: ws, h, b', hb' => by
      simp only [checkB2IntervalList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb' with rfl | hmem
      · exact checkB2IntervalPair_sound h.1
      · exact checkB2IntervalList_sound h.2 b' hmem

private lemma allB2IntervalBounds_valid : ∀ b ∈ allB2IntervalBounds, B2BoundValid b := by
  intro b hb
  unfold allB2IntervalBounds at hb
  simp only [List.mem_append] at hb
  rcases hb with ((hb1 | hb2) | hb3) | hb4
  · exact checkB2IntervalList_sound b2SteepOriginBand_valid b hb1
  · exact checkB2IntervalList_sound b2LowerMidSliceBand_valid b hb2
  · exact checkB2IntervalList_sound b2UpperMidSliceBand_valid b hb3
  · exact checkB2IntervalList_sound b2TailApproachBand_valid b hb4

private lemma checkB2MonotoneChain_ray :
    ∀ (bs : List B2IntervalBound) (curK prevUb : ℕ),
      checkB2MonotoneChain bs curK 512 prevUb = true →
      (∀ b ∈ bs, B2BoundValid b) →
      (∀ x : ℝ, (curK : ℝ) / 128 ≤ x → B2UpperAt x ((prevUb : ℝ) / 1000000)) ∧
      (∀ b ∈ bs, ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x → B2UpperAt x ((b.ubMicro : ℝ) / 1000000))
  | [], curK, prevUb, hchain, _ => by
      simp only [checkB2MonotoneChain, decide_eq_true_eq] at hchain
      rcases hchain with ⟨rfl, hub⟩
      refine ⟨fun x hx => ?_, fun _ hb => by simp at hb⟩
      have hx4 : (4 : ℝ) ≤ x := by linarith
      refine (b2UpperAt_of_ge_four hx4).mono ?_
      have hub_r : (951100 : ℝ) ≤ (prevUb : ℝ) := by exact_mod_cast hub
      linarith
  | b :: rest, curK, prevUb, hchain, hvalid => by
      simp only [checkB2MonotoneChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
      rcases hchain with ⟨⟨hka_eq, _hkakb, hub_le⟩, hrest⟩
      have hih := checkB2MonotoneChain_ray rest b.kb b.ubMicro hrest
        (fun b' hb' => hvalid b' (List.mem_cons_of_mem b hb'))
      have hb_ray : ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x → B2UpperAt x ((b.ubMicro : ℝ) / 1000000) := by
        intro x hx
        rcases le_total x ((b.kb : ℝ) / 128) with hle | hge
        · exact hvalid b List.mem_cons_self x hx hle
        · exact hih.1 x hge
      refine ⟨fun x hx => ?_, fun b' hb' x hx => ?_⟩
      · rw [← hka_eq] at hx
        refine (hb_ray x hx).mono ?_
        have hub_r : (b.ubMicro : ℝ) ≤ (prevUb : ℝ) := by exact_mod_cast hub_le
        linarith
      · rcases List.mem_cons.mp hb' with rfl | hmem
        · exact hb_ray x hx
        · exact hih.2 b' hmem x hx

private lemma allB2IntervalBounds_ray :
    ∀ b ∈ allB2IntervalBounds, ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x →
      B2UpperAt x ((b.ubMicro : ℝ) / 1000000) :=
  (checkB2MonotoneChain_ray allB2IntervalBounds 16 20000000
    allB2MonotoneChain_valid allB2IntervalBounds_valid).2

private def B2TreeNodesIn (xs : List B2IntervalBound) : B2SearchTree → Prop
  | .nil => True
  | .node b l r => b ∈ xs ∧ B2TreeNodesIn xs l ∧ B2TreeNodesIn xs r

private lemma buildB2SearchTree_nodesIn :
    ∀ (fuel : ℕ) (ys xs : List B2IntervalBound),
      (∀ b ∈ ys, b ∈ xs) → B2TreeNodesIn xs (buildB2SearchTree fuel ys)
  | 0, _, _, _ => trivial
  | _ + 1, [], _, _ => trivial
  | fuel + 1, y :: ys, xs, hsub => by
      unfold buildB2SearchTree
      dsimp only
      cases hdrop : List.drop ((y :: ys).length / 2) (y :: ys) with
      | nil => trivial
      | cons b right =>
          dsimp only [B2TreeNodesIn]
          have hmem_drop : ∀ z ∈ b :: right, z ∈ y :: ys := by
            intro z hz
            rw [← hdrop] at hz
            exact List.mem_of_mem_drop hz
          refine ⟨hsub b (hmem_drop b List.mem_cons_self), ?_, ?_⟩
          · exact buildB2SearchTree_nodesIn fuel _ xs
              (fun z hz => hsub z (List.mem_of_mem_take hz))
          · exact buildB2SearchTree_nodesIn fuel right xs
              (fun z hz => hsub z (hmem_drop z (List.mem_cons_of_mem b hz)))

private lemma lookupB2Interval_mem :
    ∀ (t : B2SearchTree) (xs : List B2IntervalBound) (k0 : ℕ) (b : B2IntervalBound),
      B2TreeNodesIn xs t → lookupB2Interval t k0 = some b → b ∈ xs
  | .nil, _, _, _, _, h => by simp [lookupB2Interval] at h
  | .node b0 l r, xs, k0, b, ⟨hb0, hl, hr⟩, h => by
      unfold lookupB2Interval at h
      split_ifs at h with h1 h2
      · exact lookupB2Interval_mem l xs k0 b hl h
      · simp only [Option.some.injEq] at h
        subst h; exact hb0
      · exact lookupB2Interval_mem r xs k0 b hr h

private lemma evalB2Micro_sound {b2s : List B2IntervalBound}
    (hb2s : ∀ b ∈ b2s, ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x → B2UpperAt x ((b.ubMicro : ℝ) / 1000000))
    {b2t : B2SearchTree} (ht : B2TreeNodesIn b2s b2t)
    {k0 ub : ℕ} (heval : evalB2Micro b2t k0 = some ub)
    {x : ℝ} (hx : (k0 : ℝ) / 128 ≤ x) :
    B2UpperAt x ((ub : ℝ) / 1000000) := by
  unfold evalB2Micro at heval
  split_ifs at heval with h512
  · simp only [Option.some.injEq] at heval
    subst heval
    have hk_ge : (4 : ℝ) ≤ (k0 : ℝ) / 128 := by
      have : (512 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast h512
      linarith
    exact b2UpperAt_of_ge_four (hk_ge.trans hx)
  · cases hlook : lookupB2Interval b2t k0 with
    | none => simp [hlook] at heval
    | some b =>
        simp only [hlook] at heval
        by_cases hcond : b.ka ≤ k0 ∧ k0 < b.kb
        · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at heval
          subst heval
          have hb_mem : b ∈ b2s := lookupB2Interval_mem b2t _ k0 b ht hlook
          have hka_le : (b.ka : ℝ) / 128 ≤ (k0 : ℝ) / 128 := by
            have : (b.ka : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hcond.1
            linarith
          exact hb2s b hb_mem x (hka_le.trans hx)
        · simp [decide_eq_false hcond] at heval

/-! ## Section 3: 1D-Kronecker Dot-Product Soundness and Three-Atom Laurent SOS Soundness -/

private lemma list_getD_mem {α : Type*} :
    ∀ (xs : List α) (d : α) {i : ℕ}, i < xs.length → xs.getD i d ∈ xs
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: _xs, _d, 0, _ => by rw [List.getD_cons_zero]; exact List.mem_cons_self
  | x :: xs, d, i + 1, hi => by
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem x (list_getD_mem xs d (Nat.lt_of_succ_lt_succ hi))

private lemma list_getD_map {α β : Type*} :
    ∀ (xs : List α) (f : α → β) (da : α) (db : β) {i : ℕ},
      i < xs.length → (xs.map f).getD i db = f (xs.getD i da)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: _, f, _da, _db, 0, _ => by simp only [List.map_cons, List.getD_cons_zero]
  | _ :: xs, f, da, db, i + 1, hi => by
      simp only [List.map_cons, List.getD_cons_succ]
      exact list_getD_map xs f da db (Nat.lt_of_succ_lt_succ hi)

private lemma list_getD_range :
    ∀ (n : ℕ) (d : ℕ) {i : ℕ}, i < n → (List.range n).getD i d = i := by
  intro n d i hi
  have hlen : i < (List.range n).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_range]

private lemma list_getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [list_getD_map (List.range n) f 0 d (by simpa using hi), list_getD_range n 0 hi]

private lemma unpackBiasedRow_spec :
    ∀ (rk rem : ℕ),
      (unpackBiasedRow rk rem).1.length = rk ∧
        ∀ x ∈ (unpackBiasedRow rk rem).1, x < 65536
  | 0, _ => ⟨rfl, fun _ hx => by simp [unpackBiasedRow] at hx⟩
  | j + 1, rem => by
      unfold unpackBiasedRow
      have hih := unpackBiasedRow_spec j (rem / 65536)
      refine ⟨by simp [hih.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.mod_lt rem (by decide)
      · exact hih.2 x hmem

private lemma unpackBiasedMatrix_spec :
    ∀ (rk rows rem : ℕ),
      (unpackBiasedMatrix rk rows rem).length = rows ∧
        ∀ r ∈ unpackBiasedMatrix rk rows rem, r.length = rk ∧ ∀ x ∈ r, x < 65536
  | _, 0, _ => ⟨rfl, fun _ hr => by simp [unpackBiasedMatrix] at hr⟩
  | rk, i + 1, rem => by
      unfold unpackBiasedMatrix
      have hrow := unpackBiasedRow_spec rk rem
      have hih := unpackBiasedMatrix_spec rk i (unpackBiasedRow rk rem).2
      refine ⟨by simp [hih.1], fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hrow
      · exact hih.2 r hmem

private lemma sum_lt_pow_of_lt_base {M : ℕ} (hM : 0 < M) (c : ℕ → ℕ) :
    ∀ (k : ℕ), (∀ d < k, c d < M) → ∑ d ∈ Finset.range k, c d * M ^ d < M ^ k
  | 0, _ => by simp
  | m + 1, hc => by
      rw [Finset.sum_range_succ]
      have hlow : ∑ d ∈ Finset.range m, c d * M ^ d < M ^ m :=
        sum_lt_pow_of_lt_base hM c m (fun d hd => hc d (Nat.lt_succ_of_lt hd))
      have hcm : c m + 1 ≤ M := hc m (Nat.lt_succ_self m)
      have hmul : (c m + 1) * M ^ m ≤ M * M ^ m := Nat.mul_le_mul_right (M ^ m) hcm
      have hpow : M ^ (m + 1) = M * M ^ m := by rw [pow_succ']
      have _ := hM
      calc
        (∑ d ∈ Finset.range m, c d * M ^ d) + c m * M ^ m
            < M ^ m + c m * M ^ m := Nat.add_lt_add_right hlow _
        _ = (c m + 1) * M ^ m := by ring
        _ ≤ M * M ^ m := hmul
        _ = M ^ (m + 1) := hpow.symm

private lemma nat_base_digit_extract {M : ℕ} (hM : 0 < M) (c : ℕ → ℕ) :
    ∀ (D : ℕ), (∀ d < D, c d < M) → ∀ {k : ℕ}, k < D →
      ((∑ d ∈ Finset.range D, c d * M ^ d) / M ^ k) % M = c k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, hc, k, hk => by
      have hMk_pos : 0 < M ^ k := Nat.pow_pos hM
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · rw [Finset.sum_range_succ]
        have hpow_m : M ^ m = (M ^ (m - k - 1) * M) * M ^ k := by
          conv_lhs => rw [show m = (m - k - 1) + 1 + k by omega]
          rw [pow_add, pow_succ']
          ring
        have hterm : c m * M ^ m = ((c m * M ^ (m - k - 1)) * M) * M ^ k := by
          rw [hpow_m]; ring
        rw [hterm, Nat.add_mul_div_right _ _ hMk_pos, Nat.add_mul_mod_self_right]
        exact nat_base_digit_extract hM c m (fun d hd => hc d (Nat.lt_succ_of_lt hd)) hkm
      · rw [Finset.sum_range_succ, Nat.add_mul_div_right _ _ hMk_pos]
        have hlow : ∑ d ∈ Finset.range k, c d * M ^ d < M ^ k :=
          sum_lt_pow_of_lt_base hM c k (fun d hd => hc d (Nat.lt_succ_of_lt hd))
        rw [Nat.div_eq_of_lt hlow, zero_add]
        exact Nat.mod_eq_of_lt (hc k (Nat.lt_succ_self k))

private lemma bFwd_eq_sum :
    ∀ (us : List ℕ),
      packBiasedRow.bFwd us =
        ∑ i ∈ Finset.range us.length, us.getD i 0 * ThreeAtomCert.kroneckerBase ^ i
  | [] => by simp [packBiasedRow.bFwd]
  | u :: rest => by
      simp only [packBiasedRow.bFwd, bFwd_eq_sum rest, List.length_cons]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      have hsum :
          (∑ k ∈ Finset.range rest.length,
              ThreeAtomCert.kroneckerBase * (rest.getD k 0 * ThreeAtomCert.kroneckerBase ^ k)) =
            ∑ k ∈ Finset.range rest.length,
              rest.getD k 0 * ThreeAtomCert.kroneckerBase ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']; ring
      rw [hsum, add_comm]

private lemma bRev_eq_sum :
    ∀ (us : List ℕ) (ra sa : ℕ),
      packBiasedRow.bRev us ra sa =
        (ra * ThreeAtomCert.kroneckerBase ^ us.length +
            ∑ j ∈ Finset.range us.length,
              us.getD j 0 * ThreeAtomCert.kroneckerBase ^ (us.length - 1 - j),
          sa + ∑ j ∈ Finset.range us.length, us.getD j 0)
  | [], ra, sa => by simp [packBiasedRow.bRev]
  | u :: rest, ra, sa => by
      simp only [packBiasedRow.bRev, bRev_eq_sum rest, List.length_cons, Nat.add_sub_cancel]
      ext
      · simp only
        rw [Finset.sum_range_succ'
          (fun j => (u :: rest).getD j 0 * ThreeAtomCert.kroneckerBase ^ (rest.length - j))
          rest.length]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
        have hsum :
            (∑ k ∈ Finset.range rest.length,
                rest.getD k 0 * ThreeAtomCert.kroneckerBase ^ (rest.length - 1 - k)) =
              ∑ k ∈ Finset.range rest.length,
                rest.getD k 0 * ThreeAtomCert.kroneckerBase ^ (rest.length - (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have : rest.length - 1 - k = rest.length - (k + 1) := by omega
          rw [this]
        rw [hsum, pow_succ]; ring
      · simp only
        rw [Finset.sum_range_succ' (fun j => (u :: rest).getD j 0) rest.length]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; ring

private lemma packBiasedRow_kronecker_dot
    {R : ℕ} (hR1 : 1 ≤ R) (hR15 : R ≤ 15)
    {us vs : List ℕ} (hus_len : us.length = R) (hvs_len : vs.length = R)
    (hus_lt : ∀ x ∈ us, x < 65536) (hvs_lt : ∀ y ∈ vs, y < 65536) :
    (((packBiasedRow us).fwd * (packBiasedRow vs).rev) /
        ThreeAtomCert.kroneckerBase ^ (R - 1)) % ThreeAtomCert.kroneckerBase =
      ∑ i ∈ Finset.range R, us.getD i 0 * vs.getD i 0 ∧
    (packBiasedRow us).sumU = ∑ i ∈ Finset.range R, us.getD i 0 ∧
    (packBiasedRow vs).sumU = ∑ i ∈ Finset.range R, vs.getD i 0 := by
  have hget_lt : ∀ {ws : List ℕ}, ws.length = R → (∀ w ∈ ws, w < 65536) →
      ∀ i < R, ws.getD i 0 < 65536 := by
    intro ws hlen hlt i hi
    exact hlt _ (list_getD_mem ws 0 (by omega))
  have hfwd : (packBiasedRow us).fwd =
      ∑ i ∈ Finset.range R, us.getD i 0 * ThreeAtomCert.kroneckerBase ^ i := by
    dsimp [packBiasedRow]; rw [bFwd_eq_sum, hus_len]
  have hrev_u : (packBiasedRow us).sumU = ∑ i ∈ Finset.range R, us.getD i 0 := by
    dsimp [packBiasedRow]; rw [bRev_eq_sum, hus_len, zero_add]
  have hrev_v :
      (packBiasedRow vs).rev =
        ∑ j ∈ Finset.range R, vs.getD j 0 * ThreeAtomCert.kroneckerBase ^ (R - 1 - j) ∧
      (packBiasedRow vs).sumU = ∑ i ∈ Finset.range R, vs.getD i 0 := by
    dsimp [packBiasedRow]; rw [bRev_eq_sum, hvs_len, zero_mul, zero_add, zero_add]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, hrev_u, hrev_v.2⟩
  rw [hfwd, hrev_v.1]
  let P : Finset (ℕ × ℕ) := Finset.range R ×ˢ Finset.range R
  let deg : ℕ × ℕ → ℕ := fun p => p.1 + (R - 1 - p.2)
  let c : ℕ → ℕ := fun d => ∑ p ∈ P.filter (fun p => deg p = d), us.getD p.1 0 * vs.getD p.2 0
  have hMaps : Set.MapsTo deg (↑P) (↑(Finset.range (2 * R - 1))) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, P, deg] at hp ⊢
    omega
  have hmul_sum :
      (∑ i ∈ Finset.range R, us.getD i 0 * ThreeAtomCert.kroneckerBase ^ i) *
          (∑ j ∈ Finset.range R, vs.getD j 0 * ThreeAtomCert.kroneckerBase ^ (R - 1 - j)) =
        ∑ d ∈ Finset.range (2 * R - 1), c d * ThreeAtomCert.kroneckerBase ^ d := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_eq :
        (∑ p ∈ P, (us.getD p.1 0 * ThreeAtomCert.kroneckerBase ^ p.1) *
            (vs.getD p.2 0 * ThreeAtomCert.kroneckerBase ^ (R - 1 - p.2))) =
          ∑ p ∈ P, (us.getD p.1 0 * vs.getD p.2 0) * ThreeAtomCert.kroneckerBase ^ (deg p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [deg]; rw [pow_add]; ring
    rw [hprod_eq, ← Finset.sum_fiberwise_of_maps_to hMaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [c]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hc_lt : ∀ d < 2 * R - 1, c d < ThreeAtomCert.kroneckerBase := by
    intro d _
    let Fd : Finset (ℕ × ℕ) := P.filter (fun p => deg p = d)
    have hcard : Fd.card ≤ R := by
      have hcard_range : (Finset.range R).card = R := Finset.card_range R
      rw [← hcard_range]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Fd, P] at hp
        exact hp.1.1
      · intro p hp q hq hfst
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Fd, P, deg] at hp hq
        ext; exact hfst; omega
    have hterm_le : ∀ p ∈ Fd, us.getD p.1 0 * vs.getD p.2 0 ≤ 65535 * 65535 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fd, P] at hp
      have hu := hget_lt hus_len hus_lt p.1 hp.1.1
      have hv := hget_lt hvs_len hvs_lt p.2 hp.1.2
      exact Nat.mul_le_mul (by omega) (by omega)
    have hsum_le : c d ≤ Fd.card * (65535 * 65535) := by
      simpa [c, Fd] using Finset.sum_le_card_nsmul Fd (fun p => us.getD p.1 0 * vs.getD p.2 0)
        (65535 * 65535) hterm_le
    have hcard15 : Fd.card ≤ 15 := le_trans hcard hR15
    have h15 : Fd.card * (65535 * 65535) ≤ 15 * (65535 * 65535) :=
      Nat.mul_le_mul_right _ hcard15
    unfold ThreeAtomCert.kroneckerBase
    omega
  rw [hmul_sum, nat_base_digit_extract (by decide : 0 < ThreeAtomCert.kroneckerBase)
    c (2 * R - 1) hc_lt (by omega)]
  dsimp [c]
  refine Finset.sum_bij' (fun p _ => p.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, P] at hp; exact hp.1.1
  · intro i hi; simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, deg]
    exact ⟨⟨hi, hi⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, deg] at hp
    ext; rfl; dsimp; omega
  · intro _ _; rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P, deg] at hp
    have : p.2 = p.1 := by omega
    rw [this]

private lemma dotPackedRow_eq_sum
    {R : ℕ} (hR1 : 1 ≤ R) (hR15 : R ≤ 15)
    {us vs : List ℕ} (hus_len : us.length = R) (hvs_len : vs.length = R)
    (hus_lt : ∀ x ∈ us, x < 65536) (hvs_lt : ∀ y ∈ vs, y < 65536) :
    (dotPackedRow R (ThreeAtomCert.kroneckerBase ^ (R - 1))
        (packBiasedRow us) (packBiasedRow vs) : ℤ) =
      ∑ k : Fin R, ((us.getD k.1 0 : ℤ) - 32768) * ((vs.getD k.1 0 : ℤ) - 32768) := by
  obtain ⟨hdot, hsu, hsv⟩ :=
    packBiasedRow_kronecker_dot hR1 hR15 hus_len hvs_len hus_lt hvs_lt
  unfold dotPackedRow ThreeAtomCert.entryBias
  dsimp only
  rw [hdot, hsu, hsv]
  change (((∑ i ∈ Finset.range R, us.getD i 0 * vs.getD i 0) + R * 32768 * 32768 : ℕ) : ℤ) -
      ((32768 * ((∑ i ∈ Finset.range R, us.getD i 0) + (∑ i ∈ Finset.range R, vs.getD i 0)) : ℕ) : ℤ) =
    ∑ k : Fin R, ((us.getD k.1 0 : ℤ) - 32768) * ((vs.getD k.1 0 : ℤ) - 32768)
  rw [Fin.sum_univ_eq_sum_range (fun k => ((us.getD k 0 : ℤ) - 32768) * ((vs.getD k 0 : ℤ) - 32768))]
  push_cast
  have hconst : (R : ℤ) * 32768 * 32768 = ∑ _i ∈ Finset.range R, (32768 * 32768 : ℤ) := by
    simp [mul_assoc]
  rw [hconst, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma getMatEntry_buildGramRows
    (rk sp : ℕ) (mat : List (List ℕ)) (hmat : mat.length = 15) (i j : Fin 15) :
    getMatEntry (buildGramRows rk sp (mat.map packBiasedRow)) i.1 j.1 =
      dotPackedRow rk sp (packBiasedRow (mat.getD i.1 [])) (packBiasedRow (mat.getD j.1 [])) := by
  unfold getMatEntry buildGramRows getPackedRow
  rw [list_getD_map_range 15 _ [] i.2, list_getD_map_range 15 _ 0 j.2]
  rw [list_getD_map mat packBiasedRow [] ⟨0, 0, 0⟩ (by omega),
    list_getD_map mat packBiasedRow [] ⟨0, 0, 0⟩ (by omega)]

private def kappaThreeTriples : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 4), (0, 1, 3), (0, 2, 2), (0, 3, 1), (0, 4, 0),
   (1, 0, 3), (1, 1, 2), (1, 2, 1), (1, 3, 0),
   (2, 0, 2), (2, 1, 1), (2, 2, 0),
   (3, 0, 1), (3, 1, 0),
   (4, 0, 0)]

private def kappaThree (i : Fin 15) (r : Fin 3) : ℕ :=
  let t := kappaThreeTriples.getD i.1 (0, 0, 0)
  if r.1 = 0 then t.1 else if r.1 = 1 then t.2.1 else t.2.2

private lemma kappaThree_sum : ∀ i : Fin 15, ∑ r : Fin 3, kappaThree i r = 4 := by
  decide

private lemma pAtomScaled_cast :
    ∀ {d : ℕ}, d ≤ 8 → ∀ (L : ℤ),
      (pAtomScaled d L : ℝ) = (Nat.factorial d : ℝ) * (768 : ℝ) ^ d * pPoly d ((L : ℝ) / 768) := by
  intro d hd L
  let x : ℝ := (L : ℝ) / 768
  have hxL : (L : ℝ) = 768 * x := by dsimp [x]; ring
  have hp0 : pPoly 0 x = 1 := rfl
  have hp1 : pPoly 1 x = -2 * x := rfl
  have hp2 : pPoly 2 x = ((2 * 1 - 2 * x) * pPoly 1 x - 0 * pPoly 0 x) / 2 := by
    simp [pPoly]
  have hp3 : pPoly 3 x = ((2 * 2 - 2 * x) * pPoly 2 x - 1 * pPoly 1 x) / 3 := by
    change pPoly (1 + 2) x = _; simp [pPoly]
  have hp4 : pPoly 4 x = ((2 * 3 - 2 * x) * pPoly 3 x - 2 * pPoly 2 x) / 4 := by
    change pPoly (2 + 2) x = _; simp [pPoly]
  have hp5 : pPoly 5 x = ((2 * 4 - 2 * x) * pPoly 4 x - 3 * pPoly 3 x) / 5 := by
    change pPoly (3 + 2) x = _; simp [pPoly]
  have hp6 : pPoly 6 x = ((2 * 5 - 2 * x) * pPoly 5 x - 4 * pPoly 4 x) / 6 := by
    change pPoly (4 + 2) x = _; simp [pPoly]
  have hp7 : pPoly 7 x = ((2 * 6 - 2 * x) * pPoly 6 x - 5 * pPoly 5 x) / 7 := by
    change pPoly (5 + 2) x = _; simp [pPoly]
  have hp8 : pPoly 8 x = ((2 * 7 - 2 * x) * pPoly 7 x - 6 * pPoly 6 x) / 8 := by
    change pPoly (6 + 2) x = _; simp [pPoly]
  change (pAtomScaled d L : ℝ) = (Nat.factorial d : ℝ) * (768 : ℝ) ^ d * pPoly d x
  interval_cases d <;>
    (simp only [pAtomScaled, Nat.factorial, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_neg, Nat.cast_mul, hp8, hp7, hp6, hp5, hp4,
      hp3, hp2, hp1, hp0, hxL]; ring)

private lemma foldl_add_eq_sum {α : Type*} :
    ∀ (xs : List α) (f : α → ℤ) (init : ℤ),
      xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum
  | [], _, init => by simp
  | x :: xs, f, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum xs f (init + f x)]
      ring

private lemma nodup_sum_map_eq_toFinset_sum {α : Type*} [DecidableEq α] :
    ∀ (xs : List α) (_hnd : xs.Nodup) (g : α → ℝ),
      (xs.map g).sum = ∑ x ∈ xs.toFinset, g x
  | [], _, _ => by simp
  | x :: xs, hnd, g => by
      rw [List.nodup_cons] at hnd
      have hnot : x ∉ xs.toFinset := by simpa using hnd.1
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot,
        nodup_sum_map_eq_toFinset_sum xs hnd.2 g]

private def pairToFin15 (p : ℕ × ℕ) : Fin 15 × Fin 15 :=
  (⟨p.1 % 15, Nat.mod_lt _ (by decide)⟩, ⟨p.2 % 15, Nat.mod_lt _ (by decide)⟩)

private def vecToTripleZ (d : Fin 3 → ℤ) : ℤ × ℤ × ℤ :=
  (d 0, d 1, d 2)

private lemma vecToTripleZ_inj {d₁ d₂ : Fin 3 → ℤ}
    (h : vecToTripleZ d₁ = vecToTripleZ d₂) : d₁ = d₂ := by
  unfold vecToTripleZ at h
  rcases Prod.mk.inj h with ⟨h0, h12⟩
  rcases Prod.mk.inj h12 with ⟨h1, h2⟩
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

private lemma nodup_map_injOn {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: _, hnd, _, ha, _, hb, hfab => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hnd.1 (hfab ▸ List.mem_map_of_mem hb')
      · exfalso; exact hnd.1 (hfab.symm ▸ List.mem_map_of_mem ha')
      · exact nodup_map_injOn hnd.2 _ ha' _ hb' hfab

private def bucketDiffVec (b : List (ℕ × ℕ)) : Fin 3 → ℤ :=
  match b with
  | [] => 0
  | p :: _ =>
      let q := pairToFin15 p
      canonDiff (fun r => (kappaThree q.1 r : ℤ) - (kappaThree q.2 r : ℤ))

private def checkDiffBucketsBool : Bool :=
  decide ((threeAtomDiffBuckets.map (fun b => vecToTripleZ (bucketDiffVec b))).Nodup) &&
  threeAtomDiffBuckets.all (fun b =>
    decide (b ≠ [] ∧ b.Nodup) &&
    b.all (fun p =>
      decide (p.1 < p.2 ∧ p.2 < 15) &&
      let q := pairToFin15 p
      decide (vecToTripleZ (canonDiff (fun r => (kappaThree q.1 r : ℤ) - (kappaThree q.2 r : ℤ))) =
        vecToTripleZ (bucketDiffVec b)))) &&
  (List.range 15).all (fun i =>
    (List.range 15).all (fun j =>
      if i < j then decide (threeAtomDiffBuckets.any (fun b => decide ((i, j) ∈ b)) = true)
      else true))

private lemma checkDiffBucketsBool_true : checkDiffBucketsBool = true := by
  decide

private lemma threeAtomDiffBuckets_spec :
    (threeAtomDiffBuckets.map bucketDiffVec).Nodup ∧
    (threeAtomDiffBuckets.map bucketDiffVec).toFinset = diffVecSet kappaThree ∧
    ∀ b ∈ threeAtomDiffBuckets,
      (∀ p ∈ b, p.1 < 15 ∧ p.2 < 15) ∧
      (b.map pairToFin15).Nodup ∧
      (b.map pairToFin15).toFinset =
        (upperPairs 15).filter
          (fun q => canonDiff (fun r => (kappaThree q.1 r : ℤ) - (kappaThree q.2 r : ℤ)) =
            bucketDiffVec b) := by
  have hraw := checkDiffBucketsBool_true
  unfold checkDiffBucketsBool at hraw
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hraw
  rcases hraw with ⟨⟨hnd_z, hb_all⟩, hcov⟩
  have hnd_vec : (threeAtomDiffBuckets.map bucketDiffVec).Nodup := by
    have hcomp :
        threeAtomDiffBuckets.map (fun b => vecToTripleZ (bucketDiffVec b)) =
          (threeAtomDiffBuckets.map bucketDiffVec).map vecToTripleZ := by
      rw [List.map_map]; rfl
    rw [hcomp] at hnd_z
    exact List.Nodup.of_map vecToTripleZ hnd_z
  have hcov_pair : ∀ i < 15, ∀ j < 15, i < j → ∃ b ∈ threeAtomDiffBuckets, (i, j) ∈ b := by
    intro i hi j hj hij
    have h1 := hcov i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  refine ⟨hnd_vec, ?_, ?_⟩
  · ext d
    simp only [List.mem_toFinset, List.mem_map, diffVecSet, Finset.mem_image, upperPairs,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb_mem, rfl⟩
      obtain ⟨⟨hb_ne, _⟩, hb_p⟩ := hb_all b hb_mem
      cases hb_eq : b with
      | nil => exact absurd hb_eq hb_ne
      | cons p0 rest =>
          have hp0 := hb_p p0 (by simp [hb_eq])
          refine ⟨pairToFin15 p0, ?_, ?_⟩
          · dsimp [pairToFin15]
            change p0.1 % 15 < p0.2 % 15
            rw [Nat.mod_eq_of_lt (lt_trans hp0.1.1 hp0.1.2), Nat.mod_eq_of_lt hp0.1.2]
            exact hp0.1.1
          · simp [bucketDiffVec]
    · rintro ⟨⟨q1, q2⟩, hq_lt, rfl⟩
      have hltNat : q1.1 < q2.1 := hq_lt
      obtain ⟨b, hb_mem, hp_mem⟩ := hcov_pair q1.1 q1.2 q2.1 q2.2 hltNat
      have hp_spec := (hb_all b hb_mem).2 (q1.1, q2.1) hp_mem
      have hpair_eq : pairToFin15 (q1.1, q2.1) = (q1, q2) := by
        ext <;> simp [pairToFin15, Nat.mod_eq_of_lt q1.2, Nat.mod_eq_of_lt q2.2]
      rw [hpair_eq] at hp_spec
      exact ⟨b, hb_mem, (vecToTripleZ_inj hp_spec.2).symm⟩
  · intro b hb_mem
    obtain ⟨⟨_, hb_nd⟩, hb_p⟩ := hb_all b hb_mem
    have hlt_all : ∀ p ∈ b, p.1 < 15 ∧ p.2 < 15 := fun p hp =>
      ⟨lt_trans (hb_p p hp).1.1 (hb_p p hp).1.2, (hb_p p hp).1.2⟩
    have hinj_on : ∀ p₁ ∈ b, ∀ p₂ ∈ b, pairToFin15 p₁ = pairToFin15 p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg (fun q : Fin 15 × Fin 15 => q.1.1) heq
      have h2 := congrArg (fun q : Fin 15 × Fin 15 => q.2.1) heq
      dsimp [pairToFin15] at h1 h2
      rw [Nat.mod_eq_of_lt (hlt_all p₁ hp₁).1, Nat.mod_eq_of_lt (hlt_all p₂ hp₂).1] at h1
      rw [Nat.mod_eq_of_lt (hlt_all p₁ hp₁).2, Nat.mod_eq_of_lt (hlt_all p₂ hp₂).2] at h2
      exact Prod.ext h1 h2
    have hmap_nd : (b.map pairToFin15).Nodup := by
      rw [List.nodup_map_iff_inj_on hb_nd]
      exact hinj_on
    refine ⟨hlt_all, hmap_nd, ?_⟩
    ext ⟨q1, q2⟩
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, upperPairs,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp_mem, hqp⟩
      have hp_s := hb_p p hp_mem
      rw [hqp] at hp_s
      have hlt_q : q1 < q2 := by
        change q1.1 < q2.1
        have h1 : (pairToFin15 p).1.1 = p.1 := Nat.mod_eq_of_lt (hlt_all p hp_mem).1
        have h2 : (pairToFin15 p).2.1 = p.2 := Nat.mod_eq_of_lt (hlt_all p hp_mem).2
        rw [hqp] at h1 h2
        rw [h1, h2]
        exact hp_s.1.1
      exact ⟨hlt_q, vecToTripleZ_inj hp_s.2⟩
    · rintro ⟨hq_lt, hcanon⟩
      obtain ⟨b', hb'_mem, hp'_mem⟩ := hcov_pair q1.1 q1.2 q2.1 q2.2 hq_lt
      have hp'_s := (hb_all b' hb'_mem).2 (q1.1, q2.1) hp'_mem
      have hpair_eq : pairToFin15 (q1.1, q2.1) = (q1, q2) := by
        ext <;> simp [pairToFin15, Nat.mod_eq_of_lt q1.2, Nat.mod_eq_of_lt q2.2]
      rw [hpair_eq] at hp'_s
      have hd_eq : bucketDiffVec b' = bucketDiffVec b := by
        rw [← vecToTripleZ_inj hp'_s.2, hcanon]
      have hb_eq : b' = b :=
        nodup_map_injOn hnd_vec b' hb'_mem b hb_mem hd_eq
      subst hb_eq
      exact ⟨(q1.1, q2.1), hp'_mem, hpair_eq⟩

private def entrySumVec : (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Fin 3 → ℕ
  | (_, a, b, c, _) => fun r => if r.1 = 0 then a else if r.1 = 1 then b else c

private def vecToTripleN (ν : Fin 3 → ℕ) : ℕ × ℕ × ℕ :=
  (ν 0, ν 1, ν 2)

private lemma vecToTripleN_inj {ν₁ ν₂ : Fin 3 → ℕ}
    (h : vecToTripleN ν₁ = vecToTripleN ν₂) : ν₁ = ν₂ := by
  unfold vecToTripleN at h
  rcases Prod.mk.inj h with ⟨h0, h12⟩
  rcases Prod.mk.inj h12 with ⟨h1, h2⟩
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

private def checkSumBucketsBool : Bool :=
  decide ((threeAtomSumBuckets.map (fun e => vecToTripleN (entrySumVec e))).Nodup) &&
  threeAtomSumBuckets.all (fun e =>
    decide (e.2.1 ≤ 8 ∧ e.2.2.1 ≤ 8 ∧ e.2.2.2.1 ≤ 8 ∧
      e.2.1 + e.2.2.1 + e.2.2.2.1 = 8 ∧
      e.1 * Nat.factorial e.2.1 * Nat.factorial e.2.2.1 * Nat.factorial e.2.2.2.1 = 40320 ∧
      e.2.2.2.2.Nodup) &&
    e.2.2.2.2.all (fun p =>
      decide (p.1 < 15 ∧ p.2 < 15) &&
      let q := pairToFin15 p
      decide (vecToTripleN (fun r => kappaThree q.1 r + kappaThree q.2 r) =
        vecToTripleN (entrySumVec e)))) &&
  (List.range 9).all (fun a =>
    (List.range 9).all (fun b =>
      (List.range 9).all (fun c =>
        if a + b + c = 8 then
          decide (threeAtomSumBuckets.any (fun e =>
            decide (vecToTripleN (entrySumVec e) = (a, b, c))) = true)
        else true))) &&
  (List.range 15).all (fun i =>
    (List.range 15).all (fun j =>
      decide (threeAtomSumBuckets.any (fun e => decide ((i, j) ∈ e.2.2.2.2)) = true)))

private lemma checkSumBucketsBool_true : checkSumBucketsBool = true := by
  decide

private lemma threeAtomSumBuckets_spec :
    (threeAtomSumBuckets.map entrySumVec).Nodup ∧
    (threeAtomSumBuckets.map entrySumVec).toFinset = multiIdx 3 8 ∧
    ∀ e ∈ threeAtomSumBuckets,
      e.2.1 ≤ 8 ∧ e.2.2.1 ≤ 8 ∧ e.2.2.2.1 ≤ 8 ∧
      e.2.1 + e.2.2.1 + e.2.2.2.1 = 8 ∧
      e.1 * Nat.factorial e.2.1 * Nat.factorial e.2.2.1 * Nat.factorial e.2.2.2.1 = 40320 ∧
      (∀ p ∈ e.2.2.2.2, p.1 < 15 ∧ p.2 < 15) ∧
      (e.2.2.2.2.map pairToFin15).Nodup ∧
      (e.2.2.2.2.map pairToFin15).toFinset =
        (Finset.univ : Finset (Fin 15 × Fin 15)).filter
          (fun q => (fun r => kappaThree q.1 r + kappaThree q.2 r) = entrySumVec e) := by
  have hraw := checkSumBucketsBool_true
  unfold checkSumBucketsBool at hraw
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hraw
  rcases hraw with ⟨⟨⟨hnd_n, he_all⟩, hcov_abc⟩, hcov_ij⟩
  have hnd_vec : (threeAtomSumBuckets.map entrySumVec).Nodup := by
    have hcomp :
        threeAtomSumBuckets.map (fun e => vecToTripleN (entrySumVec e)) =
          (threeAtomSumBuckets.map entrySumVec).map vecToTripleN := by
      rw [List.map_map]; rfl
    rw [hcomp] at hnd_n
    exact List.Nodup.of_map vecToTripleN hnd_n
  refine ⟨hnd_vec, ?_, ?_⟩
  · ext ν
    simp only [List.mem_toFinset, List.mem_map, mem_multiIdx]
    constructor
    · rintro ⟨⟨mn, a, b, c, pairs⟩, he_mem, rfl⟩
      have hs := (he_all (mn, a, b, c, pairs) he_mem).1
      rw [Fin.sum_univ_three]
      dsimp [entrySumVec]
      exact hs.2.2.2.1
    · intro hsum
      rw [Fin.sum_univ_three] at hsum
      have ha9 : ν 0 < 9 := by omega
      have hb9 : ν 1 < 9 := by omega
      have hc9 : ν 2 < 9 := by omega
      have h1 := hcov_abc (ν 0) (List.mem_range.mpr ha9) (ν 1) (List.mem_range.mpr hb9)
        (ν 2) (List.mem_range.mpr hc9)
      simp only [hsum, ↓reduceIte, decide_eq_true_eq] at h1
      obtain ⟨e, he_mem, htrip⟩ := h1
      exact ⟨e, he_mem, vecToTripleN_inj htrip⟩
  · intro e he_mem
    obtain ⟨⟨ha8, hb8, hc8, habc, hmn, hp_nd⟩, hp_all⟩ := he_all e he_mem
    have hp_lt : ∀ p ∈ e.2.2.2.2, p.1 < 15 ∧ p.2 < 15 := fun p hp => (hp_all p hp).1
    have hmap_nd : (e.2.2.2.2.map pairToFin15).Nodup := by
      rw [List.nodup_map_iff_inj_on hp_nd]
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg (fun q : Fin 15 × Fin 15 => q.1.1) heq
      have h2 := congrArg (fun q : Fin 15 × Fin 15 => q.2.1) heq
      dsimp [pairToFin15] at h1 h2
      rw [Nat.mod_eq_of_lt (hp_lt p₁ hp₁).1, Nat.mod_eq_of_lt (hp_lt p₂ hp₂).1] at h1
      rw [Nat.mod_eq_of_lt (hp_lt p₁ hp₁).2, Nat.mod_eq_of_lt (hp_lt p₂ hp₂).2] at h2
      exact Prod.ext h1 h2
    refine ⟨ha8, hb8, hc8, habc, hmn, hp_lt, hmap_nd, ?_⟩
    ext ⟨q1, q2⟩
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp_mem, hqp⟩
      have hps := hp_all p hp_mem
      rw [hqp] at hps
      exact vecToTripleN_inj hps.2
    · intro hsum_eq
      obtain ⟨e', he'_mem, hp'_mem⟩ :=
        hcov_ij q1.1 (List.mem_range.mpr q1.2) q2.1 (List.mem_range.mpr q2.2)
      have hp'_s := (he_all e' he'_mem).2 (q1.1, q2.1) hp'_mem
      have hpair_eq : pairToFin15 (q1.1, q2.1) = (q1, q2) := by
        ext <;> simp [pairToFin15, Nat.mod_eq_of_lt q1.2, Nat.mod_eq_of_lt q2.2]
      rw [hpair_eq] at hp'_s
      have hν_eq : entrySumVec e' = entrySumVec e := by
        rw [← vecToTripleN_inj hp'_s.2, hsum_eq]
      have he_eq : e' = e :=
        nodup_map_injOn hnd_vec e' he'_mem e he_mem hν_eq
      subst he_eq
      exact ⟨(q1.1, q2.1), hp'_mem, hpair_eq⟩

private lemma int_list_sum_cast {α : Type*} :
    ∀ (xs : List α) (f : α → ℤ),
      ((xs.map f).sum : ℝ) = (xs.map (fun x => (f x : ℝ))).sum
  | [], _ => by simp
  | x :: xs, f => by simp [int_list_sum_cast xs f]

private lemma list_range_map_sum_fin :
    ∀ (n : ℕ) (f : ℕ → ℤ),
      ((List.range n).map f).sum = ∑ i : Fin n, f i.1
  | 0, _ => by simp
  | n + 1, f => by
      rw [List.range_succ, List.map_append, List.sum_append, list_range_map_sum_fin n f,
        Fin.sum_univ_castSucc]
      simp

private def ThreeAtomSosValid (cl : ThreeAtomSosClaim) : Prop :=
  let u : Fin 3 → ℝ := fun r =>
    if r.1 = 0 then (cl.uFirst : ℝ) / 128
    else if r.1 = 1 then (cl.uSecond : ℝ) / 128
    else (cl.uThird : ℝ) / 128
  ∀ α : Fin 3 → ℂ, (∀ r : Fin 3, ‖α r‖ = 1) →
    ‖taylorCoeff (genAtomicInner (uToLam u) α) 8‖ ≤ (cl.ubNano : ℝ) / 1000000000

private lemma checkThreeAtomSosPair_sound {cl : ThreeAtomSosClaim} {w : ThreeAtomSosWitness}
    (h : checkThreeAtomSosPair cl w = true) : ThreeAtomSosValid cl := by
  unfold checkThreeAtomSosPair at h
  by_cases hpre :
      1 ≤ w.rankPlus ∧ w.rankPlus ≤ 15 ∧ 1 ≤ w.rankMinus ∧ w.rankMinus ≤ 15 ∧
        cl.uFirst + cl.uSecond + cl.uThird ≤ 1200
  · simp only [decide_eq_true hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      withStrictNat_eq, withForcedPackedRows_eq, withForcedIntMatrix_eq, withForcedIntList_eq,
      decide_eq_true_eq, Int.ofNat_eq_natCast] at h
    rcases hpre with ⟨hrp1, hrp15, hrm1, hrm15, husum⟩
    intro α hα
    let u : Fin 3 → ℝ := fun r =>
      if r.1 = 0 then (cl.uFirst : ℝ) / 128
      else if r.1 = 1 then (cl.uSecond : ℝ) / 128
      else (cl.uThird : ℝ) / 128
    let lp := unpackBiasedMatrix w.rankPlus 15 w.hexPlus
    let lm := unpackBiasedMatrix w.rankMinus 15 w.hexMinus
    have hlp := unpackBiasedMatrix_spec w.rankPlus 15 w.hexPlus
    have hlm := unpackBiasedMatrix_spec w.rankMinus 15 w.hexMinus
    let spP : ℕ := ThreeAtomCert.kroneckerBase ^ (w.rankPlus - 1)
    let spM : ℕ := ThreeAtomCert.kroneckerBase ^ (w.rankMinus - 1)
    let gp := buildGramRows w.rankPlus spP (lp.map packBiasedRow)
    let gm := buildGramRows w.rankMinus spM (lm.map packBiasedRow)
    let Lp : Fin 15 → Fin w.rankPlus → ℝ := fun i k =>
      ((((lp.getD i.1 []).getD k.1 0 : ℕ) : ℤ) - 32768 : ℝ) / 4096
    let Lm : Fin 15 → Fin w.rankMinus → ℝ := fun i k =>
      ((((lm.getD i.1 []).getD k.1 0 : ℕ) : ℤ) - 32768 : ℝ) / 4096
    let Pp : Fin 15 → Fin 15 → ℝ := fun i j => ∑ k : Fin w.rankPlus, Lp i k * Lp j k
    let Pm : Fin 15 → Fin 15 → ℝ := fun i j => ∑ k : Fin w.rankMinus, Lm i k * Lm j k
    have hgp_eq : ∀ i j : Fin 15,
        (getMatEntry gp i.1 j.1 : ℝ) = (16777216 : ℝ) * Pp i j := by
      intro i j
      have hi_len : i.1 < lp.length := by rw [hlp.1]; exact i.2
      have hj_len : j.1 < lp.length := by rw [hlp.1]; exact j.2
      have hi_mem := hlp.2 _ (list_getD_mem lp [] hi_len)
      have hj_mem := hlp.2 _ (list_getD_mem lp [] hj_len)
      have hmat := getMatEntry_buildGramRows w.rankPlus spP lp hlp.1 i j
      dsimp only [gp]
      rw [hmat]
      have hdot := dotPackedRow_eq_sum hrp1 hrp15 hi_mem.1 hj_mem.1 hi_mem.2 hj_mem.2
      have hdot_r :
          (dotPackedRow w.rankPlus spP (packBiasedRow (lp.getD i.1 []))
              (packBiasedRow (lp.getD j.1 [])) : ℝ) =
            ∑ k : Fin w.rankPlus,
              ((((lp.getD i.1 []).getD k.1 0 : ℕ) : ℝ) - 32768) *
                ((((lp.getD j.1 []).getD k.1 0 : ℕ) : ℝ) - 32768) := by
        exact_mod_cast hdot
      rw [hdot_r]
      dsimp only [Pp, Lp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    have hgm_eq : ∀ i j : Fin 15,
        (getMatEntry gm i.1 j.1 : ℝ) = (16777216 : ℝ) * Pm i j := by
      intro i j
      have hi_len : i.1 < lm.length := by rw [hlm.1]; exact i.2
      have hj_len : j.1 < lm.length := by rw [hlm.1]; exact j.2
      have hi_mem := hlm.2 _ (list_getD_mem lm [] hi_len)
      have hj_mem := hlm.2 _ (list_getD_mem lm [] hj_len)
      have hmat := getMatEntry_buildGramRows w.rankMinus spM lm hlm.1 i j
      dsimp only [gm]
      rw [hmat]
      have hdot := dotPackedRow_eq_sum hrm1 hrm15 hi_mem.1 hj_mem.1 hi_mem.2 hj_mem.2
      have hdot_r :
          (dotPackedRow w.rankMinus spM (packBiasedRow (lm.getD i.1 []))
              (packBiasedRow (lm.getD j.1 [])) : ℝ) =
            ∑ k : Fin w.rankMinus,
              ((((lm.getD i.1 []).getD k.1 0 : ℕ) : ℝ) - 32768) *
                ((((lm.getD j.1 []).getD k.1 0 : ℕ) : ℝ) - 32768) := by
        exact_mod_cast hdot
      rw [hdot_r]
      dsimp only [Pm, Lm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    let L0 : ℤ := 96 + 2 * (cl.uFirst : ℤ)
    let L1 : ℤ := L0 + 3 * (cl.uSecond : ℤ)
    let L2 : ℤ := L1 + 6 * (cl.uThird : ℤ)
    have hlam0 : uToLam u 0 = (L0 : ℝ) / 768 := by
      unfold uToLam
      have hfilt : Finset.univ.filter (fun k : Fin 3 => k ≤ (0 : Fin 3)) = {0} := by decide
      rw [hfilt, Finset.sum_singleton]
      dsimp [u, L0]; push_cast; ring
    have hlam1 : uToLam u 1 = (L1 : ℝ) / 768 := by
      unfold uToLam
      have hfilt : Finset.univ.filter (fun k : Fin 3 => k ≤ (1 : Fin 3)) = {0, 1} := by decide
      rw [hfilt, Finset.sum_pair (by decide)]
      dsimp [u, L1, L0]; push_cast; ring
    have hlam2 : uToLam u 2 = (L2 : ℝ) / 768 := by
      unfold uToLam
      have hfilt : Finset.univ.filter (fun k : Fin 3 => k ≤ (2 : Fin 3)) = {0, 1, 2} := by decide
      rw [hfilt]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      dsimp [u, L2, L1, L0]; push_cast; ring
    have hscale_eq : (gramToAtomScale : ℝ) * 16777216 = (atomDenomEight : ℝ) := by
      unfold gramToAtomScale atomDenomEight; norm_num
    have haden_pos : (0 : ℝ) < (atomDenomEight : ℝ) := by
      unfold atomDenomEight; norm_num
    let R0 : ℝ := ∑ i : Fin 15, 2 * (Pp i i + Pm i i)
    let Rd : (Fin 3 → ℤ) → ℝ := fun d =>
      ∑ p ∈ (upperPairs 15).filter
          (fun p => canonDiff (fun r => (kappaThree p.1 r : ℤ) - (kappaThree p.2 r : ℤ)) = d),
        2 * (Pp p.1 p.2 + Pm p.1 p.2)
    let Rs : (Fin 3 → ℕ) → ℝ := fun ν =>
      (∏ j : Fin 3, pPoly (ν j) (uToLam u j)) +
        ∑ p ∈ (Finset.univ : Finset (Fin 15 × Fin 15)).filter
            (fun p => (fun r => kappaThree p.1 r + kappaThree p.2 r) = ν),
          2 * (Pp p.1 p.2 - Pm p.1 p.2)
    let r0_int : ℤ :=
      (List.range 15).foldl (fun acc i => acc + 2 * (getMatEntry gp i i + getMatEntry gm i i)) 0
    have hr0_eq : ((gramToAtomScale * r0_int : ℤ) : ℝ) = (atomDenomEight : ℝ) * R0 := by
      dsimp [r0_int, R0]
      rw [foldl_add_eq_sum, zero_add, list_range_map_sum_fin, Int.cast_mul, Int.cast_sum]
      have h1 : (∑ x : Fin 15, ((2 * (getMatEntry gp x.1 x.1 + getMatEntry gm x.1 x.1) : ℤ) : ℝ)) =
          (16777216 : ℝ) * ∑ i : Fin 15, 2 * (Pp i i + Pm i i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        rw [hgp_eq i i, hgm_eq i i]
        ring
      rw [h1, ← mul_assoc, hscale_eq]
    let rd_int : ℤ :=
      threeAtomDiffBuckets.foldl (fun acc b =>
        acc + ThreeAtomCert.intAbs
          (b.foldl (fun s (i, j) => s + 2 * (getMatEntry gp i j + getMatEntry gm i j)) 0)) 0
    have hrd_eq :
        ((gramToAtomScale * (2 * rd_int) : ℤ) : ℝ) =
          (atomDenomEight : ℝ) * (2 * ∑ d ∈ diffVecSet kappaThree, |Rd d|) := by
      have hrd_sum : (rd_int : ℝ) = (16777216 : ℝ) * ∑ d ∈ diffVecSet kappaThree, |Rd d| := by
        dsimp [rd_int]
        rw [foldl_add_eq_sum, zero_add, int_list_sum_cast]
        have hcongr :
            threeAtomDiffBuckets.map
                (fun b => (ThreeAtomCert.intAbs
                  (b.foldl (fun s (i, j) =>
                    s + 2 * (getMatEntry gp i j + getMatEntry gm i j)) 0) : ℝ)) =
              threeAtomDiffBuckets.map (fun b => (16777216 : ℝ) * |Rd (bucketDiffVec b)|) := by
          refine List.map_congr_left fun b hb => ?_
          obtain ⟨hb_lt, hb_nd, hb_fin⟩ := threeAtomDiffBuckets_spec.2.2 b hb
          have hfn_b :
              (fun (s : ℤ) ((i, j) : ℕ × ℕ) => s + 2 * (getMatEntry gp i j + getMatEntry gm i j)) =
                (fun s p => s + 2 * (getMatEntry gp p.1 p.2 + getMatEntry gm p.1 p.2)) := by
            funext s ⟨i, j⟩; rfl
          rw [intAbs_cast, hfn_b, foldl_add_eq_sum, zero_add, int_list_sum_cast]
          have hb_map :
              b.map (fun p : ℕ × ℕ =>
                  ((2 * (getMatEntry gp p.1 p.2 + getMatEntry gm p.1 p.2) : ℤ) : ℝ)) =
                (b.map pairToFin15).map
                  (fun q : Fin 15 × Fin 15 => (16777216 : ℝ) * (2 * (Pp q.1 q.2 + Pm q.1 q.2))) := by
            rw [List.map_map]
            refine List.map_congr_left fun p hp => ?_
            obtain ⟨hp1, hp2⟩ := hb_lt p hp
            have hq1 : (pairToFin15 p).1.1 = p.1 := Nat.mod_eq_of_lt hp1
            have hq2 : (pairToFin15 p).2.1 = p.2 := Nat.mod_eq_of_lt hp2
            push_cast
            dsimp only [Function.comp]
            rw [← hq1, ← hq2, hgp_eq (pairToFin15 p).1 (pairToFin15 p).2,
              hgm_eq (pairToFin15 p).1 (pairToFin15 p).2]
            ring
          rw [hb_map, nodup_sum_map_eq_toFinset_sum _ hb_nd, hb_fin, ← Finset.mul_sum,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16777216)]
        rw [hcongr]
        have hpull :
            (threeAtomDiffBuckets.map (fun b => (16777216 : ℝ) * |Rd (bucketDiffVec b)|)).sum =
              ((threeAtomDiffBuckets.map bucketDiffVec).map
                (fun d => (16777216 : ℝ) * |Rd d|)).sum := by
          rw [List.map_map]; rfl
        rw [hpull, nodup_sum_map_eq_toFinset_sum _ threeAtomDiffBuckets_spec.1,
          threeAtomDiffBuckets_spec.2.1, ← Finset.mul_sum]
      push_cast
      rw [hrd_sum, ← hscale_eq]
      ring
    let p0 := (List.range 9).map (fun d => pAtomScaled d L0)
    let p1 := (List.range 9).map (fun d => pAtomScaled d L1)
    let p2 := (List.range 9).map (fun d => pAtomScaled d L2)
    let rs_int : ℤ :=
      threeAtomSumBuckets.foldl (fun acc (mn, a, b, cIdx, pairs) =>
        let fval : ℤ := (mn : ℤ) * getListInt p0 a * getListInt p1 b * getListInt p2 cIdx
        let psum : ℤ := pairs.foldl (fun s (i, j) => s + 2 * (getMatEntry gp i j - getMatEntry gm i j)) 0
        acc + ThreeAtomCert.intAbs (fval + gramToAtomScale * psum)) 0
    have hrs_eq : (rs_int : ℝ) = (atomDenomEight : ℝ) * ∑ ν ∈ multiIdx 3 8, |Rs ν| := by
      dsimp [rs_int]
      have hfn_e :
          (fun (acc : ℤ) ((mn, a, b, cIdx, pairs) : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) =>
            acc + ThreeAtomCert.intAbs
              ((mn : ℤ) * getListInt p0 a * getListInt p1 b * getListInt p2 cIdx +
                gramToAtomScale *
                  pairs.foldl (fun s (i, j) => s + 2 * (getMatEntry gp i j - getMatEntry gm i j)) 0)) =
          (fun acc e =>
            acc + ThreeAtomCert.intAbs
              ((e.1 : ℤ) * getListInt p0 e.2.1 * getListInt p1 e.2.2.1 * getListInt p2 e.2.2.2.1 +
                gramToAtomScale *
                  e.2.2.2.2.foldl (fun s (i, j) => s + 2 * (getMatEntry gp i j - getMatEntry gm i j)) 0)) := by
        funext acc ⟨mn, a, b, cIdx, pairs⟩; rfl
      rw [hfn_e, foldl_add_eq_sum, zero_add, int_list_sum_cast]
      have hcongr :
          threeAtomSumBuckets.map
              (fun e : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) =>
                (ThreeAtomCert.intAbs
                  ((e.1 : ℤ) * getListInt p0 e.2.1 * getListInt p1 e.2.2.1 * getListInt p2 e.2.2.2.1 +
                    gramToAtomScale *
                      e.2.2.2.2.foldl (fun s (i, j) =>
                        s + 2 * (getMatEntry gp i j - getMatEntry gm i j)) 0) : ℝ)) =
            threeAtomSumBuckets.map (fun e => (atomDenomEight : ℝ) * |Rs (entrySumVec e)|) := by
        refine List.map_congr_left ?_
        rintro ⟨mn, a, b, cIdx, pairs⟩ he
        obtain ⟨ha8, hb8, hc8, habc, hmn_fact, hp_lt, hp_nd, hp_fin⟩ :=
          threeAtomSumBuckets_spec.2.2 (mn, a, b, cIdx, pairs) he
        dsimp only at ha8 hb8 hc8 habc hmn_fact hp_lt hp_nd hp_fin ⊢
        rw [intAbs_cast, foldl_add_eq_sum, zero_add]
        have hcast_split :
            (((mn : ℤ) * getListInt p0 a * getListInt p1 b * getListInt p2 cIdx +
                gramToAtomScale *
                  (pairs.map (fun p => 2 * (getMatEntry gp p.1 p.2 - getMatEntry gm p.1 p.2))).sum : ℤ) : ℝ) =
              (((mn : ℤ) * getListInt p0 a * getListInt p1 b * getListInt p2 cIdx : ℤ) : ℝ) +
                (gramToAtomScale : ℝ) *
                  (pairs.map (fun p => ((2 * (getMatEntry gp p.1 p.2 - getMatEntry gm p.1 p.2) : ℤ) : ℝ))).sum := by
          rw [Int.cast_add, Int.cast_mul gramToAtomScale, int_list_sum_cast]
        rw [hcast_split]
        have hp0_eq : getListInt p0 a = pAtomScaled a L0 :=
          list_getD_map_range 9 (fun d => pAtomScaled d L0) 0 (by omega)
        have hp1_eq : getListInt p1 b = pAtomScaled b L1 :=
          list_getD_map_range 9 (fun d => pAtomScaled d L1) 0 (by omega)
        have hp2_eq : getListInt p2 cIdx = pAtomScaled cIdx L2 :=
          list_getD_map_range 9 (fun d => pAtomScaled d L2) 0 (by omega)
        have hfval_eq :
            (((mn : ℤ) * getListInt p0 a * getListInt p1 b * getListInt p2 cIdx : ℤ) : ℝ) =
              (atomDenomEight : ℝ) *
                ∏ j : Fin 3, pPoly (entrySumVec (mn, a, b, cIdx, pairs) j) (uToLam u j) := by
          rw [hp0_eq, hp1_eq, hp2_eq]
          push_cast
          rw [pAtomScaled_cast ha8 L0, pAtomScaled_cast hb8 L1, pAtomScaled_cast hc8 L2]
          have hmn_r :
              (mn : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial cIdx : ℝ) =
                40320 := by
            exact_mod_cast hmn_fact
          have hpow_r : (768 : ℝ) ^ a * (768 : ℝ) ^ b * (768 : ℝ) ^ cIdx = (768 : ℝ) ^ 8 := by
            rw [← pow_add, ← pow_add, habc]
          have hprod3 :
              (∏ j : Fin 3, pPoly (entrySumVec (mn, a, b, cIdx, pairs) j) (uToLam u j)) =
                pPoly a ((L0 : ℝ) / 768) * pPoly b ((L1 : ℝ) / 768) * pPoly cIdx ((L2 : ℝ) / 768) := by
            rw [Fin.prod_univ_three, hlam0, hlam1, hlam2]
            rfl
          rw [hprod3]
          unfold atomDenomEight
          push_cast
          calc
            (mn : ℝ) * ((Nat.factorial a : ℝ) * 768 ^ a * pPoly a ((L0 : ℝ) / 768)) *
                ((Nat.factorial b : ℝ) * 768 ^ b * pPoly b ((L1 : ℝ) / 768)) *
                ((Nat.factorial cIdx : ℝ) * 768 ^ cIdx * pPoly cIdx ((L2 : ℝ) / 768))
                = ((mn : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial cIdx : ℝ)) *
                    ((768 : ℝ) ^ a * (768 : ℝ) ^ b * (768 : ℝ) ^ cIdx) *
                    (pPoly a ((L0 : ℝ) / 768) * pPoly b ((L1 : ℝ) / 768) *
                      pPoly cIdx ((L2 : ℝ) / 768)) := by ring
            _ = 40320 * (768 : ℝ) ^ 8 *
                  (pPoly a ((L0 : ℝ) / 768) * pPoly b ((L1 : ℝ) / 768) *
                    pPoly cIdx ((L2 : ℝ) / 768)) := by rw [hmn_r, hpow_r]
            _ = 4879892822821969403911864320 *
                  (pPoly a ((L0 : ℝ) / 768) * pPoly b ((L1 : ℝ) / 768) *
                    pPoly cIdx ((L2 : ℝ) / 768)) := by norm_num
        have hpsum_map :
            pairs.map (fun p : ℕ × ℕ =>
                ((2 * (getMatEntry gp p.1 p.2 - getMatEntry gm p.1 p.2) : ℤ) : ℝ)) =
              (pairs.map pairToFin15).map
                (fun q : Fin 15 × Fin 15 => (16777216 : ℝ) * (2 * (Pp q.1 q.2 - Pm q.1 q.2))) := by
          rw [List.map_map]
          refine List.map_congr_left fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := hp_lt p hp
          have hq1 : (pairToFin15 p).1.1 = p.1 := Nat.mod_eq_of_lt hp1
          have hq2 : (pairToFin15 p).2.1 = p.2 := Nat.mod_eq_of_lt hp2
          push_cast
          dsimp only [Function.comp]
          rw [← hq1, ← hq2, hgp_eq (pairToFin15 p).1 (pairToFin15 p).2,
            hgm_eq (pairToFin15 p).1 (pairToFin15 p).2]
          ring
        rw [hfval_eq, hpsum_map, nodup_sum_map_eq_toFinset_sum _ hp_nd, hp_fin,
          ← Finset.mul_sum, ← mul_assoc, hscale_eq, ← mul_add, abs_mul,
          abs_of_pos haden_pos]
      rw [hcongr]
      have hpull :
          (threeAtomSumBuckets.map (fun e => (atomDenomEight : ℝ) * |Rs (entrySumVec e)|)).sum =
            ((threeAtomSumBuckets.map entrySumVec).map
              (fun ν => (atomDenomEight : ℝ) * |Rs ν|)).sum := by
        rw [List.map_map]; rfl
      rw [hpull, nodup_sum_map_eq_toFinset_sum _ threeAtomSumBuckets_spec.1,
        threeAtomSumBuckets_spec.2.1, ← Finset.mul_sum]
    have hsos := genAtomicInner_eighth_le_of_laurent_sos kappaThree kappaThree_sum
      (uToLam u) Lp Lm α hα
    dsimp only at hsos
    let M_maj : ℝ := R0 + 2 * (∑ d ∈ diffVecSet kappaThree, |Rd d|) + (∑ ν ∈ multiIdx 3 8, |Rs ν|)
    have hM_nn : 0 ≤ M_maj := by
      have hR0_nn : 0 ≤ R0 := by
        refine Finset.sum_nonneg fun i _ => ?_
        have h1 : 0 ≤ Pp i i := Finset.sum_nonneg fun k _ => mul_self_nonneg (Lp i k)
        have h2 : 0 ≤ Pm i i := Finset.sum_nonneg fun k _ => mul_self_nonneg (Lm i k)
        linarith
      have hRd_nn : 0 ≤ ∑ d ∈ diffVecSet kappaThree, |Rd d| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hRs_nn : 0 ≤ ∑ ν ∈ multiIdx 3 8, |Rs ν| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [M_maj]; linarith
    let mExp : ℕ := 96 + 2 * (cl.uFirst + cl.uSecond + cl.uThird)
    have hsum_lam : -(∑ j : Fin 3, uToLam u j) = -(mExp : ℝ) / 256 := by
      rw [sum_uToLam, Fin.sum_univ_three]
      dsimp [u, mExp]; push_cast; ring
    have hexp_le : Real.exp (-(∑ j : Fin 3, uToLam u j)) ≤
        (ThreeAtomCert.powHi mExp : ℝ) / (ThreeAtomCert.fpScale : ℝ) := by
      rw [hsum_lam, three_powHi_eq]
      exact exp_le_powHi30 (by dsimp [mExp]; omega)
    let exU : ℤ := gramToAtomScale * (r0_int + 2 * rd_int) + rs_int
    have hexU_eq : (exU : ℝ) = (atomDenomEight : ℝ) * M_maj := by
      dsimp [exU, M_maj]
      rw [mul_add, Int.cast_add, Int.cast_add, hr0_eq, hrd_eq, hrs_eq]
      ring
    have hfp_pos : (0 : ℝ) < (ThreeAtomCert.fpScale : ℝ) := by
      unfold ThreeAtomCert.fpScale; norm_num
    have hcert_r :
        (1000000000 : ℝ) * (ThreeAtomCert.powHi mExp : ℝ) * ((atomDenomEight : ℝ) * M_maj) ≤
          (cl.ubNano : ℝ) * (ThreeAtomCert.fpScale : ℝ) * (atomDenomEight : ℝ) := by
      rw [← hexU_eq]
      have hcast :
          ((1000000000 * (ThreeAtomCert.powHi mExp : ℤ) * exU : ℤ) : ℝ) ≤
            (((cl.ubNano : ℤ) * (ThreeAtomCert.fpScale : ℤ) * atomDenomEight : ℤ) : ℝ) := by
        exact_mod_cast h
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hcast
    have hdiv_le :
        ((ThreeAtomCert.powHi mExp : ℝ) / (ThreeAtomCert.fpScale : ℝ)) * M_maj ≤
          (cl.ubNano : ℝ) / 1000000000 := by
      have hden_pos : (0 : ℝ) < (ThreeAtomCert.fpScale : ℝ) * 1000000000 * (atomDenomEight : ℝ) := by
        positivity
      have hmul :
          (((ThreeAtomCert.powHi mExp : ℝ) / (ThreeAtomCert.fpScale : ℝ)) * M_maj) *
              ((ThreeAtomCert.fpScale : ℝ) * 1000000000 * (atomDenomEight : ℝ)) ≤
            ((cl.ubNano : ℝ) / 1000000000) *
              ((ThreeAtomCert.fpScale : ℝ) * 1000000000 * (atomDenomEight : ℝ)) := by
        have hl :
            (((ThreeAtomCert.powHi mExp : ℝ) / (ThreeAtomCert.fpScale : ℝ)) * M_maj) *
                ((ThreeAtomCert.fpScale : ℝ) * 1000000000 * (atomDenomEight : ℝ)) =
              1000000000 * (ThreeAtomCert.powHi mExp : ℝ) * ((atomDenomEight : ℝ) * M_maj) := by
          field_simp [hfp_pos.ne']
        have hr :
            ((cl.ubNano : ℝ) / 1000000000) *
                ((ThreeAtomCert.fpScale : ℝ) * 1000000000 * (atomDenomEight : ℝ)) =
              (cl.ubNano : ℝ) * (ThreeAtomCert.fpScale : ℝ) * (atomDenomEight : ℝ) := by
          field_simp
        rw [hl, hr]
        exact hcert_r
      exact le_of_mul_le_mul_right hmul hden_pos
    exact hsos.trans ((mul_le_mul_of_nonneg_right hexp_le hM_nn).trans hdiv_le)
  · simp [decide_eq_false hpre] at h

private lemma checkThreeAtomSosList_sound :
    ∀ {cs : List ThreeAtomSosClaim} {ws : List ThreeAtomSosWitness},
      checkThreeAtomSosList cs ws = true → ∀ c ∈ cs, ThreeAtomSosValid c
  | [], [], _, _, hc => by simp at hc
  | [], _ :: _, h, _, _ => by simp [checkThreeAtomSosList] at h
  | _ :: _, [], h, _, _ => by simp [checkThreeAtomSosList] at h
  | c :: cs, w :: ws, h, c', hc' => by
      simp only [checkThreeAtomSosList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hc' with rfl | hmem
      · exact checkThreeAtomSosPair_sound h.1
      · exact checkThreeAtomSosList_sound h.2 c' hmem

private lemma sosAppend_valid {xs ys : List ThreeAtomSosClaim}
    (hx : ∀ c ∈ xs, ThreeAtomSosValid c) (hy : ∀ c ∈ ys, ThreeAtomSosValid c) :
    ∀ c ∈ xs ++ ys, ThreeAtomSosValid c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hx c h
  · exact hy c h

private lemma sosClaimsZeroFirstRegion_valid :
    ∀ cl ∈ sosClaimsZeroFirstRegion, ThreeAtomSosValid cl := by
  unfold sosClaimsZeroFirstRegion
  exact sosAppend_valid (sosAppend_valid (sosAppend_valid (sosAppend_valid
    (sosAppend_valid (sosAppend_valid (sosAppend_valid (sosAppend_valid
      (sosAppend_valid (sosAppend_valid (sosAppend_valid
        (checkThreeAtomSosList_sound sosOriginVertexCluster_valid)
        (checkThreeAtomSosList_sound sosEqualMassSpineLow_valid))
        (checkThreeAtomSosList_sound sosEqualMassSpineMid_valid))
        (checkThreeAtomSosList_sound sosEqualMassSpineHigh_valid))
        (checkThreeAtomSosList_sound sosZeroFirstZeroSecondLowThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstZeroSecondMidThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstZeroSecondHighThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstTinySecondLowThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstTinySecondHighThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstSmallSecondLowThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstSmallSecondHighThird_valid))
        (checkThreeAtomSosList_sound sosZeroFirstModerateSecondBand_valid)

private lemma sosClaimsMidFirstRegion_valid :
    ∀ cl ∈ sosClaimsMidFirstRegion, ThreeAtomSosValid cl := by
  unfold sosClaimsMidFirstRegion
  exact sosAppend_valid (sosAppend_valid (sosAppend_valid (sosAppend_valid
    (sosAppend_valid (sosAppend_valid (sosAppend_valid (sosAppend_valid
      (sosAppend_valid (sosAppend_valid (sosAppend_valid
        (checkThreeAtomSosList_sound sosZeroFirstWideSecondLowThird_valid)
        (checkThreeAtomSosList_sound sosZeroFirstWideSecondHighThird_valid))
        (checkThreeAtomSosList_sound sosTinyFirstZeroSecondBand_valid))
        (checkThreeAtomSosList_sound sosTinyFirstSmallSecondBand_valid))
        (checkThreeAtomSosList_sound sosTinyFirstModerateSecondBand_valid))
        (checkThreeAtomSosList_sound sosTinyFirstWideSecondBand_valid))
        (checkThreeAtomSosList_sound sosVerySmallFirstLowSecondBand_valid))
        (checkThreeAtomSosList_sound sosVerySmallFirstMidSecondBand_valid))
        (checkThreeAtomSosList_sound sosVerySmallFirstHighSecondBand_valid))
        (checkThreeAtomSosList_sound sosSmallFirstZeroSecondBand_valid))
        (checkThreeAtomSosList_sound sosSmallFirstLowSecondBand_valid))
        (checkThreeAtomSosList_sound sosSmallFirstMidSecondBand_valid)

private lemma sosClaimsOuterFirstRegion_valid :
    ∀ cl ∈ sosClaimsOuterFirstRegion, ThreeAtomSosValid cl := by
  unfold sosClaimsOuterFirstRegion
  exact sosAppend_valid (sosAppend_valid (sosAppend_valid (sosAppend_valid
    (sosAppend_valid (sosAppend_valid (sosAppend_valid (sosAppend_valid
      (sosAppend_valid (sosAppend_valid (sosAppend_valid
        (checkThreeAtomSosList_sound sosSmallFirstHighSecondBand_valid)
        (checkThreeAtomSosList_sound sosLowerMidFirstZeroSecondBand_valid))
        (checkThreeAtomSosList_sound sosLowerMidFirstLowSecondBand_valid))
        (checkThreeAtomSosList_sound sosLowerMidFirstHighSecondBand_valid))
        (checkThreeAtomSosList_sound sosMidFirstLowSecondBand_valid))
        (checkThreeAtomSosList_sound sosMidFirstHighSecondBand_valid))
        (checkThreeAtomSosList_sound sosUpperMidFirstLowSecondBand_valid))
        (checkThreeAtomSosList_sound sosUpperMidFirstHighSecondBand_valid))
        (checkThreeAtomSosList_sound sosLargeFirstLowSecondBand_valid))
        (checkThreeAtomSosList_sound sosLargeFirstHighSecondBand_valid))
        (checkThreeAtomSosList_sound sosWideFirstInnerBand_valid))
        (checkThreeAtomSosList_sound sosWideFirstOuterFrontierBand_valid)

private lemma allThreeAtomSosClaims_valid :
    ∀ cl ∈ allThreeAtomSosClaims, ThreeAtomSosValid cl := by
  unfold allThreeAtomSosClaims
  exact sosAppend_valid
    (sosAppend_valid sosClaimsZeroFirstRegion_valid sosClaimsMidFirstRegion_valid)
    sosClaimsOuterFirstRegion_valid

private def CornerTreeNodesIn (xs : List ThreeAtomSosClaim) : CornerSearchTree → Prop
  | .nil => True
  | .node cl l r => cl ∈ xs ∧ CornerTreeNodesIn xs l ∧ CornerTreeNodesIn xs r

private lemma buildCornerSearchTree_nodesIn :
    ∀ (fuel : ℕ) (ys xs : List ThreeAtomSosClaim),
      (∀ cl ∈ ys, cl ∈ xs) → CornerTreeNodesIn xs (buildCornerSearchTree fuel ys)
  | 0, _, _, _ => trivial
  | _ + 1, [], _, _ => trivial
  | fuel + 1, y :: ys, xs, hsub => by
      unfold buildCornerSearchTree
      dsimp only
      cases hdrop : List.drop ((y :: ys).length / 2) (y :: ys) with
      | nil => trivial
      | cons cl right =>
          dsimp only [CornerTreeNodesIn]
          have hmem_drop : ∀ z ∈ cl :: right, z ∈ y :: ys := by
            intro z hz; rw [← hdrop] at hz; exact List.mem_of_mem_drop hz
          refine ⟨hsub cl (hmem_drop cl List.mem_cons_self), ?_, ?_⟩
          · exact buildCornerSearchTree_nodesIn fuel _ xs
              (fun z hz => hsub z (List.mem_of_mem_take hz))
          · exact buildCornerSearchTree_nodesIn fuel right xs
              (fun z hz => hsub z (hmem_drop z (List.mem_cons_of_mem cl hz)))

private lemma lookupCornerClaim_mem :
    ∀ (t : CornerSearchTree) (xs : List ThreeAtomSosClaim) (u0 u1 u2 : ℕ)
      (cl : ThreeAtomSosClaim),
      CornerTreeNodesIn xs t → lookupCornerClaim t u0 u1 u2 = some cl → cl ∈ xs
  | .nil, _, _, _, _, _, _, h => by simp [lookupCornerClaim] at h
  | .node cl0 l r, xs, u0, u1, u2, cl, ⟨hcl0, hl, hr⟩, h => by
      unfold lookupCornerClaim at h
      cases hcmp : cmpTriple u0 u1 u2 cl0.uFirst cl0.uSecond cl0.uThird with
      | lt =>
          simp only [hcmp] at h
          exact lookupCornerClaim_mem l xs u0 u1 u2 cl hl h
      | gt =>
          simp only [hcmp] at h
          exact lookupCornerClaim_mem r xs u0 u1 u2 cl hr h
      | eq =>
          simp only [hcmp, Option.some.injEq] at h
          subst h; exact hcl0

private lemma evalCornerNano_sound {soss : List ThreeAtomSosClaim}
    (hsoss : ∀ cl ∈ soss, ThreeAtomSosValid cl)
    {sbst : CornerSearchTree} (ht : CornerTreeNodesIn soss sbst)
    {u0 u1 u2 b : ℕ} (heval : evalCornerNano sbst u0 u1 u2 = some b) :
    ∀ α : Fin 3 → ℂ, (∀ r : Fin 3, ‖α r‖ = 1) →
      ‖taylorCoeff
          (genAtomicInner
            (uToLam (fun r : Fin 3 =>
              if r.1 = 0 then (u0 : ℝ) / 128
              else if r.1 = 1 then (u1 : ℝ) / 128
              else (u2 : ℝ) / 128)) α) 8‖ ≤
        (b : ℝ) / 1000000000 := by
  unfold evalCornerNano at heval
  cases hlook : lookupCornerClaim sbst u0 u1 u2 with
  | none => simp [hlook] at heval
  | some cl =>
      simp only [hlook] at heval
      by_cases hcond : cl.uFirst = u0 ∧ cl.uSecond = u1 ∧ cl.uThird = u2
      · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at heval
        subst heval
        have hmem := lookupCornerClaim_mem sbst _ u0 u1 u2 cl ht hlook
        have hvalid := hsoss cl hmem
        unfold ThreeAtomSosValid at hvalid
        simpa only [hcond.1, hcond.2.1, hcond.2.2] using hvalid
      · simp [decide_eq_false hcond] at heval

/-! ## Section 4: Three-Atom Bisection Tree Soundness and Master `4 ≤ N ≤ 7` Reduction -/

private def vecThree (x0 x1 x2 : ℝ) (r : Fin 3) : ℝ :=
  if r.1 = 0 then x0 else if r.1 = 1 then x1 else x2

private lemma vecThree_update_zero (x0 x1 x2 v : ℝ) :
    Function.update (vecThree x0 x1 x2) 0 v = vecThree v x1 x2 := by
  funext r; fin_cases r <;> rfl

private lemma vecThree_update_one (x0 x1 x2 v : ℝ) :
    Function.update (vecThree x0 x1 x2) 1 v = vecThree x0 v x2 := by
  funext r; fin_cases r <;> rfl

private lemma vecThree_update_two (x0 x1 x2 v : ℝ) :
    Function.update (vecThree x0 x1 x2) 2 v = vecThree x0 x1 v := by
  funext r; fin_cases r <;> rfl

private lemma vecThree_zero (x0 x1 x2 : ℝ) : vecThree x0 x1 x2 0 = x0 := rfl
private lemma vecThree_one (x0 x1 x2 : ℝ) : vecThree x0 x1 x2 1 = x1 := rfl
private lemma vecThree_two (x0 x1 x2 : ℝ) : vecThree x0 x1 x2 2 = x2 := rfl

private def permEquivThree (pcode : ℕ) : Equiv.Perm (Fin 3) :=
  match pcode with
  | 0 => Equiv.refl (Fin 3)
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | _ => Equiv.swap 0 2

private lemma permEquivThree_val :
    ∀ pcode < 6, ∀ i : Fin 3, (permEquivThree pcode i).1 = permThree pcode i.1 := by
  decide

private def epsCode (ε : Fin 3 → Bool) : ℕ :=
  (if ε 0 then 1 else 0) + (if ε 1 then 2 else 0) + (if ε 2 then 4 else 0)

private def boolTriple (b0 b1 b2 : Bool) : Fin 3 → Bool :=
  Fin.cons b0 (Fin.cons b1 (Fin.cons b2 Fin.elim0))

private lemma permThree_epsCode_eq :
    ∀ pcode < 6, ∀ (b0 b1 b2 : Bool),
      (if b0 then Nat.pow 2 (permThree pcode 0) else 0) +
        (if b1 then Nat.pow 2 (permThree pcode 1) else 0) +
        (if b2 then Nat.pow 2 (permThree pcode 2) else 0) =
      epsCode (boolTriple b0 b1 b2 ∘ (permEquivThree pcode).symm) := by
  decide

private lemma tOp_mono {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    tOp a₁ b₁ c₁ ≤ tOp a₂ b₂ c₂ := by
  have hc2_nn : 0 ≤ c₂ := hc0.trans hc
  unfold tOp
  by_cases hcond : c₁ ≤ 0 ∨ c₁ ≤ |a₁ - b₁|
  · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
    have h0 := tOp_bound a₂ b₂ c₂ 0 hc2_nn ⟨le_rfl, zero_le_one⟩
    have h1 := tOp_bound a₂ b₂ c₂ 1 hc2_nn ⟨zero_le_one, le_rfl⟩
    unfold tOp at h0 h1
    exact max_le (by linarith) (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
    push Not at hcond
    have hc1_pos : 0 < c₁ := hcond.1
    have hab_lt : |a₁ - b₁| < c₁ := hcond.2
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hab_lt
    let s : ℝ := 1 / 2 + (b₁ - a₁) / (2 * c₁)
    have hs0 : 0 ≤ s := by
      dsimp [s]
      have hdiv : -(1 / 2 : ℝ) ≤ (b₁ - a₁) / (2 * c₁) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c₁)]
        linarith
      linarith
    have hs1 : s ≤ 1 := by
      dsimp [s]
      have hdiv : (b₁ - a₁) / (2 * c₁) ≤ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c₁)]
        linarith
      linarith
    have hident :
        (a₁ + b₁) / 2 + c₁ / 4 + (a₁ - b₁) ^ 2 / (4 * c₁) =
          (1 - s) * a₁ + s * b₁ + c₁ * s * (1 - s) := by
      dsimp [s]
      field_simp [hc1_pos.ne']
      ring
    have hle_quad :
        (1 - s) * a₁ + s * b₁ + c₁ * s * (1 - s) ≤
          (1 - s) * a₂ + s * b₂ + c₂ * s * (1 - s) := by
      have hs1_nn : 0 ≤ 1 - s := by linarith
      have hss_nn : 0 ≤ s * (1 - s) := mul_nonneg hs0 hs1_nn
      nlinarith [mul_le_mul_of_nonneg_left ha hs1_nn,
        mul_le_mul_of_nonneg_left hb hs0,
        mul_le_mul_of_nonneg_right hc hss_nn]
    have hbound := tOp_bound a₂ b₂ c₂ s hc2_nn ⟨hs0, hs1⟩
    unfold tOp at hbound
    linarith

private lemma tOp_le_tRelaxNano {a b c : ℝ} {A B C : ℤ}
    (ha : a ≤ (A : ℝ) / 1000000000)
    (hb : b ≤ (B : ℝ) / 1000000000)
    (hc0 : 0 ≤ c)
    (hc : c ≤ (C : ℝ) / 1000000000) :
    tOp a b c ≤ (tRelaxNano A B C : ℝ) / 1000000000 := by
  refine (tOp_mono ha hb hc0 hc).trans ?_
  unfold tOp tRelaxNano
  by_cases hcond : C ≤ 0 ∨ C ≤ ThreeAtomCert.intAbs (A - B)
  · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
    have hcond_r :
        (C : ℝ) / 1000000000 ≤ 0 ∨
          (C : ℝ) / 1000000000 ≤ |(A : ℝ) / 1000000000 - (B : ℝ) / 1000000000| := by
      rcases hcond with hC0 | hCab
      · left
        have : (C : ℝ) ≤ 0 := by exact_mod_cast hC0
        linarith
      · right
        have hCab_r : (C : ℝ) ≤ |(A : ℝ) - (B : ℝ)| := by
          rw [← Int.cast_sub, ← intAbs_cast]
          exact_mod_cast hCab
        have hab_div :
            |(A : ℝ) / 1000000000 - (B : ℝ) / 1000000000| = |(A : ℝ) - (B : ℝ)| / 1000000000 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
        rw [hab_div]
        linarith
    rw [ite_eq_left_iff.mpr (fun h => (h hcond_r).elim), intMax_cast]
    rcases le_total (A : ℝ) (B : ℝ) with hAB | hBA
    · rw [max_eq_right hAB, max_eq_right (by linarith)]
    · rw [max_eq_left hBA, max_eq_left (by linarith)]
  · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
    push Not at hcond
    have hC_pos : 0 < C := hcond.1
    have hCab_lt : ThreeAtomCert.intAbs (A - B) < C := hcond.2
    have hC_pos_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
    have hcond_r :
        ¬ ((C : ℝ) / 1000000000 ≤ 0 ∨
            (C : ℝ) / 1000000000 ≤ |(A : ℝ) / 1000000000 - (B : ℝ) / 1000000000|) := by
      push Not
      refine ⟨div_pos hC_pos_r (by norm_num), ?_⟩
      have hlt_r : |(A : ℝ) - (B : ℝ)| < (C : ℝ) := by
        rw [← Int.cast_sub, ← intAbs_cast]
        exact_mod_cast hCab_lt
      have hab_div :
          |(A : ℝ) / 1000000000 - (B : ℝ) / 1000000000| = |(A : ℝ) - (B : ℝ)| / 1000000000 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      rw [hab_div]
      linarith
    rw [ite_eq_right_iff.mpr (fun h => (hcond_r h).elim)]
    obtain ⟨m, hC_eq⟩ : ∃ m : ℕ, C = ((m + 1 : ℕ) : ℤ) := by
      rcases C with (_ | m) | m
      · exfalso; exact lt_irrefl 0 hC_pos
      · exact ⟨m, rfl⟩
      · exfalso; exact not_lt_of_gt hC_pos (Int.negSucc_lt_zero m)
    rw [hC_eq]
    have h4C : (4 : ℤ) * ((m + 1 : ℕ) : ℤ) = Int.ofNat (4 * m + 3 + 1) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    have hC_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have halg :
        ((A : ℝ) / 1000000000 + (B : ℝ) / 1000000000) / 2 +
          (((m + 1 : ℕ) : ℤ) : ℝ) / 1000000000 / 4 +
          ((A : ℝ) / 1000000000 - (B : ℝ) / 1000000000) ^ 2 /
            (4 * ((((m + 1 : ℕ) : ℤ) : ℝ) / 1000000000)) =
        (((2 * ((m + 1 : ℕ) : ℤ) * (A + B) + ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) +
            (A - B) * (A - B) : ℤ) : ℝ) /
          ((4 * m + 3 + 1 : ℕ) : ℝ)) / 1000000000 := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1_ne]
      ring
    rw [halg, h4C]
    have hceil := div_le_ceilDiv
      (2 * ((m + 1 : ℕ) : ℤ) * (A + B) + ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) + (A - B) * (A - B))
      (4 * m + 3)
    linarith

private lemma sliceMinGridIndex_le (a0 a1 a2 : ℕ) (j : Fin 3) :
    (sliceMinGridIndex a0 a1 a2 j.1 : ℝ) / 128 ≤
      ((3 - j.1 : ℕ) : ℝ) * uToLam (vecThree ((a0 : ℝ) / 128) ((a1 : ℝ) / 128) ((a2 : ℝ) / 128)) j := by
  let a := vecThree ((a0 : ℝ) / 128) ((a1 : ℝ) / 128) ((a2 : ℝ) / 128)
  let L0 : ℕ := 96 + 2 * a0
  let L1 : ℕ := L0 + 3 * a1
  let L2 : ℕ := L1 + 6 * a2
  have hdiv_le : ∀ n : ℕ, ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := fun n => by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast Nat.div_mul_le_self n 6
  fin_cases j
  · dsimp only [Fin.zero_eta, Fin.isValue]
    change (((3 * L0) / 6 : ℕ) : ℝ) / 128 ≤ ((3 : ℕ) : ℝ) * uToLam a 0
    have hlam : uToLam a 0 = (L0 : ℝ) / 768 := by
      unfold uToLam
      have hf : Finset.univ.filter (fun k : Fin 3 => k ≤ (0 : Fin 3)) = {0} := by decide
      rw [hf, Finset.sum_singleton]; dsimp [a, vecThree, L0]; push_cast; ring
    have h1 := hdiv_le (3 * L0)
    rw [hlam]; push_cast at h1 ⊢; linarith
  · dsimp only [Fin.mk_one, Fin.isValue]
    change (((2 * L1) / 6 : ℕ) : ℝ) / 128 ≤ ((2 : ℕ) : ℝ) * uToLam a 1
    have hlam : uToLam a 1 = (L1 : ℝ) / 768 := by
      unfold uToLam
      have hf : Finset.univ.filter (fun k : Fin 3 => k ≤ (1 : Fin 3)) = {0, 1} := by decide
      rw [hf, Finset.sum_pair (by decide)]; dsimp [a, vecThree, L1, L0]; push_cast; ring
    have h1 := hdiv_le (2 * L1)
    rw [hlam]; push_cast at h1 ⊢; linarith
  · dsimp only
    change (((1 * L2) / 6 : ℕ) : ℝ) / 128 ≤ ((1 : ℕ) : ℝ) * uToLam a 2
    have hlam : uToLam a 2 = (L2 : ℝ) / 768 := by
      unfold uToLam
      have hf : Finset.univ.filter (fun k : Fin 3 => k ≤ (2 : Fin 3)) = {0, 1, 2} := by decide
      rw [hf]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      dsimp [a, vecThree, L2, L1, L0]; push_cast; ring
    have h1 := hdiv_le (1 * L2)
    rw [hlam]; push_cast at h1 ⊢; linarith

private lemma checkThreeAtomTreeAux_sound
    {b2s : List B2IntervalBound}
    (hb2s : ∀ b ∈ b2s, ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x → B2UpperAt x ((b.ubMicro : ℝ) / 1000000))
    {b2t : B2SearchTree} (hb2t : B2TreeNodesIn b2s b2t)
    {soss : List ThreeAtomSosClaim} (hsoss : ∀ cl ∈ soss, ThreeAtomSosValid cl)
    {sbst : CornerSearchTree} (hsbst : CornerTreeNodesIn soss sbst) :
    ∀ (t : ThreeAtomBisectionTree) (a0 a1 a2 w0 w1 w2 : ℕ),
      checkThreeAtomTreeAux b2t sbst t a0 a1 a2 w0 w1 w2 = true →
      ∃ tree : SubdivTree 3,
        SubdivTreeValid
          (vecThree ((a0 : ℝ) / 128) ((a1 : ℝ) / 128) ((a2 : ℝ) / 128))
          (vecThree ((w0 : ℝ) / 128) ((w1 : ℝ) / 128) ((w2 : ℝ) / 128))
          (7357 / 10000) tree
  | .split j left right, a0, a1, a2, w0, w1, w2, h => by
      unfold checkThreeAtomTreeAux at h
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte] at h
        by_cases hev : w0 % 2 = 0
        · simp only [decide_eq_true hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true] at h
          obtain ⟨tL, hL⟩ :=
            checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst left a0 a1 a2 (w0 / 2) w1 w2 h.1
          obtain ⟨tR, hR⟩ :=
            checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst right (a0 + w0 / 2) a1 a2 (w0 / 2) w1 w2 h.2
          refine ⟨.split 0 tL tR, ?_⟩
          have hhw : ((w0 : ℝ) / 128) / 2 = ((w0 / 2 : ℕ) : ℝ) / 128 := by
            have hw0_eq : 2 * (w0 / 2) = w0 := by omega
            have hw0_r : (2 : ℝ) * ((w0 / 2 : ℕ) : ℝ) = (w0 : ℝ) := by exact_mod_cast hw0_eq
            linarith
          have ha_add : (a0 : ℝ) / 128 + ((w0 : ℝ) / 128) / 2 = ((a0 + w0 / 2 : ℕ) : ℝ) / 128 := by
            rw [hhw]; push_cast; ring
          dsimp only [SubdivTreeValid]
          rw [vecThree_update_zero, vecThree_update_zero, vecThree_zero, vecThree_zero, ha_add, hhw]
          exact ⟨hL, hR⟩
        · simp [decide_eq_false hev] at h
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj1 : j = 1
        · subst hj1
          simp only [↓reduceIte] at h
          by_cases hev : w1 % 2 = 0
          · simp only [decide_eq_true hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true] at h
            obtain ⟨tL, hL⟩ :=
              checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst left a0 a1 a2 w0 (w1 / 2) w2 h.1
            obtain ⟨tR, hR⟩ :=
              checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst right a0 (a1 + w1 / 2) a2 w0 (w1 / 2) w2 h.2
            refine ⟨.split 1 tL tR, ?_⟩
            have hhw : ((w1 : ℝ) / 128) / 2 = ((w1 / 2 : ℕ) : ℝ) / 128 := by
              have hw1_eq : 2 * (w1 / 2) = w1 := by omega
              have hw1_r : (2 : ℝ) * ((w1 / 2 : ℕ) : ℝ) = (w1 : ℝ) := by exact_mod_cast hw1_eq
              linarith
            have ha_add : (a1 : ℝ) / 128 + ((w1 : ℝ) / 128) / 2 = ((a1 + w1 / 2 : ℕ) : ℝ) / 128 := by
              rw [hhw]; push_cast; ring
            dsimp only [SubdivTreeValid]
            rw [vecThree_update_one, vecThree_update_one, vecThree_one, vecThree_one, ha_add, hhw]
            exact ⟨hL, hR⟩
          · simp [decide_eq_false hev] at h
        · simp only [hj1, ↓reduceIte] at h
          by_cases hj2 : j = 2
          · subst hj2
            simp only [↓reduceIte] at h
            by_cases hev : w2 % 2 = 0
            · simp only [decide_eq_true hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true] at h
              obtain ⟨tL, hL⟩ :=
                checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst left a0 a1 a2 w0 w1 (w2 / 2) h.1
              obtain ⟨tR, hR⟩ :=
                checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst right a0 a1 (a2 + w2 / 2) w0 w1 (w2 / 2) h.2
              refine ⟨.split 2 tL tR, ?_⟩
              have hhw : ((w2 : ℝ) / 128) / 2 = ((w2 / 2 : ℕ) : ℝ) / 128 := by
                have hw2_eq : 2 * (w2 / 2) = w2 := by omega
                have hw2_r : (2 : ℝ) * ((w2 / 2 : ℕ) : ℝ) = (w2 : ℝ) := by exact_mod_cast hw2_eq
                linarith
              have ha_add : (a2 : ℝ) / 128 + ((w2 : ℝ) / 128) / 2 = ((a2 + w2 / 2 : ℕ) : ℝ) / 128 := by
                rw [hhw]; push_cast; ring
              dsimp only [SubdivTreeValid]
              rw [vecThree_update_two, vecThree_update_two, vecThree_two, vecThree_two, ha_add, hhw]
              exact ⟨hL, hR⟩
            · simp [decide_eq_false hev] at h
          · simp [hj2] at h
  | .empty, a0, a1, a2, w0, w1, w2, h => by
      simp only [checkThreeAtomTreeAux, decide_eq_true_eq] at h
      refine ⟨.empty, ?_⟩
      unfold SubdivTreeValid
      rw [Fin.sum_univ_three]
      dsimp [vecThree]
      have hr : (3 : ℝ) * (48 + (a0 : ℝ) + (a1 : ℝ) + (a2 : ℝ) + (w0 : ℝ) + (w1 : ℝ) + (w2 : ℝ)) < 1024 := by
        exact_mod_cast h
      linarith
  | .tail, a0, a1, a2, _w0, _w1, _w2, h => by
      simp only [checkThreeAtomTreeAux, decide_eq_true_eq] at h
      refine ⟨.tail, ?_⟩
      unfold SubdivTreeValid
      rw [Fin.sum_univ_three]
      dsimp [vecThree]
      have hr : (448 : ℝ) ≤ 48 + (a0 : ℝ) + (a1 : ℝ) + (a2 : ℝ) := by
        exact_mod_cast h
      linarith
  | .interp rhoQ pcode, a0, a1, a2, w0, w1, w2, h => by
      unfold checkThreeAtomTreeAux at h
      by_cases hp : pcode < 6
      · simp only [decide_eq_true hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hub0 : evalB2Micro b2t (sliceMinGridIndex a0 a1 a2 0) with
        | none => simp [hub0] at h
        | some ub0 =>
        cases hub1 : evalB2Micro b2t (sliceMinGridIndex a0 a1 a2 1) with
        | none => simp [hub0, hub1] at h
        | some ub1 =>
        cases hub2 : evalB2Micro b2t (sliceMinGridIndex a0 a1 a2 2) with
        | none => simp [hub0, hub1, hub2] at h
        | some ub2 =>
        cases hb0 : evalCornerNano sbst a0 a1 a2 with
        | none => simp [hub0, hub1, hub2, hb0] at h
        | some b0 =>
        cases hb1 : evalCornerNano sbst (a0 + w0) a1 a2 with
        | none => simp [hub0, hub1, hub2, hb0, hb1] at h
        | some b1 =>
        cases hb2 : evalCornerNano sbst a0 (a1 + w1) a2 with
        | none => simp [hub0, hub1, hub2, hb0, hb1, hb2] at h
        | some b2 =>
        cases hb3 : evalCornerNano sbst (a0 + w0) (a1 + w1) a2 with
        | none => simp [hub0, hub1, hub2, hb0, hb1, hb2, hb3] at h
        | some b3 =>
        cases hb4 : evalCornerNano sbst a0 a1 (a2 + w2) with
        | none => simp [hub0, hub1, hub2, hb0, hb1, hb2, hb3, hb4] at h
        | some b4 =>
        cases hb5 : evalCornerNano sbst (a0 + w0) a1 (a2 + w2) with
        | none => simp [hub0, hub1, hub2, hb0, hb1, hb2, hb3, hb4, hb5] at h
        | some b5 =>
        cases hb6 : evalCornerNano sbst a0 (a1 + w1) (a2 + w2) with
        | none => simp [hub0, hub1, hub2, hb0, hb1, hb2, hb3, hb4, hb5, hb6] at h
        | some b6 =>
        cases hb7 : evalCornerNano sbst (a0 + w0) (a1 + w1) (a2 + w2) with
        | none => simp [hub0, hub1, hub2, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7] at h
        | some b7 =>
          simp only [hub0, hub1, hub2, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
            decide_eq_true_eq] at h
          let a := vecThree ((a0 : ℝ) / 128) ((a1 : ℝ) / 128) ((a2 : ℝ) / 128)
          let w := vecThree ((w0 : ℝ) / 128) ((w1 : ℝ) / 128) ((w2 : ℝ) / 128)
          let bNano (eps : ℕ) : ℤ :=
            Int.ofNat (match eps with
              | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
              | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7)
          let b : (Fin 3 → Bool) → ℝ := fun ε => (bNano (epsCode ε) : ℝ) / 1000000000
          let M : Fin 3 → ℝ :=
            vecThree ((ub0 : ℝ) / 1000000) ((ub1 : ℝ) / 1000000) ((ub2 : ℝ) / 1000000)
          let ρ : ℝ := (rhoQ : ℝ) / 65536
          let σ : Equiv.Perm (Fin 3) := permEquivThree pcode
          refine ⟨.interp b M ρ σ, ?_⟩
          unfold SubdivTreeValid
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro j; fin_cases j <;> (dsimp [M, vecThree]; positivity)
          · intro ε α hα
            have hcorner_eq :
                ∀ (e0 e1 e2 : Bool),
                  (fun j : Fin 3 =>
                      a j + if (if j.1 = 0 then e0 else if j.1 = 1 then e1 else e2) then w j else 0) =
                    (fun r : Fin 3 =>
                      if r.1 = 0 then (((if e0 then a0 + w0 else a0) : ℕ) : ℝ) / 128
                      else if r.1 = 1 then (((if e1 then a1 + w1 else a1) : ℕ) : ℝ) / 128
                      else (((if e2 then a2 + w2 else a2) : ℕ) : ℝ) / 128) := by
              intro e0 e1 e2
              funext j
              fin_cases j <;>
                (cases e0 <;> cases e1 <;> cases e2 <;>
                  (dsimp [a, w, vecThree]; push_cast; ring))
            have hε_eta :
                (fun j : Fin 3 => a j + if ε j then w j else 0) =
                  (fun j : Fin 3 =>
                    a j + if (if j.1 = 0 then ε 0 else if j.1 = 1 then ε 1 else ε 2) then w j else 0) := by
              funext j; fin_cases j <;> rfl
            rw [hε_eta, hcorner_eq (ε 0) (ε 1) (ε 2)]
            dsimp only [b, bNano, epsCode]
            cases he0 : ε 0 <;> cases he1 : ε 1 <;> cases he2 : ε 2
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb0 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb4 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb2 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb6 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb1 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb5 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb3 α hα
            · simpa [Int.ofNat_eq_natCast] using evalCornerNano_sound hsoss hsbst hb7 α hα
          · intro j x hx_lo _hx_hi
            have hgrid := (sliceMinGridIndex_le a0 a1 a2 j).trans hx_lo
            fin_cases j
            · exact evalB2Micro_sound hb2s hb2t hub0 hgrid
            · exact evalB2Micro_sound hb2s hb2t hub1 hgrid
            · exact evalB2Micro_sound hb2s hb2t hub2 hgrid
          · let t0 : ℝ := (3 : ℝ) / 8 + ∑ j : Fin 3, a j
            let c : Fin 3 → ℝ := fun j => M j * (w j) ^ 2 / 2
            let c0 : ℤ := Int.ofNat ((ub0 * w0 * w0 * 125 + 4095) / 4096)
            let c1 : ℤ := Int.ofNat ((ub1 * w1 * w1 * 125 + 4095) / 4096)
            let c2 : ℤ := Int.ofNat ((ub2 * w2 * w2 * 125 + 4095) / 4096)
            have hc_nn : ∀ i : Fin 3, 0 ≤ (c ∘ σ) i := by
              intro i
              have hM_nn : 0 ≤ M (σ i) := by
                rcases (σ i) with ⟨_ | _ | _ | k, hk⟩ <;> (dsimp [M, vecThree]; positivity)
              dsimp [c]; positivity
            have hceil_4096 : ∀ n : ℕ, (n : ℝ) / 4096 ≤ (((n + 4095) / 4096 : ℕ) : ℝ) := fun n => by
              rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)]
              have hnat : n ≤ ((n + 4095) / 4096) * 4096 := by omega
              exact_mod_cast hnat
            have hc_coord_le : ∀ j : Fin 3,
                c j ≤ (selectCoordInt c0 c1 c2 j.1 : ℝ) / 1000000000 := by
              intro j
              fin_cases j
              · change (ub0 : ℝ) / 1000000 * ((w0 : ℝ) / 128) ^ 2 / 2 ≤ (c0 : ℝ) / 1000000000
                rw [show c0 = (((ub0 * w0 * w0 * 125 + 4095) / 4096 : ℕ) : ℤ) from rfl,
                  Int.cast_natCast]
                have h1 := hceil_4096 (ub0 * w0 * w0 * 125)
                have hrew : (ub0 : ℝ) / 1000000 * ((w0 : ℝ) / 128) ^ 2 / 2 =
                    (((ub0 * w0 * w0 * 125 : ℕ) : ℝ) / 4096) / 1000000000 := by
                  push_cast; ring
                rw [hrew]; linarith
              · change (ub1 : ℝ) / 1000000 * ((w1 : ℝ) / 128) ^ 2 / 2 ≤ (c1 : ℝ) / 1000000000
                rw [show c1 = (((ub1 * w1 * w1 * 125 + 4095) / 4096 : ℕ) : ℤ) from rfl,
                  Int.cast_natCast]
                have h1 := hceil_4096 (ub1 * w1 * w1 * 125)
                have hrew : (ub1 : ℝ) / 1000000 * ((w1 : ℝ) / 128) ^ 2 / 2 =
                    (((ub1 * w1 * w1 * 125 : ℕ) : ℝ) / 4096) / 1000000000 := by
                  push_cast; ring
                rw [hrew]; linarith
              · change (ub2 : ℝ) / 1000000 * ((w2 : ℝ) / 128) ^ 2 / 2 ≤ (c2 : ℝ) / 1000000000
                rw [show c2 = (((ub2 * w2 * w2 * 125 + 4095) / 4096 : ℕ) : ℤ) from rfl,
                  Int.cast_natCast]
                have h1 := hceil_4096 (ub2 * w2 * w2 * 125)
                have hrew : (ub2 : ℝ) / 1000000 * ((w2 : ℝ) / 128) ^ 2 / 2 =
                    (((ub2 * w2 * w2 * 125 : ℕ) : ℝ) / 4096) / 1000000000 := by
                  push_cast; ring
                rw [hrew]; linarith
            have hc_perm_le : ∀ i : Fin 3,
                (c ∘ σ) i ≤ (selectCoordInt c0 c1 c2 (permThree pcode i.1) : ℝ) / 1000000000 := by
              intro i
              dsimp only [Function.comp]
              rw [← permEquivThree_val pcode hp i]
              exact hc_coord_le (σ i)
            let p0 := permThree pcode 0
            let p1 := permThree pcode 1
            let p2 := permThree pcode 2
            let initVal (mask : ℕ) : ℤ :=
              let bit0 := (mask / 1) % 2 = 1
              let bit1 := (mask / 2) % 2 = 1
              let bit2 := (mask / 4) % 2 = 1
              let eps := (if bit0 then Nat.pow 2 p0 else 0) +
                         (if bit1 then Nat.pow 2 p1 else 0) +
                         (if bit2 then Nat.pow 2 p2 else 0)
              let dot128 : ℤ := Int.ofNat
                ((if bit0 then selectCoordNat w0 w1 w2 p0 else 0) +
                 (if bit1 then selectCoordNat w0 w1 w2 p1 else 0) +
                 (if bit2 then selectCoordNat w0 w1 w2 p2 else 0))
              bNano eps - ThreeAtomCert.floorDiv (rhoQ * dot128 * 1000000000) 8388608
            let val : (Fin 3 → Bool) → ℝ :=
              fun mask => b (mask ∘ σ.symm) - ρ * ∑ i : Fin 3, if mask i then w (σ i) else 0
            have hw_sel : ∀ i : Fin 3,
                w (σ i) = ((selectCoordNat w0 w1 w2 (permThree pcode i.1) : ℕ) : ℝ) / 128 := by
              intro i
              have hval : (σ i).1 = permThree pcode i.1 := permEquivThree_val pcode hp i
              dsimp only [w, vecThree]
              rw [hval]
              have hlt3 : permThree pcode i.1 < 3 := by
                rw [← hval]; exact (σ i).2
              unfold selectCoordNat
              rcases h : permThree pcode i.1 with _ | _ | _ | k
              · simp
              · simp
              · simp
              · omega
            have hval_le :
                ∀ (e0 e1 e2 : Bool),
                  val (boolTriple e0 e1 e2) ≤
                    (initVal ((if e0 then 1 else 0) + (if e1 then 2 else 0) + (if e2 then 4 else 0)) : ℝ) /
                      1000000000 := by
              intro e0 e1 e2
              let m : ℕ := (if e0 then 1 else 0) + (if e1 then 2 else 0) + (if e2 then 4 else 0)
              have hb0_eq : ((m / 1) % 2 = 1) ↔ e0 = true := by
                cases e0 <;> cases e1 <;> cases e2 <;> decide
              have hb1_eq : ((m / 2) % 2 = 1) ↔ e1 = true := by
                cases e0 <;> cases e1 <;> cases e2 <;> decide
              have hb2_eq : ((m / 4) % 2 = 1) ↔ e2 = true := by
                cases e0 <;> cases e1 <;> cases e2 <;> decide
              have heps_eq :
                  (if (m / 1) % 2 = 1 then Nat.pow 2 p0 else 0) +
                    (if (m / 2) % 2 = 1 then Nat.pow 2 p1 else 0) +
                    (if (m / 4) % 2 = 1 then Nat.pow 2 p2 else 0) =
                  epsCode (boolTriple e0 e1 e2 ∘ σ.symm) := by
                simp only [hb0_eq, hb1_eq, hb2_eq]
                exact permThree_epsCode_eq pcode hp e0 e1 e2
              let dotNat : ℕ :=
                (if (m / 1) % 2 = 1 then selectCoordNat w0 w1 w2 p0 else 0) +
                  (if (m / 2) % 2 = 1 then selectCoordNat w0 w1 w2 p1 else 0) +
                  (if (m / 4) % 2 = 1 then selectCoordNat w0 w1 w2 p2 else 0)
              have hdot_eq :
                  (∑ i : Fin 3, if boolTriple e0 e1 e2 i then w (σ i) else 0) =
                    (dotNat : ℝ) / 128 := by
                rw [Fin.sum_univ_three]
                have h0 := hw_sel 0
                have h1 := hw_sel 1
                have h2 := hw_sel 2
                have hb_eval0 : boolTriple e0 e1 e2 0 = e0 := rfl
                have hb_eval1 : boolTriple e0 e1 e2 1 = e1 := rfl
                have hb_eval2 : boolTriple e0 e1 e2 2 = e2 := rfl
                rw [hb_eval0, hb_eval1, hb_eval2, h0, h1, h2]
                dsimp only [dotNat, p0, p1, p2]
                simp only [hb0_eq, hb1_eq, hb2_eq, Fin.val_zero, Fin.val_one, Fin.val_two]
                cases e0 <;> cases e1 <;> cases e2 <;> simp <;> ring
              dsimp only [val, initVal]
              change b (boolTriple e0 e1 e2 ∘ σ.symm) -
                  ρ * (∑ i : Fin 3, if boolTriple e0 e1 e2 i then w (σ i) else 0) ≤
                ((bNano
                    ((if (m / 1) % 2 = 1 then Nat.pow 2 p0 else 0) +
                     (if (m / 2) % 2 = 1 then Nat.pow 2 p1 else 0) +
                     (if (m / 4) % 2 = 1 then Nat.pow 2 p2 else 0)) -
                  ThreeAtomCert.floorDiv (rhoQ * Int.ofNat dotNat * 1000000000) 8388608 : ℤ) : ℝ) /
                  1000000000
              rw [heps_eq, hdot_eq, Int.cast_sub, sub_div]
              dsimp only [b, ρ]
              have hfdiv := floorDiv_le_div (rhoQ * Int.ofNat dotNat * 1000000000) 8388607
              change (ThreeAtomCert.floorDiv (rhoQ * Int.ofNat dotNat * 1000000000) 8388608 : ℝ) ≤
                ((rhoQ * Int.ofNat dotNat * 1000000000 : ℤ) : ℝ) / (8388608 : ℝ) at hfdiv
              simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hfdiv ⊢
              have hmul_eq : (rhoQ : ℝ) / 65536 * ((dotNat : ℝ) / 128) =
                  ((rhoQ : ℝ) * (dotNat : ℝ) * 1000000000 / 8388608) / 1000000000 := by ring
              rw [hmul_eq]
              linarith
            let q00 := tRelaxNano (initVal 0) (initVal 1) (selectCoordInt c0 c1 c2 p0)
            let q01 := tRelaxNano (initVal 2) (initVal 3) (selectCoordInt c0 c1 c2 p0)
            let q02 := tRelaxNano (initVal 4) (initVal 5) (selectCoordInt c0 c1 c2 p0)
            let q03 := tRelaxNano (initVal 6) (initVal 7) (selectCoordInt c0 c1 c2 p0)
            let q10 := tRelaxNano q00 q01 (selectCoordInt c0 c1 c2 p1)
            let q11 := tRelaxNano q02 q03 (selectCoordInt c0 c1 c2 p1)
            let q20 := tRelaxNano q10 q11 (selectCoordInt c0 c1 c2 p2)
            have hq00 : tOp (val (boolTriple false false false)) (val (boolTriple true false false))
                ((c ∘ σ) 0) ≤ (q00 : ℝ) / 1000000000 :=
              tOp_le_tRelaxNano (hval_le false false false) (hval_le true false false)
                (hc_nn 0) (hc_perm_le 0)
            have hq01 : tOp (val (boolTriple false true false)) (val (boolTriple true true false))
                ((c ∘ σ) 0) ≤ (q01 : ℝ) / 1000000000 :=
              tOp_le_tRelaxNano (hval_le false true false) (hval_le true true false)
                (hc_nn 0) (hc_perm_le 0)
            have hq02 : tOp (val (boolTriple false false true)) (val (boolTriple true false true))
                ((c ∘ σ) 0) ≤ (q02 : ℝ) / 1000000000 :=
              tOp_le_tRelaxNano (hval_le false false true) (hval_le true false true)
                (hc_nn 0) (hc_perm_le 0)
            have hq03 : tOp (val (boolTriple false true true)) (val (boolTriple true true true))
                ((c ∘ σ) 0) ≤ (q03 : ℝ) / 1000000000 :=
              tOp_le_tRelaxNano (hval_le false true true) (hval_le true true true)
                (hc_nn 0) (hc_perm_le 0)
            have hq10 := tOp_le_tRelaxNano hq00 hq01 (hc_nn 1) (hc_perm_le 1)
            have hq11 := tOp_le_tRelaxNano hq02 hq03 (hc_nn 1) (hc_perm_le 1)
            have hq20 : elimCoords 3 val (c ∘ σ) ≤ (q20 : ℝ) / 1000000000 :=
              tOp_le_tRelaxNano hq10 hq11 (hc_nn 2) (hc_perm_le 2)
            let t0Grid : ℤ := Int.ofNat (48 + a0 + a1 + a2)
            have ht0Grid_r : (t0Grid : ℝ) = 48 + (a0 : ℝ) + (a1 : ℝ) + (a2 : ℝ) := by
              dsimp only [t0Grid]
              rw [Int.ofNat_eq_natCast, Int.cast_natCast]
              push_cast
              ring
            have ht0_eq : t0 = (t0Grid : ℝ) / 128 := by
              rw [show t0 = (3 : ℝ) / 8 + ∑ j : Fin 3, a j from rfl, Fin.sum_univ_three]
              dsimp [a, vecThree]
              rw [ht0Grid_r]
              ring
            let rTerm : ℤ :=
              if 0 ≤ rhoQ then ThreeAtomCert.ceilDiv (rhoQ * (448 - t0Grid) * 1000000000) 8388608
              else ThreeAtomCert.ceilDiv (rhoQ * (1024 - 3 * t0Grid) * 1000000000) 25165824
            have hrTerm_le :
                ρ * (if 0 ≤ ρ then (7 / 2 - t0) else ((8 : ℝ) / 3 - t0)) ≤
                  (rTerm : ℝ) / 1000000000 := by
              dsimp [rTerm, ρ]
              by_cases hrho : 0 ≤ rhoQ
              · have hrho_r : (0 : ℝ) ≤ (rhoQ : ℝ) / 65536 := by
                  have : (0 : ℝ) ≤ (rhoQ : ℝ) := by exact_mod_cast hrho
                  positivity
                simp only [hrho, hrho_r, ↓reduceIte]
                have hcdiv := div_le_ceilDiv (rhoQ * (448 - t0Grid) * 1000000000) 8388607
                change ((rhoQ * (448 - t0Grid) * 1000000000 : ℤ) : ℝ) / (8388608 : ℝ) ≤
                  (ThreeAtomCert.ceilDiv (rhoQ * (448 - t0Grid) * 1000000000) 8388608 : ℝ) at hcdiv
                rw [ht0_eq]
                simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at hcdiv
                linarith
              · have hrho_r : ¬ (0 : ℝ) ≤ (rhoQ : ℝ) / 65536 := by
                  push Not at hrho ⊢
                  have : (rhoQ : ℝ) < 0 := by exact_mod_cast hrho
                  linarith
                simp only [hrho, hrho_r, ↓reduceIte]
                have hcdiv := div_le_ceilDiv (rhoQ * (1024 - 3 * t0Grid) * 1000000000) 25165823
                change ((rhoQ * (1024 - 3 * t0Grid) * 1000000000 : ℤ) : ℝ) / (25165824 : ℝ) ≤
                  (ThreeAtomCert.ceilDiv (rhoQ * (1024 - 3 * t0Grid) * 1000000000) 25165824 : ℝ) at hcdiv
                rw [ht0_eq]
                simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at hcdiv
                linarith
            have htot_lt : ((rTerm + q20 : ℤ) : ℝ) < 735700000 := by
              exact_mod_cast h
            rw [Int.cast_add] at htot_lt
            change ρ * (if 0 ≤ ρ then (7 / 2 - t0) else ((8 : ℝ) / 3 - t0)) +
                elimCoords 3 val (c ∘ σ) < 7357 / 10000
            linarith
      · simp [decide_eq_false hp] at h

private lemma checkThreeAtomTree_sound
    {b2s : List B2IntervalBound} {soss : List ThreeAtomSosClaim} {t : ThreeAtomBisectionTree}
    (hb2s : ∀ b ∈ b2s, ∀ x : ℝ, (b.ka : ℝ) / 128 ≤ x → B2UpperAt x ((b.ubMicro : ℝ) / 1000000))
    (hsoss : ∀ cl ∈ soss, ThreeAtomSosValid cl)
    (h : checkThreeAtomTree b2s soss t = true) :
    ∃ tree : SubdivTree 3,
      SubdivTreeValid (fun _ : Fin 3 => 0)
        (fun _ : Fin 3 => (7 / 2 : ℝ) - (3 : ℝ) / 8) (7357 / 10000) tree := by
  unfold checkThreeAtomTree at h
  have hb2t : B2TreeNodesIn b2s (buildB2SearchTree 10 b2s) :=
    buildB2SearchTree_nodesIn 10 b2s b2s (fun _ hm => hm)
  have hsbst : CornerTreeNodesIn soss (buildCornerSearchTree 11 soss) :=
    buildCornerSearchTree_nodesIn 11 soss soss (fun _ hm => hm)
  obtain ⟨tree, hvalid⟩ :=
    checkThreeAtomTreeAux_sound hb2s hb2t hsoss hsbst t 0 0 0 400 400 400 h
  have ha_eq :
      vecThree (((0 : ℕ) : ℝ) / 128) (((0 : ℕ) : ℝ) / 128) (((0 : ℕ) : ℝ) / 128) =
        (fun _ : Fin 3 => (0 : ℝ)) := by
    funext r; fin_cases r <;> (dsimp [vecThree]; norm_num)
  have hw_eq :
      vecThree (((400 : ℕ) : ℝ) / 128) (((400 : ℕ) : ℝ) / 128) (((400 : ℕ) : ℝ) / 128) =
        (fun _ : Fin 3 => (7 / 2 : ℝ) - (3 : ℝ) / 8) := by
    funext r; fin_cases r <;> (dsimp [vecThree]; norm_num)
  rw [ha_eq, hw_eq] at hvalid
  exact ⟨tree, hvalid⟩

/-- **Pure-Kernel Existence of a Valid Three-Atom Bisection Tree (`N = 3`)**:
`threeAtomBisectionCert_valid`, `allB2MonotoneChain_valid`, the four `B_2` interval-band theorems,
and the thirty-six Laurent SOS vertex-band theorems yield a valid `SubdivTree 3` on `[0, 25 / 8]^3`
certifying `< 7357 / 10000`. -/
theorem three_atom_subdiv_tree_exists :
    ∃ tree : SubdivTree 3,
      SubdivTreeValid (fun _ : Fin 3 => 0)
        (fun _ : Fin 3 => (7 / 2 : ℝ) - (3 : ℝ) / 8) (7357 / 10000) tree :=
  checkThreeAtomTree_sound allB2IntervalBounds_ray allThreeAtomSosClaims_valid
    threeAtomBisectionCert_valid

/-- **Pure-Kernel Exclusion of Three-Atom Deficient Support (`N = 3`)**:
every three-atom Herglotz configuration (`cfg.N = 3`) satisfying the stationary mass bounds
`∀ j, 1 / 8 ≤ cfg.mass j` and `8 / 3 ≤ ∑ j, cfg.mass j` obeys
`‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1` (and `< 7357 / 10000` inside `t < 7 / 2`). -/
theorem three_atom_deficient_support_lt (cfg : AtomicConfig)
    (hN3 : cfg.N = 3)
    (hmass_ge : ∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j)
    (htot_ge : (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j)) :
    ‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1 := by
  by_cases ht_ge : (7 / 2 : ℝ) ≤ ∑ j : Fin cfg.N, cfg.mass j
  · have hp0 : atomicHerglotz cfg 0 = ((∑ j : Fin cfg.N, cfg.mass j : ℝ) : ℂ) := by
      rw [atomicHerglotz_eq_sum_cfgAtom]
      simp [Complex.ofReal_sum]
    exact herglotz_exp_eighth_lt_two_div_e_of_ge_seven_halves ht_ge
      (differentiableOn_atomicHerglotz_ball cfg) hp0 (atomicHerglotz_re_pos cfg)
  · push Not at ht_ge
    obtain ⟨tree, hvalid⟩ := three_atom_subdiv_tree_exists
    have hlt := deficient_support_bound_of_tree (by decide : 0 < 3) (by decide : 3 ≤ 7)
      tree hvalid cfg hN3 hmass_ge htot_ge ht_ge
    exact hlt.trans beta_lt_two_div_e

/-- **Master Reduction of Krzyż's Conjecture (`n = 8`) to Four-to-Seven Deficient Atoms (`4 ≤ N ≤ 7`)**:
discharging `N = 1, 2, 3, 8`, `N ≥ 9`, and non-atomic Herglotz measures inside Lean 4's kernel,
`KrzyzEighthBoundProp` reduces unconditionally to certified subdivision trees for `4 ≤ N ≤ 7`. -/
theorem krzyz_eighth_of_four_to_seven_trees
    (htrees : ∀ (N : ℕ), 4 ≤ N → N ≤ 7 →
      ∃ tree : SubdivTree N,
        SubdivTreeValid (fun _ : Fin N => 0)
          (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree) :
    KrzyzEighthBoundProp := by
  refine krzyz_eighth_of_subdiv_trees ?_
  intro N hN3 hN7
  by_cases h3 : N = 3
  · subst h3; exact three_atom_subdiv_tree_exists
  · exact htrees N (by omega) hN7

end TruthMines.KrzyzEighthExact
