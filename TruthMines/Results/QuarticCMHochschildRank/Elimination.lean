module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.Results.QuarticCMHochschildRank.TwoPlaceBridge
public import TruthMines.Results.QuarticCMHochschildRank.WeightBridge

/-!
# Chern–Hankel Elimination of All Sub-`112` Quartic-CM Contraction Strata

This module proves that over any characteristic-zero field `K` equipped with a ring equivalence
`σ : K ≃+* K`, a parameter `u : K` satisfying `∀ x : K, x ^ 2 + u ≠ 0`, and a `σ`-Hermitian
`5 × 5` polynomial derivative matrix `e : Entry K`, if a series
`c : ℕ → DolbeaultCohomology K 8` satisfies Newton's Chern recursion through degree `6` for
`quarticCMCharDeg u (σ u) e` together with the codimension-two regular-immersion Hankel identities
`HasChernMinor c 3 3`, `HasChernMinor c 3 4`, and `e 1 0 = 0 → HasChernMinor c 4 4`, then
`contractionNumber u (σ u) e = 112`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open Matrix
open scoped BigOperators

section ReflectedSparsePoly5

private abbrev Exp5 := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev SPoly5 := List (Exp5 × ℤ)

private def mkT (i1 i2 i3 i4 i5 : ℕ) (c : ℤ) : Exp5 × ℤ :=
  ((i1, i2, i3, i4, i5), c)

private def expAdd (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def expCmp (a b : Exp5) : Ordering :=
  match compare a.1 b.1 with
  | .eq =>
    match compare a.2.1 b.2.1 with
    | .eq =>
      match compare a.2.2.1 b.2.2.1 with
      | .eq =>
        match compare a.2.2.2.1 b.2.2.2.1 with
        | .eq => compare a.2.2.2.2 b.2.2.2.2
        | o => o
      | o => o
    | o => o
  | o => o

private lemma expCmp_eq {a b : Exp5} (h : expCmp a b = .eq) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  rcases b with ⟨b1, b2, b3, b4, b5⟩
  dsimp [expCmp] at h
  cases h1 : compare a1 b1 <;> rw [h1] at h <;> try contradiction
  cases h2 : compare a2 b2 <;> rw [h2] at h <;> try contradiction
  cases h3 : compare a3 b3 <;> rw [h3] at h <;> try contradiction
  cases h4 : compare a4 b4 <;> rw [h4] at h <;> try contradiction
  have e1 : a1 = b1 := Nat.compare_eq_eq.mp h1
  have e2 : a2 = b2 := Nat.compare_eq_eq.mp h2
  have e3 : a3 = b3 := Nat.compare_eq_eq.mp h3
  have e4 : a4 = b4 := Nat.compare_eq_eq.mp h4
  have e5 : a5 = b5 := Nat.compare_eq_eq.mp h
  subst e1 e2 e3 e4 e5; rfl

private def evalMon5 {K : Type*} [CommRing K] (v : K × K × K × K × K) (e : Exp5) : K :=
  v.1 ^ e.1 * v.2.1 ^ e.2.1 * v.2.2.1 ^ e.2.2.1 * v.2.2.2.1 ^ e.2.2.2.1 * v.2.2.2.2 ^ e.2.2.2.2

private lemma evalMon5_add {K : Type*} [CommRing K] (v : K × K × K × K × K) (a b : Exp5) :
    evalMon5 v (expAdd a b) = evalMon5 v a * evalMon5 v b := by
  dsimp [evalMon5, expAdd]
  simp only [pow_add]
  ring

private def eval5 {K : Type*} [CommRing K] (v : K × K × K × K × K) : SPoly5 → K
  | [] => 0
  | (e, c) :: rest => (c : K) * evalMon5 v e + eval5 v rest

private def sAddCons (ea : Exp5) (ca : ℤ) (p' : SPoly5) (recP : SPoly5 → SPoly5) :
    SPoly5 → SPoly5
  | [] => (ea, ca) :: p'
  | (eb, cb) :: q' =>
    match expCmp ea eb with
    | .lt => (ea, ca) :: recP ((eb, cb) :: q')
    | .gt => (eb, cb) :: sAddCons ea ca p' recP q'
    | .eq =>
      let c := ca + cb
      if c = 0 then recP q' else (ea, c) :: recP q'

private def sAdd : SPoly5 → SPoly5 → SPoly5
  | [], q => q
  | (ea, ca) :: p', q => sAddCons ea ca p' (sAdd p') q

private lemma eval5_sAdd {K : Type*} [CommRing K] (v : K × K × K × K × K) :
    ∀ p q : SPoly5, eval5 v (sAdd p q) = eval5 v p + eval5 v q := by
  intro p
  induction p with
  | nil =>
    intro q; simp [sAdd, eval5]
  | cons hd p' ihp =>
    rcases hd with ⟨ea, ca⟩
    intro q
    change eval5 v (sAddCons ea ca p' (sAdd p') q) = eval5 v ((ea, ca) :: p') + eval5 v q
    induction q with
    | nil => simp [sAddCons, eval5]
    | cons hdq q' ihq =>
      rcases hdq with ⟨eb, cb⟩
      dsimp only [sAddCons]
      cases hcmp : expCmp ea eb
      · dsimp only
        rw [eval5, ihp ((eb, cb) :: q'), eval5, eval5]
        ring
      · dsimp only
        have heq : ea = eb := expCmp_eq hcmp
        subst heq
        by_cases hc : ca + cb = 0
        · rw [ite_eq_left hc, ihp q', eval5, eval5]
          have hcast : (ca : K) + (cb : K) = 0 := by
            rw [← Int.cast_add, hc, Int.cast_zero]
          linear_combination -evalMon5 v ea * hcast
        · rw [ite_eq_right hc, eval5, ihp q', eval5, eval5, Int.cast_add]
          ring
      · dsimp only
        rw [eval5, ihq, eval5, eval5]
        ring

private def sNeg (p : SPoly5) : SPoly5 :=
  p.map fun (e, c) => (e, -c)

private lemma eval5_sNeg {K : Type*} [CommRing K] (v : K × K × K × K × K) (p : SPoly5) :
    eval5 v (sNeg p) = -eval5 v p := by
  induction p with
  | nil => simp [sNeg, eval5]
  | cons hd rest ih =>
    rcases hd with ⟨e, c⟩
    change ((-c : ℤ) : K) * evalMon5 v e + eval5 v (sNeg rest) =
      -((c : K) * evalMon5 v e + eval5 v rest)
    rw [ih, Int.cast_neg]
    ring

private def sMulTerm (m : Exp5) (cm : ℤ) (p : SPoly5) : SPoly5 :=
  if cm = 0 then [] else p.map fun (e, c) => (expAdd m e, cm * c)

private lemma eval5_sMulTerm {K : Type*} [CommRing K] (v : K × K × K × K × K)
    (m : Exp5) (cm : ℤ) (p : SPoly5) :
    eval5 v (sMulTerm m cm p) = (cm : K) * evalMon5 v m * eval5 v p := by
  dsimp [sMulTerm]
  split_ifs with h0
  · subst h0; simp [eval5]
  · induction p with
    | nil => simp [eval5]
    | cons hd tl ih =>
      rcases hd with ⟨e, c⟩
      simp only [List.map_cons, eval5, ih, evalMon5_add, Int.cast_mul]
      ring

private def eval5List {K : Type*} [CommRing K] (v : K × K × K × K × K) : List SPoly5 → K
  | [] => 0
  | p :: ps => eval5 v p + eval5List v ps

private def sMergePairs : List SPoly5 → List SPoly5
  | [] => []
  | [p] => [p]
  | p :: q :: rest => sAdd p q :: sMergePairs rest

private lemma eval5List_sMergePairs {K : Type*} [CommRing K] (v : K × K × K × K × K) :
    ∀ ps : List SPoly5, eval5List v (sMergePairs ps) = eval5List v ps
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    simp only [sMergePairs, eval5List, eval5_sAdd, eval5List_sMergePairs v rest]
    ring

private def sMergeLoop : ℕ → List SPoly5 → SPoly5
  | 0, ps => ps.foldr sAdd []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, p :: q :: rest => sMergeLoop n (sMergePairs (p :: q :: rest))

private lemma eval5_foldr_sAdd {K : Type*} [CommRing K] (v : K × K × K × K × K) :
    ∀ ps : List SPoly5, eval5 v (ps.foldr sAdd []) = eval5List v ps
  | [] => rfl
  | p :: ps => by
    simp only [List.foldr_cons, eval5_sAdd, eval5_foldr_sAdd v ps, eval5List]

private lemma eval5_sMergeLoop {K : Type*} [CommRing K] (v : K × K × K × K × K) :
    ∀ (n : ℕ) (ps : List SPoly5), eval5 v (sMergeLoop n ps) = eval5List v ps
  | 0, ps => eval5_foldr_sAdd v ps
  | _ + 1, [] => rfl
  | _ + 1, [p] => by simp [sMergeLoop, eval5List]
  | n + 1, p :: q :: rest => by
    rw [sMergeLoop, eval5_sMergeLoop v n, eval5List_sMergePairs]

private def sMergeAll (ps : List SPoly5) : SPoly5 :=
  sMergeLoop 12 ps

private def sMul (p q : SPoly5) : SPoly5 :=
  sMergeAll (p.map fun (m, cm) => sMulTerm m cm q)

private lemma eval5_sMul {K : Type*} [CommRing K] (v : K × K × K × K × K)
    (p q : SPoly5) :
    eval5 v (sMul p q) = eval5 v p * eval5 v q := by
  dsimp [sMul, sMergeAll]
  rw [eval5_sMergeLoop]
  induction p with
  | nil => simp [eval5List, eval5]
  | cons hd tl ih =>
    rcases hd with ⟨m, cm⟩
    simp only [List.map_cons, eval5List, eval5_sMulTerm, ih, eval5]
    ring

private def sNorm (p : SPoly5) : SPoly5 :=
  sMergeAll (p.map fun (e, c) => if c = 0 then [] else [(e, c)])

private lemma eval5_sNorm {K : Type*} [CommRing K] (v : K × K × K × K × K) (p : SPoly5) :
    eval5 v (sNorm p) = eval5 v p := by
  dsimp [sNorm, sMergeAll]
  rw [eval5_sMergeLoop]
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.map_cons, eval5List, ih, eval5]
    split_ifs with hc
    · subst hc; simp [eval5]
    · simp [eval5]

private def sSwap (p : SPoly5) : SPoly5 :=
  sNorm (p.map fun ((i1, i2, i3, i4, i5), c) => ((i2, i1, i4, i3, i5), c))

private lemma eval5_sSwap {K : Type*} [CommRing K] (lam nu a b d : K) (p : SPoly5) :
    eval5 (lam, nu, a, b, d) (sSwap p) = eval5 (nu, lam, b, a, d) p := by
  dsimp [sSwap]
  rw [eval5_sNorm]
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨i1, i2, i3, i4, i5⟩, c⟩
    simp only [List.map_cons, eval5, evalMon5, ih]
    ring

private def sDiag (p : SPoly5) : SPoly5 :=
  sNorm (p.map fun ((i1, i2, i3, i4, i5), c) => ((i1 + i2, 0, i3 + i4, 0, i5), c))

private lemma eval5_sDiag {K : Type*} [CommRing K] (lam a d : K) (p : SPoly5) :
    eval5 (lam, lam, a, a, d) (sDiag p) = eval5 (lam, lam, a, a, d) p := by
  dsimp [sDiag]
  rw [eval5_sNorm]
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨i1, i2, i3, i4, i5⟩, c⟩
    simp only [List.map_cons, eval5, evalMon5, ih, pow_add, pow_zero]
    ring

end ReflectedSparsePoly5


section FastTwoPlaceChernAndScaling

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma exists_ne_zero_of_finrank_pos {M : Type*} [AddCommGroup M] [Module K M]
    (hpos : 0 < Module.finrank K M) : ∃ v : M, v ≠ 0 := by
  by_contra hall
  have hzero : ∀ v : M, v = 0 := fun v => by_contra fun hv => hall ⟨v, hv⟩
  have hsub : Subsingleton M := ⟨fun x y => by rw [hzero x, hzero y]⟩
  rw [@Module.finrank_zero_of_subsingleton K M _ _ _ _ hsub] at hpos
  omega

private def placeAt {α : Type*} (x0 x1 x2 x3 x4 x5 : α) (a : Place) : α :=
  if a.val = 0 then x0
  else if a.val = 1 then x1
  else if a.val = 2 then x2
  else if a.val = 3 then x3
  else if a.val = 4 then x4
  else x5

private def fastChern (u v : K) (e : Entry K) : ℕ → TwoPlaceCoh K
  | 0 => fun a b =>
      placeAt (placeAt 1 0 0 0 0 0 b) 0 0 0 0 0 a
  | 1 => fun a b =>
      placeAt (placeAt 0 (e 0 1) 0 0 0 0 b) (placeAt (e 1 0) 0 0 0 0 0 b) 0 0 0 0 a
  | 2 => fun a b =>
      placeAt
        (placeAt 0 0 (e 0 1 ^ 2 / 2 - e 0 2 / 2) 0 0 (-1) b)
        (placeAt 0 (e 0 1 * e 1 0 - e 1 1) 0 0 0 0 b)
        (placeAt (e 1 0 ^ 2 / 2 - e 2 0 / 2) 0 0 0 0 0 b)
        0 0
        (placeAt (-1) 0 0 0 0 0 b) a
  | 3 => fun a b =>
      placeAt
        (placeAt 0 0 0 (e 0 1 ^ 3 / 6 - e 0 1 * e 0 2 / 2 + e 0 3 / 3) 0 0 b)
        (placeAt 0 0 (e 0 1 ^ 2 * e 1 0 / 2 - e 0 1 * e 1 1 - e 0 2 * e 1 0 / 2 + e 1 2) 0 0 (-e 1 0) b)
        (placeAt 0 (e 0 1 * e 1 0 ^ 2 / 2 - e 0 1 * e 2 0 / 2 - e 1 0 * e 1 1 + e 2 1) 0 0 0 0 b)
        (placeAt (e 1 0 ^ 3 / 6 - e 1 0 * e 2 0 / 2 + e 3 0 / 3) 0 0 0 0 0 b)
        0
        (placeAt 0 (-e 0 1) 0 0 0 0 b) a
  | 4 => fun a b =>
      placeAt
        (placeAt 0 0 0 0
          (e 0 1 ^ 4 / 24 - e 0 1 ^ 2 * e 0 2 / 4 + e 0 1 * e 0 3 / 3 + e 0 2 ^ 2 / 8 - e 0 4 / 4 + v / 2) 0 b)
        (placeAt 0 0 0
          (e 0 1 ^ 3 * e 1 0 / 6 - e 0 1 ^ 2 * e 1 1 / 2 - e 0 1 * e 0 2 * e 1 0 / 2 + e 0 1 * e 1 2 +
            e 0 2 * e 1 1 / 2 + e 0 3 * e 1 0 / 3 - e 1 3) 0 0 b)
        (placeAt 0 0
          (e 0 1 ^ 2 * e 1 0 ^ 2 / 4 - e 0 1 ^ 2 * e 2 0 / 4 - e 0 1 * e 1 0 * e 1 1 + e 0 1 * e 2 1 -
            e 0 2 * e 1 0 ^ 2 / 4 + e 0 2 * e 2 0 / 4 + e 1 0 * e 1 2 + e 1 1 ^ 2 / 2 - 3 * e 2 2 / 2)
          0 0 (-e 1 0 ^ 2 / 2 + e 2 0 / 2) b)
        (placeAt 0
          (e 0 1 * e 1 0 ^ 3 / 6 - e 0 1 * e 1 0 * e 2 0 / 2 + e 0 1 * e 3 0 / 3 -
            e 1 0 ^ 2 * e 1 1 / 2 + e 1 0 * e 2 1 + e 1 1 * e 2 0 / 2 - e 3 1) 0 0 0 0 b)
        (placeAt
          (e 1 0 ^ 4 / 24 - e 1 0 ^ 2 * e 2 0 / 4 + e 1 0 * e 3 0 / 3 + e 2 0 ^ 2 / 8 - e 4 0 / 4 + u / 2)
          0 0 0 0 0 b)
        (placeAt 0 0 (-e 0 1 ^ 2 / 2 + e 0 2 / 2) 0 0 1 b) a
  | 5 => fun a b =>
      placeAt
        0
        (placeAt 0 0 0 0
          (e 0 1 ^ 4 * e 1 0 / 24 - e 0 1 ^ 3 * e 1 1 / 6 - e 0 1 ^ 2 * e 0 2 * e 1 0 / 4 +
            e 0 1 ^ 2 * e 1 2 / 2 + e 0 1 * e 0 2 * e 1 1 / 2 + e 0 1 * e 0 3 * e 1 0 / 3 -
            e 0 1 * e 1 3 + e 0 2 ^ 2 * e 1 0 / 8 - e 0 2 * e 1 2 / 2 - e 0 3 * e 1 1 / 3 -
            e 0 4 * e 1 0 / 4 + e 1 0 * v / 2 + e 1 4) 0 b)
        (placeAt 0 0 0
          (e 0 1 ^ 3 * e 1 0 ^ 2 / 12 - e 0 1 ^ 3 * e 2 0 / 12 - e 0 1 ^ 2 * e 1 0 * e 1 1 / 2 +
            e 0 1 ^ 2 * e 2 1 / 2 - e 0 1 * e 0 2 * e 1 0 ^ 2 / 4 + e 0 1 * e 0 2 * e 2 0 / 4 +
            e 0 1 * e 1 0 * e 1 2 + e 0 1 * e 1 1 ^ 2 / 2 - 3 * e 0 1 * e 2 2 / 2 +
            e 0 2 * e 1 0 * e 1 1 / 2 - e 0 2 * e 2 1 / 2 + e 0 3 * e 1 0 ^ 2 / 6 -
            e 0 3 * e 2 0 / 6 - e 1 0 * e 1 3 - e 1 1 * e 1 2 + 2 * e 2 3) 0 0 b)
        (placeAt 0 0
          (e 0 1 ^ 2 * e 1 0 ^ 3 / 12 - e 0 1 ^ 2 * e 1 0 * e 2 0 / 4 + e 0 1 ^ 2 * e 3 0 / 6 -
            e 0 1 * e 1 0 ^ 2 * e 1 1 / 2 + e 0 1 * e 1 0 * e 2 1 + e 0 1 * e 1 1 * e 2 0 / 2 -
            e 0 1 * e 3 1 - e 0 2 * e 1 0 ^ 3 / 12 + e 0 2 * e 1 0 * e 2 0 / 4 - e 0 2 * e 3 0 / 6 +
            e 1 0 ^ 2 * e 1 2 / 2 + e 1 0 * e 1 1 ^ 2 / 2 - 3 * e 1 0 * e 2 2 / 2 - e 1 1 * e 2 1 -
            e 1 2 * e 2 0 / 2 + 2 * e 3 2)
          0 0 (-e 1 0 ^ 3 / 6 + e 1 0 * e 2 0 / 2 - e 3 0 / 3) b)
        (placeAt 0
          (e 0 1 * e 1 0 ^ 4 / 24 - e 0 1 * e 1 0 ^ 2 * e 2 0 / 4 + e 0 1 * e 1 0 * e 3 0 / 3 +
            e 0 1 * e 2 0 ^ 2 / 8 - e 0 1 * e 4 0 / 4 + e 0 1 * u / 2 - e 1 0 ^ 3 * e 1 1 / 6 +
            e 1 0 ^ 2 * e 2 1 / 2 + e 1 0 * e 1 1 * e 2 0 / 2 - e 1 0 * e 3 1 - e 1 1 * e 3 0 / 3 -
            e 2 0 * e 2 1 / 2 + e 4 1) 0 0 0 0 b)
        (placeAt 0 0 0 (-e 0 1 ^ 3 / 6 + e 0 1 * e 0 2 / 2 - e 0 3 / 3) 0 0 b) a
  | _ + 6 => fun _ _ => 0

omit [CharZero K] in
private lemma fastChern_eq_zero (u v : K) (e : Entry K) :
    twoPlaceChernSeries u v e 0 = fastChern u v e 0 := by
  rw [twoPlaceChernSeries.eq_def]
  funext a b; fin_cases a <;> fin_cases b <;> rfl

private lemma fastChern_eq_one (u v : K) (e : Entry K) :
    twoPlaceChernSeries u v e 1 = fastChern u v e 1 := by
  rw [twoPlaceChernSeries.eq_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (((0 : ℕ) : K) + 1)⁻¹ • (((-1 : K) ^ 0 * ((0 + 1).factorial : K)) •
    twoPlaceCup u v (twoPlaceCh e 1) (twoPlaceChernSeries u v e 0)) = fastChern u v e 1
  rw [fastChern_eq_zero, twoPlaceCup_eq_fast]
  funext a b; fin_cases a <;> fin_cases b <;>
    (dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, fastChern, placeAt, Nat.factorial]; push_cast; ring)

private lemma fastChern_eq_two (u v : K) (e : Entry K) :
    twoPlaceChernSeries u v e 2 = fastChern u v e 2 := by
  rw [twoPlaceChernSeries.eq_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (((1 : ℕ) : K) + 1)⁻¹ • (
    ((-1 : K) ^ 0 * ((0 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 1) (twoPlaceChernSeries u v e 1) +
    ((-1 : K) ^ 1 * ((1 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 2) (twoPlaceChernSeries u v e 0)) = fastChern u v e 2
  rw [fastChern_eq_zero, fastChern_eq_one, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast]
  funext a b; fin_cases a <;> fin_cases b <;>
    (dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, fastChern, placeAt, Nat.factorial]; push_cast; ring)

private lemma fastChern_eq_three (u v : K) (e : Entry K) :
    twoPlaceChernSeries u v e 3 = fastChern u v e 3 := by
  rw [twoPlaceChernSeries.eq_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (((2 : ℕ) : K) + 1)⁻¹ • (
    ((-1 : K) ^ 0 * ((0 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 1) (twoPlaceChernSeries u v e 2) +
    ((-1 : K) ^ 1 * ((1 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 2) (twoPlaceChernSeries u v e 1) +
    ((-1 : K) ^ 2 * ((2 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 3) (twoPlaceChernSeries u v e 0)) = fastChern u v e 3
  rw [fastChern_eq_zero, fastChern_eq_one, fastChern_eq_two,
    twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast]
  funext a b; fin_cases a <;> fin_cases b <;>
    (dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, fastChern, placeAt, Nat.factorial]; push_cast; ring)

set_option maxHeartbeats 1600000 in
private lemma fastChern_eq_four (u v : K) (e : Entry K) :
    twoPlaceChernSeries u v e 4 = fastChern u v e 4 := by
  rw [twoPlaceChernSeries.eq_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (((3 : ℕ) : K) + 1)⁻¹ • (
    ((-1 : K) ^ 0 * ((0 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 1) (twoPlaceChernSeries u v e 3) +
    ((-1 : K) ^ 1 * ((1 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 2) (twoPlaceChernSeries u v e 2) +
    ((-1 : K) ^ 2 * ((2 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 3) (twoPlaceChernSeries u v e 1) +
    ((-1 : K) ^ 3 * ((3 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 4) (twoPlaceChernSeries u v e 0)) = fastChern u v e 4
  rw [fastChern_eq_zero, fastChern_eq_one, fastChern_eq_two, fastChern_eq_three,
    twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast]
  funext a b; fin_cases a <;> fin_cases b <;>
    (dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, fastChern, placeAt, Nat.factorial]; push_cast; ring)

set_option maxHeartbeats 3200000 in
private lemma fastChern_eq_five (u v : K) (e : Entry K) :
    twoPlaceChernSeries u v e 5 = fastChern u v e 5 := by
  rw [twoPlaceChernSeries.eq_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change (((4 : ℕ) : K) + 1)⁻¹ • (
    ((-1 : K) ^ 0 * ((0 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 1) (twoPlaceChernSeries u v e 4) +
    ((-1 : K) ^ 1 * ((1 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 2) (twoPlaceChernSeries u v e 3) +
    ((-1 : K) ^ 2 * ((2 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 3) (twoPlaceChernSeries u v e 2) +
    ((-1 : K) ^ 3 * ((3 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 4) (twoPlaceChernSeries u v e 1) +
    ((-1 : K) ^ 4 * ((4 + 1).factorial : K)) •
      twoPlaceCup u v (twoPlaceCh e 5) (twoPlaceChernSeries u v e 0)) = fastChern u v e 5
  rw [fastChern_eq_zero, fastChern_eq_one, fastChern_eq_two, fastChern_eq_three, fastChern_eq_four,
    twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast,
    twoPlaceCup_eq_fast]
  funext a b; fin_cases a <;> fin_cases b <;>
    (dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, fastChern, placeAt, Nat.factorial]; push_cast; ring)

private def minorDiff (u v : K) (e : Entry K) (i j : ℕ) (a b : Place) : K :=
  twoPlaceCupFast u v (fastChern u v e i) (fastChern u v e j) a b -
    twoPlaceCupFast u v (fastChern u v e (i - 1)) (fastChern u v e (j + 1)) a b

private lemma minorDiff_33_45 (u v : K) (e : Entry K) :
    minorDiff u v e 3 3 4 5 = -e 1 0 ^ 4/24 + e 1 0 ^ 2*e 2 0/4 - e 1 0*e 3 0/3 + 3*e 2 0 ^ 2/8 - e 4 0/4 + 3*u/2 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_33_54 (u v : K) (e : Entry K) :
    minorDiff u v e 3 3 5 4 = -e 0 1 ^ 4/24 + e 0 1 ^ 2*e 0 2/4 - e 0 1*e 0 3/3 + 3*e 0 2 ^ 2/8 - e 0 4/4 + 3*v/2 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_33_42 (u v : K) (e : Entry K) :
    minorDiff u v e 3 3 4 2 = 5*e 0 1 ^ 2*e 1 0 ^ 4/48 - e 0 1 ^ 2*e 1 0 ^ 2*e 2 0/8 - e 0 1 ^ 2*e 1 0*e 3 0/6 + e 0 1 ^ 2*e 2 0 ^ 2/16 + e 0 1 ^ 2*e 4 0/8 + e 0 1 ^ 2*u/4 - e 0 1*e 1 0 ^ 3*e 1 1/6 - e 0 1*e 1 0 ^ 2*e 2 1/2 + e 0 1*e 1 0*e 1 1*e 2 0/2 + e 0 1*e 1 0*e 3 1 - e 0 1*e 1 1*e 3 0/3 - e 0 1*e 2 0*e 2 1/2 - e 0 2*e 1 0 ^ 4/48 + e 0 2*e 1 0 ^ 2*e 2 0/8 - e 0 2*e 1 0*e 3 0/6 + 3*e 0 2*e 2 0 ^ 2/16 - e 0 2*e 4 0/8 + 3*e 0 2*u/4 - e 1 0 ^ 3*e 1 2/6 + e 1 0 ^ 2*e 1 1 ^ 2/4 + 3*e 1 0 ^ 2*e 2 2/4 - e 1 0*e 1 1*e 2 1 - e 1 0*e 1 2*e 2 0/2 + 3*e 1 1 ^ 2*e 2 0/4 - e 1 1*e 3 1 + 2*e 1 2*e 3 0/3 - 3*e 2 0*e 2 2/4 + e 2 1 ^ 2 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_33_24 (u v : K) (e : Entry K) :
    minorDiff u v e 3 3 2 4 = 5*e 0 1 ^ 4*e 1 0 ^ 2/48 - e 0 1 ^ 4*e 2 0/48 - e 0 1 ^ 3*e 1 0*e 1 1/6 - e 0 1 ^ 3*e 2 1/6 - e 0 1 ^ 2*e 0 2*e 1 0 ^ 2/8 + e 0 1 ^ 2*e 0 2*e 2 0/8 - e 0 1 ^ 2*e 1 0*e 1 2/2 + e 0 1 ^ 2*e 1 1 ^ 2/4 + 3*e 0 1 ^ 2*e 2 2/4 + e 0 1*e 0 2*e 1 0*e 1 1/2 - e 0 1*e 0 2*e 2 1/2 - e 0 1*e 0 3*e 1 0 ^ 2/6 - e 0 1*e 0 3*e 2 0/6 + e 0 1*e 1 0*e 1 3 - e 0 1*e 1 1*e 1 2 + e 0 2 ^ 2*e 1 0 ^ 2/16 + 3*e 0 2 ^ 2*e 2 0/16 - e 0 2*e 1 0*e 1 2/2 + 3*e 0 2*e 1 1 ^ 2/4 - 3*e 0 2*e 2 2/4 - e 0 3*e 1 0*e 1 1/3 + 2*e 0 3*e 2 1/3 + e 0 4*e 1 0 ^ 2/8 - e 0 4*e 2 0/8 + e 1 0 ^ 2*v/4 - e 1 1*e 1 3 + e 1 2 ^ 2 + 3*e 2 0*v/4 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_33_33 (u v : K) (e : Entry K) :
    minorDiff u v e 3 3 3 3 = 5*e 0 1 ^ 3*e 1 0 ^ 3/36 - e 0 1 ^ 3*e 1 0*e 2 0/12 - e 0 1 ^ 3*e 3 0/18 - e 0 1 ^ 2*e 1 0 ^ 2*e 1 1/4 - e 0 1 ^ 2*e 1 0*e 2 1/2 + e 0 1 ^ 2*e 1 1*e 2 0/4 + e 0 1 ^ 2*e 3 1/2 - e 0 1*e 0 2*e 1 0 ^ 3/12 + e 0 1*e 0 2*e 1 0*e 2 0/4 - e 0 1*e 0 2*e 3 0/6 - e 0 1*e 1 0 ^ 2*e 1 2/2 + e 0 1*e 1 0*e 1 1 ^ 2/2 + 3*e 0 1*e 1 0*e 2 2/2 - e 0 1*e 1 1*e 2 1 - e 0 1*e 1 2*e 2 0/2 + e 0 2*e 1 0 ^ 2*e 1 1/4 - e 0 2*e 1 0*e 2 1/2 + 3*e 0 2*e 1 1*e 2 0/4 - e 0 2*e 3 1/2 - e 0 3*e 1 0 ^ 3/18 - e 0 3*e 1 0*e 2 0/6 + 2*e 0 3*e 3 0/9 + e 1 0 ^ 2*e 1 3/2 - e 1 0*e 1 1*e 1 2 + e 1 1 ^ 3/2 - 3*e 1 1*e 2 2/2 + 2*e 1 2*e 2 1 - e 1 3*e 2 0/2 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_34_43 (u v : K) (e : Entry K) :
    minorDiff u v e 3 4 4 3 = 7*e 0 1 ^ 3*e 1 0 ^ 4/72 - e 0 1 ^ 3*e 1 0 ^ 2*e 2 0/6 - e 0 1 ^ 3*e 1 0*e 3 0/18 + e 0 1 ^ 3*e 2 0 ^ 2/24 + e 0 1 ^ 3*e 4 0/12 + e 0 1 ^ 3*u/6 - e 0 1 ^ 2*e 1 0 ^ 3*e 1 1/3 - e 0 1 ^ 2*e 1 0 ^ 2*e 2 1/4 + e 0 1 ^ 2*e 1 0*e 1 1*e 2 0/2 + e 0 1 ^ 2*e 1 0*e 3 1 - e 0 1 ^ 2*e 1 1*e 3 0/6 - e 0 1 ^ 2*e 2 0*e 2 1/4 - e 0 1 ^ 2*e 4 1/2 - e 0 1*e 0 2*e 1 0 ^ 4/12 + e 0 1*e 0 2*e 1 0 ^ 2*e 2 0/4 - e 0 1*e 0 2*e 1 0*e 3 0/6 - e 0 1*e 1 0 ^ 3*e 1 2/6 + e 0 1*e 1 0 ^ 2*e 1 1 ^ 2/2 + 3*e 0 1*e 1 0 ^ 2*e 2 2/2 - e 0 1*e 1 0*e 1 1*e 2 1 - e 0 1*e 1 0*e 1 2*e 2 0/2 - 2*e 0 1*e 1 0*e 3 2 + 2*e 0 1*e 1 2*e 3 0/3 + e 0 1*e 2 1 ^ 2 + e 0 2*e 1 0 ^ 3*e 1 1/6 - e 0 2*e 1 0 ^ 2*e 2 1/4 - e 0 2*e 1 1*e 3 0/6 - e 0 2*e 2 0*e 2 1/4 + e 0 2*e 4 1/2 - e 0 3*e 1 0 ^ 4/72 - e 0 3*e 1 0 ^ 2*e 2 0/12 + 2*e 0 3*e 1 0*e 3 0/9 - e 0 3*e 2 0 ^ 2/24 - e 0 3*e 4 0/12 - e 0 3*u/6 + e 1 0 ^ 3*e 1 3/3 - e 1 0 ^ 2*e 1 1*e 1 2/2 - e 1 0 ^ 2*e 2 3 + 2*e 1 0*e 1 2*e 2 1 - e 1 1 ^ 2*e 2 1/2 - e 1 1*e 1 2*e 2 0/2 + 2*e 1 1*e 3 2 - e 1 2*e 3 1 - e 1 3*e 3 0/3 + e 2 0*e 2 3 - 3*e 2 1*e 2 2/2 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_34_34 (u v : K) (e : Entry K) :
    minorDiff u v e 3 4 3 4 = 7*e 0 1 ^ 4*e 1 0 ^ 3/72 - e 0 1 ^ 4*e 1 0*e 2 0/12 - e 0 1 ^ 4*e 3 0/72 - e 0 1 ^ 3*e 1 0 ^ 2*e 1 1/3 - e 0 1 ^ 3*e 1 0*e 2 1/6 + e 0 1 ^ 3*e 1 1*e 2 0/6 + e 0 1 ^ 3*e 3 1/3 - e 0 1 ^ 2*e 0 2*e 1 0 ^ 3/6 + e 0 1 ^ 2*e 0 2*e 1 0*e 2 0/4 - e 0 1 ^ 2*e 0 2*e 3 0/12 - e 0 1 ^ 2*e 1 0 ^ 2*e 1 2/4 + e 0 1 ^ 2*e 1 0*e 1 1 ^ 2/2 + 3*e 0 1 ^ 2*e 1 0*e 2 2/2 - e 0 1 ^ 2*e 1 1*e 2 1/2 - e 0 1 ^ 2*e 1 2*e 2 0/4 - e 0 1 ^ 2*e 3 2 + e 0 1*e 0 2*e 1 0 ^ 2*e 1 1/2 - e 0 1*e 0 2*e 1 0*e 2 1/2 - e 0 1*e 0 3*e 1 0 ^ 3/18 - e 0 1*e 0 3*e 1 0*e 2 0/6 + 2*e 0 1*e 0 3*e 3 0/9 + e 0 1*e 1 0 ^ 2*e 1 3 - e 0 1*e 1 0*e 1 1*e 1 2 - 2*e 0 1*e 1 0*e 2 3 + 2*e 0 1*e 1 2*e 2 1 + e 0 2 ^ 2*e 1 0 ^ 3/24 - e 0 2 ^ 2*e 3 0/24 - e 0 2*e 1 0 ^ 2*e 1 2/4 - e 0 2*e 1 1*e 2 1/2 - e 0 2*e 1 2*e 2 0/4 + e 0 2*e 3 2 - e 0 3*e 1 0 ^ 2*e 1 1/6 + 2*e 0 3*e 1 0*e 2 1/3 - e 0 3*e 1 1*e 2 0/6 - e 0 3*e 3 1/3 + e 0 4*e 1 0 ^ 3/12 - e 0 4*e 3 0/12 + e 1 0 ^ 3*v/6 - e 1 0 ^ 2*e 1 4/2 + e 1 0*e 1 2 ^ 2 - e 1 1 ^ 2*e 1 2/2 + 2*e 1 1*e 2 3 - 3*e 1 2*e 2 2/2 - e 1 3*e 2 1 + e 1 4*e 2 0/2 - e 3 0*v/6 := by
  dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]; ring

private lemma minorDiff_eq_zero_of_minors
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K)
    {c : ℕ → DolbeaultCohomology K 8}
    (hc : IsChernSeriesThrough K 6 (quarticCMCharDeg u v e) c) :
    (HasChernMinor c 3 3 → ∀ a b : Place, minorDiff u v e 3 3 a b = 0) ∧
    (HasChernMinor c 3 4 → ∀ a b : Place, minorDiff u v e 3 4 a b = 0) ∧
    (HasChernMinor c 4 4 → ∀ a b : Place, minorDiff u v e 4 4 a b = 0) := by
  refine ⟨fun h a b => ?_, fun h a b => ?_, fun h a b => ?_⟩
  · have hm := (twoPlace_hasChernMinor_iff hu hv e hc (by omega) (by omega) (by omega)).mp h
    change twoPlaceCup u v (twoPlaceChernSeries u v e 3) (twoPlaceChernSeries u v e 3) =
      twoPlaceCup u v (twoPlaceChernSeries u v e 2) (twoPlaceChernSeries u v e 4) at hm
    rw [twoPlaceCup_eq_fast, twoPlaceCup_eq_fast,
      fastChern_eq_two, fastChern_eq_three, fastChern_eq_four] at hm
    dsimp [minorDiff]; rw [congrFun (congrFun hm a) b, sub_self]
  · have hm := (twoPlace_hasChernMinor_iff hu hv e hc (by omega) (by omega) (by omega)).mp h
    change twoPlaceCup u v (twoPlaceChernSeries u v e 3) (twoPlaceChernSeries u v e 4) =
      twoPlaceCup u v (twoPlaceChernSeries u v e 2) (twoPlaceChernSeries u v e 5) at hm
    rw [twoPlaceCup_eq_fast, twoPlaceCup_eq_fast,
      fastChern_eq_two, fastChern_eq_three, fastChern_eq_four, fastChern_eq_five] at hm
    dsimp [minorDiff]; rw [congrFun (congrFun hm a) b, sub_self]
  · have hm := (twoPlace_hasChernMinor_iff hu hv e hc (by omega) (by omega) (by omega)).mp h
    change twoPlaceCup u v (twoPlaceChernSeries u v e 4) (twoPlaceChernSeries u v e 4) =
      twoPlaceCup u v (twoPlaceChernSeries u v e 3) (twoPlaceChernSeries u v e 5) at hm
    rw [twoPlaceCup_eq_fast, twoPlaceCup_eq_fast,
      fastChern_eq_three, fastChern_eq_four, fastChern_eq_five] at hm
    dsimp [minorDiff]; rw [congrFun (congrFun hm a) b, sub_self]

private def scaleEntry (s₁ s₂ : K) (e : Entry K) : Entry K :=
  Matrix.of fun i j => e i j / (s₁ ^ i.val * s₂ ^ j.val)

omit [CharZero K] in
private lemma scaleEntry_apply (s₁ s₂ : K) (e : Entry K) (i j : Fin 5) :
    scaleEntry s₁ s₂ e i j = e i j / (s₁ ^ i.val * s₂ ^ j.val) := rfl

omit [CharZero K] in
private lemma scale_col0_pow {s₁ s₂ x : K} (hs₁ : s₁ ≠ 0) (i : Fin 4) :
    (s₁ * x ^ i.val) / (s₁ ^ i.succ.val * s₂ ^ (0 : Fin 5).val) = (x / s₁) ^ i.val := by
  rw [div_pow, ← mul_div_mul_left (x ^ i.val) (s₁ ^ i.val) hs₁]
  congr 1
  simp only [Fin.val_succ, Fin.val_zero, pow_succ, pow_zero]
  ring

omit [CharZero K] in
private lemma scale_row0_pow {s₁ s₂ y : K} (hs₂ : s₂ ≠ 0) (j : Fin 4) :
    (s₂ * y ^ j.val) / (s₁ ^ (0 : Fin 5).val * s₂ ^ j.succ.val) = (y / s₂) ^ j.val := by
  rw [div_pow, ← mul_div_mul_left (y ^ j.val) (s₂ ^ j.val) hs₂]
  congr 1
  simp only [Fin.val_succ, Fin.val_zero, pow_succ, pow_zero]
  ring

omit [CharZero K] in
private lemma scale_mix_pow (s₁ s₂ c x y : K) (i j : Fin 4) :
    (c * x ^ i.val * y ^ j.val) / (s₁ ^ i.succ.val * s₂ ^ j.succ.val) =
      (c / (s₁ * s₂)) * (x / s₁) ^ i.val * (y / s₂) ^ j.val := by
  rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm]
  congr 1
  simp only [Fin.val_succ, pow_succ]
  ring

private def placeWeight (s : K) (a : Place) : K :=
  if a.val < 5 then s ^ a.val else 1

omit [CharZero K] in
private lemma placeWeight_ne_zero {s : K} (hs : s ≠ 0) (a : Place) :
    placeWeight s a ≠ 0 := by
  dsimp [placeWeight]
  split_ifs
  · exact pow_ne_zero _ hs
  · exact one_ne_zero

omit [CharZero K] in
private lemma placeConvolve_scale {s : K} (hs : s ≠ 0) (u : K) (F : Place → Place → K) (i : Place) :
    placeConvolve (u / s ^ 4) F i * placeWeight s i =
      placeConvolve u (fun a c => F a c * placeWeight s a * placeWeight s c) i := by
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
  fin_cases i <;>
  · dsimp [placeConvolve, placeWeight]
    field_simp [hs4]

private lemma fastChern_scale {s₁ s₂ : K} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (u v : K) (e : Entry K) (k : Fin 6) (a b : Place) :
    fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k.val a b *
      placeWeight s₁ a * placeWeight s₂ b =
      fastChern u v e k.val a b := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
  · dsimp [fastChern, placeAt, scaleEntry, placeWeight]
    first | (field_simp [hs₁, hs₂]; done) | (field_simp [hs₁, hs₂]; ring)

private lemma twoPlaceCupFast_scale {s₁ s₂ : K} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (u v : K) (e : Entry K) (k₁ k₂ : Fin 6) (a b : Place) :
    twoPlaceCupFast (u / s₁ ^ 4) (v / s₂ ^ 4)
        (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k₁.val)
        (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k₂.val) a b *
      placeWeight s₁ a * placeWeight s₂ b =
    twoPlaceCupFast u v (fastChern u v e k₁.val) (fastChern u v e k₂.val) a b := by
  dsimp [twoPlaceCupFast]
  rw [mul_comm (placeConvolve _ _ a * placeWeight s₁ a) (placeWeight s₂ b),
    placeConvolve_scale hs₁]
  have hinner :
      (fun a₁ c₁ =>
        placeConvolve (v / s₂ ^ 4)
          (fun b₁ d₁ =>
            fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k₁.val a₁ b₁ *
              fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k₂.val c₁ d₁) b *
        placeWeight s₁ a₁ * placeWeight s₁ c₁) =
      (fun a₁ c₁ =>
        (placeWeight s₂ b)⁻¹ *
          placeConvolve v
            (fun b₁ d₁ =>
              fastChern u v e k₁.val a₁ b₁ * fastChern u v e k₂.val c₁ d₁) b) := by
    funext a₁ c₁
    have hwb : placeWeight s₂ b ≠ 0 := placeWeight_ne_zero hs₂ b
    apply mul_left_cancel₀ hwb
    calc placeWeight s₂ b * (placeConvolve (v / s₂ ^ 4) _ b * placeWeight s₁ a₁ * placeWeight s₁ c₁)
        = (placeConvolve (v / s₂ ^ 4) _ b * placeWeight s₂ b) * placeWeight s₁ a₁ * placeWeight s₁ c₁ := by
          ring
      _ = placeConvolve v (fun b₁ d₁ =>
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k₁.val a₁ b₁ *
              placeWeight s₁ a₁ * placeWeight s₂ b₁) *
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) k₂.val c₁ d₁ *
              placeWeight s₁ c₁ * placeWeight s₂ d₁)) b := by
          rw [placeConvolve_scale hs₂]
          fin_cases b <;> (dsimp [placeConvolve]; ring)
      _ = placeConvolve v (fun b₁ d₁ =>
            fastChern u v e k₁.val a₁ b₁ * fastChern u v e k₂.val c₁ d₁) b := by
          congr 1; funext b₁ d₁
          rw [fastChern_scale hs₁ hs₂ u v e k₁ a₁ b₁, fastChern_scale hs₁ hs₂ u v e k₂ c₁ d₁]
      _ = placeWeight s₂ b * ((placeWeight s₂ b)⁻¹ * placeConvolve v _ b) := by
          rw [← mul_assoc, mul_inv_cancel₀ hwb, one_mul]
  rw [hinner]
  have hwb : placeWeight s₂ b ≠ 0 := placeWeight_ne_zero hs₂ b
  fin_cases a <;> (dsimp [placeConvolve]; field_simp [hwb])

private lemma minorDiff_scale_eq_zero {s₁ s₂ : K} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    {u v : K} {e : Entry K}
    (hm33 : ∀ a b : Place, minorDiff u v e 3 3 a b = 0)
    (hm34 : ∀ a b : Place, minorDiff u v e 3 4 a b = 0) :
    (∀ a b : Place, minorDiff (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 3 3 a b = 0) ∧
    (∀ a b : Place, minorDiff (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 3 4 a b = 0) := by
  have cancel_w : ∀ (x : K) (a b : Place),
      x * placeWeight s₁ a * placeWeight s₂ b = 0 → x = 0 := by
    intro x a b hx
    have h1 := (mul_eq_zero.mp hx).resolve_right (placeWeight_ne_zero hs₂ b)
    exact (mul_eq_zero.mp h1).resolve_right (placeWeight_ne_zero hs₁ a)
  refine ⟨fun a b => cancel_w _ a b ?_, fun a b => cancel_w _ a b ?_⟩
  · dsimp [minorDiff]
    rw [sub_mul, sub_mul]
    have s33 :
        twoPlaceCupFast (u / s₁ ^ 4) (v / s₂ ^ 4)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 3)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 3) a b *
          placeWeight s₁ a * placeWeight s₂ b =
        twoPlaceCupFast u v (fastChern u v e 3) (fastChern u v e 3) a b :=
      twoPlaceCupFast_scale hs₁ hs₂ u v e 3 3 a b
    have s24 :
        twoPlaceCupFast (u / s₁ ^ 4) (v / s₂ ^ 4)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 2)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 4) a b *
          placeWeight s₁ a * placeWeight s₂ b =
        twoPlaceCupFast u v (fastChern u v e 2) (fastChern u v e 4) a b :=
      twoPlaceCupFast_scale hs₁ hs₂ u v e 2 4 a b
    rw [s33, s24]
    exact hm33 a b
  · dsimp [minorDiff]
    rw [sub_mul, sub_mul]
    have s34 :
        twoPlaceCupFast (u / s₁ ^ 4) (v / s₂ ^ 4)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 3)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 4) a b *
          placeWeight s₁ a * placeWeight s₂ b =
        twoPlaceCupFast u v (fastChern u v e 3) (fastChern u v e 4) a b :=
      twoPlaceCupFast_scale hs₁ hs₂ u v e 3 4 a b
    have s25 :
        twoPlaceCupFast (u / s₁ ^ 4) (v / s₂ ^ 4)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 2)
            (fastChern (u / s₁ ^ 4) (v / s₂ ^ 4) (scaleEntry s₁ s₂ e) 5) a b *
          placeWeight s₁ a * placeWeight s₂ b =
        twoPlaceCupFast u v (fastChern u v e 2) (fastChern u v e 5) a b :=
      twoPlaceCupFast_scale hs₁ hs₂ u v e 2 5 a b
    rw [s34, s25]
    exact hm34 a b

end FastTwoPlaceChernAndScaling


section Case1Elimination

variable {K : Type*} [Field K] [CharZero K]

private lemma case1_impossible
    {u v : K} {e : Entry K}
    (hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (hv_nonsq : ∀ y : K, y ^ 2 + v ≠ 0)
    (he01_iff : e 1 0 = 0 ↔ e 0 1 = 0)
    (hvan : ∀ i j : Fin 4, i.val + j.val ≤ 3 → e i.succ j.succ = 0)
    (hm33 : ∀ a b : Place, minorDiff u v e 3 3 a b = 0)
    (hm34 : ∀ a b : Place, minorDiff u v e 3 4 a b = 0)
    (hm44 : e 1 0 = 0 → ∀ a b : Place, minorDiff u v e 4 4 a b = 0) :
    False := by
  have e11 : e 1 1 = 0 := hvan 0 0 (by decide)
  have e12 : e 1 2 = 0 := hvan 0 1 (by decide)
  have e13 : e 1 3 = 0 := hvan 0 2 (by decide)
  have e14 : e 1 4 = 0 := hvan 0 3 (by decide)
  have e21 : e 2 1 = 0 := hvan 1 0 (by decide)
  have e22 : e 2 2 = 0 := hvan 1 1 (by decide)
  have e23 : e 2 3 = 0 := hvan 1 2 (by decide)
  have e31 : e 3 1 = 0 := hvan 2 0 (by decide)
  have e32 : e 3 2 = 0 := hvan 2 1 (by decide)
  have e41 : e 4 1 = 0 := hvan 3 0 (by decide)
  by_cases he10 : e 1 0 = 0
  · have he01 : e 0 1 = 0 := he01_iff.mp he10
    have h45 := hm33 4 5
    have h54 := hm33 5 4
    have h44 := hm44 he10 4 4
    have f45 : minorDiff u v e 3 3 4 5 = (3 * e 2 0 ^ 2 - 2 * e 4 0 + 12 * u) / 8 := by
      rw [minorDiff_33_45, he10]; ring
    have f54 : minorDiff u v e 3 3 5 4 = (3 * e 0 2 ^ 2 - 2 * e 0 4 + 12 * v) / 8 := by
      rw [minorDiff_33_54, he01]; ring
    have f44 : minorDiff u v e 4 4 4 4 =
        3 * e 2 0 ^ 2 * e 0 2 ^ 2 / 32 - e 2 0 ^ 2 * e 0 4 / 16 + 3 * e 2 0 ^ 2 * v / 8 -
        e 4 0 * e 0 2 ^ 2 / 16 + e 4 0 * e 0 4 / 8 - e 4 0 * v / 4 +
        3 * e 0 2 ^ 2 * u / 8 - e 0 4 * u / 4 + 3 * u * v / 2 := by
      dsimp [minorDiff, twoPlaceCupFast, placeConvolve, fastChern, placeAt]
      rw [he10, he01, e11, e12, e13, e14, e21, e22, e23, e31, e32, e41]
      ring
    rw [f45] at h45; rw [f54] at h54; rw [f44] at h44
    have hprod : ((e 2 0 / 2) ^ 2 + u) * ((e 0 2 / 2) ^ 2 + v) = 0 := by
      linear_combination
        (-e 0 2 ^ 2 / 12 + e 0 4 / 6 - v / 3) * h45 +
        (e 2 0 ^ 2 / 6 + 2 * u / 3) * h54 +
        (1 / 3 : K) * h44
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact hu_nonsq (e 2 0 / 2) h1
    · exact hv_nonsq (e 0 2 / 2) h2
  · have he01 : e 0 1 ≠ 0 := fun h => he10 (he01_iff.mpr h)
    rcases minorDiff_scale_eq_zero he10 he01 hm33 hm34 with ⟨hm33', hm34'⟩
    set u' : K := u / e 1 0 ^ 4 with hu'_def
    set v' : K := v / e 0 1 ^ 4 with hv'_def
    set e' : Entry K := scaleEntry (e 1 0) (e 0 1) e with he'_def
    have he'10 : e' 1 0 = 1 := by rw [he'_def]; dsimp [scaleEntry]; field_simp [he10]
    have he'01 : e' 0 1 = 1 := by rw [he'_def]; dsimp [scaleEntry]; field_simp [he01]
    have e'11 : e' 1 1 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e11, zero_div]
    have e'12 : e' 1 2 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e12, zero_div]
    have e'13 : e' 1 3 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e13, zero_div]
    have e'21 : e' 2 1 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e21, zero_div]
    have e'22 : e' 2 2 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e22, zero_div]
    have e'23 : e' 2 3 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e23, zero_div]
    have e'31 : e' 3 1 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e31, zero_div]
    have e'32 : e' 3 2 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e32, zero_div]
    have e'41 : e' 4 1 = 0 := by rw [he'_def]; dsimp [scaleEntry]; rw [e41, zero_div]
    have h45 : minorDiff u' v' e' 3 3 4 5 = 0 := hm33' 4 5
    have h54 : minorDiff u' v' e' 3 3 5 4 = 0 := hm33' 5 4
    have h42 : minorDiff u' v' e' 3 3 4 2 = 0 := hm33' 4 2
    have h24 : minorDiff u' v' e' 3 3 2 4 = 0 := hm33' 2 4
    have h43 : minorDiff u' v' e' 3 4 4 3 = 0 := hm34' 4 3
    have f45 : minorDiff u' v' e' 3 3 4 5 =
        (-1 + 6 * e' 2 0 - 8 * e' 3 0 + 9 * e' 2 0 ^ 2 - 6 * e' 4 0 + 36 * u') / 24 := by
      rw [minorDiff_33_45, he'10]; ring
    have f54 : minorDiff u' v' e' 3 3 5 4 =
        (-1 + 6 * e' 0 2 - 8 * e' 0 3 + 9 * e' 0 2 ^ 2 - 6 * e' 0 4 + 36 * v') / 24 := by
      rw [minorDiff_33_54, he'01]; ring
    have f42 : minorDiff u' v' e' 3 3 4 2 =
        (5 - e' 0 2 - 6 * e' 2 0 + 6 * e' 2 0 * e' 0 2 - 8 * e' 3 0 - 8 * e' 3 0 * e' 0 2 +
          3 * e' 2 0 ^ 2 + 9 * e' 2 0 ^ 2 * e' 0 2 + 6 * e' 4 0 - 6 * e' 4 0 * e' 0 2 +
          12 * u' + 36 * e' 0 2 * u') / 48 := by
      rw [minorDiff_33_42, he'10, he'01, e'11, e'12, e'21, e'22, e'31]; ring
    have f24 : minorDiff u' v' e' 3 3 2 4 =
        (5 - e' 2 0 - 6 * e' 0 2 + 6 * e' 2 0 * e' 0 2 - 8 * e' 0 3 - 8 * e' 0 3 * e' 2 0 +
          3 * e' 0 2 ^ 2 + 9 * e' 0 2 ^ 2 * e' 2 0 + 6 * e' 0 4 - 6 * e' 0 4 * e' 2 0 +
          12 * v' + 36 * e' 2 0 * v') / 48 := by
      rw [minorDiff_33_24, he'10, he'01, e'11, e'12, e'13, e'21, e'22]; ring
    have f43 : minorDiff u' v' e' 3 4 4 3 =
        (7 - 6 * e' 0 2 - e' 0 3 - 12 * e' 2 0 + 18 * e' 2 0 * e' 0 2 - 6 * e' 2 0 * e' 0 3 -
          4 * e' 3 0 - 12 * e' 3 0 * e' 0 2 + 16 * e' 3 0 * e' 0 3 + 3 * e' 2 0 ^ 2 -
          3 * e' 2 0 ^ 2 * e' 0 3 + 6 * e' 4 0 - 6 * e' 4 0 * e' 0 3 +
          12 * u' - 12 * e' 0 3 * u') / 72 := by
      rw [minorDiff_34_43, he'10, he'01, e'11, e'12, e'13, e'21, e'22, e'23, e'31, e'32, e'41]
      ring
    rw [f45] at h45; rw [f54] at h54; rw [f42] at h42; rw [f24] at h24; rw [f43] at h43
    have he3 : 4 * e' 3 0 = 1 + 3 * e' 2 0 ^ 2 + 12 * u' := by
      linear_combination (-6 * (1 - e' 0 2)) * h45 - 12 * h42
    have hf3 : 4 * e' 0 3 = 1 + 3 * e' 0 2 ^ 2 + 12 * v' := by
      linear_combination (-6 * (1 - e' 2 0)) * h54 - 12 * h24
    have hprod : (((1 - e' 2 0) / 2) ^ 2 + u') * (((1 - e' 0 2) / 2) ^ 2 + v') = 0 := by
      linear_combination
        ((1 - e' 0 3) / 3) * h45 +
        h43 +
        (e' 0 2 / 24 - e' 0 3 / 12 + 1 / 24) * he3 +
        (-e' 2 0 ^ 2 / 48 + e' 2 0 / 24 - u' / 12 - 1 / 48) * hf3
    rcases mul_eq_zero.mp hprod with h1 | h2
    · apply hu_nonsq (((1 - e' 2 0) / 2) * e 1 0 ^ 2)
      have he4 : e 1 0 ^ 4 ≠ 0 := pow_ne_zero 4 he10
      have hmul := congrArg (· * e 1 0 ^ 4) h1
      rw [zero_mul, add_mul, hu'_def, div_mul_cancel₀ _ he4] at hmul
      linear_combination hmul
    · apply hv_nonsq (((1 - e' 0 2) / 2) * e 0 1 ^ 2)
      have hf4 : e 0 1 ^ 4 ≠ 0 := pow_ne_zero 4 he01
      have hmul := congrArg (· * e 0 1 ^ 4) h2
      rw [zero_mul, add_mul, hv'_def, div_mul_cancel₀ _ hf4] at hmul
      linear_combination hmul

end Case1Elimination

section Case2AElimination

private def spA1_2a : SPoly5 :=
  ([ mkT 0 0 0 0 0 4, mkT 0 0 0 0 1 15, mkT 0 0 0 0 2 (-9 : ℤ),
     mkT 0 0 1 0 0 (-14 : ℤ), mkT 0 0 1 0 1 (-6 : ℤ), mkT 0 0 2 0 0 6,
     mkT 0 0 2 0 1 (-3 : ℤ) ] : SPoly5)
private def spB1_2a : SPoly5 :=
  ([ mkT 0 0 0 0 1 18, mkT 0 0 0 0 2 (-36 : ℤ), mkT 0 0 0 0 3 18,
     mkT 0 0 1 0 1 (-36 : ℤ), mkT 0 0 1 0 2 36, mkT 0 0 2 0 0 17,
     mkT 0 0 2 0 1 (-27 : ℤ), mkT 0 0 2 0 2 18, mkT 0 0 3 0 0 (-20 : ℤ),
     mkT 0 0 3 0 1 36, mkT 0 0 4 0 0 8 ] : SPoly5)
private def spC1_2a : SPoly5 :=
  ([ mkT 0 0 0 0 1 (-54 : ℤ), mkT 0 0 0 0 2 108, mkT 0 0 0 0 3 (-54 : ℤ),
     mkT 0 0 1 0 1 162, mkT 0 0 1 0 2 (-216 : ℤ), mkT 0 0 1 0 3 54,
     mkT 0 0 2 0 0 (-13 : ℤ), mkT 0 0 2 0 1 (-117 : ℤ), mkT 0 0 2 0 2 108,
     mkT 0 0 3 0 0 52, mkT 0 0 3 0 1 (-153 : ℤ), mkT 0 0 3 0 2 54,
     mkT 0 0 4 0 0 (-40 : ℤ), mkT 0 0 4 0 1 126, mkT 0 0 5 0 0 12 ] : SPoly5)
private def spQ2a_0 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-117983284639473000 : ℤ), mkT 0 0 0 0 1 (-52699527125014182570 : ℤ), mkT 0 0 0 0 2 73540711907465997276,
     mkT 0 0 0 0 3 11314475437402025118, mkT 0 0 0 0 4 (-32084870249070156024 : ℤ), mkT 0 0 1 0 0 (-353949853918419000 : ℤ),
     mkT 0 0 1 0 1 111421451795761981008, mkT 0 0 1 0 2 (-51958831186194439824 : ℤ), mkT 0 0 1 0 3 (-59179460726432805984 : ℤ),
     mkT 0 0 2 0 0 (-27696030382562285051 : ℤ), mkT 0 0 2 0 1 (-15614549023647672483 : ℤ), mkT 0 0 2 0 2 43325768948219310582,
     mkT 0 0 2 0 3 (-37075150020777662088 : ℤ), mkT 0 0 3 0 0 22381508810842612318, mkT 0 0 3 0 1 (-34294427253130361730 : ℤ),
     mkT 0 0 3 0 2 (-71537844066692026680 : ℤ), mkT 0 0 4 0 0 5117612065002235032, mkT 0 0 4 0 1 (-10461527977521312360 : ℤ),
     mkT 0 0 5 0 0 (-8884151496163407168 : ℤ) ] : SPoly5)
private def spQ2a_1 : SPoly5 :=
  ([ mkT 0 0 0 0 0 4370761558901876214, mkT 0 0 0 0 1 32900798161609238943, mkT 0 0 0 0 2 15941881685605136517,
     mkT 0 0 0 0 3 (-18537575010388831044 : ℤ), mkT 0 0 1 0 0 (-8650560226022205609 : ℤ), mkT 0 0 1 0 1 (-21764240314982531847 : ℤ),
     mkT 0 0 1 0 2 (-29179417580430474942 : ℤ), mkT 0 0 1 0 3 2495139885853753032, mkT 0 0 2 0 0 (-20201283258455986014 : ℤ),
     mkT 0 0 3 0 0 11780735110870438356, mkT 0 0 4 0 0 555259468510212948 ] : SPoly5)
private def spQ2a_2 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-2479521290915093582 : ℤ), mkT 0 0 0 0 1 (-6077584413220830408 : ℤ), mkT 0 0 0 0 2 5210707447249716654,
     mkT 0 0 0 0 3 (-831713295284584344 : ℤ), mkT 0 0 1 0 0 8595146102133233853, mkT 0 0 1 0 1 2317878233674121751,
     mkT 0 0 1 0 2 (-1782492791615008668 : ℤ), mkT 0 0 2 0 0 (-3720225141670929180 : ℤ), mkT 0 0 3 0 0 (-370172979006808632 : ℤ) ] : SPoly5)

set_option maxRecDepth 8192 in
private lemma cert2a1_identity :
    sAdd (sAdd (sMul spQ2a_0 spA1_2a) (sMul spQ2a_1 spB1_2a)) (sMul spQ2a_2 spC1_2a) =
      [ mkT 0 0 0 0 0 (-471933138557892000 : ℤ), mkT 0 0 1 0 0 (235966569278946000 : ℤ) ] := by
  decide

private lemma hankel_geom_step {K : Type*} [Field K] {e : Entry K} {lam : K}
    (hstep : ∀ j₁ : Fin 3, ∀ j₂ : Fin 5,
      e ⟨j₁.val + 2, by omega⟩ j₂ = lam * e ⟨j₁.val + 1, by omega⟩ j₂)
    (i : Fin 4) (j₂ : Fin 5) :
    e i.succ j₂ = e 1 j₂ * lam ^ i.val := by
  have s0 : e 2 j₂ = lam * e 1 j₂ := hstep 0 j₂
  have s1 : e 3 j₂ = lam * e 2 j₂ := hstep 1 j₂
  have s2 : e 4 j₂ = lam * e 3 j₂ := hstep 2 j₂
  fin_cases i
  · change e 1 j₂ = e 1 j₂ * lam ^ 0; ring
  · change e 2 j₂ = e 1 j₂ * lam ^ 1; rw [s0]; ring
  · change e 3 j₂ = e 1 j₂ * lam ^ 2; rw [s1, s0]; ring
  · change e 4 j₂ = e 1 j₂ * lam ^ 3; rw [s2, s1, s0]; ring

private lemma case2A_impossible {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) {u : K} {e : Entry K}
    (hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (hv_nonsq : ∀ y : K, y ^ 2 + σ u ≠ 0)
    (he_herm : ∀ i j : Fin 5, σ (e i j) = e j i)
    (hh_lt : (hankel e).rank < 2)
    (hm33 : ∀ a b : Place, minorDiff u (σ u) e 3 3 a b = 0)
    (hm34 : ∀ a b : Place, minorDiff u (σ u) e 3 4 a b = 0)
    (hm44 : e 1 0 = 0 → ∀ a b : Place, minorDiff u (σ u) e 4 4 a b = 0) :
    False := by
  have hu : u ≠ 0 := fun h0 => hu_nonsq 0 (by simp [h0])
  have hv : σ u ≠ 0 := fun h0 => hv_nonsq 0 (by simp [h0])
  have he01_iff : e 1 0 = 0 ↔ e 0 1 = 0 := by
    rw [← he_herm 1 0]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩
  have hker_pos : 0 < Module.finrank K (LinearMap.ker (hankel e).transpose.mulVecLin) := by
    have hrn := finrank_matrix_add_finrank_ker_transpose (hankel e)
    have hc2 : Fintype.card (Fin 2) = 2 := by decide
    rw [hc2] at hrn; omega
  obtain ⟨⟨h₁, hh₁⟩, hh₁_ne⟩ := exists_ne_zero_of_finrank_pos hker_pos
  have hh₁_val : h₁ ≠ 0 := fun h => hh₁_ne (Subtype.ext h)
  have hht := (mem_ker_hankel_transpose_iff e h₁).mp hh₁
  by_cases hh11 : h₁ 1 = 0
  · have hh10 : h₁ 0 ≠ 0 := by
      intro hh10
      apply hh₁_val; funext r; fin_cases r <;> assumption
    have hrow_zero : ∀ j₁ : Fin 3, ∀ j₂ : Fin 5, e ⟨j₁.val + 1, by omega⟩ j₂ = 0 := by
      intro j₁ j₂
      have h := hht j₁ j₂
      rw [hh11, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hh10
    have hvan : ∀ i j : Fin 4, i.val + j.val ≤ 3 → e i.succ j.succ = 0 := by
      intro i j hij
      by_cases hi3 : i.val < 3
      · exact hrow_zero ⟨i.val, hi3⟩ j.succ
      · have hj3 : j.val < 3 := by omega
        have hcol : e j.succ i.succ = 0 := hrow_zero ⟨j.val, hj3⟩ i.succ
        rw [← he_herm j.succ i.succ, hcol, map_zero]
    exact case1_impossible hu_nonsq hv_nonsq he01_iff hvan hm33 hm34 hm44
  · let lam : K := -h₁ 0 / h₁ 1
    let nu : K := σ lam
    have hstep1 : ∀ j₁ : Fin 3, ∀ j₂ : Fin 5,
        e ⟨j₁.val + 2, by omega⟩ j₂ = lam * e ⟨j₁.val + 1, by omega⟩ j₂ := by
      intro j₁ j₂
      have h := hht j₁ j₂
      dsimp [lam]
      field_simp [hh11]
      linear_combination h
    have hpow1 : ∀ i : Fin 4, ∀ j₂ : Fin 5, e i.succ j₂ = e 1 j₂ * lam ^ i.val :=
      hankel_geom_step hstep1
    have hpow2 : ∀ i₁ : Fin 5, ∀ j : Fin 4, e i₁ j.succ = e i₁ 1 * nu ^ j.val := by
      intro i₁ j
      rw [← he_herm j.succ i₁, hpow1 j i₁, map_mul, map_pow, he_herm 1 i₁]
    have hmix_eq : ∀ i j : Fin 4, e i.succ j.succ = e 1 1 * lam ^ i.val * nu ^ j.val := by
      intro i j
      rw [hpow1 i j.succ, hpow2 1 j]; ring
    by_cases he10 : e 1 0 = 0
    · have he_c0 : ∀ i : Fin 4, e i.succ 0 = 0 := fun i => by rw [hpow1 i 0, he10, zero_mul]
      have h45 := hm33 4 5
      have c10 : e 1 0 = 0 := he10
      have c20 : e 2 0 = 0 := he_c0 1
      have c30 : e 3 0 = 0 := he_c0 2
      have c40 : e 4 0 = 0 := he_c0 3
      have f45 : minorDiff u (σ u) e 3 3 4 5 = 3 * u / 2 := by
        rw [minorDiff_33_45, c10, c20, c30, c40]; ring
      rw [f45] at h45
      apply hu
      linear_combination (2 / 3 : K) * h45
    · have he01 : e 0 1 ≠ 0 := fun h => he10 (he01_iff.mpr h)
      rcases minorDiff_scale_eq_zero he10 he01 hm33 hm34 with ⟨hm33', hm34'⟩
      set u' : K := u / e 1 0 ^ 4
      set v' : K := σ u / e 0 1 ^ 4
      set e' : Entry K := scaleEntry (e 1 0) (e 0 1) e with he'_def
      have hu' : u' ≠ 0 := div_ne_zero hu (pow_ne_zero 4 he10)
      have hv' : v' ≠ 0 := div_ne_zero hv (pow_ne_zero 4 he01)
      let lam' := lam / e 1 0
      let nu' := nu / e 0 1
      let a := 1 - lam'
      let b := 1 - nu'
      let d := e 1 1 / (e 1 0 * e 0 1)
      have he'_c0 : ∀ i : Fin 4, e' i.succ 0 = (1 - a) ^ i.val := by
        intro i
        rw [he'_def, scaleEntry_apply, hpow1 i 0]
        dsimp only [a, lam']
        rw [sub_sub_cancel]
        exact scale_col0_pow he10 i
      have he'_r0 : ∀ j : Fin 4, e' 0 j.succ = (1 - b) ^ j.val := by
        intro j
        rw [he'_def, scaleEntry_apply, hpow2 0 j]
        dsimp only [b, nu']
        rw [sub_sub_cancel]
        exact scale_row0_pow he01 j
      have he'_mix : ∀ i j : Fin 4,
          e' i.succ j.succ = d * (1 - a) ^ i.val * (1 - b) ^ j.val := by
        intro i j
        rw [he'_def, scaleEntry_apply, hmix_eq i j]
        dsimp only [d, a, b, lam', nu']
        rw [sub_sub_cancel, sub_sub_cancel]
        exact scale_mix_pow (e 1 0) (e 0 1) (e 1 1) lam nu i j
      have h45 : minorDiff u' v' e' 3 3 4 5 = 0 := hm33' 4 5
      have h54 : minorDiff u' v' e' 3 3 5 4 = 0 := hm33' 5 4
      have h42 : minorDiff u' v' e' 3 3 4 2 = 0 := hm33' 4 2
      have h24 : minorDiff u' v' e' 3 3 2 4 = 0 := hm33' 2 4
      have h33 : minorDiff u' v' e' 3 3 3 3 = 0 := hm33' 3 3
      have h43 : minorDiff u' v' e' 3 4 4 3 = 0 := hm34' 4 3
      have h34 : minorDiff u' v' e' 3 4 3 4 = 0 := hm34' 3 4
      have c10 : e' 1 0 = 1 := by simpa using he'_c0 0
      have c20 : e' 2 0 = 1 - a := by simpa using he'_c0 1
      have c30 : e' 3 0 = (1 - a) ^ 2 := by simpa using he'_c0 2
      have c40 : e' 4 0 = (1 - a) ^ 3 := by simpa using he'_c0 3
      have c01 : e' 0 1 = 1 := by simpa using he'_r0 0
      have c02 : e' 0 2 = 1 - b := by simpa using he'_r0 1
      have c03 : e' 0 3 = (1 - b) ^ 2 := by simpa using he'_r0 2
      have c04 : e' 0 4 = (1 - b) ^ 3 := by simpa using he'_r0 3
      have c11 : e' 1 1 = d := by simpa using he'_mix 0 0
      have c12 : e' 1 2 = d * (1 - b) := by simpa using he'_mix 0 1
      have c13 : e' 1 3 = d * (1 - b) ^ 2 := by simpa using he'_mix 0 2
      have c14 : e' 1 4 = d * (1 - b) ^ 3 := by simpa using he'_mix 0 3
      have c21 : e' 2 1 = d * (1 - a) := by simpa using he'_mix 1 0
      have c22 : e' 2 2 = d * (1 - a) * (1 - b) := by simpa using he'_mix 1 1
      have c23 : e' 2 3 = d * (1 - a) * (1 - b) ^ 2 := by simpa using he'_mix 1 2
      have c31 : e' 3 1 = d * (1 - a) ^ 2 := by simpa using he'_mix 2 0
      have c32 : e' 3 2 = d * (1 - a) ^ 2 * (1 - b) := by simpa using he'_mix 2 1
      have c41 : e' 4 1 = d * (1 - a) ^ 3 := by simpa using he'_mix 3 0
      have fu' : u' = -a * (a - 2) * (6 * a - 5) / 36 := by
        have eq45 : minorDiff u' v' e' 3 3 4 5 = (6 * a ^ 3 - 17 * a ^ 2 + 10 * a + 36 * u') / 24 := by
          rw [minorDiff_33_45, c10, c20, c30, c40]; ring
        rw [eq45] at h45
        linear_combination (2 / 3 : K) * h45
      have fv' : v' = -b * (b - 2) * (6 * b - 5) / 36 := by
        have eq54 : minorDiff u' v' e' 3 3 5 4 = (6 * b ^ 3 - 17 * b ^ 2 + 10 * b + 36 * v') / 24 := by
          rw [minorDiff_33_54, c01, c02, c03, c04]; ring
        rw [eq54] at h54
        linear_combination (2 / 3 : K) * h54
      have ha_ne0 : a ≠ 0 := fun h0 => hu' (by rw [fu', h0]; ring)
      have ha_ne2 : a - 2 ≠ 0 := fun h2 => hu' (by
        have ha2 : a = 2 := sub_eq_zero.mp h2
        rw [fu', ha2]; ring)
      have hb_ne0 : b ≠ 0 := fun h0 => hv' (by rw [fv', h0]; ring)
      have hA : 6 * a ^ 2 - 3 * a * b * d - 3 * a * d - 14 * a - 3 * b * d -
          9 * d ^ 2 + 15 * d + 4 = 0 := by
        have eq42 : minorDiff u' v' e' 3 3 4 2 =
            -a * (6 * a ^ 2 - 3 * a * b * d - 3 * a * d - 14 * a - 3 * b * d -
              9 * d ^ 2 + 15 * d + 4) / 36 := by
          rw [minorDiff_33_42, c10, c20, c30, c40, c01, c02, c11, c12, c21, c22, c31, fu']; ring
        rw [eq42] at h42
        have hmul : a * (6 * a ^ 2 - 3 * a * b * d - 3 * a * d - 14 * a - 3 * b * d -
            9 * d ^ 2 + 15 * d + 4) = 0 := by linear_combination -36 * h42
        exact (mul_eq_zero.mp hmul).resolve_left ha_ne0
      have hAsw : 6 * b ^ 2 - 3 * a * b * d - 3 * b * d - 14 * b - 3 * a * d -
          9 * d ^ 2 + 15 * d + 4 = 0 := by
        have eq24 : minorDiff u' v' e' 3 3 2 4 =
            -b * (6 * b ^ 2 - 3 * a * b * d - 3 * b * d - 14 * b - 3 * a * d -
              9 * d ^ 2 + 15 * d + 4) / 36 := by
          rw [minorDiff_33_24, c10, c20, c01, c02, c03, c04, c11, c12, c13, c21, c22, fv']; ring
        rw [eq24] at h24
        have hmul : b * (6 * b ^ 2 - 3 * a * b * d - 3 * b * d - 14 * b - 3 * a * d -
            9 * d ^ 2 + 15 * d + 4) = 0 := by linear_combination -36 * h24
        exact (mul_eq_zero.mp hmul).resolve_left hb_ne0
      have hB33 : 8 * a ^ 2 * b ^ 2 + 18 * a ^ 2 * b * d - 10 * a ^ 2 * b +
          18 * a * b ^ 2 * d - 10 * a * b ^ 2 + 18 * a * b * d ^ 2 - 27 * a * b * d +
          17 * a * b + 18 * a * d ^ 2 - 18 * a * d + 18 * b * d ^ 2 - 18 * b * d +
          18 * d ^ 3 - 36 * d ^ 2 + 18 * d = 0 := by
        have eq33 : minorDiff u' v' e' 3 3 3 3 =
            (8 * a ^ 2 * b ^ 2 + 18 * a ^ 2 * b * d - 10 * a ^ 2 * b +
              18 * a * b ^ 2 * d - 10 * a * b ^ 2 + 18 * a * b * d ^ 2 - 27 * a * b * d +
              17 * a * b + 18 * a * d ^ 2 - 18 * a * d + 18 * b * d ^ 2 - 18 * b * d +
              18 * d ^ 3 - 36 * d ^ 2 + 18 * d) / 36 := by
          rw [minorDiff_33_33, c10, c20, c30, c01, c02, c03, c11, c12, c13, c21, c22, c31]; ring
        rw [eq33] at h33
        linear_combination 36 * h33
      have hB34 : 12 * a ^ 3 * b ^ 2 + 54 * a ^ 3 * b * d - 24 * a ^ 3 * b +
          72 * a ^ 2 * b ^ 2 * d - 16 * a ^ 2 * b ^ 2 + 54 * a ^ 2 * b * d ^ 2 -
          117 * a ^ 2 * b * d + 50 * a ^ 2 * b + 54 * a ^ 2 * d ^ 2 - 54 * a ^ 2 * d -
          36 * a * b ^ 2 * d + 2 * a * b ^ 2 + 54 * a * b * d ^ 2 - 63 * a * b * d -
          13 * a * b + 54 * a * d ^ 3 - 162 * a * d ^ 2 + 108 * a * d -
          54 * b * d ^ 2 + 54 * b * d - 54 * d ^ 3 + 108 * d ^ 2 - 54 * d = 0 := by
        have eq43 : minorDiff u' v' e' 3 4 4 3 =
            (12 * a ^ 3 * b ^ 2 + 54 * a ^ 3 * b * d - 24 * a ^ 3 * b +
              72 * a ^ 2 * b ^ 2 * d - 16 * a ^ 2 * b ^ 2 + 54 * a ^ 2 * b * d ^ 2 -
              117 * a ^ 2 * b * d + 50 * a ^ 2 * b + 54 * a ^ 2 * d ^ 2 - 54 * a ^ 2 * d -
              36 * a * b ^ 2 * d + 2 * a * b ^ 2 + 54 * a * b * d ^ 2 - 63 * a * b * d -
              13 * a * b + 54 * a * d ^ 3 - 162 * a * d ^ 2 + 108 * a * d -
              54 * b * d ^ 2 + 54 * b * d - 54 * d ^ 3 + 108 * d ^ 2 - 54 * d) / 108 := by
          rw [minorDiff_34_43, c10, c20, c30, c40, c01, c02, c03, c11, c12, c13, c21, c22, c23,
            c31, c32, c41, fu']; ring
        rw [eq43] at h43
        linear_combination 108 * h43
      have hB34sw : 12 * b ^ 3 * a ^ 2 + 54 * b ^ 3 * a * d - 24 * b ^ 3 * a +
          72 * b ^ 2 * a ^ 2 * d - 16 * b ^ 2 * a ^ 2 + 54 * b ^ 2 * a * d ^ 2 -
          117 * b ^ 2 * a * d + 50 * b ^ 2 * a + 54 * b ^ 2 * d ^ 2 - 54 * b ^ 2 * d -
          36 * b * a ^ 2 * d + 2 * b * a ^ 2 + 54 * b * a * d ^ 2 - 63 * b * a * d -
          13 * b * a + 54 * b * d ^ 3 - 162 * b * d ^ 2 + 108 * b * d -
          54 * a * d ^ 2 + 54 * a * d - 54 * d ^ 3 + 108 * d ^ 2 - 54 * d = 0 := by
        have eq34 : minorDiff u' v' e' 3 4 3 4 =
            (12 * b ^ 3 * a ^ 2 + 54 * b ^ 3 * a * d - 24 * b ^ 3 * a +
              72 * b ^ 2 * a ^ 2 * d - 16 * b ^ 2 * a ^ 2 + 54 * b ^ 2 * a * d ^ 2 -
              117 * b ^ 2 * a * d + 50 * b ^ 2 * a + 54 * b ^ 2 * d ^ 2 - 54 * b ^ 2 * d -
              36 * b * a ^ 2 * d + 2 * b * a ^ 2 + 54 * b * a * d ^ 2 - 63 * b * a * d -
              13 * b * a + 54 * b * d ^ 3 - 162 * b * d ^ 2 + 108 * b * d -
              54 * a * d ^ 2 + 54 * a * d - 54 * d ^ 3 + 108 * d ^ 2 - 54 * d) / 108 := by
          rw [minorDiff_34_34, c10, c20, c30, c01, c02, c03, c04, c11, c12, c13, c14, c21, c22,
            c23, c31, c32, fv']; ring
        rw [eq34] at h34
        linear_combination 108 * h34
      by_cases hab : a = b
      · have evA : eval5 (0, 0, a, 0, d) spA1_2a = 0 := by
          rw [← hab] at hA
          dsimp [eval5, evalMon5, spA1_2a, mkT, List.append]; linear_combination hA
        have evB : eval5 (0, 0, a, 0, d) spB1_2a = 0 := by
          rw [← hab] at hB33
          dsimp [eval5, evalMon5, spB1_2a, mkT, List.append]; linear_combination hB33
        have evC : eval5 (0, 0, a, 0, d) spC1_2a = 0 := by
          rw [← hab] at hB34
          dsimp [eval5, evalMon5, spC1_2a, mkT, List.append]; linear_combination hB34
        have hcert := congrArg (eval5 (0, 0, a, 0, d)) cert2a1_identity
        simp only [eval5_sAdd, eval5_sMul, evA, evB, evC, mul_zero, add_zero] at hcert
        dsimp [eval5, evalMon5, mkT] at hcert
        have hC_ne : (235966569278946000 : K) ≠ 0 := by norm_num
        apply ha_ne2
        apply mul_left_cancel₀ hC_ne
        linear_combination -hcert
      · have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
        have h3ab : (a - b) * (3 * (a + b) - 7) = 0 := by
          linear_combination (1 / 2 : K) * hA - (1 / 2 : K) * hAsw
        have hs : a + b = 7 / 3 := by
          have h := (mul_eq_zero.mp h3ab).resolve_left hab_ne
          linear_combination (1 / 3 : K) * h
        set s := a + b
        set p := a * b
        have hp_ne : p ≠ 0 := mul_ne_zero ha_ne0 hb_ne0
        have hAsum_sp : 6 * (s ^ 2 - 2 * p) - 6 * p * d - 6 * s * d - 14 * s -
            18 * d ^ 2 + 30 * d + 8 = 0 := by
          dsimp only [s, p]; linear_combination hA + hAsw
        have hB33_sp : 8 * p ^ 2 + 18 * p * s * d - 10 * p * s + 18 * p * d ^ 2 -
            27 * p * d + 17 * p + 18 * s * d ^ 2 - 18 * s * d +
            18 * d ^ 3 - 36 * d ^ 2 + 18 * d = 0 := by
          dsimp only [s, p]; linear_combination hB33
        have hB34sum_sp : 12 * p ^ 2 * s + 54 * p * (s ^ 2 - 2 * p) * d -
            24 * p * (s ^ 2 - 2 * p) + 144 * p ^ 2 * d - 32 * p ^ 2 +
            54 * p * s * d ^ 2 - 117 * p * s * d + 50 * p * s +
            54 * (s ^ 2 - 2 * p) * d ^ 2 - 54 * (s ^ 2 - 2 * p) * d -
            36 * p * s * d + 2 * p * s + 108 * p * d ^ 2 - 126 * p * d - 26 * p +
            54 * s * d ^ 3 - 162 * s * d ^ 2 + 108 * s * d -
            54 * s * d ^ 2 + 54 * s * d - 108 * d ^ 3 + 216 * d ^ 2 - 108 * d = 0 := by
          dsimp only [s, p]; linear_combination hB34 + hB34sw
        have hB34diff_sp : (a - b) * (12 * p ^ 2 + 54 * p * s * d - 24 * p * s +
            54 * p * d ^ 2 - 117 * p * d + 50 * p + 54 * s * d ^ 2 - 54 * s * d +
            36 * p * d - 2 * p + 54 * d ^ 3 - 162 * d ^ 2 + 108 * d +
            54 * d ^ 2 - 54 * d) = 0 := by
          dsimp only [s, p]; linear_combination hB34 - hB34sw
        have hdiff0 := (mul_eq_zero.mp hB34diff_sp).resolve_left hab_ne
        rw [hs] at hAsum_sp hB33_sp hB34sum_sp hdiff0
        have hp_lin : p * (12 * p - 11) = 0 := by
          linear_combination 3 * hB33_sp - hdiff0
        have hp12 : 12 * p - 11 = 0 := (mul_eq_zero.mp hp_lin).resolve_left hp_ne
        have h77 : (77 : K) = 0 := by
          linear_combination
            (54 * d ^ 2 + 18 * d * p - 48 * d + 18 * p - 31) * hp12 -
            33 * hAsum_sp + 6 * hB33_sp - 6 * hB34sum_sp
        norm_num at h77

end Case2AElimination

section Case2BElimination

private def spF1_2b : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-1 : ℤ), mkT 0 0 1 0 0 6, mkT 0 0 2 0 0 12,
     mkT 1 0 0 0 0 6, mkT 1 0 1 0 0 6, mkT 2 0 0 0 0 1,
     mkT 2 0 1 0 0 (-9 : ℤ), mkT 3 0 0 0 0 (-6 : ℤ) ] : SPoly5)
private def spP42_2b : SPoly5 :=
  ([ mkT 0 0 0 0 0 5, mkT 0 0 0 0 1 (-8 : ℤ), mkT 0 0 0 0 2 12,
     mkT 0 0 0 1 0 (-1 : ℤ), mkT 0 0 1 0 0 (-6 : ℤ), mkT 0 0 1 0 1 24,
     mkT 0 0 1 0 2 36, mkT 0 0 1 1 0 6, mkT 0 0 2 0 0 4,
     mkT 0 0 2 1 0 12, mkT 0 1 0 0 0 (-1 : ℤ), mkT 0 1 0 0 1 (-8 : ℤ),
     mkT 0 1 1 0 0 6, mkT 0 1 1 0 1 (-24 : ℤ), mkT 0 1 2 0 0 12,
     mkT 1 0 0 0 0 (-6 : ℤ), mkT 1 0 0 0 2 (-12 : ℤ), mkT 1 0 0 1 0 6,
     mkT 1 0 1 0 0 (-6 : ℤ), mkT 1 0 1 0 1 (-48 : ℤ), mkT 1 0 1 1 0 6,
     mkT 1 1 0 0 0 6, mkT 1 1 0 0 1 12, mkT 1 1 1 0 0 6,
     mkT 1 1 1 0 1 12, mkT 2 0 0 0 0 (-5 : ℤ), mkT 2 0 0 0 1 8,
     mkT 2 0 0 1 0 1, mkT 2 0 1 0 0 9, mkT 2 0 1 1 0 (-9 : ℤ),
     mkT 2 1 0 0 0 1, mkT 2 1 0 0 1 (-4 : ℤ), mkT 2 1 1 0 0 (-9 : ℤ),
     mkT 3 0 0 0 0 6, mkT 3 0 0 1 0 (-6 : ℤ), mkT 3 1 0 0 0 (-6 : ℤ) ] : SPoly5)
private def spF5_2b : SPoly5 :=
  ([ mkT 0 0 0 0 0 5, mkT 0 0 0 0 1 (-9 : ℤ), mkT 0 0 0 0 2 18,
     mkT 0 0 0 0 3 18, mkT 0 0 0 1 0 (-3 : ℤ), mkT 0 0 0 1 1 9,
     mkT 0 0 1 0 0 (-3 : ℤ), mkT 0 0 1 0 1 9, mkT 0 0 1 1 0 9,
     mkT 0 0 1 1 1 27, mkT 0 1 0 0 0 (-3 : ℤ), mkT 0 1 0 0 1 (-9 : ℤ),
     mkT 0 1 0 0 2 (-36 : ℤ), mkT 0 1 0 1 0 (-3 : ℤ), mkT 0 1 1 0 0 9,
     mkT 0 1 1 0 1 9, mkT 0 1 1 1 0 (-9 : ℤ), mkT 0 2 0 0 0 (-2 : ℤ),
     mkT 0 2 0 0 1 18, mkT 0 2 1 0 0 (-6 : ℤ), mkT 0 2 1 0 1 (-18 : ℤ),
     mkT 1 0 0 0 0 (-3 : ℤ), mkT 1 0 0 0 1 (-9 : ℤ), mkT 1 0 0 0 2 (-36 : ℤ),
     mkT 1 0 0 1 0 9, mkT 1 0 0 1 1 9, mkT 1 0 1 0 0 (-3 : ℤ),
     mkT 1 0 1 1 0 (-9 : ℤ), mkT 1 1 0 0 0 9, mkT 1 1 0 0 1 45,
     mkT 1 1 0 0 2 18, mkT 1 1 0 1 0 (-9 : ℤ), mkT 1 1 1 0 0 (-9 : ℤ),
     mkT 1 1 1 1 0 18, mkT 1 2 0 0 0 (-6 : ℤ), mkT 1 2 0 0 1 (-18 : ℤ),
     mkT 1 2 1 0 0 12, mkT 2 0 0 0 0 (-2 : ℤ), mkT 2 0 0 0 1 18,
     mkT 2 0 0 1 0 (-6 : ℤ) ] : SPoly5) ++
  ([ mkT 2 0 0 1 1 (-18 : ℤ), mkT 2 1 0 0 0 (-6 : ℤ), mkT 2 1 0 0 1 (-18 : ℤ),
     mkT 2 1 0 1 0 12, mkT 2 2 0 0 0 8 ] : SPoly5)
private def spF6_2b : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-14 : ℤ), mkT 0 0 0 0 1 48, mkT 0 0 0 0 2 (-72 : ℤ),
     mkT 0 0 0 1 0 12, mkT 0 0 0 1 1 (-24 : ℤ), mkT 0 0 1 0 0 24,
     mkT 0 0 1 0 1 (-72 : ℤ), mkT 0 0 1 1 0 (-36 : ℤ), mkT 0 0 2 0 0 (-8 : ℤ),
     mkT 0 1 0 0 0 12, mkT 0 1 0 0 2 72, mkT 0 1 0 1 0 3,
     mkT 0 1 1 0 0 (-36 : ℤ), mkT 0 1 1 0 1 72, mkT 0 1 1 0 2 72,
     mkT 0 1 1 1 0 18, mkT 0 1 2 1 0 12, mkT 0 2 0 0 0 2,
     mkT 0 2 0 0 1 (-48 : ℤ), mkT 0 2 1 0 0 12, mkT 0 2 2 0 0 8,
     mkT 1 0 0 0 0 24, mkT 1 0 0 0 1 (-36 : ℤ), mkT 1 0 0 0 2 144,
     mkT 1 0 0 0 3 72, mkT 1 0 0 1 0 (-36 : ℤ), mkT 1 0 0 1 1 36,
     mkT 1 0 1 0 1 72, mkT 1 0 1 1 0 36, mkT 1 0 1 1 1 72,
     mkT 1 1 0 0 0 (-36 : ℤ), mkT 1 1 0 0 1 (-108 : ℤ), mkT 1 1 0 0 2 (-216 : ℤ),
     mkT 1 1 0 1 0 18, mkT 1 1 1 0 0 36, mkT 1 1 1 0 1 (-72 : ℤ),
     mkT 1 1 1 1 0 (-54 : ℤ), mkT 1 2 0 0 0 12, mkT 1 2 0 0 1 144,
     mkT 1 2 1 0 0 (-36 : ℤ) ] : SPoly5) ++
  ([ mkT 1 2 1 0 1 (-72 : ℤ), mkT 2 0 0 0 0 2, mkT 2 0 0 0 1 (-84 : ℤ),
     mkT 2 0 0 0 2 (-144 : ℤ), mkT 2 0 0 1 0 24, mkT 2 0 0 1 1 60,
     mkT 2 0 1 0 0 (-18 : ℤ), mkT 2 1 0 0 0 24, mkT 2 1 0 0 1 252,
     mkT 2 1 0 0 2 72, mkT 2 1 0 1 0 (-39 : ℤ), mkT 2 1 1 1 0 27,
     mkT 2 2 0 0 0 (-26 : ℤ), mkT 2 2 0 0 1 (-96 : ℤ), mkT 2 2 1 0 0 18,
     mkT 3 0 0 0 0 (-12 : ℤ), mkT 3 0 0 0 1 72, mkT 3 0 0 1 1 (-72 : ℤ),
     mkT 3 1 0 0 1 (-72 : ℤ), mkT 3 1 0 1 0 18, mkT 3 2 0 0 0 12 ] : SPoly5)
private def spQalt2_0 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-1371720357853412815729683838766845979598877164495278232143355454706242522440931764041968000971453175373344998386501229845130950667656 : ℤ), mkT 0 0 0 0 1 5873967411858921729183924607524637646698496464581126185618989957415564857831842848643042782111438671237776467963236648603689416122440, mkT 0 0 0 0 2 (-3172550455986853186034448821191509686832544602098859854527407848965060829054656335376903677301540649917747914250216716794011932410682 : ℤ),
     mkT 0 0 0 0 3 281097892408924427880816547802473269397488694794853165811114126380106775218197982514665791194693948169361655423980316798651387014286, mkT 0 0 0 0 4 13997451371860102501021957602026581913819192997522270360893222335290988532306800350363297688538535115871140473916300099106985279313392, mkT 0 0 0 0 5 996289042536629888333326457365137772606830212365305840042948372129565104626474591632710471803918125484652986201506533608175729074592,
     mkT 0 0 0 1 0 1152470553126888572619708693733468289668090270809322907137651011811912101039294080446557203214358339675530847988520725331768160797366, mkT 0 0 0 1 1 (-11571525685454302414926618502850157173200280662597265706364337879447447222547536033356357733710064543096391786616933403161438618917390 : ℤ), mkT 0 0 0 1 2 (-583510805640530330074752361809238371267397788541806288177741754503899425817626691321849310521447692451682792294237913588469875721388 : ℤ),
     mkT 0 0 0 1 3 60613209652014197491481047057276720350019865434215398225748347821471017727898232663005508400393207444156747259811631271897637281774448, mkT 0 0 0 1 4 30197501405690772584602357341989355049918781466655059711060558156085279778456669950902459602091178372415524285047348007661553435778032, mkT 0 0 0 2 0 4245556517250167088438115805911595301352157981832190230723972882875607843867419012592709183697338534873798357106677173462067596191466,
     mkT 0 0 0 2 1 (-13465021438472460827056872950898486475952730462521416007727483156532021729672706862466589056532776550369097339150012003546657984322554 : ℤ), mkT 0 0 0 2 2 (-1991978623883539914667108325064225464287642843186866812880194612175280975101582504453979911000008820587530924042947126756521774927058 : ℤ), mkT 0 0 0 2 3 18251956582593048300939511598321122990866471982464191670873260060986533835440843026493374950601986604152060316111625606375907969844490,
     mkT 0 0 0 2 4 (-86353662510349837650995564048358326322039910471268526750857047039741066914014744395219353796406721042298503139757549260850872794336 : ℤ), mkT 0 0 1 0 0 497600495350842614789810819368279275844730761307329968187806234555557022096232051735661296994368814132126305346632072593408724962870, mkT 0 0 1 0 1 (-488035297219611667381597310123771233231044797061563551166424953687247089413217180423740660771788567559566145556913628727236194599598 : ℤ),
     mkT 0 0 1 0 2 816959891164334176915898709132073408223582476139094995029101775722374516079397239359902908408677612852596969079079547134296057335872, mkT 0 0 1 0 3 110698782504069987592591828596126419178536690262811760004772041347729456069608287959190052422657569498294776244611837067575081008288, mkT 0 0 1 1 0 1193533902814472704809666007750939781209498510595666906546871931592744070127372761224656389095749658949308176051706449185663953334624,
     mkT 0 0 1 1 1 1017929710131306962522966552033069612644853039090451745760138667638563165419126460025823609472881746191436766374200004617997945344980, mkT 0 0 1 1 2 4371653404454173026086892520190713733662270723714766395984610092762551858212341828427897281082626891083178451814931799405665090947072, mkT 0 0 1 1 3 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864,
     mkT 0 0 1 2 0 (-1290179550548883801554964943363928692655374553033755006413820141959270895454907160415933476745821544955536251623139547902687832133750 : ℤ), mkT 0 0 1 2 1 7561793660698840580069624980436964705343784280582280505275556470005276976018572983088746606677110581531010766687010310731146802075010, mkT 0 0 1 2 2 4825472948015234733475775149572078276458606170707089586114761888605271854919413953638431883720276756977100074230034569476474057770752,
     mkT 0 1 0 0 0 843503820969289371227797172025115885445021033379591233797719584612644904812902349944072419765475019901810469011001067338592666162263, mkT 0 1 0 0 1 (-8040977484955863013002981045670043209523508890172496908823735145084255005630068874932511230089785249270425150001665238305194569545078 : ℤ), mkT 0 1 0 0 2 (-1747691030899508169823198478586996600513584638738085843040058430330161505259680697576181244322277761888683330313872574390200298029556 : ℤ),
     mkT 0 1 0 0 3 (-16148290149823830679511079024609028831564265750119178791487782745415286676041826014890952913608304375824543322372232659299252996892508 : ℤ), mkT 0 1 0 0 4 (-20792919555248659315062773508558147684542359618809745639496736435576310969950422696755781972401503354977657085201034056449722728124392 : ℤ), mkT 0 1 0 1 0 8967795161183693155060323607291689954542643694526703278419534015501924260119260101268629966161940516469787318728346928812955956088465,
     mkT 0 1 0 1 1 (-7534033946666701983970590989560211122478168507788859580261842149905394169130136351621873321150942226698665181385218096130945456330226 : ℤ), mkT 0 1 0 1 2 (-77222008289573290088372359040291282541466219936170869660950118928983517934173099724810584590314237556449282386454927816661285429045112 : ℤ), mkT 0 1 0 1 3 (-52857141729618892681228567610624158646670186187815059874920072216279269900751756434966743425870269107831270349392318917222499305610288 : ℤ),
     mkT 0 1 0 1 4 (-484348851361598804754293480335622389256285356222243524190491109500694799755534438497342870759893658492010717272995484744090929499336 : ℤ), mkT 0 1 0 2 0 2296581858649980479382708805315114951464392364434350391927990306019122982016757022847021745029559177171188211315505842132520320364558, mkT 0 1 0 2 1 11825437093204029594158031995851984597189717997713566527150782831812047241302004608087709056033345650468093599269431199384601119754402,
     mkT 0 1 0 2 2 (-33075556228611498581969184886148416388212098539270088464430711911625452935725841782495105540884044246993920166719778230415435259436144 : ℤ) ] : SPoly5) ++
  ([ mkT 0 1 0 2 3 1501428785460296045195965487198564110815198686205779097722856902166556068886051685673402000170741901594461106713028998668457596731600, mkT 0 1 1 0 0 1040563059729354450832566564615288081717508873095849873636680602295656232255219914890897784491403684012375000301368762389622656582354, mkT 0 1 1 0 1 (-2394681018333710224461919112325243001073142160138420899344917395091663954806240826550977607233555501382460227992298623812340284286686 : ℤ),
     mkT 0 1 1 0 2 148659280072294678931827874356944500558070918592385229245529133507674412020737695462737284441356820941622900263105156351381669904616, mkT 0 1 1 0 3 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864, mkT 0 1 1 1 0 (-4359332778630316263963529135516978054430639234445822929309171599297959275061631477258970544650531467490411622293031841680861190644270 : ℤ),
     mkT 0 1 1 1 1 43469960580160110775799535347804717226311478573796383734774196848028464525622691842823352700195175589846447126625223174436482319136, mkT 0 1 1 1 2 (-2796194323767783302960408090202877333749810623500208163126692815027916582459083472846554604008545680393725957479851788817366023050192 : ℤ), mkT 0 1 1 2 0 (-4075320581465893168390254805517040435980515072294617623873765174116214744528356436639342915867765851150779488191928060178798671206032 : ℤ),
     mkT 0 1 1 2 1 (-15746516704824323460842719530661252498936770849204132457399101513935598687291098402941176749018884544848418831965374269353013763556974 : ℤ), mkT 0 1 1 2 2 (-51608422829234145216405875277572436247808754153941228918749291100390530722523542456659561352859623462688073296215915035002839033432 : ℤ), mkT 0 2 0 0 0 4273587739755198508203513987466670974796097660743488504771684893611771141916050052055317116589954462396934533783347724295166686176993,
     mkT 0 2 0 0 1 (-5255185605279020302919839940532787572627235212386569402502228153033773547544448423757970976330205674678265858042172200429326160700618 : ℤ), mkT 0 2 0 0 2 (-5648314191069878838091414366854002876737988863110654194657495956963767755526828382833901400715040464830868738963532571153200816483650 : ℤ), mkT 0 2 0 0 3 22828781432718569296851890013617298567024601126956081598799778911939018467689265540748548051754339780446992977459073510527241659272710,
     mkT 0 2 0 0 4 (-190818436685806678004878265503356227438041137095869980042039102630972319189868596834622911161916723652849455988065231818722808709512 : ℤ), mkT 0 2 0 1 0 2290322522899929253735835510207869421645204329890119217832317652885153033183621193716032618149615803132712178887550950638525887663858, mkT 0 2 0 1 1 34802035109848094836168377628540952978129047894000751501558054229791656865251189779421041742458617797329180975864921101010504295327626,
     mkT 0 2 0 1 2 19100114022994511887708886458082882395522447097774988927978369927639145231710412733366623591060403733891120273338166015395412692667600, mkT 0 2 0 1 3 1728547430042594420840311876282810451144659234260027219191862688722942766135743937673577171078631258373891187744878704267381694228112, mkT 0 2 0 2 0 (-6967188609650883543103729724813360564432085238058293671065874312294326146148304385299105789592330065447201921296058606741235264278444 : ℤ),
     mkT 0 2 0 2 1 22990928580725603425754490748907277119295725794064073341687939924747244282710058449930246199801230251713527313132723945362856362163648, mkT 0 2 0 2 2 7888065316532448907348853452205347804066983743515468774858606685167827219327039072928459649193884260782004958516076474701575582181100, mkT 0 2 1 0 0 (-2634938279681739941013303462898530344546611414250385259098208300940432695718501937304179832301038641557596286819528160216958636061142 : ℤ),
     mkT 0 2 1 0 1 (-1215167429298404843738386432653168649723293311736014624189585546126975676761553071507269962784026008238326496676820053078463277150318 : ℤ), mkT 0 2 1 0 2 (-6218952284988045585979013815395347767206639780559557275048662096891509028197538322970885508279137478810054585656754328864864743493328 : ℤ), mkT 0 2 1 1 0 (-5148490566860435779812076934925312893376386649951160815466771597159896335756908717463178814087590760812469385462550669790011727155192 : ℤ),
     mkT 0 2 1 1 1 (-12369475339291102783742693205997811272095732963400248824177881532072351428047137461631146774097344192093818138234222109330208893375560 : ℤ), mkT 0 2 1 1 2 4302521282277368950296533111608027823083466859819486805872613296652492700606954356874969033760293190755678358099366820130010260943360, mkT 0 2 1 2 0 4368662934159301432349549780632959131751430173367603235989940342425090102089197983641726347230065352357220832830238807425216595439710,
     mkT 0 2 1 2 1 356314263782587164887520404617511219291192528756464223763399696033832773945159676102918577851065423338955577903947289398488479985328, mkT 0 3 0 0 0 1157448965604568318228054585325710475633230898565269504855802844014608294907311908546886512818009897656493619385677785230136326762289, mkT 0 3 0 0 1 14241213378494715205450351676457030548155671086770135193375606787155768147221853277306538202434949549762137003733930950841988125852586,
     mkT 0 3 0 0 2 4302375886452159955156429257698706152599784157360746028340952950375970785704247168406488475789098187651652460664619118146887685134976, mkT 0 3 0 0 3 (-3038807844146294700261940878025947695676249757902221390404543086564705968644221587889052648850186362432293497573036577782118265484952 : ℤ), mkT 0 3 0 0 4 (-31990256692570292859440056856553934597718879117354953723992573015700863513389043786760967327188162508579557337088567788147353319424 : ℤ),
     mkT 0 3 0 1 0 (-12263033380404891972540981658555455676213016414507612187905869879272825043713007409945929532930397166883412246560779662341665734436818 : ℤ), mkT 0 3 0 1 1 17705757402826256986221447962110172081090486582675937439617334000664765631734435021254490260982006239758972292610422913978983060111260, mkT 0 3 0 1 2 11341010740285818471013911992376080907583491584623344107115611332568874488957484416534346252219203095673907463618356822379474707026616,
     mkT 0 3 0 2 0 (-1751123195335078022051128853148744591740582390257315702242414157099502469225908751567384573151613805969968805909742541022295763152191 : ℤ) ] : SPoly5) ++
  ([ mkT 0 3 0 2 1 (-12799245340469052496490527811753574234018251457957479718738016276692352342640236184896265657752699269872115588212271770240511940335618 : ℤ), mkT 0 3 1 0 0 (-1611106026100590246069944319854073036145470247088048959011797880663442655712179592057934983014014618316499867384475764509562080801514 : ℤ), mkT 0 3 1 0 1 3423137240422953336592380500119744541235978220284910208141138703309485610777919208873711841037917129813462780231457316929789868394078,
     mkT 0 3 1 0 2 4340312440637867396423760903255895106613133600200120679223959701997972112882160765438863177065806149140956518079395487001308496470312, mkT 0 3 1 1 0 7454517531117879241767040463540638681133511081270941509672065190197672442031025951683877115933137337890684687196848963281515472246010, mkT 0 3 1 1 1 1014674359014761163468719638271324875058783219852482296287818237327806512950784103724419154955569806460080702418564263243766568131524,
     mkT 0 3 1 2 0 (-516260561528903877915910862009351797799902556968590391080507591409401044099049277024260167768692787165126214140271460786214354690304 : ℤ), mkT 0 4 0 0 0 (-5304577717659690048724055403713763883688802939858525850420055253117871043953284278996166370333786318915264455792159258460783872286069 : ℤ), mkT 0 4 0 0 1 (-491461682846988031867846495589318518981314995979448211471474288728342844076356002114336071956586277081052088810844097998596345954198 : ℤ),
     mkT 0 4 0 0 2 8613595058500988457632711674485572062543494576031272386294829083572120180707105835239773643466697646983318851354519571884574342978352, mkT 0 4 0 0 3 (-65119023242065158972043554856252372009471428586394911157510517328002396465154491371650380351664749035873320980551004437840257460736 : ℤ), mkT 0 4 0 1 0 (-3567707136993230434842227891433918588389994091948008560752266473038225157834070549069167394652878983034671347300483659177033706279545 : ℤ),
     mkT 0 4 0 1 1 (-18653801850877271628229772612955893527133952713714649299365611364030521361643565477806327263632642401379002350526076125129207846022222 : ℤ), mkT 0 4 0 2 0 3321291489365181027643431508660241673955688419107153864967497292447470264373044765795237596790459470267761742363510032388946271690362, mkT 0 4 1 0 0 3061426911940460168148205468489860834370827041711998471353563188270336353920287421668076907571632889844430365275421942339247402109392,
     mkT 0 4 1 0 1 674746504428773398989522354982438342791502048651088866559789191596401110203091869608276389751452947366890089994574988688249887642524, mkT 0 4 1 1 0 (-799657290922406231624014319179338638952874825153965259505856734306839537413162151612877057016938517074464050259431962331042113404020 : ℤ), mkT 0 5 0 0 0 (-1767244469654017061531050189855406483936969504608379718520025374939506114036489496556834429158267096501044048310449800950661514878472 : ℤ),
     mkT 0 5 0 0 1 (-6327556017271765586843608802189518893722108452812746856197159157724961607802822825144762706169811019970170374842486062712560465775132 : ℤ), mkT 0 5 0 0 2 (-183089740681907508255914597953973828079167089452163821645279082897800562606043621589676006507660199538023182040369190159298625872896 : ℤ), mkT 0 5 0 1 0 5461641006344295287374316950877220780588402010798700158768333239933721176312697435339599974654249669903248669608346349196099621069318,
     mkT 0 5 1 0 0 (-353546161238327046687335069720824811240985014776744095068043843517674256841057858932521173742352128114835516719418852595758066791960 : ℤ), mkT 0 6 0 0 0 2169002018838063728325423687518519011350300016273834557658228760524595338794441229048692751290067210834414880309083712392680658730652, mkT 1 0 0 0 0 (-1307317659797185372295198249692436821181247193624340699530337936990419178123980303833490557547472662501026344191306623769630188264954 : ℤ),
     mkT 1 0 0 0 1 (-2775377808470060690175563874189548619768770040633751992213986074509500427688496005066883044997499518670657367973254650919463529434352 : ℤ), mkT 1 0 0 0 2 1614989768363454087843831305429864292475239752009676222491527590137602711079231986218548077606231274569802352900128903762907753090354, mkT 1 0 0 0 3 (-28082133705295852433983761851849961505271843033413581001049362235740675790971873834838493505659617561939386817437664976914554068325896 : ℤ),
     mkT 1 0 0 0 4 (-3320963475122099627777754857883792575356100707884352800143161240431883682088248638775701572679727084948843287338355112027252430248640 : ℤ), mkT 1 0 0 1 0 1861019617675589062642706806074012039556443902683837479097275067632182845523382345861878237490743377290431535584819617123645779766644, mkT 1 0 0 1 1 13497032038693917747905771765169968525175812271469338410064972078546732605992584391786515757805389899153098322184960232643010916173710,
     mkT 1 0 0 1 2 (-65488383354688377962522597278365907636761586986710960089442237483377903832746829323397942743442161805306262106077986348065480359735498 : ℤ), mkT 1 0 0 1 3 (-59435151379094008926412357804209954787286198351222882222425950045834944864506249664127279573618003233509444474824230036837357277912840 : ℤ), mkT 1 0 0 2 0 231836827995255791911930619122864344601940346391599110634089533123060019706072052088289551802464352451454207179775879030548641931122,
     mkT 1 0 0 2 1 5232867080826921378791040099192979960645259974290941929532051609755673036323570782285483366208181907664878742579118125870293712333170, mkT 1 0 0 2 2 (-17275271645321931585003518008274167135454855440150301517333592431968462973614871776615996672478003507190598297884380108449593441200168 : ℤ), mkT 1 0 0 2 3 1402970807130617783208515595675187059430901728925405290259494471662364757637995708123589063203082237887692250936047502343281176520208,
     mkT 1 0 1 0 0 (-15290945322817104715434155455137135159287546279048403867371787236574645311490073712880589948338746105856329745548721644931809828442 : ℤ), mkT 1 0 1 0 1 (-846587776136463182562825641663166096614422223448171626526499308960423827679196723439955642141502016295203396601405137462301896284968 : ℤ), mkT 1 0 1 0 2 (-221397565008139975185183657192252838357073380525623520009544082695458912139216575918380104845315138996589552489223674135150162016576 : ℤ),
     mkT 1 0 1 1 0 (-312183153280144251424403495218661291246378430593360850381570271121087102569705164271425668097915861481606042560572970047247055588044 : ℤ) ] : SPoly5) ++
  ([ mkT 1 0 1 1 1 (-4645413948300498808989575839283148429207850575463099042160945030434531660767546803501751051594437354883738335934164526976695912863568 : ℤ), mkT 1 0 1 1 2 (-664192695024419925555550971576758515071220141576870560028632248086376736417649727755140314535945416989768657467671022405450486049728 : ℤ), mkT 1 0 1 2 0 241571657654688652019992276859036183353448649088968253193293212320129317746181068342909055982451411787340489850250846353443291143398,
     mkT 1 0 1 2 1 (-5310895770224246383307991741026154578831747444673631849420402726595435215808565581663058218622390370595653077061470998891277027141672 : ℤ), mkT 1 1 0 0 0 1525385348135066588754448793691489821033228636580388020955567957058840442901761503917211284411397925309614873482510755892713691913715, mkT 1 1 0 0 1 13127318888112793673681978695646763647421440145248494018124593267807771713323285322276604607879119093806552752808384199839630465080670,
     mkT 1 1 0 0 2 13259868916682939574622939907674020485568148139172277435568821058038258196950778872073581203246552977904409784229539919726964448593626, mkT 1 1 0 0 3 51862452133165638235355678138180919659930410835890705397350493906785597171449917480655543907852560762774525484369658649393449172663240, mkT 1 1 0 0 4 1328385390048839851111101943153517030142440283153741120057264496172753472835299455510280629071890833979537314935342044810900972099456,
     mkT 1 1 0 1 0 2568051045896187537266446470162343247301253064016540916372670999714561909673445583337587258166077648899513333726180624947436307530419, mkT 1 1 0 1 1 23539218443760347125151647829189975766857040866854069870597742300733468102611190089896983749141842358787466078913240994814620812532288, mkT 1 1 0 1 2 80185365343489748982506469132220575366318000901014672661381021668167533612441398388385665526968638187447716061042708450694818528854036,
     mkT 1 1 0 1 3 22502555040620495286806342861271155546986446059017100760850778267242277124001681824554849501406854694731333958831921943959832803174288, mkT 1 1 0 2 0 200502846423656409108243436431034853229034909665936914707444503883738331044649894946179061436080535350471226057509129838348550005842, mkT 1 1 0 2 1 1544158217757569859812316899202328562896298266280977697269369258776386020958039880647068844416519711378773460208126331945128657553000,
     mkT 1 1 0 2 2 (-271521480314736983305420240591457380092143405890824448638739586009345481604016066431566774342007479105386020587434119813820800368000 : ℤ), mkT 1 1 1 0 0 (-223109908440537829926763993622403563379179013139709799322637393719178808099678745739136017340940805734557574773808759969659194347350 : ℤ), mkT 1 1 1 0 1 (-197773829692757815205052200949585422119229916128246603454934426683564288894998009295890924070381642501768874730988131567221443451728 : ℤ),
     mkT 1 1 1 0 2 (-553493912520349937962959142980632095892683451314058800023860206738647280348041439795950262113287847491473881223059185337875405041440 : ℤ), mkT 1 1 1 1 0 738338850018602673135271694021191043383585452980453412499795783352243763703001845116225892485712057688770699959028957500993261162840, mkT 1 1 1 1 1 2456637790369646280794206305911132257033472587959591323670204029033606613306634114706826804165089524020883235420504248797463067738208,
     mkT 1 1 1 1 2 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864, mkT 1 1 1 2 0 1917155064403347597047844665971711755135493536529581021546294226210521718668834141220994954872933632030225014501727050723689457753598, mkT 1 2 0 0 0 1914395958682288067757575130185844419712689055398179146930220727171630526622211027052400724383207976647985312848137537457641357042981,
     mkT 1 2 0 0 1 2609002257268332166884337829743748102292229198401532555915441958012522824802133580809215659727801665626812489187560682869313803033556, mkT 1 2 0 0 2 (-28121414039454284601388180839107862177589946849063061046335227771432634970489249814130336368026456179090986334697669482244909374095646 : ℤ), mkT 1 2 0 0 3 (-15742529031015694444376040445673585340592140640269434666412157504682356179888240550850413592827825057475136234318664773344336728691592 : ℤ),
     mkT 1 2 0 1 0 (-2249913460766690958707335227181619692177482806707791149247113408936107696138090359961683541872609281804886516312027996890039695942740 : ℤ), mkT 1 2 0 1 1 (-23748171611755599559892926475154298479882500064714767648240461731510142951969802421503671257785284126186624512100723572091303202430684 : ℤ), mkT 1 2 0 1 2 (-26248486031906679156634260052131307578490988363458768251174821914952959442033660686175242113639666498705615341190544810749128268159576 : ℤ),
     mkT 1 2 0 1 3 (-258249456615566274632794570999441016075631862735582351332602992699697097361308226255907203896894099083418972357502795932717156542424 : ℤ), mkT 1 2 0 2 0 1535380733831865462344039314477871108975752803027455462792468897437417785538937000850373469235129260079551080358139335390213626956960, mkT 1 2 0 2 1 (-5077261317183278957211119484083758733746540279817976206204966159835101917320935855452314794049345285522323052053913474849707794695198 : ℤ),
     mkT 1 2 0 2 2 (-211681611851245495708030960231392350267940766555198924969198066846104558747262506821983447044213915723640230270239416330370753648994 : ℤ), mkT 1 2 1 0 0 403301580236097683135454428998285516718931611384727081337683592395549744265225564135113458942214350300989652641749357774871292057658, mkT 1 2 1 0 1 6364982661416232447679539810878943323951088138353100683510414860136139856935507656461957209355913230830361750184668431057941994471000,
     mkT 1 2 1 0 2 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864, mkT 1 2 1 1 0 2729897064023717083139852531565121862966777805495264440989448328222285170890177295586770134377829297856357993657730719989973875891536, mkT 1 2 1 1 1 (-4423736217489612732955940688514887325632009955746062002071081732998280561667792031839651523949798722941944130702326615123105248073984 : ℤ),
     mkT 1 2 1 2 0 (-1922212895994411275762061553020997286509796749267644711831990165412464946386520682141583728728552129285190677405269454648517181760404 : ℤ) ] : SPoly5) ++
  ([ mkT 1 3 0 0 0 (-1833504717570193828828198274362172718612225337671757547067165276623966070132373297035573795966351116642016830914557568372162977015675 : ℤ), mkT 1 3 0 0 1 (-18461364315249650907604995710420241258489361534396180639974506402468078542869429679668284909525983977915227563428205282141025253341874 : ℤ), mkT 1 3 0 0 2 11610472642301655635865475967335704251817402582100537843570637106805538633554660850534544246798267109380928055241159270950194960596486,
     mkT 1 3 0 0 3 (-155085511018582723544423872432213935421015069175472221725790064054516543182650157928054329659192444618676544467497967888612607131064 : ℤ), mkT 1 3 0 1 0 1563016767801425849673719983574754603871204964786777992603483086867684279031949586429698452651382166253344105120286885707914820625860, mkT 1 3 0 1 1 (-2110410538121950187570657206266900306460720058391589835498677510886845873829004643746999965194097862143921140101452633201094521862618 : ℤ),
     mkT 1 3 0 1 2 (-691812094409148588864115389995647095188174558423883598535835153826660396363353426888517610545076654932245978729617994159480065169966 : ℤ), mkT 1 3 0 2 0 (-1271794575115269431374468847255222642577619793416075516371996007996526482686169235465830031015285470534513520099822341413649713968691 : ℤ), mkT 1 3 0 2 1 3997034097001303794804825308521803111138908080697307218235234274223242091061392487479554479106602383195525346422342737758805250571348,
     mkT 1 3 1 0 0 1089511232191431408460470199432592170201718685097195411502429612379552244836536190407268740528361533716171822949211974202840643691718, mkT 1 3 1 0 1 (-4407600382473462116204135639615757053405583213148726081978909638828663753146070301016728504780732676158511280617101023650540134951776 : ℤ), mkT 1 3 1 1 0 (-3138463538263622627588181406489337023085431786340329930315794960952385834365171811614434919608693840511802774425185667257585902607420 : ℤ),
     mkT 1 4 0 0 0 323337760130488705144092126312079405502006583313482723409708770841181310502092579676617467148333012355963002514041732984118334951913, mkT 1 4 0 0 1 669852132021328110399408877172331307474600323093291479701319965915569601062880437532344126065937301849728496487511899038145116452816, mkT 1 4 0 0 2 (-2089717562341012843144700727228814962722601752528781582607504626806382705285481682199898905313407872076525626964828838690001743233780 : ℤ),
     mkT 1 4 0 1 0 (-1500797460523761711925211450413308289608449658469729467213654327708749445987746288767419827657506429507151658404732913187416283324653 : ℤ), mkT 1 4 0 1 1 6921527066435630692202924481668328759430311796170284433135739280548372607399209764233241911268494973828674712544493820030159456774360, mkT 1 4 0 2 0 (-111287260181272339068186302523995970726374208181419490267019973713047173529340224083542100010151216768347831024565260554604926376314 : ℤ),
     mkT 1 4 1 0 0 (-1254411958664174156953726479353336988382183737063164289650104023819348535690592935090365592181296332176747571071603850363120931573584 : ℤ), mkT 1 5 0 0 0 (-272711600391853170813178871659790713737375490894121609834877078526369977298469880345999926944203364664068711699223830244110174959336 : ℤ), mkT 1 5 0 0 1 2666243320002256936230669514449151598089868368294359877681596570450414517405482377847403770441348676843143046466855513778649042892640,
     mkT 1 5 0 1 0 (-599945841879487904244648870617660285327363399700080066546854925046404032059313326813430010525349530343083288434939024329720752958114 : ℤ), mkT 1 6 0 0 0 (-349585089188610989719540654475013392717076253101830034863117162930897054471241629431165195484911770506451302039602003948570043668644 : ℤ), mkT 2 0 0 0 0 1686337007963055247133780496515676647026868224813316088705425873909711769128831707163637889355438119243165683250607746415366251994782,
     mkT 2 0 0 0 1 (-192471029220891108589569928211228647853862740360812864267017107257723251401403373827946962226894987722932551398803188943496030516054 : ℤ), mkT 2 0 0 0 2 17396920442581542107309339783134738498035286394979092896923119693236521007401790181183469764881659405769300165662579607081090615469976, mkT 2 0 0 0 3 3902132083268467062638861958013456276043418331764114540168214457507463326453692150561449347898679324814890862622567256632021605542152,
     mkT 2 0 0 1 0 (-2379674993155653716379772114508202258848370102499984062721762730379135379323704926629207887770016751059820596230583521469498348553714 : ℤ), mkT 2 0 0 1 1 13164751009344366241325808112766205449731968297034335969646256329557665839249776974911983633436406660801290432872983393154941700932370, mkT 2 0 0 1 2 37579972797085873326248459899570439383270215966825628101804991589080119349249554681385343260344770280091676377045680711221903537517480,
     mkT 2 0 0 1 3 (-1245361303170787360416658071706422215758537765456632300053685465161956380783093239540888089754897656855816232751883167010219661343240 : ℤ), mkT 2 0 0 2 0 655346270960718489073006292589076106051936762732442143092915901204848362236296145700618596940606690428234309472282828712678776584592, mkT 2 0 0 2 1 555760397554466438871128384243329911358304891935177119262159683158642133879892522854770052023821167873666727180811814136148589350172,
     mkT 2 0 0 2 2 4870795055016023114652487487897689135082252333377260839010613515544195688157344778092024982480694337110802378539724137486525464992760, mkT 2 0 1 0 0 1884771469741015791822954030438279405784077601425804421463928862963507370140468833631633320929351438563904813052052190745784411320, mkT 2 0 1 0 1 110698782504069987592591828596126419178536690262811760004772041347729456069608287959190052422657569498294776244611837067575081008288,
     mkT 2 0 1 1 0 11308628818446094750937724182629676434704465608554826528783573177781044220842813001789799925576108631383428878312313144474706467920, mkT 2 0 1 1 1 221397565008139975185183657192252838357073380525623520009544082695458912139216575918380104845315138996589552489223674135150162016576, mkT 2 0 1 2 0 16962943227669142126406586273944514652056698412832239793175359766671566331264219502684699888364162947075143317468469716712059701880,
     mkT 2 0 1 2 1 (-332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864 : ℤ) ] : SPoly5) ++
  ([ mkT 2 1 0 0 0 (-2638547950324267157711574253507319756045364585259749770659909179474024142922765922833899776603650650978862612038080497294673761478624 : ℤ), mkT 2 1 0 0 1 (-4393279282485166432432731240582828458775078986908943184295024409052546299875476724976504306807910797747187361755815501667889501939362 : ℤ), mkT 2 1 0 0 2 (-35278451331626027490716250332139746102534021783841682646427519279121640768580858342815264472792124758098409206010152815665552753358416 : ℤ),
     mkT 2 1 0 0 3 (-3237939388244047137083310986436697760972198190187243980139582209421086590036042422806309033362733907825122205154896234226571119492424 : ℤ), mkT 2 1 0 1 0 (-1885814962230129279953398923161680236248020772903807982291262764501627123195997909813301908665916240300668901546264318952000959931598 : ℤ), mkT 2 1 0 1 1 (-18097595412494881302681985188861246870481111397169081550098423392841099337670272471834998979313418874714290960009202841480940205508004 : ℤ),
     mkT 2 1 0 1 2 (-14578149272026252617186523014342040934724630208529203591591324251888223622818625465714023998864235058464683383330068051898361639846780 : ℤ), mkT 2 1 0 2 0 (-50025281752850466650157133446230071636032920971619735508352326113256176888558647890220389189246709360380728124153420172250012091720 : ℤ), mkT 2 1 0 2 1 (-1217982286877748423809141737873215005512071215423213944672341219325346825873013213650215868148079173326848050680169141125940450847968 : ℤ),
     mkT 2 1 1 0 0 18374486607733227390187648152407198385585367715311619561610238175434833016356478022967076116696820807151545133840266195560733539432, mkT 2 1 1 0 1 221397565008139975185183657192252838357073380525623520009544082695458912139216575918380104845315138996589552489223674135150162016576, mkT 2 1 1 1 0 45911675301801028554058593088812963690761987397126388406207913129503668905054203153959393448134803541034495593786783780223651136576,
     mkT 2 1 1 1 1 (-664192695024419925555550971576758515071220141576870560028632248086376736417649727755140314535945416989768657467671022405450486049728 : ℤ), mkT 2 1 1 2 0 (-167401859553648995162611922446547559326100684326525822927713004834051973212257155647104266287762494310866246446174989367021077649576 : ℤ), mkT 2 2 0 0 0 (-1677330931080606845491541871075170579342431628468676239630109768140174009108070466349791297532914504037123524421934991846039177158436 : ℤ),
     mkT 2 2 0 0 1 3614350383585867215802043547851491935058629574552533585594326539159050050806176680252556617894951474027062763240778469818871265844484, mkT 2 2 0 0 2 18560837039648461976832591411129534830955691474307622437821603359457673118656524983334128970098742483259979579842143053107230608917256, mkT 2 2 0 0 3 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864,
     mkT 2 2 0 1 0 4566753400978872026394183013245862620040852612638630116741504895011260950210790890505300050752432514282503653442080363236097420620900, mkT 2 2 0 1 1 (-341263200696028669558453820609304070485109182346999295149531731015134014052579405590599530949384930552466950145290571485700496639172 : ℤ), mkT 2 2 0 1 2 5534247985938994724034197001078840304718169201166592260400800091608576784110879774489494245856145491043663948005939251085822926901936,
     mkT 2 2 0 2 0 (-749893160878968833515400721414660132053766336890383941931368530585830486718771387590914246704657351079169007594192485958075509961862 : ℤ), mkT 2 2 1 0 0 54614796480491129640525477723151255359152933793998255304493996675380555059554443744352443782864963248712607025865710377599960467272, mkT 2 2 1 0 1 (-332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864 : ℤ),
     mkT 2 2 1 1 0 (-234511108223311421634420287444693088869505378043922590432400912956517008503852353864595488309259434379205090806545632300502810000688 : ℤ), mkT 2 3 0 0 0 2850227837249563571051355238388875882800057374477870153667915751719445795659825929962861591481748461701476162857073180735514612934964, mkT 2 3 0 0 1 (-651120093121140425539418332015970584761572365879453612284389292864658161261698017278424962735604116470069398583895878713565543680242 : ℤ),
     mkT 2 3 0 0 2 (-1543733159672551441971998601458210172343441540976549984110842099948606394537729771727048579542129704404250803030513018819106628703568 : ℤ), mkT 2 3 0 1 0 (-736443511767484344145655125175371544550132164260510708312762967698767923224301585354353100872073441948823217360433406101399385793794 : ℤ), mkT 2 3 0 1 1 1719660850422734067209211568767139736073242616747492586585973257205996275659646735038494293186620277151185696200374440007958941326650,
     mkT 2 3 0 2 0 98377567634407193312289565230251517806568394203933317520794756769191433242547230492086689409488985145152640217040662737136542472270, mkT 2 3 1 0 0 (-74874054557965372822536079905996733150522379110735679287568163713778895446051390600951153220491135494428056972758028763906478418024 : ℤ), mkT 2 4 0 0 0 (-201181296781181295446928998141245781853083977100907336972255045802368453315074180675119677979471022638100871218411623701679448606682 : ℤ),
     mkT 2 4 0 0 1 1490657987773275710972667234927080929611539761762887531002794224262365594166199794222323459425392875901853825832172740194242238891334, mkT 2 4 0 1 0 (-5892132819298121408570723959985397834554537746551212346851119926285433111638110027323083926266553335282387186295869522338465692922 : ℤ), mkT 2 5 0 0 0 (-19504667026563519535090612180816412586045408461852895111067632212590959442747067267688728721150403290554838429253814308488477686004 : ℤ),
     mkT 3 0 0 0 0 (-27889192858329481789523879360863938491326056684913889792063910466355283196018105740739626542081295566718759722116074701726930551200 : ℤ), mkT 3 0 0 0 1 (-3428570113355529726907224189100275733332374177354245903081004584296827907090589078570203313446941473611548151402551374698923886621924 : ℤ), mkT 3 0 0 0 2 (-1826529911317154795277765171836085916445855389336394040078738682237536025148536751326635864973849896721863808036095311614988836636752 : ℤ),
     mkT 3 0 0 1 0 162253602052198007014327807829003378848095182019448523985035446769474154423679404778513591535941061138211669185184198813732163338024 ] : SPoly5) ++
  ([ mkT 3 0 0 1 1 (-7461962417590140194864819860722351400521526975523772741079457639423195907500954942538010297748351219158939903561160675856184333056048 : ℤ), mkT 3 0 0 1 2 1826529911317154795277765171836085916445855389336394040078738682237536025148536751326635864973849896721863808036095311614988836636752, mkT 3 0 0 2 0 (-19377728288306199410785889651499941897046170794663581886776676015968465704804287243845085308743272241167976062239830533960088621616 : ℤ),
     mkT 3 0 0 2 1 (-758538367249255002890113189109638312311784333971379019793110502519194486536728768092333292102953694360930240153380473354945978264476 : ℤ), mkT 3 1 0 0 0 115264770194068706181760907141838059766218304271375905497972526296566305704430246715977061130397441687171910933886804457075878486172, mkT 3 1 0 0 1 5947531242562209349167339596799746132669878277922821616990603807273603916937116894633157128923339897742811190907254603552766963029432,
     mkT 3 1 0 0 2 2407698519463522230138872271965749617133173013216155780103791899313115669513980263112383640192802136587911383320307456219758011930264, mkT 3 1 0 1 0 119274621020523557402911205652438350979742285403548427214395964704745019552608308769448147234039233218672907726418386992038148764200, mkT 3 1 0 1 1 2859699901963554774284401893517470426298982309166015688108790846481453734677438835661521271455537779792809296026569052806374249547696,
     mkT 3 1 0 1 2 (-581168608146367434861107100129663700687317623879761740025053217075579644365443511785747775218952239866047575284212144604769175293512 : ℤ), mkT 3 1 0 2 0 504791479714047737102832046670677685748884164038728700192347862003841883715318878230574504457010324694936234301484850108016137897340, mkT 3 2 0 0 0 204528431354846218469357374121806978103891679760064483720333087579022817869169022994076075420778343069756160000246147203925916586840,
     mkT 3 2 0 0 1 (-2381481023182505800777523423134107133836862662265936017535647093975656276548644882295410817086826940772766623640696696693706143671324 : ℤ), mkT 3 2 0 0 2 (-581168608146367434861107100129663700687317623879761740025053217075579644365443511785747775218952239866047575284212144604769175293512 : ℤ), mkT 3 2 0 1 0 106233035307989880972532877591765205795547563798140436706019257369821267065995512777400874497985027761785319290518190344396063897244,
     mkT 3 2 0 1 1 (-293812080685187290034367919995586472933355438443275491291309233430027273546162446375810462082454835718143129927059778690205035360412 : ℤ), mkT 3 2 0 2 0 42259074477805393135364129969197481778629372021132161572104861129706048192667599601005220017667611272021854627744407961819530896784, mkT 3 3 0 0 0 (-45957866042337873641840783184782059968283716533794498573929243498221959646527528054069506849408601023486979878114384772082610150300 : ℤ),
     mkT 3 3 0 0 1 (-137480106024173821482591984565363265500641438302639696373952129001119733297882933767542998389571483358496415864006532160136932736184 : ℤ), mkT 3 3 0 1 0 (-342301660243694575890240173293293740926617261232967484894425654458867747263931709631521225741900021050370927179432340261764371986460 : ℤ), mkT 3 4 0 0 0 (-245946142648247569219753618717999039410500210812732000852312459911011880731053635915244003159685888166722331333902492187192254371512 : ℤ),
     mkT 4 0 0 0 1 249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648, mkT 4 0 0 1 1 (-498144521268314944166663228682568886303415106182652920021474186064782552313237295816355235901959062742326493100753266804087864537296 : ℤ), mkT 4 0 0 2 1 249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648,
     mkT 4 1 0 0 1 (-498144521268314944166663228682568886303415106182652920021474186064782552313237295816355235901959062742326493100753266804087864537296 : ℤ), mkT 4 1 0 1 1 498144521268314944166663228682568886303415106182652920021474186064782552313237295816355235901959062742326493100753266804087864537296, mkT 4 2 0 0 1 249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648 ] : SPoly5)
private def spQalt2_1 : SPoly5 :=
  ([ mkT 0 0 0 0 0 1177435120688941228202707356837649414850236464718478252540337569772254450426616566378093049996472668837795296465719535782673249274648, mkT 0 0 0 0 1 (-3182422276039161596667992307507385086254894721910865381703677816024845932970740228155754415260579007288357351036107587563891773873264 : ℤ), mkT 0 0 0 0 2 1788648695127005466385858847606354021707007545094443873622268129824047955430717908543702488046919305658264943119182178183303750205902,
     mkT 0 0 0 0 3 (-1848668802958751369338835875705266467900449412339888405910244101416031292762738676698273116916932033552087200571924745701936557248986 : ℤ), mkT 0 0 0 0 4 4536970745594488500914816312579555376800010321066033310026526783764473191344987177536685552254407740017648948032418992250578436930112, mkT 0 0 0 1 0 (-4334873649279012440746013624809861542596513523439778294782842300953356759238836748667988999838350422345494132844673922141845683389226 : ℤ),
     mkT 0 0 0 1 1 14649923013479775891178820144520005354294377547457364641482306311987504432959334721964179876768485855528252502648303638426035127109370, mkT 0 0 0 1 2 1991978623883539914667108325064225464287642843186866812880194612175280975101582504453979911000008820587530924042947126756521774927058, mkT 0 0 0 1 3 (-18251956582593048300939511598321122990866471982464191670873260060986533835440843026493374950601986604152060316111625606375907969844490 : ℤ),
     mkT 0 0 0 1 4 86353662510349837650995564048358326322039910471268526750857047039741066914014744395219353796406721042298503139757549260850872794336, mkT 0 0 1 0 0 (-1643442004559399605840853837516308510148924593075271478475671849596445238694879089380029729375692815594863765645641131526510583423154 : ℤ), mkT 0 0 1 0 1 1765979637881043245082896706695145039878996628867185896832785301353303093984092947558778775027423848798712414409979351154468131521538,
     mkT 0 0 1 0 2 (-2763162421782428114928300803666687641509402000145736533946356129894127906572537177215086653175867972090811760404920276246840405023488 : ℤ), mkT 0 0 1 0 3 (-332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864 : ℤ), mkT 0 0 1 1 0 1290179550548883801554964943363928692655374553033755006413820141959270895454907160415933476745821544955536251623139547902687832133750,
     mkT 0 0 1 1 1 (-7561793660698840580069624980436964705343784280582280505275556470005276976018572983088746606677110581531010766687010310731146802075010 : ℤ), mkT 0 0 1 1 2 (-4825472948015234733475775149572078276458606170707089586114761888605271854919413953638431883720276756977100074230034569476474057770752 : ℤ), mkT 0 1 0 0 0 (-2486489350007941188046898893073867737512369629525401121378615750926367492226749188755955000049731328145505723173327036910762140680481 : ℤ),
     mkT 0 1 0 0 1 8760557520635641555045427658881196117746710040214603929683911271180248933772734396241830030123613306086748027032775102327328857987170, mkT 0 1 0 0 2 5181716715705506808947450794843416116942185416298164836604956048841029818407726704088931814513775508172505468788433609573182139664314, mkT 0 1 0 0 3 (-3431964206454848967961907260964820682690782386454181358258902245098526582519380392931661581959098097267239047101541644993985412283134 : ℤ),
     mkT 0 1 0 0 4 75183780080736839242848330101014178668573053640980757352690179954447450780509477508566692547892621138784060298951995557861940690016, mkT 0 1 0 1 0 (-1884282882898445219343896566134293059143077477392671387631346262061301978225244987511581336785718565960621349850913724915660119380798 : ℤ), mkT 0 1 0 1 1 (-12202595438589292280878665409351124185237841474446572209841694073541215738429075185534256996228858259084570451586182017761643829962066 : ℤ),
     mkT 0 1 0 1 2 31806588546253591654522485957614052848929019920885255654077421300074489889441758029356378921361602344915004647671708031227565044817408, mkT 0 1 0 1 3 (-1588970113126406092502768418938843432606475735218116528199803803625483761481790189148761778626279821598042814846759623510781658670928 : ℤ), mkT 0 1 1 0 0 1849123061285754111760381269861731125934089072613123051989002285825665526360893389533910400794906438061982939213830346374059655323440,
     mkT 0 1 1 0 1 2250203655955836868001860679331440027083578853980964417824862454527988336555544327065929365751892518504923849313229058050367862796268, mkT 0 1 1 0 2 7760605838317986113454350286150998506545141162020209780698063674629893772971495641900455597919453462983107100528321870704148584317736, mkT 0 1 1 1 0 4105092958808841619159554078483129183061966919497146978560054980142131049652162348664436187914769813641344746771260309738724700271952,
     mkT 0 1 1 1 1 15351549513155218439468737132787412872822888487558816246147493795450437786195555783108646475606981443128700444132610391059888049294702, mkT 0 1 1 1 2 51608422829234145216405875277572436247808754153941228918749291100390530722523542456659561352859623462688073296215915035002839033432, mkT 0 2 0 0 0 (-3492907409290653380043791916609723247319633218926517241804464399572984092872447596748294979975383768432477161795117438439655921126172 : ℤ),
     mkT 0 2 0 0 1 (-5285529556098228221372203519842141537260949246744403335036032120211529478534116364266339892082986285718623514873140023209509157511584 : ℤ), mkT 0 2 0 0 2 (-1835082515073891554573151886853249296757876089929700704774697765354923151782724080168750849746198462369168452342368588041505022841520 : ℤ), mkT 0 2 0 0 3 501681743721826672102239890671857705825786152387093680364244608041794474069230382188005985251579137795511311171793408998029267479632,
     mkT 0 2 0 1 0 6694611451719621371504374968633263523508724306689663601727529483754391542395284407697352603478816934718141548935479234377014345811024, mkT 0 2 0 1 1 (-22031712790488005561705751163421358868030831715484621796731330462296928886643636596975129008544514470855086678552614163992968145933868 : ℤ), mkT 0 2 0 1 2 (-7516154023692740081965984450471517018860402651625817782264084907158448687054246830368776454593158535402254239893562351176905834711820 : ℤ),
     mkT 0 2 1 0 0 2535730671045767436082124780133222407235333668269203700786980287666490475246957565909037545042572484697473463429494358902438136991386 ] : SPoly5) ++
  ([ mkT 0 2 1 0 1 (-3308663971014907913278588788386897350123250719086919860027117263680035577941610521042880125733966291445216242768717390830642507682626 : ℤ), mkT 0 2 1 0 2 (-4312677911700395998245404735996484801176849572653505968089153930488149875987526497653332340971112818986136691447020990673899289457352 : ℤ), mkT 0 2 1 1 0 (-4478183774490050894853486401878943357559600988052798238476254215779290717741895566380470061728305252569690921827467355878695084394158 : ℤ),
     mkT 0 2 1 1 1 (-356314263782587164887520404617511219291192528756464223763399696033832773945159676102918577851065423338955577903947289398488479985328 : ℤ), mkT 0 3 0 0 0 5287122817229959521970516043711804040086126084866228885306012499872692745661599535219488120554879572505031995745968973870199103011229, mkT 0 3 0 0 1 (-7509518821040664340750570384386218262647754841293199466720686365644287509180325680571625976221177799493683274262240747381483870607342 : ℤ),
     mkT 0 3 0 0 2 (-5283479920861448310599410623671386391327019012745983212509516796275002095867639555724324467797126093617445877271259626687058597689384 : ℤ), mkT 0 3 0 1 0 1692156284048100459020615126903117468427492699669388822001397486000791808566255237341205611936526095688689012571212702747800615462255, mkT 0 3 0 1 1 12503795897164462325850428666737291186809503236624623592968790599532666373179873554930377103578807168517382985193787613093177280826194,
     mkT 0 3 1 0 0 (-3235256752700098374647450507301145774437508655766537822653743968653856546807919693683247959192351031690423514917619128447605891840120 : ℤ), mkT 0 3 1 0 1 (-707519322821972199806168597639687716839324763761230454630530492201255852598026753581828015045350075858420020954491018374193486635180 : ℤ), mkT 0 3 1 1 0 516260561528903877915910862009351797799902556968590391080507591409401044099049277024260167768692787165126214140271460786214354690304,
     mkT 0 4 0 0 0 1697352801001902060173512461560923855663354185091917315012677296282445706024031987112393340453912848912175488947447885396087386534948, mkT 0 4 0 0 1 7216913132542412603745338552854548768416888769733864253776485030700413986912447876751890253441129786413916113138713255827555944005020, mkT 0 4 0 1 0 (-3255601924964549392755748820118022931429049950286596371421896535687605951136594198517794146046752610934885406993180156591155871060554 : ℤ),
     mkT 0 4 1 0 0 493845024927976432645798294822500751417010507959482548353433244758145783894947827620329742730564924525830877919935554697618682948448, mkT 0 5 0 0 0 (-2182513979622208242256045052426786325767713886224706089675947215428041317013051303205724530980149993677019896190691919698541677014172 : ℤ), mkT 1 0 0 0 0 307980232708311114099947985005837228859532032265877312498032032964566535510301249029568053359649382198014413992750539428755582188746,
     mkT 1 0 0 0 1 (-879388087390220319527785608818148066010014610301800953238315276172383002157514498277340617275277328168658771105238706542307059152064 : ℤ), mkT 1 0 0 0 2 4156398780303912626617381385671290120628877394892243915115706628035531676639082644268197640628894331844925576673796493509091120836886, mkT 1 0 0 0 3 (-9598365858928322846506454237008757812314183952654961631278448257626139599388692675403401854761431346867185770346675672195848381505056 : ℤ),
     mkT 1 0 0 1 0 (-771014001324237710533593829033509995588768405257495485168715884039084908990812739621170124832953666170784623464473432641204165543362 : ℤ), mkT 1 0 0 1 1 (-6239134391776545738297191655017966356498195976011714435169135929055657908867363169632514554161867437880642354601416263390114680724466 : ℤ), mkT 1 0 0 1 2 14905468495307301456759623621031129378771561270278404249823946121057497567041616057620815032006584896872287970887796838690839155626536,
     mkT 1 0 0 1 3 (-1402970807130617783208515595675187059430901728925405290259494471662364757637995708123589063203082237887692250936047502343281176520208 : ℤ), mkT 1 0 1 0 0 253041637974412186335609581103026265201709402406687059536335615451402696339285870695026378053954954034935940950057851656076239122510, mkT 1 0 1 0 1 2875115358225750014553578592274430236263934760571888425687477454902719922164691609614064978720307231351853976913674194012936903816344,
     mkT 1 0 1 0 2 664192695024419925555550971576758515071220141576870560028632248086376736417649727755140314535945416989768657467671022405450486049728, mkT 1 0 1 1 0 (-241571657654688652019992276859036183353448649088968253193293212320129317746181068342909055982451411787340489850250846353443291143398 : ℤ), mkT 1 0 1 1 1 5310895770224246383307991741026154578831747444673631849420402726595435215808565581663058218622390370595653077061470998891277027141672,
     mkT 1 1 0 0 0 (-990975027767044680081522170018121631847265410084368252229773718225823470428293806307089511304117190081345573760225325313874866382783 : ℤ), mkT 1 1 0 0 1 (-5139955997810760989155268457685203193954511100067299954011538514752491505335173311745867491050056538432737471359914338435077796537086 : ℤ), mkT 1 1 0 0 2 2680842105427203431085576779512280143904128577550604548849535177804206567635932985276872202729799757390254928659440266110540300683760,
     mkT 1 1 0 0 3 4764182141289259232230347357644404958790457957914659144343307339584410718345120980041575500845265542903175030374274588879373020425968, mkT 1 1 0 1 0 (-641756890210905678134994353612674014540018457830428312456764253848395884644472144829630527857162981599799428708365532682598918470206 : ℤ), mkT 1 1 1 0 0 (-31132605827759399408380422408048581761471629107894013713014152387643676009190379323195310002474482104597146911874304521453179010168 : ℤ),
     mkT 1 1 1 0 1 (-7935209575502072897534748880579752809075554077746909946144596519639766048678750416016984048935380485849658206036704638501755702360600 : ℤ), mkT 1 1 1 0 2 (-332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864 : ℤ), mkT 1 1 1 1 0 (-1707656962617405173404657656368741124391765669705086208681795636545930450450114666684941491815766564966549617160828949960211587483598 : ℤ),
     mkT 1 2 0 0 0 556654941541868478210379832494322228500931118862197314448686590596265721891496026794332488776391366056947022145985972510440836042830 ] : SPoly5) ++
  ([ mkT 1 2 0 0 1 4730220404902759310470489881781376343218109526295523862583487518648585135179850570717921618467650807072210277310971330270176870985542, mkT 1 2 0 0 2 (-1990028044281358150408147048932022325712247768867069921655848760759852415076661901452862561329752616801719748732649722225668472104482 : ℤ), mkT 1 2 0 0 3 (-23992692519427719644580042642415450948289159338016215292994429761775647635041782840070725495391121881434668002816425841110514989568 : ℤ),
     mkT 1 2 0 1 0 (-523662619112919205006391539591773778585157241728796805237928244999315598413623829168503999223737156095366352044267597516491885094572 : ℤ), mkT 1 2 0 1 1 5077261317183278957211119484083758733746540279817976206204966159835101917320935855452314794049345285522323052053913474849707794695198, mkT 1 2 0 1 2 211681611851245495708030960231392350267940766555198924969198066846104558747262506821983447044213915723640230270239416330370753648994,
     mkT 1 2 1 0 0 (-1552643623600752554136168889818309175435518910342915477806023943441962851444572037697225462835086046007357313213162673005848413139062 : ℤ), mkT 1 2 1 0 1 4375328712441160882700525541817496508952729727954054241794565450489430136102626839370882466442600582591645580446649840705409908707360, mkT 1 2 1 1 0 1922212895994411275762061553020997286509796749267644711831990165412464946386520682141583728728552129285190677405269454648517181760404,
     mkT 1 3 0 0 0 (-583099510089623111160643850264844776941884446185915393889241080852240347421460581778924825758465911886158398793497837992032326475845 : ℤ), mkT 1 3 0 0 1 4093862443402849275668773229799461550929022990229458752141791874089156487309964543302033768851512937339329492690974202728043441720096, mkT 1 3 0 0 2 92281807135948127909654640678738954504856939597003099944665823234734575149309136019251179432394048705521829444746357558533642670444,
     mkT 1 3 0 1 0 1218519077470216245779631756273887084383762302180795211219590694114092310789244154069657856311710170230744784188147216225992056285671, mkT 1 3 0 1 1 (-3997034097001303794804825308521803111138908080697307218235234274223242091061392487479554479106602383195525346422342737758805250571348 : ℤ), mkT 1 3 1 0 0 1330734591454099767208939731123331491995281137044122431982702480378203831114476546325394394783605574077018519174979125871225353026720,
     mkT 1 4 0 0 0 638001259437086360126141375545095402479436328874040067142614589391254114094178429428394029502203669342659545116928167071232296784720, mkT 1 4 0 0 1 (-2656541738001799687616956177002621084746904664872806500418435218848019641185208280736306264011200135654299609830780061048757726355800 : ℤ), mkT 1 4 0 1 0 111287260181272339068186302523995970726374208181419490267019973713047173529340224083542100010151216768347831024565260554604926376314,
     mkT 1 5 0 0 0 71438104169401838805696827237711548949250376268168952029681586125977446353778682833719765424338684369882991298058484295478477842332, mkT 2 0 0 0 0 (-164607153215632733986015122490503325176057140666300815168283748893007986256447972836008332294819987037690303516704436591979460380478 : ℤ), mkT 2 0 0 0 1 (-2210579692940623609269224587549547437302041665259858591615941267730615519713171621179406879530899958560116276184513564005891685908086 : ℤ),
     mkT 2 0 0 0 2 5121622233047655767250726835051264950113289227457411793327715082896622345663346721359361067762162579301415976729596185539075689151096, mkT 2 0 0 0 3 249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648, mkT 2 0 0 1 0 (-26851965602891218143445263780164213820753162258957704499420132211074557580137722092458207769105489237208117449588526422245165774592 : ℤ),
     mkT 2 0 0 1 1 701228213161188102987993673374493873104062309011791757924831854828905475432424324361550726319181234508385656864576790444718632269828, mkT 2 0 0 1 2 (-4870795055016023114652487487897689135082252333377260839010613515544195688157344778092024982480694337110802378539724137486525464992760 : ℤ), mkT 2 0 1 0 0 (-5654314409223047375468862091314838217352232804277413264391786588890522110421406500894899962788054315691714439156156572237353233960 : ℤ),
     mkT 2 0 1 0 1 (-332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864 : ℤ), mkT 2 0 1 1 0 (-16962943227669142126406586273944514652056698412832239793175359766671566331264219502684699888364162947075143317468469716712059701880 : ℤ), mkT 2 0 1 1 1 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864,
     mkT 2 1 0 0 0 525657936162305835904392906892715792237760694388269073411848443879245432978283399069513543233045887890327248647585835769858415445622, mkT 2 1 0 0 1 2279159453037258107022710800083779143194643718477809226749294049711686970809804723843604282544448617425625291878697289763751515158500, mkT 2 1 0 0 2 (-5079480407761415167002267374618508343774977460288241338986340733037426010471288818449946341081829900173521373882989807576003526703456 : ℤ),
     mkT 2 1 0 1 0 (-576377287505796603817446852835280527336679913332382725210779184265382056164522011295985033396084407617087969798625702865034375576020 : ℤ), mkT 2 1 1 0 0 (-84749351925348218148522647630384302147405517093136089588936888307516093644542368866976115655691472030914767758376643852518617317888 : ℤ), mkT 2 1 1 0 1 332096347512209962777775485788379257535610070788435280014316124043188368208824863877570157267972708494884328733835511202725243024864,
     mkT 2 1 1 1 0 167401859553648995162611922446547559326100684326525822927713004834051973212257155647104266287762494310866246446174989367021077649576, mkT 2 2 0 0 0 (-567517704148214333645800656401620135548189355721945662486269153566084858969068596940095178243631626485481390034993575778758396232718 : ℤ), mkT 2 2 0 0 1 1220494301212754326155150924047571316907924672927091392909313835123722520280917332053770878466706104758935564375960268444102598475808,
     mkT 2 2 0 0 2 (-204869189937256330961096589716436156532958426903515969420487725977587329362356457850088273714008980116296819442815600740749259473472 : ℤ) ] : SPoly5) ++
  ([ mkT 2 2 0 1 0 472925659196476242943511925249195273558292408222959523363628710961052686499435648729560595948506042467559844484589461600914019911738, mkT 2 2 1 0 0 90403666334571265523991509721699140364757749897413502853328674896406615754963775367871015618479526346606482197532800424755970551848, mkT 2 3 0 0 0 356492321029261302563871613837432262010595440515387778644793315333028266627362649942343327813465592722049984423023798194364024439946,
     mkT 2 3 0 0 1 (-1449617444203321193914599647513860471360696222910847586491823746946650974512324611387498029317139291739612229613804407456566317760342 : ℤ), mkT 2 3 0 1 0 (-98377567634407193312289565230251517806568394203933317520794756769191433242547230492086689409488985145152640217040662737136542472270 : ℤ), mkT 2 4 0 0 0 (-150025399827720070836448741838024593524109638515410374402088856753180854380129479235753360508059867089205539518911621593484583272372 : ℤ),
     mkT 3 0 0 0 0 (-45486788143368770063251432333224492722954642223254033011545919588080981492389493102702651142062316051427063786837533116373229119608 : ℤ), mkT 3 0 0 0 1 (-295845251516449863376888533608465594166942104988874546246231568279127584554775644925290662093862387339841383755938119067960704626660 : ℤ), mkT 3 0 0 0 2 (-498144521268314944166663228682568886303415106182652920021474186064782552313237295816355235901959062742326493100753266804087864537296 : ℤ),
     mkT 3 0 0 1 0 19377728288306199410785889651499941897046170794663581886776676015968465704804287243845085308743272241167976062239830533960088621616, mkT 3 0 0 1 1 758538367249255002890113189109638312311784333971379019793110502519194486536728768092333292102953694360930240153380473354945978264476, mkT 3 1 0 0 0 (-9170534034192075616177819613686854139760488025241152338631989120646055558002302801578654211188956974377551384014103473171137488400 : ℤ),
     mkT 3 1 0 0 1 434629303223495347200762618417443159824310273347478628566945513486609118359506218137432572692385607304661688159832781876362867108036, mkT 3 1 0 0 2 249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648, mkT 3 1 0 1 0 142364776722101343636958964487356242441737752770246834369470371135779420490395411289490296884286032275713956886107939648685605237236,
     mkT 3 2 0 0 0 85940363675818076071377002317896674041707764318498475726301560152838985770429506623602187393328873170423184783497656475135409259960, mkT 3 2 0 0 1 269965197427236240651785323800900733540710270747046067607317814995493346918684804885176471044409645712594311836161081318420432992984, mkT 3 2 0 1 0 (-42259074477805393135364129969197481778629372021132161572104861129706048192667599601005220017667611272021854627744407961819530896784 : ℤ),
     mkT 3 3 0 0 0 (-31283041498257230391947750370985327178992634070003290376123651444111948720037710719320882040077600144618569612646019885591042651952 : ℤ), mkT 4 0 0 0 1 249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648, mkT 4 0 0 1 1 (-249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648 : ℤ),
     mkT 4 1 0 0 1 (-249072260634157472083331614341284443151707553091326460010737093032391276156618647908177617950979531371163246550376633402043932268648 : ℤ) ] : SPoly5)
private def spQalt2_2 : SPoly5 :=
  ([ mkT 0 0 0 1 0 124784441639640102210608914522270310228401075273039762078736374728878155880838889845625093647857085312941374122618354702076679862672, mkT 0 0 0 1 1 (-3961271145370314400581287620419751376386333894730072938682300452274970263873759391541359844576990577301751058634975455701334464381248 : ℤ), mkT 0 0 0 1 2 6127205446288209374446412842470308177047116044100057871528594798715744836114184845156190019577736969411751401710230961693625246668680,
     mkT 0 0 0 1 3 9016372382848743776728968915793538536051994035151220935552482202835785671413964525476558201977877666007098893971666284993922958664000, mkT 0 0 1 0 0 (-124784441639640102210608914522270310228401075273039762078736374728878155880838889845625093647857085312941374122618354702076679862672 : ℤ), mkT 0 0 1 0 1 3961271145370314400581287620419751376386333894730072938682300452274970263873759391541359844576990577301751058634975455701334464381248,
     mkT 0 0 1 0 2 (-6127205446288209374446412842470308177047116044100057871528594798715744836114184845156190019577736969411751401710230961693625246668680 : ℤ), mkT 0 0 1 0 3 (-9016372382848743776728968915793538536051994035151220935552482202835785671413964525476558201977877666007098893971666284993922958664000 : ℤ), mkT 0 1 0 0 0 (-169586564271372440710717690663176475870092001275292156461049048130019993489125816651914234223539909385106493330420062478865512787856 : ℤ),
     mkT 0 1 0 0 1 (-1281319736494154597875462101805660610402046828892322838768952329279477089210975684558696087846331230322325025269947800474183451203856 : ℤ), mkT 0 1 0 0 2 1361107798107209172502541363959396305998616000326712622416416609728181892577702131108329551268370337620322558226898479582876528955360, mkT 0 1 0 0 3 1148137632755097992820800100696157411234232300564916329441945363748867517838479756243218106421311673585298212022566969739526661107776,
     mkT 0 1 0 0 4 (-186609830706660041680066998329897951820026794851237230056623342591588370494769422089438976075264281300047417799683312097526227696640 : ℤ), mkT 0 1 0 1 0 559815488597823481421263793151376355641303823448706612218471238955192590538713565706918097836273396207732368254094176888297693915776, mkT 0 1 0 1 1 597331120748100333347914079872346720047415280775079533610835512556515923004704347064386446516442238640678303053880536579119245508192,
     mkT 0 1 0 1 2 (-12679424602842972704057688159459344791414486415335408044352760763253739776315210297542096519786882484921994769423583444828138050846912 : ℤ), mkT 0 1 1 0 0 (-158862449551915688879993422186975474713513457543402448362582332356533050149424463280790005589833511657795030243180264084854572320768 : ℤ), mkT 0 1 1 0 1 (-3573373383743997412371129226203056010782521070796577024334926669346078154397990233629505597899347868333221004285904307560795615812544 : ℤ),
     mkT 0 1 1 0 2 7423955510264692859523622616927544749379180728347077624219277719568432817266207165324461441086194362147848013862890143410746087728568, mkT 0 1 1 0 3 328838472869393327320918355723414664099962276637779752758459223825243528040694651376931802270692905008607127643530120843864678877696, mkT 0 2 0 1 0 (-156122065080281988950922805161625585263204041526371343360520965892005871974502769083021356990999793907834742011855835000964710029016 : ℤ),
     mkT 0 2 0 1 1 3329174864465455252897120542990290829004412917554485364430722368990271763947402712424958112113637116251248181711667607671494548072320, mkT 0 2 1 0 0 835675808613050805001939538764958016178041419558544362000354078879970595208238302645739865986998618322657036226740318334490390796576, mkT 0 2 1 0 1 1076514068002579477562920476100538729128644337239430769459058418615183019824969324166248433318910223274772892154305602343557046691616,
     mkT 0 2 1 0 2 1042673239097571160573651925794994605695592671172367853783284665818713662105961271478500177133586750397628535029369142963389696498176, mkT 0 3 0 1 0 (-64968828230616657015034803024365637166109027210300338336567195990923662540248463699678334473790261847734922737148541441437787903904 : ℤ), mkT 0 3 1 0 0 (-887034979902462054869231024400527315912208399865201392885753621735391022366019472297600654336686508800084290168439686338732657805136 : ℤ),
     mkT 0 3 1 0 1 10263020360461766578168445037468623295585128980952029239886200214256115274845668884049520644372672978756094033930564880054148329344, mkT 0 4 1 0 0 (-74647804313287239240919929396488143837753265341964383873289856583389998198223463647617648679180623118495996659593949865072529298304 : ℤ), mkT 1 0 0 0 0 169586564271372440710717690663176475870092001275292156461049048130019993489125816651914234223539909385106493330420062478865512787856,
     mkT 1 0 0 0 1 1281319736494154597875462101805660610402046828892322838768952329279477089210975684558696087846331230322325025269947800474183451203856, mkT 1 0 0 0 2 (-1361107798107209172502541363959396305998616000326712622416416609728181892577702131108329551268370337620322558226898479582876528955360 : ℤ), mkT 1 0 0 0 3 (-1148137632755097992820800100696157411234232300564916329441945363748867517838479756243218106421311673585298212022566969739526661107776 : ℤ),
     mkT 1 0 0 0 4 186609830706660041680066998329897951820026794851237230056623342591588370494769422089438976075264281300047417799683312097526227696640, mkT 1 0 0 1 0 158862449551915688879993422186975474713513457543402448362582332356533050149424463280790005589833511657795030243180264084854572320768, mkT 1 0 0 1 1 3573373383743997412371129226203056010782521070796577024334926669346078154397990233629505597899347868333221004285904307560795615812544,
     mkT 1 0 0 1 2 (-7423955510264692859523622616927544749379180728347077624219277719568432817266207165324461441086194362147848013862890143410746087728568 : ℤ), mkT 1 0 0 1 3 (-328838472869393327320918355723414664099962276637779752758459223825243528040694651376931802270692905008607127643530120843864678877696 : ℤ), mkT 1 0 1 0 0 (-559815488597823481421263793151376355641303823448706612218471238955192590538713565706918097836273396207732368254094176888297693915776 : ℤ),
     mkT 1 0 1 0 1 (-597331120748100333347914079872346720047415280775079533610835512556515923004704347064386446516442238640678303053880536579119245508192 : ℤ) ] : SPoly5) ++
  ([ mkT 1 0 1 0 2 12679424602842972704057688159459344791414486415335408044352760763253739776315210297542096519786882484921994769423583444828138050846912, mkT 1 1 0 1 0 (-1687710812592245996006866297979742908530888043567243089433358882068387270448684619250131124890810643397045294284322189820597384821600 : ℤ), mkT 1 1 0 1 1 (-1725448636328466401837618327258808063067411297069891771829609310523820935193003945058461170153369010017400558129261948109809396046552 : ℤ),
     mkT 1 1 0 1 2 4213838196201495718279403109264366752894450617314842045771501151909949990360697226189044529012129134246620043056653858297160985518656, mkT 1 1 1 0 0 1687710812592245996006866297979742908530888043567243089433358882068387270448684619250131124890810643397045294284322189820597384821600, mkT 1 1 1 0 1 1725448636328466401837618327258808063067411297069891771829609310523820935193003945058461170153369010017400558129261948109809396046552,
     mkT 1 1 1 0 2 (-4213838196201495718279403109264366752894450617314842045771501151909949990360697226189044529012129134246620043056653858297160985518656 : ℤ), mkT 1 2 0 1 0 1126575749537003550291288374496969083730593529124607409122117772708962030155908938412228325497589066435499994070596733375685107344360, mkT 1 2 0 1 1 (-370705863355793846684533821987511642975331470095796191488411388031726692716473126900127963394578660097416125894277611528893886512096 : ℤ),
     mkT 1 2 1 0 0 (-1225568624466670858999759101494513421960264491161886298738758530358844266699069799456300732337064178200018960782810700160901104898800 : ℤ), mkT 1 2 1 0 1 (-1669201211619643134867820492646437834455396283554790687782084685353440426675990410282870662638943542061222355000954284599851919272344 : ℤ), mkT 1 3 0 1 0 84790293471445591670999087637330263410570825281081516393919979971845465546163980254127314293448546109217395066335436613032324858144,
     mkT 1 3 1 0 0 622572268201637320965412231542455714582469879545029600975224545982332562444389380954230126451307635441894641186935963768047418437344, mkT 2 0 0 1 0 (-835675808613050805001939538764958016178041419558544362000354078879970595208238302645739865986998618322657036226740318334490390796576 : ℤ), mkT 2 0 0 1 1 (-1076514068002579477562920476100538729128644337239430769459058418615183019824969324166248433318910223274772892154305602343557046691616 : ℤ),
     mkT 2 0 0 1 2 (-1042673239097571160573651925794994605695592671172367853783284665818713662105961271478500177133586750397628535029369142963389696498176 : ℤ), mkT 2 0 1 0 0 156122065080281988950922805161625585263204041526371343360520965892005871974502769083021356990999793907834742011855835000964710029016, mkT 2 0 1 0 1 (-3329174864465455252897120542990290829004412917554485364430722368990271763947402712424958112113637116251248181711667607671494548072320 : ℤ),
     mkT 2 1 0 1 0 1225568624466670858999759101494513421960264491161886298738758530358844266699069799456300732337064178200018960782810700160901104898800, mkT 2 1 0 1 1 1669201211619643134867820492646437834455396283554790687782084685353440426675990410282870662638943542061222355000954284599851919272344, mkT 2 1 1 0 0 (-1126575749537003550291288374496969083730593529124607409122117772708962030155908938412228325497589066435499994070596733375685107344360 : ℤ),
     mkT 2 1 1 0 1 370705863355793846684533821987511642975331470095796191488411388031726692716473126900127963394578660097416125894277611528893886512096, mkT 2 2 0 1 0 (-611218409685214082730111209447776531852611640711294009189376333046898428405973009860528067645825818244312200755032909671898095410832 : ℤ), mkT 2 2 1 0 0 611218409685214082730111209447776531852611640711294009189376333046898428405973009860528067645825818244312200755032909671898095410832,
     mkT 3 0 0 1 0 887034979902462054869231024400527315912208399865201392885753621735391022366019472297600654336686508800084290168439686338732657805136, mkT 3 0 0 1 1 (-10263020360461766578168445037468623295585128980952029239886200214256115274845668884049520644372672978756094033930564880054148329344 : ℤ), mkT 3 0 1 0 0 64968828230616657015034803024365637166109027210300338336567195990923662540248463699678334473790261847734922737148541441437787903904,
     mkT 3 1 0 1 0 (-622572268201637320965412231542455714582469879545029600975224545982332562444389380954230126451307635441894641186935963768047418437344 : ℤ), mkT 3 1 1 0 0 (-84790293471445591670999087637330263410570825281081516393919979971845465546163980254127314293448546109217395066335436613032324858144 : ℤ), mkT 4 0 0 1 0 74647804313287239240919929396488143837753265341964383873289856583389998198223463647617648679180623118495996659593949865072529298304 ] : SPoly5)
private def spQalt2_3 : SPoly5 :=
  ([ mkT 0 0 0 0 0 27533760972492415699740113113529341503077391875138868183650837113668850134277021027167457883218577038673476657789078467207618754068, mkT 0 0 0 0 1 116670275073546689116751786046953921979547240386208375017346269947416095490352505799235864572594513819155597503939791366911247154580, mkT 0 0 0 0 2 (-306561670503654466561866787012971622517707916993841122551139173116495415334599437341567863419871184394497902970737181843696816021556 : ℤ),
     mkT 0 0 0 0 3 1055726829134645388231477465620800945386655304259064760257022501557036986480536048235013234072377978589063387727536907069621728213632, mkT 0 0 0 0 4 (-46652457676665010420016749582474487955006698712809307514155835647897092623692355522359744018816070325011854449920828024381556924160 : ℤ), mkT 0 0 0 1 0 (-53964077416338421757703102476780467815350595783564642151412617869302851709613375094115992702116948082591335893574222296498705054496 : ℤ),
     mkT 0 0 0 1 1 (-17808846283842334653348984374700038065758884912310528560696476755992403968472042385982333216390493103241535516013059916083004054608 : ℤ), mkT 0 0 0 1 2 1268967682357906927446698928534363539283078618384832810353290611550963046284083753138726619522441902078915519048070199187870214618736, mkT 0 0 0 1 3 87541327666110047306802931740279321791277049012337430476946901458927692595738503475359778455537920003581708133730624842324061939328,
     mkT 0 0 1 0 0 (-75320259253435880735710689705735341307366154576640786956126572964887086203091467086522919196293186599242424802872456873142204267272 : ℤ), mkT 0 0 1 0 1 150936873111104121469052388161915670092931118841247621666755220145780912872220703143778396356029073060006988869619232486379773861372, mkT 0 0 1 0 2 (-156141374144712792090302338135233708419327285864225774429525401363502179167172729567688963974917566766510426583840817421976116507936 : ℤ),
     mkT 0 0 1 1 0 (-29772377342948450769299272966088747081451847202529354686289806025916305123805912025093272047003962490565258579332249559926029065920 : ℤ), mkT 0 0 1 1 1 394967191669105021373982397873839626113882361645316211251607718485160901095542619832530273411903101719718387832763878293125714262272, mkT 0 1 0 0 0 (-235215591349524643671050320953437282677474395115946273534389491313676427125053415194301362607958072950674066860751834737711440239560 : ℤ),
     mkT 0 1 0 0 1 355793943610506601679508163832645465920850460062687920993421474841255209905812195677364304270780751420109917846487597133329023389188, mkT 0 1 0 0 2 (-567988139475053088553151553058497137377841492385433187005453082322153607219806839244542074804697898550346610174609718103334742764852 : ℤ), mkT 0 1 0 0 3 2282639828406537150214372534235007290456043158832972842321012023307238743054173154487725455787360695935989586379196464155601271856,
     mkT 0 1 0 1 0 163056317600512709095418134934112815115190116683435066852030955185733988100322394863009471615273230516590283363350823910742429512972, mkT 0 1 0 1 1 (-959215790237597864048739585485918251264894078579451544956609462450315396066421852955117191256715780858440634580109781369888216229780 : ℤ), mkT 0 1 0 1 2 (-371911292839708825382869001733830785206581091889650992594521778009378532272792242559683194600725725379750718622514123524669747469280 : ℤ),
     mkT 0 1 1 0 0 20243113397809323367759725579334920319920956337429118736014271961649253520957933033257283071019521657258321590506619481697937400520, mkT 0 1 1 0 1 182049757298917964932396731220573071750571130083629705144233086656452877044550345044666434566748780376840204283135620038375702250412, mkT 0 1 1 0 2 (-41451793406207097267534250889115458154426041319922066702208657264733355341951401678296254142039995232229739948561744491113810519440 : ℤ),
     mkT 0 1 1 1 0 109520840330749462503936621245984225808170814685195002486313873354200615652697582738743714498239900212470088997228548453478488954448, mkT 0 2 0 0 0 (-156917208242900808069829664781429043165148109164058620316777539405705198243128702227161545669289403358467475574140448581786633424508 : ℤ), mkT 0 2 0 0 1 (-312555639186916423040853515251093658392478916150856552143994848135420594339835140485744641896390395262762779618572833111095123758128 : ℤ),
     mkT 0 2 0 0 2 (-189899528759294803357824033962342596865426050449390698205234255718304326955137324893355603679927752885063401229432083705905418081348 : ℤ), mkT 0 2 0 1 0 58966911286977563030513726245627123313089690587926880241016671098710660659653514226178961215087710281279793338529838274495147689936, mkT 0 2 0 1 1 295449443304590170640099145016283047208748221332856125769225677159685969460362629965888554173892101354732603018484157147334659509424,
     mkT 0 2 1 0 0 13822248675469093425968410805677034391517167102067752773554548196207397383974494212591706065794750506074285503328001813728393121868, mkT 0 2 1 0 1 49159227589798201224969363985874061071734072665212382106111950907282113592402325960327437940845692737294896439874044528915398488984, mkT 0 3 0 0 0 297888750996016422468274889924234663389931636410376600370126480732216190163747245739772587652477514014408966044621126061450452282616,
     mkT 0 3 0 0 1 146577919876036397201524482601825324167129269717034346733497058938240597541981908064818444279245192543252775826619276886742037857736, mkT 0 3 0 1 0 (-65689564400631634887682688542218742526638468820557493545600756759864313236450567277443450743706859332876335370329875797790400629808 : ℤ), mkT 0 3 1 0 0 (-210448295534474078937694837652513910264038239774107679928084101860707290580834953031712853482319194616493041800775053152790924234732 : ℤ),
     mkT 0 4 0 0 0 (-35717912058748658534757899684965136252194144080165989878389710082373531320752486500165566974261293074964473672283151440012869548448 : ℤ), mkT 1 0 0 0 0 (-7786334434572900041331763381652349532565828382061227273065837744166926846452360755123815874737265159173694508561851250391546855112 : ℤ), mkT 1 0 0 0 1 424369963634412036866267372386422160244605233753965170433174759996315495251835332644198860347293963100192177438384896582534178076904,
     mkT 1 0 0 0 2 (-544257542696883299011747345557629429942748963193436661783717402754854867483772207462061669051116711974838695435880213089615040987608 : ℤ) ] : SPoly5) ++
  ([ mkT 1 0 0 1 0 173327737866201051311631698216213379222939734920754429723427689437065449241419416077807425748510000222767040103407610447662626541420, mkT 1 0 0 1 1 (-226447301396541527966024637309035787175911346165566655929213906475785209396512277916879764346443604055002055027678231200371019968328 : ℤ), mkT 1 0 0 1 2 271521480314736983305420240591457380092143405890824448638739586009345481604016066431566774342007479105386020587434119813820800368000,
     mkT 1 0 1 0 0 103584401002980436094653557368807429861923381784770923967110126870839380202407824778192304104469357858683475856705843360640404818592, mkT 1 0 1 0 1 167676014908180233432550833642465973210334045113686773053989764010724219563550719647099026147900591233121893554729390813015607480720, mkT 1 0 1 1 0 (-209498101785942423643187009602970630743727866824494812864498589664591268218719474536053463057167067063675397340898100763477870270000 : ℤ),
     mkT 1 1 0 0 0 (-196482972645253947554870825387249026630228361479002534409793819986982145790826288386965223329107557612959947807201417518861511165544 : ℤ), mkT 1 1 0 0 1 (-220290211252351026182951314500714249252365354688104306567378686889395584570385420095607687269464423054242535036714550623513833801116 : ℤ), mkT 1 1 0 0 2 1774168289718872888364537260603301128116861344810751802432008808648462394672565004933997569300726828212894569536069080151145015132,
     mkT 1 1 0 1 0 (-464113913065198944817964668656176201349741487872683645122971285667099108861825257988150897520192602921834283327728995606329297090148 : ℤ), mkT 1 1 1 0 0 29331291386931834909078170016909761853059769346518883464040256404513994354815497772237886068283981398268975808436485268898977657656, mkT 1 1 1 0 1 48407505048451850255415146697390816679280227792007760276516282508850425565165192468769057507198140350298550255676774417695339366624,
     mkT 1 2 0 0 0 346546935966236734009040204441619617406784241021763742852030080153074627231202227086136284207219468579463225388468464419369356815316, mkT 1 2 0 0 1 (-37108319451903126153789909904545092007652894948650814932920370311087777222178241314817057181833643059398317180745680957348315042196 : ℤ), mkT 1 2 0 0 2 (-5282478497603660810266973215092758560389408057932637373337280920380011934952247772848380754823574438245243863171845334557994807408 : ℤ),
     mkT 1 2 0 1 0 53275497645053185594837090981335558193857491235280305152405313882434171896925081396172174703575300303768735911675125187657657683020, mkT 1 2 1 0 0 (-114483949184888415382819877654991755419646099971437213498897684838282943135825416852543203903463862850406422155062913262156632179704 : ℤ), mkT 1 3 0 0 0 (-27202973862119723151822334343863350743125556537481287184228935292671959251170154932575078205779461187681895957587059246576406122972 : ℤ),
     mkT 1 3 0 0 1 188311993364662639588737502261768243979728404123568258646264878993308303060200180713352642027947331760334922686812915570330724242036, mkT 1 4 0 0 0 1835601745408702604284916296634954356666063901851583209998930899591557332743199925761089721619195650454819589990015160616537605696, mkT 2 0 0 0 0 (-19879013758712505989393307951389727263873665544566818936118250520548465530330828167213358753415266382879472498118058462847176463396 : ℤ),
     mkT 2 0 0 0 1 (-398560186426917287082050643436565581046139800265761829819261841660670786918630679272682565169060405043610208565950674699243687854768 : ℤ), mkT 2 0 0 0 2 124536130317078736041665807170642221575853776545663230005368546516195638078309323954088808975489765685581623275188316701021966134324, mkT 2 0 0 1 0 (-331770807642219695440433242835076313501570958210883539544492019866569192669098977418782076559492330869212513043714632100326876484500 : ℤ),
     mkT 2 0 0 1 1 33080711870433359687194544251696127170424130487265310917518063869864122586385354152625047912369868167692887181877506246563308061152, mkT 2 1 0 0 0 204704099791893750677039593747851668891343765565213182872558147830858436962491730996164068914121394074036573155364930805692023907820, mkT 2 1 0 0 1 26930303130766065833367011703975634965935041954249099914020285000404788426703672061283895705585864683623921215051065896448673042248,
     mkT 2 1 0 1 0 (-51595019309755796939921067572487818929038515388160588891201800437824046738757009354877492738568392025801103882082621003273976813220 : ℤ), mkT 2 1 1 0 0 (-23294417664908839052183144723553610821353056180016735348640766773941580463368577150379793596982586278267637837162157491274238200736 : ℤ), mkT 2 2 0 0 0 (-101587429121474527367608026483917661000112554455847743724716834681345154807886018447971555982801590297864568823212307179569136293612 : ℤ),
     mkT 2 2 0 0 1 164067832446245949570149172737758017245549064232259173428651499636504051702935831750743687537845120183184699189969806113121878114852, mkT 2 3 0 0 0 43418417397310540736369391758120719364911257347880531511751033790759993812534140516497384019146135656932119141685738669765906193592, mkT 3 0 0 0 0 (-3971809031406910541955906947708363941899757918381700964819257455754425446277785444039899445120526633410491077114221242809422549756 : ℤ),
     mkT 3 0 0 0 1 (-138373478130087484490739785745158023973170862828514700005965051684661820087010359948987565528321961872868470305764796334468851260360 : ℤ), mkT 3 0 0 1 0 (-18661951078321809810229982349122035959438316335491095968322464145847499549555865911904412169795155779623999164898487466268132324576 : ℤ), mkT 3 1 0 0 0 (-20485214634127303377476203391265729837374163034193443963066480264144396353543116832825709405776979928584046812571394811853901490416 : ℤ),
     mkT 3 1 0 0 1 41512043439026245347221935723547407191951258848554410001789515505398546026103107984696269658496588561860541091729438900340655378108, mkT 3 2 0 0 0 2294502181760878255356145370793692945832579877314479012498663624489446665928999907201362152023994563068524487487518950770672007120 ] : SPoly5)
private def spQalt1_0 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-63216868077939895531670873634502910277048905050739916427260127324932414201904983032658114335025989409284255675647656449575995229392415 : ℤ), mkT 0 0 0 0 1 595451069285830790436489073909667495351828468615176175739092830793744523077566086856246367162259783600362629622057116589115977270146947, mkT 0 0 0 0 2 (-230750410222487067810320297192250183669854097543004733775261520063019049936480070682089234190176238037551889716683504989291047496292596 : ℤ),
     mkT 0 0 0 0 3 97278225195327804054479233015401346865286456705564449632612413576605094954087777866484215649096263054938158548266163593812187550739276, mkT 0 0 0 0 4 1651685984438900668688634286040748465893149927082780217408012223541539753506941685874289441551868371721618089580468243728467993584713884, mkT 0 0 0 0 5 92631763322594006094282141841728524821926581553636929997283503685275185015956264167784687650970586883400081489085725073483449294163544,
     mkT 0 0 0 1 0 303940344773568025499963979018011955806086569811535221549688492789583263259792911442521004764455693475785705998577362863217292353867597, mkT 0 0 0 1 1 (-1374776712268602999612773001887855729964038917999356930380045010944732819425142513472416870827574943421445284580969762677975560168535287 : ℤ), mkT 0 0 0 1 2 1423543663680148353618855344418348364047629010797409509496942850958399761301990788256429484901678707681060436582749855279073104175130511,
     mkT 0 0 0 1 3 7830431660631320663387189645403758063619934198402819921807206363656177698605155628205522057992437551680172763990729414253557614372357704, mkT 0 0 0 1 4 3534844954876566783147550341560667565267001063714443458415616189534543761840045543573760942721147762458389501173876410966977830096673764, mkT 0 0 0 2 0 41950023009192525114604944982370830618966711135417112291216587759843129557424366535985493000292096828101582337883583857942275695032378,
     mkT 0 0 0 2 1 (-302956826612332049428075784282110010917779022678896150617798682205018517478723724778936983909608435371468889256350827018932403250032292 : ℤ), mkT 0 0 0 2 2 2479003262877454379579709871842962159440309893359012352164548202405481496371020360440705272463979742985695543906730987626986490622056921, mkT 0 0 0 2 3 2835297146512520095242899268127626688459837926980093064505813880877785871378865294530913092243600643553435651968467812861250517662787836,
     mkT 0 0 0 2 4 (-97272228758602508049286766259796579719404501326163429800725137508376305717000570396528278255643685257247772166679332478487540861153856 : ℤ), mkT 0 0 1 0 0 64102780585555412363302831573759716963890551774640112937565173100448514094614927439429037533885352490716507440300559862358483631310716, mkT 0 0 1 0 1 (-66369974335340021995098047024058368687395263620257633418467210715023938593152227143178135926250227072959009247747478654096356835832932 : ℤ),
     mkT 0 0 1 0 2 95408748490893164611472315059381093530050532178574133613500283577092662936403181540951119297183091404677826809677782080038478193059696, mkT 0 0 1 0 3 10292418146954889566031349093525391646880731283737436666364833742808353890661807129753854183441176320377786832120636119275938810462616, mkT 0 0 1 1 0 143675175946845569157502707057794546861185356482631927881385452968712220711181125917363706689325520945212740976236129351698916725724340,
     mkT 0 0 1 1 1 120416719554249468936675611436379252754759081019757524554668316571470131114904642385410706549565278439460704034040059999258507629490064, mkT 0 0 1 1 2 476266154393830354197687923483382999674923152924326397792228178575420784883239692330658762346814421808214815676397221517728069027896784, mkT 0 0 1 1 3 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848,
     mkT 0 0 1 2 0 (-186877216984111063462025999577322943696819713420858530919158766171300528255761920749311381735812998403650957182621981066714146921865984 : ℤ), mkT 0 0 1 2 1 935164591949485120672946811611692828887118254485742218614017619091169929801462384546590655034258558067449223769017053181455611127596628, mkT 0 0 1 2 2 481331598684513745716669348847607295627267116377547921093165042554174404327963687341017347861908017885663059497845865098379155274423544,
     mkT 0 1 0 0 0 286080755402052538356489050308618853341825974586434743360585813590119605148592978176850647560179303455345838237974187240760820938120229, mkT 0 1 0 0 1 (-1406348989009963450682538449680362032642088078740553064444656289926853035768064289220422060088744146970786946731174699095849420260779909 : ℤ), mkT 0 1 0 0 2 205170874057188798679846655577263578992522334424183229403352868995901672931524411631417597023366800486606530933922438246552504662973136,
     mkT 0 1 0 0 3 (-1638838629367776696037730432655879090636820494499576953043657410261718117282105098825402513511093123689099514611033689183484138416486220 : ℤ), mkT 0 1 0 0 4 (-2488645619945810639743694167480643882531637197713990145782055461065273993900690345189230476256288956616387416658965045866664340789308020 : ℤ), mkT 0 1 0 1 0 (-11496475719243000171296561487013513614136522231573427218214249182785918012694559200186186253279729720181327294814834141592742573829182 : ℤ),
     mkT 0 1 0 1 1 (-781858013246981123294810069548654666363735628036025151225219607667931255728121143706388457619081472204056756619101782662146724135619900 : ℤ), mkT 0 1 0 1 2 (-7443868098035981327915873488165077937901110895988364120715594907154937565655449327588178935001697891789748783783223418384629561746019032 : ℤ), mkT 0 1 0 1 3 (-5878911323458009081969853284437859901832481224082128167332505023090668517483952271363007599291085226915939190864335108559301508683313376 : ℤ),
     mkT 0 1 0 1 4 (-157199924167219850967937571240413878586011408177147417530767991034901387265550089452401828319448165224250527967499778942704583534366776 : ℤ), mkT 0 1 0 2 0 (-295005856190348405125052895595139951117094728043167602348424034226298135806673995691392728036040088105085626610078786808114777428824994 : ℤ), mkT 0 1 0 2 1 (-1502647966369762046676283955548714644490639209745382590775708557690287767941679707156247684212753941390149451019691637604366855665792948 : ℤ),
     mkT 0 1 0 2 2 (-4556978312426404551375977683655143544978208477416180798282636849333022265124921552126308634122214798612074020761264349535954804984016457 : ℤ) ] : SPoly5) ++
  ([ mkT 0 1 0 2 3 356256260528623578285053977411576084214691735345842484583490083037108417923244506383074472117499741727777561072700086691411112071608568, mkT 0 1 1 0 0 125877527812620953341042126892520190908201618368424705003631466040963527357941507585150537315767034414259155895122352918299680520100388, mkT 0 1 1 0 1 (-300035908648966238607446873247385584190177900097397561012029118385742824587754567921008259482025582880586171013667443235305375348191372 : ℤ),
     mkT 0 1 1 0 2 (-6961449153724162140260734393403553253337620977063894655922440847593288947187886550957585116945613828821515550976648864979165199892168 : ℤ), mkT 0 1 1 0 3 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848, mkT 0 1 1 1 0 (-573093370828613840214245000264696013241544372671251526950433174631663013778047003129046258959499032766715865750695403428734488522762972 : ℤ),
     mkT 0 1 1 1 1 92558008889590799132731226077483655121159368189915208076110640882688813410092100580099696593203982772590251450422288280415587640113900, mkT 0 1 1 1 2 (-437082435589633056208169613343355066869312443775405411191668645136369715906756417563197304085528248444508178822818548950915506805761092 : ℤ), mkT 0 1 1 2 0 (-465101397449967859650197241084436313475022986700195777586504429149417840472154550020785404539630831170128311897854092761950096344137372 : ℤ),
     mkT 0 1 1 2 1 (-1853319034488788476853177240531498385194537073187596932367535004439767080314537603991291049785777065094504883823165952146049638245927112 : ℤ), mkT 0 1 1 2 2 820583157651303211767013143588232591460119177132091376287514482391698122153417822444897241601055667454779296781311429516602393891864, mkT 0 2 0 0 0 (-58531218891116146887491815208938600250732312678090126326660521722298199343998672756329385157499086073855034720842711368695655097965439 : ℤ),
     mkT 0 2 0 0 1 (-762027773639479547736452197242409932818270450605420786010967050878246443511826594721429432420430016449074123656883013724466510165299784 : ℤ), mkT 0 2 0 0 2 (-1287828062619448932076617596777407450029794737108248156007885254042662430429553288582629508327389830737695463651265871893684750484544134 : ℤ), mkT 0 2 0 0 3 2652296421539901250941791058144233444144029785149993481904544971522685965195252905731492957002193492057287624779918660145878042923411568,
     mkT 0 2 0 0 4 (-48113665668323079367319888885293141816446514365142986525487364959314611614896297860593543661328131866341670243053268528051925916651576 : ℤ), mkT 0 2 0 1 0 (-436325668333223263922722188473867912127963361447700265661312917449461007220767676269497967338524816230947258894923566608960257576476892 : ℤ), mkT 0 2 0 1 1 1559446524263761711110942080882770529033422673402905624605477175034777958074943686929447357383878016787751684391875216549212116502482468,
     mkT 0 2 0 1 2 1843807660939144912821670588581611479894399280161920569908964725841159499455075139284304022976299750370493390741163769783695021113685776, mkT 0 2 0 1 3 418615397788021436037606131016856755123863265771363665338341626951604308205580464355701317695050966818152294717279534837168936419703980, mkT 0 2 0 2 0 (-178172697027587211605208771358742006088538074035547904556669801941388554422031243956901850499207129736817374680029268054164361420026346 : ℤ),
     mkT 0 2 0 2 1 2676889916471215888438337322459706522230013125333561768448928248181573631726883316526205286942638676758521862831880383031021975546737434, mkT 0 2 0 2 2 926824505164379571751101654858536033227378693966174193309263288347425332860909155485006388376202296596405739405966930679633420522633017, mkT 0 2 1 0 0 (-335330452075565238545179756510411666803939620989934278640173789856310542604851016619835408811738267718746672567575342769004391406130104 : ℤ),
     mkT 0 2 1 0 1 (-81891096585456051173420819678947320600864650188709183947044063232064769600292948159487032890637826110980874700076157885636047458542884 : ℤ), mkT 0 2 1 0 2 (-745322086261733067309337862037260789279111178930001939983185021316538912031166858374595239256993496365867143784778126638110086427392488 : ℤ), mkT 0 2 1 1 0 (-581953468377253590589574987340304261111541322193530850364539132678425597049197296732401118401382353735003714036172026105828139253906612 : ℤ),
     mkT 0 2 1 1 1 (-1389156334183738048475496733283206777403916390153575651111746992753144113563052798360356300831751097014108627925976770478135358641578252 : ℤ), mkT 0 2 1 1 2 553147846008181663368673621359254134869470480812786495558201084766750084956751040778348976430555442038956805770584079249096336350868328, mkT 0 2 1 2 0 540851850644128705533050163345141953742825678648477096164393216176839372683046690316038953637994610847752940252743010014137459358986524,
     mkT 0 2 1 2 1 38420013749149126294892497230303133881631086659287074197290801295129812529889319891574742783582547238529794575494828019633717866775560, mkT 0 3 0 0 0 (-89641510002501825163535298175412702613789026084435261385186258691256646036205926790482255937396153417041814723024565133962209115332257 : ℤ), mkT 0 3 0 0 1 2102204376777121261878717837581732242701467589272807328208042981580078264838289365919894391713171434807348958671309233751184367680351713,
     mkT 0 3 0 0 2 399373080440052056189296808976499396554983114616673319396780679666561733326561620648675204505233551400443936858547063053268180684149878, mkT 0 3 0 0 3 (-448930570075175297079004338573118640909188954608080213337244222043230475143862676167567074815523748544543334273485669177474899184146928 : ℤ), mkT 0 3 0 0 4 (-2680011268471497839309017633136966008714611894376451188210302150295595255780736873297510423543851855345829174251883142623810373668864 : ℤ),
     mkT 0 3 0 1 0 (-352525399144892998972826406170236422972329990411186138790079014934515876432971137120813701413623767816541409562598041560523630759686895 : ℤ), mkT 0 3 0 1 1 2250038059249735254770911359951044157938537961342271007646581918377617062338901398085981937319976351956542903118484417369990078339248842, mkT 0 3 0 1 2 1203579260931958809264119693177100716968694083336172097416069508739880174683288661498218203984910932984958425976322689179564359202609144,
     mkT 0 3 0 2 0 (-136729438641369802964714750093237650742512285057147353117511142500394700668793724449863458081240216256873527819894586163666032046670377 : ℤ) ] : SPoly5) ++
  ([ mkT 0 3 0 2 1 (-1634567097905653057497343404910151018124182635390615476416223361502604303537182163231567894547430752341896186757111345093396772489783251 : ℤ), mkT 0 3 1 0 0 (-183498316324589725555767861784636685953506740106178224952363920244916128796772445827381368027625129571480223851319451077889191161043124 : ℤ), mkT 0 3 1 0 1 440917665575033029039240973928868078832055633621092423471604575624571326245140299194457968117253861999804341868119540784506924887763836,
     mkT 0 3 1 0 2 546516324747481011089202487015792244579242414971779696090687825889833253461454287540059257091606458595394868964251112030435418426058720, mkT 0 3 1 1 0 914341650010512729075832636707208400557507449381393397545631107283243854153695296350141266718811586052700364376538080700504708823766288, mkT 0 3 1 1 1 40782238676367104921500098602347420185079696183664715541829112000824127860287110830934519613704864134383655870718949682553829843958928,
     mkT 0 3 1 2 0 (-70254606313528824758422572737067356649969458277391346396452088690904084710140843544933501829890252632182634208831389936393060948322184 : ℤ), mkT 0 4 0 0 0 (-183064420055217008301208781960655729880147239921259733531779379684126327976864518609239943434060046633723885206439922738270930495714122 : ℤ), mkT 0 4 0 0 1 191744902855625070166116326314929339261984391636477951798838013044958655393608828311041715485949165214406117876844524815990331642065159,
     mkT 0 4 0 0 2 1069418779718973152920584419443080356158781405060469309458206201613971554135840080006740340502122002005966967599779599779960420762589932, mkT 0 4 0 0 3 (-10903402899236470594837629163058219945968097141515303328112683996272958344760563937263566295007663799428635024031102035410630644142720 : ℤ), mkT 0 4 0 1 0 (-319070979539187316476121187004621603007051342622049044544198938246715265119161948752162372104384043844938910668502713594503544142081010 : ℤ),
     mkT 0 4 0 1 1 (-2280544604391876628790369702702544237317507666191466679702552667866163655020477155930694642505659850332862018474485222350928504651443999 : ℤ), mkT 0 4 0 2 0 427887271763040851207055071870876434850789180552808601352496705671934669981072738138165133559862643041470673115020357099231837685088388, mkT 0 4 1 0 0 374708503493034420530748101861538928263845170511885414458790150671962819074895245034303968323810404884127856505120447801946632590696932,
     mkT 0 4 1 0 1 7379313994729282736724766021523194646382180285271954905935816708260206536059444029215460181659774064721713093371538990530854754803352, mkT 0 4 1 1 0 (-107582814006357944458708828398591097770649784002405897953630683190227511403105087925771290819700113993859996642081989155505484259445332 : ℤ), mkT 0 5 0 0 0 (-169823212528318935184901889693985167578318481517162941363697076902079008096932668229002175587977948881792941759914356320578357318936884 : ℤ),
     mkT 0 5 0 0 1 (-721023586269134124062332590883557111854921920178487605290350484613681964029573397145330981852206220202256635782153162335974746166484126 : ℤ), mkT 0 5 0 0 2 (-11164756646208057020081234678167537882254899719365994212878644020753727158035667808811016404499522463867636437217858804737236157500160 : ℤ), mkT 0 5 0 1 0 701658744334456148273358020969792876160632431611456134410241338641904440267622433960071515660668104970813471631839279588615925906678612,
     mkT 0 5 1 0 0 (-45860043491055822134145442032770483378490979558837728807449079712148189125828217611666766334099394498876623421648566735711214174934808 : ℤ), mkT 0 6 0 0 0 278196474153041272712319608364876257258209990665253235673997550734572990507313791240861226891779920960352093847895024770322326319220888, mkT 1 0 0 0 0 (-144061670976862518000045311624048394276621411226692980455773147195416354353996152932368008524458635567444564831679860065274894988760190 : ℤ),
     mkT 1 0 0 0 1 (-493754862584870544096948870570246815530622275158592035462809162533130614424750004422752572058754425457767389527379501164092370561109123 : ℤ), mkT 1 0 0 0 2 190270256120831850067511969623658459821820999258249423982210820311511467364566060451616647481512054869681879588319324268497111524628719, mkT 1 0 0 0 3 (-3320678643775011117591235080231039887408369520769962708441992877926032518900184663650655503757057763431797360293532307457862833301130140 : ℤ),
     mkT 1 0 0 0 4 (-308772544408646686980940472805761749406421938512123099990945012284250616719854213892615625503235289611333604963619083578278164313878480 : ℤ), mkT 1 0 0 1 0 242260398094534310093802526539519609654502443182166405151872052788410351808595702917940417712984056489429932803506744070764924629264990, mkT 1 0 0 1 1 672963183889438869029212638301747830822182223511133004817252584478696061043492961215975298477227165450509831247865754807679776065811013,
     mkT 1 0 0 1 2 (-8053185344540170427771717558456555355637218726548646791980812721940152023563546638003680083187727672328575385357393218326401363033245140 : ℤ), mkT 1 0 0 1 3 (-7043614651980375705103348390080673897934866348804203601702443702336026508502874174884800563474158253443305642891961620100579698722109588 : ℤ), mkT 1 0 0 2 0 (-78578726322243786425759961888700627642182260670224244094910905431017814375629700915115687929172041158768346223635398116604374991943102 : ℤ),
     mkT 1 0 0 2 1 (-687676635394120527971551337409753750699417004959743895731074394087187141727598699331399149559877020074505715485832372050193913362814190 : ℤ), mkT 1 0 0 2 2 (-2316685591077860840867542151211982391852790206665817121306293442889189564516560858454423605317704173726155008292032984836936628304231991 : ℤ), mkT 1 0 0 2 3 263972507395697984478772127390597803788381875800396431522729202662042158569566395925390302425753651535111552428175408290191113142566520,
     mkT 1 0 1 0 0 347621409960889123070763662877182906100467048406985418688599388578672625468911310261550072246744722796543310759837950360875665424912, mkT 1 0 1 0 1 (-103155516164731162727661210463224726867150565806002706866856192062353800756463492420655440890290535175028610904543939166047384294246140 : ℤ), mkT 1 0 1 0 2 (-20584836293909779132062698187050783293761462567474873332729667485616707781323614259507708366882352640755573664241272238551877620925232 : ℤ),
     mkT 1 0 1 1 0 (-34195214192409508591691384375258515133173662576356621623016064209256986847213581089261449912821059920415334599104922846783382105761536 : ℤ) ] : SPoly5) ++
  ([ mkT 1 0 1 1 1 (-543623586314143196707776748005726924435190655045501294346805069903209196619998803704683960878547162491949844670712689488153942696280336 : ℤ), mkT 1 0 1 1 2 (-61754508881729337396188094561152349881284387702424619998189002456850123343970842778523125100647057922266720992723816715655632862775696 : ℤ), mkT 1 0 1 2 0 48553419013504454525823425902457006888944478405468220213430289116252687161472049460507855515442893285873445441622706331358574880205008,
     mkT 1 0 1 2 1 (-612964894052348437975670079343363570803674121418334643275299448790586862197857120056776130404847624270901766294833552242685120360739860 : ℤ), mkT 1 1 0 0 0 178305938807377290809820952810509533349374329250798957428295499592375803481484827344059163217631767478757321271639686282407440674301155, mkT 1 1 0 0 1 1229837139789515650953763527110775258726122051180407518987478950604571931991633365215575062112198226955179625376338490914481019639326989,
     mkT 1 1 0 0 2 1437322555789804260819793283209271926567093724818246996880735038274036103242765666117099712287317340790919494156548923411803844847913210, mkT 1 1 0 0 3 6132311265888824835517586617316643468637010935213801373298083387088995055247521822888489938804887948175035955529076839259410357862083840, mkT 1 1 0 0 4 123509017763458674792376189122304699762568775404849239996378004913700246687941685557046250201294115844533441985447633431311265725551392,
     mkT 1 1 0 1 0 124087496183924169672760933623320884724567660974734129437230567623736324343569694774495510811863915231336542166312422405416578422601313, mkT 1 1 0 1 1 2198640566021827084748148231366659470860369330700987381731183147772973182934833094111279618096317313475519856813262891458583379265465932, mkT 1 1 0 1 2 9592198684481662043687199008181082687699272076345431892227093046855888725774050695033590004875096688931059155004505416969529685494991780,
     mkT 1 1 0 1 3 2882825776527292943205957066282593930946548113632683899324705095262429134249124190413190763908407365061368871738164338882809749428565588, mkT 1 1 0 2 0 71337252473954496526585224899783454986912199292046402595793440213926383383534594689216136398618950640690691839021893924554413398080687, mkT 1 1 0 2 1 296850999777037429249136730750798946154697152582308378669464474483657911520701353357287583228018651615957659734780699570938241898963000,
     mkT 1 1 0 2 2 (-22780357146459380782724672442268933115415417765230242620068383791657451156982448698001567380145291393114739346431604978001364991568096 : ℤ), mkT 1 1 1 0 0 (-20519592336761367783724464227712087879566697510917426631176077426459129547811556731473683193536879464109198187459606416368742636095372 : ℤ), mkT 1 1 1 0 1 (-13839635999134046652734250197647481077193607888982577151722467568013713765936530323667342596164034416220259553371527477700926111064872 : ℤ),
     mkT 1 1 1 0 2 (-51462090734774447830156745467626958234403656418687183331824168714041769453309035648769270917205881601888934160603180596379694052313080 : ℤ), mkT 1 1 1 1 0 107858931310947160551534085364830994890456498208943650352188590170228367605508694353786069502029543638897416872049101850274978823537944, mkT 1 1 1 1 1 310400792450846645622549012281005198453886060577914477030795955191259099557602064524706902810950965931673266922168047489892178527397736,
     mkT 1 1 1 1 2 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848, mkT 1 1 1 2 0 199908064286200357210328283601561571150536655443275889563094608718739140755067997441166014464568718939736665178321985688917697672862020, mkT 1 2 0 0 0 159907796205707184935878191102183058616412765279641125915252555535528856736194001500183259828974340474692939639738505688545244158824153,
     mkT 1 2 0 0 1 976526609871335829181123010149660880083676032359834062427210924808424957180298989653498726905267393294040720024908199803368905766687142, mkT 1 2 0 0 2 (-3415182271527315157052057148594224799185452997089867418929403866102602959475682725209687913062247795659480924472767136850206536726368383 : ℤ), mkT 1 2 0 0 3 (-1775734916554456572652064985424020155077002381026298473973399725617513636107181391164372427859687333086624248370194146714121876943084652 : ℤ),
     mkT 1 2 0 1 0 (-185925949466572315900469839709094090950306876851834922485240920119372789254350477350610744181440235869969452073038639511577339193380386 : ℤ), mkT 1 2 0 1 1 (-2726884486850071407546657423019151062745760772152097616209452497000496111713673134695033993909524652143049146830287403743385020546678341 : ℤ), mkT 1 2 0 1 2 (-3324917705261803276668731613683109094237981892535747751436502846613713867236080155301032002697965934337815524783310603002465267582655357 : ℤ),
     mkT 1 2 0 1 3 (-88521248303658143936691175686737985021536313029617392573596894770580406051304207049957020184152455516330503885845252066555814901807336 : ℤ), mkT 1 2 0 2 0 279939610791180078154770962820182090210064798311959850331155585635365410297541548115947559429042111813444688071347987116042138768799379, mkT 1 2 0 2 1 (-410017710158257227059666943006640418500181149978336445934233127572383100718352495336032332850213544377687792393514486058295805973118081 : ℤ),
     mkT 1 2 0 2 2 (-67898442566258825487129704183693032146054203962799798223565966037476576869854819778697614751357758305879906824900623317642754511544238 : ℤ), mkT 1 2 1 0 0 53821831675154872781295020287417602763667058500069308217944664918849205918143538859183856803702803812273728968456070203847999753681320, mkT 1 2 1 0 1 756267391534187613852450361302209397555484400488696219189472969819870070944557029910710495499130212762031542781491371972291672202811196,
     mkT 1 2 1 0 2 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848, mkT 1 2 1 1 0 284511478945492544850471613575346839445688466879181526028190733021987112762044205820139755017203382951485192424820558667601329073152088, mkT 1 2 1 1 1 (-535264371719056097499484458070130665170734326172156970515411282298992528141639043370661024114771637750960638357992272286184382732687492 : ℤ),
     mkT 1 2 1 2 0 (-245938322105841742656370309041819472704849587197048872575035185277483191444915302781228743000915961993020385592338852537097252258008144 : ℤ) ] : SPoly5) ++
  ([ mkT 1 3 0 0 0 (-193005898355313219935735036042215861485608956930498834341779641979427573302907503596287610055529601039596668681200087139759625682165683 : ℤ), mkT 1 3 0 0 1 (-2201765923877004992797450465224894926941576221295938896490842817987284365188033169289600869581544290538918361800152772529027783171356527 : ℤ), mkT 1 3 0 0 2 1432637879484678877838064546453944971346248766482880932912104805909905279502648614959345954510041783917872380498260727486811843214562242,
     mkT 1 3 0 0 3 (-47862343725675628178199788577828739226250510636997466108328940778374212107952024958537203567840454198802591203667500124700736875548328 : ℤ), mkT 1 3 0 1 0 352172483071565650920488047572319951033456893611218931094081206528679371311048216295268118209606541755462502493872984450079075257672734, mkT 1 3 0 1 1 (-92115505759680648228961642812561153005799216050937287018944742358067994763504423274684095870345522699686799888305359035979439527319196 : ℤ),
     mkT 1 3 0 1 2 (-111016554247555726754530604792335547520372660407869770042537467925668631017346984209550349449268472079632535995332656451090068576322662 : ℤ), mkT 1 3 0 2 0 (-196403553262381587254396556415785443901450034423882659979062411908787159998272459950080090509099758300990163827367360887824386829139831 : ℤ), mkT 1 3 0 2 1 542539912723589706414309263932568667558067192008660753111321414601918251114751552683554960852754386350173953432025867219881713644723102,
     mkT 1 3 1 0 0 121721543779094593264825250685773235043710141154646530138289707283852679043510246007288936569365706800907996141306823193077244318328068, mkT 1 3 1 0 1 (-528913777193239350723131106285846185187984374036998930235974957492296271841659731321845264027526082976166708761750023935928006789333944 : ℤ), mkT 1 3 1 1 0 (-393903582024212262611899421347036846236661085127184994363900598704369546174906589242426342438836135315644989371407259170890305773293064 : ℤ),
     mkT 1 4 0 0 0 100539065614415814903645818935967278995067872607980885944436768390349136341284798796895583580947983400502260811947073412063120230006305, mkT 1 4 0 0 1 (-5449983596716916619440151863924069163888201978176313809326740789810616721228451398868249185681187286222363753652811607348759408246767 : ℤ), mkT 1 4 0 0 2 (-303600750328423385698126374743930035706862733412071825363127301639374455864731745884426446426327844956101976866791407740596203043353364 : ℤ),
     mkT 1 4 0 1 0 (-237252309932096898823356726555849378131109789684706721952960387003815041770704273356766679819012248737700831154593795427379736003722617 : ℤ), mkT 1 4 0 1 1 925067971727964413530051939597721711401244229367485799506968891747473319697855496056856883686727929347589134770559204566949679615113165, mkT 1 4 0 2 0 (-18028502695105441197859687149741395140769870032401918676222904782070803375571489761700392619578578205076377260511347781157112424755750 : ℤ),
     mkT 1 4 1 0 0 (-155371404527448987385466570408355932833910969192205397143746894164821428039311139445260660251778375871869070233063124930917377101338928 : ℤ), mkT 1 5 0 0 0 (-47641927441646208080520175416286945960784363327584815561636294354636673457235935892934530766039624810583469030344576700351387066028200 : ℤ), mkT 1 5 0 0 1 350387515669671022496244195049611512701905495161758690085974513747228954292222185028844518699857520379785324092856529190550915763322230,
     mkT 1 5 0 1 0 (-93280309331549994712823201437393573137329622563225844154046419671477017728013917203719042202202726373587094770910351784205278818344650 : ℤ), mkT 1 6 0 0 0 (-54043303853678344633044439766108669237840235653644338928795739988773195444824035219547857281526229936327819180100741477629897326177540 : ℤ), mkT 2 0 0 0 0 206593019212794814234334571642363739318942678538151282071029618694104725251376602043236666313829913162222221332224565093708549007834952,
     mkT 2 0 0 0 1 (-56663174426835247854784739311014298107424881963343211217165733793161032616643059139334299466007709772039334440578325522024626749059939 : ℤ), mkT 2 0 0 0 2 2081077612933668607907911086849171582024438372519168808409608792152692790942484259156489278115534887465874742121089776352297752516794608, mkT 2 0 0 0 3 362807739680159857202605055546770055552545777751744642489360389433994474645828701323823359966301465293316985832252423204476843068807214,
     mkT 2 0 0 1 0 (-282157197033176228099778654035738202430209605704906802342438181300226368807452030451239080299722152683626800682287865040767172714300870 : ℤ), mkT 2 0 0 1 1 1442776913163864726858293466808141326318553504785366285141098019375303966427391685990442204045647807878432514729565789312101445359010806, mkT 2 0 0 1 2 4615393289808132437653810206051128726804022167647331883771759161366098098962260390889926562539115526039984004089407327156985023090696868,
     mkT 2 0 0 1 3 (-115789704153242507617852677302160656027408226942046162496604379606593981269945330209730859563713233604250101861357156341854311617704430 : ℤ), mkT 2 0 0 2 0 100588237810202409628835097278921776866659426132732370453566084839801380959502006079802077883361951348650053417808429508875302289031774, mkT 2 0 0 2 1 (-41321577903999156190443875086826610875124869233222011121210650257047864485759430312367725414792866325648568206038145637071009577654739 : ℤ),
     mkT 2 0 0 2 2 694855316183980895822807861603565704025733500284898265770425280926734811902075450303072288702172141556712962466571356147518858762186678, mkT 2 0 1 0 0 463611782019870711788259270124730887132987150438703645295814747684762374744854198400832557985668168881676270329740226053813071187728, mkT 2 0 1 0 1 10292418146954889566031349093525391646880731283737436666364833742808353890661807129753854183441176320377786832120636119275938810462616,
     mkT 2 0 1 1 0 2781670692119224270729555620748385322797922902632221871774888486108574248469125190404995347914009013290057621978441356322878427126368, mkT 2 0 1 1 1 20584836293909779132062698187050783293761462567474873332729667485616707781323614259507708366882352640755573664241272238551877620925232, mkT 2 0 1 2 0 4172506038178836406094333431122577984196884353948332807662332729162861372703687785607493021871013519935086432967662034484317640689552,
     mkT 2 0 1 2 1 (-30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848 : ℤ) ] : SPoly5) ++
  ([ mkT 2 1 0 0 0 (-306928538039080043709568449595423162295733298528598059913054562710256386773913908182330186624830059986584988658881744238267916422454346 : ℤ), mkT 2 1 0 0 1 (-552463111538695275119401811540741474111282737514755779491468785779667002631209730605628831632130610145935656341454697462545721994594105 : ℤ), mkT 2 1 0 0 2 (-4103953057121536214101704049118487638299212539848217958383485075157704261234214331854960489982471070833100891080923975201362896904651794 : ℤ),
     mkT 2 1 0 0 3 (-301053230798430519806416960985617705671261390049320022491171386977144351301857858545300234865654407371050264839528606488821210206031518 : ℤ), mkT 2 1 0 1 0 (-232433393374423751026150972028758381431974788433872513238784007495627922502322555346169284878704706120116395918498539958288659830442296 : ℤ), mkT 2 1 0 1 1 (-2185844945234201958150319313220363025503270992552391497052227072931354483152825409355629282529967148613315251162277446395987226995081943 : ℤ),
     mkT 2 1 0 1 2 (-1891192483127168597900426885909681063830001058432898776199089095566119952591157743721160489354519055332690144644906667077035082511297765 : ℤ), mkT 2 1 0 2 0 (-89144187607410824195216790952261460377176789071706718188547045096411992866210610237538890211711328209677754926564161974311368754642840 : ℤ), mkT 2 1 0 2 1 (-199541081313482418091280563958356574414188093068964086662369034911465824733904129316843109101450523942156351788131950350992417311835768 : ℤ),
     mkT 2 1 1 0 0 3926337529903696727736519884224029458719819412625994486138247519890847478664140413370099641220585407263160940106145977348726835047368, mkT 2 1 1 0 1 20584836293909779132062698187050783293761462567474873332729667485616707781323614259507708366882352640755573664241272238551877620925232, mkT 2 1 1 1 0 10988848286247011856224624436695403409695692056952407769388191319697133977973084782124646763409691735622046877103985250185326569132984,
     mkT 2 1 1 1 1 (-61754508881729337396188094561152349881284387702424619998189002456850123343970842778523125100647057922266720992723816715655632862775696 : ℤ), mkT 2 1 1 2 0 (-34923534322443614869547884819121851483990376052904511222110139804806138260267015781844892886246235712753897628525973270819980097308848 : ℤ), mkT 2 2 0 0 0 (-231261953692188164781499422645062631571802554135197907965643457188384892254972490690059602823385717471894548476513518401994522382566696 : ℤ),
     mkT 2 2 0 0 1 539001105249457064862681281510445831435528476854011624118302720497775815673146063416950527236845375267018283575397913820138622396713393, mkT 2 2 0 0 2 2041842805971082377548656940273465095657876732421524381172382526791635197790770641588253894607985783029359314889136292039023386621500066, mkT 2 2 0 0 3 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848,
     mkT 2 2 0 1 0 480134978956480163132224023699558149848639767891865540559670890070144111962004213008249848404372281874892823654004496308943113494348349, mkT 2 2 0 1 1 (-79349100538786067903100564476318961716896864323568042733735936383508693773951413748069247750463364139313983254348305549995769413759769 : ℤ), mkT 2 2 0 1 2 783423628619644489049716750490000331925697509500815790264232208691705125188627693381105238343248858553259212497602006760307982355328864,
     mkT 2 2 0 2 0 (-43817333676316784452764749842982281741432536777192454514182496175796082033196426191566600370648660078639500593709005906960798431920440 : ℤ), mkT 2 2 1 0 0 11841401788346382892642575804506453059641857107765015489657010935961672308827413973020579466650391911077163498766913755706855124954304, mkT 2 2 1 0 1 (-30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848 : ℤ),
     mkT 2 2 1 1 0 (-49346383122044044096793402046244187301451757639838236834588408225850091928825146232864852529575656630295254460013072384082851890204832 : ℤ), mkT 2 3 0 0 0 337816230169673356526109818372844108807269687051423108874307471674251376306455530363163497713298167261909207616045597285011263877121914, mkT 2 3 0 0 1 (-151657486100652771112729608184528688878185472784440943026747546534993709878892534716009430079719592946183147577954221260260406332625741 : ℤ),
     mkT 2 3 0 0 2 (-119249411173191740189261953129578201844842690982288589885127181920353968366818617955875397572059428503488095095183024343811069481049024 : ℤ), mkT 2 3 0 1 0 (-14979964091908176808224761790235018694753777320815877263410333367982447562049366640014095369634139503258432283245267055373280282484824 : ℤ), mkT 2 3 0 1 1 251352693342698883539899527974725237153226112932801743820351605448675384467620497590269571747054082285833538250805618885502173543553265,
     mkT 2 3 0 2 0 8453762824824726559064016558150118707473496775538042200180299077162407909863139007789975097093938111189002602833866990735375963239792, mkT 2 3 1 0 0 (-16231351100269950332167354958855213405494663670829713621091073203537282162236408584791511665856645487222000709202799959109395031189400 : ℤ), mkT 2 4 0 0 0 11386494149682958204980812342207313231510810505481109888633496169650529162306794706461509588254149060693868113653927345264636126292416,
     mkT 2 4 0 0 1 229432952884109191964350710809539267301178159744704738306416780058500985305421045942330061121051779555094702461384536505061510632808992, mkT 2 4 0 1 0 (-25003004357739710396309901210605041485258016409684133304658653484408775108185411481351430882826341509058306926286685784408568248534600 : ℤ), mkT 2 5 0 0 0 (-17605251800882920474357330116929367490187323431259532955272566639365351691252528240471884167166452026345759926528827083722010206228240 : ℤ),
     mkT 3 0 0 0 0 (-4152285085161679357274540202585209863037915313160245133479125744252251422190868930095920332644033271177255481072431689084860646405344 : ℤ), mkT 3 0 0 0 1 (-420089227414519147153218391729534704238794206373497532441135580048719147787514331207183998421827373868607746981743449738761009577978247 : ℤ), mkT 3 0 0 0 2 (-169824899424755677839517260043168962173532066181667704995019756756337839195919817640938594026779409286233482729990495968052990372633164 : ℤ),
     mkT 3 0 0 1 0 24256174401892175934237605670216978028778907512736481708691371329554400737845130359581471160294500659734041535921027008891297958362042 ] : SPoly5) ++
  ([ mkT 3 0 0 1 1 (-957245645555265715641250301767231309128580687685228508546120912995419686404078801403007675834039523849620832398726851000233544296727168 : ℤ), mkT 3 0 0 1 2 169824899424755677839517260043168962173532066181667704995019756756337839195919817640938594026779409286233482729990495968052990372633164, mkT 3 0 0 2 0 (-1858567890831183072932680644000706334317120984389722607247470126823829639320814494873759414079634624236640653639807700624539567955552 : ℤ),
     mkT 3 0 0 2 1 (-140166173138022758572083942689963382682018098029295349421519386854916662991708619815086888413790460424510327356035299117763751157063421 : ℤ), mkT 3 1 0 0 0 17448706306718912276547571829426060519047611253895469405966251547268917575025875269591371762814412151672414248945025233433832466375562, mkT 3 1 0 0 1 672259243778557246784243127412596075044162852058169634968622671927969599996302578198416401081273843866519274250106187544121784335289112,
     mkT 3 1 0 0 2 223860094696268848061181842784177268319655905421289247493435133906081697121894305072146328489845584968216863598623835594251669127561898, mkT 3 1 0 1 0 19536928046333755399985285958931963483667159074683304798683189674319026747022960969797052784501873895376560375556884204869733208790704, mkT 3 1 0 1 1 422796362857557242898034126654831972413775408426891432159955941800061668864078506545050440049179144471158044434915744693245183337239170,
     mkT 3 1 0 1 2 (-54035195271513170221664582741008306146123839239621542498415377149743857925974487431207734463066175681983380868633339626198678754928734 : ℤ), mkT 3 1 0 2 0 72013416375087187445120792516223473627626011122684751312212151262400525863042876666100334757540439622436033519469592474603266237851833, mkT 3 2 0 0 0 32082312667338182736180828425576574080279894017981960412980952677011839320080978128389335831939077839383505836324428964266133768968688,
     mkT 3 2 0 0 1 (-198362286554604635857848137691695135870316385346469636792074344658000485997743306115352880570239440434151779698963333008541476081383221 : ℤ), mkT 3 2 0 0 2 (-54035195271513170221664582741008306146123839239621542498415377149743857925974487431207734463066175681983380868633339626198678754928734 : ℤ), mkT 3 2 0 1 0 11855814025376375532279850208085402487305584171884222371440787179647309063513818808776103993871400756132973214691979624273489282283487,
     mkT 3 2 0 1 1 (-81998744462290608982109841458612248873285088386626560187699987513600483947507189445244746983000727474864970414929895640814577043792163 : ℤ), mkT 3 2 0 2 0 6057094448712125894745040998912138983419374373435670485869524184888391143683433145816081500329816282001628322412474601405589803968216, mkT 3 3 0 0 0 (-7574301977665372199593514072203987371417513286580056411065013204046028266604679828592043468109498416026720590877293218424254698492010 : ℤ),
     mkT 3 3 0 0 1 (-53807729809433463773176597991366234935052260338202465735412747221249966211044940875879522089207029563759747569399404796819298675927644 : ℤ), mkT 3 3 0 1 0 (-52890389660518954121473240495599371855709100599939469900882136047192653089002862204859567528036617143240620301066070198540521971920760 : ℤ), mkT 3 4 0 0 0 (-37804431911230043455860345980213437364872076672137128274403065275982477206311304639292743793999958303851944013319729290190850890446896 : ℤ),
     mkT 4 0 0 0 1 23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886, mkT 4 0 0 1 1 (-46315881661297003047141070920864262410963290776818464998641751842637592507978132083892343825485293441700040744542862536741724647081772 : ℤ), mkT 4 0 0 2 1 23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886,
     mkT 4 1 0 0 1 (-46315881661297003047141070920864262410963290776818464998641751842637592507978132083892343825485293441700040744542862536741724647081772 : ℤ), mkT 4 1 0 1 1 46315881661297003047141070920864262410963290776818464998641751842637592507978132083892343825485293441700040744542862536741724647081772, mkT 4 2 0 0 1 23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886 ] : SPoly5)
private def spQalt1_1 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-181674015036496429531787058460198040333598097434469482962856469521325965683261844608847124913575112807075451968806034656519783621687575 : ℤ), mkT 0 0 0 0 1 (-14358199109180517929023865080558799063163564386483672293551025096440596250692077329135209907242255328815290990756044265831345463130045 : ℤ), mkT 0 0 0 0 2 (-316027502303885093461926370288681046612151962349516723517965765275074310407141260701149362922410652757696063473852522714347869166511104 : ℤ),
     mkT 0 0 0 0 3 (-453109213551668087710558871506055153644468271585523637488891068448025513836629544098643878175754018114685755836895048730849573961935472 : ℤ), mkT 0 0 0 0 4 648337879489656231644162295188801735582126085813266471363081089705917269334473007793622116934505847173244163329309788156876435005386248, mkT 0 0 0 1 0 (-43543740484845834128128678630112405947033457403348730370048654200251824757329650444859248544913455426919561303513525645785659782738042 : ℤ),
     mkT 0 0 0 1 1 496365361828135360183843293143379407160344683024943483193365711547523070173419283611085920757945255477873940105863251157309441999683108, mkT 0 0 0 1 2 (-2479003262877454379579709871842962159440309893359012352164548202405481496371020360440705272463979742985695543906730987626986490622056921 : ℤ), mkT 0 0 0 1 3 (-2835297146512520095242899268127626688459837926980093064505813880877785871378865294530913092243600643553435651968467812861250517662787836 : ℤ),
     mkT 0 0 0 1 4 97272228758602508049286766259796579719404501326163429800725137508376305717000570396528278255643685257247772166679332478487540861153856, mkT 0 0 1 0 0 (-206321741047249992314516647727511433721917871238014019983067723123680995729747384813550557388956822323944833140583443437902162163614260 : ℤ), mkT 0 0 1 0 1 234284485587979640344477216625578222705961594996833733333463562979476412751070721092819275539262423162223492966635051980866038024075660,
     mkT 0 0 1 0 2 (-315822288165659105625464807200847234465834114131810424094506497724029316773918463216986313059511749179660462510448599818268350603088936 : ℤ), mkT 0 0 1 0 3 (-30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848 : ℤ), mkT 0 0 1 1 0 186877216984111063462025999577322943696819713420858530919158766171300528255761920749311381735812998403650957182621981066714146921865984,
     mkT 0 0 1 1 1 (-935164591949485120672946811611692828887118254485742218614017619091169929801462384546590655034258558067449223769017053181455611127596628 : ℤ), mkT 0 0 1 1 2 (-481331598684513745716669348847607295627267116377547921093165042554174404327963687341017347861908017885663059497845865098379155274423544 : ℤ), mkT 0 1 0 0 0 141920344573161635334782487412457164606759969397559110272904638450579203452899157974040570572428058277596714190719486848429376555864620,
     mkT 0 1 0 0 1 1292689282337824611873723570518650209499998260306683715292212856573905888525328942225588958391977412140082933630518818201461114654499030, mkT 0 1 0 0 2 1157006593504805224985555545353343118839205628440767957666285878874938241570057253586125465835066085718017470256752376815710341987837776, mkT 0 1 0 0 3 (-380001041804161473691259576107137247770860225028032312042774987086016507809941536208986422017277782681440503369520702088952055814225516 : ℤ),
     mkT 0 1 0 0 4 (-23714039630335134705341281445570387044812345118664343571891563847664750657712795293959183875363709889208645905907823945968463239294144 : ℤ), mkT 0 1 0 1 0 312639336941055360892636925026788128121878551831464182009087663635308011259785870979277472881888956442721761527187930126759592343712434, mkT 0 1 0 1 1 1470567935705714355245164261456946570138133208029756753706170374888133764292238002628456801044502360744135397404816303197267862520362128,
     mkT 0 1 0 1 2 4405225469691683283375026992986280012979693951807555634761921108059756371209199180374228169453394083538093378409094742429744463095511385, mkT 0 1 0 1 3 (-387600210922335101074136967307681386924107403019811909093240895709104883213602477849965325673151492371324389151889206356632473888148472 : ℤ), mkT 0 1 1 0 0 242263976240804310633302545388096312993932778252315740575262542909245517100621778809927660015911449639778743803597237213826040962198472,
     mkT 0 1 1 0 1 228736127518852076604650246342704753295065922092602875718094014571634741433461347119101389837577107081284672971344519969554664619402016, mkT 0 1 1 0 2 933485583339853708890951897583510416964907525343374707703932349347717016924459036808762761945284522368802989126965811314876654223436848, mkT 0 1 1 1 0 465632636608518962654705152300350171917711902122839650279448451296220738872122977990409989721171284036400971553064073357897891040039260,
     mkT 0 1 1 1 1 1788849522750187373267921404244408586447015186405581154842345994658932229416305751047241404169664791725703200206661810766590625329376840, mkT 0 1 1 1 2 (-820583157651303211767013143588232591460119177132091376287514482391698122153417822444897241601055667454779296781311429516602393891864 : ℤ), mkT 0 2 0 0 0 (-47132099786894891319420078797340977316525132392231803301413285176077972649370535830951082382478905646177406704453059921187976235173043 : ℤ),
     mkT 0 2 0 0 1 (-962778008712470678244677316536658135549905233843725284814936531808327997717688984332091936689181785821727679765113892304691383472361750 : ℤ), mkT 0 2 0 0 2 (-166224613922288472923210837648179237973434843781916647827467739896857448245156837335434468908766263203309021207642384656247245943101600 : ℤ), mkT 0 2 0 0 3 111787445364047501709086491060211904333466348125399957121111794115347595986383140229046342167816868020005870997828975204821627022394624,
     mkT 0 2 0 1 0 141687877931741380605814992659411723534041416401495842217231093324472213137042741799030651499920038446627527289432415904298097345719674, mkT 0 2 0 1 1 (-2592266602564254859228758745792892224971964682509838548939180600637457551923145395475453169730068580263416789946284798177168268329552178 : ℤ), mkT 0 2 0 1 2 (-842884698792514827528134894527309129494646567676297135268452619979025052753176151145990800300757012473550092125509543113960334077577065 : ℤ),
     mkT 0 2 1 0 0 298619273964277656835959598339577933463499735956416809809349973860034467585179954521072231935214596034816224808907439011944453484872448 ] : SPoly5) ++
  ([ mkT 0 2 1 0 1 (-445607120977079825992168367647801964668778195282376027022826748837719165237149318002993838492104841841050749248313198304668362333434356 : ℤ), mkT 0 2 1 0 2 (-534894448541382312953794244616044929181706521644030279908236337100782986715167616708369612896910603043180553945147800452146787364223232 : ℤ), mkT 0 2 1 1 0 (-547229853074902671263571941791727692752809146277210777242320490631522699402186272085085539096442802142177695767799446082674920468696796 : ℤ),
     mkT 0 2 1 1 1 (-38420013749149126294892497230303133881631086659287074197290801295129812529889319891574742783582547238529794575494828019633717866775560 : ℤ), mkT 0 3 0 0 0 208149750115025213898603493297409281594877213315373311615899834405675204071312888719289628712771954763683935041648391024009242472794012, mkT 0 3 0 0 1 (-1166412096888351032666000110739985119627104481475172704490518749417931199621118171527580692861005341091590984845636879367913499778326965 : ℤ),
     mkT 0 3 0 0 2 (-609084764167642745568483409180508561790763180574558587337699408510258239382057014659111374674360029833616150212364612167344641269320278 : ℤ), mkT 0 3 0 1 0 141269941982492760898166626794874390820832617439122367552323813713681504647657226815928940541639358864505223395029413040686351862293177, mkT 0 3 0 1 1 1575846166460717769969516174666458896775908038540868104099218593386056030081495302450572250243778783795593967052853270699476249396577755,
     mkT 0 3 1 0 0 (-397485224245341202156609310775426780629626930197202613709534843783396702947610512590774055584847684123925280870365734556777128186014788 : ℤ), mkT 0 3 1 0 1 (-17413492129751890956959095320481011332249321807060582028730828713391988947382750208926826884734688402457416689666373645752340310043320 : ℤ), mkT 0 3 1 1 0 70254606313528824758422572737067356649969458277391346396452088690904084710140843544933501829890252632182634208831389936393060948322184,
     mkT 0 4 0 0 0 157586825499020763584302550927100128883675366784466438807289622404813211849125698665835403266302089719089192922996225861671503234413370, mkT 0 4 0 0 1 850859022372177616965977721838551844740175019398697946306793449748793905064170290963218881065451970102051021970987997736975114059319730, mkT 0 4 0 1 0 (-415593763834325453150247773094823937271157955241158001640478137121761045118867812399059851732441510968590121573107026835537177522682140 : ℤ),
     mkT 0 4 1 0 0 62923715087509227001863814775263967894112287226484083307990050137797713991556164073324721022678460773275145398444501768908795902558128, mkT 0 5 0 0 0 (-278850805363816291966481394379427557435189319670697574431824340563663681040705364919367395255448084307116983482105009156402362406211384 : ℤ), mkT 1 0 0 0 0 (-7086611590907497418091913547858416878427773946676948874014959688810820840281335087590684679227938404761668327857539649214380826771064 : ℤ),
     mkT 1 0 0 0 1 438501937012969155639821950493617437632239900311557235460255624938237814969722781436056262079407772428366019976877287734970342887863409, mkT 1 0 0 0 2 523718654784527464933863746097224191913256484537182094224621925706054846948599049258810371575024223035685706248438528959808465101616479, mkT 1 0 0 0 3 (-1308125618965331812339310975341100204542147360237759760364709378583351871667011332871003232674467808353531750699126324092663455364935564 : ℤ),
     mkT 1 0 0 1 0 (-14959126002888185347345139689680316820159716518703528726559105671192662037233755143721290896345322602513346767200707328205271153163394 : ℤ), mkT 1 0 0 1 1 497455535129623835242831295843967505112984837149559799313171497625499979432713708316997723800782917165736622567579831487503642788574702, mkT 1 0 0 1 2 1929868520646254219356007133489443599367658885973722456155159384204180459127169740790125731621030533513344906593008136560182550804930359,
     mkT 1 0 0 1 3 (-263972507395697984478772127390597803788381875800396431522729202662042158569566395925390302425753651535111552428175408290191113142566520 : ℤ), mkT 1 0 1 0 0 29239338352292042147715007403605846364953216832210608160759032238536955542644544249939460780160086046795444867097814461091122569649392, mkT 1 0 1 0 1 339301954963360384049220054891272400833965947906056413255038586973013575887379763685758584076931287734982589239101505407258902576033716,
     mkT 1 0 1 0 2 61754508881729337396188094561152349881284387702424619998189002456850123343970842778523125100647057922266720992723816715655632862775696, mkT 1 0 1 1 0 (-48553419013504454525823425902457006888944478405468220213430289116252687161472049460507855515442893285873445441622706331358574880205008 : ℤ), mkT 1 0 1 1 1 612964894052348437975670079343363570803674121418334643275299448790586862197857120056776130404847624270901766294833552242685120360739860,
     mkT 1 1 0 0 0 (-27912403966101431818678964963434381146261983479298855670111284932208052280438049017910791667382979908973940203504643886749644057133709 : ℤ), mkT 1 1 0 0 1 (-1288965063225256518511957256460304706681659824621469203829674334575449304125518806070397876475861116369353777204343592339921965891607726 : ℤ), mkT 1 1 0 0 2 515357192446133551198477842199509170353905277980827081850540491608319922830299088631364517205230846543199699638320894986655798606834971,
     mkT 1 1 0 0 3 628228837564125333826632920846816215868537471225183103032893123641054592484652971407233146668055032245851414812825644020484462258939792, mkT 1 1 0 1 0 (-88316706659538882875468032361465432848108631966993464841141162006900872983208900188607949424612032804918826916396864137113404498328007 : ℤ), mkT 1 1 1 0 0 (-18380766582106084023690306927541330691894746250750292592839410854601250414402811499663901815751539965159806210281736360103271750097900 : ℤ),
     mkT 1 1 1 0 1 (-938283389737778531531337303375167879373817307240273266633330409374822048564453827793379163918828431307523411479736443687135673734785244 : ℤ), mkT 1 1 1 0 2 (-30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848 : ℤ), mkT 1 1 1 1 0 (-168197541019271930281452005192854064553733747624322759262993916204532750217478417451929103007855811486370107859499969944700020928591300 : ℤ),
     mkT 1 2 0 0 0 74824770023688157015681384124913981428584879398179131818603133129673666645395017499523596929394367310559322892424371419209479892556664 ] : SPoly5) ++
  ([ mkT 1 2 0 0 1 531176576929977680614666187520260402519371010982137962254584112872256211797657029593107165134943819699879526381099220758616904058786560, mkT 1 2 0 0 2 (-293372539957441268953198294321648414179891928878843867921055269498496240549920538092852042535434710196555079484229583117036603944982788 : ℤ), mkT 1 2 0 0 3 (-2010008451353623379481763224852724506535958920782338391157726612721696441835552654973132817657888891509371880688912356967857780251648 : ℤ),
     mkT 1 2 0 1 0 (-187293950362098266636691912082547206342235114736172945777916846653322110632318714354148861178177663920660773486866386114028722441247379 : ℤ), mkT 1 2 0 1 1 410017710158257227059666943006640418500181149978336445934233127572383100718352495336032332850213544377687792393514486058295805973118081, mkT 1 2 0 1 2 67898442566258825487129704183693032146054203962799798223565966037476576869854819778697614751357758305879906824900623317642754511544238,
     mkT 1 2 1 0 0 (-181042265515791880369366187090697567111168382297804263421429477024627279786192578163662340843903327051993641797868639626153875092998436 : ℤ), mkT 1 2 1 0 1 516212588141605857170424402717277225222484469766682849677102307878903759241701107224213743853034973426578849569265527235415254902626848, mkT 1 2 1 1 0 245938322105841742656370309041819472704849587197048872575035185277483191444915302781228743000915961993020385592338852537097252258008144,
     mkT 1 3 0 0 0 (-160001790146935123421973565624988691700741787659022304107395194730437931293336303356358805049883064962999098408225435476226405622490491 : ℤ), mkT 1 3 0 0 1 597799391283487438521627591283118155526574746092928229250081671876756146864018949414026930606039435606236135215021889739563069885262535, mkT 1 3 0 0 2 37088076203078530711958247583501689804560063119063387986292797694446332487999456899517401779649424354348461615243755685203863357922452,
     mkT 1 3 0 1 0 195534034045737402023059387833053309311542860102605877321073179148622597141795532891075544710712470917640691806340605500982601898431039, mkT 1 3 0 1 1 (-542539912723589706414309263932568667558067192008660753111321414601918251114751552683554960852754386350173953432025867219881713644723102 : ℤ), mkT 1 3 1 0 0 170183693745605922245341486614633051438109911716343947853509855640691574657950845413386781879494780970358003141052561525166024273446944,
     mkT 1 4 0 0 0 108549737392109968773856769288345856576445463787533811002178116034275980139073419187730411787769222494213361527659031166187591422483780, mkT 1 4 0 0 1 (-344182555112166669296093401072665561459381474499930222118400040304549113041582095263222740674059051288524139731547663170998936549209572 : ℤ), mkT 1 4 0 1 0 18028502695105441197859687149741395140769870032401918676222904782070803375571489761700392619578578205076377260511347781157112424755750,
     mkT 1 5 0 0 0 11626298288145926869206290723021651720401201899285165830740190187507157629587250774606272679330393471962022519504216426793359191354820, mkT 2 0 0 0 0 (-36770169823281243537527306816847020289105002819433153334105265036117688943386967097666053332833070015469132571657511789892237121118600 : ℤ), mkT 2 0 0 0 1 (-175992901113549189030435997041457210307330860139685384099232916282845168775919015149248305353566005723045584386963435413169747798156323 : ℤ),
     mkT 2 0 0 0 2 639901394747104687219723032297931551054993753642899052457267783049606795338676763862839705673693305231265051258600781587681955478812334, mkT 2 0 0 0 3 23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886, mkT 2 0 0 1 0 (-5456668009417128842206262052799257076250702675872979553264007297182209346733266112091343513223228988550381461342382276222272056219614 : ℤ),
     mkT 2 0 0 1 1 231584717505569717763701545539071650455942316146940792921814805342286207711296910247789194155070311045847912118970240102377070043279059, mkT 2 0 0 1 2 (-694855316183980895822807861603565704025733500284898265770425280926734811902075450303072288702172141556712962466571356147518858762186678 : ℤ), mkT 2 0 1 0 0 (-1390835346059612135364777810374192661398961451316110935887444243054287124234562595202497673957004506645028810989220678161439213563184 : ℤ),
     mkT 2 0 1 0 1 (-30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848 : ℤ), mkT 2 0 1 1 0 (-4172506038178836406094333431122577984196884353948332807662332729162861372703687785607493021871013519935086432967662034484317640689552 : ℤ), mkT 2 0 1 1 1 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848,
     mkT 2 1 0 0 0 84251520290735626086600777697618440864626299053599079016155910023415453641827361512812859320998074884447359907778505508100794082496264, mkT 2 1 0 0 1 106157255818718351664305862802370739301813825956971682520679399949752811402403775719118513057272885003957829095421815955373546605209164, mkT 2 1 0 0 2 (-560243220347911484586404654688687253780129585291262063069298942792211481767490401964033304056717530015199706814477399766728785671424684 : ℤ),
     mkT 2 1 0 1 0 (-21837531854445339571411907856349677982382757200194481712274070407974879450980777356575701957922442549698379822991591118053244096150960 : ℤ), mkT 2 1 1 0 0 (-18457520355549380406646252611946775920162266387305578702429238525469652025358402257132118036954090119938259653644980972641002294213048 : ℤ), mkT 2 1 1 0 1 30877254440864668698094047280576174940642193851212309999094501228425061671985421389261562550323528961133360496361908357827816431387848,
     mkT 2 1 1 1 0 34923534322443614869547884819121851483990376052904511222110139804806138260267015781844892886246235712753897628525973270819980097308848, mkT 2 2 0 0 0 (-55878415687643888997067613904482851973440077425936840278254024496369766518064440161770486036361175954548907135698582797551568317946784 : ℤ), mkT 2 2 0 0 1 231120847186763252874839018982237047161751586931428809580467577215580169422974676500643114854068288626301631361137707954709009901365223,
     mkT 2 2 0 0 2 (-60037078321524880497304398579908775181607920155934786115803655889147457035625623136365290539576343419693941254900850467132364162364728 : ℤ) ] : SPoly5) ++
  ([ mkT 2 2 0 1 0 30020639728334074984748178616445660884388015758803769108262298313691638751920687418627464226653322532280007601205071162515956313487156, mkT 2 2 1 0 0 19848355701608992542011030422320968581561227838621689638316682768523939149592964852334615710911094626583288464634201650802441507776232, mkT 2 3 0 0 0 22494844182669618935669988210433649312819837268436666740063584714118312781963562003490839506537374247028019078232213378464869161433184,
     mkT 2 3 0 0 1 (-222753775376448633707078469748756716966202301018787811731759744974118248106248553688769612557030018867772275878782909396564329076042814 : ℤ), mkT 2 3 0 1 0 (-8453762824824726559064016558150118707473496775538042200180299077162407909863139007789975097093938111189002602833866990735375963239792 : ℤ), mkT 2 4 0 0 0 (-14097778962480112487675845186722217914901056076665752143860205205046310962339516256867159458341203161457339278654624299121857804864064 : ℤ),
     mkT 3 0 0 0 0 (-5961888174053201968608588424334194927308297283964144895186473676016108805985275771226221493026616025257327135117774945122390119382682 : ℤ), mkT 3 0 0 0 1 (-5047774847797193079810793799414548775298720725803693708278471349566196518098560709382199364304557595622973178390007069926921170039331 : ℤ), mkT 3 0 0 0 2 (-46315881661297003047141070920864262410963290776818464998641751842637592507978132083892343825485293441700040744542862536741724647081772 : ℤ),
     mkT 3 0 0 1 0 1858567890831183072932680644000706334317120984389722607247470126823829639320814494873759414079634624236640653639807700624539567955552, mkT 3 0 0 1 1 140166173138022758572083942689963382682018098029295349421519386854916662991708619815086888413790460424510327356035299117763751157063421, mkT 3 1 0 0 0 (-5111679079199567567589117855202044996312125206947139321928232727583700972513185254656304903233725072687436536478927052013493830908032 : ℤ),
     mkT 3 1 0 0 1 (-26830082520773062249613240909855396296791504602103593167832143086747347310434879217929268728100293047449050587628710299112196994049881 : ℤ), mkT 3 1 0 0 2 23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886, mkT 3 1 0 1 0 25779810539481767751661029004546747730949534422465333346376577357953022253624191419184473659676969243229116389333966728345430061711047,
     mkT 3 2 0 0 0 15555239738024799201053231327918949507261142421250180167408831039814466624937137809355593070993333036873428878594603726455554830727978, mkT 3 2 0 0 1 69539711284140938146748859655839787621666084370961951535729885764832144240406402783950642779933946561854810920383814233457191639221606, mkT 3 2 0 1 0 (-6057094448712125894745040998912138983419374373435670485869524184888391143683433145816081500329816282001628322412474601405589803968216 : ℤ),
     mkT 3 3 0 0 0 (-4481672484772029664855525048382709583640719930338895950294124636214656846438676783473066674732991938928665206997901729319670880437264 : ℤ), mkT 4 0 0 0 1 23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886, mkT 4 0 0 1 1 (-23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886 : ℤ),
     mkT 4 1 0 0 1 (-23157940830648501523570535460432131205481645388409232499320875921318796253989066041946171912742646720850020372271431268370862323540886 : ℤ) ] : SPoly5)
private def spQalt1_2 : SPoly5 :=
  ([ mkT 0 0 0 1 0 12021818242760705717673443507931530804103743935428124012316588554991565732094542085864266065324029742888912853164641265768983290047712, mkT 0 0 0 1 1 (-520651530998930053045156999850321505163290897153941016735854333709518434742895716675212248707087477810802305420804546614812564731835696 : ℤ), mkT 0 0 0 1 2 805925157520654881574701689820359553502865467315875598444364691687556576644244073128300789747322414419719217986260059874345934556568880,
     mkT 0 0 0 1 3 1231827606473577457922133412871072418017982504075757322859012087739583668190945635322892048365249237508323145214166687994761176103336592, mkT 0 0 1 0 0 (-12021818242760705717673443507931530804103743935428124012316588554991565732094542085864266065324029742888912853164641265768983290047712 : ℤ), mkT 0 0 1 0 1 520651530998930053045156999850321505163290897153941016735854333709518434742895716675212248707087477810802305420804546614812564731835696,
     mkT 0 0 1 0 2 (-805925157520654881574701689820359553502865467315875598444364691687556576644244073128300789747322414419719217986260059874345934556568880 : ℤ), mkT 0 0 1 0 3 (-1231827606473577457922133412871072418017982504075757322859012087739583668190945635322892048365249237508323145214166687994761176103336592 : ℤ), mkT 0 1 0 0 0 (-22636859968535390164457398519857754891026613587682273808763657354609924888864442742687346513517418584196198096597446158870938118211968 : ℤ),
     mkT 0 1 0 0 1 (-169929008415098056981558330309526147438921465253842356555740471971411334644631073157692677220625287399050957749106789440537533638783168 : ℤ), mkT 0 1 0 0 2 127399997091292416417762297768794081533068143039067354101560044216499600611229161575977033159798077839179986251771856333934075398634656, mkT 0 1 0 0 3 198574710983704495746746428064081810176485923546868313539472843979441817185555168117464535097703810967718514025822506809115217968659648,
     mkT 0 1 0 0 4 (-15633399066083737395969269526632301717501902717195965264560095876724305658720965094235477470672469156184003516469318331972227179735040 : ℤ), mkT 0 1 0 1 0 80930881999433332157555589556263844996492116851090850763479444112473166554325193840034423026541271677823725606314796312488658895989792, mkT 0 1 0 1 1 79937916413780931606551895816858523890753334164992506694159053601125291398856882825264166067124021888005106245730214932525055392942176,
     mkT 0 1 0 1 2 (-1720787290429617991198158055159570219100456228273621656520153919880220856516558680423847465369172406827719610194402441883856638858705440 : ℤ), mkT 0 1 1 0 0 (-36496762887913579651746070211323103572562641012784488838207832345173940497354068760398973575692650567194445846443120392455211778902864 : ℤ), mkT 0 1 1 0 1 (-514321845464352832529595794978786673688022806759213119129370388193912127779345134500746950437701587948955368139781148736640584059707728 : ℤ),
     mkT 0 1 1 0 2 1041449163767915265923358088791674654809648050367477706381179774114498157450606324394391608442907491881170107367841445269275609864472384, mkT 0 1 1 0 3 123589127395865092596792614495663233498519596099626730580196382587788797657578061285365073940244434670623426200588556565802907017047040, mkT 0 2 0 1 0 (-18824702122609022595258045214796059760899274874077935088583565595130462921989169300863476488350688118690417062109066808071827500064768 : ℤ),
     mkT 0 2 0 1 1 454478942070080338628537867553009769055748560148339408281702049544766282228590282873108617095954953530648421075639866571277596408748352, mkT 0 2 1 0 0 122553393734627184963553105171415588204622657845543016503365466051345645157412466572791285112396674034659383973145666351501247698062672, mkT 0 2 1 0 1 125379109782535910531494194807335152358824302165081038407520801844504219063199248985047126677237348612976379484977722719618098998471120,
     mkT 0 2 1 0 2 83852493319679876067673603660370252497682939633244101594865079169114499064756085500497225323909389706173200703039018555065039536843904, mkT 0 3 0 1 0 (-10828002520715415534283953793239892793912454610269689205808314428014351319334983937997051740733491403927286811927557638947123362288928 : ℤ), mkT 0 3 1 0 0 (-109501414596356336610743406421611170739090040959948543048233723004348913060831740631823200901671218766922466576285417612482820304263264 : ℤ),
     mkT 0 3 1 0 1 17087013293244391328664730602903687431653131078756353538622259595342603384810503399569344742788467033760112796332865647303356810406368, mkT 0 4 1 0 0 (-10646628455134697640611945178590806272667288353162775033146604310937506015593312470296296188314746022261911809350047881182664267002880 : ℤ), mkT 1 0 0 0 0 22636859968535390164457398519857754891026613587682273808763657354609924888864442742687346513517418584196198096597446158870938118211968,
     mkT 1 0 0 0 1 169929008415098056981558330309526147438921465253842356555740471971411334644631073157692677220625287399050957749106789440537533638783168, mkT 1 0 0 0 2 (-127399997091292416417762297768794081533068143039067354101560044216499600611229161575977033159798077839179986251771856333934075398634656 : ℤ), mkT 1 0 0 0 3 (-198574710983704495746746428064081810176485923546868313539472843979441817185555168117464535097703810967718514025822506809115217968659648 : ℤ),
     mkT 1 0 0 0 4 15633399066083737395969269526632301717501902717195965264560095876724305658720965094235477470672469156184003516469318331972227179735040, mkT 1 0 0 1 0 36496762887913579651746070211323103572562641012784488838207832345173940497354068760398973575692650567194445846443120392455211778902864, mkT 1 0 0 1 1 514321845464352832529595794978786673688022806759213119129370388193912127779345134500746950437701587948955368139781148736640584059707728,
     mkT 1 0 0 1 2 (-1041449163767915265923358088791674654809648050367477706381179774114498157450606324394391608442907491881170107367841445269275609864472384 : ℤ), mkT 1 0 0 1 3 (-123589127395865092596792614495663233498519596099626730580196382587788797657578061285365073940244434670623426200588556565802907017047040 : ℤ), mkT 1 0 1 0 0 (-80930881999433332157555589556263844996492116851090850763479444112473166554325193840034423026541271677823725606314796312488658895989792 : ℤ),
     mkT 1 0 1 0 1 (-79937916413780931606551895816858523890753334164992506694159053601125291398856882825264166067124021888005106245730214932525055392942176 : ℤ) ] : SPoly5) ++
  ([ mkT 1 0 1 0 2 1720787290429617991198158055159570219100456228273621656520153919880220856516558680423847465369172406827719610194402441883856638858705440, mkT 1 1 0 1 0 (-234950366802787586085263852865806036809025152164959623199996971615532764597511412242722889979055593643243145347215256753478814745371552 : ℤ), mkT 1 1 0 1 1 (-251394109380466157971097264045968642922958245771657595455543413951365504190073049690872075661645222548916241726108755533034785387933520 : ℤ),
     mkT 1 1 0 1 2 615271684324179799741317028069939565768916298826426536966552572238021538745274043012788875435918011678111863665405611258597358499914864, mkT 1 1 1 0 0 234950366802787586085263852865806036809025152164959623199996971615532764597511412242722889979055593643243145347215256753478814745371552, mkT 1 1 1 0 1 251394109380466157971097264045968642922958245771657595455543413951365504190073049690872075661645222548916241726108755533034785387933520,
     mkT 1 1 1 0 2 (-615271684324179799741317028069939565768916298826426536966552572238021538745274043012788875435918011678111863665405611258597358499914864 : ℤ), mkT 1 2 0 1 0 152167430404195995766952915482806588940709543464038314331046223461380510445346053100167506399491489246131213869172976709468116914798992, mkT 1 2 0 1 1 (-61788857102035409316568577164063088066748383376118875410707020253191721603388244739624405415850677830583923033712571747508742695181856 : ℤ),
     mkT 1 2 1 0 0 (-178006581153915200700823503948456209874366481112239094890666421396364152174097002763428983354542687605679086991561957563313338331251952 : ℤ), mkT 1 2 1 0 1 (-229733602212481259127786279556378045182064408315091705438271624696837198599846739908420969816349853514584193036052533746368847295697504 : ℤ), mkT 1 3 0 1 0 13736002053413669484083571161707729631062758119925271372360308405387278762340182675581251519678916727677239817532455452310180895052000,
     mkT 1 3 1 0 0 78851844317711903967648542579305206700410736621820987353864769363362242850520847790215053687371074723501290460697666385728246547618016, mkT 2 0 0 1 0 (-122553393734627184963553105171415588204622657845543016503365466051345645157412466572791285112396674034659383973145666351501247698062672 : ℤ), mkT 2 0 0 1 1 (-125379109782535910531494194807335152358824302165081038407520801844504219063199248985047126677237348612976379484977722719618098998471120 : ℤ),
     mkT 2 0 0 1 2 (-83852493319679876067673603660370252497682939633244101594865079169114499064756085500497225323909389706173200703039018555065039536843904 : ℤ), mkT 2 0 1 0 0 18824702122609022595258045214796059760899274874077935088583565595130462921989169300863476488350688118690417062109066808071827500064768, mkT 2 0 1 0 1 (-454478942070080338628537867553009769055748560148339408281702049544766282228590282873108617095954953530648421075639866571277596408748352 : ℤ),
     mkT 2 1 0 1 0 178006581153915200700823503948456209874366481112239094890666421396364152174097002763428983354542687605679086991561957563313338331251952, mkT 2 1 0 1 1 229733602212481259127786279556378045182064408315091705438271624696837198599846739908420969816349853514584193036052533746368847295697504, mkT 2 1 1 0 0 (-152167430404195995766952915482806588940709543464038314331046223461380510445346053100167506399491489246131213869172976709468116914798992 : ℤ),
     mkT 2 1 1 0 1 61788857102035409316568577164063088066748383376118875410707020253191721603388244739624405415850677830583923033712571747508742695181856, mkT 2 2 0 1 0 (-88243841867877340424477826788740320992713577564306660214367273378355193350811615074860310059551929935637706252541294857063339208728192 : ℤ), mkT 2 2 1 0 0 88243841867877340424477826788740320992713577564306660214367273378355193350811615074860310059551929935637706252541294857063339208728192,
     mkT 3 0 0 1 0 109501414596356336610743406421611170739090040959948543048233723004348913060831740631823200901671218766922466576285417612482820304263264, mkT 3 0 0 1 1 (-17087013293244391328664730602903687431653131078756353538622259595342603384810503399569344742788467033760112796332865647303356810406368 : ℤ), mkT 3 0 1 0 0 10828002520715415534283953793239892793912454610269689205808314428014351319334983937997051740733491403927286811927557638947123362288928,
     mkT 3 1 0 1 0 (-78851844317711903967648542579305206700410736621820987353864769363362242850520847790215053687371074723501290460697666385728246547618016 : ℤ), mkT 3 1 1 0 0 (-13736002053413669484083571161707729631062758119925271372360308405387278762340182675581251519678916727677239817532455452310180895052000 : ℤ), mkT 4 0 0 1 0 10646628455134697640611945178590806272667288353162775033146604310937506015593312470296296188314746022261911809350047881182664267002880 ] : SPoly5)
private def spQalt1_3 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-2602698740100103017244210791776167379638093993522948341730671063161406351936220596300719683281452973296162267406365776858566155675058 : ℤ), mkT 0 0 0 0 1 27450292937081564578327893645026466422721561214575972596287527628523096553232304571008676529678927029427078094658059337454093381395234, mkT 0 0 0 0 2 (-60832863481932740651049391233995237465746807413915291200124509158206593468131921757926886181807367996289539371854918578019439119168298 : ℤ),
     mkT 0 0 0 0 3 153747651055812973426490109306559010633673771002484099683399798637902540742515494112643289284282975622602214743689287404096799786513596, mkT 0 0 0 0 4 (-3908349766520934348992317381658075429375475679298991316140023969181076414680241273558869367668117289046000879117329582993056794933760 : ℤ), mkT 0 0 0 1 0 2031765700166044428489217124022898467855494520548336266062216101843003104275297988879596711036158411910791283270145482915363110145264,
     mkT 0 0 0 1 1 (-32389481074553412154136142195321724395015885066389940455650826978680847248790148416258762447860692722787630001628806972360019771119452 : ℤ), mkT 0 0 0 1 2 151752842734721268000950690668863531998514525608625163520715741273265893915722371752080464668820715073980642352169607106210341888505072, mkT 0 0 0 1 3 31343950393711522789082989896105302709415667673969424509750812671996465290357971466890853555651750643546828079189119665221361816539904,
     mkT 0 0 1 0 0 (-7006699645291877612304076503116141415123107957046840585186101911167726722951301247631722393650382425897655409840881925413355634841056 : ℤ), mkT 0 0 1 0 1 17587281290979787179591537776701558321887902068030416539030965417202298485807019831642433880255870971673232611696308009288483758288432, mkT 0 0 1 0 2 (-14798021346489805895523931011351976937841258798044011627002823496375663982354459297066477583981237482813491040707626789076458011954924 : ℤ),
     mkT 0 0 1 1 0 (-531239158551103004507911215913858442688915422643872692944022146802898399968427969624585181540452866272659655209980595947794695901888 : ℤ), mkT 0 0 1 1 1 64469511738601103585255836287089798747521886782015777525189009780834850898231852944049645616112273368801683616504141379459012916550272, mkT 0 1 0 0 0 (-23075624836916409417704749296909016435990182037150749660437322981373909863330599075523908371920218538208329597353971953164055342170085 : ℤ),
     mkT 0 1 0 0 1 41151176215243054213037103041307705710813356949249916751633633488797647086815251666266122996235550133754438721463883157773133976213652, mkT 0 1 0 0 2 (-70876213589633501383092456148030888210018163482777441471830110451682776776675927248088363496798288741964366188751330713099065139559926 : ℤ), mkT 0 1 0 0 3 (-9373845770354696412457295340196582180930711544698681466304530658293274203861604573627349935346364992418866002563600052173684031472044 : ℤ),
     mkT 0 1 0 1 0 30106816665071865268872000252744543544513190005318381261511434162233014565848920388824613540838899995765091875540416081328802964596400, mkT 0 1 0 1 1 (-84623313906961029209578576666814297258048442823723219509747647544116079803737921050752117212570096495105072885595584853853707217185256 : ℤ), mkT 0 1 0 1 2 (-83939806371864744222966760331226903732732126289877058040810668368400280107733004339015588075445284122855647280457387565673086445055952 : ℤ),
     mkT 0 1 1 0 0 465668268458596856439491441561292276392009821773897818476885830546555992602073562363799898171042955360856033606982827509298015828428, mkT 0 1 1 0 1 15740929167946140907870638238641334421208503395455696341198674176417752961704903317267219004643813963098319415123673103118326323527440, mkT 0 1 1 0 2 (-17432814309148047203112363599620973096303839991624124273677233183575400119430006247534466292043783328321472528654967367432946592753232 : ℤ),
     mkT 0 1 1 1 0 6378002430773965730521778446585739009983467628733681077927274454683326719139581769046585458448191294424755515056436068537461109710272, mkT 0 2 0 0 0 (-11181768796896555354874057738249465270075562296995518962992359315504572621365280470244708455008821057470755577477049690572579997725618 : ℤ), mkT 0 2 0 0 1 (-57682027923957473120650921512627898013209844310911452688800641145929090510307040889885323257508061654098005763743998642310778119716240 : ℤ),
     mkT 0 2 0 0 2 (-18719174437976451687455460212973997347472373080605051399370992638138202429120921583289836266827749221187650286469506619887299310022601 : ℤ), mkT 0 2 0 1 0 (-4540503341122957933451876701636740078320332381975014434812671213286803978863502366065482460399142607631695575134826877020319815622800 : ℤ), mkT 0 2 0 1 1 58720931444935287527827230243692121348274596849747372317004768116548273455686860780995644303651968546302219704258074393920523093205496,
     mkT 0 2 1 0 0 2703223584705558937859905983199794601616495914733757222122014598251968813294819298042770380216688473058563848645679247791345441697720, mkT 0 2 1 0 1 15051267202533912330351493948436725028800712282682940684192518007697673616984959269567050054612371506603555394442251982832228332859952, mkT 0 3 0 0 0 33893237993354809252917562659952847988117453255693162977362933872580323441302188223631447759867004222293510990566272137949446118645455,
     mkT 0 3 0 0 1 23567356767758990140108055958388925042625136542554115757085976736442708181322574305694683203838393640780505831296559620673945287850234, mkT 0 3 0 1 0 (-12293507928715398056807298776052497579631225311650599712018568550173624862204925739105281827421132072880551541913330263694660162406248 : ℤ), mkT 0 3 1 0 0 (-25595507394680107301577559113740226773431961501469531750811455638474287298591919692486932032868599411597782965193902549796372591434980 : ℤ),
     mkT 0 4 0 0 0 (-7003474525188494349216279862116154439031472756705573138119768489567093711607623834962969595733814496549099405697559331766944069766416 : ℤ), mkT 1 0 0 0 0 (-1923594320138703583674115673834956000441491610294225855042123855607200615998202132154093032471129935915668201566544033520357308688333 : ℤ), mkT 1 0 0 0 1 61432713664148976163003290230392397640140732674602550312329158141338859935435468620912748449870156077771230382090122962111541505459724,
     mkT 1 0 0 0 2 (-75104452697530393647439047546389250586414859050938005275377761416975381834461604134460884765032746033965291052528595324027964434661930 : ℤ) ] : SPoly5) ++
  ([ mkT 1 0 0 1 0 26899774367435401063654194451062975214604360494479785846946480209116407980003000333366042199659151402957127574977774771425311035877784, mkT 1 0 0 1 1 (-12771455668675705705988219994864386476988524444631577511083072307583617344379579251318867898146432538497774742598609084867943974473272 : ℤ), mkT 1 0 0 1 2 22780357146459380782724672442268933115415417765230242620068383791657451156982448698001567380145291393114739346431604978001364991568096,
     mkT 1 0 1 0 0 15141101291087354758463649196118697541627308988715782208412415202136486709525639090362055498450160107592537399688664156086874782962064, mkT 1 0 1 0 1 14917703234583447933118211750799110116257125244024146327235005392976086808994643211896130703029841104948378262734843954558374846647648, mkT 1 0 1 1 0 (-31710523266928426928876278408707506596802907818953130300100692514206390537589579989236911456712907453366557318822015744217676744270720 : ℤ),
     mkT 1 1 0 0 0 (-22165447171754335933677645783868465495788049454430798031106544516147526145684381984855404187665474766115362712197209045064870622988182 : ℤ), mkT 1 1 0 0 1 (-46784341436872428410813128771427795401337718258037808153885913063462096268193735837470909531495425981042535684518972841521954064019358 : ℤ), mkT 1 1 0 0 2 6990586417241046521476944693822143945179339083415750454683080076957897486728594688688355275710646406505520213656279040856884101265907,
     mkT 1 1 0 1 0 (-60755648275211982865470158504706188817912345432118499163602366708626666069524924916565770958623491420660137009199420659326110779000640 : ℤ), mkT 1 1 1 0 0 3889235732242969534140661300069972382132405856564625997954726790816113785048075527866715472059039891449466914316443887031934025282080, mkT 1 1 1 0 1 19051783577450240329060055352853439948249856405474120838308974420088768899937936146447280261736664324381788788726745050769127830060644,
     mkT 1 2 0 0 0 50663511380841648354282307029943882888223724961985656909517176797184890838670343621442042782741702477475371233313494864373663090367815, mkT 1 2 0 0 1 7303208963405724281648211946282659074044577077426009652933118747696627139527070538567514598056618811314593525025377645671504130653578, mkT 1 2 0 0 2 (-12987619312774174903001237908304619948888676168881766502122961889823860936804754733831060143584373721981620884580607430716295756930036 : ℤ),
     mkT 1 2 0 1 0 869519216644185231337168582732134589907174321276782657989232760164562856476927059004545798387287383349472021026755386841784930708792, mkT 1 2 1 0 0 (-22218433827235402289812374309415677906298413786207826064644442213805219927959558952189182441574607647733399361984154891372970758162024 : ℤ), mkT 1 3 0 0 0 (-8751485175517077156782852585522988406228338809045384497107153825586051294347668748390175002481612303514812066427963386590382531276848 : ℤ),
     mkT 1 3 0 0 1 29223409559286355502295853703303211515546825673865060710448373788838285309768933823827518291606281695343845942676534158211789163680741, mkT 1 4 0 0 0 261802339060689286244556028981741137852474303766297746716719778137807524973606044351548266925772443170374880557788062652032727877120, mkT 2 0 0 0 0 (-2986107259025634049954771273658892004063281616815303635408528947352698376438561235220432765439044122542771435481563009427509978416170 : ℤ),
     mkT 2 0 0 0 1 (-56437939543254418899715557708668518898388439013147477415560900071206766018197631445811355094382665224290298787821617586597377109546452 : ℤ), mkT 2 0 0 0 2 11578970415324250761785267730216065602740822694204616249660437960659398126994533020973085956371323360425010186135715634185431161770443, mkT 2 0 0 1 0 (-45977179397132661864228959587184819296388246554932833520850280626236385170851228443196209569309407908638672878924383840880386782854136 : ℤ),
     mkT 2 0 0 1 1 6132546097679107335513055097087178171622432722916754086802005568961272039208570484694172253113703835751300938619526212615378562184952, mkT 2 1 0 0 0 29937483974415242151010177181372294177933840477313110672226321482651332348614026813704889664542902125381570218880167916465296611089771, mkT 2 1 0 0 1 16251177864355474484787280227876892813795072076727580903923603115833396855266694996884055992724195446101271363331419042143431770361426,
     mkT 2 1 0 1 0 (-5337313344339187723548764113220596172905881867812357827861625501945536876143006534200620231349236336914773552665373461167541210697532 : ℤ), mkT 2 1 1 0 0 (-5425506902008563314765513195198632764099846251687964025838414347479985481034834401314656067581673709041931633147102537539569714880248 : ℤ), mkT 2 2 0 0 0 (-17349090680522258516446344519397905947897878522193210350764875873234574565472623362286982556010121941332365420871875072781277090471632 : ℤ),
     mkT 2 2 0 0 1 24909361639028159211433570221468899794821076513525931441202837270122449242527985371201602369747640340983975406390482645021489219447805, mkT 2 3 0 0 0 4401867288740875119337335592896372631057505394778750812087861654197866090017593515899737593271390332957441263191245915769213834271888, mkT 3 0 0 0 0 207916608854402814688873698265591526288443723595284079014054963288362715588102745386496988791997426821073271076089561769056267889859,
     mkT 3 0 0 0 1 (-12865522683693611957539186366906739558600914104671795832956042178510442363327258912192317729301470400472233540150795149094923513078270 : ℤ), mkT 3 0 0 1 0 (-2661657113783674410152986294647701568166822088290693758286651077734376503898328117574074047078686505565477952337511970295666066750720 : ℤ), mkT 3 1 0 0 0 (-4546992662327784656160816185842692415933247525835803448611591008434286964572148080098397236946812875511929804159878910033889608236872 : ℤ),
     mkT 3 1 0 0 1 3859656805108083587261755910072021867580274231401538749886812653553132708998177673657695318790441120141670062045238544728477053923481, mkT 3 2 0 0 0 327252923825861607805695036227176422315592879707872183395899722672259406217007555439435333657215553962968600697235078315040909846400 ] : SPoly5)
private def spQdiag_0 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-4888190415321905809772607957862012704316001208538849171262848083374091040620962148457676 : ℤ), mkT 0 0 0 0 1 (-20222228629954760742654311761739667116006191202700826065101573384394746454803103757103343 : ℤ), mkT 0 0 0 0 2 34383469371769733959461704654132729132854831358846888296838346599124250764858492989935743,
     mkT 0 0 0 0 3 (-34365271689517832025273651021036555487922795318364327026116401570247017982348940860696644 : ℤ), mkT 0 0 0 0 4 (-76926410561143944313053788226998642956783466154529811891472006990097002346182379148589132 : ℤ), mkT 0 0 0 0 5 (-4702410330361283184870816546376446437998431932996051683268988629875994969808523627122432 : ℤ),
     mkT 0 0 0 0 6 12168802228091016969989684273351661204823288409702655214539512160213757671529064486027328, mkT 0 0 1 0 0 21315296556510921181847162858348616045451298385979141267016621251821846843599963335241364, mkT 0 0 1 0 1 (-27084834582640533730662223509146509186955787823025794700402691917767697564310304202669739 : ℤ),
     mkT 0 0 1 0 2 (-178912827521187432549980031864980868075290559535244462865121935256248729001098403960020909 : ℤ), mkT 0 0 1 0 3 (-147459618213155389328048391970253463316607508520783940256213668549694500716419111833331588 : ℤ), mkT 0 0 1 0 4 (-28533198965293461091990832086847755369623039250014110127444727675656164376989907789020412 : ℤ),
     mkT 0 0 1 0 5 1640210826636144777726465787807348429404936178457995888994414347653972471772210232391360, mkT 0 0 2 0 0 (-24673226827789626870191608906352116404265862575804428762455587032638207260875971074005276 : ℤ), mkT 0 0 2 0 1 27777859469239281579255988750373161757813137895995388972483747622234274672768787252887758,
     mkT 0 0 2 0 2 (-33952617939080796223885031752761986137086772003857942790601895898077400556000851339616190 : ℤ), mkT 0 0 2 0 3 (-4571051946621854752476144188263700619105553561603511286914884070927129923694703438832608 : ℤ), mkT 0 0 2 0 4 4056267409363672323329894757783887068274429469900885071513170720071252557176354828675776,
     mkT 1 0 0 0 0 37293683658815753951482882686120277348484295746917701310887777722080070388949755558708172, mkT 1 0 0 0 1 (-36643173382872791686779592582584632360007817609370189617377078333361131522630248983264572 : ℤ), mkT 1 0 0 0 2 69770312228599856172875777249970955380276942225500118321887485168249373540160660345678918,
     mkT 1 0 0 0 3 324723725743961622021415169030155396651881455935795980055387683249381591428050137127872216, mkT 1 0 0 0 4 66915815766410293991877322346060527781544308548894665350968331379764311247990302498775184, mkT 1 0 0 0 5 (-69946733608412998500466439571461970194930919602025298093680164613039369034459986482695392 : ℤ),
     mkT 1 0 1 0 0 (-47783155450800282998967661991659820943017079779590156713037571914452456261199643818018872 : ℤ), mkT 1 0 1 0 1 291614315868588829377147550207778951937943936018440146964906617678805985637900450174036337, mkT 1 0 1 0 2 253175063933951869973142000359140288901551937359370582135369567231508098252777297273922873,
     mkT 1 0 1 0 3 (-43478985566675118207167292708344618570037648418673969993981908851819002416334525806839912 : ℤ), mkT 1 0 1 0 4 (-7015328920351178789176300666677109449850042093963656848010075467193515464831545251483304 : ℤ), mkT 1 0 2 0 0 22952770428567254477593500646398826082525839343085074334086869240986742335181632730701426,
     mkT 1 0 2 0 1 23914331962391800076585474790369322574104798531436597288912529948816741553656472931383704, mkT 1 0 2 0 2 77115092444827128500449488633587052657023174900496005795552553790898411941242236294332620, mkT 1 0 2 0 3 (-4898039469425915698472134438795042000721382404728338819088466478715533241605285771090048 : ℤ),
     mkT 2 0 0 0 0 (-35249496055134075013071673880890499735377229382009747178930152635599517050372501214097392 : ℤ), mkT 2 0 0 0 1 67219826701412845271936024483721831331391450295167031604948995369989200520470019622075696, mkT 2 0 0 0 2 (-519456725400389205085814942209471395930973585307797314693378449077635501941462018986598946 : ℤ),
     mkT 2 0 0 0 3 (-211022117829577672964948175626066358452163139398552247699934177150471582665485151964066208 : ℤ), mkT 2 0 0 0 4 159369229077740638103980237161901774407102398992580499635239611311234963481799054237810428, mkT 2 0 0 0 5 8320815558617648745418705806082992984727263533891674382898648023971580983784101432893312,
     mkT 2 0 1 0 0 (-27276042364416077004110229162844369255696451923137165599639503696567310519476950643239780 : ℤ) ] : SPoly5) ++
  ([ mkT 2 0 1 0 1 (-233459594932763399656910887216909912418407032949567107172972404238674159473250889854142272 : ℤ), mkT 2 0 1 0 2 134086212510723318031016485297595023239324551338733458800950509340725409749855763231341512, mkT 2 0 1 0 3 (-8189381909744329813797776700592107517509749519653660284146852697109589174702705718213276 : ℤ),
     mkT 2 0 1 0 4 (-3391721673651170808227227468358766930805207311882784356170592526041607361271820444837848 : ℤ), mkT 2 0 2 0 0 (-37946488059287084434892858159218643522368975211473896382977641418626555337315598885539450 : ℤ), mkT 2 0 2 0 1 (-99539801846647611597166376254419264126567501686037213416679941384352727366616782039386441 : ℤ),
     mkT 2 0 2 0 2 (-19527480341796288917908716727446087323532934850259452111680859117267726204997332266928733 : ℤ), mkT 2 0 2 0 3 3274563757462874752675337054943956328704854727707213221242420072637752184716662571095608, mkT 3 0 0 0 0 (-41295471691047784934859719298312636250947804544303532679452458402311004160631947505033392 : ℤ),
     mkT 3 0 0 0 1 196722972727758419472330507406870156085579431081610771770172577516708164720109886117178418, mkT 3 0 0 0 2 241980257271807403770702059592847401444471262140886989466004020909013644299611805809233128, mkT 3 0 0 0 3 (-114153416719539308102344257731751099171186959981895518748983087957989578787114541351222520 : ℤ),
     mkT 3 0 0 0 4 (-31368417331009849590488499442699308166991040282108702519310064039428088577892316229799920 : ℤ), mkT 3 0 1 0 0 64839033913691420760121598881104744614392608772262028938016050139029430655781095580632536, mkT 3 0 1 0 1 19829485494923895516733773593087362374765145251431899489577909110194774015528858668419725,
     mkT 3 0 1 0 2 (-110217065859834154786302293928284684693649897612909375110039130337275662443102290616030923 : ℤ), mkT 3 0 1 0 3 17526898760385181063017649805869397066300554442504651174654242505807384176933770310929072, mkT 3 0 2 0 0 (-12726791770432571174454877417847821435530371881271806891798065955984200989617037051053086 : ℤ),
     mkT 3 0 2 0 1 38772321127854773660836136202469809303008343135456310383492990361972492118682449862128667, mkT 3 0 2 0 2 4285888813118331569613150972577778640454138236500349547637836887331875475380638865501921, mkT 4 0 0 0 0 74359066165491737375660220595487172764007883097623941170982739698467297206864563464465620,
     mkT 4 0 0 0 1 (-113648834341630786787852387486741113439038880486252826850535506749612648826063755523556757 : ℤ), mkT 4 0 0 0 2 14912831251860206176070698894580488034325040957414751174851197409952804296951000352913603, mkT 4 0 0 0 3 41202912301940213646667285061230004459664902902125160906104506975403591801321485418442644,
     mkT 4 0 1 0 0 (-87802646845857823162446383226846951649183867083607272452775538583605168491216537971918382 : ℤ), mkT 4 0 1 0 1 123309919519721179846127733379921016067530354787766048359763200454101573203657071377918615, mkT 4 0 1 0 2 11317931763529118600317243829015463133184054478845402473964572682720469101206575067307349,
     mkT 4 0 2 0 0 33625163313528581257108268379314700221461785901415065050729692389230105699631427785396998, mkT 4 0 2 0 1 (-35594712836016969039582456624629790121415205457400716684553440479544982678873707787072454 : ℤ), mkT 5 0 0 0 0 (-63119503135430122160429329631891610663693507811976342486738699272185587638810717876258964 : ℤ),
     mkT 5 0 0 0 1 14068098726325292027245385239516863710582177554675476742945077212768591900633910720391386, mkT 5 0 0 0 2 (-3919701110238341296588546253770019105737149849248103792557741968499600645590361895803694 : ℤ), mkT 5 0 1 0 0 62032744753946389192800586210171294202120422878439451539833540087770223742468518474911814,
     mkT 5 0 1 0 1 (-67946892616952497828366847546989417495782143133376150142865837766237892301809573280224610 : ℤ), mkT 5 0 2 0 0 12179652625584909588732617354960385342345423702521734968815645038311141685217718513192996, mkT 6 0 0 0 0 26555950849815562405149694905024011062419471857915765334127042533244770252046528818330888,
     mkT 6 0 0 0 1 (-15383628021646416048835152739725573789484376811251444241070752821123562903428592348708444 : ℤ), mkT 6 0 1 0 0 17708967427545846019720031420634584712182418943783532255599937208700672176176375998050540, mkT 7 0 0 0 0 6343960622810834185840532582325298179422892244371063700386598439678062042575280902342744 ] : SPoly5)
private def spQdiag_1 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-17699815020733876524568512390280850673989250824637471456160237418388213191280383178870600 : ℤ), mkT 0 0 0 0 1 13443429391105080513404571498969887701422693234429822488989195900489297957350714282360261, mkT 0 0 0 0 2 (-50037036477952243117227470392153541753215744197063179207351117361643208837905812275583357 : ℤ),
     mkT 0 0 0 0 3 (-69887023809671295501508525964557209313737226334364505682842260841193128535940411282900744 : ℤ), mkT 0 0 0 0 4 (-9407853902505935078742348021270561817215334621640019701404951225447625137313607291453096 : ℤ), mkT 0 0 0 0 5 468631664753184222207561653659242408401410336702284539712689813615420706220631494968960,
     mkT 0 0 1 0 0 24673226827789626870191608906352116404265862575804428762455587032638207260875971074005276, mkT 0 0 1 0 1 (-27777859469239281579255988750373161757813137895995388972483747622234274672768787252887758 : ℤ), mkT 0 0 1 0 2 33952617939080796223885031752761986137086772003857942790601895898077400556000851339616190,
     mkT 0 0 1 0 3 4571051946621854752476144188263700619105553561603511286914884070927129923694703438832608, mkT 0 0 1 0 4 (-4056267409363672323329894757783887068274429469900885071513170720071252557176354828675776 : ℤ), mkT 1 0 0 0 0 40942225451513848566168593836253151612885221334383510251520746017504485636906788622394852,
     mkT 1 0 0 0 1 87583905102674297018109643850290208341009008764608898870603229248262172192967518773619581, mkT 1 0 0 0 2 274786952386934155640767874773888068893191700026451138352314379862499336794864939375742361, mkT 1 0 0 0 3 63382703200925612197879839669640484080574417912443530735891435605066011368015680022580704,
     mkT 1 0 0 0 4 9671501052913103874672707290839582791252203374664516002238823066095004931119196409452504, mkT 1 0 1 0 0 (-23032481881494724088908855591645316051267407684999823250879621469470229054951539183978210 : ℤ), mkT 1 0 1 0 1 (-23341323940904482816030430736909286616911181775364262958130142833944169244954558444296308 : ℤ),
     mkT 1 0 1 0 2 (-82055638173153744770141889494212005095341504158069509849974375207581316704567737716918308 : ℤ), mkT 1 0 1 0 3 3324545097321358518142436260079130521463577795302561135716366434490226513647148214192260, mkT 2 0 0 0 0 (-36922827652372488138550196118349795238463558555941756518523159219209727995370434791104976 : ℤ),
     mkT 2 0 0 0 1 (-256409516426050769135320480809626560474902699066615705717236279283988981636597113795583239 : ℤ), mkT 2 0 0 0 2 (-240628969039032384990553462479661910555163885970960566356273919730152845947833736819644741 : ℤ), mkT 2 0 0 0 3 (-52911570983284415489514142953074224979510171928245756871677311639288167329650775394771912 : ℤ),
     mkT 2 0 0 0 4 6240611668963236559064029354562244738545447650418755787173986017978685737838076074669984, mkT 2 0 1 0 0 37946488059287084434892858159218643522368975211473896382977641418626555337315598885539450, mkT 2 0 1 0 1 99539801846647611597166376254419264126567501686037213416679941384352727366616782039386441,
     mkT 2 0 1 0 2 19527480341796288917908716727446087323532934850259452111680859117267726204997332266928733, mkT 2 0 1 0 3 (-3274563757462874752675337054943956328704854727707213221242420072637752184716662571095608 : ℤ), mkT 3 0 0 0 0 20757272089261510283641858745320553815754502732624318108777810985747173742371548922623076,
     mkT 3 0 0 0 1 195731228630138794244759846427146207740614539593807562461272555581145402635733797801423295, mkT 3 0 0 0 2 158530841837560517007103011865110672181693907345785023914562010771599771421733850805848015, mkT 3 0 0 0 3 (-19018662172912696455507390925889643209432214535426427473121112884857738515459537980117256 : ℤ),
     mkT 3 0 1 0 0 12726791770432571174454877417847821435530371881271806891798065955984200989617037051053086, mkT 3 0 1 0 1 (-38772321127854773660836136202469809303008343135456310383492990361972492118682449862128667 : ℤ), mkT 3 0 1 0 2 (-4285888813118331569613150972577778640454138236500349547637836887331875475380638865501921 : ℤ),
     mkT 4 0 0 0 0 21863592315475793621785229773720590897464601201233158081104341523683499506636931028722624, mkT 4 0 0 0 1 (-135142454743151020682283843416703497239217226243038661857512606084285322158109218197267222 : ℤ), mkT 4 0 0 0 2 (-14500497173513816178113180331408754203767718820623874572172119011888744239855203123132582 : ℤ),
     mkT 4 0 1 0 0 (-33625163313528581257108268379314700221461785901415065050729692389230105699631427785396998 : ℤ) ] : SPoly5) ++
  ([ mkT 4 0 1 0 1 35594712836016969039582456624629790121415205457400716684553440479544982678873707787072454, mkT 5 0 0 0 0 (-20967194918634158112930204231036154615056829637072161939128290911082092553455922866451832 : ℤ), mkT 5 0 0 0 1 38245140532697429063402941440532805715234485572852289363495719590806694602252943237173484,
     mkT 5 0 1 0 0 (-12179652625584909588732617354960385342345423702521734968815645038311141685217718513192996 : ℤ), mkT 6 0 0 0 0 (-7973252264510629695546769615627495798594686250589596527591210978255125145808527737313144 : ℤ) ] : SPoly5)
private def spQdiag_2 : SPoly5 :=
  ([ mkT 0 0 0 0 0 14069865670271803649215355868038060508178943679791957842634889919553556215777123121895808, mkT 0 0 0 0 1 (-8928879436830249240846012260639003550921675252530030484296220468438798778253051850178320 : ℤ), mkT 0 0 0 0 2 19092310207865688819115133562550551445411753583951942607538388489446167601573339442559696,
     mkT 0 0 0 0 3 (-26363913932804969027010615170997081330890445389936599037760049003400148204450366442706304 : ℤ), mkT 0 0 0 0 4 (-312421109835456148138374435772828272267606891134856359808459875743613804147087663312640 : ℤ), mkT 0 0 1 0 0 (-15396820201297153385581624850152899049997668221674311160135317342053668577940329136476864 : ℤ),
     mkT 0 0 1 0 1 73923343629440416318933079080610977454563065707239657021791719764148195999566097478699408, mkT 0 0 1 0 2 92560181142759199818469155862840721045170252223335930279272528502715574382453846681963632, mkT 0 0 1 0 3 17776039778392768864513105559052656217273466311114600738780638753281779893048850636660240,
     mkT 0 0 1 0 4 (-937263329506368444415123307318484816802820673404569079425379627230841412441262989937920 : ℤ), mkT 1 0 0 0 0 (-24839013758233843206605478595127541374577137162926261934575618537855124601340874524997104 : ℤ), mkT 1 0 0 0 1 (-33048729695512971382680908764514495346471049883720919808615838218318213093156259968245168 : ℤ),
     mkT 1 0 0 0 2 79030652049216224826063359865756213037809137797311886434411728738706055788221718021165504, mkT 1 0 0 0 3 115452579174573445270887421413365574049252579111133548892813678539639892127789060875823648, mkT 1 0 0 0 4 34144984062264087528429494806868979113126691759039709976771437942360077199914397543954704,
     mkT 1 0 1 0 0 (-43495499943453273886266831925640047394289347357308018906277110026305271104383121385892416 : ℤ), mkT 1 0 1 0 1 (-178606118611657309262052688371514344057213957407427251386128849427722064191433450998096384 : ℤ), mkT 1 0 1 0 2 (-7379701274545859388755351200336492947592794479526925803747138479969956216051965002729568 : ℤ),
     mkT 1 0 1 0 3 (-439388983101329184753158136390108739406230782437902399042445363721877131813417193522896 : ℤ), mkT 2 0 0 0 0 (-12820721555950413644653459209344203726753352401337054718470113582476604832073753079943576 : ℤ), mkT 2 0 0 0 1 (-10159572457053007973216507405487509076700792443606674427595632248632164710247667209829800 : ℤ),
     mkT 2 0 0 0 2 (-327231952531922600473127291292183120291894515598112260705154975386628362467284677936556776 : ℤ), mkT 2 0 0 0 3 (-173089030297112156363961703258186433323475833281570866684820137595709380627265766453550864 : ℤ), mkT 2 0 0 0 4 5771980004210052336856467700903002330144037313716471247461296204363265031617444579701024,
     mkT 2 0 1 0 0 41871168630380655233746083197410619497673978954816594790297839357912793020876912240950560, mkT 3 0 0 0 0 22682469604117004105194569314185145470070694260846582074023539648306226882978023582416216, mkT 3 0 0 0 1 153135366824486104707857836269446429163576158782294225666411895437294797770602868594474760,
     mkT 3 0 0 0 2 322799268963353134083016698125349974258475316532505289692062846593251012236553022790553432, mkT 3 0 0 0 3 (-583295668742709264799019704199362190374169334993693496997741514515306000333004249619440 : ℤ), mkT 4 0 0 0 0 (-8176514399642532754197812685028685119568241808724229111805844558592819634596843032314032 : ℤ),
     mkT 4 0 0 0 1 (-130555189713730005556518740148323046527769437452753171827978949459151592556148272809139512 : ℤ), mkT 4 0 0 0 2 (-38666717003550704321206479366361999503019075461491454414726393419363623013974339034035944 : ℤ), mkT 4 0 1 0 0 1469965333739962926693194689505078539950571889639914629360033720308347841541150461427840,
     mkT 5 0 0 0 0 10544535435977082210355195370469034846469247929201955836000164430477046670599551932022928, mkT 5 0 0 0 1 19905689920580406941725512606319946909965378262101535122910407967101664415445967830171320, mkT 6 0 0 0 0 (-1580452924184469944059023048520166142626595266965790565553761745037406666232151966698560 : ℤ) ] : SPoly5)
private def spQdiag_3 : SPoly5 :=
  ([ mkT 0 0 0 0 0 (-947254024070604183356655332382281294623966751120622778311706386485656702635381295458306 : ℤ), mkT 0 0 0 0 1 878322455668906832709824879210631896061742181241574556798031004604244300860147933565492, mkT 0 0 0 0 2 (-4648075107020994987631486812371877502980146136156098170778289740628442070099352330750876 : ℤ),
     mkT 0 0 0 0 3 (-17922273865714060778675300639903961837856049504515483168198674580023057363826872382802040 : ℤ), mkT 0 0 0 0 4 (-8458140738107157845072780092774037710214771216976213404240744516654115848941827470160516 : ℤ), mkT 0 0 1 0 0 79711452927469611315354945246489968741568341914748916792752228483486719769906453276784,
     mkT 0 0 1 0 1 (-573008021487317260555044053460035957193616756072334330782387114872572308701914487087396 : ℤ), mkT 0 0 1 0 2 4940545728326616269692400860624952438318329257573504054421821416682904763325501422585688, mkT 0 0 1 0 3 1573494372104557180329698178715911479257804609425777683372100044225306727958137556897788,
     mkT 1 0 0 0 0 1376542755186957225967493237879368762824886322321684168882261690988193021041447065839632, mkT 1 0 0 0 1 4543143811054676966060477407950639516094086632883521719337509387599413311416296712848508, mkT 1 0 0 0 2 53588442450988463781539604235072502880238050568734366812702558222850468910865055853743474,
     mkT 1 0 0 0 3 38363261518406945743590558976506656393555569562348875681733078608924291002803748090440508, mkT 1 0 0 0 4 (-1442995001052513084214116925225750582536009328429117811865324051090816257904361144925256 : ℤ), mkT 2 0 0 0 0 25810516250945642598699590576648000694073765658494734113309528812075963239742007954688,
     mkT 2 0 0 0 1 (-32548206947144127796970452822844607183542619106766691834825640468834593431729368596779808 : ℤ), mkT 2 0 0 0 2 (-70164711988310933674782560121449599824991361224398441191302550452574989991067236265241230 : ℤ), mkT 2 0 0 0 3 704927528328712381305720843401631143172447166008510068156658364595002037088143359874772,
     mkT 3 0 0 0 0 511423585249697072936678015138701238535591952119167672649577573247052815701814613111618, mkT 3 0 0 0 1 35432530071697374898738405979655933719334692686572210403664506628280797536709105547573816, mkT 3 0 0 0 2 7468454223103029147409087474971069711037802578278821645845383216500150614029266921327154,
     mkT 4 0 0 0 0 (-1175554312645402236478115780576026441560808271318440949663624527558456498663535959856892 : ℤ), mkT 4 0 0 0 1 (-5892960751761900274618550518173178340867547896876855905183322304113784979317077744021328 : ℤ), mkT 5 0 0 0 0 238989461939748874519563515695678618831833174867927296766868227403072892538144560313840 ] : SPoly5)

private def altComb (q1 q2 q3 q4 : SPoly5) : SPoly5 :=
  sAdd
    (sAdd
      (sAdd (sMul q1 spF1_2b) (sNeg (sSwap (sMul q1 spF1_2b))))
      (sAdd (sMul q2 spP42_2b) (sNeg (sSwap (sMul q2 spP42_2b)))))
    (sAdd
      (sMul q3 spF5_2b)
      (sAdd (sMul q4 spF6_2b) (sNeg (sSwap (sMul q4 spF6_2b)))))

private lemma eval5_altComb {K : Type*} [CommRing K]
    (lam nu a b d : K) (q1 q2 q3 q4 : SPoly5)
    (h1 : eval5 (lam, nu, a, b, d) spF1_2b = 0)
    (h2 : eval5 (nu, lam, b, a, d) spF1_2b = 0)
    (h3 : eval5 (lam, nu, a, b, d) spP42_2b = 0)
    (h4 : eval5 (nu, lam, b, a, d) spP42_2b = 0)
    (h5 : eval5 (lam, nu, a, b, d) spF5_2b = 0)
    (h6 : eval5 (lam, nu, a, b, d) spF6_2b = 0)
    (h7 : eval5 (nu, lam, b, a, d) spF6_2b = 0) :
    eval5 (lam, nu, a, b, d) (altComb q1 q2 q3 q4) = 0 := by
  dsimp [altComb]
  simp only [eval5_sAdd, eval5_sNeg, eval5_sSwap, eval5_sMul,
    h1, h2, h3, h4, h5, h6, h7, mul_zero, neg_zero, add_zero]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma cert2b_alt2_identity :
    altComb spQalt2_0 spQalt2_1 spQalt2_2 spQalt2_3 =
      [ mkT 0 0 1 2 0 (-434957029678189313358234835990900632933529208071419886538888205409788879758503611815517221880572381558475227025500591516729081700960 : ℤ), mkT 0 0 2 1 0 (434957029678189313358234835990900632933529208071419886538888205409788879758503611815517221880572381558475227025500591516729081700960 : ℤ) ] := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma cert2b_alt1_identity :
    altComb spQalt1_0 spQalt1_1 spQalt1_2 spQalt1_3 =
      [ mkT 0 0 0 1 0 (9786533167759259550560283809795264241004407181606947447124984621720249794566331265849137492312878585065692608073763309126404338271600 : ℤ), mkT 0 0 1 0 0 (-9786533167759259550560283809795264241004407181606947447124984621720249794566331265849137492312878585065692608073763309126404338271600 : ℤ),
        mkT 0 1 1 0 0 (9786533167759259550560283809795264241004407181606947447124984621720249794566331265849137492312878585065692608073763309126404338271600 : ℤ), mkT 1 0 0 1 0 (-9786533167759259550560283809795264241004407181606947447124984621720249794566331265849137492312878585065692608073763309126404338271600 : ℤ) ] := by
  decide

set_option maxRecDepth 8192 in
private lemma cert2b_diag_identity :
    sAdd
      (sAdd (sMul spQdiag_0 (sDiag spF1_2b)) (sMul spQdiag_1 (sDiag spP42_2b)))
      (sAdd (sMul spQdiag_2 (sDiag spF5_2b)) (sMul spQdiag_3 (sDiag spF6_2b))) =
      [ mkT 0 0 2 0 0 (7754484785850774138450468881780293367175591918619221205389728689809047333398068231271560 : ℤ) ] := by
  decide

private lemma mix_geom_step {K : Type*} [Field K] {e : Entry K} {lam : K}
    (hstep : ∀ j₁ : Fin 3, ∀ j₂ : Fin 4,
      e ⟨j₁.val + 2, by omega⟩ j₂.succ = lam * e ⟨j₁.val + 1, by omega⟩ j₂.succ)
    (i : Fin 4) (j₂ : Fin 4) :
    e i.succ j₂.succ = e 1 j₂.succ * lam ^ i.val := by
  have s0 : e 2 j₂.succ = lam * e 1 j₂.succ := hstep 0 j₂
  have s1 : e 3 j₂.succ = lam * e 2 j₂.succ := hstep 1 j₂
  have s2 : e 4 j₂.succ = lam * e 3 j₂.succ := hstep 2 j₂
  fin_cases i
  · change e 1 j₂.succ = e 1 j₂.succ * lam ^ 0; ring
  · change e 2 j₂.succ = e 1 j₂.succ * lam ^ 1; rw [s0]; ring
  · change e 3 j₂.succ = e 1 j₂.succ * lam ^ 2; rw [s1, s0]; ring
  · change e 4 j₂.succ = e 1 j₂.succ * lam ^ 3; rw [s2, s1, s0]; ring

private lemma extract_kernel_params {K : Type*} [Field K] [CharZero K]
    {u : K} {e : Entry K} {w : Fin 4 → K}
    (hmix : hasMix e)
    (hw : w ∈ LinearMap.ker (kernelMatrix u e).transpose.mulVecLin)
    (hw1 : w 1 ≠ 0) :
    let lam := -w 0 / w 1
    let a := w 3 / w 1
    e 2 0 = lam * e 1 0 + a ∧
    e 3 0 = lam * (lam * e 1 0 + (3 / 2 : K) * a) ∧
    e 4 0 = lam ^ 2 * (lam * e 1 0 + (3 / 2 : K) * a) ∧
    a ^ 2 = 12 * u ∧
    (∀ i j : Fin 4, e i.succ j.succ = e 1 j.succ * lam ^ i.val) := by
  rcases (mem_ker_kernelMatrix_transpose_iff u e w).mp hw with
    ⟨⟨k0, k1, k2, k3, _, _⟩, hm1, hm2⟩
  intro lam a
  have hw0 : w 0 = -lam * w 1 := by dsimp [lam]; field_simp [hw1]
  have hw3 : w 3 = a * w 1 := by dsimp [a]; field_simp [hw1]
  have hstep : ∀ j₁ : Fin 3, ∀ j₂ : Fin 4,
      e ⟨j₁.val + 2, by omega⟩ j₂.succ = lam * e ⟨j₁.val + 1, by omega⟩ j₂.succ := by
    intro j₁ j₂
    have h := hm1 j₁ j₂
    rw [hw0] at h
    apply mul_right_cancel₀ hw1
    linear_combination h
  have hpow : ∀ i j : Fin 4, e i.succ j.succ = e 1 j.succ * lam ^ i.val :=
    mix_geom_step hstep
  have hex_j2 : ∃ j₂ : Fin 4, e 1 j₂.succ ≠ 0 := by
    by_contra hall
    have hall' : ∀ j₂ : Fin 4, e 1 j₂.succ = 0 := fun j₂ => by_contra fun h => hall ⟨j₂, h⟩
    rcases hmix with ⟨i, j, hij⟩
    exact hij (by rw [hpow i j, hall' j, zero_mul])
  obtain ⟨j₂, hj₂⟩ := hex_j2
  have hw2 : w 2 = -a * lam * w 1 := by
    have h : e 1 j₂.succ * w 2 + e 2 j₂.succ * w 3 = 0 := hm2 0 j₂
    have he21 : e 2 j₂.succ = e 1 j₂.succ * lam := by simpa using hpow 1 j₂
    rw [he21, hw3] at h
    have hfac : e 1 j₂.succ * (w 2 + a * lam * w 1) = 0 := by linear_combination h
    have hz := (mul_eq_zero.mp hfac).resolve_left hj₂
    linear_combination hz
  have he20 : e 2 0 = lam * e 1 0 + a := by
    rw [hw0, hw3] at k0
    apply mul_right_cancel₀ hw1
    linear_combination k0
  have he30 : e 3 0 = lam * (lam * e 1 0 + (3 / 2 : K) * a) := by
    rw [hw0, hw2, he20] at k1
    apply mul_right_cancel₀ hw1
    linear_combination k1
  have he40 : e 4 0 = lam ^ 2 * (lam * e 1 0 + (3 / 2 : K) * a) := by
    rw [hw0, he30] at k2
    apply mul_right_cancel₀ hw1
    linear_combination k2
  have ha2 : a ^ 2 = 12 * u := by
    rw [hw2, hw3, he20] at k3
    apply mul_right_cancel₀ hw1
    linear_combination k3
  exact ⟨he20, he30, he40, ha2, hpow⟩

private lemma case2B_s1_impossible {K : Type*} [Field K] [CharZero K]
    {u' v' : K} {e' : Entry K} {lam' nu' a' b' d : K}
    (ha'_ne : a' ≠ 0) (hb'_ne : b' ≠ 0)
    (hu'_a : u' = a' ^ 2 / 12) (hv'_b : v' = b' ^ 2 / 12)
    (c10 : e' 1 0 = 1) (c20 : e' 2 0 = lam' + a')
    (c30 : e' 3 0 = lam' * (lam' + (3 / 2 : K) * a'))
    (c40 : e' 4 0 = lam' ^ 2 * (lam' + (3 / 2 : K) * a'))
    (c01 : e' 0 1 = 1) (c02 : e' 0 2 = nu' + b')
    (c03 : e' 0 3 = nu' * (nu' + (3 / 2 : K) * b'))
    (c04 : e' 0 4 = nu' ^ 2 * (nu' + (3 / 2 : K) * b'))
    (he'_mix : ∀ i j : Fin 4, e' i.succ j.succ = d * lam' ^ i.val * nu' ^ j.val)
    (hm33' : ∀ a b : Place, minorDiff u' v' e' 3 3 a b = 0)
    (hm34' : ∀ a b : Place, minorDiff u' v' e' 3 4 a b = 0) :
    False := by
  have c11 : e' 1 1 = d := by simpa using he'_mix 0 0
  have c12 : e' 1 2 = d * nu' := by simpa using he'_mix 0 1
  have c13 : e' 1 3 = d * nu' ^ 2 := by simpa using he'_mix 0 2
  have c14 : e' 1 4 = d * nu' ^ 3 := by simpa using he'_mix 0 3
  have c21 : e' 2 1 = d * lam' := by simpa using he'_mix 1 0
  have c22 : e' 2 2 = d * lam' * nu' := by simpa using he'_mix 1 1
  have c23 : e' 2 3 = d * lam' * nu' ^ 2 := by simpa using he'_mix 1 2
  have c31 : e' 3 1 = d * lam' ^ 2 := by simpa using he'_mix 2 0
  have c32 : e' 3 2 = d * lam' ^ 2 * nu' := by simpa using he'_mix 2 1
  have c41 : e' 4 1 = d * lam' ^ 3 := by simpa using he'_mix 3 0
  have evF1 : eval5 (lam', nu', a', b', d) spF1_2b = 0 := by
    have h := hm33' 4 5
    have f : eval5 (lam', nu', a', b', d) spF1_2b = 24 * minorDiff u' v' e' 3 3 4 5 := by
      rw [minorDiff_33_45, c10, c20, c30, c40, hu'_a]
      dsimp [eval5, evalMon5, spF1_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have evF2 : eval5 (nu', lam', b', a', d) spF1_2b = 0 := by
    have h := hm33' 5 4
    have f : eval5 (nu', lam', b', a', d) spF1_2b = 24 * minorDiff u' v' e' 3 3 5 4 := by
      rw [minorDiff_33_54, c01, c02, c03, c04, hv'_b]
      dsimp [eval5, evalMon5, spF1_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have evP42 : eval5 (lam', nu', a', b', d) spP42_2b = 0 := by
    have h := hm33' 4 2
    have f : eval5 (lam', nu', a', b', d) spP42_2b = 48 * minorDiff u' v' e' 3 3 4 2 := by
      rw [minorDiff_33_42, c10, c20, c30, c40, c01, c02, c11, c12, c21, c22, c31, hu'_a]
      dsimp [eval5, evalMon5, spP42_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have evP24 : eval5 (nu', lam', b', a', d) spP42_2b = 0 := by
    have h := hm33' 2 4
    have f : eval5 (nu', lam', b', a', d) spP42_2b = 48 * minorDiff u' v' e' 3 3 2 4 := by
      rw [minorDiff_33_24, c10, c20, c01, c02, c03, c04, c11, c12, c13, c21, c22, hv'_b]
      dsimp [eval5, evalMon5, spP42_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have evF5 : eval5 (lam', nu', a', b', d) spF5_2b = 0 := by
    have h := hm33' 3 3
    have f : eval5 (lam', nu', a', b', d) spF5_2b = 36 * minorDiff u' v' e' 3 3 3 3 := by
      rw [minorDiff_33_33, c10, c20, c30, c01, c02, c03, c11, c12, c13, c21, c22, c31]
      dsimp [eval5, evalMon5, spF5_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have evF6 : eval5 (lam', nu', a', b', d) spF6_2b = 0 := by
    have h := hm34' 4 3
    have f : eval5 (lam', nu', a', b', d) spF6_2b = -144 * minorDiff u' v' e' 3 4 4 3 := by
      rw [minorDiff_34_43, c10, c20, c30, c40, c01, c02, c03, c11, c12, c13, c21, c22, c23,
        c31, c32, c41, hu'_a]
      dsimp [eval5, evalMon5, spF6_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have evF7 : eval5 (nu', lam', b', a', d) spF6_2b = 0 := by
    have h := hm34' 3 4
    have f : eval5 (nu', lam', b', a', d) spF6_2b = -144 * minorDiff u' v' e' 3 4 3 4 := by
      rw [minorDiff_34_34, c10, c20, c30, c01, c02, c03, c04, c11, c12, c13, c14, c21, c22,
        c23, c31, c32, hv'_b]
      dsimp [eval5, evalMon5, spF6_2b, mkT, List.append]; ring
    rw [f, h, mul_zero]
  have halt2 := eval5_altComb lam' nu' a' b' d spQalt2_0 spQalt2_1 spQalt2_2 spQalt2_3
    evF1 evF2 evP42 evP24 evF5 evF6 evF7
  rw [cert2b_alt2_identity] at halt2
  dsimp [eval5, evalMon5, mkT] at halt2
  have hC2_ne : (434957029678189313358234835990900632933529208071419886538888205409788879758503611815517221880572381558475227025500591516729081700960 : K) ≠ 0 := by norm_num
  have hab' : a' = b' := by
    have hfac : (434957029678189313358234835990900632933529208071419886538888205409788879758503611815517221880572381558475227025500591516729081700960 : K) * (a' * (b' * (a' - b'))) = 0 := by
      linear_combination halt2
    have h1 := (mul_eq_zero.mp hfac).resolve_left hC2_ne
    have h2 := (mul_eq_zero.mp h1).resolve_left ha'_ne
    have h3 := (mul_eq_zero.mp h2).resolve_left hb'_ne
    exact sub_eq_zero.mp h3
  have halt1 := eval5_altComb lam' nu' a' b' d spQalt1_0 spQalt1_1 spQalt1_2 spQalt1_3
    evF1 evF2 evP42 evP24 evF5 evF6 evF7
  rw [cert2b_alt1_identity] at halt1
  dsimp [eval5, evalMon5, mkT] at halt1
  have hC1_ne : (9786533167759259550560283809795264241004407181606947447124984621720249794566331265849137492312878585065692608073763309126404338271600 : K) ≠ 0 := by norm_num
  have hln' : nu' = lam' := by
    rw [← hab'] at halt1
    have hfac : (9786533167759259550560283809795264241004407181606947447124984621720249794566331265849137492312878585065692608073763309126404338271600 : K) * (a' * (nu' - lam')) = 0 := by
      linear_combination halt1
    have h1 := (mul_eq_zero.mp hfac).resolve_left hC1_ne
    have h2 := (mul_eq_zero.mp h1).resolve_left ha'_ne
    exact sub_eq_zero.mp h2
  rw [← hab', hln'] at evF1 evP42 evF5 evF6
  have hdiag := congrArg (eval5 (lam', lam', a', a', d)) cert2b_diag_identity
  simp only [eval5_sAdd, eval5_sMul, eval5_sDiag, evF1, evP42, evF5, evF6,
    mul_zero, add_zero] at hdiag
  dsimp [eval5, evalMon5, mkT] at hdiag
  have hC3_ne : (7754484785850774138450468881780293367175591918619221205389728689809047333398068231271560 : K) ≠ 0 := by norm_num
  have ha'2 : (7754484785850774138450468881780293367175591918619221205389728689809047333398068231271560 : K) * a' ^ 2 = 0 := by linear_combination -hdiag
  exact pow_ne_zero 2 ha'_ne ((mul_eq_zero.mp ha'2).resolve_left hC3_ne)

private lemma case2B_impossible {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) {u : K} {e : Entry K}
    (hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (hv_nonsq : ∀ y : K, y ^ 2 + σ u ≠ 0)
    (he_herm : ∀ i j : Fin 5, σ (e i j) = e j i)
    (hmix : hasMix e)
    (hk_lt : (kernelMatrix u e).rank < 4)
    (hm33 : ∀ a b : Place, minorDiff u (σ u) e 3 3 a b = 0)
    (hm34 : ∀ a b : Place, minorDiff u (σ u) e 3 4 a b = 0)
    (hm44 : e 1 0 = 0 → ∀ a b : Place, minorDiff u (σ u) e 4 4 a b = 0) :
    False := by
  have hu : u ≠ 0 := fun h0 => hu_nonsq 0 (by simp [h0])
  have hv : σ u ≠ 0 := fun h0 => hv_nonsq 0 (by simp [h0])
  have he01_iff : e 1 0 = 0 ↔ e 0 1 = 0 := by
    rw [← he_herm 1 0]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩
  have hker_pos : 0 < Module.finrank K (LinearMap.ker (kernelMatrix u e).transpose.mulVecLin) := by
    have hrn := finrank_matrix_add_finrank_ker_transpose (kernelMatrix u e)
    have hc4 : Fintype.card (Fin 4) = 4 := by decide
    rw [hc4] at hrn; omega
  obtain ⟨⟨w, hw⟩, hw_ne⟩ := exists_ne_zero_of_finrank_pos hker_pos
  have hw_val : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
  rcases (mem_ker_kernelMatrix_transpose_iff u e w).mp hw with
    ⟨⟨k0, k1, _, _, _, _⟩, hm1, _⟩
  by_cases hw1 : w 1 = 0
  · have hw0 : w 0 ≠ 0 := by
      intro hw0
      rw [hw0, hw1] at k0 k1
      have hw3 : w 3 = 0 := by linear_combination -k0
      have hw2 : w 2 = 0 := by linear_combination (2 : K) * k1
      apply hw_val; funext r; fin_cases r <;> assumption
    have hrow_zero : ∀ j₁ : Fin 3, ∀ j₂ : Fin 4, e ⟨j₁.val + 1, by omega⟩ j₂.succ = 0 := by
      intro j₁ j₂
      have h := hm1 j₁ j₂
      rw [hw1, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hw0
    have hvan : ∀ i j : Fin 4, i.val + j.val ≤ 3 → e i.succ j.succ = 0 := by
      intro i j hij
      by_cases hi3 : i.val < 3
      · exact hrow_zero ⟨i.val, hi3⟩ j
      · have hj3 : j.val < 3 := by omega
        have hcol : e j.succ i.succ = 0 := hrow_zero ⟨j.val, hj3⟩ i
        rw [← he_herm j.succ i.succ, hcol, map_zero]
    exact case1_impossible hu_nonsq hv_nonsq he01_iff hvan hm33 hm34 hm44
  · set lam : K := -w 0 / w 1
    set a : K := w 3 / w 1
    rcases extract_kernel_params hmix hw hw1 with ⟨he20, he30, he40, ha2, hpow1⟩
    change a ^ 2 = 12 * u at ha2
    let w' : Fin 4 → K := fun r => σ (w r)
    have hw'1 : w' 1 ≠ 0 := fun h => hw1 (σ.injective (by simpa [w'] using h))
    have hmix_tr : hasMix e.transpose := by
      rcases hmix with ⟨i, j, hij⟩
      exact ⟨j, i, hij⟩
    have hw' : w' ∈ LinearMap.ker (kernelMatrix (σ u) e.transpose).transpose.mulVecLin := by
      rw [← map_block σ u e he_herm, LinearMap.mem_ker]
      funext j
      have hj := congrFun (LinearMap.mem_ker.mp hw) j
      dsimp [Matrix.mulVecLin, Matrix.mulVec, dotProduct, w'] at hj ⊢
      rw [Fin.sum_univ_four] at hj ⊢
      have hmap := congrArg σ hj
      simpa [map_add, map_mul] using hmap
    rcases extract_kernel_params hmix_tr hw' hw'1 with ⟨hf20, hf30, hf40, hb2, hpow2⟩
    set nu : K := -w' 0 / w' 1
    set b : K := w' 3 / w' 1
    change b ^ 2 = 12 * σ u at hb2
    have he02 : e 0 2 = nu * e 0 1 + b := hf20
    have he03 : e 0 3 = nu * (nu * e 0 1 + (3 / 2 : K) * b) := hf30
    have he04 : e 0 4 = nu ^ 2 * (nu * e 0 1 + (3 / 2 : K) * b) := hf40
    have hmix_eq : ∀ i j : Fin 4, e i.succ j.succ = e 1 1 * lam ^ i.val * nu ^ j.val := by
      intro i j
      have hp2 : e 1 j.succ = e 1 1 * nu ^ j.val := hpow2 j 0
      rw [hpow1 i j, hp2]; ring
    have hd0 : e 1 1 ≠ 0 := by
      intro h0
      rcases hmix with ⟨i, j, hij⟩
      exact hij (by rw [hmix_eq i j, h0, zero_mul, zero_mul])
    have ha_ne0 : a ≠ 0 := fun h0 => hu (by
      have : (12 : K) * u = 0 := by rw [← ha2, h0]; ring
      exact (mul_eq_zero.mp this).resolve_left (by norm_num))
    have hb_ne0 : b ≠ 0 := fun h0 => hv (by
      have : (12 : K) * σ u = 0 := by rw [← hb2, h0]; ring
      exact (mul_eq_zero.mp this).resolve_left (by norm_num))
    have hu_a : u = a ^ 2 / 12 := by linear_combination -(1 / 12 : K) * ha2
    have hv_b : σ u = b ^ 2 / 12 := by linear_combination -(1 / 12 : K) * hb2
    by_cases he10 : e 1 0 = 0
    · have he01 : e 0 1 = 0 := he01_iff.mp he10
      have h45 := hm33 4 5
      have h54 := hm33 5 4
      have h42 := hm33 4 2
      have h33 := hm33 3 3
      have c20 : e 2 0 = a := by rw [he20, he10]; ring
      have c30 : e 3 0 = (3 / 2 : K) * a * lam := by rw [he30, he10]; ring
      have c40 : e 4 0 = (3 / 2 : K) * a * lam ^ 2 := by rw [he40, he10]; ring
      have c02 : e 0 2 = b := by rw [he02, he01]; ring
      have c03 : e 0 3 = (3 / 2 : K) * b * nu := by rw [he03, he01]; ring
      have c04 : e 0 4 = (3 / 2 : K) * b * nu ^ 2 := by rw [he04, he01]; ring
      have m01 : e 1 2 = e 1 1 * nu := by simpa using hmix_eq 0 1
      have m02 : e 1 3 = e 1 1 * nu ^ 2 := by simpa using hmix_eq 0 2
      have m10 : e 2 1 = e 1 1 * lam := by simpa using hmix_eq 1 0
      have m11 : e 2 2 = e 1 1 * lam * nu := by simpa using hmix_eq 1 1
      have m20 : e 3 1 = e 1 1 * lam ^ 2 := by simpa using hmix_eq 2 0
      have f45 : minorDiff u (σ u) e 3 3 4 5 = a * (4 * a - 3 * lam ^ 2) / 8 := by
        rw [minorDiff_33_45, he10, c20, c30, c40, hu_a]; ring
      have f54 : minorDiff u (σ u) e 3 3 5 4 = b * (4 * b - 3 * nu ^ 2) / 8 := by
        rw [minorDiff_33_54, he01, c02, c03, c04, hv_b]; ring
      have f42 : minorDiff u (σ u) e 3 3 4 2 =
          a * (4 * a * b - 3 * b * lam ^ 2 + 12 * e 1 1 ^ 2 + 4 * e 1 1 * lam * nu) / 16 := by
        rw [minorDiff_33_42, he10, c20, c30, c40, he01, c02, m01, m10, m11, m20, hu_a]; ring
      have f33 : minorDiff u (σ u) e 3 3 3 3 =
          (3 * a * b * e 1 1 + 2 * a * b * lam * nu - 2 * a * e 1 1 * nu ^ 2 -
            2 * b * e 1 1 * lam ^ 2 + 2 * e 1 1 ^ 3 + 2 * e 1 1 ^ 2 * lam * nu) / 4 := by
        rw [minorDiff_33_33, he10, c20, c30, he01, c02, c03, m01, m02, m10, m11, m20]; ring
      rw [f45] at h45; rw [f54] at h54; rw [f42] at h42; rw [f33] at h33
      have ha_lam : a = (3 / 4 : K) * lam ^ 2 := by
        have h : a * (4 * a - 3 * lam ^ 2) = 0 := by linear_combination 8 * h45
        have h2 := (mul_eq_zero.mp h).resolve_left ha_ne0
        linear_combination (1 / 4 : K) * h2
      have hb_nu : b = (3 / 4 : K) * nu ^ 2 := by
        have h : b * (4 * b - 3 * nu ^ 2) = 0 := by linear_combination 8 * h54
        have h2 := (mul_eq_zero.mp h).resolve_left hb_ne0
        linear_combination (1 / 4 : K) * h2
      have hd_ln : e 1 1 = -(1 / 3 : K) * (lam * nu) := by
        have h : a * (4 * a * b - 3 * b * lam ^ 2 + 12 * e 1 1 ^ 2 + 4 * e 1 1 * lam * nu) = 0 := by
          linear_combination 16 * h42
        have h2 := (mul_eq_zero.mp h).resolve_left ha_ne0
        rw [ha_lam] at h2
        have h3 : e 1 1 * (3 * e 1 1 + lam * nu) = 0 := by linear_combination (1 / 4 : K) * h2
        have h4 := (mul_eq_zero.mp h3).resolve_left hd0
        linear_combination (1 / 3 : K) * h4
      rw [ha_lam, hb_nu, hd_ln] at h33
      have hlam_ne : lam ≠ 0 := fun h0 => ha_ne0 (by rw [ha_lam, h0]; ring)
      have hnu_ne : nu ≠ 0 := fun h0 => hb_ne0 (by rw [hb_nu, h0]; ring)
      have h739 : (739 : K) * (lam ^ 3 * nu ^ 3) = 0 := by linear_combination 1728 * h33
      exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hlam_ne) (pow_ne_zero 3 hnu_ne)) h739
    · have he01 : e 0 1 ≠ 0 := fun h => he10 (he01_iff.mpr h)
      rcases minorDiff_scale_eq_zero he10 he01 hm33 hm34 with ⟨hm33', hm34'⟩
      set u' : K := u / e 1 0 ^ 4 with hu'_def
      set v' : K := σ u / e 0 1 ^ 4 with hv'_def
      set e' : Entry K := scaleEntry (e 1 0) (e 0 1) e with he'_def
      let lam' := lam / e 1 0
      let nu' := nu / e 0 1
      let a' := a / e 1 0 ^ 2
      let b' := b / e 0 1 ^ 2
      let d := e 1 1 / (e 1 0 * e 0 1)
      have ha'_ne : a' ≠ 0 := div_ne_zero ha_ne0 (pow_ne_zero 2 he10)
      have hb'_ne : b' ≠ 0 := div_ne_zero hb_ne0 (pow_ne_zero 2 he01)
      change e 2 0 = lam * e 1 0 + a at he20
      change e 3 0 = lam * (lam * e 1 0 + (3 / 2 : K) * a) at he30
      change e 4 0 = lam ^ 2 * (lam * e 1 0 + (3 / 2 : K) * a) at he40
      have hu'_a : u' = a' ^ 2 / 12 := by
        rw [hu'_def]; dsimp only [a']; rw [hu_a]; field_simp [he10]
      have hv'_b : v' = b' ^ 2 / 12 := by
        rw [hv'_def]; dsimp only [b']; rw [hv_b]; field_simp [he01]
      have c10 : e' 1 0 = 1 := by
        rw [he'_def, scaleEntry_apply]; simp [he10]
      have c20 : e' 2 0 = lam' + a' := by
        rw [he'_def, scaleEntry_apply, he20]; dsimp only [lam', a']; norm_num
        generalize (lam : K) = L; generalize (a : K) = A; field_simp [he10]
      have c30 : e' 3 0 = lam' * (lam' + (3 / 2 : K) * a') := by
        rw [he'_def, scaleEntry_apply, he30]; dsimp only [lam', a']; norm_num
        generalize (lam : K) = L; generalize (a : K) = A; field_simp [he10]
      have c40 : e' 4 0 = lam' ^ 2 * (lam' + (3 / 2 : K) * a') := by
        rw [he'_def, scaleEntry_apply, he40]; dsimp only [lam', a']; norm_num
        generalize (lam : K) = L; generalize (a : K) = A; field_simp [he10]
      have c01 : e' 0 1 = 1 := by
        rw [he'_def, scaleEntry_apply]; simp [he01]
      have c02 : e' 0 2 = nu' + b' := by
        rw [he'_def, scaleEntry_apply, he02]; dsimp only [nu', b']; norm_num
        generalize (nu : K) = N; generalize (b : K) = B; field_simp [he01]
      have c03 : e' 0 3 = nu' * (nu' + (3 / 2 : K) * b') := by
        rw [he'_def, scaleEntry_apply, he03]; dsimp only [nu', b']; norm_num
        generalize (nu : K) = N; generalize (b : K) = B; field_simp [he01]
      have c04 : e' 0 4 = nu' ^ 2 * (nu' + (3 / 2 : K) * b') := by
        rw [he'_def, scaleEntry_apply, he04]; dsimp only [nu', b']; norm_num
        generalize (nu : K) = N; generalize (b : K) = B; field_simp [he01]
      have he'_mix : ∀ i j : Fin 4,
          e' i.succ j.succ = d * lam' ^ i.val * nu' ^ j.val := by
        intro i j
        rw [he'_def, scaleEntry_apply, hmix_eq i j]
        exact scale_mix_pow (e 1 0) (e 0 1) (e 1 1) lam nu i j
      exact case2B_s1_impossible ha'_ne hb'_ne hu'_a hv'_b
        c10 c20 c30 c40 c01 c02 c03 c04 he'_mix hm33' hm34'

/-- **Chern–Hankel Elimination Theorem**: Over any characteristic-zero field `K` with ring
equivalence `σ : K ≃+* K` and `∀ x : K, x ^ 2 + u ≠ 0`, if a Chern series `c` in
`DolbeaultCohomology K 8` for `quarticCMCharDeg u (σ u) e` (`e` `σ`-Hermitian) satisfies the
codimension-two regular-immersion Hankel identities `(3, 3)`, `(3, 4)`, and (`e 1 0 = 0 → (4, 4)`),
then `contractionNumber u (σ u) e = 112`. -/
theorem contractionNumber_eq_112_of_lci_minors {K : Type*} [Field K] [CharZero K]
    (σ : K ≃+* K) (u : K) (e : Entry K)
    (c : ℕ → DolbeaultCohomology K 8)
    (hu_nonsq : ∀ x : K, x ^ 2 + u ≠ 0)
    (he_herm : ∀ i j : Fin 5, σ (e i j) = e j i)
    (hc_newton : IsChernSeriesThrough K 6 (quarticCMCharDeg u (σ u) e) c)
    (h33 : HasChernMinor c 3 3)
    (h34 : HasChernMinor c 3 4)
    (h44 : e 1 0 = 0 → HasChernMinor c 4 4) :
    contractionNumber u (σ u) e = 112 := by
  have hv_nonsq : ∀ y : K, y ^ 2 + σ u ≠ 0 := by
    intro y hy
    apply hu_nonsq (σ.symm y)
    have h := congrArg σ.symm hy
    simpa [map_add, map_pow, RingEquiv.symm_apply_apply] using h
  have hu : u ≠ 0 := fun h0 => hu_nonsq 0 (by simp [h0])
  have hv : σ u ≠ 0 := fun h0 => hv_nonsq 0 (by simp [h0])
  rcases minorDiff_eq_zero_of_minors hu hv e hc_newton with ⟨m33, m34, m44⟩
  have hm33 := m33 h33
  have hm34 := m34 h34
  have hm44 : e 1 0 = 0 → ∀ a b : Place, minorDiff u (σ u) e 4 4 a b = 0 :=
    fun he10 => m44 (h44 he10)
  have he01_iff : e 1 0 = 0 ↔ e 0 1 = 0 := by
    rw [← he_herm 1 0]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩
  have hmix : hasMix e := by
    by_contra hnomix
    have hvan : ∀ i j : Fin 4, i.val + j.val ≤ 3 → e i.succ j.succ = 0 := by
      intro i j _
      by_contra hne
      exact hnomix ⟨i, j, hne⟩
    exact case1_impossible hu_nonsq hv_nonsq he01_iff hvan hm33 hm34 hm44
  have hh_full : (hankel e).rank = 2 := by
    have hle : (hankel e).rank ≤ 2 := by
      simpa using Matrix.rank_le_card_height (hankel e)
    by_contra hne
    exact case2A_impossible σ hu_nonsq hv_nonsq he_herm (by omega) hm33 hm34 hm44
  have hk_full : (kernelMatrix u e).rank = 4 := by
    have hle : (kernelMatrix u e).rank ≤ 4 := by
      simpa using Matrix.rank_le_card_height (kernelMatrix u e)
    by_contra hne
    exact case2B_impossible σ hu_nonsq hv_nonsq he_herm hmix (by omega) hm33 hm34 hm44
  exact maximal_of_full σ u e he_herm hmix hh_full hk_full

end Case2BElimination

end TruthMines.QuarticCMHochschildRank
