import TruthMines.ScholzAdditionChains.DefsAndFactorBounds

/-!
# Brauer's Star-Chain Mersenne Lift (1939) and Hansen's Underlined-Chain Theorem (1959)

This module formalizes the constructive shifted-Mersenne chain-building engine and proves both
classical positive theorems toward **Scholz's Conjecture on Addition Chains** (1937):

1. **Shifted-Mersenne Glue Identity and Symbolic Doubling-Run Builders**:
   - `shifted_mersenne_glue`:
     `2^(a + s) * (2^b - 1) + 2^s * (2^a - 1) = 2^s * (2^(a + b) - 1)` for all `a, b, s : ℕ`.
   - `isAdditionChain_append_sum`, `isAdditionChain_append_doublings`, and
     `isStarChain_append_top_doublings`: symbolic chain extension primitives tracking membership
     without materializing multi-million-element lists.
2. **Alfred Brauer's Theorem (*Bull. Amer. Math. Soc.* 45 (1939), 736–739)**:
   - `brauer_mersenne_star_bound`: for every `n ≥ 1`,
     `chainLength (2^n - 1) ≤ starChainLength (2^n - 1) ∧ starChainLength (2^n - 1) ≤ n - 1 + starChainLength n`.
   - Immediate unconditional Scholz bounds for all Brauer numbers (`chainLength n = starChainLength n`),
     including `n = 2^k` and `n = 2^a + 2^b` (`b < a`, Gioia–Subbarao–Sugunuma 1962).
3. **Walter Hansen's `l^0` Underlined-Chain Theorem (*J. Reine Angew. Math.* 202 (1959), 129–136)**:
   - `hansen_mersenne_underlined_bound`: for every `n ≥ 1`,
     `chainLength (2^n - 1) ≤ n - 1 + hansenChainLength n`.
   - `scholz_holds_of_hansen_number`: Scholz's conjecture `ℓ(2^n - 1) ≤ n - 1 + ℓ(n)` holds for
     every Hansen number `n` (`chainLength n = hansenChainLength n`).
-/

set_option autoImplicit false

namespace TruthMines.ScholzAdditionChains

/-! ## Section A: Membership Predicate, Shifted-Mersenne Glue, and Doubling-Run Builders -/

/-- Index-backed membership of a value `x` in a chain list `c`. -/
def InChain (c : List ℕ) (x : ℕ) : Prop :=
  ∃ idx : ℕ, idx < c.length ∧ c.getD idx 0 = x

theorem inChain_of_append_left {c r : List ℕ} {x : ℕ} (hx : InChain c x) :
    InChain (c ++ r) x := by
  obtain ⟨idx, hlt, hEq⟩ := hx
  refine ⟨idx, by simp; omega, ?_⟩
  rw [getD_append_left c r 0 hlt]
  exact hEq

theorem inChain_snoc_self (c : List ℕ) (x : ℕ) :
    InChain (c ++ [x]) x := by
  refine ⟨c.length, by simp, ?_⟩
  rw [getD_append_right c [x] 0 (le_refl _), Nat.sub_self]
  rfl

theorem inChain_target {c : List ℕ} {m : ℕ} (hc : IsAdditionChain c m) :
    InChain c m := by
  have hLen : 1 ≤ c.length := hc.1
  exact ⟨c.length - 1, by omega, hc.2.2.1⟩

/-- Appending the sum `x + y` of two values already in `c` extends `c` by `1` step to target `x + y`. -/
theorem isAdditionChain_append_sum {c : List ℕ} {m x y : ℕ}
    (hc : IsAdditionChain c m) (hx : InChain c x) (hy : InChain c y) :
    ∃ cNext : List ℕ,
      IsAdditionChain cNext (x + y) ∧
        cNext.length = c.length + 1 ∧
        (∀ z : ℕ, InChain c z → InChain cNext z) ∧
        InChain cNext (x + y) := by
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := hy
  refine ⟨c ++ [c.getD j 0 + c.getD k 0], isAdditionChain_snoc_sum hc hj hk, by simp, ?_, ?_⟩
  · intro z hz
    exact inChain_of_append_left hz
  · exact inChain_snoc_self c _

/-- Appending `d` successive doublings `2^1 x, 2^2 x, ..., 2^d x` of any `x` in `c` extends `c` by
`d` steps and places every `2^s * x` (`0 ≤ s ≤ d`) in the resulting chain. -/
theorem isAdditionChain_append_doublings {c : List ℕ} {m x : ℕ}
    (hc : IsAdditionChain c m) (hx : InChain c x) :
    ∀ d : ℕ,
      ∃ cNext : List ℕ,
        IsAdditionChain cNext (if d = 0 then m else 2 ^ d * x) ∧
          cNext.length = c.length + d ∧
          (∀ z : ℕ, InChain c z → InChain cNext z) ∧
          ∀ s : ℕ, s ≤ d → InChain cNext (2 ^ s * x)
  | 0 => by
      refine ⟨c, by simpa using hc, by omega, fun _ hz => hz, fun s hs => ?_⟩
      have hsZ : s = 0 := by omega
      subst hsZ
      simpa using hx
  | d + 1 => by
      obtain ⟨cMid, hcMid, hLenMid, hSubMid, hPowMid⟩ :=
        isAdditionChain_append_doublings hc hx d
      have hTop : InChain cMid (2 ^ d * x) := hPowMid d (le_refl d)
      obtain ⟨cNext, hcNext, hLenNext, hSubNext, hInSum⟩ :=
        isAdditionChain_append_sum hcMid hTop hTop
      have hTwo : 2 ^ d * x + 2 ^ d * x = 2 ^ (d + 1) * x := by
        rw [Nat.pow_succ]; ring
      rw [hTwo] at hcNext hInSum
      refine ⟨cNext, by simpa using hcNext, by omega,
        fun z hz => hSubNext z (hSubMid z hz), fun s hs => ?_⟩
      by_cases hsEq : s = d + 1
      · subst hsEq
        exact hInSum
      · exact hSubNext _ (hPowMid s (by omega))

/-- Appending `d` successive doublings of the top element `m` of a star chain `c` yields a star
chain for `2^d * m` of length `c.length + d`. -/
theorem isStarChain_append_top_doublings {c : List ℕ} {m : ℕ}
    (hc : IsStarChain c m) :
    ∀ d : ℕ,
      ∃ cNext : List ℕ,
        IsStarChain cNext (2 ^ d * m) ∧
          cNext.length = c.length + d ∧
          ∀ z : ℕ, InChain c z → InChain cNext z
  | 0 => ⟨c, by simpa using hc, by omega, fun _ hz => hz⟩
  | d + 1 => by
      obtain ⟨cMid, hcMid, hLenMid, hSubMid⟩ := isStarChain_append_top_doublings hc d
      have hLenMidPos : 1 ≤ cMid.length := hcMid.1
      have hStep := isStarChain_snoc_sum hcMid (j := cMid.length - 1) (by omega)
      rw [hcMid.2.2.1] at hStep
      have hTwo : 2 ^ d * m + 2 ^ d * m = 2 ^ (d + 1) * m := by
        rw [Nat.pow_succ]; ring
      rw [hTwo] at hStep
      refine ⟨cMid ++ [cMid.getD (cMid.length - 1) 0 + cMid.getD (cMid.length - 1) 0], ?_,
        by simp; omega, fun z hz => inChain_of_append_left (hSubMid z hz)⟩
      rw [hcMid.2.2.1, hTwo]
      exact hStep

/-- **Shifted-Mersenne Glue Identity**:
`2^(a + s) * (2^b - 1) + 2^s * (2^a - 1) = 2^s * (2^(a + b) - 1)` for all `a, b, s : ℕ`. -/
theorem shifted_mersenne_glue (a b s : ℕ) :
    2 ^ (a + s) * (2 ^ b - 1) + 2 ^ s * (2 ^ a - 1) =
      2 ^ s * (2 ^ (a + b) - 1) := by
  have hPa : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hPb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hPab : 1 ≤ 2 ^ (a + b) := Nat.one_le_two_pow
  have hSplit : 2 ^ (a + s) = 2 ^ s * 2 ^ a := by rw [Nat.pow_add, Nat.mul_comm]
  have hAddPow : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm
  rw [hSplit, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  simp only [Nat.mul_one, Nat.mul_assoc, hAddPow]
  have hLe1 : 2 ^ s * 2 ^ a ≤ 2 ^ s * 2 ^ (a + b) := by
    rw [← hAddPow, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hPb
  have hLe2 : 2 ^ s ≤ 2 ^ s * 2 ^ a := Nat.le_mul_of_pos_right _ hPa
  omega

theorem mersenne_glue (a b : ℕ) :
    2 ^ a * (2 ^ b - 1) + (2 ^ a - 1) = 2 ^ (a + b) - 1 := by
  have h := shifted_mersenne_glue a b 0
  simpa using h

/-! ## Section B: Alfred Brauer's Star-Chain Mersenne Bound (1939) -/

/-- Prefix induction for Brauer's star-chain Mersenne lift. -/
theorem starChain_mersenne_lift_prefix {c : List ℕ} {n : ℕ} (hc : IsStarChain c n) :
    ∀ {i : ℕ}, i < c.length →
      ∃ cM : List ℕ,
        IsStarChain cM (2 ^ c.getD i 0 - 1) ∧
          cM.length = c.getD i 0 + i ∧
          ∀ t : ℕ, t ≤ i → InChain cM (2 ^ c.getD t 0 - 1)
  | 0, _ => by
      refine ⟨[1], ?_, ?_, fun t ht => ?_⟩
      · rw [hc.2.1]
        exact ⟨by decide, rfl, rfl, fun k hkLo hkHi => by simp at hkHi; omega⟩
      · rw [hc.2.1]; rfl
      · have htZ : t = 0 := by omega
        subst htZ
        rw [hc.2.1]
        exact ⟨0, by decide, rfl⟩
  | i + 1, hi => by
      obtain ⟨cPrev, hcPrev, hLenPrev, hInPrev⟩ :=
        starChain_mersenne_lift_prefix hc (by omega : i < c.length)
      obtain ⟨j, hj, hEqStep⟩ := hc.2.2.2 (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at hEqStep
      obtain ⟨cDbl, hcDbl, hLenDbl, hSubDbl⟩ :=
        isStarChain_append_top_doublings hcPrev (c.getD j 0)
      obtain ⟨idxJ, hIdxJLt, hGetJ⟩ := hSubDbl _ (hInPrev j (by omega))
      have hStep := isStarChain_snoc_sum hcDbl hIdxJLt
      rw [hcDbl.2.2.1, hGetJ, mersenne_glue, Nat.add_comm (c.getD j 0) (c.getD i 0),
          ← hEqStep] at hStep
      let cM := cDbl ++ [cDbl.getD (cDbl.length - 1) 0 + cDbl.getD idxJ 0]
      have hTargetEq :
          cDbl.getD (cDbl.length - 1) 0 + cDbl.getD idxJ 0 =
            2 ^ c.getD (i + 1) 0 - 1 := by
        rw [hcDbl.2.2.1, hGetJ, mersenne_glue, Nat.add_comm (c.getD j 0), ← hEqStep]
      have hPosI : 1 ≤ c.getD i 0 :=
        additionChain_entry_pos hc.isAdditionChain (by omega)
      refine ⟨cM, ?_, ?_, fun t ht => ?_⟩
      · dsimp [cM]
        rw [hTargetEq]
        exact hStep
      · dsimp [cM]
        simp only [List.length_append, List.length_singleton]
        omega
      · by_cases htTop : t = i + 1
        · subst htTop
          dsimp [cM]
          rw [← hTargetEq]
          exact inChain_snoc_self cDbl _
        · exact inChain_of_append_left (hSubDbl _ (hInPrev t (by omega)))

/-- **Alfred Brauer's Theorem (1939)**:
For every positive integer `n ≥ 1`,
`ℓ(2^n - 1) ≤ ℓ*(2^n - 1) ≤ n - 1 + ℓ*(n)`. -/
theorem brauer_mersenne_star_bound {n : ℕ} (hn : 1 ≤ n) :
    chainLength (2 ^ n - 1) ≤ starChainLength (2 ^ n - 1) ∧
      starChainLength (2 ^ n - 1) ≤ n - 1 + starChainLength n := by
  have hMersPos : 1 ≤ 2 ^ n - 1 := by
    have hPowGeTwo : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨hCH, hHS⟩ := chainLength_le_hansenChainLength_le_starChainLength hMersPos
  refine ⟨le_trans hCH hHS, ?_⟩
  obtain ⟨c, hc, hLen⟩ := exists_optimal_starChain hn
  have hLenC : 1 ≤ c.length := hc.1
  obtain ⟨cM, hcM, hLenM, _⟩ :=
    starChain_mersenne_lift_prefix hc (i := c.length - 1) (by omega)
  rw [hc.2.2.1] at hcM hLenM
  have hLe := starChainLength_le_of_isStar hcM
  omega

/-! ## Section C: Walter Hansen's Underlined-Chain Theorem (`ℓ(2^n - 1) ≤ n - 1 + ℓ⁰(n)`, 1959) -/

/-- When `u[p] = true` and no index strictly between `p` and `t` is underlined,
`maxUnderlinedBefore u t = p`. -/
theorem maxUnderlinedBefore_eq_of_no_marks {u : List Bool} {p t : ℕ}
    (hpt : p < t) (hpMark : u.getD p false = true)
    (hNone : ∀ q : ℕ, p < q → q < t → u.getD q false = false) :
    maxUnderlinedBefore u t = p := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = p + (d + 1) := ⟨t - p - 1, by omega⟩
  induction d with
  | zero =>
      change (if u.getD p false then p else maxUnderlinedBefore u p) = p
      rw [hpMark]
      simp
  | succ m ih =>
      have hSub : p + (m + 1 + 1) = (p + (m + 1)) + 1 := by omega
      rw [hSub]
      change (if u.getD (p + (m + 1)) false then p + (m + 1)
              else maxUnderlinedBefore u (p + (m + 1))) = p
      rw [hNone (p + (m + 1)) (by omega) (by omega)]
      dsimp
      exact ih (by omega) fun q hqLo hqHi => hNone q hqLo (by omega)

/-- Block step for Hansen's theorem: given a chain `cBase` already containing `2^(c[q]) - 1` for
all `q ≤ p` and the doubling tower `2^s * (2^(c[p]) - 1)` for all `s ≤ c[i] - c[p]`, walking
`t = p + 1, ..., p + step` (`p + step ≤ i`) appends `step` single additions ending at
`2^(c[p + step]) - 1` and containing `2^(c[q]) - 1` for all `q ≤ p + step`. -/
theorem hansen_interval_walk {c : List ℕ} {u : List Bool} {n p i : ℕ}
    (hc : IsHansenUnderlinedChain c u n)
    (hiLt : i < c.length)
    (hMaxAtAll : ∀ t : ℕ, p < t → t ≤ i → maxUnderlinedBefore u t = p)
    {cBase : List ℕ} {mBase : ℕ}
    (hcBase : IsAdditionChain cBase mBase)
    (hPrevMem : ∀ q : ℕ, q ≤ p → InChain cBase (2 ^ c.getD q 0 - 1))
    (hTowerMem : ∀ s : ℕ, s ≤ c.getD i 0 - c.getD p 0 →
      InChain cBase (2 ^ s * (2 ^ c.getD p 0 - 1))) :
    ∀ {step : ℕ}, 1 ≤ step → p + step ≤ i →
      ∃ cOut : List ℕ,
        IsAdditionChain cOut (2 ^ c.getD (p + step) 0 - 1) ∧
          cOut.length = cBase.length + step ∧
          (∀ z : ℕ, InChain cBase z → InChain cOut z) ∧
          ∀ q : ℕ, q ≤ p + step → InChain cOut (2 ^ c.getD q 0 - 1) := by
  intro step hStepOne hPSLe
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, step = w + 1 := ⟨step - 1, by omega⟩
  induction w with
  | zero =>
      have hMaxP1 : maxUnderlinedBefore u (p + 1) = p := hMaxAtAll (p + 1) (by omega) hPSLe
      obtain ⟨k, hkLt, hEq⟩ := hc.2.2.2.2.2.2.2 (p + 1) (by omega) (lt_of_le_of_lt hPSLe hiLt)
      rw [hMaxP1] at hEq
      have hMonoPI : c.getD (p + 1) 0 ≤ c.getD i 0 :=
        strictAdditionChain_mono hc.isStrictAdditionChain hPSLe hiLt
      have hCkLe : c.getD k 0 ≤ c.getD i 0 - c.getD p 0 := by omega
      have hInShift := hTowerMem (c.getD k 0) hCkLe
      have hInLow := hPrevMem k (by omega)
      obtain ⟨cOut, hcOut, hLenOut, hSubOut, hInSum⟩ :=
        isAdditionChain_append_sum hcBase hInShift hInLow
      have hGlue :
          2 ^ c.getD k 0 * (2 ^ c.getD p 0 - 1) + (2 ^ c.getD k 0 - 1) =
            2 ^ c.getD (p + 1) 0 - 1 := by
        rw [mersenne_glue, Nat.add_comm (c.getD k 0), ← hEq]
      rw [hGlue] at hcOut hInSum
      refine ⟨cOut, hcOut, hLenOut, hSubOut, fun q hq => ?_⟩
      by_cases hqTop : q = p + 1
      · subst hqTop; exact hInSum
      · exact hSubOut _ (hPrevMem q (by omega))
  | succ r ih =>
      obtain ⟨cMid, hcMid, hLenMid, hSubMid, hMemMid⟩ := ih (by omega) (by omega)
      have hMaxNext : maxUnderlinedBefore u (p + (r + 2)) = p :=
        hMaxAtAll (p + (r + 2)) (by omega) hPSLe
      obtain ⟨k, hkLt, hEq⟩ :=
        hc.2.2.2.2.2.2.2 (p + (r + 2)) (by omega) (lt_of_le_of_lt hPSLe hiLt)
      rw [hMaxNext] at hEq
      have hMonoPI : c.getD (p + (r + 2)) 0 ≤ c.getD i 0 :=
        strictAdditionChain_mono hc.isStrictAdditionChain hPSLe hiLt
      have hCkLe : c.getD k 0 ≤ c.getD i 0 - c.getD p 0 := by omega
      have hInShift : InChain cMid (2 ^ c.getD k 0 * (2 ^ c.getD p 0 - 1)) :=
        hSubMid _ (hTowerMem (c.getD k 0) hCkLe)
      have hInLow : InChain cMid (2 ^ c.getD k 0 - 1) :=
        hMemMid k (by omega)
      obtain ⟨cOut, hcOut, hLenOut, hSubOut, hInSum⟩ :=
        isAdditionChain_append_sum hcMid hInShift hInLow
      have hGlue :
          2 ^ c.getD k 0 * (2 ^ c.getD p 0 - 1) + (2 ^ c.getD k 0 - 1) =
            2 ^ c.getD (p + (r + 2)) 0 - 1 := by
        rw [mersenne_glue, Nat.add_comm (c.getD k 0), ← hEq]
      rw [hGlue] at hcOut hInSum
      refine ⟨cOut, hcOut, by omega, fun z hz => hSubOut z (hSubMid z hz), fun q hq => ?_⟩
      by_cases hqTop : q = p + (r + 2)
      · subst hqTop; exact hInSum
      · exact hSubOut _ (hMemMid q (by omega))

/-- Strong induction across underlined indices `u[i] = true` for Hansen's theorem. -/
theorem hansen_mersenne_lift_at_underlined {c : List ℕ} {u : List Bool} {n : ℕ}
    (hc : IsHansenUnderlinedChain c u n) :
    ∀ (i : ℕ), i < c.length → u.getD i false = true →
      ∃ cM : List ℕ,
        IsAdditionChain cM (2 ^ c.getD i 0 - 1) ∧
          cM.length = c.getD i 0 + i ∧
          ∀ q : ℕ, q ≤ i → InChain cM (2 ^ c.getD q 0 - 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hiLt hiMark
      by_cases hiZero : i = 0
      · subst hiZero
        refine ⟨[1], ?_, ?_, fun q hq => ?_⟩
        · rw [hc.2.2.1]
          exact ⟨by decide, rfl, rfl, fun k hkLo hkHi => by simp at hkHi; omega⟩
        · rw [hc.2.2.1]; rfl
        · have hqZ : q = 0 := by omega
          subst hqZ
          rw [hc.2.2.1]
          exact ⟨0, by decide, rfl⟩
      · let p : ℕ := maxUnderlinedBefore u i
        have hpLt : p < i := maxUnderlinedBefore_lt (by omega)
        have hpMark : u.getD p false = true :=
          maxUnderlinedBefore_marked hc.2.2.2.2.2.1 (by omega)
        obtain ⟨cP, hcP, hLenP, hMemP⟩ := ih p hpLt (lt_trans hpLt hiLt) hpMark
        obtain ⟨cTower, hcTower, hLenTower, hSubTower, hPowTower⟩ :=
          isAdditionChain_append_doublings hcP (hMemP p (le_refl p)) (c.getD i 0 - c.getD p 0)
        have hMaxInterval : ∀ t : ℕ, p < t → t ≤ i → maxUnderlinedBefore u t = p := by
          intro t htLo htHi
          refine maxUnderlinedBefore_eq_of_no_marks htLo hpMark (fun q hqLo hqHi => ?_)
          exact not_marked_between_maxUnderlinedBefore (u := u) (i := i) (t := q) hqLo
            (lt_of_lt_of_le hqHi htHi)
        obtain ⟨cOut, hcOut, hLenOut, _, hMemOut⟩ :=
          hansen_interval_walk hc hiLt hMaxInterval hcTower
            (fun q hq => hSubTower _ (hMemP q hq)) hPowTower
            (step := i - p) (by omega) (by omega)
        have hIdxEq : p + (i - p) = i := by omega
        rw [hIdxEq] at hcOut hMemOut
        have hMonoPI : c.getD p 0 ≤ c.getD i 0 :=
          strictAdditionChain_mono hc.isStrictAdditionChain (le_of_lt hpLt) hiLt
        have hPosP : 1 ≤ c.getD p 0 :=
          additionChain_entry_pos hc.isAdditionChain (lt_trans hpLt hiLt)
        refine ⟨cOut, hcOut, by omega, hMemOut⟩

/-- **Walter Hansen's Underlined-Chain Mersenne Lift Theorem (1959)**:
Every underlined Hansen chain `(c, u)` for `n` lifts to an addition chain for `2^n - 1` of length
`(n - 1) + (c.length - 1)`. -/
theorem isHansenUnderlinedChain_lifts_to_mersenne {c : List ℕ} {u : List Bool} {n : ℕ}
    (hc : IsHansenUnderlinedChain c u n) :
    ∃ cM : List ℕ,
      IsAdditionChain cM (2 ^ n - 1) ∧ cM.length - 1 = (n - 1) + (c.length - 1) := by
  have hLenC : 1 ≤ c.length := hc.1
  have hnPos : 1 ≤ n := additionChain_target_pos hc.isAdditionChain
  obtain ⟨cM, hcM, hLenM, _⟩ :=
    hansen_mersenne_lift_at_underlined hc (c.length - 1) (by omega) hc.2.2.2.2.2.2.1
  rw [hc.2.2.2.1] at hcM hLenM
  exact ⟨cM, hcM, by omega⟩

/-- **Walter Hansen's `ℓ⁰` Theorem (1959)**:
`ℓ(2^n - 1) ≤ n - 1 + ℓ⁰(n)` for every positive integer `n ≥ 1`. -/
theorem hansen_mersenne_underlined_bound {n : ℕ} (hn : 1 ≤ n) :
    chainLength (2 ^ n - 1) ≤ n - 1 + hansenChainLength n := by
  obtain ⟨c, u, hc, hLen⟩ := exists_optimal_hansenChain hn
  obtain ⟨cM, hcM, hLenM⟩ := isHansenUnderlinedChain_lifts_to_mersenne hc
  have hLe := chainLength_le_of_isAdditionChain hcM
  omega

/-- **Scholz's Conjecture Holds for Every Hansen Number**:
Whenever `chainLength n = hansenChainLength n` (verified by Clift 2011 for all `1 ≤ n ≤ 5,784,688`,
including the first non-Brauer number `12,509`), `ℓ(2^n - 1) ≤ n - 1 + ℓ(n)`. -/
theorem scholz_holds_of_hansen_number {n : ℕ} (hn : 1 ≤ n)
    (hHansen : chainLength n = hansenChainLength n) :
    chainLength (2 ^ n - 1) ≤ n - 1 + chainLength n := by
  rw [hHansen]
  exact hansen_mersenne_underlined_bound hn

/-- Unconditional Scholz bound on all powers of two `n = 2^k`:
`ℓ(2^(2^k) - 1) ≤ 2^k - 1 + ℓ(2^k) = 2^k - 1 + k`. -/
theorem scholz_holds_two_pow (k : ℕ) :
    chainLength (2 ^ (2 ^ k) - 1) ≤ 2 ^ k - 1 + chainLength (2 ^ k) := by
  obtain ⟨hC, hH, _⟩ := chainLength_two_pow k
  refine scholz_holds_of_hansen_number Nat.one_le_two_pow ?_
  omega

/-- Unconditional exact evaluation `ℓ(2^a + 2^b) = ℓ⁰(2^a + 2^b) = ℓ*(2^a + 2^b) = a + 1` for `b < a`,
and resulting Scholz bound `ℓ(2^(2^a + 2^b) - 1) ≤ (2^a + 2^b) - 1 + ℓ(2^a + 2^b)`
(Gioia–Subbarao–Sugunuma, *Duke Math. J.* 29 (1962), 481–487). -/
theorem getD_powerOfTwoChain :
    ∀ (m idx : ℕ), idx ≤ m → (powerOfTwoChain m).getD idx 0 = 2 ^ idx
  | 0, idx, h => by
      have hZ : idx = 0 := by omega
      subst hZ; rfl
  | m + 1, idx, h => by
      obtain ⟨_, hLen⟩ := powerOfTwoChain_isStar m
      by_cases hTop : idx = m + 1
      · subst hTop
        dsimp [powerOfTwoChain]
        rw [getD_append_right (powerOfTwoChain m) _ 0 (by omega), hLen, Nat.sub_self]
        rfl
      · dsimp [powerOfTwoChain]
        rw [getD_append_left (powerOfTwoChain m) _ 0 (by omega)]
        exact getD_powerOfTwoChain m idx (by omega)

theorem scholz_holds_two_pow_add_two_pow {a b : ℕ} (hba : b < a) :
    chainLength (2 ^ a + 2 ^ b) = a + 1 ∧
      starChainLength (2 ^ a + 2 ^ b) = a + 1 ∧
      chainLength (2 ^ (2 ^ a + 2 ^ b) - 1) ≤ (2 ^ a + 2 ^ b) - 1 + chainLength (2 ^ a + 2 ^ b) := by
  obtain ⟨hcPow, hLenPow⟩ := powerOfTwoChain_isStar a
  have hStep := isStarChain_snoc_sum hcPow (j := b) (by omega)
  rw [hcPow.2.2.1, getD_powerOfTwoChain a b (le_of_lt hba)] at hStep
  have hStarLe : starChainLength (2 ^ a + 2 ^ b) ≤ a + 1 := by
    have h := starChainLength_le_of_isStar hStep
    simp only [List.length_append, List.length_singleton] at h
    omega
  have hPos : 1 ≤ 2 ^ a + 2 ^ b :=
    Nat.le_add_right_of_le Nat.one_le_two_pow
  have hLo : a + 1 ≤ chainLength (2 ^ a + 2 ^ b) := by
    refine succ_le_chainLength_of_two_pow_lt (m := a) ?_
    have hPb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  obtain ⟨hCH, hHS⟩ := chainLength_le_hansenChainLength_le_starChainLength hPos
  have hEqC : chainLength (2 ^ a + 2 ^ b) = a + 1 := by omega
  have hEqS : starChainLength (2 ^ a + 2 ^ b) = a + 1 := by omega
  refine ⟨hEqC, hEqS, ?_⟩
  refine scholz_holds_of_hansen_number hPos ?_
  omega

end TruthMines.ScholzAdditionChains
