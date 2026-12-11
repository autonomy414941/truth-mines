import TruthMines.CoveringCodeBounds.CoveringCodeFoundations

/-!
# Split-Radix Elementary-Abelian Quotient Covering Engine and Concrete Primary Obstruction

Develops the pure-kernel split-radix quotient covering engine over `ZMod pL × ZMod pR` for composite
alphabets `q = pL * pR`:
1. Coordinatewise alphabet equivalence `Word (pL * pR) n ≃ (Fin n → ZMod pL × ZMod pR)` preserving
   Hamming distance.
2. Mixed-radix `Nat` vector arithmetic (`encodeVec`, `decodeVec`, `addBase`, `scaleBase`) with exact
   homomorphic correspondence to `Fin r → ZMod p`.
3. Split-radix syndrome homomorphism `splitSyndromeHom`, planted left/right identity right-inverse,
   and exact kernel cardinality `pL ^ (n - rL) * pR ^ (n - rR)`.
4. Balanced packed binary witness tree (`WitTree`) certifying covering radius `≤ R` across all
   `pL ^ rL * pR ^ rR` syndromes in pure-kernel `decide` (`0 native_decide`).
5. Concrete primary-component projection obstruction refuting every surjective binary-rank-five
   split-radix kernel candidate for `K_6(7, 2)` despite `288 < 561 = V_6(7, 2)`.
-/

set_option autoImplicit false

namespace TruthMines.CoveringCodeBounds

/-- Split-radix ambient group `(ZMod pL × ZMod pR)^n` for composite alphabet `q = pL * pR`. -/
abbrev SplitSpace (pL pR n : ℕ) : Type := Fin n → ZMod pL × ZMod pR

theorem mul_add_div_of_lt {u v p : ℕ} (hv : v < p) : (u * p + v) / p = u := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have hdv : v / p = 0 := Nat.div_eq_of_lt hv
  rw [Nat.add_comm, Nat.add_mul_div_right v u hp, hdv, Nat.zero_add]

theorem mul_add_mod_of_lt {u v p : ℕ} (hv : v < p) : (u * p + v) % p = v := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem mul_add_lt_mul {u v pL pR : ℕ} (hu : u < pL) (hv : v < pR) :
    u * pR + v < pL * pR := by
  have hstep : (u + 1) * pR ≤ pL * pR := Nat.mul_le_mul_right pR (Nat.succ_le_of_lt hu)
  calc
    u * pR + v < u * pR + pR := Nat.add_lt_add_left hv (u * pR)
    _ = (u + 1) * pR := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ pL * pR := hstep

/-- Explicit bijection `Fin (pL * pR) ≃ ZMod pL × ZMod pR`. -/
def symbolEquivSplit (pL pR : ℕ) [NeZero pL] [NeZero pR] :
    Fin (pL * pR) ≃ ZMod pL × ZMod pR where
  toFun a := (((a.val / pR : ℕ) : ZMod pL), ((a.val % pR : ℕ) : ZMod pR))
  invFun uv := ⟨uv.1.val * pR + uv.2.val, mul_add_lt_mul (ZMod.val_lt uv.1) (ZMod.val_lt uv.2)⟩
  left_inv := by
    intro a
    have hpR : 0 < pR := Nat.pos_of_ne_zero (NeZero.ne pR)
    have hq : a.val / pR < pL := (Nat.div_lt_iff_lt_mul hpR).2 a.isLt
    have hr : a.val % pR < pR := Nat.mod_lt a.val hpR
    ext
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr]
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv := by
    rintro ⟨u, v⟩
    have hv : v.val < pR := ZMod.val_lt v
    ext
    · simp only [mul_add_div_of_lt hv, ZMod.natCast_zmod_val]
    · simp only [mul_add_mod_of_lt hv, ZMod.natCast_zmod_val]

/-- Coordinatewise equivalence `Word (pL * pR) n ≃ SplitSpace pL pR n`. -/
def wordEquivSplit (pL pR n : ℕ) [NeZero pL] [NeZero pR] :
    Word (pL * pR) n ≃ SplitSpace pL pR n :=
  Equiv.piCongrRight fun _ => symbolEquivSplit pL pR

/-- Hamming distance on `SplitSpace pL pR n`. -/
def splitHammingDist {pL pR n : ℕ} (x y : SplitSpace pL pR n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

theorem hammingDist_eq_splitHammingDist {pL pR n : ℕ} [NeZero pL] [NeZero pR]
    (x y : Word (pL * pR) n) :
    hammingDist x y = splitHammingDist (wordEquivSplit pL pR n x) (wordEquivSplit pL pR n y) := by
  unfold hammingDist splitHammingDist wordEquivSplit
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.piCongrRight_apply]
  exact ((symbolEquivSplit pL pR).injective.ne_iff).symm

/-- Big-endian base-`p` integer encoding of `Fin r → ZMod p`. -/
def encodeVec {p : ℕ} : {r : ℕ} → (Fin r → ZMod p) → ℕ
  | 0, _ => 0
  | r + 1, v => (v 0).val * p ^ r + encodeVec (fun i => v i.succ)

/-- Big-endian base-`p` decoding from `ℕ` to `Fin r → ZMod p`. -/
def decodeVec (p : ℕ) : (r : ℕ) → ℕ → (Fin r → ZMod p)
  | 0, _ => fun i => Fin.elim0 i
  | r + 1, c => Fin.cons ((c / p ^ r : ℕ) : ZMod p) (decodeVec p r (c % p ^ r))

theorem decodeVec_zero (p : ℕ) : ∀ r : ℕ, decodeVec p r 0 = 0
  | 0 => by
      funext i
      exact Fin.elim0 i
  | r + 1 => by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [decodeVec]
      · intro j
        have hj := congrFun (decodeVec_zero p r) j
        simpa [decodeVec] using hj

theorem encodeVec_lt {p r : ℕ} [NeZero p] (v : Fin r → ZMod p) :
    encodeVec v < p ^ r := by
  induction r with
  | zero => simp [encodeVec]
  | succ r ih =>
      simp only [encodeVec, Nat.pow_succ']
      exact mul_add_lt_mul (ZMod.val_lt (v 0)) (ih (fun i => v i.succ))

theorem decodeVec_encodeVec {p r : ℕ} [NeZero p] (v : Fin r → ZMod p) :
    decodeVec p r (encodeVec v) = v := by
  induction r with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ r ih =>
      have hrem : encodeVec (fun i => v i.succ) < p ^ r := encodeVec_lt (fun i => v i.succ)
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [decodeVec, encodeVec, mul_add_div_of_lt hrem]
      · intro j
        have hj := congrFun (ih (fun k => v k.succ)) j
        simpa [decodeVec, encodeVec, mul_add_mod_of_lt hrem] using hj

/-- Pure-`Nat` coordinatewise addition of base-`p` encoded `r`-vectors. -/
def addBase (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, x, y =>
      let pr := p ^ r
      (((x / pr) + (y / pr)) % p) * pr + addBase p r (x % pr) (y % pr)

/-- Pure-`Nat` scalar multiplication of a base-`p` encoded `r`-vector by `a : ℕ`. -/
def scaleBase (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, a, x =>
      let pr := p ^ r
      ((a * (x / pr)) % p) * pr + scaleBase p r a (x % pr)

theorem addBase_lt {p : ℕ} (hp : 0 < p) : ∀ (r x y : ℕ), addBase p r x y < p ^ r
  | 0, _, _ => by simp [addBase]
  | r + 1, x, y => by
      simp only [addBase, Nat.pow_succ']
      exact mul_add_lt_mul (Nat.mod_lt _ hp) (addBase_lt hp r (x % p ^ r) (y % p ^ r))

theorem scaleBase_lt {p : ℕ} (hp : 0 < p) : ∀ (r a x : ℕ), scaleBase p r a x < p ^ r
  | 0, _, _ => by simp [scaleBase]
  | r + 1, a, x => by
      simp only [scaleBase, Nat.pow_succ']
      exact mul_add_lt_mul (Nat.mod_lt _ hp) (scaleBase_lt hp r a (x % p ^ r))

theorem decodeVec_addBase (p : ℕ) [NeZero p] :
    ∀ (r x y : ℕ), decodeVec p r (addBase p r x y) = decodeVec p r x + decodeVec p r y
  | 0, _, _ => by
      funext i
      exact Fin.elim0 i
  | r + 1, x, y => by
      have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      have hrem : addBase p r (x % p ^ r) (y % p ^ r) < p ^ r := addBase_lt hp r _ _
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [decodeVec, addBase, mul_add_div_of_lt hrem, ZMod.natCast_mod, Nat.cast_add]
      · intro j
        have hj := congrFun (decodeVec_addBase p r (x % p ^ r) (y % p ^ r)) j
        simpa [decodeVec, addBase, mul_add_mod_of_lt hrem] using hj

theorem decodeVec_scaleBase (p : ℕ) [NeZero p] :
    ∀ (r a x : ℕ), decodeVec p r (scaleBase p r a x) = (a : ZMod p) • decodeVec p r x
  | 0, _, _ => by
      funext i
      exact Fin.elim0 i
  | r + 1, a, x => by
      have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      have hrem : scaleBase p r a (x % p ^ r) < p ^ r := scaleBase_lt hp r a _
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [decodeVec, scaleBase, mul_add_div_of_lt hrem, ZMod.natCast_mod, Nat.cast_mul,
          smul_eq_mul]
      · intro j
        have hj := congrFun (decodeVec_scaleBase p r a (x % p ^ r)) j
        simpa [decodeVec, scaleBase, mul_add_mod_of_lt hrem] using hj

/-- Single-coordinate point word in `SplitSpace pL pR n`. -/
def pointSplitWord {pL pR n : ℕ} (j : Fin n) (u : ZMod pL) (v : ZMod pR) :
    SplitSpace pL pR n :=
  fun i => if i = j then (u, v) else (0, 0)

/-- Split-radix additive syndrome homomorphism `(ZMod pL × ZMod pR)^n →+ (ZMod pL)^rL × (ZMod pR)^rR`
defined by integer column-code tables `bL, bR : Fin n → ℕ`. -/
def splitSyndromeHom (pL pR n rL rR : ℕ) (bL bR : Fin n → ℕ) :
    SplitSpace pL pR n →+ (Fin rL → ZMod pL) × (Fin rR → ZMod pR) where
  toFun z :=
    (fun k => ∑ j : Fin n, (z j).1 * decodeVec pL rL (bL j) k,
     fun k => ∑ j : Fin n, (z j).2 * decodeVec pR rR (bR j) k)
  map_zero' := by
    ext <;> simp
  map_add' := by
    intro x y
    ext k
    · simp [add_mul, Finset.sum_add_distrib]
    · simp [add_mul, Finset.sum_add_distrib]

theorem splitSyndromeHom_pointSplitWord {pL pR n rL rR : ℕ} (bL bR : Fin n → ℕ)
    (j : Fin n) (u : ZMod pL) (v : ZMod pR) :
    splitSyndromeHom pL pR n rL rR bL bR (pointSplitWord j u v) =
      (u • decodeVec pL rL (bL j), v • decodeVec pR rR (bR j)) := by
  ext k
  · simp only [splitSyndromeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [pointSplitWord]
    · intro i _ hij
      simp [pointSplitWord, hij]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j))
  · simp only [splitSyndromeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [pointSplitWord]
    · intro i _ hij
      simp [pointSplitWord, hij]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j))

/-- Boolean check that the first `rL` columns of `bL` decode to the standard basis of
`Fin rL → ZMod pL`. -/
def checkPlantedIdentityLeft (pL n rL : ℕ) (bL : Fin n → ℕ) (hrL : rL ≤ n) : Bool :=
  (List.finRange rL).all fun k =>
    (List.finRange rL).all fun m =>
      decide (decodeVec pL rL (bL ⟨k.val, Nat.lt_of_lt_of_le k.isLt hrL⟩) m =
        if k = m then 1 else 0)

/-- Boolean check that columns `n - 1 - k` (`k < rR`) of `bR` decode to the standard basis of
`Fin rR → ZMod pR`. -/
def checkPlantedIdentityRight (pR n rR : ℕ) (bR : Fin n → ℕ) (hrR : rR ≤ n) : Bool :=
  (List.finRange rR).all fun k =>
    (List.finRange rR).all fun m =>
      decide (decodeVec pR rR (bR ⟨n - 1 - k.val, by omega⟩) m =
        if k = m then 1 else 0)

/-- Explicit right-inverse `(Fin rL → ZMod pL) × (Fin rR → ZMod pR) → SplitSpace pL pR n`
planting `y.1` on the first `rL` coordinates and `y.2` on the last `rR` coordinates. -/
def splitRightInverse {pL pR n rL rR : ℕ} (_hrL : rL ≤ n) (hrR : rR ≤ n)
    (y : (Fin rL → ZMod pL) × (Fin rR → ZMod pR)) : SplitSpace pL pR n :=
  fun j =>
    (if hL : j.val < rL then y.1 ⟨j.val, hL⟩ else 0,
     if hR : n - rR ≤ j.val then y.2 ⟨n - 1 - j.val, by omega⟩ else 0)

theorem splitSyndromeHom_rightInverse {pL pR n rL rR : ℕ}
    (bL bR : Fin n → ℕ) (hrL : rL ≤ n) (hrR : rR ≤ n)
    (hIdL : checkPlantedIdentityLeft pL n rL bL hrL = true)
    (hIdR : checkPlantedIdentityRight pR n rR bR hrR = true)
    (y : (Fin rL → ZMod pL) × (Fin rR → ZMod pR)) :
    splitSyndromeHom pL pR n rL rR bL bR (splitRightInverse hrL hrR y) = y := by
  have hBasisL : ∀ (k m : Fin rL),
      decodeVec pL rL (bL ⟨k.val, Nat.lt_of_lt_of_le k.isLt hrL⟩) m =
        if k = m then 1 else 0 := by
    intro k m
    unfold checkPlantedIdentityLeft at hIdL
    rw [List.all_eq_true] at hIdL
    have hk := hIdL k (List.mem_finRange k)
    rw [List.all_eq_true] at hk
    exact of_decide_eq_true (hk m (List.mem_finRange m))
  have hBasisR : ∀ (k m : Fin rR),
      decodeVec pR rR (bR ⟨n - 1 - k.val, by omega⟩) m =
        if k = m then 1 else 0 := by
    intro k m
    unfold checkPlantedIdentityRight at hIdR
    rw [List.all_eq_true] at hIdR
    have hk := hIdR k (List.mem_finRange k)
    rw [List.all_eq_true] at hk
    exact of_decide_eq_true (hk m (List.mem_finRange m))
  ext m
  · change (∑ j : Fin n,
      (if hL : j.val < rL then y.1 ⟨j.val, hL⟩ else 0) *
        decodeVec pL rL (bL j) m) = y.1 m
    let jTarget : Fin n := ⟨m.val, Nat.lt_of_lt_of_le m.isLt hrL⟩
    rw [Finset.sum_eq_single jTarget]
    · have hm : jTarget.val < rL := m.isLt
      simp [jTarget, hm, hBasisL m m]
    · intro j _ hjNe
      by_cases hL : j.val < rL
      · let k : Fin rL := ⟨j.val, hL⟩
        have hkm : k ≠ m := by
          intro hEq
          apply hjNe
          apply Fin.ext
          exact congrArg (Fin.val : Fin rL → ℕ) hEq
        have hjEq : j = ⟨k.val, Nat.lt_of_lt_of_le k.isLt hrL⟩ := by ext; rfl
        have hzero : decodeVec pL rL (bL j) m = 0 := by
          simp [hjEq, hBasisL k m, hkm]
        simp [hL, hzero]
      · simp [hL]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ jTarget))
  · change (∑ j : Fin n,
      (if hR : n - rR ≤ j.val then y.2 ⟨n - 1 - j.val, by omega⟩ else 0) *
        decodeVec pR rR (bR j) m) = y.2 m
    let jTarget : Fin n := ⟨n - 1 - m.val, by omega⟩
    rw [Finset.sum_eq_single jTarget]
    · have hm : n - rR ≤ jTarget.val := by
        dsimp [jTarget]
        omega
      have hidx : (⟨n - 1 - jTarget.val, by omega⟩ : Fin rR) = m := by
        ext
        dsimp [jTarget]
        omega
      have hCoeff :
          (if hR : n - rR ≤ jTarget.val then y.2 ⟨n - 1 - jTarget.val, by omega⟩ else 0) =
            y.2 m := by
        simp [hm, hidx]
      rw [hCoeff]
      simp [jTarget, hBasisR m m]
    · intro j _ hjNe
      by_cases hR : n - rR ≤ j.val
      · let k : Fin rR := ⟨n - 1 - j.val, by omega⟩
        have hkm : k ≠ m := by
          intro hEq
          apply hjNe
          apply Fin.ext
          have hkval : n - 1 - j.val = m.val := congrArg (Fin.val : Fin rR → ℕ) hEq
          dsimp [jTarget]
          omega
        have hjEq : j = ⟨n - 1 - k.val, by omega⟩ := by
          ext
          dsimp [k]
          omega
        have hzero : decodeVec pR rR (bR j) m = 0 := by
          simp [hjEq, hBasisR k m, hkm]
        simp [hR, hzero]
      · simp [hR]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ jTarget))

/-- The split-radix kernel covering code in `Word (pL * pR) n`. -/
def splitKernelWordCode (pL pR n rL rR : ℕ) [NeZero pL] [NeZero pR]
    (bL bR : Fin n → ℕ) : Finset (Word (pL * pR) n) :=
  Finset.univ.filter fun w =>
    splitSyndromeHom pL pR n rL rR bL bR (wordEquivSplit pL pR n w) = 0

theorem card_splitKernelWordCode {pL pR n rL rR : ℕ} [NeZero pL] [NeZero pR]
    (bL bR : Fin n → ℕ) (hrL : rL ≤ n) (hrR : rR ≤ n)
    (hIdL : checkPlantedIdentityLeft pL n rL bL hrL = true)
    (hIdR : checkPlantedIdentityRight pR n rR bR hrR = true) :
    (splitKernelWordCode pL pR n rL rR bL bR).card = pL ^ (n - rL) * pR ^ (n - rR) := by
  let π := splitSyndromeHom pL pR n rL rR bL bR
  let σ := splitRightInverse (pL := pL) (pR := pR) hrL hrR
  have hσ : ∀ y, π (σ y) = y := splitSyndromeHom_rightInverse bL bR hrL hrR hIdL hIdR
  have hmul := card_ker_mul_card_eq π σ hσ
  have hQ : Fintype.card ((Fin rL → ZMod pL) × (Fin rR → ZMod pR)) = pL ^ rL * pR ^ rR := by
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  have hG : Fintype.card (SplitSpace pL pR n) = (pL * pR) ^ n := by
    simp [SplitSpace, Fintype.card_pi, Fintype.card_prod, ZMod.card]
  have hkerCard :
      (splitKernelWordCode pL pR n rL rR bL bR).card =
        Fintype.card {k : SplitSpace pL pR n // π k = 0} := by
    unfold splitKernelWordCode
    have hbij :
        (Finset.univ.filter fun w : Word (pL * pR) n => π (wordEquivSplit pL pR n w) = 0).card =
          (Finset.univ.filter fun z : SplitSpace pL pR n => π z = 0).card := by
      refine Finset.card_bij (fun w _ => wordEquivSplit pL pR n w) ?_ ?_ ?_
      · intro w hw
        simpa using hw
      · intro wA _ wB _ hEq
        exact (wordEquivSplit pL pR n).injective hEq
      · intro z hz
        refine ⟨(wordEquivSplit pL pR n).symm z, ?_, (wordEquivSplit pL pR n).apply_symm_apply z⟩
        simpa using hz
    rw [hbij, Fintype.card_subtype]
  rw [hkerCard]
  have hpL : 0 < pL := Nat.pos_of_ne_zero (NeZero.ne pL)
  have hpR : 0 < pR := Nat.pos_of_ne_zero (NeZero.ne pR)
  have hposQ : 0 < pL ^ rL * pR ^ rR := Nat.mul_pos (Nat.pow_pos hpL) (Nat.pow_pos hpR)
  have hpowEq : (pL * pR) ^ n = (pL ^ (n - rL) * pR ^ (n - rR)) * (pL ^ rL * pR ^ rR) := by
    rw [Nat.mul_pow]
    have hLpow : pL ^ n = pL ^ (n - rL) * pL ^ rL := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hrL]
    have hRpow : pR ^ n = pR ^ (n - rR) * pR ^ rR := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hrR]
    rw [hLpow, hRpow]
    ac_rfl
  rw [hQ, hG, hpowEq] at hmul
  exact Nat.eq_of_mul_eq_mul_right hposQ hmul

/-- Balanced binary tree of packed base-`1048576` (`2^20`) integer leaves for `O(log |Q|)`
pure-kernel stack depth. -/
inductive WitTree where
  | pack : ℕ → ℕ → WitTree
  | node : WitTree → WitTree → WitTree

/-- Base `2^20 = 1048576` used to pack up to 16 syndrome witnesses per leaf. -/
def witPackBase : ℕ := 1048576

def checkPack (checkOne : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | idx, k + 1, packed =>
      checkOne idx (packed % witPackBase) &&
        checkPack checkOne (idx + 1) k (packed / witPackBase)

def checkTree (checkOne : ℕ → ℕ → Bool) : WitTree → ℕ → ℕ → Bool
  | .pack cnt packed, lo, hi => (cnt == hi - lo) && checkPack checkOne lo cnt packed
  | .node l r, lo, hi =>
      let mid := (lo + hi) / 2
      checkTree checkOne l lo mid && checkTree checkOne r mid hi

theorem checkPack_sound {checkOne : ℕ → ℕ → Bool} :
    ∀ {lo cnt packed : ℕ},
      checkPack checkOne lo cnt packed = true →
      ∀ idx, lo ≤ idx → idx < lo + cnt → ∃ w, checkOne idx w = true
  | _, 0, _, _, idx, hlo, hhi => by omega
  | lo, k + 1, packed, h, idx, hlo, hhi => by
      simp only [checkPack, Bool.and_eq_true] at h
      by_cases hEq : idx = lo
      · subst hEq
        exact ⟨packed % witPackBase, h.1⟩
      · have hgt : lo + 1 ≤ idx := by omega
        have hlt : idx < (lo + 1) + k := by omega
        exact checkPack_sound h.2 idx hgt hlt

theorem checkTree_sound {checkOne : ℕ → ℕ → Bool} :
    ∀ (t : WitTree) {lo hi : ℕ},
      lo ≤ hi →
      checkTree checkOne t lo hi = true →
      ∀ idx, lo ≤ idx → idx < hi → ∃ w, checkOne idx w = true
  | .pack cnt packed, lo, hi, hle, h, idx, hlo, hhi => by
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at h
      have hhiEq : lo + cnt = hi := by rw [h.1]; omega
      rw [← hhiEq] at hhi
      exact checkPack_sound h.2 idx hlo hhi
  | .node l r, lo, hi, hle, h, idx, hlo, hhi => by
      simp only [checkTree, Bool.and_eq_true] at h
      let mid := (lo + hi) / 2
      have hloMid : lo ≤ mid := by dsimp [mid]; omega
      have hmidHi : mid ≤ hi := by dsimp [mid]; omega
      by_cases hlt : idx < mid
      · exact checkTree_sound l hloMid h.1 idx hlo hlt
      · exact checkTree_sound r hmidHi h.2 idx (by omega) hhi

/-- Pure-`Nat` evaluation of `steps` coordinate perturbations packed in base `n * pL * pR`. -/
def evalWitnessSteps (pL pR n rL rR : ℕ) (bL bR : Fin n → ℕ) :
    ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => some (0, 0)
  | t + 1, w =>
      let stepBase := n * (pL * pR)
      let step := w % stepBase
      let j := step / (pL * pR)
      if hj : j < n then
        let rem := step % (pL * pR)
        let aL := rem / pR
        let aR := rem % pR
        match evalWitnessSteps pL pR n rL rR bL bR t (w / stepBase) with
        | none => none
        | some (accL, accR) =>
            some (addBase pL rL accL (scaleBase pL rL aL (bL ⟨j, hj⟩)),
                  addBase pR rR accR (scaleBase pR rR aR (bR ⟨j, hj⟩)))
      else
        none

/-- Boolean check that packed witness `w` reconstructs syndrome index `idx = idxL * pR^rR + idxR`. -/
def checkSyndromeSteps (pL pR n rL rR R : ℕ) (bL bR : Fin n → ℕ) (idx w : ℕ) : Bool :=
  match evalWitnessSteps pL pR n rL rR bL bR R w with
  | none => false
  | some (accL, accR) =>
      (accL == idx / (pR ^ rR)) && (accR == idx % (pR ^ rR))

theorem evalWitnessSteps_sound {pL pR n rL rR : ℕ} [NeZero pL] [NeZero pR]
    (bL bR : Fin n → ℕ) :
    ∀ (t w accL accR : ℕ),
      evalWitnessSteps pL pR n rL rR bL bR t w = some (accL, accR) →
      ∃ δ : SplitSpace pL pR n,
        splitSyndromeHom pL pR n rL rR bL bR δ =
          (decodeVec pL rL accL, decodeVec pR rR accR) ∧
        (Finset.univ.filter fun j : Fin n => δ j ≠ 0).card ≤ t
  | 0, _, accL, accR, h => by
      simp only [evalWitnessSteps, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨0, ?_, by simp⟩
      rw [map_zero, decodeVec_zero, decodeVec_zero]
      rfl
  | t + 1, w, accL, accR, h => by
      dsimp only [evalWitnessSteps] at h
      split_ifs at h with hj
      generalize hrec :
          evalWitnessSteps pL pR n rL rR bL bR t (w / (n * (pL * pR))) = prevOpt at h
      cases prevOpt with
      | none => simp at h
      | some prev =>
          rcases prev with ⟨prevL, prevR⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases evalWitnessSteps_sound bL bR t (w / (n * (pL * pR))) prevL prevR hrec with
            ⟨δPrev, hSynPrev, hSuppPrev⟩
          let step := w % (n * (pL * pR))
          let rem := step % (pL * pR)
          let aL := rem / pR
          let aR := rem % pR
          let jFin : Fin n := ⟨step / (pL * pR), hj⟩
          let δ : SplitSpace pL pR n :=
            δPrev + pointSplitWord jFin (aL : ZMod pL) (aR : ZMod pR)
          refine ⟨δ, ?_, ?_⟩
          · rw [map_add, hSynPrev, splitSyndromeHom_pointSplitWord,
              decodeVec_addBase pL, decodeVec_addBase pR, decodeVec_scaleBase pL, decodeVec_scaleBase pR]
            rfl
          · have hsub :
                (Finset.univ.filter fun i : Fin n => δ i ≠ 0) ⊆
                  insert jFin (Finset.univ.filter fun i : Fin n => δPrev i ≠ 0) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              by_cases hij : i = jFin
              · rw [hij]
                exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                intro hZero
                apply hi
                simp [δ, pointSplitWord, hij, hZero]
            calc
              (Finset.univ.filter fun i : Fin n => δ i ≠ 0).card
                  ≤ (insert jFin (Finset.univ.filter fun i : Fin n => δPrev i ≠ 0)).card :=
                    Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter fun i : Fin n => δPrev i ≠ 0).card + 1 :=
                    Finset.card_insert_le _ _
              _ ≤ t + 1 := Nat.add_le_add_right hSuppPrev 1

/-- Master Split-Radix Certificate Soundness Theorem: any `WitTree` passing `checkTree` on
`0 .. pL^rL * pR^rR` with planted left/right identity bases certifies an exact covering code of
cardinality `pL ^ (n - rL) * pR ^ (n - rR)` and covering radius `≤ R` over alphabet `pL * pR`. -/
theorem hasExactCoveringCode_of_splitRadixWitTree
    {pL pR n rL rR R : ℕ} [NeZero pL] [NeZero pR]
    (bL bR : Fin n → ℕ) (hrL : rL ≤ n) (hrR : rR ≤ n)
    (hIdL : checkPlantedIdentityLeft pL n rL bL hrL = true)
    (hIdR : checkPlantedIdentityRight pR n rR bR hrR = true)
    (tree : WitTree)
    (hTree :
      checkTree (checkSyndromeSteps pL pR n rL rR R bL bR) tree 0 (pL ^ rL * pR ^ rR) = true) :
    HasExactCoveringCode (pL * pR) n R (pL ^ (n - rL) * pR ^ (n - rR)) := by
  refine ⟨splitKernelWordCode pL pR n rL rR bL bR,
    card_splitKernelWordCode bL bR hrL hrR hIdL hIdR, ?_⟩
  intro x
  let z : SplitSpace pL pR n := wordEquivSplit pL pR n x
  let syn := splitSyndromeHom pL pR n rL rR bL bR z
  let idxL : ℕ := encodeVec syn.1
  let idxR : ℕ := encodeVec syn.2
  have hLtL : idxL < pL ^ rL := encodeVec_lt syn.1
  have hLtR : idxR < pR ^ rR := encodeVec_lt syn.2
  let idx : ℕ := idxL * (pR ^ rR) + idxR
  have hIdxLt : idx < pL ^ rL * pR ^ rR := mul_add_lt_mul hLtL hLtR
  rcases checkTree_sound tree (Nat.zero_le _) hTree idx (Nat.zero_le _) hIdxLt with ⟨w, hw⟩
  unfold checkSyndromeSteps at hw
  generalize hEval : evalWitnessSteps pL pR n rL rR bL bR R w = opt at hw
  cases opt with
  | none => simp at hw
  | some pair =>
      rcases pair with ⟨accL, accR⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      have hAccL : accL = idxL := by
        rw [hw.1]
        exact mul_add_div_of_lt hLtR
      have hAccR : accR = idxR := by
        rw [hw.2]
        exact mul_add_mod_of_lt hLtR
      subst hAccL hAccR
      rcases evalWitnessSteps_sound bL bR R w idxL idxR hEval with ⟨δ, hSynδ, hSuppδ⟩
      have hDec : (decodeVec pL rL idxL, decodeVec pR rR idxR) = syn := by
        ext <;> simp [idxL, idxR, decodeVec_encodeVec]
      rw [hDec] at hSynδ
      let cSplit : SplitSpace pL pR n := z - δ
      let c : Word (pL * pR) n := (wordEquivSplit pL pR n).symm cSplit
      refine ⟨c, ?_, ?_⟩
      · simp only [splitKernelWordCode, Finset.mem_filter, Finset.mem_univ, true_and, c,
          Equiv.apply_symm_apply, cSplit, map_sub, hSynδ]
        exact sub_self syn
      · rw [hammingDist_eq_splitHammingDist]
        simp only [c, Equiv.apply_symm_apply]
        have hEqFilt :
            (Finset.univ.filter fun j : Fin n => z j ≠ cSplit j) =
              (Finset.univ.filter fun j : Fin n => δ j ≠ 0) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, cSplit, Pi.sub_apply]
          have hiff : z j = z j - δ j ↔ δ j = 0 :=
            ⟨fun h => by simpa [eq_comm] using congrArg (fun w => z j - w) h, fun h => by simp [h]⟩
          exact not_congr hiff
        unfold splitHammingDist
        rw [hEqFilt]
        exact hSuppδ

/-- Exact radius-two Hamming ball around `0` in `Fin 7 → ZMod 2`. -/
def binarySevenRadiusTwoBall : Finset (Fin 7 → ZMod 2) :=
  Finset.univ.filter fun u => (Finset.univ.filter fun j : Fin 7 => u j ≠ 0).card ≤ 2

theorem card_binarySevenRadiusTwoBall : binarySevenRadiusTwoBall.card = 29 := by
  decide

/-- Concrete Primary-Component Projection Obstruction for `K_6(7, 2)`:
for any surjective additive homomorphism `πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2)`, no code
`C ⊆ Word 6 7` annihilated on its binary primary component by `πL` can cover `Word 6 7` within
Hamming radius `2` (refuting every split-radix kernel of quotient order `2^5 * 3^b`, including
`2^5 * 3^2 = 288 < 561 = V_6(7, 2)` of code size `972 > 534`). -/
theorem no_senary_seven_two_fiveBinaryRank_splitKernel
    (πL : (Fin 7 → ZMod 2) →+ (Fin 5 → ZMod 2))
    (hSurj : Function.Surjective πL)
    (C : Finset (Word 6 7))
    (hZeroL : ∀ c ∈ C, πL (fun j => (wordEquivSplit 2 3 7 c j).1) = 0) :
    ¬ IsCoveringCode 2 C := by
  intro hCov
  have huniv : (Finset.univ : Finset (Fin 5 → ZMod 2)) ⊆ binarySevenRadiusTwoBall.image πL := by
    intro y _
    rcases hSurj y with ⟨u, rfl⟩
    let xSplit : SplitSpace 2 3 7 := fun j => (u j, 0)
    let xWord : Word 6 7 := (wordEquivSplit 2 3 7).symm xSplit
    rcases hCov xWord with ⟨c, hcMem, hDist⟩
    rw [hammingDist_eq_splitHammingDist] at hDist
    simp only [Equiv.apply_symm_apply] at hDist
    let cL : Fin 7 → ZMod 2 := fun j => (wordEquivSplit 2 3 7 c j).1
    have hDiffMem : u - cL ∈ binarySevenRadiusTwoBall := by
      simp only [binarySevenRadiusTwoBall, Finset.mem_filter, Finset.mem_univ, true_and]
      have hSub :
          (Finset.univ.filter fun j : Fin 7 => (u - cL) j ≠ 0) ⊆
            (Finset.univ.filter fun j : Fin 7 => xSplit j ≠ wordEquivSplit 2 3 7 c j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
          sub_ne_zero] at hj ⊢
        intro hEq
        exact hj (congrArg Prod.fst hEq)
      exact (Finset.card_le_card hSub).trans hDist
    refine Finset.mem_image.2 ⟨u - cL, hDiffMem, ?_⟩
    rw [map_sub, hZeroL c hcMem, sub_zero]
  have hCardUniv : (Finset.univ : Finset (Fin 5 → ZMod 2)).card = 32 := by
    simp [Fintype.card_pi, ZMod.card]
  have hLe : 32 ≤ 29 := by
    calc
      32 = (Finset.univ : Finset (Fin 5 → ZMod 2)).card := hCardUniv.symm
      _ ≤ (binarySevenRadiusTwoBall.image πL).card := Finset.card_le_card huniv
      _ ≤ binarySevenRadiusTwoBall.card := Finset.card_image_le
      _ = 29 := card_binarySevenRadiusTwoBall
  omega

end TruthMines.CoveringCodeBounds
