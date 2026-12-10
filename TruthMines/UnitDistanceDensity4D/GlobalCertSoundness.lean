import TruthMines.UnitDistanceDensity4D.BesselEnvelopes
import TruthMines.UnitDistanceDensity4D.IntervalChecker
import TruthMines.UnitDistanceDensity4D.SixHundredCell
import TruthMines.UnitDistanceDensity4D.SpectralDual

/-!
# Soundness of 4D Global Cut, 600-Cell Shell, Radius, Origin, and Tail Verification

Bridges `checkGlobalData4 hdr boolCuts rads tiers = true` (`IntervalChecker.lean`) to the
real-analytic `ValidAvoidingCut` and `dualProfile` structures (`SpectralDual.lean`):

1. Soundness of `SInt` arithmetic (`sDiffNat`, `sFloorDiv`, `sCeilDiv`), `cdivNat`, list helpers,
   and monomorphic depth-8 radix tries (`RadTrie4`, `AccTrie4`).
2. Certified `2^48`-scale square-root and fourth-root enclosures (`RadiusSound4`) for all 129
   positive radii, plus `TierSpec4` prefix/drop invariants.
3. Construction of `ValidAvoidingCut` from the 120-vertex regular 600-cell shell cut
   (`sixHundredCellCut`) and all 21 rational-coordinate 4D Boolean quadric cuts, and exact
   `SCALE_W = 256 * 10^13` radial decomposition `SCALE_W * dualProfile ... t = radialProfileScaled hdr rads t`.
4. Certified bounds `1 ≤ dualProfile ... 0` and `0 ≤ dualProfile ... t` for all `t ≥ 4096` via the
   Pohlke energy envelopes (`abs_besselJ_two_le_inv_sqrt` and `abs_omega4_le_two_div_x_sqrt`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

noncomputable section

/-! ### Normalization bridges for kernel-primitive `Nat` / `Bool` operations -/

@[simp] theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] theorem nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] theorem nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] theorem nat_div_def (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] theorem nat_mod_def (a b : Nat) : Nat.mod a b = a % b := rfl
@[simp] theorem bool_beq_def (a b : Bool) : Bool.beq a b = (a == b) := rfl

theorem list_mul_sum (c : ℝ) (xs : List ℝ) :
    c * xs.sum = (xs.map fun x => c * x).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [mul_add, ih]

theorem list_sum_map_sub {α : Type} (f g : α → ℝ) (xs : List α) :
    (xs.map f).sum - (xs.map g).sum = (xs.map fun x => f x - g x).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-! ### `SInt` and pure-`Nat` helper soundness -/

def SInt.toReal (a : SInt) : ℝ :=
  if a.neg then -(a.mag : ℝ) else (a.mag : ℝ)

@[simp] theorem sZero_toReal : sZero.toReal = 0 := by
  simp [sZero, SInt.toReal]

@[simp] theorem sOfNat_toReal (n : Nat) : (sOfNat n).toReal = (n : ℝ) := by
  simp [sOfNat, SInt.toReal]

@[simp] theorem sNegNat_toReal (n : Nat) : (sNegNat n).toReal = -(n : ℝ) := by
  simp [sNegNat, SInt.toReal]

@[simp] theorem sNeg_toReal (a : SInt) : (sNeg a).toReal = -a.toReal := by
  cases ha : a.neg <;> simp [sNeg, SInt.toReal, ha]

@[simp] theorem abs_sInt_toReal (a : SInt) : |a.toReal| = (a.mag : ℝ) := by
  unfold SInt.toReal
  cases a.neg <;> simp

theorem sDiffNat_toReal (pos neg : Nat) :
    (sDiffNat pos neg).toReal = (pos : ℝ) - (neg : ℝ) := by
  unfold sDiffNat SInt.toReal
  by_cases h : neg ≤ pos
  · have hb : Nat.ble neg pos = true := Nat.ble_eq.mpr h
    simp only [hb, ↓reduceIte, nat_sub_def, Bool.false_eq_true, Nat.cast_sub h]
  · have hb : Nat.ble neg pos = false :=
      Bool.eq_false_iff.mpr (fun hh => h (Nat.ble_eq.mp hh))
    have h' : pos ≤ neg := Nat.le_of_not_le h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, nat_sub_def, Nat.cast_sub h']
    ring

theorem sAdd_toReal (a b : SInt) : (sAdd a b).toReal = a.toReal + b.toReal := by
  rcases a with ⟨an, am⟩
  rcases b with ⟨bn, bm⟩
  unfold sAdd SInt.toReal
  cases an <;> cases bn
  · simp
  · by_cases hle : bm ≤ am
    · have hble : Nat.ble bm am = true := Nat.ble_eq.mpr hle
      simp only [bool_beq_def, nat_sub_def, hble]; dsimp; rw [Nat.cast_sub hle]; ring
    · have hble : Nat.ble bm am = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : am ≤ bm := Nat.le_of_not_le hle
      simp only [bool_beq_def, nat_sub_def, hble]; dsimp; rw [Nat.cast_sub hle']; ring
  · by_cases hle : bm ≤ am
    · have hble : Nat.ble bm am = true := Nat.ble_eq.mpr hle
      simp only [bool_beq_def, nat_sub_def, hble]; dsimp; rw [Nat.cast_sub hle]; ring
    · have hble : Nat.ble bm am = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : am ≤ bm := Nat.le_of_not_le hle
      simp only [bool_beq_def, nat_sub_def, hble]; dsimp; rw [Nat.cast_sub hle']; ring
  · simp; ring

theorem sSub_toReal (a b : SInt) : (sSub a b).toReal = a.toReal - b.toReal := by
  rw [sSub, sAdd_toReal, sNeg_toReal, sub_eq_add_neg]

theorem sMul_toReal (a b : SInt) : (sMul a b).toReal = a.toReal * b.toReal := by
  rcases a with ⟨an, am⟩
  rcases b with ⟨bn, bm⟩
  unfold sMul SInt.toReal
  cases an <;> cases bn <;> simp

theorem sMulNat_toReal (a : SInt) (n : Nat) : (sMulNat a n).toReal = a.toReal * (n : ℝ) := by
  rcases a with ⟨an, am⟩
  unfold sMulNat SInt.toReal
  cases an <;> simp

theorem nat_div_sub_le_one (m b : Nat) (hb : 1 ≤ b) :
    0 ≤ (m : ℝ) / (b : ℝ) - ((m / b : Nat) : ℝ) ∧
      (m : ℝ) / (b : ℝ) - ((m / b : Nat) : ℝ) ≤ 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have h1 : b * (m / b) ≤ m := Nat.mul_div_le m b
  have h2 : m ≤ b * (m / b + 1) := le_of_lt (Nat.lt_mul_div_succ m (by omega))
  have h1r : (b : ℝ) * ((m / b : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have h2r : (m : ℝ) ≤ (b : ℝ) * (((m / b : Nat) : ℝ) + 1) := by exact_mod_cast h2
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb_pos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]; linarith

theorem cdivNat_bounds (a : Nat) {b : Nat} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) ∧
      (cdivNat a b : ℝ) - (a : ℝ) / (b : ℝ) ≤ 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  unfold cdivNat
  simp only [nat_div_def, nat_add_def, nat_sub_def]
  have hmod : (a + (b - 1)) % b < b := Nat.mod_lt _ (by omega)
  have hdiv : b * ((a + (b - 1)) / b) + (a + (b - 1)) % b = a + (b - 1) :=
    Nat.div_add_mod (a + (b - 1)) b
  have hle1 : a ≤ b * ((a + (b - 1)) / b) := by omega
  have hle2 : b * ((a + (b - 1)) / b) ≤ a + b := by omega
  have hle1r : (a : ℝ) ≤ (b : ℝ) * (((a + (b - 1)) / b : Nat) : ℝ) := by exact_mod_cast hle1
  have hle2r : (b : ℝ) * (((a + (b - 1)) / b : Nat) : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
    exact_mod_cast hle2
  constructor
  · rw [div_le_iff₀ hb_pos]; linarith
  · have hq : (((a + (b - 1)) / b : Nat) : ℝ) - (a : ℝ) / (b : ℝ) =
        ((b : ℝ) * (((a + (b - 1)) / b : Nat) : ℝ) - (a : ℝ)) / (b : ℝ) := by
      field_simp [hb_pos.ne']
    rw [hq, div_le_one hb_pos]; linarith

theorem cdivNat_ge (a : Nat) {b : Nat} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) :=
  (cdivNat_bounds a hb).1

theorem sFloorDiv_bounds (a : SInt) {b : Nat} (hb : 1 ≤ b) :
    (sFloorDiv a b).toReal ≤ a.toReal / (b : ℝ) ∧
      a.toReal / (b : ℝ) - (sFloorDiv a b).toReal ≤ 1 := by
  rcases a with ⟨an, am⟩
  unfold sFloorDiv SInt.toReal
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def]
    have ⟨h0, h1⟩ := nat_div_sub_le_one am b hb
    exact ⟨by linarith, h1⟩
  · simp only [↓reduceIte, neg_div]
    have ⟨h0, h1⟩ := cdivNat_bounds am hb
    exact ⟨by linarith, by linarith⟩

theorem sCeilDiv_bounds (a : SInt) {b : Nat} (hb : 1 ≤ b) :
    a.toReal / (b : ℝ) ≤ (sCeilDiv a b).toReal ∧
      (sCeilDiv a b).toReal - a.toReal / (b : ℝ) ≤ 1 := by
  rcases a with ⟨an, am⟩
  unfold sCeilDiv SInt.toReal
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact cdivNat_bounds am hb
  · simp only [↓reduceIte, nat_div_def, neg_div]
    have ⟨h0, h1⟩ := nat_div_sub_le_one am b hb
    exact ⟨by linarith, by linarith⟩

@[simp] theorem powNat_eq (base k : Nat) : powNat base k = base ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powNat, ih, Nat.pow_succ, Nat.mul_comm]

theorem listLenNat_eq {α : Type} (xs : List α) (acc : Nat) :
    listLenNat xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenNat]
  | cons _ rest ih => simp only [listLenNat, nat_add_def, ih, List.length_cons]; omega

theorem listNthNat_eq {α : Type} (xs : List α) (cur target : Nat) :
    listNthNat xs cur target = if cur ≤ target then xs[target - cur]? else none := by
  induction xs generalizing cur with
  | nil => simp [listNthNat]
  | cons x rest ih =>
    unfold listNthNat
    simp only [Nat.beq_eq, nat_add_def]
    by_cases hct : cur = target
    · subst hct; simp
    · simp only [hct, ↓reduceIte, ih]
      by_cases hle : cur ≤ target
      · have hle1 : cur + 1 ≤ target := by omega
        have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
        simp [hle, hle1, hsub]
      · have hle1 : ¬(cur + 1 ≤ target) := by omega
        simp [hle, hle1]

@[simp] theorem listNthNat_zero {α : Type} (xs : List α) (target : Nat) :
    listNthNat xs 0 target = xs[target]? := by
  rw [listNthNat_eq]; simp

@[simp] theorem listDropNat_eq {α : Type} (k : Nat) (xs : List α) :
    listDropNat k xs = xs.drop k := by
  induction k generalizing xs with
  | zero => simp [listDropNat]
  | succ m ih =>
    cases xs with
    | nil => simp [listDropNat]
    | cons _ rest => simp [listDropNat, ih]

@[simp] theorem listTakeNat_eq {α : Type} (k : Nat) (xs : List α) :
    listTakeNat k xs = xs.take k := by
  induction k generalizing xs with
  | zero => simp [listTakeNat]
  | succ m ih =>
    cases xs with
    | nil => simp [listTakeNat]
    | cons _ rest => simp [listTakeNat, ih]

/-! ### `RadTrie4` and `AccTrie4` soundness -/

theorem radTrieGet_empty (d idx : Nat) :
    radTrieGet d .empty idx = none := by
  cases d <;> simp [radTrieGet]

theorem radTrieGet_set_same :
    ∀ (d idx : Nat), idx < 2 ^ d → ∀ (v : RadiusEntry4) (t : RadTrie4),
      radTrieGet d (radTrieSet d idx v t) idx = some v
  | 0, idx, hlt, v, t => by
    have h0 : idx = 0 := by simpa using hlt
    subst h0; simp [radTrieSet, radTrieGet]
  | d + 1, idx, hlt, v, t => by
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hlt; omega
    unfold radTrieSet
    simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
    split_ifs with hm <;>
      simp only [radTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq, hm, ↓reduceIte] <;>
      exact radTrieGet_set_same d (idx / 2) hdiv v _

theorem radTrieGet_set_ne :
    ∀ (d i j : Nat), i ≠ j → ∀ (v : RadiusEntry4) (t : RadTrie4),
      radTrieGet d (radTrieSet d i v t) j = radTrieGet d t j
  | 0, i, j, hne, v, t => by
    unfold radTrieSet; simp only [Nat.beq_eq]
    split_ifs with hi
    · subst hi
      have hj : ¬(j = 0) := fun h => hne h.symm
      cases t <;> simp [radTrieGet, Nat.beq_eq, hj]
    · rfl
  | d + 1, i, j, hne, v, t => by
    cases t with
    | empty =>
      unfold radTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him <;> simp only [radTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq] <;>
        split_ifs with hjm
      · rw [radTrieGet_set_ne d (i / 2) (j / 2) (by omega), radTrieGet_empty]
      · exact radTrieGet_empty d (j / 2)
      · exact radTrieGet_empty d (j / 2)
      · rw [radTrieGet_set_ne d (i / 2) (j / 2) (by omega), radTrieGet_empty]
    | leaf _ =>
      unfold radTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him <;> simp only [radTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq] <;>
        split_ifs with hjm
      · rw [radTrieGet_set_ne d (i / 2) (j / 2) (by omega), radTrieGet_empty]
      · exact radTrieGet_empty d (j / 2)
      · exact radTrieGet_empty d (j / 2)
      · rw [radTrieGet_set_ne d (i / 2) (j / 2) (by omega), radTrieGet_empty]
    | branch l r =>
      unfold radTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him <;> simp only [radTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq] <;>
        split_ifs with hjm
      · exact radTrieGet_set_ne d (i / 2) (j / 2) (by omega) v l
      · rfl
      · rfl
      · exact radTrieGet_set_ne d (i / 2) (j / 2) (by omega) v r

theorem buildRadTrie4_get (rs : List RadiusEntry4) (idx : Nat) (t : RadTrie4)
    (hlen : idx + rs.length ≤ 2 ^ TRIE_DEPTH4) (k : Nat) :
    radTrieGet TRIE_DEPTH4 (buildRadTrie4 rs idx t) k =
      if idx ≤ k ∧ k < idx + rs.length then rs[k - idx]?
      else radTrieGet TRIE_DEPTH4 t k := by
  induction rs generalizing idx t with
  | nil => simp [buildRadTrie4]
  | cons r rest ih =>
    simp only [List.length_cons] at hlen ⊢
    unfold buildRadTrie4; simp only [nat_add_def]
    rw [ih (idx + 1) _ (by omega)]
    by_cases hk : k = idx
    · subst hk
      have hlt : k < 2 ^ TRIE_DEPTH4 := by omega
      have hcond2 : k ≤ k ∧ k < k + (rest.length + 1) := by omega
      simp [hcond2, radTrieGet_set_same TRIE_DEPTH4 k hlt]
    · rw [radTrieGet_set_ne TRIE_DEPTH4 idx k (Ne.symm hk)]
      by_cases h1 : idx + 1 ≤ k ∧ k < idx + 1 + rest.length
      · have h2 : idx ≤ k ∧ k < idx + (rest.length + 1) := by omega
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        simp [h1, h2, hsub]
      · have h2 : ¬(idx ≤ k ∧ k < idx + (rest.length + 1)) := by omega
        simp only [h1, h2, ↓reduceIte]

theorem buildRadTrie4_zero_get (rads : List RadiusEntry4)
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH4) (k : Nat) :
    radTrieGet TRIE_DEPTH4 (buildRadTrie4 rads 0 .empty) k = rads[k]? := by
  rw [buildRadTrie4_get rads 0 .empty (by simpa using hlen) k, radTrieGet_empty]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  by_cases hk : k < rads.length
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

theorem accTrieGet_empty (d idx : Nat) :
    accTrieGet d .empty idx = (0, 0) := by
  cases d <;> simp [accTrieGet]

theorem accTrieGet_set_same :
    ∀ (d idx : Nat), idx < 2 ^ d → ∀ (p n : Nat) (t : AccTrie4),
      accTrieGet d (accTrieSet d idx p n t) idx = (p, n)
  | 0, idx, hlt, p, n, t => by
    have h0 : idx = 0 := by simpa using hlt
    subst h0; simp [accTrieSet, accTrieGet]
  | d + 1, idx, hlt, p, n, t => by
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hlt; omega
    unfold accTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
    split_ifs with hm <;>
      simp only [accTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq, hm, ↓reduceIte] <;>
      exact accTrieGet_set_same d (idx / 2) hdiv p n _

theorem accTrieGet_set_ne :
    ∀ (d i j : Nat), i ≠ j → ∀ (p n : Nat) (t : AccTrie4),
      accTrieGet d (accTrieSet d i p n t) j = accTrieGet d t j
  | 0, i, j, hne, p, n, t => by
    unfold accTrieSet; simp only [Nat.beq_eq]
    split_ifs with hi
    · subst hi
      have hj : ¬(j = 0) := fun h => hne h.symm
      cases t <;> simp [accTrieGet, Nat.beq_eq, hj]
    · rfl
  | d + 1, i, j, hne, p, n, t => by
    cases t with
    | empty =>
      unfold accTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him <;> simp only [accTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq] <;>
        split_ifs with hjm
      · rw [accTrieGet_set_ne d (i / 2) (j / 2) (by omega), accTrieGet_empty]
      · exact accTrieGet_empty d (j / 2)
      · exact accTrieGet_empty d (j / 2)
      · rw [accTrieGet_set_ne d (i / 2) (j / 2) (by omega), accTrieGet_empty]
    | leaf _ _ =>
      unfold accTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him <;> simp only [accTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq] <;>
        split_ifs with hjm
      · rw [accTrieGet_set_ne d (i / 2) (j / 2) (by omega), accTrieGet_empty]
      · exact accTrieGet_empty d (j / 2)
      · exact accTrieGet_empty d (j / 2)
      · rw [accTrieGet_set_ne d (i / 2) (j / 2) (by omega), accTrieGet_empty]
    | branch l r =>
      unfold accTrieSet; simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him <;> simp only [accTrieGet, nat_mod_def, nat_div_def, Nat.beq_eq] <;>
        split_ifs with hjm
      · exact accTrieGet_set_ne d (i / 2) (j / 2) (by omega) p n l
      · rfl
      · rfl
      · exact accTrieGet_set_ne d (i / 2) (j / 2) (by omega) p n r

def pairDiffReal4 (p : Nat × Nat) : ℝ :=
  (p.1 : ℝ) - (p.2 : ℝ)

def entrySignReal4 (cPos : Bool) (cMag : Nat) : ℝ :=
  if cPos then (cMag : ℝ) else -(cMag : ℝ)

def cutEntriesWeightAt4 (weightNum targetRadIdx : Nat) (es : List RawCutEntry4) : ℝ :=
  (es.map fun e =>
    if e.radIdx = targetRadIdx then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag else 0).sum

def boolCutsWeightAt4 (targetRadIdx : Nat) (cuts : List RawBoolCut4) : ℝ :=
  (cuts.map fun c => cutEntriesWeightAt4 c.weightNum targetRadIdx c.entries).sum

theorem accTrieGet_accumEntries4 (weightNum : Nat) (es : List RawCutEntry4)
    (acc : AccTrie4) {targetRadIdx : Nat} (ht : targetRadIdx < 2 ^ TRIE_DEPTH4) :
    pairDiffReal4 (accTrieGet TRIE_DEPTH4 (accumEntriesTrie4 weightNum es acc) targetRadIdx) =
      pairDiffReal4 (accTrieGet TRIE_DEPTH4 acc targetRadIdx) +
        cutEntriesWeightAt4 weightNum targetRadIdx es := by
  induction es generalizing acc with
  | nil => simp [accumEntriesTrie4, cutEntriesWeightAt4]
  | cons e rest ih =>
    have hcons : cutEntriesWeightAt4 weightNum targetRadIdx (e :: rest) =
        (if e.radIdx = targetRadIdx then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag else 0) +
        cutEntriesWeightAt4 weightNum targetRadIdx rest := by
      simp [cutEntriesWeightAt4]
    rw [hcons]
    unfold accumEntriesTrie4
    rw [ih]
    by_cases heq : e.radIdx = targetRadIdx
    · subst heq
      simp only [↓reduceIte]
      cases hc : e.cPos <;>
        simp [accTrieGet_set_same TRIE_DEPTH4 e.radIdx ht, pairDiffReal4, entrySignReal4] <;>
        ring
    · simp only [heq, ↓reduceIte, zero_add]
      cases hc : e.cPos <;>
        simp [accTrieGet_set_ne TRIE_DEPTH4 e.radIdx targetRadIdx heq]

theorem accTrieGet_buildAccTrie4 (cuts : List RawBoolCut4) (acc : AccTrie4)
    {targetRadIdx : Nat} (ht : targetRadIdx < 2 ^ TRIE_DEPTH4) :
    pairDiffReal4 (accTrieGet TRIE_DEPTH4 (buildAccTrie4 cuts acc) targetRadIdx) =
      pairDiffReal4 (accTrieGet TRIE_DEPTH4 acc targetRadIdx) +
        boolCutsWeightAt4 targetRadIdx cuts := by
  induction cuts generalizing acc with
  | nil => simp [buildAccTrie4, boolCutsWeightAt4]
  | cons c rest ih =>
    have hcons : boolCutsWeightAt4 targetRadIdx (c :: rest) =
        cutEntriesWeightAt4 c.weightNum targetRadIdx c.entries +
          boolCutsWeightAt4 targetRadIdx rest := by
      simp [boolCutsWeightAt4]
    unfold buildAccTrie4
    rw [hcons, ih, accTrieGet_accumEntries4 c.weightNum c.entries acc ht]
    ring

/-! ### `RadiusEntry4` and `TierSpec4` enclosure soundness -/

def radReal4 (r : RadiusEntry4) : ℝ :=
  Real.sqrt ((r.r2Num : ℝ) / (r.r2Den : ℝ))

def radCoeffSign4 (r : RadiusEntry4) : ℝ :=
  entrySignReal4 r.dPos r.dMag

structure RadiusSound4 (r : RadiusEntry4) : Prop where
  r2Num_pos : 1 ≤ r.r2Num
  r2Den_pos : 1 ≤ r.r2Den
  rHi_pos : 1 ≤ r.rHi
  rHi_ub : r.rHi + 1 ≤ TWO_B_HI
  invR32_pos : 1 ≤ r.invR32Lo
  rad_pos : 0 < radReal4 r
  rad_le_two : radReal4 r ≤ 2
  rad_sq : (radReal4 r) ^ 2 = (r.r2Num : ℝ) / (r.r2Den : ℝ)
  rHi_le : (r.rHi : ℝ) ≤ (B_HI : ℝ) * radReal4 r
  le_rHi1 : (B_HI : ℝ) * radReal4 r ≤ (r.rHi : ℝ) + 1
  invR32_lo : (r.invR32Lo : ℝ) / (B_HI : ℝ) ≤ 1 / (radReal4 r * Real.sqrt (radReal4 r))
  invR32_hi : 1 / (radReal4 r * Real.sqrt (radReal4 r)) ≤ ((r.invR32Lo : ℝ) + 1) / (B_HI : ℝ)
  w32_lo : (r.w32Lo : ℝ) ≤
    (B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r))
  w32_ub :
    (B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r)) ≤ (r.w32Ub : ℝ)
  curvMax_ub : (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 / 4 ≤ (r.curvMaxUb : ℝ)
  curvC1_ub :
    (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * ((radReal4 r) ^ 2 / (radReal4 r * Real.sqrt (radReal4 r))) ≤
      (r.curvC1Ub : ℝ)
  curvC2_ub :
    (B_SUB : ℝ) * 6 * (r.dMag : ℝ) * (radReal4 r / (radReal4 r * Real.sqrt (radReal4 r))) ≤
      (r.curvC2Ub : ℝ)
  tail4_ge : 4 ≤ radReal4 r * (T_TAIL : ℝ)

theorem checkRadiusEntry4_sound {r : RadiusEntry4} (h : checkRadiusEntry4 r = true) :
    RadiusSound4 r := by
  unfold checkRadiusEntry4 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def, powNat_eq] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnum, hden⟩, hrHi⟩, hrUb⟩, hinvPos⟩, ⟨hsq1, hsq2⟩⟩, ⟨hinv1, hinv2⟩⟩,
      ⟨hw1, hw2⟩⟩, hcmax⟩, hcc1⟩, hcc2⟩, htail4⟩
  have hnumR : (0 : ℝ) < (r.r2Num : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hdiv_pos : 0 < (r.r2Num : ℝ) / (r.r2Den : ℝ) := div_pos hnumR hdenR
  have hrad_pos : 0 < radReal4 r := Real.sqrt_pos.mpr hdiv_pos
  have hrad_sq : (radReal4 r) ^ 2 = (r.r2Num : ℝ) / (r.r2Den : ℝ) := Real.sq_sqrt hdiv_pos.le
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hBHISQ : (B_HI_SQ : ℝ) = (B_HI : ℝ) ^ 2 := by unfold B_HI_SQ B_HI; norm_num
  have hBHI4 : (B_HI_4 : ℝ) = (B_HI : ℝ) ^ 4 := by unfold B_HI_4 B_HI; norm_num
  have hTWOBHI : (TWO_B_HI : ℝ) = 2 * (B_HI : ℝ) := by unfold TWO_B_HI B_HI; norm_num
  have hsq1R : (r.rHi : ℝ) * (r.rHi : ℝ) * (r.r2Den : ℝ) ≤ (B_HI_SQ : ℝ) * (r.r2Num : ℝ) := by
    exact_mod_cast hsq1
  have hsq2R : (B_HI_SQ : ℝ) * (r.r2Num : ℝ) ≤
      ((r.rHi : ℝ) + 1) * ((r.rHi : ℝ) + 1) * (r.r2Den : ℝ) := by
    exact_mod_cast hsq2
  have hrHi_le : (r.rHi : ℝ) ≤ (B_HI : ℝ) * radReal4 r := by
    have hsq : (r.rHi : ℝ) ^ 2 ≤ ((B_HI : ℝ) * radReal4 r) ^ 2 := by
      rw [mul_pow, ← hBHISQ, hrad_sq, mul_div_assoc', le_div_iff₀ hdenR]
      nlinarith
    nlinarith [(Nat.cast_nonneg (α := ℝ) r.rHi), mul_nonneg hBHI_pos.le hrad_pos.le]
  have hle_rHi1 : (B_HI : ℝ) * radReal4 r ≤ (r.rHi : ℝ) + 1 := by
    have hsq : ((B_HI : ℝ) * radReal4 r) ^ 2 ≤ ((r.rHi : ℝ) + 1) ^ 2 := by
      rw [mul_pow, ← hBHISQ, hrad_sq, mul_div_assoc', div_le_iff₀ hdenR]
      nlinarith
    nlinarith [(Nat.cast_nonneg (α := ℝ) r.rHi), mul_nonneg hBHI_pos.le hrad_pos.le]
  have hrad_le_two : radReal4 r ≤ 2 := by
    have hubR : (r.rHi : ℝ) + 1 ≤ (TWO_B_HI : ℝ) := by exact_mod_cast hrUb
    rw [hTWOBHI] at hubR
    have : (B_HI : ℝ) * radReal4 r ≤ 2 * (B_HI : ℝ) := hle_rHi1.trans hubR
    nlinarith
  have hrr_pos : 0 < radReal4 r * Real.sqrt (radReal4 r) :=
    mul_pos hrad_pos (Real.sqrt_pos.mpr hrad_pos)
  have hrr_pow4 : (radReal4 r * Real.sqrt (radReal4 r)) ^ 4 =
      ((r.r2Num : ℝ) ^ 3) / ((r.r2Den : ℝ) ^ 3) := by
    have hs2 : (Real.sqrt (radReal4 r)) ^ 2 = radReal4 r := Real.sq_sqrt hrad_pos.le
    calc (radReal4 r * Real.sqrt (radReal4 r)) ^ 4
      _ = (radReal4 r) ^ 4 * ((Real.sqrt (radReal4 r)) ^ 2) ^ 2 := by ring
      _ = ((radReal4 r) ^ 2) ^ 3 := by rw [hs2]; ring
      _ = ((r.r2Num : ℝ) ^ 3) / ((r.r2Den : ℝ) ^ 3) := by rw [hrad_sq, div_pow]
  have hinv_lo : (r.invR32Lo : ℝ) / (B_HI : ℝ) ≤ 1 / (radReal4 r * Real.sqrt (radReal4 r)) := by
    have h1R : (r.invR32Lo : ℝ) ^ 4 * (r.r2Num : ℝ) ^ 3 ≤
        (B_HI_4 : ℝ) * (r.r2Den : ℝ) ^ 3 := by exact_mod_cast hinv1
    rw [hBHI4] at h1R
    have hlhs_nn : 0 ≤ (r.invR32Lo : ℝ) / (B_HI : ℝ) := div_nonneg (Nat.cast_nonneg _) hBHI_pos.le
    have hrhs_nn : 0 ≤ 1 / (radReal4 r * Real.sqrt (radReal4 r)) := by positivity
    refine (pow_le_pow_iff_left₀ hlhs_nn hrhs_nn (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [div_pow, div_pow, one_pow, hrr_pow4, one_div_div,
      div_le_div_iff₀ (pow_pos hBHI_pos 4) (pow_pos hnumR 3)]
    linarith
  have hinv_hi :
      1 / (radReal4 r * Real.sqrt (radReal4 r)) ≤ ((r.invR32Lo : ℝ) + 1) / (B_HI : ℝ) := by
    have h2R : (B_HI_4 : ℝ) * (r.r2Den : ℝ) ^ 3 ≤
        ((r.invR32Lo : ℝ) + 1) ^ 4 * (r.r2Num : ℝ) ^ 3 := by exact_mod_cast hinv2
    rw [hBHI4] at h2R
    have hlhs_nn : 0 ≤ 1 / (radReal4 r * Real.sqrt (radReal4 r)) := by positivity
    have hrhs_nn : 0 ≤ ((r.invR32Lo : ℝ) + 1) / (B_HI : ℝ) := by positivity
    refine (pow_le_pow_iff_left₀ hlhs_nn hrhs_nn (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [div_pow, div_pow, one_pow, hrr_pow4, one_div_div,
      div_le_div_iff₀ (pow_pos hnumR 3) (pow_pos hBHI_pos 4)]
    linarith
  have hw_lo : (r.w32Lo : ℝ) ≤
      (B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r)) := by
    have hw1R : (r.w32Lo : ℝ) * (B_HI : ℝ) ≤
        (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * (r.invR32Lo : ℝ) := by exact_mod_cast hw1
    calc (r.w32Lo : ℝ)
      _ ≤ (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * ((r.invR32Lo : ℝ) / (B_HI : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hBHI_pos]; linarith
      _ ≤ (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * (1 / (radReal4 r * Real.sqrt (radReal4 r))) :=
          mul_le_mul_of_nonneg_left hinv_lo (by positivity)
      _ = (B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r)) := by ring
  have hw_ub :
      (B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r)) ≤ (r.w32Ub : ℝ) := by
    have hw2R : (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * ((r.invR32Lo : ℝ) + 1) ≤
        (r.w32Ub : ℝ) * (B_HI : ℝ) := by exact_mod_cast hw2
    calc (B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r))
      _ = (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * (1 / (radReal4 r * Real.sqrt (radReal4 r))) := by ring
      _ ≤ (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * (((r.invR32Lo : ℝ) + 1) / (B_HI : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_hi (by positivity)
      _ ≤ (r.w32Ub : ℝ) := by rw [mul_div_assoc', div_le_iff₀ hBHI_pos]; linarith
  have hcmax_ub : (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 / 4 ≤ (r.curvMaxUb : ℝ) := by
    have hcR : (B_SUB : ℝ) * (r.dMag : ℝ) * (r.r2Num : ℝ) ≤
        (r.curvMaxUb : ℝ) * 4 * (r.r2Den : ℝ) := by exact_mod_cast hcmax
    rw [hrad_sq, mul_div_assoc', div_div, div_le_iff₀ (by positivity)]
    linarith
  have hcc1_ub :
      (B_SUB : ℝ) * 2 * (r.dMag : ℝ) *
        ((radReal4 r) ^ 2 / (radReal4 r * Real.sqrt (radReal4 r))) ≤ (r.curvC1Ub : ℝ) := by
    have hc1R : (B_SUB : ℝ) * 2 * (r.dMag : ℝ) * (r.r2Num : ℝ) * ((r.invR32Lo : ℝ) + 1) ≤
        (r.curvC1Ub : ℝ) * (B_HI : ℝ) * (r.r2Den : ℝ) := by exact_mod_cast hcc1
    calc (B_SUB : ℝ) * 2 * (r.dMag : ℝ) *
            ((radReal4 r) ^ 2 / (radReal4 r * Real.sqrt (radReal4 r)))
      _ = ((B_SUB : ℝ) * 2 * (r.dMag : ℝ) * ((r.r2Num : ℝ) / (r.r2Den : ℝ))) *
            (1 / (radReal4 r * Real.sqrt (radReal4 r))) := by rw [hrad_sq]; ring
      _ ≤ ((B_SUB : ℝ) * 2 * (r.dMag : ℝ) * ((r.r2Num : ℝ) / (r.r2Den : ℝ))) *
            (((r.invR32Lo : ℝ) + 1) / (B_HI : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_hi (by positivity)
      _ = ((B_SUB : ℝ) * 2 * (r.dMag : ℝ) * (r.r2Num : ℝ) * ((r.invR32Lo : ℝ) + 1)) /
            ((B_HI : ℝ) * (r.r2Den : ℝ)) := by ring
      _ ≤ (r.curvC1Ub : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
  have hcc2_ub :
      (B_SUB : ℝ) * 6 * (r.dMag : ℝ) *
        (radReal4 r / (radReal4 r * Real.sqrt (radReal4 r))) ≤ (r.curvC2Ub : ℝ) := by
    have hc2R : (B_SUB : ℝ) * 6 * (r.dMag : ℝ) * ((r.rHi : ℝ) + 1) * ((r.invR32Lo : ℝ) + 1) ≤
        (r.curvC2Ub : ℝ) * (B_HI_SQ : ℝ) := by exact_mod_cast hcc2
    rw [hBHISQ] at hc2R
    have hr_ub : radReal4 r ≤ ((r.rHi : ℝ) + 1) / (B_HI : ℝ) := by
      rw [le_div_iff₀ hBHI_pos]; linarith
    calc (B_SUB : ℝ) * 6 * (r.dMag : ℝ) *
            (radReal4 r / (radReal4 r * Real.sqrt (radReal4 r)))
      _ = (B_SUB : ℝ) * 6 * (r.dMag : ℝ) *
            (radReal4 r * (1 / (radReal4 r * Real.sqrt (radReal4 r)))) := by ring
      _ ≤ (B_SUB : ℝ) * 6 * (r.dMag : ℝ) *
            ((((r.rHi : ℝ) + 1) / (B_HI : ℝ)) * (((r.invR32Lo : ℝ) + 1) / (B_HI : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hr_ub hinv_hi (by positivity) (by positivity)
      _ = ((B_SUB : ℝ) * 6 * (r.dMag : ℝ) * ((r.rHi : ℝ) + 1) * ((r.invR32Lo : ℝ) + 1)) /
            ((B_HI : ℝ) ^ 2) := by ring
      _ ≤ (r.curvC2Ub : ℝ) := by rw [div_le_iff₀ (pow_pos hBHI_pos 2)]; linarith
  have htail4_ge : 4 ≤ radReal4 r * (T_TAIL : ℝ) := by
    have htR : (r.r2Den : ℝ) ≤ (r.r2Num : ℝ) * 1048576 := by exact_mod_cast htail4
    have hT : (T_TAIL : ℝ) = 4096 := by unfold T_TAIL; norm_num
    rw [hT]
    have hsq : (4 : ℝ) ^ 2 ≤ (radReal4 r * 4096) ^ 2 := by
      rw [mul_pow, hrad_sq, div_mul_eq_mul_div, le_div_iff₀ hdenR]
      linarith
    nlinarith [hrad_pos]
  exact ⟨hnum, hden, hrHi, hrUb, hinvPos, hrad_pos, hrad_le_two, hrad_sq, hrHi_le, hle_rHi1,
    hinv_lo, hinv_hi, hw_lo, hw_ub, hcmax_ub, hcc1_ub, hcc2_ub, htail4_ge⟩

theorem checkAllRadii4_sound {rads : List RadiusEntry4} (h : checkAllRadii4 rads = true) :
    ∀ r ∈ rads, RadiusSound4 r := by
  induction rads with
  | nil => intro _ hm; simp at hm
  | cons r rs ih =>
    simp only [checkAllRadii4, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact checkRadiusEntry4_sound h.1
    · exact ih h.2 x hmem

theorem checkAllDroppedGe4_sound {minLoNum : Nat} {rs : List RadiusEntry4}
    (hrs : ∀ r ∈ rs, RadiusSound4 r)
    (h : checkAllDroppedGe4 (minLoNum * minLoNum) rs = true) :
    ∀ r ∈ rs, ∀ s : ℝ, (minLoNum : ℝ) / 256 ≤ s → 4 ≤ radReal4 r * s := by
  induction rs with
  | nil => intro _ hm; simp at hm
  | cons r rest ih =>
    simp only [checkAllDroppedGe4, Bool.and_eq_true, Nat.ble_eq, nat_mul_def] at h
    intro x hx s hs
    have hRS := hrs x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · have h1R : 1048576 * (x.r2Den : ℝ) ≤ (x.r2Num : ℝ) * ((minLoNum : ℝ) ^ 2) := by
        have : 1048576 * x.r2Den ≤ x.r2Num * (minLoNum * minLoNum) := h.1
        have hcast : (1048576 : ℝ) * (x.r2Den : ℝ) ≤
            (x.r2Num : ℝ) * ((minLoNum : ℝ) * (minLoNum : ℝ)) := by exact_mod_cast this
        linarith
      have hdenR : (0 : ℝ) < (x.r2Den : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega))
      have hsq : (4 : ℝ) ^ 2 ≤ (radReal4 x * ((minLoNum : ℝ) / 256)) ^ 2 := by
        rw [mul_pow, hRS.rad_sq, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
        linarith
      have hmin_ge : 4 ≤ radReal4 x * ((minLoNum : ℝ) / 256) := by
        have hnn : 0 ≤ radReal4 x * ((minLoNum : ℝ) / 256) :=
          mul_nonneg hRS.rad_pos.le (by positivity)
        nlinarith
      exact hmin_ge.trans (mul_le_mul_of_nonneg_left hs hRS.rad_pos.le)
    · exact ih (fun y hy => hrs y (List.mem_cons_of_mem r hy)) h.2 x hmem s hs

/-! ### 4D Boolean Quadric Cut Construction and Exact `dualProfile` Aggregation -/

def natQuadToSpace4 (coordDen : Nat) (p : Nat × Nat × Nat × Nat) : Space4 :=
  WithLp.toLp 2 fun k : Fin 4 =>
    (match k.val with
      | 0 => (p.1 : ℝ)
      | 1 => (p.2.1 : ℝ)
      | 2 => (p.2.2.1 : ℝ)
      | _ => (p.2.2.2 : ℝ)) / (coordDen : ℝ)

theorem natAbsDiff_sq_eq4 (a b : Nat) :
    ((natAbsDiff a b : Nat) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold natAbsDiff; simp only [nat_add_def, nat_sub_def]
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]

theorem norm_sq_natQuadToSpace4_sub {coordDen : Nat} (hc : 1 ≤ coordDen)
    (a b : Nat × Nat × Nat × Nat) :
    ‖natQuadToSpace4 coordDen b - natQuadToSpace4 coordDen a‖ ^ 2 =
      (sqDistNatPt4 a b : ℝ) / ((coordDen : ℝ) ^ 2) := by
  have hcR : (0 : ℝ) < (coordDen : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : (natQuadToSpace4 coordDen b - natQuadToSpace4 coordDen a) 0 =
      (b.1 : ℝ) / (coordDen : ℝ) - (a.1 : ℝ) / (coordDen : ℝ) := rfl
  have h1 : (natQuadToSpace4 coordDen b - natQuadToSpace4 coordDen a) 1 =
      (b.2.1 : ℝ) / (coordDen : ℝ) - (a.2.1 : ℝ) / (coordDen : ℝ) := rfl
  have h2 : (natQuadToSpace4 coordDen b - natQuadToSpace4 coordDen a) 2 =
      (b.2.2.1 : ℝ) / (coordDen : ℝ) - (a.2.2.1 : ℝ) / (coordDen : ℝ) := rfl
  have h3 : (natQuadToSpace4 coordDen b - natQuadToSpace4 coordDen a) 3 =
      (b.2.2.2 : ℝ) / (coordDen : ℝ) - (a.2.2.2 : ℝ) / (coordDen : ℝ) := rfl
  rw [h0, h1, h2, h3]
  unfold sqDistNatPt4
  simp only [nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_mul]
  have hd0 := natAbsDiff_sq_eq4 a.1 b.1
  have hd1 := natAbsDiff_sq_eq4 a.2.1 b.2.1
  have hd2 := natAbsDiff_sq_eq4 a.2.2.1 b.2.2.1
  have hd3 := natAbsDiff_sq_eq4 a.2.2.2 b.2.2.2
  have hsum :
      ((b.1 : ℝ) / (coordDen : ℝ) - (a.1 : ℝ) / (coordDen : ℝ)) ^ 2 +
      ((b.2.1 : ℝ) / (coordDen : ℝ) - (a.2.1 : ℝ) / (coordDen : ℝ)) ^ 2 +
      ((b.2.2.1 : ℝ) / (coordDen : ℝ) - (a.2.2.1 : ℝ) / (coordDen : ℝ)) ^ 2 +
      ((b.2.2.2 : ℝ) / (coordDen : ℝ) - (a.2.2.2 : ℝ) / (coordDen : ℝ)) ^ 2 =
      (((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2.1 : ℝ) - (b.2.1 : ℝ)) ^ 2 +
        ((a.2.2.1 : ℝ) - (b.2.2.1 : ℝ)) ^ 2 + ((a.2.2.2 : ℝ) - (b.2.2.2 : ℝ)) ^ 2) /
        ((coordDen : ℝ) ^ 2) := by
    field_simp [hcR.ne']
    ring
  rw [hsum, ← hd0, ← hd1, ← hd2, ← hd3]
  ring

def maskOfFn4 : (m : Nat) → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * maskOfFn4 k (fun i => f (i + 1))

theorem maskOfFn4_lt_pow (m : Nat) (f : Nat → Bool) : maskOfFn4 m f < 2 ^ m := by
  induction m generalizing f with
  | zero => simp [maskOfFn4]
  | succ k ih =>
    have hk := ih (fun i => f (i + 1))
    unfold maskOfFn4; rw [Nat.pow_succ]
    cases f 0 <;> (simp; omega)

theorem maskBit4_maskOfFn4 (m : Nat) (f : Nat → Bool) :
    ∀ idx < m, maskBit4 (maskOfFn4 m f) idx = f idx := by
  induction m generalizing f with
  | zero => intro _ h; omega
  | succ k ih =>
    intro idx hidx
    cases idx with
    | zero =>
      unfold maskBit4 maskOfFn4
      simp only [powNat_eq, pow_zero, nat_div_def, nat_mod_def, Nat.div_one]
      cases hf0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hm0 : (2 * maskOfFn4 k (fun i => f (i + 1))) % 2 = 0 := by omega
        rw [hm0]; rfl
      · simp only [↓reduceIte]
        have hm1 : (1 + 2 * maskOfFn4 k (fun i => f (i + 1))) % 2 = 1 := by omega
        rw [hm1]; rfl
    | succ j =>
      have hj : j < k := by omega
      have hstep : maskBit4 (maskOfFn4 (k + 1) f) (j + 1) =
          maskBit4 (maskOfFn4 k (fun i => f (i + 1))) j := by
        unfold maskBit4
        simp only [powNat_eq, nat_div_def, nat_mod_def]
        have hval : maskOfFn4 (k + 1) f =
            (if f 0 then 1 else 0) + 2 * maskOfFn4 k (fun i => f (i + 1)) := rfl
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hval, hpow, ← Nat.div_div_eq_div_mul]
        have hdiv2 : ((if f 0 then 1 else 0) + 2 * maskOfFn4 k (fun i => f (i + 1))) / 2 =
            maskOfFn4 k (fun i => f (i + 1)) := by
          cases f 0 <;> (simp; try omega)
        rw [hdiv2]
      rw [hstep, ih (fun i => f (i + 1)) j hj]

theorem checkAllMasks4_at {entries : List RawCutEntry4} :
    ∀ (bound mask : Nat), mask ≤ bound → checkAllMasks4 entries bound = true →
      checkCutMask4 entries mask = true
  | 0, mask, hle, h => by
    have hm : mask = 0 := by omega
    subst hm; simpa [checkAllMasks4] using h
  | b + 1, mask, hle, h => by
    simp only [checkAllMasks4, Bool.and_eq_true, nat_add_def] at h
    by_cases hm : mask = b + 1
    · subst hm; exact h.1
    · exact checkAllMasks4_at b mask (by omega) h.2

theorem checkCutMask4_loop_eq (es : List RawCutEntry4) (mask posSum negSum : Nat) :
    (checkCutMask4.loop mask es posSum negSum = true) ↔
      ((negSum : ℝ) - (posSum : ℝ) ≤
        (es.map fun e =>
          if (maskBit4 mask e.i && maskBit4 mask e.j) = true then
            entrySignReal4 e.cPos e.cMag
          else 0).sum) := by
  induction es generalizing posSum negSum with
  | nil =>
    simp only [checkCutMask4.loop, Nat.ble_eq, List.map_nil, List.sum_nil]
    constructor
    · intro h; have hR : (negSum : ℝ) ≤ (posSum : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have hR : (negSum : ℝ) ≤ (posSum : ℝ) := by linarith
      exact_mod_cast hR
  | cons e rest ih =>
    unfold checkCutMask4.loop
    by_cases hmb : (maskBit4 mask e.i && maskBit4 mask e.j) = true
    · simp only [hmb, ↓reduceIte, List.map_cons, List.sum_cons]
      cases hc : e.cPos <;>
        simp only [nat_add_def, ih, entrySignReal4, Bool.false_eq_true, ↓reduceIte, Nat.cast_add] <;>
        (constructor <;> intro h <;> linarith)
    · have hmbf : (maskBit4 mask e.i && maskBit4 mask e.j) = false :=
        Bool.eq_false_iff.mpr hmb
      simp only [hmbf, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, List.sum_cons, zero_add]

theorem sum_fin_filter_entries4 {m : Nat} (F : Fin m → Fin m → ℝ) (es : List RawCutEntry4)
    (hidx : ∀ e ∈ es, e.i < m ∧ e.j < m) :
    (∑ i : Fin m, ∑ j : Fin m,
      ((es.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
        fun e => entrySignReal4 e.cPos e.cMag).sum * F i j) =
    (es.map fun e =>
      if h : e.i < m ∧ e.j < m then
        entrySignReal4 e.cPos e.cMag * F ⟨e.i, h.1⟩ ⟨e.j, h.2⟩
      else 0).sum := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    have he : e.i < m ∧ e.j < m := hidx e List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.i < m ∧ x.j < m :=
      fun x hx => hidx x (List.mem_cons_of_mem e hx)
    let i0 : Fin m := ⟨e.i, he.1⟩
    let j0 : Fin m := ⟨e.j, he.2⟩
    have hsplit : ∀ (i j : Fin m),
        (((e :: rest).filter fun x => Nat.beq x.i i.val && Nat.beq x.j j.val).map
          fun x => entrySignReal4 x.cPos x.cMag).sum * F i j =
        (if i = i0 then if j = j0 then entrySignReal4 e.cPos e.cMag * F i j else 0 else 0) +
        (((rest.filter fun x => Nat.beq x.i i.val && Nat.beq x.j j.val).map
          fun x => entrySignReal4 x.cPos x.cMag).sum * F i j) := by
      intro i j
      rw [List.filter_cons]
      have hcond : (Nat.beq e.i i.val && Nat.beq e.j j.val) = true ↔ (i = i0 ∧ j = j0) := by
        simp only [Bool.and_eq_true, Nat.beq_eq, Fin.ext_iff, i0, j0]; tauto
      by_cases hi : i = i0
      · by_cases hj : j = j0
        · rw [hcond.mpr ⟨hi, hj⟩]; simp [hi, hj, add_mul]
        · rw [Bool.eq_false_iff.mpr (fun h => hj (hcond.mp h).2)]; simp [hi, hj]
      · rw [Bool.eq_false_iff.mpr (fun h => hi (hcond.mp h).1)]; simp [hi]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih hrest]
    have hsingle :
        (∑ i : Fin m, ∑ j : Fin m,
          if i = i0 then if j = j0 then entrySignReal4 e.cPos e.cMag * F i j else 0 else 0) =
        entrySignReal4 e.cPos e.cMag * F i0 j0 := by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m,
            if i = i0 then if j = j0 then entrySignReal4 e.cPos e.cMag * F i j else 0 else 0) =
          if i = i0 then entrySignReal4 e.cPos e.cMag * F i j0 else 0 := by
        intro i; by_cases hi : i = i0 <;> simp [hi]
      simp_rw [hinner]; simp
    rw [hsingle]
    simp [List.map_cons, List.sum_cons, he, i0, j0]

def entryRadiusReal4 (rads : List RadiusEntry4) (e : RawCutEntry4) : ℝ :=
  if e.radIdx = 0 then 0
  else match rads[e.radIdx - 1]? with
    | some r => radReal4 r
    | none => 0

theorem checkCutEntriesGeom4_sound {arity coordDen : Nat} (hc : 1 ≤ coordDen)
    {pts : List (Nat × Nat × Nat × Nat)} (hpts : pts.length = arity)
    {rads : List RadiusEntry4} (hlen : rads.length ≤ 2 ^ TRIE_DEPTH4)
    (hrads : ∀ r ∈ rads, RadiusSound4 r)
    {es : List RawCutEntry4}
    (hgeom : checkCutEntriesGeom4 arity (coordDen * coordDen) pts
      (buildRadTrie4 rads 0 .empty) es = true) :
    ∀ e ∈ es,
      ∃ (hi : e.i < pts.length) (hj : e.j < pts.length),
        (e.i < arity ∧ e.j < arity) ∧
        e.radIdx ≤ rads.length ∧
        ‖natQuadToSpace4 coordDen (pts[e.j]'hj) -
          natQuadToSpace4 coordDen (pts[e.i]'hi)‖ = entryRadiusReal4 rads e := by
  induction es with
  | nil => intro _ hm; simp at hm
  | cons e rest ih =>
    unfold checkCutEntriesGeom4 at hgeom
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, listNthNat_zero] at hgeom
    rcases hgeom with ⟨⟨⟨hij, hja⟩, hokG⟩, hrestG⟩
    have hi_lt : e.i < pts.length := by omega
    have hj_lt : e.j < pts.length := by omega
    intro x hx
    rcases List.mem_cons.mp hx with hx_eq | hmem
    · subst hx_eq
      refine ⟨hi_lt, hj_lt, ⟨by omega, by omega⟩, ?_⟩
      rw [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt] at hokG
      dsimp only at hokG
      by_cases h0 : x.radIdx = 0
      · rw [Nat.beq_eq.mpr h0] at hokG
        simp only [↓reduceIte, Nat.beq_eq] at hokG
        refine ⟨by omega, ?_⟩
        have hsq := norm_sq_natQuadToSpace4_sub hc (pts[x.i]'hi_lt) (pts[x.j]'hj_lt)
        rw [hokG, Nat.cast_zero, zero_div] at hsq
        have hn0 : ‖natQuadToSpace4 coordDen (pts[x.j]'hj_lt) -
            natQuadToSpace4 coordDen (pts[x.i]'hi_lt)‖ = 0 := by
          nlinarith [norm_nonneg (natQuadToSpace4 coordDen (pts[x.j]'hj_lt) -
            natQuadToSpace4 coordDen (pts[x.i]'hi_lt))]
        simp [entryRadiusReal4, h0, hn0]
      · have h0f : Nat.beq x.radIdx 0 = false :=
          Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using h0)
        rw [h0f] at hokG
        simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_def,
          buildRadTrie4_zero_get rads hlen] at hokG
        cases hr : rads[x.radIdx - 1]? with
        | none => rw [hr] at hokG; simp at hokG
        | some r =>
          rw [hr] at hokG
          simp only [Nat.beq_eq, nat_mul_def] at hokG
          have hk_lt : x.radIdx - 1 < rads.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr; simp at hr
          have hRS := hrads r (List.mem_of_getElem? hr)
          refine ⟨by omega, ?_⟩
          have hc2R : (0 : ℝ) < (coordDen : ℝ) ^ 2 :=
            pow_pos (by exact_mod_cast (Nat.pos_of_ne_zero (by omega))) 2
          have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by
            exact_mod_cast (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega))
          have hokGR : (sqDistNatPt4 (pts[x.i]'hi_lt) (pts[x.j]'hj_lt) : ℝ) * (r.r2Den : ℝ) =
              ((coordDen : ℝ) ^ 2) * (r.r2Num : ℝ) := by
            have hcast : (sqDistNatPt4 (pts[x.i]'hi_lt) (pts[x.j]'hj_lt) : ℝ) * (r.r2Den : ℝ) =
                ((coordDen : ℝ) * (coordDen : ℝ)) * (r.r2Num : ℝ) := by exact_mod_cast hokG
            linarith
          have hsq := norm_sq_natQuadToSpace4_sub hc (pts[x.i]'hi_lt) (pts[x.j]'hj_lt)
          have hsq_eq : (sqDistNatPt4 (pts[x.i]'hi_lt) (pts[x.j]'hj_lt) : ℝ) / ((coordDen : ℝ) ^ 2) =
              (r.r2Num : ℝ) / (r.r2Den : ℝ) := by
            rw [div_eq_div_iff hc2R.ne' hdenR.ne']; linarith
          rw [hsq_eq, ← hRS.rad_sq] at hsq
          have hnn := norm_nonneg (natQuadToSpace4 coordDen (pts[x.j]'hj_lt) -
            natQuadToSpace4 coordDen (pts[x.i]'hi_lt))
          have heq_norm : ‖natQuadToSpace4 coordDen (pts[x.j]'hj_lt) -
              natQuadToSpace4 coordDen (pts[x.i]'hi_lt)‖ = radReal4 r := by
            nlinarith [hRS.rad_pos]
          simp [entryRadiusReal4, h0, hr, heq_norm]
    · exact ih hrestG x hmem

def rawBoolCutToValidAvoidingCut {rads : List RadiusEntry4} (hlen : rads.length ≤ 2 ^ TRIE_DEPTH4)
    (hrads : ∀ r ∈ rads, RadiusSound4 r) (c : RawBoolCut4)
    (hc : checkSingleBoolCut4 (buildRadTrie4 rads 0 .empty) c = true) : ValidAvoidingCut := by
  have hc_u : Nat.ble 1 c.coordDen = true ∧
      Nat.beq (listLenNat c.pts 0) c.arity = true ∧
      checkAllMasks4 c.entries (Nat.sub (powNat 2 c.arity) 1) = true ∧
      checkCutEntriesGeom4 c.arity (c.coordDen * c.coordDen) c.pts
        (buildRadTrie4 rads 0 .empty) c.entries = true := by
    unfold checkSingleBoolCut4 at hc
    simp only [Bool.and_eq_true, nat_mul_def] at hc
    exact ⟨hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  rcases hc_u with ⟨hcdB, hptsB, hmasks, hgeom⟩
  have hcd : 1 ≤ c.coordDen := Nat.ble_eq.mp hcdB
  have hpts : c.pts.length = c.arity := by
    have := Nat.beq_eq.mp hptsB; rw [listLenNat_eq, Nat.add_zero] at this; exact this
  have hgeomS := checkCutEntriesGeom4_sound hcd hpts hlen hrads hgeom
  refine
    { arity := c.arity
      pts := fun i => natQuadToSpace4 c.coordDen (c.pts[i.val]'(by omega))
      coeff := fun i j =>
        ((c.entries.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
          fun e => entrySignReal4 e.cPos e.cMag).sum
      weight := (c.weightNum : ℝ) / (W_DEN : ℝ)
      weight_nonneg := by unfold W_DEN; positivity
      pointwise_nonneg := ?_ }
  intro x _havoid
  let fBool : Nat → Bool := fun idx => if h : idx < c.arity then x ⟨idx, h⟩ else false
  let mask := maskOfFn4 c.arity fBool
  have hmask_lt : mask < 2 ^ c.arity := maskOfFn4_lt_pow c.arity fBool
  have hmask_le : mask ≤ Nat.sub (powNat 2 c.arity) 1 := by
    rw [powNat_eq, nat_sub_def]; omega
  have hcm : checkCutMask4 c.entries mask = true := checkAllMasks4_at _ mask hmask_le hmasks
  have hloop := (checkCutMask4_loop_eq c.entries mask 0 0).mp hcm
  simp only [Nat.cast_zero, sub_self] at hloop
  have hidx : ∀ e ∈ c.entries, e.i < c.arity ∧ e.j < c.arity := by
    intro e he; obtain ⟨_, _, h1, _⟩ := hgeomS e he; exact h1
  have hrew : (∑ i : Fin c.arity, ∑ j : Fin c.arity,
      if x i && x j then
        ((c.entries.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
          fun e => entrySignReal4 e.cPos e.cMag).sum
      else 0) =
      (∑ i : Fin c.arity, ∑ j : Fin c.arity,
        ((c.entries.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
          fun e => entrySignReal4 e.cPos e.cMag).sum *
          (if x i && x j then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases (x i && x j) <;> simp
  rw [hrew, sum_fin_filter_entries4 _ c.entries hidx]
  refine hloop.trans_eq ?_
  congr 1
  refine List.map_congr_left fun e he => ?_
  have ⟨hi, hj⟩ := hidx e he
  have hbi : maskBit4 mask e.i = x ⟨e.i, hi⟩ := by
    rw [maskBit4_maskOfFn4 c.arity fBool e.i hi]; simp [fBool, hi]
  have hbj : maskBit4 mask e.j = x ⟨e.j, hj⟩ := by
    rw [maskBit4_maskOfFn4 c.arity fBool e.j hj]; simp [fBool, hj]
  simp only [hi, hj, and_self, ↓reduceDIte, hbi, hbj]
  cases (x ⟨e.i, hi⟩ && x ⟨e.j, hj⟩) <;> simp

theorem rawBoolCutToValidAvoidingCut_weight_response {rads : List RadiusEntry4}
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH4) (hrads : ∀ r ∈ rads, RadiusSound4 r)
    (c : RawBoolCut4) (hc : checkSingleBoolCut4 (buildRadTrie4 rads 0 .empty) c = true) (t : ℝ) :
    (W_DEN : ℝ) * ((rawBoolCutToValidAvoidingCut hlen hrads c hc).weight *
      (rawBoolCutToValidAvoidingCut hlen hrads c hc).response t) =
    (c.entries.map fun e =>
      (c.weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
        omega4 (entryRadiusReal4 rads e * t)).sum := by
  have hc_u : Nat.ble 1 c.coordDen = true ∧
      Nat.beq (listLenNat c.pts 0) c.arity = true ∧
      checkCutEntriesGeom4 c.arity (c.coordDen * c.coordDen) c.pts
        (buildRadTrie4 rads 0 .empty) c.entries = true := by
    unfold checkSingleBoolCut4 at hc
    simp only [Bool.and_eq_true, nat_mul_def] at hc
    exact ⟨hc.1.1.1.2, hc.1.1.2, hc.2⟩
  rcases hc_u with ⟨hcdB, hptsB, hgeom⟩
  have hcd : 1 ≤ c.coordDen := Nat.ble_eq.mp hcdB
  have hpts : c.pts.length = c.arity := by
    have := Nat.beq_eq.mp hptsB; rw [listLenNat_eq, Nat.add_zero] at this; exact this
  have hgeomS := checkCutEntriesGeom4_sound hcd hpts hlen hrads hgeom
  have hidx : ∀ e ∈ c.entries, e.i < c.arity ∧ e.j < c.arity := by
    intro e he; obtain ⟨_, _, h1, _⟩ := hgeomS e he; exact h1
  have hW : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
  unfold ValidAvoidingCut.response rawBoolCutToValidAvoidingCut
  dsimp only
  have hcancel : ∀ S : ℝ, (W_DEN : ℝ) * (((c.weightNum : ℝ) / (W_DEN : ℝ)) * S) =
      (c.weightNum : ℝ) * S := by
    intro S; rw [← mul_assoc, mul_div_cancel₀ _ hW]
  rw [hcancel, sum_fin_filter_entries4 _ c.entries hidx, list_mul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  obtain ⟨hi_p, hj_p, ⟨hi, hj⟩, _, hnorm⟩ := hgeomS e he
  dsimp only [Function.comp_apply]
  simp only [hi, hj, and_self, ↓reduceDIte]
  have hnorm' :
      ‖natQuadToSpace4 c.coordDen (c.pts[e.j]'(by omega)) -
        natQuadToSpace4 c.coordDen (c.pts[e.i]'(by omega))‖ =
      entryRadiusReal4 rads e := hnorm
  rw [hnorm']
  ring

def rawBoolCutsToValidAvoidingCuts {rads : List RadiusEntry4}
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH4) (hrads : ∀ r ∈ rads, RadiusSound4 r) :
    (cuts : List RawBoolCut4) → checkAllBoolCuts4 (buildRadTrie4 rads 0 .empty) cuts = true →
      List ValidAvoidingCut
  | [], _ => []
  | c :: cs, h =>
    have hc : checkSingleBoolCut4 (buildRadTrie4 rads 0 .empty) c = true := by
      simp only [checkAllBoolCuts4, Bool.and_eq_true] at h; exact h.1
    have hcs : checkAllBoolCuts4 (buildRadTrie4 rads 0 .empty) cs = true := by
      simp only [checkAllBoolCuts4, Bool.and_eq_true] at h; exact h.2
    rawBoolCutToValidAvoidingCut hlen hrads c hc ::
      rawBoolCutsToValidAvoidingCuts hlen hrads cs hcs

theorem nodup_sum_ite_eq4 {k0 : Nat} (g : Nat → ℝ) (l : List Nat)
    (hnd : l.Nodup) (hm : k0 ∈ l) :
    (l.map fun idx => if idx = k0 then g idx else 0).sum = g k0 := by
  induction l with
  | nil => simp at hm
  | cons b bs ihl =>
    rcases List.nodup_cons.mp hnd with ⟨hb_not, hnd_bs⟩
    rcases List.mem_cons.mp hm with hbk | hmbs
    · subst hbk
      simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      have hz : (bs.map fun idx => if idx = k0 then g idx else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        rcases List.mem_map.mp hy with ⟨idx, hidx_in, rfl⟩
        have hne : idx ≠ k0 := fun h => hb_not (h ▸ hidx_in)
        simp [hne]
      rw [hz, add_zero]
    · have hne : b ≠ k0 := fun h => hb_not (h ▸ hmbs)
      simp [List.map_cons, List.sum_cons, hne, ihl hnd_bs hmbs]

theorem entry_partition_sum4 (rads : List RadiusEntry4) (t : ℝ)
    {weightNum : Nat} {es : List RawCutEntry4} (hle : ∀ e ∈ es, e.radIdx ≤ rads.length) :
    (es.map fun e =>
      (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
        omega4 (entryRadiusReal4 rads e * t)).sum =
    cutEntriesWeightAt4 weightNum 0 es +
      ((List.range rads.length).map fun idx =>
        cutEntriesWeightAt4 weightNum (idx + 1) es *
          omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum := by
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil, cutEntriesWeightAt4, zero_mul, zero_add]
    symm; refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
  | cons e rest ih =>
    have he_le : e.radIdx ≤ rads.length := hle e List.mem_cons_self
    have hrest_le : ∀ x ∈ rest, x.radIdx ≤ rads.length :=
      fun x hx => hle x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons]
    rw [ih hrest_le]
    have h0_cons : cutEntriesWeightAt4 weightNum 0 (e :: rest) =
        (if e.radIdx = 0 then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag else 0) +
        cutEntriesWeightAt4 weightNum 0 rest := by simp [cutEntriesWeightAt4]
    have hrange_cons :
        ((List.range rads.length).map fun idx =>
          cutEntriesWeightAt4 weightNum (idx + 1) (e :: rest) *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum =
        ((List.range rads.length).map fun idx =>
          (if e.radIdx = idx + 1 then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t) else 0)).sum +
        ((List.range rads.length).map fun idx =>
          cutEntriesWeightAt4 weightNum (idx + 1) rest *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum := by
      rw [← List.sum_map_add]; congr 1
      refine List.map_congr_left fun idx _ => ?_
      have hce : cutEntriesWeightAt4 weightNum (idx + 1) (e :: rest) =
          (if e.radIdx = idx + 1 then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag else 0) +
          cutEntriesWeightAt4 weightNum (idx + 1) rest := by simp [cutEntriesWeightAt4]
      rw [hce, add_mul]; by_cases hc : e.radIdx = idx + 1 <;> simp [hc]
    rw [h0_cons, hrange_cons]
    by_cases h0 : e.radIdx = 0
    · have hzero_range :
          ((List.range rads.length).map fun idx =>
            if e.radIdx = idx + 1 then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
              omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩; simp [h0]
      rw [hzero_range]; simp [h0, entryRadiusReal4, omega4_zero]; ring
    · have hk_lt : e.radIdx - 1 < rads.length := by omega
      have hsingle :
          ((List.range rads.length).map fun idx =>
            if e.radIdx = idx + 1 then (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
              omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t) else 0).sum =
          (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
            omega4 ((match rads[e.radIdx - 1]? with | some r => radReal4 r | none => 0) * t) := by
        have hcond : ∀ idx : Nat, (e.radIdx = idx + 1) ↔ (idx = e.radIdx - 1) := by
          intro idx; omega
        simp_rw [hcond]
        exact nodup_sum_ite_eq4
          (fun idx => (weightNum : ℝ) * entrySignReal4 e.cPos e.cMag *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t))
          (List.range rads.length) List.nodup_range (List.mem_range.mpr hk_lt)
      rw [hsingle]; simp [h0, entryRadiusReal4]; ring

theorem boolCuts_response_eq_partition {rads : List RadiusEntry4}
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH4) (hrads : ∀ r ∈ rads, RadiusSound4 r)
    (cuts : List RawBoolCut4)
    (hcuts : checkAllBoolCuts4 (buildRadTrie4 rads 0 .empty) cuts = true) (t : ℝ) :
    (W_DEN : ℝ) * ((rawBoolCutsToValidAvoidingCuts hlen hrads cuts hcuts).map
      fun C => C.weight * C.response t).sum =
    boolCutsWeightAt4 0 cuts +
      ((List.range rads.length).map fun idx =>
        boolCutsWeightAt4 (idx + 1) cuts *
          omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum := by
  induction cuts with
  | nil =>
    simp only [rawBoolCutsToValidAvoidingCuts, List.map_nil, List.sum_nil, mul_zero,
      boolCutsWeightAt4, zero_add]
    symm; refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
  | cons c cs ih =>
    have hc : checkSingleBoolCut4 (buildRadTrie4 rads 0 .empty) c = true := by
      simp only [checkAllBoolCuts4, Bool.and_eq_true] at hcuts; exact hcuts.1
    have hcs : checkAllBoolCuts4 (buildRadTrie4 rads 0 .empty) cs = true := by
      simp only [checkAllBoolCuts4, Bool.and_eq_true] at hcuts; exact hcuts.2
    have hle : ∀ e ∈ c.entries, e.radIdx ≤ rads.length := by
      have hc_u : Nat.ble 1 c.coordDen = true ∧ Nat.beq (listLenNat c.pts 0) c.arity = true ∧
          checkCutEntriesGeom4 c.arity (c.coordDen * c.coordDen) c.pts
            (buildRadTrie4 rads 0 .empty) c.entries = true := by
        unfold checkSingleBoolCut4 at hc; simp only [Bool.and_eq_true, nat_mul_def] at hc
        exact ⟨hc.1.1.1.2, hc.1.1.2, hc.2⟩
      have hpts : c.pts.length = c.arity := by
        have := Nat.beq_eq.mp hc_u.2.1; rw [listLenNat_eq, Nat.add_zero] at this; exact this
      intro e he
      obtain ⟨_, _, _, h2, _⟩ :=
        checkCutEntriesGeom4_sound (Nat.ble_eq.mp hc_u.1) hpts hlen hrads hc_u.2.2 e he
      exact h2
    simp only [rawBoolCutsToValidAvoidingCuts, List.map_cons, List.sum_cons, mul_add]
    rw [rawBoolCutToValidAvoidingCut_weight_response hlen hrads c hc t, ih hcs,
      entry_partition_sum4 rads t hle]
    have h0_cons : boolCutsWeightAt4 0 (c :: cs) =
        cutEntriesWeightAt4 c.weightNum 0 c.entries + boolCutsWeightAt4 0 cs := by
      simp [boolCutsWeightAt4]
    have hr_cons :
        ((List.range rads.length).map fun idx =>
          boolCutsWeightAt4 (idx + 1) (c :: cs) *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum =
        ((List.range rads.length).map fun idx =>
          cutEntriesWeightAt4 c.weightNum (idx + 1) c.entries *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum +
        ((List.range rads.length).map fun idx =>
          boolCutsWeightAt4 (idx + 1) cs *
            omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum := by
      rw [← List.sum_map_add]; congr 1
      refine List.map_congr_left fun idx _ => ?_
      simp [boolCutsWeightAt4, add_mul]
    rw [h0_cons, hr_cons]; ring

theorem countUnitRadii4_sum_omega4 {rads : List RadiusEntry4}
    (hrads : ∀ r ∈ rads, RadiusSound4 r) (unitNum : Nat) (t : ℝ) :
    (rads.map fun r =>
      (if r.r2Num = r.r2Den then (unitNum : ℝ) else 0) * omega4 (radReal4 r * t)).sum =
    (countUnitRadii4 rads : ℝ) * (unitNum : ℝ) * omega4 t := by
  induction rads with
  | nil => simp [countUnitRadii4]
  | cons r rs ih =>
    have hRS := hrads r List.mem_cons_self
    have hrs' : ∀ x ∈ rs, RadiusSound4 x := fun x hx => hrads x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons, countUnitRadii4, nat_add_def, Nat.beq_eq, Nat.cast_add]
    rw [ih hrs']
    by_cases heq : r.r2Num = r.r2Den
    · have hdenR : (r.r2Den : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega)))
      have hrad1 : radReal4 r = 1 := by
        unfold radReal4; rw [heq, div_self hdenR, Real.sqrt_one]
      simp only [heq, ↓reduceIte, hrad1, Nat.cast_one, one_mul]; ring
    · simp only [heq, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]

theorem checkAggregationAtRadii4_sum {unitNum shellRadIdx shellWeightNum : Nat}
    (hshell_pos : 1 ≤ shellRadIdx)
    {acc : AccTrie4} {cuts : List RawBoolCut4}
    (hacc : acc = buildAccTrie4 cuts
      (accTrieSet TRIE_DEPTH4 shellRadIdx 0 (Nat.mul 120 shellWeightNum)
        (accTrieSet TRIE_DEPTH4 0 (Nat.mul 26 shellWeightNum) 0 .empty)))
    (t : ℝ) :
    ∀ (idx : Nat) (rs : List RadiusEntry4),
      idx + rs.length + 1 ≤ 2 ^ TRIE_DEPTH4 →
      checkAggregationAtRadii4 unitNum acc idx rs = true →
      ((List.range rs.length).map fun k =>
        ((if idx + k + 1 = shellRadIdx then -(120 * (shellWeightNum : ℝ)) else 0) +
          boolCutsWeightAt4 (idx + k + 1) cuts) *
          omega4 ((match rs[k]? with | some r => radReal4 r | none => 0) * t)).sum =
      (rs.map fun r =>
        ((if r.r2Num = r.r2Den then (unitNum : ℝ) else 0) - radCoeffSign4 r) *
          omega4 (radReal4 r * t)).sum := by
  intro idx rs
  induction rs generalizing idx with
  | nil => simp
  | cons r rest ih =>
    intro hlen hagg
    simp only [List.length_cons] at hlen
    unfold checkAggregationAtRadii4 at hagg
    simp only [Bool.and_eq_true, nat_add_def, Nat.beq_eq] at hagg
    rcases hagg with ⟨hokEq, hrestAgg⟩
    have ht1 : idx + 1 < 2 ^ TRIE_DEPTH4 := by omega
    have hseed :
        pairDiffReal4 (accTrieGet TRIE_DEPTH4
          (accTrieSet TRIE_DEPTH4 shellRadIdx 0 (Nat.mul 120 shellWeightNum)
            (accTrieSet TRIE_DEPTH4 0 (Nat.mul 26 shellWeightNum) 0 .empty)) (idx + 1)) =
        (if idx + 1 = shellRadIdx then -(120 * (shellWeightNum : ℝ)) else 0) := by
      by_cases hs : idx + 1 = shellRadIdx
      · subst hs
        rw [accTrieGet_set_same TRIE_DEPTH4 (idx + 1) ht1]
        simp [pairDiffReal4]
      · rw [accTrieGet_set_ne TRIE_DEPTH4 shellRadIdx (idx + 1) (Ne.symm hs),
          accTrieGet_set_ne TRIE_DEPTH4 0 (idx + 1) (by omega), accTrieGet_empty]
        simp [hs, pairDiffReal4]
    have hpair : pairDiffReal4 (accTrieGet TRIE_DEPTH4 acc (idx + 1)) =
        (if idx + 1 = shellRadIdx then -(120 * (shellWeightNum : ℝ)) else 0) +
          boolCutsWeightAt4 (idx + 1) cuts := by
      rw [hacc, accTrieGet_buildAccTrie4 _ _ ht1, hseed]
    have hval :
        (if idx + 1 = shellRadIdx then -(120 * (shellWeightNum : ℝ)) else 0) +
          boolCutsWeightAt4 (idx + 1) cuts =
        (if r.r2Num = r.r2Den then (unitNum : ℝ) else 0) - radCoeffSign4 r := by
      rw [← hpair]; unfold pairDiffReal4 radCoeffSign4
      cases hd : r.dPos
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq, entrySignReal4] at hokEq ⊢
        have hR : ((if r.r2Num = r.r2Den then unitNum else 0 : Nat) : ℝ) +
            ((accTrieGet TRIE_DEPTH4 acc (idx + 1)).2 : ℝ) + (r.dMag : ℝ) =
            ((accTrieGet TRIE_DEPTH4 acc (idx + 1)).1 : ℝ) := by exact_mod_cast hokEq
        by_cases hu : r.r2Num = r.r2Den <;> simp only [hu, ↓reduceIte, Nat.cast_zero] at hR ⊢ <;> linarith
      · simp only [hd, ↓reduceIte, Nat.beq_eq, entrySignReal4] at hokEq ⊢
        have hR : ((if r.r2Num = r.r2Den then unitNum else 0 : Nat) : ℝ) +
            ((accTrieGet TRIE_DEPTH4 acc (idx + 1)).2 : ℝ) =
            ((accTrieGet TRIE_DEPTH4 acc (idx + 1)).1 : ℝ) + (r.dMag : ℝ) := by exact_mod_cast hokEq
        by_cases hu : r.r2Num = r.r2Den <;> simp only [hu, ↓reduceIte, Nat.cast_zero] at hR ⊢ <;> linarith
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, Nat.add_zero, List.getElem?_cons_zero, List.map_map]
    have htail :
        ((List.range rest.length).map ((fun k =>
          ((if idx + k + 1 = shellRadIdx then -(120 * (shellWeightNum : ℝ)) else 0) +
            boolCutsWeightAt4 (idx + k + 1) cuts) *
            omega4 ((match (r :: rest)[k]? with | some x => radReal4 x | none => 0) * t)) ∘
          Nat.succ)).sum =
        ((List.range rest.length).map (fun k =>
          ((if (idx + 1) + k + 1 = shellRadIdx then -(120 * (shellWeightNum : ℝ)) else 0) +
            boolCutsWeightAt4 ((idx + 1) + k + 1) cuts) *
            omega4 ((match rest[k]? with | some x => radReal4 x | none => 0) * t))).sum := by
      congr 1; refine List.map_congr_left fun k _ => ?_
      dsimp only [Function.comp_apply, Nat.succ_eq_add_one]
      have hk_add : idx + (k + 1) + 1 = (idx + 1) + k + 1 := by omega
      rw [hk_add, List.getElem?_cons_succ]
    rw [htail, ih (idx + 1) (by omega) hrestAgg, hval]

def hdrB4 (hdr : GlobalCertHeader4) : ℝ :=
  (hdr.bBoundNum : ℝ) / (W_DEN : ℝ)

def hdrA4 (hdr : GlobalCertHeader4) : ℝ :=
  (hdr.unitNum : ℝ) / (W_DEN : ℝ)

def hdrD4 (hdr : GlobalCertHeader4) : ℝ :=
  -((hdr.twoDAbsNum : ℝ) / (2 * (W_DEN : ℝ)))

def radialProfileScaled (hdr : GlobalCertHeader4) (rads : List RadiusEntry4) (t : ℝ) : ℝ :=
  (B_SUB : ℝ) * (hdr.c0Num : ℝ) -
    (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * besselJ 2 t +
    (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum

theorem sumZeroRadii4_eq (rs : List RadiusEntry4) :
    (rs.map fun r => radCoeffSign4 r).sum =
      (sumZeroRadiiPos4 rs : ℝ) - (sumZeroRadiiNeg4 rs : ℝ) := by
  induction rs with
  | nil => simp [sumZeroRadiiPos4, sumZeroRadiiNeg4]
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, sumZeroRadiiPos4, sumZeroRadiiNeg4,
      nat_add_def, Nat.cast_add]
    rw [ih]; unfold radCoeffSign4 entrySignReal4
    cases r.dPos <;> simp <;> ring

theorem sumW32Ub4_bound {rs : List RadiusEntry4} (hrs : ∀ r ∈ rs, RadiusSound4 r)
    {t : ℝ} (ht_pos : 0 < t) (hge4 : ∀ r ∈ rs, 4 ≤ radReal4 r * t) :
    |(rs.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum| ≤
      (sumW32Ub4 rs : ℝ) / (t * Real.sqrt t) := by
  induction rs with
  | nil => simp [sumW32Ub4]
  | cons r rest ih =>
    have hRS := hrs r List.mem_cons_self
    have hrs' : ∀ x ∈ rest, RadiusSound4 x := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    have hge4' : ∀ x ∈ rest, 4 ≤ radReal4 x * t := fun x hx => hge4 x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons, sumW32Ub4, nat_add_def, Nat.cast_add]
    have hom := abs_omega4_le_two_div_x_sqrt (hge4 r List.mem_cons_self)
    have hrt_sqrt : (radReal4 r * t) * Real.sqrt (radReal4 r * t) =
        (radReal4 r * Real.sqrt (radReal4 r)) * (t * Real.sqrt t) := by
      rw [Real.sqrt_mul hRS.rad_pos.le]; ring
    have hterm :
        |(B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)| ≤
          (r.w32Ub : ℝ) / (t * Real.sqrt t) := by
      have habs_c : |radCoeffSign4 r| = (r.dMag : ℝ) := by
        unfold radCoeffSign4 entrySignReal4; cases r.dPos <;> simp
      rw [abs_mul, abs_mul, abs_of_nonneg (by unfold B_SUB; positivity), habs_c]
      calc (B_SUB : ℝ) * (r.dMag : ℝ) * |omega4 (radReal4 r * t)|
        _ ≤ (B_SUB : ℝ) * (r.dMag : ℝ) *
              (2 / ((radReal4 r * t) * Real.sqrt (radReal4 r * t))) :=
            mul_le_mul_of_nonneg_left hom (by positivity)
        _ = ((B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r))) /
              (t * Real.sqrt t) := by rw [hrt_sqrt]; ring
        _ ≤ (r.w32Ub : ℝ) / (t * Real.sqrt t) :=
            div_le_div_of_nonneg_right hRS.w32_ub (mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)).le
    calc |(B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t) +
            (rest.map fun x => (B_SUB : ℝ) * radCoeffSign4 x * omega4 (radReal4 x * t)).sum|
      _ ≤ _ := abs_add_le _ _
      _ ≤ (r.w32Ub : ℝ) / (t * Real.sqrt t) + (sumW32Ub4 rest : ℝ) / (t * Real.sqrt t) :=
          add_le_add hterm (ih hrs' hge4')
      _ = ((r.w32Ub : ℝ) + (sumW32Ub4 rest : ℝ)) / (t * Real.sqrt t) := by ring

/-- Master soundness theorem for `checkGlobalData4 hdr boolCuts rads tiers = true`. -/
theorem checkGlobalData4_master {hdr : GlobalCertHeader4} {boolCuts : List RawBoolCut4}
    {rads : List RadiusEntry4} {tiers : List TierSpec4}
    (hg : checkGlobalData4 hdr boolCuts rads tiers = true) :
    ∃ validCuts : List ValidAvoidingCut,
      0 ≤ hdrB4 hdr ∧
      (∀ r ∈ rads, RadiusSound4 r) ∧
      (∀ ts ∈ tiers, checkTierSpec4 rads.length rads ts = true) ∧
      (∀ t : ℝ,
        (SCALE_W : ℝ) * dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts t =
          radialProfileScaled hdr rads t) ∧
      1 ≤ dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts 0 ∧
      (∀ t : ℝ, (T_TAIL : ℝ) ≤ t →
        0 ≤ dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts t) := by
  unfold checkGlobalData4 at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hokLen, hokShell⟩, hokC0⟩, hokUnit⟩, hokAgg⟩, hokCuts⟩, hokRads⟩, hokTiers⟩,
      hokH0⟩, hokTail⟩
  have hlen1 : rads.length + 1 ≤ 2 ^ TRIE_DEPTH4 := by
    have := Nat.ble_eq.mp hokLen
    rw [listLenNat_eq, Nat.add_zero, nat_add_def, powNat_eq] at this; exact this
  have hlen : rads.length ≤ 2 ^ TRIE_DEPTH4 := by omega
  have hrads := checkAllRadii4_sound hokRads
  have htiers : ∀ ts ∈ tiers, checkTierSpec4 rads.length rads ts = true := by
    rw [listLenNat_eq, Nat.add_zero] at hokTiers
    exact checkAllTiers4_mem hokTiers
  have hW_pos : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
  have hSUB_pos : (0 : ℝ) < (B_SUB : ℝ) := by unfold B_SUB; positivity
  have hSW_eq : (SCALE_W : ℝ) = (B_SUB : ℝ) * (W_DEN : ℝ) := by
    unfold SCALE_W B_SUB W_DEN; norm_num
  have hSW_pos : (0 : ℝ) < (SCALE_W : ℝ) := by rw [hSW_eq]; positivity
  let shellCut : ValidAvoidingCut :=
    sixHundredCellCut ((hdr.shellWeightNum : ℝ) / (W_DEN : ℝ)) (by positivity)
  let validCuts : List ValidAvoidingCut :=
    shellCut :: rawBoolCutsToValidAvoidingCuts hlen hrads boolCuts hokCuts
  have hprof : ∀ t : ℝ,
      (SCALE_W : ℝ) * dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts t =
        radialProfileScaled hdr rads t := by
    intro t
    rcases hokShell with ⟨hshell1B, hshellGet⟩
    have hshell1 : 1 ≤ hdr.shellRadIdx := Nat.ble_eq.mp hshell1B
    rw [nat_sub_def, buildRadTrie4_zero_get rads hlen] at hshellGet
    cases hrs_opt : rads[hdr.shellRadIdx - 1]? with
    | none => rw [hrs_opt] at hshellGet; simp at hshellGet
    | some rs_entry =>
      rw [hrs_opt] at hshellGet
      simp only [Nat.beq_eq, nat_mul_def] at hshellGet
      have hshell_lt : hdr.shellRadIdx - 1 < rads.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrs_opt; simp at hrs_opt
      have hRS_shell := hrads rs_entry (List.mem_of_getElem? hrs_opt)
      have hrad_shell : radReal4 rs_entry = 1 / Real.sqrt 3 := by
        unfold radReal4
        have hden3 : (rs_entry.r2Den : ℝ) = (rs_entry.r2Num : ℝ) * 3 := by
          exact_mod_cast hshellGet.symm
        have hnum_ne : (rs_entry.r2Num : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero (by have := hRS_shell.r2Num_pos; omega)))
        have hfrac : (rs_entry.r2Num : ℝ) / (rs_entry.r2Den : ℝ) = 1 / 3 := by
          rw [hden3]; field_simp [hnum_ne]
        rw [hfrac, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hshell_resp :
          (W_DEN : ℝ) * (shellCut.weight * shellCut.response t) =
            26 * (hdr.shellWeightNum : ℝ) +
              ((List.range rads.length).map fun idx =>
                (if idx + 1 = hdr.shellRadIdx then -(120 * (hdr.shellWeightNum : ℝ)) else 0) *
                  omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum := by
        dsimp only [shellCut]
        rw [sixHundredCellCut_response]
        have hw_eq : (sixHundredCellCut ((hdr.shellWeightNum : ℝ) / (W_DEN : ℝ))
            (by positivity)).weight = (hdr.shellWeightNum : ℝ) / (W_DEN : ℝ) := rfl
        rw [hw_eq]
        have hcancel : (W_DEN : ℝ) * (((hdr.shellWeightNum : ℝ) / (W_DEN : ℝ)) *
            (26 - 120 * omega4 (1 / Real.sqrt 3 * t))) =
            26 * (hdr.shellWeightNum : ℝ) -
              120 * (hdr.shellWeightNum : ℝ) * omega4 (1 / Real.sqrt 3 * t) := by
          field_simp [hW_pos.ne']
        rw [hcancel]
        have hsingle :
            ((List.range rads.length).map fun idx =>
              (if idx + 1 = hdr.shellRadIdx then -(120 * (hdr.shellWeightNum : ℝ)) else 0) *
                omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum =
            -(120 * (hdr.shellWeightNum : ℝ)) * omega4 (1 / Real.sqrt 3 * t) := by
          have hrew :
              (fun idx : Nat =>
                (if idx + 1 = hdr.shellRadIdx then -(120 * (hdr.shellWeightNum : ℝ)) else 0) *
                  omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)) =
              (fun idx : Nat =>
                if idx = hdr.shellRadIdx - 1 then
                  -(120 * (hdr.shellWeightNum : ℝ)) *
                    omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)
                else 0) := by
            ext idx
            by_cases h : idx = hdr.shellRadIdx - 1
            · have h1 : idx + 1 = hdr.shellRadIdx := by omega
              simp only [h1, ↓reduceIte]
              simp only [h, ↓reduceIte]
            · have h1 : ¬(idx + 1 = hdr.shellRadIdx) := by omega
              simp only [h1, ↓reduceIte, zero_mul]
              simp only [h, ↓reduceIte]
          rw [hrew, nodup_sum_ite_eq4 _ (List.range rads.length) List.nodup_range
            (List.mem_range.mpr hshell_lt), hrs_opt]
          dsimp only
          rw [hrad_shell]
        rw [hsingle]; ring
      have hW_prof :
          (W_DEN : ℝ) * dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts t =
            (hdr.c0Num : ℝ) - (hdr.twoDAbsNum : ℝ) * besselJ 2 t +
              (rads.map fun r => radCoeffSign4 r * omega4 (radReal4 r * t)).sum := by
        unfold dualProfile hdrB4 hdrA4 hdrD4
        simp only [validCuts, List.map_cons, List.sum_cons]
        have hmul :
            (W_DEN : ℝ) * ((hdr.bBoundNum : ℝ) / (W_DEN : ℝ) +
              (hdr.unitNum : ℝ) / (W_DEN : ℝ) * omega4 t +
              2 * -((hdr.twoDAbsNum : ℝ) / (2 * (W_DEN : ℝ))) * besselJ 2 t -
              (shellCut.weight * shellCut.response t +
                ((rawBoolCutsToValidAvoidingCuts hlen hrads boolCuts hokCuts).map
                  fun C => C.weight * C.response t).sum)) =
            (hdr.bBoundNum : ℝ) + (hdr.unitNum : ℝ) * omega4 t -
              (hdr.twoDAbsNum : ℝ) * besselJ 2 t -
              (W_DEN : ℝ) * (shellCut.weight * shellCut.response t) -
              (W_DEN : ℝ) * ((rawBoolCutsToValidAvoidingCuts hlen hrads boolCuts hokCuts).map
                fun C => C.weight * C.response t).sum := by
          field_simp [hW_pos.ne']; ring
        rw [hmul, hshell_resp, boolCuts_response_eq_partition hlen hrads boolCuts hokCuts t]
        let seedAcc :=
          accTrieSet TRIE_DEPTH4 hdr.shellRadIdx 0 (Nat.mul 120 hdr.shellWeightNum)
            (accTrieSet TRIE_DEPTH4 0 (Nat.mul 26 hdr.shellWeightNum) 0 .empty)
        have ht0 : 0 < 2 ^ TRIE_DEPTH4 := by unfold TRIE_DEPTH4; decide
        have hc0_eq :
            (hdr.bBoundNum : ℝ) - 26 * (hdr.shellWeightNum : ℝ) -
              boolCutsWeightAt4 0 boolCuts = (hdr.c0Num : ℝ) := by
          let acc0 := accTrieGet TRIE_DEPTH4 (buildAccTrie4 boolCuts seedAcc) 0
          have hp0 : pairDiffReal4 acc0 =
              26 * (hdr.shellWeightNum : ℝ) + boolCutsWeightAt4 0 boolCuts := by
            dsimp only [acc0, seedAcc]
            rw [accTrieGet_buildAccTrie4 boolCuts _ ht0,
              accTrieGet_set_ne TRIE_DEPTH4 hdr.shellRadIdx 0 (by omega),
              accTrieGet_set_same TRIE_DEPTH4 0 ht0]
            simp [pairDiffReal4]
          have hC0R : (hdr.bBoundNum : ℝ) + (acc0.2 : ℝ) = (hdr.c0Num : ℝ) + (acc0.1 : ℝ) := by
            have := Nat.beq_eq.mp hokC0
            simp only [nat_add_def] at this
            exact_mod_cast (show hdr.bBoundNum + acc0.2 = hdr.c0Num + acc0.1 from this)
          unfold pairDiffReal4 at hp0
          linarith
        have hcomb_range :
            ((List.range rads.length).map fun idx =>
              (if idx + 1 = hdr.shellRadIdx then -(120 * (hdr.shellWeightNum : ℝ)) else 0) *
                omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum +
            ((List.range rads.length).map fun idx =>
              boolCutsWeightAt4 (idx + 1) boolCuts *
                omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum =
            ((List.range rads.length).map fun idx =>
              ((if idx + 1 = hdr.shellRadIdx then -(120 * (hdr.shellWeightNum : ℝ)) else 0) +
                boolCutsWeightAt4 (idx + 1) boolCuts) *
                omega4 ((match rads[idx]? with | some r => radReal4 r | none => 0) * t)).sum := by
          rw [← List.sum_map_add]; congr 1
          refine List.map_congr_left fun idx _ => by ring
        have hagg_sum := checkAggregationAtRadii4_sum hshell1
          (acc := buildAccTrie4 boolCuts seedAcc) rfl t 0 rads (by omega) hokAgg
        simp only [Nat.zero_add] at hagg_sum
        have hunit1 : countUnitRadii4 rads = 1 := Nat.beq_eq.mp hokUnit
        have hsub_map :
            (rads.map fun r =>
              ((if r.r2Num = r.r2Den then (hdr.unitNum : ℝ) else 0) - radCoeffSign4 r) *
                omega4 (radReal4 r * t)).sum =
            (rads.map fun r =>
              (if r.r2Num = r.r2Den then (hdr.unitNum : ℝ) else 0) *
                omega4 (radReal4 r * t)).sum -
            (rads.map fun r => radCoeffSign4 r * omega4 (radReal4 r * t)).sum := by
          rw [list_sum_map_sub]; congr 1
          refine List.map_congr_left fun r _ => by ring
        rw [hsub_map, countUnitRadii4_sum_omega4 hrads hdr.unitNum t, hunit1, Nat.cast_one,
          one_mul] at hagg_sum
        linarith [hc0_eq, hcomb_range, hagg_sum]
      rw [hSW_eq, mul_assoc, hW_prof]
      unfold radialProfileScaled
      rw [mul_add, mul_sub, list_mul_sum, List.map_map]
      congr 1
      · ring
      · congr 1; refine List.map_congr_left fun r _ => by dsimp; ring
  have h_zero : 1 ≤ dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts 0 := by
    have hp0 := hprof 0
    unfold radialProfileScaled at hp0
    have hj20 : besselJ 2 0 = 0 := besselJ_succ_at_zero 1
    simp only [hj20, mul_zero, sub_zero, omega4_zero, mul_one] at hp0
    have hsum0 : (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r).sum =
        (B_SUB : ℝ) * ((sumZeroRadiiPos4 rads : ℝ) - (sumZeroRadiiNeg4 rads : ℝ)) := by
      have hmap : (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r) =
          (rads.map radCoeffSign4).map (fun x => (B_SUB : ℝ) * x) := by
        rw [List.map_map]; rfl
      rw [hmap, ← list_mul_sum, sumZeroRadii4_eq]
    rw [hsum0] at hp0
    have hH0_nat := Nat.ble_eq.mp hokH0
    simp only [nat_add_def] at hH0_nat
    have hH0R : (W_DEN : ℝ) + (sumZeroRadiiNeg4 rads : ℝ) ≤
        (hdr.c0Num : ℝ) + (sumZeroRadiiPos4 rads : ℝ) := by exact_mod_cast hH0_nat
    have hSW_le : (SCALE_W : ℝ) ≤
        (SCALE_W : ℝ) * dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts 0 := by
      rw [hp0, hSW_eq]; nlinarith
    nlinarith
  have h_tail : ∀ t : ℝ, (T_TAIL : ℝ) ≤ t →
      0 ≤ dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts t := by
    intro t ht
    have hT_eq : (T_TAIL : ℝ) = 4096 := by unfold T_TAIL; norm_num
    have ht4096 : (4096 : ℝ) ≤ t := by rwa [← hT_eq]
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht4096
    have ht4 : 4 ≤ t := le_trans (by norm_num) ht4096
    have hsq64 : (64 : ℝ) ≤ Real.sqrt t := by
      have : (64 : ℝ) ^ 2 ≤ (Real.sqrt t) ^ 2 := by rw [Real.sq_sqrt ht_pos.le]; linarith
      nlinarith [Real.sqrt_nonneg t]
    have htsq : (262144 : ℝ) ≤ t * Real.sqrt t := by nlinarith
    have hj2_bnd : |(B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * besselJ 2 t| ≤
        (cdivNat (Nat.mul B_SUB hdr.twoDAbsNum) 64 : ℝ) := by
      have h1 := abs_besselJ_two_le_inv_sqrt ht4
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * |besselJ 2 t|
        _ ≤ (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * (1 / Real.sqrt t) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * (1 / 64) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hsq64
        _ = ((Nat.mul B_SUB hdr.twoDAbsNum : Nat) : ℝ) / (64 : ℝ) := by simp; ring
        _ ≤ (cdivNat (Nat.mul B_SUB hdr.twoDAbsNum) 64 : ℝ) := cdivNat_ge _ (by norm_num)
    have hge4_all : ∀ r ∈ rads, 4 ≤ radReal4 r * t := fun r hr =>
      (hrads r hr).tail4_ge.trans (mul_le_mul_of_nonneg_left ht (hrads r hr).rad_pos.le)
    have hom_bnd :
        |(rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum| ≤
          (cdivNat (sumW32Ub4 rads) 262144 : ℝ) := by
      calc |(rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum|
        _ ≤ (sumW32Ub4 rads : ℝ) / (t * Real.sqrt t) := sumW32Ub4_bound hrads ht_pos hge4_all
        _ ≤ (sumW32Ub4 rads : ℝ) / (262144 : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) htsq
        _ ≤ (cdivNat (sumW32Ub4 rads) 262144 : ℝ) := cdivNat_ge _ (by norm_num)
    have htail_nat := Nat.ble_eq.mp hokTail
    simp only [nat_add_def, nat_mul_def] at htail_nat
    have htailR :
        (cdivNat (B_SUB * hdr.twoDAbsNum) 64 : ℝ) + (cdivNat (sumW32Ub4 rads) 262144 : ℝ) ≤
          (B_SUB : ℝ) * (hdr.c0Num : ℝ) := by exact_mod_cast htail_nat
    have hrad_nn : 0 ≤ radialProfileScaled hdr rads t := by
      unfold radialProfileScaled
      have hj := (abs_le.mp hj2_bnd).2
      have ho := (abs_le.mp hom_bnd).1
      simp only [nat_mul_def] at hj
      linarith
    have hpt := hprof t
    nlinarith
  exact ⟨validCuts, by unfold hdrB4; positivity, hrads, htiers, hprof, h_zero, h_tail⟩

end

end TruthMines.UnitDistanceDensity4D
