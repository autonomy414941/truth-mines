import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TruthMines.UnitDistanceDensity3D.SpectralDual
import TruthMines.UnitDistanceDensity3D.TrigTaylorChecker

/-!
# Soundness of Global Cut, Radius, Origin, and Asymptotic Tail Verification

Bridges the pure-`Nat`/`Bool` certificate checks in `TrigTaylorChecker.lean`
(`checkGlobalData hdr cuts rads tiers = true`) to the real-analytic `ValidRealCut` and
`dualProfile` structures in `SpectralDual.lean`:

1. Soundness of sign-magnitude `SInt` arithmetic, ceiling division `cdivNat`, list indexing, and
   depth-10 binary radix tries (`NatTrie`).
2. Construction of `ValidRealCut` from each `RawCut` certified by `checkSingleCut` via boolean-mask
   completeness on `{0, 1}^m` and shifted nonnegative integer coordinates.
3. Exact multiplier aggregation identity expressing `dualProfile` as
   `z + b cos t + ∑_{r ∈ rads} d_r sinc(r t)`.
4. Certified bounds `1 ≤ dualProfile ... 0`, `0 ≤ dualProfile ... t` for `t ∈ (0, 1/4]`, and
   `0 ≤ dualProfile ... t` for `t ≥ 10432`, together with real enclosures for all radius and tier
   records.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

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

/-- Real value `(-1)^neg * mag` represented by a sign-magnitude integer `SInt`. -/
def SInt.toReal (a : SInt) : ℝ :=
  if a.neg then -(a.mag : ℝ) else (a.mag : ℝ)

@[simp] theorem sZero_toReal : sZero.toReal = 0 := by
  simp [sZero, SInt.toReal]

@[simp] theorem sOfNat_toReal (n : Nat) : (sOfNat n).toReal = (n : ℝ) := by
  simp [sOfNat, SInt.toReal]

theorem sSigned_toReal (pos : Bool) (n : Nat) :
    (sSigned pos n).toReal = if pos then (n : ℝ) else -(n : ℝ) := by
  cases pos <;> simp [sSigned, SInt.toReal]

@[simp] theorem sNeg_toReal (a : SInt) : (sNeg a).toReal = -a.toReal := by
  cases ha : a.neg <;> simp [sNeg, SInt.toReal, ha]

@[simp] theorem abs_sInt_toReal (a : SInt) : |a.toReal| = (a.mag : ℝ) := by
  unfold SInt.toReal
  cases a.neg <;> simp

theorem sAdd_toReal (a b : SInt) : (sAdd a b).toReal = a.toReal + b.toReal := by
  rcases a with ⟨an, am⟩
  rcases b with ⟨bn, bm⟩
  unfold sAdd SInt.toReal
  cases an <;> cases bn
  · simp
  · by_cases hle : bm ≤ am
    · have hble : Nat.ble bm am = true := Nat.ble_eq.mpr hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle]
      ring
    · have hble : Nat.ble bm am = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : am ≤ bm := Nat.le_of_not_le hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle']
      ring
  · by_cases hle : bm ≤ am
    · have hble : Nat.ble bm am = true := Nat.ble_eq.mpr hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle]
      ring
    · have hble : Nat.ble bm am = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : am ≤ bm := Nat.le_of_not_le hle
      simp only [bool_beq_def, nat_sub_def, hble]
      dsimp
      rw [Nat.cast_sub hle']
      ring
  · simp
    ring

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

theorem abs_sTdivNat_sub_div_le (a : SInt) {b : Nat} (hb : 1 ≤ b) :
    |(sTdivNat a b).toReal - a.toReal / (b : ℝ)| ≤ 1 := by
  rcases a with ⟨an, am⟩
  unfold sTdivNat SInt.toReal
  have ⟨h0, h1⟩ := nat_div_sub_le_one am b hb
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def]
    rw [abs_le]; constructor <;> linarith
  · simp only [↓reduceIte, nat_div_def, neg_div]
    rw [abs_le]; constructor <;> linarith

theorem sMinZero_toReal (a : SInt) : (sMinZero a).toReal = min 0 a.toReal := by
  rcases a with ⟨an, am⟩
  unfold sMinZero SInt.toReal
  cases an
  · simp
  · dsimp
    have hle : -(am : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg am)
    exact (min_eq_right hle).symm

theorem sSubAbs_toReal (acc z : SInt) :
    (sSubAbs acc z).toReal = acc.toReal - |z.toReal| := by
  rw [sSubAbs, sAdd_toReal, abs_sInt_toReal]
  simp [SInt.toReal, sub_eq_add_neg]

theorem sGeNat_sound {a : SInt} {target : Nat} (h : sGeNat a target = true) :
    (target : ℝ) ≤ a.toReal := by
  rcases a with ⟨an, am⟩
  unfold sGeNat SInt.toReal at *
  cases an
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h ⊢
    exact_mod_cast h
  · simp only [↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at h ⊢
    rcases h with ⟨rfl, hmag⟩
    simp [hmag]

theorem cdivNat_ge (a : Nat) {b : Nat} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [div_le_iff₀ hb_pos]
  unfold cdivNat
  simp only [nat_div_def, nat_add_def, nat_sub_def]
  have hmod : (a + (b - 1)) % b < b := Nat.mod_lt _ (by omega)
  have hdiv : b * ((a + (b - 1)) / b) + (a + (b - 1)) % b = a + (b - 1) :=
    Nat.div_add_mod (a + (b - 1)) b
  have hle : a ≤ b * ((a + (b - 1)) / b) := by omega
  have hler : (a : ℝ) ≤ (b : ℝ) * (((a + (b - 1)) / b : Nat) : ℝ) := by exact_mod_cast hle
  linarith

@[simp] theorem powNat_eq (base k : Nat) : powNat base k = base ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powNat, ih, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem factNat_eq (k : Nat) : factNat k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp [factNat, ih, Nat.factorial_succ]

theorem listLenNat_eq {α : Type} (xs : List α) (acc : Nat) :
    listLenNat xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenNat]
  | cons _ rest ih =>
    simp only [listLenNat, nat_add_def, ih, List.length_cons]
    omega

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
  rw [listNthNat_eq]
  simp

/-! ### `NatTrie` lookup and accumulation soundness -/

theorem trieGet_empty {α : Type} (d idx : Nat) :
    trieGet d (.empty : NatTrie α) idx = none := by
  cases d <;> simp [trieGet]

theorem trieGet_some_lt {α : Type} :
    ∀ (d : Nat) (t : NatTrie α) (idx : Nat) (v : α),
      trieGet d t idx = some v → idx < 2 ^ d
  | 0, .leaf _, idx, _, h => by
    simp only [trieGet, Nat.beq_eq] at h
    split_ifs at h with h0
    · omega
  | 0, .empty, _, _, h => by simp [trieGet] at h
  | 0, .branch _ _, _, _, h => by simp [trieGet] at h
  | d + 1, .branch l r, idx, v, h => by
    simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq] at h
    split_ifs at h with hm
    · have ih := trieGet_some_lt d l (idx / 2) v h
      rw [Nat.pow_succ]; omega
    · have ih := trieGet_some_lt d r (idx / 2) v h
      rw [Nat.pow_succ]; omega
  | _ + 1, .empty, _, _, h => by simp [trieGet] at h
  | _ + 1, .leaf _, _, _, h => by simp [trieGet] at h

theorem trieGet_trieSet_same {α : Type} :
    ∀ (d idx : Nat), idx < 2 ^ d → ∀ (v : α) (t : NatTrie α),
      trieGet d (trieSet d idx v t) idx = some v
  | 0, idx, hlt, v, t => by
    have h0 : idx = 0 := by simpa using hlt
    subst h0
    simp [trieSet, trieGet]
  | d + 1, idx, hlt, v, t => by
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hlt; omega
    unfold trieSet
    simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
    split_ifs with hm
    · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq, hm, ↓reduceIte]
      exact trieGet_trieSet_same d (idx / 2) hdiv v _
    · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq, hm, ↓reduceIte]
      exact trieGet_trieSet_same d (idx / 2) hdiv v _

theorem trieGet_trieSet_ne {α : Type} :
    ∀ (d i j : Nat), i ≠ j → ∀ (v : α) (t : NatTrie α),
      trieGet d (trieSet d i v t) j = trieGet d t j
  | 0, i, j, hne, v, t => by
    unfold trieSet
    simp only [Nat.beq_eq]
    split_ifs with hi
    · subst hi
      have hj : ¬(j = 0) := fun h => hne h.symm
      cases t <;> simp [trieGet, Nat.beq_eq, hj]
    · rfl
  | d + 1, i, j, hne, v, t => by
    cases t with
    | empty =>
      unfold trieSet
      simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him
      · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq]
        split_ifs with hjm
        · have hdiv_ne : i / 2 ≠ j / 2 := by omega
          rw [trieGet_trieSet_ne d (i / 2) (j / 2) hdiv_ne, trieGet_empty]
        · exact trieGet_empty d (j / 2)
      · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq]
        split_ifs with hjm
        · exact trieGet_empty d (j / 2)
        · have hdiv_ne : i / 2 ≠ j / 2 := by omega
          rw [trieGet_trieSet_ne d (i / 2) (j / 2) hdiv_ne, trieGet_empty]
    | leaf w =>
      unfold trieSet
      simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him
      · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq]
        split_ifs with hjm
        · have hdiv_ne : i / 2 ≠ j / 2 := by omega
          rw [trieGet_trieSet_ne d (i / 2) (j / 2) hdiv_ne, trieGet_empty]
        · exact trieGet_empty d (j / 2)
      · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq]
        split_ifs with hjm
        · exact trieGet_empty d (j / 2)
        · have hdiv_ne : i / 2 ≠ j / 2 := by omega
          rw [trieGet_trieSet_ne d (i / 2) (j / 2) hdiv_ne, trieGet_empty]
    | branch l r =>
      unfold trieSet
      simp only [nat_mod_def, nat_div_def, Nat.beq_eq]
      split_ifs with him
      · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq]
        split_ifs with hjm
        · have hdiv_ne : i / 2 ≠ j / 2 := by omega
          exact trieGet_trieSet_ne d (i / 2) (j / 2) hdiv_ne v l
        · rfl
      · simp only [trieGet, nat_mod_def, nat_div_def, Nat.beq_eq]
        split_ifs with hjm
        · rfl
        · have hdiv_ne : i / 2 ≠ j / 2 := by omega
          exact trieGet_trieSet_ne d (i / 2) (j / 2) hdiv_ne v r

theorem buildRadTrie_get (rs : List RadiusEntry) (idx : Nat) (t : NatTrie RadiusEntry)
    (hlen : idx + rs.length ≤ 2 ^ TRIE_DEPTH) (k : Nat) :
    trieGet TRIE_DEPTH (buildRadTrie rs idx t) k =
      if idx ≤ k ∧ k < idx + rs.length then rs[k - idx]?
      else trieGet TRIE_DEPTH t k := by
  induction rs generalizing idx t with
  | nil => simp [buildRadTrie]
  | cons r rest ih =>
    simp only [List.length_cons] at hlen ⊢
    unfold buildRadTrie
    simp only [nat_add_def]
    rw [ih (idx + 1) _ (by omega)]
    by_cases hk : k = idx
    · subst hk
      have hlt : k < 2 ^ TRIE_DEPTH := by omega
      have hcond2 : k ≤ k ∧ k < k + (rest.length + 1) := by omega
      simp [hcond2, trieGet_trieSet_same TRIE_DEPTH k hlt]
    · rw [trieGet_trieSet_ne TRIE_DEPTH idx k (Ne.symm hk)]
      by_cases h1 : idx + 1 ≤ k ∧ k < idx + 1 + rest.length
      · have h2 : idx ≤ k ∧ k < idx + (rest.length + 1) := by omega
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        simp [h1, h2, hsub]
      · have h2 : ¬(idx ≤ k ∧ k < idx + (rest.length + 1)) := by omega
        simp only [h1, h2, ↓reduceIte]

theorem buildRadTrie_zero_get (rads : List RadiusEntry)
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH) (k : Nat) :
    trieGet TRIE_DEPTH (buildRadTrie rads 0 .empty) k = rads[k]? := by
  rw [buildRadTrie_get rads 0 .empty (by simpa using hlen) k, trieGet_empty]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  by_cases hk : k < rads.length
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

def pairDiffReal (p : Nat × Nat) : ℝ :=
  (p.1 : ℝ) - (p.2 : ℝ)

def cutEntriesWeightAt (weightNum targetRadIdx : Nat) (es : List RawCutEntry) : ℝ :=
  (es.map fun e =>
    if e.radIdx = targetRadIdx then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal else 0).sum

def cutsWeightAt (targetRadIdx : Nat) (cuts : List RawCut) : ℝ :=
  (cuts.map fun c => cutEntriesWeightAt c.weightNum targetRadIdx c.entries).sum

theorem getAccAt_accumEntriesTrie (weightNum : Nat) (es : List RawCutEntry)
    (acc : NatTrie (Nat × Nat)) {targetRadIdx : Nat} (ht : targetRadIdx < 2 ^ TRIE_DEPTH) :
    pairDiffReal (getAccAt (accumEntriesTrie weightNum es acc) targetRadIdx) =
      pairDiffReal (getAccAt acc targetRadIdx) + cutEntriesWeightAt weightNum targetRadIdx es := by
  induction es generalizing acc with
  | nil => simp [accumEntriesTrie, cutEntriesWeightAt]
  | cons e rest ih =>
    have hcons : cutEntriesWeightAt weightNum targetRadIdx (e :: rest) =
        (if e.radIdx = targetRadIdx then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal else 0) +
        cutEntriesWeightAt weightNum targetRadIdx rest := by
      simp [cutEntriesWeightAt]
    rw [hcons]
    unfold accumEntriesTrie
    rw [ih]
    by_cases heq : e.radIdx = targetRadIdx
    · subst heq
      simp only [↓reduceIte]
      unfold getAccAt
      rw [trieGet_trieSet_same TRIE_DEPTH e.radIdx ht]
      cases hget : trieGet TRIE_DEPTH acc e.radIdx with
      | none =>
        cases hc : e.cPos <;> simp [pairDiffReal, sSigned_toReal]
      | some p =>
        cases hc : e.cPos <;> simp [pairDiffReal, sSigned_toReal] <;> ring
    · simp only [heq, ↓reduceIte, zero_add]
      unfold getAccAt
      rw [trieGet_trieSet_ne TRIE_DEPTH e.radIdx targetRadIdx heq]

theorem getAccAt_buildAccTrie (cuts : List RawCut) (acc : NatTrie (Nat × Nat))
    {targetRadIdx : Nat} (ht : targetRadIdx < 2 ^ TRIE_DEPTH) :
    pairDiffReal (getAccAt (buildAccTrie cuts acc) targetRadIdx) =
      pairDiffReal (getAccAt acc targetRadIdx) + cutsWeightAt targetRadIdx cuts := by
  induction cuts generalizing acc with
  | nil => simp [buildAccTrie, cutsWeightAt]
  | cons c rest ih =>
    have hcons : cutsWeightAt targetRadIdx (c :: rest) =
        cutEntriesWeightAt c.weightNum targetRadIdx c.entries + cutsWeightAt targetRadIdx rest := by
      simp [cutsWeightAt]
    unfold buildAccTrie
    rw [hcons, ih, getAccAt_accumEntriesTrie c.weightNum c.entries acc ht]
    ring

/-! ### Radius and Tier enclosure soundness -/

/-- Positive real interaction radius `√(r2Num / r2Den)`. -/
def radReal (r : RadiusEntry) : ℝ :=
  Real.sqrt ((r.r2Num : ℝ) / (r.r2Den : ℝ))

def evenWeightEntry (r : RadiusEntry) : Nat → Nat
  | 0 => r.we0 | 1 => r.we1 | 2 => r.we2 | 3 => r.we3 | _ => r.we4

def oddWeightEntry (r : RadiusEntry) : Nat → Nat
  | 0 => r.wo0 | 1 => r.wo1 | 2 => r.wo2 | 3 => r.wo3 | _ => r.wo4

structure RadiusSound (r : RadiusEntry) : Prop where
  r2Den_pos : 1 ≤ r.r2Den
  rHi_pos : 1 ≤ r.rHi
  rHi_ub : r.rHi + 1 ≤ 2 * B_HI
  rad_pos : 0 < radReal r
  rad_le_two : radReal r ≤ 2
  rad_sq : (radReal r) ^ 2 = (r.r2Num : ℝ) / (r.r2Den : ℝ)
  rHi_le : (r.rHi : ℝ) ≤ (B_HI : ℝ) * radReal r
  le_rHi1 : (B_HI : ℝ) * radReal r ≤ (r.rHi : ℝ) + 1
  even_bounds : ∀ j : Nat, j < 5 →
    (evenWeightEntry r j : ℝ) ≤
      (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) / radReal r ∧
    (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) / radReal r ≤
      (evenWeightEntry r j : ℝ) + 2
  odd_bounds : ∀ j : Nat, j < 5 →
    (oddWeightEntry r j : ℝ) ≤
      (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) ∧
    (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) ≤
      (oddWeightEntry r j : ℝ) + 1
  wr10_bound :
    (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ 9 ≤ (r.wr10Ub : ℝ)

theorem checkEvenOddBounds_sound {r : RadiusEntry}
    (hden : 1 ≤ r.r2Den)
    (hrad_pos : 0 < radReal r) (hrad_sq : (radReal r) ^ 2 = (r.r2Num : ℝ) / (r.r2Den : ℝ))
    (hlo : (r.rHi : ℝ) ≤ (B_HI : ℝ) * radReal r)
    (hhi : (B_HI : ℝ) * radReal r ≤ (r.rHi : ℝ) + 1)
    {j we wo : Nat}
    (hok : checkEvenOddBounds r.r2Num r.r2Den r.rHi r.dMag j we wo = true) :
    ((we : ℝ) ≤ (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) / radReal r ∧
     (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) / radReal r ≤ (we : ℝ) + 2) ∧
    ((wo : ℝ) ≤ (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) ∧
     (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) ≤ (wo : ℝ) + 1) := by
  unfold checkEvenOddBounds at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def, powNat_eq] at hok
  rcases hok with ⟨⟨⟨he1, he2⟩, ho1⟩, ho2⟩
  have hW : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
  have hBHI : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hdenJ : (0 : ℝ) < ((r.r2Den : ℝ) ^ j) := pow_pos hdenR j
  have hpow2j : (radReal r) ^ (2 * j) = ((r.r2Num : ℝ) ^ j) / ((r.r2Den : ℝ) ^ j) := by
    rw [pow_mul, hrad_sq, div_pow]
  have he1R : (we : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * ((r.rHi : ℝ) + 1) ≤
      (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) * (B_HI : ℝ) := by exact_mod_cast he1
  have he2R : (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) * (B_HI : ℝ) ≤
      ((we : ℝ) + 2) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * (r.rHi : ℝ) := by exact_mod_cast he2
  have ho1R : (wo : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) ≤
      (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) := by exact_mod_cast ho1
  have ho2R : (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) ≤
      ((wo : ℝ) + 1) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) := by exact_mod_cast ho2
  have hdenomE : (0 : ℝ) < (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * radReal r * (B_HI : ℝ) := by
    positivity
  have hdenomO : (0 : ℝ) < (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hpow2j]
    have hstep : (we : ℝ) * ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * radReal r * (B_HI : ℝ)) ≤
        (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) * (B_HI : ℝ) := by
      have hmul : (we : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * ((B_HI : ℝ) * radReal r) ≤
          (we : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * ((r.rHi : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left hhi ?_; positivity
      linarith
    have hq : (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (((r.r2Num : ℝ) ^ j) / ((r.r2Den : ℝ) ^ j)) /
        radReal r =
        ((B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) * (B_HI : ℝ)) /
          ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * radReal r * (B_HI : ℝ)) := by
      field_simp [hW.ne', hdenJ.ne', hrad_pos.ne', hBHI.ne']
    rw [hq, le_div_iff₀ hdenomE]
    exact hstep
  · rw [hpow2j]
    have hstep : (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) * (B_HI : ℝ) ≤
        ((we : ℝ) + 2) * ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * radReal r * (B_HI : ℝ)) := by
      have hmul : ((we : ℝ) + 2) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * (r.rHi : ℝ) ≤
          ((we : ℝ) + 2) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * ((B_HI : ℝ) * radReal r) := by
        refine mul_le_mul_of_nonneg_left hlo ?_; positivity
      linarith
    have hq : (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (((r.r2Num : ℝ) ^ j) / ((r.r2Den : ℝ) ^ j)) /
        radReal r =
        ((B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j) * (B_HI : ℝ)) /
          ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j) * radReal r * (B_HI : ℝ)) := by
      field_simp [hW.ne', hdenJ.ne', hrad_pos.ne', hBHI.ne']
    rw [hq, div_le_iff₀ hdenomE]
    exact hstep
  · rw [hpow2j]
    have hq : (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (((r.r2Num : ℝ) ^ j) / ((r.r2Den : ℝ) ^ j)) =
        ((B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j)) / ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j)) := by
      field_simp [hW.ne', hdenJ.ne']
    rw [hq, le_div_iff₀ hdenomO]
    linarith
  · rw [hpow2j]
    have hq : (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (((r.r2Num : ℝ) ^ j) / ((r.r2Den : ℝ) ^ j)) =
        ((B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ j)) / ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ j)) := by
      field_simp [hW.ne', hdenJ.ne']
    rw [hq, div_le_iff₀ hdenomO]
    linarith

theorem checkRadiusEntry_sound {r : RadiusEntry} (h : checkRadiusEntry r = true) :
    RadiusSound r := by
  unfold checkRadiusEntry at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def, powNat_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnum, hden⟩, hrHi⟩, hrUb⟩, hsq1, hsq2⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h10⟩
  have hnumR : (0 : ℝ) < (r.r2Num : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hdiv_pos : 0 < (r.r2Num : ℝ) / (r.r2Den : ℝ) := div_pos hnumR hdenR
  have hrad_pos : 0 < radReal r := Real.sqrt_pos.mpr hdiv_pos
  have hrad_sq : (radReal r) ^ 2 = (r.r2Num : ℝ) / (r.r2Den : ℝ) :=
    Real.sq_sqrt hdiv_pos.le
  have hBHISQ : (B_HI_SQ : ℝ) = (B_HI : ℝ) ^ 2 := by
    unfold B_HI_SQ B_HI; norm_num
  have hBHI_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hsq1R : (r.rHi : ℝ) * (r.rHi : ℝ) * (r.r2Den : ℝ) ≤ (r.r2Num : ℝ) * (B_HI_SQ : ℝ) := by
    exact_mod_cast hsq1
  have hsq2R : (r.r2Num : ℝ) * (B_HI_SQ : ℝ) ≤
      ((r.rHi : ℝ) + 1) * ((r.rHi : ℝ) + 1) * (r.r2Den : ℝ) := by
    exact_mod_cast hsq2
  have hrHi_le : (r.rHi : ℝ) ≤ (B_HI : ℝ) * radReal r := by
    have hsq : (r.rHi : ℝ) ^ 2 ≤ ((B_HI : ℝ) * radReal r) ^ 2 := by
      have hdiv_le : (r.rHi : ℝ) ^ 2 ≤ (B_HI_SQ : ℝ) * ((r.r2Num : ℝ) / (r.r2Den : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hdenR]
        nlinarith
      calc (r.rHi : ℝ) ^ 2
        _ ≤ (B_HI_SQ : ℝ) * ((r.r2Num : ℝ) / (r.r2Den : ℝ)) := hdiv_le
        _ = (B_HI : ℝ) ^ 2 * (radReal r) ^ 2 := by rw [hBHISQ, hrad_sq]
        _ = ((B_HI : ℝ) * radReal r) ^ 2 := (mul_pow _ _ 2).symm
    have hprod_nn : 0 ≤ (B_HI : ℝ) * radReal r := mul_nonneg hBHI_pos.le hrad_pos.le
    have hrHi_nn : (0 : ℝ) ≤ (r.rHi : ℝ) := Nat.cast_nonneg r.rHi
    nlinarith
  have hle_rHi1 : (B_HI : ℝ) * radReal r ≤ (r.rHi : ℝ) + 1 := by
    have hsq : ((B_HI : ℝ) * radReal r) ^ 2 ≤ ((r.rHi : ℝ) + 1) ^ 2 := by
      have hdiv_le : (B_HI_SQ : ℝ) * ((r.r2Num : ℝ) / (r.r2Den : ℝ)) ≤ ((r.rHi : ℝ) + 1) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hdenR]
        nlinarith
      calc ((B_HI : ℝ) * radReal r) ^ 2
        _ = (B_HI : ℝ) ^ 2 * (radReal r) ^ 2 := mul_pow _ _ 2
        _ = (B_HI_SQ : ℝ) * ((r.r2Num : ℝ) / (r.r2Den : ℝ)) := by rw [hBHISQ, hrad_sq]
        _ ≤ ((r.rHi : ℝ) + 1) ^ 2 := hdiv_le
    have hrHi_nn : (0 : ℝ) ≤ (r.rHi : ℝ) := Nat.cast_nonneg r.rHi
    nlinarith [hrad_pos, hBHI_pos]
  have hrad_le_two : radReal r ≤ 2 := by
    have hubR : (r.rHi : ℝ) + 1 ≤ 2 * (B_HI : ℝ) := by exact_mod_cast hrUb
    have : (B_HI : ℝ) * radReal r ≤ 2 * (B_HI : ℝ) := hle_rHi1.trans hubR
    nlinarith
  have b0 := checkEvenOddBounds_sound hden hrad_pos hrad_sq hrHi_le hle_rHi1 h0
  have b1 := checkEvenOddBounds_sound hden hrad_pos hrad_sq hrHi_le hle_rHi1 h1
  have b2 := checkEvenOddBounds_sound hden hrad_pos hrad_sq hrHi_le hle_rHi1 h2
  have b3 := checkEvenOddBounds_sound hden hrad_pos hrad_sq hrHi_le hle_rHi1 h3
  have b4 := checkEvenOddBounds_sound hden hrad_pos hrad_sq hrHi_le hle_rHi1 h4
  have hwr10 : (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ 9 ≤ (r.wr10Ub : ℝ) := by
    have h10R : (B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ 5) * (B_HI : ℝ) ≤
        (r.wr10Ub : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ 5) * (r.rHi : ℝ) := by
      exact_mod_cast h10
    have hW : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
    have hden5 : (0 : ℝ) < ((r.r2Den : ℝ) ^ 5) := pow_pos hdenR 5
    have hpow10 : (radReal r) ^ 10 = ((r.r2Num : ℝ) ^ 5) / ((r.r2Den : ℝ) ^ 5) := by
      have : (10 : Nat) = 2 * 5 := rfl
      rw [this, pow_mul, hrad_sq, div_pow]
    have hpow9 : (radReal r) ^ 9 = (((r.r2Num : ℝ) ^ 5) / ((r.r2Den : ℝ) ^ 5)) / radReal r := by
      rw [← hpow10]
      have : (radReal r) ^ 10 = (radReal r) ^ 9 * radReal r := pow_succ (radReal r) 9
      rw [this, mul_div_cancel_right₀ _ hrad_pos.ne']
    rw [hpow9]
    have hdenom : (0 : ℝ) < (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ 5) * radReal r * (B_HI : ℝ) := by
      positivity
    have hq : (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) *
        ((((r.r2Num : ℝ) ^ 5) / ((r.r2Den : ℝ) ^ 5)) / radReal r) =
        ((B_W : ℝ) * (r.dMag : ℝ) * ((r.r2Num : ℝ) ^ 5) * (B_HI : ℝ)) /
          ((W_DEN : ℝ) * ((r.r2Den : ℝ) ^ 5) * radReal r * (B_HI : ℝ)) := by
      field_simp [hW.ne', hden5.ne', hrad_pos.ne', hBHI_pos.ne']
    rw [hq, div_le_iff₀ hdenom]
    have hmul : (r.wr10Ub : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ 5) * (r.rHi : ℝ) ≤
        (r.wr10Ub : ℝ) * (W_DEN : ℝ) * ((r.r2Den : ℝ) ^ 5) * ((B_HI : ℝ) * radReal r) := by
      refine mul_le_mul_of_nonneg_left hrHi_le ?_; positivity
    linarith
  refine ⟨hden, hrHi, hrUb, hrad_pos, hrad_le_two, hrad_sq, hrHi_le, hle_rHi1, ?_, ?_, hwr10⟩
  · intro j hj
    match j with
    | 0 => exact b0.1
    | 1 => exact b1.1
    | 2 => exact b2.1
    | 3 => exact b3.1
    | 4 => exact b4.1
    | _ + 5 => omega
  · intro j hj
    match j with
    | 0 => exact b0.2
    | 1 => exact b1.2
    | 2 => exact b2.2
    | 3 => exact b3.2
    | 4 => exact b4.2
    | _ + 5 => omega

theorem checkAllRadii_sound {rads : List RadiusEntry} (h : checkAllRadii rads = true) :
    ∀ r ∈ rads, RadiusSound r := by
  induction rads with
  | nil => intro _ hm; simp at hm
  | cons r rs ih =>
    simp only [checkAllRadii, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact checkRadiusEntry_sound h.1
    · exact ih h.2 x hmem

theorem sumWe0Drop_eq (rs : List RadiusEntry) :
    (sumWe0Drop rs : ℝ) = (rs.map fun r => (r.we0 : ℝ) + 2).sum := by
  induction rs with
  | nil => simp [sumWe0Drop]
  | cons r rest ih =>
    simp only [sumWe0Drop, nat_add_def, Nat.cast_add, Nat.cast_ofNat, ih, List.map_cons,
      List.sum_cons]

theorem sumWe0DropAfter_eq (rs : List RadiusEntry) (skip : Nat) :
    sumWe0DropAfter rs skip = sumWe0Drop (rs.drop skip) := by
  induction rs generalizing skip with
  | nil => simp [sumWe0DropAfter, sumWe0Drop]
  | cons r rest ih =>
    cases skip with
    | zero => simp [sumWe0DropAfter, sumWe0Drop]
    | succ k => simp [sumWe0DropAfter, ih]

theorem sumWr10Take_eq (rs : List RadiusEntry) (rem : Nat) :
    (sumWr10Take rs rem : ℝ) = ((rs.take rem).map fun r => (r.wr10Ub : ℝ)).sum := by
  induction rs generalizing rem with
  | nil => simp [sumWr10Take]
  | cons r rest ih =>
    cases rem with
    | zero => simp [sumWr10Take]
    | succ k => simp [sumWr10Take, ih]

theorem match_evenWeightEntry (r : RadiusEntry) {j : Nat} (hj : j < 5) :
    (match j with | 0 => r.we0 | 1 => r.we1 | 2 => r.we2 | 3 => r.we3 | _ => r.we4) =
      evenWeightEntry r j := by
  rcases j with _ | _ | _ | _ | _ | j5
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem match_oddWeightEntry (r : RadiusEntry) {j : Nat} (hj : j < 5) :
    (match j with | 0 => r.wo0 | 1 => r.wo1 | 2 => r.wo2 | 3 => r.wo3 | _ => r.wo4) =
      oddWeightEntry r j := by
  rcases j with _ | _ | _ | _ | _ | j5
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem sumWeJTake_eq (j : Nat) (hj : j < 5) (rs : List RadiusEntry) (rem : Nat) :
    (sumWeJTake j rs rem : ℝ) =
      ((rs.take rem).map fun r => (evenWeightEntry r j : ℝ) + 2).sum := by
  induction rs generalizing rem with
  | nil => simp [sumWeJTake]
  | cons r rest ih =>
    cases rem with
    | zero => simp [sumWeJTake]
    | succ k =>
      rcases j with _ | _ | _ | _ | _ | j5
      · simp [sumWeJTake, evenWeightEntry, ih k]
      · simp [sumWeJTake, evenWeightEntry, ih k]
      · simp [sumWeJTake, evenWeightEntry, ih k]
      · simp [sumWeJTake, evenWeightEntry, ih k]
      · simp [sumWeJTake, evenWeightEntry, ih k]
      · omega

theorem sumWoJTake_eq (j : Nat) (hj : j < 5) (rs : List RadiusEntry) (rem : Nat) :
    (sumWoJTake j rs rem : ℝ) =
      ((rs.take rem).map fun r => (oddWeightEntry r j : ℝ) + 1).sum := by
  induction rs generalizing rem with
  | nil => simp [sumWoJTake]
  | cons r rest ih =>
    cases rem with
    | zero => simp [sumWoJTake]
    | succ k =>
      rcases j with _ | _ | _ | _ | _ | j5
      · simp [sumWoJTake, oddWeightEntry, ih k]
      · simp [sumWoJTake, oddWeightEntry, ih k]
      · simp [sumWoJTake, oddWeightEntry, ih k]
      · simp [sumWoJTake, oddWeightEntry, ih k]
      · simp [sumWoJTake, oddWeightEntry, ih k]
      · omega

theorem checkAllTiers_mem {nRads : Nat} {allRads : List RadiusEntry} {tiers : List TierSpec}
    (h : checkAllTiers nRads allRads tiers = true) :
    ∀ ts ∈ tiers, checkTierSpec nRads allRads ts = true := by
  induction tiers with
  | nil => intro _ hm; simp at hm
  | cons t rest ih =>
    simp only [checkAllTiers, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

/-! ### Boolean Quadric Cut Construction and Exact `dualProfile` Aggregation -/

def natTripleToSpace3 (divisor : Nat) (p : Nat × Nat × Nat) : Space3 :=
  WithLp.toLp 2 fun k : Fin 3 =>
    (match k.val with | 0 => (p.1 : ℝ) | 1 => (p.2.1 : ℝ) | _ => (p.2.2 : ℝ)) /
      Real.sqrt (divisor : ℝ)

theorem natAbsDiff_sq_eq (a b : Nat) :
    ((natAbsDiff a b : Nat) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold natAbsDiff
  simp only [nat_add_def, nat_sub_def]
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, Nat.zero_add, Nat.cast_sub h]
    ring
  · have h2 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h2, Nat.add_zero, Nat.cast_sub h]

theorem norm_sq_natTripleToSpace3_sub {divisor : Nat} (hdiv : 1 ≤ divisor)
    (a b : Nat × Nat × Nat) :
    ‖natTripleToSpace3 divisor b - natTripleToSpace3 divisor a‖ ^ 2 =
      (sqDistNatPt a b : ℝ) / (divisor : ℝ) := by
  have hdivR : (0 : ℝ) < (divisor : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsq_div : (Real.sqrt (divisor : ℝ)) ^ 2 = (divisor : ℝ) := Real.sq_sqrt hdivR.le
  rw [← real_inner_self_eq_norm_sq, TruthMines.QuaternionRotation.inner_eq_three]
  have hc0 : (natTripleToSpace3 divisor b - natTripleToSpace3 divisor a) 0 =
      (b.1 : ℝ) / Real.sqrt (divisor : ℝ) - (a.1 : ℝ) / Real.sqrt (divisor : ℝ) := rfl
  have hc1 : (natTripleToSpace3 divisor b - natTripleToSpace3 divisor a) 1 =
      (b.2.1 : ℝ) / Real.sqrt (divisor : ℝ) - (a.2.1 : ℝ) / Real.sqrt (divisor : ℝ) := rfl
  have hc2 : (natTripleToSpace3 divisor b - natTripleToSpace3 divisor a) 2 =
      (b.2.2 : ℝ) / Real.sqrt (divisor : ℝ) - (a.2.2 : ℝ) / Real.sqrt (divisor : ℝ) := rfl
  rw [hc0, hc1, hc2]
  unfold sqDistNatPt
  simp only [nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_mul]
  have hdx := natAbsDiff_sq_eq a.1 b.1
  have hdy := natAbsDiff_sq_eq a.2.1 b.2.1
  have hdz := natAbsDiff_sq_eq a.2.2 b.2.2
  have hsr : Real.sqrt (divisor : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdivR).ne'
  have hsum :
      ((b.1 : ℝ) / Real.sqrt (divisor : ℝ) - (a.1 : ℝ) / Real.sqrt (divisor : ℝ)) *
        ((b.1 : ℝ) / Real.sqrt (divisor : ℝ) - (a.1 : ℝ) / Real.sqrt (divisor : ℝ)) +
      ((b.2.1 : ℝ) / Real.sqrt (divisor : ℝ) - (a.2.1 : ℝ) / Real.sqrt (divisor : ℝ)) *
        ((b.2.1 : ℝ) / Real.sqrt (divisor : ℝ) - (a.2.1 : ℝ) / Real.sqrt (divisor : ℝ)) +
      ((b.2.2 : ℝ) / Real.sqrt (divisor : ℝ) - (a.2.2 : ℝ) / Real.sqrt (divisor : ℝ)) *
        ((b.2.2 : ℝ) / Real.sqrt (divisor : ℝ) - (a.2.2 : ℝ) / Real.sqrt (divisor : ℝ)) =
      (((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 + ((a.2.1 : ℝ) - (b.2.1 : ℝ)) ^ 2 +
        ((a.2.2 : ℝ) - (b.2.2 : ℝ)) ^ 2) / (Real.sqrt (divisor : ℝ)) ^ 2 := by
    field_simp [hsr]
    ring
  rw [hsum, hsq_div, ← hdx, ← hdy, ← hdz]
  ring

def maskOfFn : (m : Nat) → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * maskOfFn k (fun i => f (i + 1))

theorem maskOfFn_lt_pow (m : Nat) (f : Nat → Bool) : maskOfFn m f < 2 ^ m := by
  induction m generalizing f with
  | zero => simp [maskOfFn]
  | succ k ih =>
    have hk := ih (fun i => f (i + 1))
    unfold maskOfFn
    rw [Nat.pow_succ]
    cases f 0
    · simp; omega
    · simp; omega

theorem maskBit_maskOfFn (m : Nat) (f : Nat → Bool) :
    ∀ idx < m, maskBit (maskOfFn m f) idx = f idx := by
  induction m generalizing f with
  | zero => intro _ h; omega
  | succ k ih =>
    intro idx hidx
    cases idx with
    | zero =>
      unfold maskBit maskOfFn
      simp only [powNat_eq, pow_zero, nat_div_def, nat_mod_def, Nat.div_one]
      cases hf0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hm0 : (2 * maskOfFn k (fun i => f (i + 1))) % 2 = 0 := by omega
        rw [hm0]; rfl
      · simp only [↓reduceIte]
        have hm1 : (1 + 2 * maskOfFn k (fun i => f (i + 1))) % 2 = 1 := by omega
        rw [hm1]; rfl
    | succ j =>
      have hj : j < k := by omega
      have hstep : maskBit (maskOfFn (k + 1) f) (j + 1) =
          maskBit (maskOfFn k (fun i => f (i + 1))) j := by
        unfold maskBit
        simp only [powNat_eq, nat_div_def, nat_mod_def]
        have hval : maskOfFn (k + 1) f =
            (if f 0 then 1 else 0) + 2 * maskOfFn k (fun i => f (i + 1)) := rfl
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hval, hpow, ← Nat.div_div_eq_div_mul]
        have hdiv2 : ((if f 0 then 1 else 0) + 2 * maskOfFn k (fun i => f (i + 1))) / 2 =
            maskOfFn k (fun i => f (i + 1)) := by
          cases f 0
          · simp
          · simp; omega
        rw [hdiv2]
      rw [hstep, ih (fun i => f (i + 1)) j hj]

theorem checkAllMasks_at {entries : List RawCutEntry} :
    ∀ (bound mask : Nat), mask ≤ bound → checkAllMasks entries bound = true →
      checkCutMask entries mask = true
  | 0, mask, hle, h => by
    have hm : mask = 0 := by omega
    subst hm; simpa [checkAllMasks] using h
  | b + 1, mask, hle, h => by
    simp only [checkAllMasks, Bool.and_eq_true, nat_add_def] at h
    by_cases hm : mask = b + 1
    · subst hm; exact h.1
    · exact checkAllMasks_at b mask (by omega) h.2

theorem checkCutMask_loop_eq (es : List RawCutEntry) (mask posSum negSum : Nat) :
    (checkCutMask.loop mask es posSum negSum = true) ↔
      ((negSum : ℝ) - (posSum : ℝ) ≤
        (es.map fun e =>
          if (maskBit mask e.i && maskBit mask e.j) = true then
            (sSigned e.cPos e.cMag).toReal
          else 0).sum) := by
  induction es generalizing posSum negSum with
  | nil =>
    simp only [checkCutMask.loop, Nat.ble_eq, List.map_nil, List.sum_nil]
    constructor
    · intro h; have hR : (negSum : ℝ) ≤ (posSum : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have hR : (negSum : ℝ) ≤ (posSum : ℝ) := by linarith
      exact_mod_cast hR
  | cons e rest ih =>
    unfold checkCutMask.loop
    by_cases hmb : (maskBit mask e.i && maskBit mask e.j) = true
    · simp only [hmb, ↓reduceIte, List.map_cons, List.sum_cons]
      cases hc : e.cPos
      · simp only [nat_add_def, ih, sSigned_toReal, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
        constructor <;> intro h <;> linarith
      · simp only [nat_add_def, ih, sSigned_toReal, ↓reduceIte, Nat.cast_add]
        constructor <;> intro h <;> linarith
    · have hmbf : (maskBit mask e.i && maskBit mask e.j) = false :=
        Bool.eq_false_iff.mpr hmb
      simp only [hmbf, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, List.sum_cons, zero_add]

theorem sum_fin_filter_entries {m : Nat} (F : Fin m → Fin m → ℝ) (es : List RawCutEntry)
    (hidx : ∀ e ∈ es, e.i < m ∧ e.j < m) :
    (∑ i : Fin m, ∑ j : Fin m,
      ((es.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
        fun e => (sSigned e.cPos e.cMag).toReal).sum * F i j) =
    (es.map fun e =>
      if h : e.i < m ∧ e.j < m then
        (sSigned e.cPos e.cMag).toReal * F ⟨e.i, h.1⟩ ⟨e.j, h.2⟩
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
          fun x => (sSigned x.cPos x.cMag).toReal).sum * F i j =
        (if i = i0 then if j = j0 then (sSigned e.cPos e.cMag).toReal * F i j else 0 else 0) +
        (((rest.filter fun x => Nat.beq x.i i.val && Nat.beq x.j j.val).map
          fun x => (sSigned x.cPos x.cMag).toReal).sum * F i j) := by
      intro i j
      rw [List.filter_cons]
      have hcond : (Nat.beq e.i i.val && Nat.beq e.j j.val) = true ↔ (i = i0 ∧ j = j0) := by
        simp only [Bool.and_eq_true, Nat.beq_eq, Fin.ext_iff, i0, j0]
        tauto
      by_cases hi : i = i0
      · by_cases hj : j = j0
        · have hct : (Nat.beq e.i i.val && Nat.beq e.j j.val) = true := hcond.mpr ⟨hi, hj⟩
          rw [hct]
          simp [hi, hj, add_mul]
        · have hcf : (Nat.beq e.i i.val && Nat.beq e.j j.val) = false :=
            Bool.eq_false_iff.mpr (fun h => hj (hcond.mp h).2)
          rw [hcf]
          simp [hi, hj]
      · have hcf : (Nat.beq e.i i.val && Nat.beq e.j j.val) = false :=
          Bool.eq_false_iff.mpr (fun h => hi (hcond.mp h).1)
        rw [hcf]
        simp [hi]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih hrest]
    have hsingle :
        (∑ i : Fin m, ∑ j : Fin m,
          if i = i0 then if j = j0 then (sSigned e.cPos e.cMag).toReal * F i j else 0 else 0) =
        (sSigned e.cPos e.cMag).toReal * F i0 j0 := by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m,
            if i = i0 then if j = j0 then (sSigned e.cPos e.cMag).toReal * F i j else 0 else 0) =
          if i = i0 then (sSigned e.cPos e.cMag).toReal * F i j0 else 0 := by
        intro i
        by_cases hi : i = i0 <;> simp [hi]
      simp_rw [hinner]
      simp
    rw [hsingle]
    simp [List.map_cons, List.sum_cons, he, i0, j0]

def entryRadiusReal (rads : List RadiusEntry) (e : RawCutEntry) : ℝ :=
  if e.radIdx = 0 then 0
  else match rads[e.radIdx - 1]? with
    | some r => radReal r
    | none => 0

theorem checkCutEntriesGeom_sound {arity divisor : Nat} (hdiv : 1 ≤ divisor)
    {pts : List (Nat × Nat × Nat)} (hpts : pts.length = arity)
    {rads : List RadiusEntry} (hlen : rads.length ≤ 2 ^ TRIE_DEPTH)
    (hrads : ∀ r ∈ rads, RadiusSound r)
    {es : List RawCutEntry}
    (hgeom : checkCutEntriesGeom arity divisor pts (buildRadTrie rads 0 .empty) es = true) :
    ∀ e ∈ es,
      ∃ (hi : e.i < pts.length) (hj : e.j < pts.length),
        (e.i < arity ∧ e.j < arity) ∧
        e.radIdx ≤ rads.length ∧
        ‖natTripleToSpace3 divisor (pts[e.j]'hj) -
          natTripleToSpace3 divisor (pts[e.i]'hi)‖ = entryRadiusReal rads e := by
  induction es with
  | nil => intro _ hm; simp at hm
  | cons e rest ih =>
    unfold checkCutEntriesGeom at hgeom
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
      · have h0t : Nat.beq x.radIdx 0 = true := Nat.beq_eq.mpr h0
        rw [h0t] at hokG
        simp only [↓reduceIte, Nat.beq_eq] at hokG
        refine ⟨by omega, ?_⟩
        have hsq := norm_sq_natTripleToSpace3_sub hdiv (pts[x.i]'hi_lt) (pts[x.j]'hj_lt)
        rw [hokG, Nat.cast_zero, zero_div] at hsq
        have hn0 : ‖natTripleToSpace3 divisor (pts[x.j]'hj_lt) -
            natTripleToSpace3 divisor (pts[x.i]'hi_lt)‖ = 0 := by
          nlinarith [norm_nonneg (natTripleToSpace3 divisor (pts[x.j]'hj_lt) -
            natTripleToSpace3 divisor (pts[x.i]'hi_lt))]
        simp [entryRadiusReal, h0, hn0]
      · have h0f : Nat.beq x.radIdx 0 = false :=
          Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using h0)
        rw [h0f] at hokG
        simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_def,
          buildRadTrie_zero_get rads hlen] at hokG
        cases hr : rads[x.radIdx - 1]? with
        | none => rw [hr] at hokG; simp at hokG
        | some r =>
          rw [hr] at hokG
          simp only [Nat.beq_eq, nat_mul_def] at hokG
          have hk_lt : x.radIdx - 1 < rads.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr
            simp at hr
          have hmem_r : r ∈ rads := List.mem_of_getElem? hr
          have hRS := hrads r hmem_r
          refine ⟨by omega, ?_⟩
          have hdivR : (0 : ℝ) < (divisor : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
          have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by
            exact_mod_cast (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega))
          have hokGR : (sqDistNatPt (pts[x.i]'hi_lt) (pts[x.j]'hj_lt) : ℝ) * (r.r2Den : ℝ) =
              (divisor : ℝ) * (r.r2Num : ℝ) := by exact_mod_cast hokG
          have hsq := norm_sq_natTripleToSpace3_sub hdiv (pts[x.i]'hi_lt) (pts[x.j]'hj_lt)
          have hsq_eq : (sqDistNatPt (pts[x.i]'hi_lt) (pts[x.j]'hj_lt) : ℝ) / (divisor : ℝ) =
              (r.r2Num : ℝ) / (r.r2Den : ℝ) := by
            rw [div_eq_div_iff hdivR.ne' hdenR.ne']
            linarith
          rw [hsq_eq, ← hRS.rad_sq] at hsq
          have hnn := norm_nonneg (natTripleToSpace3 divisor (pts[x.j]'hj_lt) -
            natTripleToSpace3 divisor (pts[x.i]'hi_lt))
          have heq_norm : ‖natTripleToSpace3 divisor (pts[x.j]'hj_lt) -
              natTripleToSpace3 divisor (pts[x.i]'hi_lt)‖ = radReal r := by
            nlinarith [hRS.rad_pos]
          simp [entryRadiusReal, h0, hr, heq_norm]
    · exact ih hrestG x hmem

def rawCutToValidRealCut {rads : List RadiusEntry} (hlen : rads.length ≤ 2 ^ TRIE_DEPTH)
    (hrads : ∀ r ∈ rads, RadiusSound r) (c : RawCut)
    (hc : checkSingleCut (buildRadTrie rads 0 .empty) c = true) : ValidRealCut := by
  have hc_unfold : Nat.ble 1 c.arity = true ∧ Nat.ble 1 c.divisor = true ∧
      Nat.beq (listLenNat c.pts 0) c.arity = true ∧
      checkAllMasks c.entries (Nat.sub (powNat 2 c.arity) 1) = true ∧
      checkCutEntriesGeom c.arity c.divisor c.pts (buildRadTrie rads 0 .empty) c.entries = true := by
    unfold checkSingleCut at hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  rcases hc_unfold with ⟨_, hdivB, hptsB, hmasks, hgeom⟩
  have hdiv : 1 ≤ c.divisor := Nat.ble_eq.mp hdivB
  have hpts : c.pts.length = c.arity := by
    have := Nat.beq_eq.mp hptsB
    rw [listLenNat_eq, Nat.add_zero] at this
    exact this
  have hgeomS := checkCutEntriesGeom_sound hdiv hpts hlen hrads hgeom
  refine
    { arity := c.arity
      pts := fun i => natTripleToSpace3 c.divisor (c.pts[i.val]'(by omega))
      coeff := fun i j =>
        ((c.entries.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
          fun e => (sSigned e.cPos e.cMag).toReal).sum
      weight := (c.weightNum : ℝ) / (W_DEN : ℝ)
      weight_nonneg := by unfold W_DEN; positivity
      pointwise_nonneg := ?_ }
  intro x
  let fBool : Nat → Bool := fun idx => if h : idx < c.arity then x ⟨idx, h⟩ else false
  let mask := maskOfFn c.arity fBool
  have hmask_lt : mask < 2 ^ c.arity := maskOfFn_lt_pow c.arity fBool
  have hmask_le : mask ≤ Nat.sub (powNat 2 c.arity) 1 := by
    rw [powNat_eq, nat_sub_def]; omega
  have hcm : checkCutMask c.entries mask = true :=
    checkAllMasks_at _ mask hmask_le hmasks
  have hloop := (checkCutMask_loop_eq c.entries mask 0 0).mp hcm
  simp only [Nat.cast_zero, sub_self] at hloop
  have hidx : ∀ e ∈ c.entries, e.i < c.arity ∧ e.j < c.arity := by
    intro e he
    obtain ⟨_, _, h1, _⟩ := hgeomS e he
    exact h1
  have hrew : (∑ i : Fin c.arity, ∑ j : Fin c.arity,
      if x i && x j then
        ((c.entries.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
          fun e => (sSigned e.cPos e.cMag).toReal).sum
      else 0) =
      (∑ i : Fin c.arity, ∑ j : Fin c.arity,
        ((c.entries.filter fun e => Nat.beq e.i i.val && Nat.beq e.j j.val).map
          fun e => (sSigned e.cPos e.cMag).toReal).sum *
          (if x i && x j then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases (x i && x j) <;> simp
  rw [hrew, sum_fin_filter_entries _ c.entries hidx]
  refine hloop.trans_eq ?_
  congr 1
  refine List.map_congr_left fun e he => ?_
  have ⟨hi, hj⟩ := hidx e he
  have hbi : maskBit mask e.i = x ⟨e.i, hi⟩ := by
    rw [maskBit_maskOfFn c.arity fBool e.i hi]; simp [fBool, hi]
  have hbj : maskBit mask e.j = x ⟨e.j, hj⟩ := by
    rw [maskBit_maskOfFn c.arity fBool e.j hj]; simp [fBool, hj]
  simp only [hi, hj, and_self, ↓reduceDIte, hbi, hbj]
  cases (x ⟨e.i, hi⟩ && x ⟨e.j, hj⟩) <;> simp

theorem rawCutToValidRealCut_weight_response {rads : List RadiusEntry}
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH) (hrads : ∀ r ∈ rads, RadiusSound r)
    (c : RawCut) (hc : checkSingleCut (buildRadTrie rads 0 .empty) c = true) (t : ℝ) :
    (W_DEN : ℝ) * ((rawCutToValidRealCut hlen hrads c hc).weight *
      (rawCutToValidRealCut hlen hrads c hc).response t) =
    (c.entries.map fun e =>
      (c.weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
        Real.sinc (entryRadiusReal rads e * t)).sum := by
  have hc_unfold : Nat.ble 1 c.divisor = true ∧
      Nat.beq (listLenNat c.pts 0) c.arity = true ∧
      checkCutEntriesGeom c.arity c.divisor c.pts (buildRadTrie rads 0 .empty) c.entries = true := by
    unfold checkSingleCut at hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1.1.2, hc.1.1.2, hc.2⟩
  rcases hc_unfold with ⟨hdivB, hptsB, hgeom⟩
  have hdiv : 1 ≤ c.divisor := Nat.ble_eq.mp hdivB
  have hpts : c.pts.length = c.arity := by
    have := Nat.beq_eq.mp hptsB
    rw [listLenNat_eq, Nat.add_zero] at this
    exact this
  have hgeomS := checkCutEntriesGeom_sound hdiv hpts hlen hrads hgeom
  have hidx : ∀ e ∈ c.entries, e.i < c.arity ∧ e.j < c.arity := by
    intro e he; obtain ⟨_, _, h1, _⟩ := hgeomS e he; exact h1
  have hW : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
  unfold ValidRealCut.response rawCutToValidRealCut
  dsimp only
  have hcancel : ∀ S : ℝ, (W_DEN : ℝ) * (((c.weightNum : ℝ) / (W_DEN : ℝ)) * S) =
      (c.weightNum : ℝ) * S := by
    intro S; rw [← mul_assoc, mul_div_cancel₀ _ hW]
  rw [hcancel, sum_fin_filter_entries _ c.entries hidx, list_mul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  obtain ⟨hi_p, hj_p, ⟨hi, hj⟩, _, hnorm⟩ := hgeomS e he
  dsimp only [Function.comp_apply]
  simp only [hi, hj, and_self, ↓reduceDIte]
  have hnorm' :
      ‖natTripleToSpace3 c.divisor (c.pts[e.j]'(by omega)) -
        natTripleToSpace3 c.divisor (c.pts[e.i]'(by omega))‖ =
      entryRadiusReal rads e := hnorm
  rw [hnorm']
  ring

def rawCutsToValidRealCuts {rads : List RadiusEntry} (hlen : rads.length ≤ 2 ^ TRIE_DEPTH)
    (hrads : ∀ r ∈ rads, RadiusSound r) :
    (cuts : List RawCut) → checkAllCuts (buildRadTrie rads 0 .empty) cuts = true →
      List ValidRealCut
  | [], _ => []
  | c :: cs, h =>
    have hc : checkSingleCut (buildRadTrie rads 0 .empty) c = true := by
      simp only [checkAllCuts, Bool.and_eq_true] at h; exact h.1
    have hcs : checkAllCuts (buildRadTrie rads 0 .empty) cs = true := by
      simp only [checkAllCuts, Bool.and_eq_true] at h; exact h.2
    rawCutToValidRealCut hlen hrads c hc :: rawCutsToValidRealCuts hlen hrads cs hcs

def hdrB (hdr : GlobalCertHeader) : ℝ :=
  (hdr.bBoundNum : ℝ) / (W_DEN : ℝ)

def hdrA (hdr : GlobalCertHeader) : ℝ :=
  (hdr.unitNum : ℝ) / (W_DEN : ℝ)

def hdrCosInt (hdr : GlobalCertHeader) : SInt :=
  sSigned (!hdr.cosIsNeg) hdr.cosAbsNum

def hdrCos (hdr : GlobalCertHeader) : ℝ :=
  (hdrCosInt hdr).toReal / (W_DEN : ℝ)

theorem nodup_sum_ite_eq {k0 : Nat} (g : Nat → ℝ) (l : List Nat)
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

theorem entry_partition_sum (rads : List RadiusEntry) (t : ℝ)
    {weightNum : Nat} {es : List RawCutEntry} (hle : ∀ e ∈ es, e.radIdx ≤ rads.length) :
    (es.map fun e =>
      (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
        Real.sinc (entryRadiusReal rads e * t)).sum =
    cutEntriesWeightAt weightNum 0 es +
      ((List.range rads.length).map fun idx =>
        cutEntriesWeightAt weightNum (idx + 1) es *
          Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum := by
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil, cutEntriesWeightAt, zero_mul, zero_add]
    symm
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    simp
  | cons e rest ih =>
    have he_le : e.radIdx ≤ rads.length := hle e List.mem_cons_self
    have hrest_le : ∀ x ∈ rest, x.radIdx ≤ rads.length :=
      fun x hx => hle x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons]
    rw [ih hrest_le]
    have h0_cons : cutEntriesWeightAt weightNum 0 (e :: rest) =
        (if e.radIdx = 0 then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal else 0) +
        cutEntriesWeightAt weightNum 0 rest := by
      simp [cutEntriesWeightAt]
    have hrange_cons :
        ((List.range rads.length).map fun idx =>
          cutEntriesWeightAt weightNum (idx + 1) (e :: rest) *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum =
        ((List.range rads.length).map fun idx =>
          (if e.radIdx = idx + 1 then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t) else 0)).sum +
        ((List.range rads.length).map fun idx =>
          cutEntriesWeightAt weightNum (idx + 1) rest *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun idx _ => ?_
      have hce : cutEntriesWeightAt weightNum (idx + 1) (e :: rest) =
          (if e.radIdx = idx + 1 then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal else 0) +
          cutEntriesWeightAt weightNum (idx + 1) rest := by
        simp [cutEntriesWeightAt]
      rw [hce, add_mul]
      by_cases hc : e.radIdx = idx + 1 <;> simp [hc]
    rw [h0_cons, hrange_cons]
    by_cases h0 : e.radIdx = 0
    · have hzero_range :
          ((List.range rads.length).map fun idx =>
            if e.radIdx = idx + 1 then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
              Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t) else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
        simp [h0]
      rw [hzero_range]
      simp [h0, entryRadiusReal, Real.sinc_zero]
      ring
    · have hk_lt : e.radIdx - 1 < rads.length := by omega
      have hsingle :
          ((List.range rads.length).map fun idx =>
            if e.radIdx = idx + 1 then (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
              Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t) else 0).sum =
          (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
            Real.sinc ((match rads[e.radIdx - 1]? with | some r => radReal r | none => 0) * t) := by
        have hcond : ∀ idx : Nat, (e.radIdx = idx + 1) ↔ (idx = e.radIdx - 1) := by
          intro idx; omega
        simp_rw [hcond]
        exact nodup_sum_ite_eq
          (fun idx => (weightNum : ℝ) * (sSigned e.cPos e.cMag).toReal *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t))
          (List.range rads.length) List.nodup_range (List.mem_range.mpr hk_lt)
      rw [hsingle]
      simp [h0, entryRadiusReal]
      ring

theorem cuts_response_eq_partition {rads : List RadiusEntry}
    (hlen : rads.length ≤ 2 ^ TRIE_DEPTH) (hrads : ∀ r ∈ rads, RadiusSound r)
    (cuts : List RawCut) (hcuts : checkAllCuts (buildRadTrie rads 0 .empty) cuts = true) (t : ℝ) :
    (W_DEN : ℝ) * ((rawCutsToValidRealCuts hlen hrads cuts hcuts).map
      fun C => C.weight * C.response t).sum =
    cutsWeightAt 0 cuts +
      ((List.range rads.length).map fun idx =>
        cutsWeightAt (idx + 1) cuts *
          Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum := by
  induction cuts with
  | nil =>
    simp only [rawCutsToValidRealCuts, List.map_nil, List.sum_nil, mul_zero, cutsWeightAt, zero_add]
    symm
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    simp
  | cons c cs ih =>
    have hc : checkSingleCut (buildRadTrie rads 0 .empty) c = true := by
      simp only [checkAllCuts, Bool.and_eq_true] at hcuts; exact hcuts.1
    have hcs : checkAllCuts (buildRadTrie rads 0 .empty) cs = true := by
      simp only [checkAllCuts, Bool.and_eq_true] at hcuts; exact hcuts.2
    have hle : ∀ e ∈ c.entries, e.radIdx ≤ rads.length := by
      have hc_u : Nat.ble 1 c.divisor = true ∧ Nat.beq (listLenNat c.pts 0) c.arity = true ∧
          checkCutEntriesGeom c.arity c.divisor c.pts (buildRadTrie rads 0 .empty) c.entries = true := by
        unfold checkSingleCut at hc; simp only [Bool.and_eq_true] at hc
        exact ⟨hc.1.1.1.2, hc.1.1.2, hc.2⟩
      have hpts : c.pts.length = c.arity := by
        have := Nat.beq_eq.mp hc_u.2.1; rw [listLenNat_eq, Nat.add_zero] at this; exact this
      intro e he
      obtain ⟨_, _, _, h2, _⟩ :=
        checkCutEntriesGeom_sound (Nat.ble_eq.mp hc_u.1) hpts hlen hrads hc_u.2.2 e he
      exact h2
    simp only [rawCutsToValidRealCuts, List.map_cons, List.sum_cons, mul_add]
    rw [rawCutToValidRealCut_weight_response hlen hrads c hc t, ih hcs,
      entry_partition_sum rads t hle]
    have h0_cons : cutsWeightAt 0 (c :: cs) = cutEntriesWeightAt c.weightNum 0 c.entries + cutsWeightAt 0 cs := by
      simp [cutsWeightAt]
    have hr_cons :
        ((List.range rads.length).map fun idx =>
          cutsWeightAt (idx + 1) (c :: cs) *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum =
        ((List.range rads.length).map fun idx =>
          cutEntriesWeightAt c.weightNum (idx + 1) c.entries *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum +
        ((List.range rads.length).map fun idx =>
          cutsWeightAt (idx + 1) cs *
            Real.sinc ((match rads[idx]? with | some r => radReal r | none => 0) * t)).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun idx _ => ?_
      simp [cutsWeightAt, add_mul]
    rw [h0_cons, hr_cons]
    ring

theorem countUnitRadii_sum_sinc {rads : List RadiusEntry}
    (hrads : ∀ r ∈ rads, RadiusSound r) (unitNum : Nat) (t : ℝ) :
    (rads.map fun r =>
      (if r.r2Num = r.r2Den then (unitNum : ℝ) else 0) * Real.sinc (radReal r * t)).sum =
    (countUnitRadii rads : ℝ) * (unitNum : ℝ) * Real.sinc t := by
  induction rads with
  | nil => simp [countUnitRadii]
  | cons r rs ih =>
    have hRS := hrads r List.mem_cons_self
    have hrs' : ∀ x ∈ rs, RadiusSound x := fun x hx => hrads x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons, countUnitRadii, nat_add_def, Nat.beq_eq, Nat.cast_add]
    rw [ih hrs']
    by_cases heq : r.r2Num = r.r2Den
    · have hdenR : (r.r2Den : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega)))
      have hrad1 : radReal r = 1 := by
        unfold radReal
        rw [heq, div_self hdenR, Real.sqrt_one]
      simp only [heq, ↓reduceIte, hrad1, Nat.cast_one, one_mul]
      ring
    · simp only [heq, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]

theorem checkAggregationAtRadii_sum {unitNum : Nat} {acc : NatTrie (Nat × Nat)}
    {cuts : List RawCut} (hacc : acc = buildAccTrie cuts .empty)
    (t : ℝ) :
    ∀ (idx : Nat) (rs : List RadiusEntry),
      idx + rs.length + 1 ≤ 2 ^ TRIE_DEPTH →
      checkAggregationAtRadii unitNum acc idx rs = true →
      ((List.range rs.length).map fun k =>
        cutsWeightAt (idx + k + 1) cuts *
          Real.sinc ((match rs[k]? with | some r => radReal r | none => 0) * t)).sum =
      (rs.map fun r =>
        ((if r.r2Num = r.r2Den then (unitNum : ℝ) else 0) - (sSigned r.dPos r.dMag).toReal) *
          Real.sinc (radReal r * t)).sum := by
  intro idx rs
  induction rs generalizing idx with
  | nil => simp
  | cons r rest ih =>
    intro hlen hagg
    simp only [List.length_cons] at hlen
    unfold checkAggregationAtRadii at hagg
    simp only [Bool.and_eq_true, nat_add_def, Nat.beq_eq] at hagg
    rcases hagg with ⟨hokEq, hrestAgg⟩
    have ht1 : idx + 1 < 2 ^ TRIE_DEPTH := by omega
    have hpair : pairDiffReal (getAccAt acc (idx + 1)) = cutsWeightAt (idx + 1) cuts := by
      rw [hacc, getAccAt_buildAccTrie cuts .empty ht1]
      simp [getAccAt, trieGet_empty, pairDiffReal]
    have hval : cutsWeightAt (idx + 1) cuts =
        (if r.r2Num = r.r2Den then (unitNum : ℝ) else 0) - (sSigned r.dPos r.dMag).toReal := by
      rw [← hpair]
      unfold pairDiffReal
      cases hd : r.dPos
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq, sSigned_toReal] at hokEq ⊢
        have hR : ((if r.r2Num = r.r2Den then unitNum else 0 : Nat) : ℝ) +
            ((getAccAt acc (idx + 1)).2 : ℝ) + (r.dMag : ℝ) =
            ((getAccAt acc (idx + 1)).1 : ℝ) := by exact_mod_cast hokEq
        by_cases hu : r.r2Num = r.r2Den <;> simp only [hu, ↓reduceIte, Nat.cast_zero] at hR ⊢ <;> linarith
      · simp only [hd, ↓reduceIte, Nat.beq_eq, sSigned_toReal] at hokEq ⊢
        have hR : ((if r.r2Num = r.r2Den then unitNum else 0 : Nat) : ℝ) +
            ((getAccAt acc (idx + 1)).2 : ℝ) =
            ((getAccAt acc (idx + 1)).1 : ℝ) + (r.dMag : ℝ) := by exact_mod_cast hokEq
        by_cases hu : r.r2Num = r.r2Den <;> simp only [hu, ↓reduceIte, Nat.cast_zero] at hR ⊢ <;> linarith
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, Nat.add_zero, List.getElem?_cons_zero,
      List.map_map]
    have htail :
        ((List.range rest.length).map ((fun k =>
          cutsWeightAt (idx + k + 1) cuts *
            Real.sinc ((match (r :: rest)[k]? with | some x => radReal x | none => 0) * t)) ∘
          Nat.succ)).sum =
        ((List.range rest.length).map (fun k =>
          cutsWeightAt ((idx + 1) + k + 1) cuts *
            Real.sinc ((match rest[k]? with | some x => radReal x | none => 0) * t))).sum := by
      congr 1
      refine List.map_congr_left fun k _ => ?_
      dsimp only [Function.comp_apply, Nat.succ_eq_add_one]
      have hk_add : idx + (k + 1) + 1 = (idx + 1) + k + 1 := by omega
      rw [hk_add, List.getElem?_cons_succ]
    rw [htail, ih (idx + 1) (by omega) hrestAgg, hval]

/-- Exact radial-sum representation of `(W_DEN : ℝ) * dualProfile` from `checkGlobalData = true`. -/
theorem dualProfile_eq_radialSum {hdr : GlobalCertHeader} {cuts : List RawCut}
    {rads : List RadiusEntry} {tiers : List TierSpec}
    (hg : checkGlobalData hdr cuts rads tiers = true) :
    ∃ validCuts : List ValidRealCut,
      ∀ t : ℝ,
        (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
          (hdr.zNum : ℝ) + (hdrCosInt hdr).toReal * Real.cos t +
            (rads.map fun r =>
              (sSigned r.dPos r.dMag).toReal * Real.sinc (radReal r * t)).sum := by
  unfold checkGlobalData at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hokLen, hokZ⟩, hokUnit⟩, hokAgg⟩, hokCuts⟩, hokRads⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hlen1 : rads.length + 1 ≤ 2 ^ TRIE_DEPTH := by
    have := Nat.ble_eq.mp hokLen
    rw [listLenNat_eq, Nat.add_zero, nat_add_def, powNat_eq] at this
    exact this
  have hlen : rads.length ≤ 2 ^ TRIE_DEPTH := by omega
  have hrads := checkAllRadii_sound hokRads
  refine ⟨rawCutsToValidRealCuts hlen hrads cuts hokCuts, fun t => ?_⟩
  have hW : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
  unfold dualProfile hdrB hdrA hdrCos
  have hmul :
      (W_DEN : ℝ) * ((hdr.bBoundNum : ℝ) / (W_DEN : ℝ) +
        (hdr.unitNum : ℝ) / (W_DEN : ℝ) * Real.sinc t +
        (hdrCosInt hdr).toReal / (W_DEN : ℝ) * Real.cos t -
        ((rawCutsToValidRealCuts hlen hrads cuts hokCuts).map
          fun C => C.weight * C.response t).sum) =
      (hdr.bBoundNum : ℝ) + (hdr.unitNum : ℝ) * Real.sinc t +
        (hdrCosInt hdr).toReal * Real.cos t -
        (W_DEN : ℝ) * ((rawCutsToValidRealCuts hlen hrads cuts hokCuts).map
          fun C => C.weight * C.response t).sum := by
    field_simp [hW]
  rw [hmul, cuts_response_eq_partition hlen hrads cuts hokCuts t]
  have ht0 : 0 < 2 ^ TRIE_DEPTH := by unfold TRIE_DEPTH; decide
  have hZ_eq : (hdr.bBoundNum : ℝ) - cutsWeightAt 0 cuts = (hdr.zNum : ℝ) := by
    let acc0 := getAccAt (buildAccTrie cuts .empty) 0
    have hp0 : pairDiffReal acc0 = cutsWeightAt 0 cuts := by
      dsimp only [acc0]
      rw [getAccAt_buildAccTrie cuts .empty ht0]
      simp [getAccAt, trieGet_empty, pairDiffReal]
    have hZR : (hdr.bBoundNum : ℝ) + (acc0.2 : ℝ) = (hdr.zNum : ℝ) + (acc0.1 : ℝ) := by
      have hZnat : hdr.bBoundNum + acc0.2 = hdr.zNum + acc0.1 := by
        have := Nat.beq_eq.mp hokZ
        simpa [acc0] using this
      exact_mod_cast hZnat
    rw [← hp0]
    unfold pairDiffReal
    linarith
  have hagg_sum := checkAggregationAtRadii_sum (acc := buildAccTrie cuts .empty) rfl t 0 rads
    (by omega) hokAgg
  simp only [Nat.zero_add] at hagg_sum
  rw [hagg_sum]
  have hunit1 : countUnitRadii rads = 1 := Nat.beq_eq.mp hokUnit
  have hsub_map :
      (rads.map fun r =>
        ((if r.r2Num = r.r2Den then (hdr.unitNum : ℝ) else 0) - (sSigned r.dPos r.dMag).toReal) *
          Real.sinc (radReal r * t)).sum =
      (rads.map fun r =>
        (if r.r2Num = r.r2Den then (hdr.unitNum : ℝ) else 0) * Real.sinc (radReal r * t)).sum -
      (rads.map fun r =>
        (sSigned r.dPos r.dMag).toReal * Real.sinc (radReal r * t)).sum := by
    rw [list_sum_map_sub]
    congr 1
    refine List.map_congr_left fun r _ => by ring
  rw [hsub_map, countUnitRadii_sum_sinc hrads hdr.unitNum t, hunit1, Nat.cast_one, one_mul]
  linarith

/-! ### Global Origin (`t = 0`), Near-Origin (`(0, 1/4]`), and Asymptotic Tail (`[10432, ∞)`) Bounds -/

theorem sumZeroRadii_eq (rs : List RadiusEntry) :
    (rs.map fun r => (sSigned r.dPos r.dMag).toReal).sum =
      (sumZeroRadiiPos rs : ℝ) - (sumZeroRadiiNeg rs : ℝ) := by
  induction rs with
  | nil => simp [sumZeroRadiiPos, sumZeroRadiiNeg]
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, sumZeroRadiiPos, sumZeroRadiiNeg,
      nat_add_def, Nat.cast_add]
    rw [ih, sSigned_toReal]
    cases r.dPos <;> simp <;> ring

theorem abs_sinc_sub_one_le_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.sinc x - 1| ≤ x := by
  have hpi2 : |x| < Real.pi / 2 := by
    rw [abs_of_nonneg hx0]
    have := Real.pi_gt_three
    linarith
  have hcos_le : Real.cos x ≤ Real.sinc x := Real.cos_le_sinc hpi2
  have hsinc_le : Real.sinc x ≤ 1 := Real.sinc_le_one x
  have h1_sub_cos : 1 - Real.cos x ≤ x := by
    have hlip := Real.abs_cos_sub_cos_le x 0
    rw [Real.cos_zero, sub_zero, abs_of_nonneg hx0] at hlip
    exact (le_abs_self _).trans (by simpa [abs_sub_comm] using hlip)
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem sumOriginLipschitz_bound {rads : List RadiusEntry} (hrads : ∀ r ∈ rads, RadiusSound r)
    {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    |(rads.map fun r => (sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)).sum| ≤
      ((sumOriginLipschitz rads : ℝ) / (B_HI : ℝ)) * t := by
  have hBHI : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  induction rads with
  | nil => simp [sumOriginLipschitz]
  | cons r rs ih =>
    have hRS := hrads r List.mem_cons_self
    have hrs' : ∀ x ∈ rs, RadiusSound x := fun x hx => hrads x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons, sumOriginLipschitz, nat_add_def, nat_mul_def,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hrt0 : 0 ≤ radReal r * t := mul_nonneg hRS.rad_pos.le ht0.le
    have hrt1 : radReal r * t ≤ 1 := by nlinarith [hRS.rad_le_two]
    have hsinc_lip := abs_sinc_sub_one_le_of_nonneg hrt0 hrt1
    have hrad_ub : radReal r ≤ ((r.rHi : ℝ) + 1) / (B_HI : ℝ) := by
      rw [le_div_iff₀ hBHI]; linarith [hRS.le_rHi1]
    have hterm :
        |(sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)| ≤
          ((r.dMag : ℝ) * ((r.rHi : ℝ) + 1) / (B_HI : ℝ)) * t := by
      rw [abs_mul, abs_sInt_toReal]
      simp only [sSigned]
      calc (r.dMag : ℝ) * |Real.sinc (radReal r * t) - 1|
        _ ≤ (r.dMag : ℝ) * (radReal r * t) :=
            mul_le_mul_of_nonneg_left hsinc_lip (Nat.cast_nonneg _)
        _ = (r.dMag : ℝ) * radReal r * t := by ring
        _ ≤ (r.dMag : ℝ) * (((r.rHi : ℝ) + 1) / (B_HI : ℝ)) * t := by
            have : (r.dMag : ℝ) * radReal r ≤ (r.dMag : ℝ) * (((r.rHi : ℝ) + 1) / (B_HI : ℝ)) :=
              mul_le_mul_of_nonneg_left hrad_ub (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right this ht0.le
        _ = ((r.dMag : ℝ) * ((r.rHi : ℝ) + 1) / (B_HI : ℝ)) * t := by ring
    calc |(sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1) +
            (rs.map fun x => (sSigned x.dPos x.dMag).toReal * (Real.sinc (radReal x * t) - 1)).sum|
      _ ≤ |(sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)| +
            |(rs.map fun x => (sSigned x.dPos x.dMag).toReal * (Real.sinc (radReal x * t) - 1)).sum| :=
          abs_add_le _ _
      _ ≤ ((r.dMag : ℝ) * ((r.rHi : ℝ) + 1) / (B_HI : ℝ)) * t +
            ((sumOriginLipschitz rs : ℝ) / (B_HI : ℝ)) * t := add_le_add hterm (ih hrs')
      _ = (((r.dMag : ℝ) * ((r.rHi : ℝ) + 1) + (sumOriginLipschitz rs : ℝ)) / (B_HI : ℝ)) * t := by
          ring

theorem tail_radii_abs_sum_le {rads : List RadiusEntry} (hrads : ∀ r ∈ rads, RadiusSound r)
    {t : ℝ} (ht : 0 < t) :
    |(rads.map fun r =>
      (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) * t *
        Real.sinc (radReal r * t)).sum| ≤
    (sumWe0Drop rads : ℝ) := by
  induction rads with
  | nil => simp [sumWe0Drop]
  | cons r rs ih =>
    have hRS := hrads r List.mem_cons_self
    have hrs' : ∀ x ∈ rs, RadiusSound x := fun x hx => hrads x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons, sumWe0Drop, nat_add_def, Nat.cast_add, Nat.cast_ofNat]
    have hrt_pos : 0 < radReal r * t := mul_pos hRS.rad_pos ht
    have hsinc_inv := abs_sinc_le_inv_abs hrt_pos.ne'
    rw [abs_of_pos hrt_pos] at hsinc_inv
    have hwe0 := (hRS.even_bounds 0 (by decide)).2
    simp only [Nat.mul_zero, pow_zero, mul_one, evenWeightEntry] at hwe0
    have hterm :
        |(B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) * t *
          Real.sinc (radReal r * t)| ≤ (r.we0 : ℝ) + 2 := by
      have hW : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
      have hBW : (0 : ℝ) < (B_W : ℝ) := by unfold B_W; positivity
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hBW, abs_div, abs_sInt_toReal,
        abs_of_pos hW, abs_of_pos ht]
      simp only [sSigned]
      calc (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * t * |Real.sinc (radReal r * t)|
        _ ≤ (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * t * (radReal r * t)⁻¹ := by
            refine mul_le_mul_of_nonneg_left hsinc_inv ?_; positivity
        _ = (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) / radReal r := by
            field_simp [hRS.rad_pos.ne', ht.ne']
        _ ≤ (r.we0 : ℝ) + 2 := hwe0
    calc |(B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) * t *
            Real.sinc (radReal r * t) +
          (rs.map fun x => (B_W : ℝ) * ((sSigned x.dPos x.dMag).toReal / (W_DEN : ℝ)) * t *
            Real.sinc (radReal x * t)).sum|
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((r.we0 : ℝ) + 2) + (sumWe0Drop rs : ℝ) := add_le_add hterm (ih hrs')
      _ = (r.we0 : ℝ) + 2 + (sumWe0Drop rs : ℝ) := by ring

/-- Master global consequences of `checkGlobalData hdr cuts rads tiers = true`:
`1 ≤ H(0)`, `0 ≤ H(t)` on `(0, 1/4]`, `0 ≤ H(t)` on `[10432, ∞)`, and exact scaled formula
`B_W * t * H(t)` on `(0, ∞)`. -/
theorem checkGlobalData_master {hdr : GlobalCertHeader} {cuts : List RawCut}
    {rads : List RadiusEntry} {tiers : List TierSpec}
    (hg : checkGlobalData hdr cuts rads tiers = true) :
    ∃ validCuts : List ValidRealCut,
      (∀ r ∈ rads, RadiusSound r) ∧
      (∀ ts ∈ tiers, checkTierSpec rads.length rads ts = true) ∧
      ((hdr.bScaled : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ∧
        (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ≤ (hdr.bScaled : ℝ) + 1) ∧
      1 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0 ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
        0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t) ∧
      (∀ t : ℝ, (T_TAIL : ℝ) ≤ t →
        0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t) ∧
      (∀ t : ℝ, 0 < t →
        (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
          ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * t +
          ((B_W : ℝ) * hdrCos hdr) * t * Real.cos t +
          (rads.map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * t)).sum) := by
  obtain ⟨validCuts, hprof⟩ := dualProfile_eq_radialSum hg
  unfold checkGlobalData at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hokRads⟩, hokTiers⟩, hokH0⟩, hokOrigin⟩, hokBS⟩, hokTail⟩
  have hrads := checkAllRadii_sound hokRads
  have htiers : ∀ ts ∈ tiers, checkTierSpec rads.length rads ts = true := by
    rw [listLenNat_eq, Nat.add_zero] at hokTiers
    exact checkAllTiers_mem hokTiers
  have hW : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
  have hBW : (0 : ℝ) < (B_W : ℝ) := by unfold B_W; positivity
  have hBHI : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  -- bScaled enclosure
  rcases hokBS with ⟨hbs1, hbs2⟩
  have hbs1R : (hdr.bScaled : ℝ) * (W_DEN : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) := by
    exact_mod_cast (Nat.ble_eq.mp hbs1)
  have hbs2R : (B_W : ℝ) * (hdr.cosAbsNum : ℝ) ≤ ((hdr.bScaled : ℝ) + 1) * (W_DEN : ℝ) := by
    have := Nat.ble_eq.mp hbs2
    simp only [nat_mul_def, nat_add_def] at this
    exact_mod_cast this
  have hbScaled_bounds :
      (hdr.bScaled : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ∧
        (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ≤ (hdr.bScaled : ℝ) + 1 := by
    constructor
    · rw [le_div_iff₀ hW]; exact hbs1R
    · rw [div_le_iff₀ hW]; exact hbs2R
  -- H(0) >= 1
  have h_zero : 1 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0 := by
    have hp0 := hprof 0
    simp only [Real.cos_zero, mul_one, mul_zero, Real.sinc_zero] at hp0
    rw [sumZeroRadii_eq] at hp0
    have hH0_nat := Nat.ble_eq.mp hokH0
    simp only [nat_add_def] at hH0_nat
    have hH0R :
        (W_DEN : ℝ) + (((if hdr.cosIsNeg then hdr.cosAbsNum else 0 : Nat) : ℝ) +
          (sumZeroRadiiNeg rads : ℝ)) ≤
        (hdr.zNum : ℝ) + (((if hdr.cosIsNeg then 0 else hdr.cosAbsNum : Nat) : ℝ) +
          (sumZeroRadiiPos rads : ℝ)) := by
      exact_mod_cast hH0_nat
    have hcos_eval : (hdrCosInt hdr).toReal =
        ((if hdr.cosIsNeg then 0 else hdr.cosAbsNum : Nat) : ℝ) -
        ((if hdr.cosIsNeg then hdr.cosAbsNum else 0 : Nat) : ℝ) := by
      unfold hdrCosInt
      cases hdr.cosIsNeg <;> simp [sSigned_toReal]
    rw [hcos_eval] at hp0
    have hW_le : (W_DEN : ℝ) ≤ (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0 := by
      linarith
    nlinarith
  -- Near-origin (0, 1/4]
  have h_origin : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t := by
    intro t ht0 ht4
    have hpt := hprof t
    have hp0 := hprof 0
    simp only [Real.cos_zero, mul_one, mul_zero, Real.sinc_zero] at hp0
    have hdiff :
        (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t -
        (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0 =
        (hdrCosInt hdr).toReal * (Real.cos t - 1) +
          (rads.map fun r =>
            (sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)).sum := by
      have hmap_sub := list_sum_map_sub
        (fun r : RadiusEntry => (sSigned r.dPos r.dMag).toReal * Real.sinc (radReal r * t))
        (fun r : RadiusEntry => (sSigned r.dPos r.dMag).toReal)
        rads
      have hmap_eq :
          (rads.map fun x =>
            (sSigned x.dPos x.dMag).toReal * Real.sinc (radReal x * t) -
            (sSigned x.dPos x.dMag).toReal).sum =
          (rads.map fun r =>
            (sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)).sum := by
        congr 1
        refine List.map_congr_left fun r _ => by ring
      linarith
    have hcos_lip : |(hdrCosInt hdr).toReal * (Real.cos t - 1)| ≤ (hdr.cosAbsNum : ℝ) * t := by
      rw [abs_mul, hdrCosInt, abs_sInt_toReal]
      have hc0 := Real.abs_cos_sub_cos_le t 0
      rw [Real.cos_zero, sub_zero, abs_of_pos ht0] at hc0
      have hmag : ((sSigned (!hdr.cosIsNeg) hdr.cosAbsNum).mag : ℝ) = (hdr.cosAbsNum : ℝ) := rfl
      rw [hmag]
      exact mul_le_mul_of_nonneg_left hc0 (Nat.cast_nonneg _)
    have hrad_lip := sumOriginLipschitz_bound hrads ht0 ht4
    have horigR : (hdr.cosAbsNum : ℝ) * (B_HI : ℝ) + (sumOriginLipschitz rads : ℝ) ≤
        4 * (W_DEN : ℝ) * (B_HI : ℝ) := by
      have := Nat.ble_eq.mp hokOrigin
      simp only [nat_add_def, nat_mul_def] at this
      exact_mod_cast this
    have hlip_tot : (hdr.cosAbsNum : ℝ) + (sumOriginLipschitz rads : ℝ) / (B_HI : ℝ) ≤
        4 * (W_DEN : ℝ) := by
      have hprod_eq : ((hdr.cosAbsNum : ℝ) + (sumOriginLipschitz rads : ℝ) / (B_HI : ℝ)) * (B_HI : ℝ) =
          (hdr.cosAbsNum : ℝ) * (B_HI : ℝ) + (sumOriginLipschitz rads : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hBHI.ne']
      nlinarith
    have habs_diff :
        |(W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t -
          (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0| ≤
        4 * (W_DEN : ℝ) * t := by
      rw [hdiff]
      calc |(hdrCosInt hdr).toReal * (Real.cos t - 1) +
              (rads.map fun r =>
                (sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)).sum|
        _ ≤ |(hdrCosInt hdr).toReal * (Real.cos t - 1)| +
              |(rads.map fun r =>
                (sSigned r.dPos r.dMag).toReal * (Real.sinc (radReal r * t) - 1)).sum| :=
            abs_add_le _ _
        _ ≤ (hdr.cosAbsNum : ℝ) * t + ((sumOriginLipschitz rads : ℝ) / (B_HI : ℝ)) * t :=
            add_le_add hcos_lip hrad_lip
        _ = ((hdr.cosAbsNum : ℝ) + (sumOriginLipschitz rads : ℝ) / (B_HI : ℝ)) * t := by ring
        _ ≤ (4 * (W_DEN : ℝ)) * t := mul_le_mul_of_nonneg_right hlip_tot ht0.le
        _ = 4 * (W_DEN : ℝ) * t := by ring
    have hlow := (abs_le.mp habs_diff).1
    have hW1 : (W_DEN : ℝ) ≤ (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0 := by
      nlinarith
    have hWt_nn : 0 ≤ (W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t := by
      nlinarith
    nlinarith
  -- Tail [10432, inf)
  rcases hokTail with ⟨⟨htail1, htail2⟩, htail3⟩
  have h_tail : ∀ t : ℝ, (T_TAIL : ℝ) ≤ t →
      0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t := by
    intro t ht_tail
    have ht_pos : 0 < t := by
      have : (0 : ℝ) < (T_TAIL : ℝ) := by unfold T_TAIL; positivity
      linarith
    have hpt := hprof t
    have hscaled :
        (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) / (W_DEN : ℝ)) * ((hdr.zNum : ℝ) + (hdrCosInt hdr).toReal * Real.cos t) * t +
          (rads.map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) * t *
              Real.sinc (radReal r * t)).sum := by
      have h1 : (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
          ((B_W : ℝ) * t / (W_DEN : ℝ)) *
            ((W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t) := by
        field_simp [hW.ne']
      rw [h1, hpt, mul_add]
      have hmap_mul :
          ((B_W : ℝ) * t / (W_DEN : ℝ)) *
            (rads.map fun r => (sSigned r.dPos r.dMag).toReal * Real.sinc (radReal r * t)).sum =
          (rads.map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) * t *
              Real.sinc (radReal r * t)).sum := by
        rw [list_mul_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun r _ => ?_
        dsimp only [Function.comp_apply]
        ring
      rw [hmap_mul]
      ring
    have hcos_lb : (hdr.zNum : ℝ) - (hdr.cosAbsNum : ℝ) ≤
        (hdr.zNum : ℝ) + (hdrCosInt hdr).toReal * Real.cos t := by
      have habs_c : |(hdrCosInt hdr).toReal * Real.cos t| ≤ (hdr.cosAbsNum : ℝ) := by
        rw [abs_mul, hdrCosInt, abs_sInt_toReal]
        have hmag : ((sSigned (!hdr.cosIsNeg) hdr.cosAbsNum).mag : ℝ) = (hdr.cosAbsNum : ℝ) := rfl
        rw [hmag]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one t)
      linarith [(abs_le.mp habs_c).1]
    have hcz_le : hdr.cosAbsNum ≤ hdr.zNum := Nat.ble_eq.mp htail1
    have hzmbR : (hdr.zMinusBAbsScaled : ℝ) ≤
        ((B_W : ℝ) / (W_DEN : ℝ)) * ((hdr.zNum : ℝ) - (hdr.cosAbsNum : ℝ)) := by
      have h2R : (hdr.zMinusBAbsScaled : ℝ) * (W_DEN : ℝ) ≤
          (B_W : ℝ) * ((hdr.zNum - hdr.cosAbsNum : Nat) : ℝ) := by
        have := Nat.ble_eq.mp htail2
        simp only [nat_mul_def, nat_sub_def] at this
        exact_mod_cast this
      rw [Nat.cast_sub hcz_le] at h2R
      rw [div_mul_eq_mul_div, le_div_iff₀ hW]
      exact h2R
    have hdrop_le : (sumWe0Drop rads : ℝ) ≤ (hdr.zMinusBAbsScaled : ℝ) * (T_TAIL : ℝ) := by
      have := Nat.ble_eq.mp htail3
      simp only [nat_mul_def] at this
      exact_mod_cast this
    have hrad_abs := tail_radii_abs_sum_le hrads ht_pos
    have hrad_lb := (abs_le.mp hrad_abs).1
    have hmain_lb : 0 ≤ (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t := by
      rw [hscaled]
      have hlin1 : (hdr.zMinusBAbsScaled : ℝ) * (T_TAIL : ℝ) ≤ (hdr.zMinusBAbsScaled : ℝ) * t :=
        mul_le_mul_of_nonneg_left ht_tail (Nat.cast_nonneg _)
      have hlin2 : (hdr.zMinusBAbsScaled : ℝ) * t ≤
          ((B_W : ℝ) / (W_DEN : ℝ)) * ((hdr.zNum : ℝ) - (hdr.cosAbsNum : ℝ)) * t :=
        mul_le_mul_of_nonneg_right hzmbR ht_pos.le
      have hlin3 : ((B_W : ℝ) / (W_DEN : ℝ)) * ((hdr.zNum : ℝ) - (hdr.cosAbsNum : ℝ)) * t ≤
          ((B_W : ℝ) / (W_DEN : ℝ)) * ((hdr.zNum : ℝ) + (hdrCosInt hdr).toReal * Real.cos t) * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
        exact mul_le_mul_of_nonneg_left hcos_lb (by positivity)
      linarith
    have hBWt : 0 < (B_W : ℝ) * t := mul_pos hBW ht_pos
    exact nonneg_of_mul_nonneg_right hmain_lb hBWt
  -- Exact scaled formula for t > 0
  have h_scaled_eq : ∀ t : ℝ, 0 < t →
      (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * t +
        ((B_W : ℝ) * hdrCos hdr) * t * Real.cos t +
        (rads.map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * t)).sum := by
    intro t ht
    have hpt := hprof t
    have h1 : (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) * t / (W_DEN : ℝ)) *
          ((W_DEN : ℝ) * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t) := by
      field_simp [hW.ne']
    rw [h1, hpt]
    have hmap_sin :
        ((B_W : ℝ) * t / (W_DEN : ℝ)) *
          (rads.map fun r => (sSigned r.dPos r.dMag).toReal * Real.sinc (radReal r * t)).sum =
        (rads.map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * t)).sum := by
      rw [list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun r hr => ?_
      have hRS := hrads r hr
      have hrt_ne : radReal r * t ≠ 0 := (mul_pos hRS.rad_pos ht).ne'
      dsimp only [Function.comp_apply]
      rw [Real.sinc_of_ne_zero hrt_ne]
      field_simp [hW.ne', hRS.rad_pos.ne', ht.ne']
    unfold hdrCos
    rw [mul_add, mul_add, hmap_sin]
    congr 1
    ring
  exact ⟨validCuts, hrads, htiers, hbScaled_bounds, h_zero, h_origin, h_tail, h_scaled_eq⟩

end

end TruthMines.UnitDistanceDensity3D
