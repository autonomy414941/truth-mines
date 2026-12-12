import TruthMines.UnitDistanceDensity2D.GraphSoundness

/-!
# Soundness of 80-Bit SWAR Subset-Zeta, Top-20 Independent-Set Completeness, and `x31Cert`

Completes the graph-side verification of `X₃₁`:
1. Lane-wise `slot80` characterization of `repSlots80`, `GUARD_ALL80`, `SWAR80_0..10`,
   `BOT_INDEP_SIGN80`, and `mkSignMask80`.
2. Exact 11-stage Boolean Subset-Zeta transform soundness (`swarZeta80_11`) across 2,048
   80-bit unsigned lanes with zero inter-lane carry and borrow-free guarded subtraction.
3. Sub-row unpacking (`unpackRow80Loop`), top-20 submask completeness (`popcount20` and
   `checkSubPackValid`), and row-range certificate soundness across all `2,269` top-20 rows.
4. Top-20 independent-set DFS completeness (`checkTop20SortedDFS`), independent-set polynomial
   nonnegativity on `X₃₁`, construction of `x31Cert : AmbrusBooleanCert` (`bound = 3044 / 12500`),
   and `1 ≤ x31Cert.profile t` for all `t ≥ 0`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private lemma ite_true {α : Sort*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  simp [h]

private lemma ite_false {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  simp [h]

private lemma bnot_false_iff (b : Bool) : (Bool.not b = false) ↔ (b = true) := by
  cases b <;> simp

private lemma ite_false_eq_true {c rest : Bool}
    (h : (if c then false else rest) = true) : c = false ∧ rest = true := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

private lemma and_left_true {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

private lemma and_right_true {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true a b).mp h).2

private lemma testBit_div_pow2 (x k d : Nat) :
    Nat.testBit (x / 2 ^ k) d = Nat.testBit x (k + d) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-! ### 1. `slot80` Characterization of `repSlots80`, `GUARD_ALL80`, and `SWAR80_0..10` -/

lemma slot80_of_lt_pow80 {w : Nat} (hw : w < 2 ^ 80) (off : Nat) :
    slot80 w off = if off = 0 then w else 0 := by
  have hsh0 : Nat.shiftLeft w (80 * 0) = w := rfl
  have h := slot80_shl_single hw 0 off
  rwa [hsh0] at h

lemma land_mask80_of_lt {x : Nat} (hx : x < 2 ^ 80) : x &&& MASK80 = x := by
  have hm : MASK80 = 2 ^ 80 - 1 := by norm_num [MASK80]
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

lemma slot80_repSlots80 :
    ∀ (m span w : Nat),
      0 < span →
      (∀ j, span ≤ j → slot80 w j = 0) →
      ∀ j, slot80 (repSlots80 m span w) j =
        if j < 2 ^ m * span then slot80 w (j % span) else 0 := by
  intro m
  induction m with
  | zero =>
    intro span w _ hw_hi j
    simp only [repSlots80, pow_zero, one_mul]
    by_cases hj : j < span
    · simp only [hj, ↓reduceIte, Nat.mod_eq_of_lt hj]
    · simp only [hj, ↓reduceIte]
      exact hw_hi j (by omega)
  | succ m ih =>
    intro span w hsp hw_hi j
    let w' := Nat.lor w (Nat.shiftLeft w (80 * span))
    have hstep : repSlots80 (m + 1) span w = repSlots80 m (2 * span) w' := rfl
    have hw'_val : ∀ i, slot80 w' i =
        if i < 2 * span then slot80 w (i % span) else 0 := by
      intro i
      dsimp only [w']
      rw [slot80_lor, nat_lor_eq, slot80_shl]
      by_cases hi1 : i < span
      · have hi2 : i < 2 * span := by omega
        simp only [hi1, hi2, ↓reduceIte, Nat.or_zero, Nat.mod_eq_of_lt hi1]
      · by_cases hi2 : i < 2 * span
        · have hge : span ≤ i := by omega
          have hsub : i - span < span := by omega
          have hmod : i % span = i - span := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
          simp only [hi1, hi2, ↓reduceIte, hw_hi i hge, Nat.zero_or, hmod]
        · have hge1 : span ≤ i := by omega
          have hge2 : span ≤ i - span := by omega
          simp only [hi1, hi2, ↓reduceIte, hw_hi i hge1, hw_hi (i - span) hge2, Nat.zero_or]
    have hw'_hi : ∀ i, 2 * span ≤ i → slot80 w' i = 0 := by
      intro i hi
      rw [hw'_val i]
      have hnot : ¬ (i < 2 * span) := by omega
      simp only [hnot, ↓reduceIte]
    rw [hstep, ih (2 * span) w' (by omega) hw'_hi j]
    have hpow : 2 ^ m * (2 * span) = 2 ^ (m + 1) * span := by ring
    rw [hpow]
    by_cases hj : j < 2 ^ (m + 1) * span
    · have hmod_lt : j % (2 * span) < 2 * span := Nat.mod_lt j (by omega)
      have hdvd : span ∣ 2 * span := ⟨2, by ring⟩
      simp only [hj, ↓reduceIte, hw'_val (j % (2 * span)), hmod_lt,
        Nat.mod_mod_of_dvd j hdvd]
    · simp only [hj, ↓reduceIte]

lemma slot80_GUARD_ALL80 (off : Nat) :
    slot80 GUARD_ALL80 off = if off < 2048 then 2 ^ 79 else 0 := by
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true, Nat.beq_eq] at hm
  have hguard_eq : GUARD_ALL80 = buildGuard80 := hm.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  rw [hguard_eq]
  unfold buildGuard80
  have hsh : Nat.shiftLeft 1 79 = 2 ^ 79 := by
    rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hlt80 : (2 : Nat) ^ 79 < 2 ^ 80 := by norm_num
  rw [hsh, slot80_repSlots80 11 1 (2 ^ 79) (by omega)
    (fun j hj => by rw [slot80_of_lt_pow80 hlt80 j, ite_false (by omega : j ≠ 0)])]
  have h2048 : 2 ^ 11 * 1 = 2048 := by norm_num
  rw [h2048, Nat.mod_one, slot80_of_lt_pow80 hlt80 0]
  simp only [↓reduceIte]

def swarWord (k : Nat) : Nat :=
  if k = 0 then SWAR80_0
  else if k = 1 then SWAR80_1
  else if k = 2 then SWAR80_2
  else if k = 3 then SWAR80_3
  else if k = 4 then SWAR80_4
  else if k = 5 then SWAR80_5
  else if k = 6 then SWAR80_6
  else if k = 7 then SWAR80_7
  else if k = 8 then SWAR80_8
  else if k = 9 then SWAR80_9
  else SWAR80_10

lemma swarWord_eq_buildSwar80 {k : Nat} (hk : k < 11) :
    swarWord k = buildSwar80 k := by
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true, Nat.beq_eq] at hm
  have hbase := hm.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  interval_cases k
  · dsimp only [swarWord]; exact hbase.1.1.1.1.1.1.1.1.1.1
  · dsimp only [swarWord]; exact hbase.1.1.1.1.1.1.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.1.1.1.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.1.1.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.1.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.1.2
  · dsimp only [swarWord]; exact hbase.1.1.2
  · dsimp only [swarWord]; exact hbase.1.2
  · dsimp only [swarWord]; exact hbase.2

private lemma testBit_zero_eq_mod2 (q : Nat) :
    Nat.testBit q 0 = decide (q % 2 = 1) := by
  have h := Nat.testBit_mod_two_pow q 1 0
  simp only [Nat.lt_one_iff, decide_true, Bool.true_and, pow_one] at h
  rw [← h]
  have hm : q % 2 < 2 := Nat.mod_lt q (by omega)
  rcases hm_eq : q % 2 with _ | n1
  · rfl
  · rcases n1 with _ | n2
    · rfl
    · omega

private lemma testBit_eq_div_mod2 (x k : Nat) :
    Nat.testBit x k = decide ((x / 2 ^ k) % 2 = 1) := by
  have hd := testBit_div_pow2 x k 0
  rw [Nat.add_zero] at hd
  rw [← hd, testBit_zero_eq_mod2]

private lemma mod_lt_pow_iff_testBit_false (off k : Nat) :
    (off % 2 ^ (k + 1) < 2 ^ k) ↔ (Nat.testBit off k = false) := by
  have htb : Nat.testBit (off % 2 ^ (k + 1)) k = Nat.testBit off k := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self k), Bool.true_and]
  constructor
  · intro hlt
    rw [← htb]
    exact Nat.testBit_lt_two_pow hlt
  · intro hfalse
    by_contra hge
    let r := off % 2 ^ (k + 1)
    have hlt2 : r < 2 * 2 ^ k := by
      dsimp only [r]
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [← hp]
      exact Nat.mod_lt off (by positivity)
    have hr_decomp : r = (r - 2 ^ k) + 2 ^ k * 1 := by omega
    have hsub_lt : r - 2 ^ k < 2 ^ k := by omega
    have hdiv1 : r / 2 ^ k = 1 := by
      rw [hr_decomp, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
        Nat.div_eq_of_lt hsub_lt, Nat.zero_add]
    have h1 : Nat.testBit r k = true := by
      rw [testBit_eq_div_mod2, hdiv1]; rfl
    dsimp only [r] at h1
    rw [htb, hfalse] at h1
    exact Bool.noConfusion h1

lemma slot80_swarWord {k : Nat} (hk : k < 11) (off : Nat) :
    slot80 (swarWord k) off =
      if off < 2048 ∧ Nat.testBit off k = false then MASK80 else 0 := by
  rw [swarWord_eq_buildSwar80 hk]
  unfold buildSwar80
  rw [strictNat_eq]
  have hm80 : MASK80 < 2 ^ 80 := by norm_num [MASK80]
  have hblk : ∀ j, slot80 (repSlots80 k 1 MASK80) j = if j < 2 ^ k then MASK80 else 0 := by
    intro j
    rw [slot80_repSlots80 k 1 MASK80 (by omega)
      (fun i hi => by rw [slot80_of_lt_pow80 hm80 i, ite_false (by omega : i ≠ 0)])]
    simp only [mul_one, Nat.mod_one, slot80_of_lt_pow80 hm80 0, ↓reduceIte]
  have hsh : Nat.shiftLeft 1 (Nat.add k 1) = 2 ^ (k + 1) := by
    rw [nat_shl_eq, nat_add_eq, Nat.shiftLeft_eq, one_mul]
  have hblk_hi : ∀ j, 2 ^ (k + 1) ≤ j → slot80 (repSlots80 k 1 MASK80) j = 0 := by
    intro j hj
    rw [hblk j]
    have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
    have hnot : ¬ (j < 2 ^ k) := by omega
    simp only [hnot, ↓reduceIte]
  rw [hsh, nat_sub_eq, slot80_repSlots80 (10 - k) (2 ^ (k + 1)) _ (by positivity) hblk_hi off]
  have htot : 2 ^ (10 - k) * 2 ^ (k + 1) = 2048 := by
    rw [← pow_add]
    have hk11 : 10 - k + (k + 1) = 11 := by omega
    rw [hk11]; norm_num
  rw [htot]
  by_cases hoff : off < 2048
  · rw [ite_true hoff, hblk (off % 2 ^ (k + 1))]
    cases htb : Nat.testBit off k with
    | false =>
      have hmod := (mod_lt_pow_iff_testBit_false off k).mpr htb
      rw [ite_true hmod, ite_true ⟨hoff, rfl⟩]
    | true =>
      have hmod : ¬ (off % 2 ^ (k + 1) < 2 ^ k) := by
        intro h
        have hf := (mod_lt_pow_iff_testBit_false off k).mp h
        rw [htb] at hf
        exact Bool.noConfusion hf
      rw [ite_false hmod, ite_false (fun h => Bool.noConfusion h.2)]
  · rw [ite_false hoff, ite_false (fun h => hoff h.1)]

lemma slot80_land_swarWord {k : Nat} (hk : k < 11) (w off : Nat) :
    slot80 (Nat.land w (swarWord k)) off =
      if off < 2048 ∧ Nat.testBit off k = false then slot80 w off else 0 := by
  rw [slot80_land, nat_land_eq, slot80_swarWord hk off]
  by_cases hc : off < 2048 ∧ Nat.testBit off k = false
  · rw [ite_true hc, ite_true hc]
    exact land_mask80_of_lt (slot80_lt w off)
  · rw [ite_false hc, ite_false hc, Nat.and_zero]

/-! ### 2. 11-Stage SWAR Subset-Zeta Transform Soundness & Guarded Subtraction -/

def zetaStage (k : Nat) (f : Nat → Nat) (bm : Nat) : Nat :=
  f bm + if Nat.testBit bm k then f (bm - 2 ^ k) else 0

def zetaIter : Nat → (Nat → Nat) → Nat → Nat
  | 0, f, bm => f bm
  | k + 1, f, bm => zetaStage k (zetaIter k f) bm

def swarStep (k w : Nat) : Nat :=
  Nat.add w (Nat.shiftLeft (Nat.land w (swarWord k)) (80 * 2 ^ k))

private lemma pow_le_of_testBit_true {x k : Nat} (h : Nat.testBit x k = true) :
    2 ^ k ≤ x := by
  by_contra hlt
  have hf := Nat.testBit_lt_two_pow (by omega : x < 2 ^ k)
  rw [h] at hf
  exact Bool.noConfusion hf

private lemma sub_pow_div_eq {x k : Nat} (hle : 2 ^ k ≤ x) :
    (x - 2 ^ k) / 2 ^ k = x / 2 ^ k - 1 := by
  have hpos : 0 < 2 ^ k := by positivity
  have h1 : ((x - 2 ^ k) + 2 ^ k * 1) / 2 ^ k = (x - 2 ^ k) / 2 ^ k + 1 :=
    Nat.add_mul_div_left (x - 2 ^ k) 1 hpos
  have h2 : (x - 2 ^ k) + 2 ^ k * 1 = x := by omega
  rw [h2] at h1
  rw [h1, Nat.add_sub_cancel]

private lemma testBit_sub_pow_self_of_true {x k : Nat} (h : Nat.testBit x k = true) :
    Nat.testBit (x - 2 ^ k) k = false := by
  have hle := pow_le_of_testBit_true h
  rw [testBit_eq_div_mod2] at h ⊢
  rw [decide_eq_true_eq] at h
  rw [sub_pow_div_eq hle, decide_eq_false_iff_not]
  have hqpos : 1 ≤ x / 2 ^ k :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hle)
  omega

private lemma testBit_sub_pow_self_of_false {x k : Nat}
    (hle : 2 ^ k ≤ x) (h : Nat.testBit x k = false) :
    Nat.testBit (x - 2 ^ k) k = true := by
  rw [testBit_eq_div_mod2] at h ⊢
  rw [decide_eq_false_iff_not] at h
  rw [sub_pow_div_eq hle, decide_eq_true_eq]
  have hqpos : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hle)
  have hm2 : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

private lemma testBit_sub_pow_ge_2048 {off k : Nat} (hk : k < 11)
    (hge : 2048 ≤ off) (hlt : off - 2 ^ k < 2048) :
    Nat.testBit (off - 2 ^ k) k = true := by
  have h2048_eq : 2048 = 2 ^ k * (2 * 2 ^ (10 - k)) := by
    have h1 : 2 ^ k * (2 * 2 ^ (10 - k)) = 2 ^ (k + 1 + (10 - k)) := by
      calc 2 ^ k * (2 * 2 ^ (10 - k))
          = 2 ^ k * 2 ^ 1 * 2 ^ (10 - k) := by ring
        _ = 2 ^ (k + 1 + (10 - k)) := by rw [← pow_add, ← pow_add]
    have h2 : k + 1 + (10 - k) = 11 := by omega
    rw [h1, h2]; norm_num
  let r := off - 2048
  have hr_lt : r < 2 ^ k := by omega
  let m := 2 ^ (10 - k)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hsub_eq : off - 2 ^ k = r + 2 ^ k * (2 * (m - 1) + 1) := by
    have h2k : 2048 = 2 ^ k * (2 * m) := h2048_eq
    have hmul : 2 ^ k * (2 * m) = 2 ^ k * (2 * (m - 1) + 1) + 2 ^ k := by
      have hm1 : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
      rw [hm1, Nat.mul_add, Nat.mul_one]
    omega
  rw [testBit_eq_div_mod2, hsub_eq,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
    Nat.div_eq_of_lt hr_lt, Nat.zero_add, decide_eq_true_eq]
  omega

lemma swarStep_sound {k B : Nat} (hk : k < 11) (hB : 2 * B < 2 ^ 80)
    (w : Nat) (f : Nat → Nat)
    (hlo : ∀ off < 2048, slot80 w off = f off ∧ f off ≤ B)
    (hhi : ∀ off, 2048 ≤ off → slot80 w off = 0) :
    (∀ off < 2048, slot80 (swarStep k w) off = zetaStage k f off ∧ zetaStage k f off ≤ 2 * B) ∧
    (∀ off, 2048 ≤ off → slot80 (swarStep k w) off = 0) := by
  have h2k_pos : 0 < 2 ^ k := by positivity
  let sh := Nat.shiftLeft (Nat.land w (swarWord k)) (80 * 2 ^ k)
  have hsh_lo : ∀ off < 2048,
      slot80 sh off = if Nat.testBit off k then f (off - 2 ^ k) else 0 := by
    intro off hoff
    dsimp only [sh]
    rw [slot80_shl, slot80_land_swarWord hk]
    by_cases htb : Nat.testBit off k
    · have hle := pow_le_of_testBit_true htb
      have hnot_lt : ¬ (off < 2 ^ k) := by omega
      have hsub_lt : off - 2 ^ k < 2048 := by omega
      have hsub_tb := testBit_sub_pow_self_of_true htb
      simp only [htb, hnot_lt, hsub_lt, hsub_tb, and_self, ↓reduceIte]
      exact (hlo (off - 2 ^ k) hsub_lt).1
    · simp only [Bool.not_eq_true] at htb
      simp only [htb, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : off < 2 ^ k
      · simp only [hlt, ↓reduceIte]
      · have hsub_tb := testBit_sub_pow_self_of_false (by omega) htb
        simp only [hlt, hsub_tb, Bool.true_eq_false, and_false, ↓reduceIte]
  have hsh_hi : ∀ off, 2048 ≤ off → slot80 sh off = 0 := by
    intro off hoff
    dsimp only [sh]
    rw [slot80_shl, slot80_land_swarWord hk]
    have hpow_lt : 2 ^ k < 2048 :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hk) (by norm_num)
    have hnot_lt : ¬ (off < 2 ^ k) := by omega
    simp only [hnot_lt, ↓reduceIte]
    by_cases hsub2048 : off - 2 ^ k < 2048
    · have htb1 := testBit_sub_pow_ge_2048 hk hoff hsub2048
      simp only [hsub2048, htb1, Bool.true_eq_false, and_false, ↓reduceIte]
    · simp only [hsub2048, false_and, ↓reduceIte]
  have hno_carry : ∀ off, slot80 w off + slot80 sh off < 2 ^ 80 := by
    intro off
    by_cases hoff : off < 2048
    · rw [(hlo off hoff).1, hsh_lo off hoff]
      have h1 := (hlo off hoff).2
      by_cases htb : Nat.testBit off k
      · simp only [htb, ↓reduceIte]
        have h2 := (hlo (off - 2 ^ k) (by omega)).2
        exact lt_of_le_of_lt (by omega : f off + f (off - 2 ^ k) ≤ 2 * B) hB
      · simp only [htb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact lt_of_le_of_lt (by omega : f off ≤ 2 * B) hB
    · rw [hhi off (by omega), hsh_hi off (by omega)]
      positivity
  unfold swarStep
  rw [nat_add_eq]
  refine ⟨fun off hoff => ?_, fun off hoff => ?_⟩
  · rw [slot80_add hno_carry, (hlo off hoff).1, hsh_lo off hoff]
    refine ⟨rfl, ?_⟩
    unfold zetaStage
    have h1 := (hlo off hoff).2
    by_cases htb : Nat.testBit off k
    · simp only [htb, ↓reduceIte]
      have h2 := (hlo (off - 2 ^ k) (by omega)).2
      omega
    · simp only [htb, Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [slot80_add hno_carry, hhi off hoff, hsh_hi off hoff]

private lemma swarStep_of_eq {k B : Nat} (hk : k < 11) (hB : 2 * B < 2 ^ 80)
    {w w1 sw shAmt : Nat} (f : Nat → Nat)
    (hw1 : w1 = Nat.add w (Nat.shiftLeft (Nat.land w sw) shAmt))
    (hsw : sw = swarWord k) (hsh : shAmt = 80 * 2 ^ k)
    (hlo : ∀ off < 2048, slot80 w off = f off ∧ f off ≤ B)
    (hhi : ∀ off, 2048 ≤ off → slot80 w off = 0) :
    (∀ off < 2048, slot80 w1 off = zetaStage k f off ∧ zetaStage k f off ≤ 2 * B) ∧
    (∀ off, 2048 ≤ off → slot80 w1 off = 0) := by
  have heq : w1 = swarStep k w := by
    rw [hw1, hsw, hsh]; rfl
  rw [heq]
  exact swarStep_sound hk hB w f hlo hhi

private def swarZetaGoal (f : Nat → Nat) (W : Nat) : Prop :=
  (∀ off < 2048, slot80 W off = zetaIter 11 f off ∧ zetaIter 11 f off < 2 ^ 79) ∧
  (∀ off, 2048 ≤ off → slot80 W off = 0)

private lemma swarZetaGoal_strictNat {f : Nat → Nat} {x : Nat} {k : Nat → Nat}
    (h : ∀ v : Nat, v = x → swarZetaGoal f (k v)) :
    swarZetaGoal f (strictNat x 0 k) :=
  h x rfl

theorem swarZeta80_11_sound (w0 : Nat) (f : Nat → Nat)
    (hlo0 : ∀ off < 2048, slot80 w0 off = f off ∧ f off ≤ 255 * 2 ^ 60)
    (hhi0 : ∀ off, 2048 ≤ off → slot80 w0 off = 0) :
    (∀ off < 2048, slot80 (swarZeta80_11 w0) off = zetaIter 11 f off ∧
      zetaIter 11 f off < 2 ^ 79) ∧
    (∀ off, 2048 ≤ off → slot80 (swarZeta80_11 w0) off = 0) := by
  change swarZetaGoal f (swarZeta80_11 w0)
  unfold swarZeta80_11
  apply swarZetaGoal_strictNat; intro w1 hw1
  rcases swarStep_of_eq (k := 0) (B := 255 * 2 ^ 60) (by omega) (by norm_num) f hw1 rfl (by norm_num) hlo0 hhi0 with ⟨hlo1, hhi1⟩
  apply swarZetaGoal_strictNat; intro w2 hw2
  rcases swarStep_of_eq (k := 1) (B := 2 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 1 f) hw2 rfl (by norm_num) hlo1 hhi1 with ⟨hlo2, hhi2⟩
  apply swarZetaGoal_strictNat; intro w3 hw3
  rcases swarStep_of_eq (k := 2) (B := 4 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 2 f) hw3 rfl (by norm_num)
    (fun o ho => ⟨(hlo2 o ho).1, le_trans (hlo2 o ho).2 (by norm_num)⟩) hhi2 with ⟨hlo3, hhi3⟩
  apply swarZetaGoal_strictNat; intro w4 hw4
  rcases swarStep_of_eq (k := 3) (B := 8 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 3 f) hw4 rfl (by norm_num)
    (fun o ho => ⟨(hlo3 o ho).1, le_trans (hlo3 o ho).2 (by norm_num)⟩) hhi3 with ⟨hlo4, hhi4⟩
  apply swarZetaGoal_strictNat; intro w5 hw5
  rcases swarStep_of_eq (k := 4) (B := 16 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 4 f) hw5 rfl (by norm_num)
    (fun o ho => ⟨(hlo4 o ho).1, le_trans (hlo4 o ho).2 (by norm_num)⟩) hhi4 with ⟨hlo5, hhi5⟩
  apply swarZetaGoal_strictNat; intro w6 hw6
  rcases swarStep_of_eq (k := 5) (B := 32 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 5 f) hw6 rfl (by norm_num)
    (fun o ho => ⟨(hlo5 o ho).1, le_trans (hlo5 o ho).2 (by norm_num)⟩) hhi5 with ⟨hlo6, hhi6⟩
  apply swarZetaGoal_strictNat; intro w7 hw7
  rcases swarStep_of_eq (k := 6) (B := 64 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 6 f) hw7 rfl (by norm_num)
    (fun o ho => ⟨(hlo6 o ho).1, le_trans (hlo6 o ho).2 (by norm_num)⟩) hhi6 with ⟨hlo7, hhi7⟩
  apply swarZetaGoal_strictNat; intro w8 hw8
  rcases swarStep_of_eq (k := 7) (B := 128 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 7 f) hw8 rfl (by norm_num)
    (fun o ho => ⟨(hlo7 o ho).1, le_trans (hlo7 o ho).2 (by norm_num)⟩) hhi7 with ⟨hlo8, hhi8⟩
  apply swarZetaGoal_strictNat; intro w9 hw9
  rcases swarStep_of_eq (k := 8) (B := 256 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 8 f) hw9 rfl (by norm_num)
    (fun o ho => ⟨(hlo8 o ho).1, le_trans (hlo8 o ho).2 (by norm_num)⟩) hhi8 with ⟨hlo9, hhi9⟩
  apply swarZetaGoal_strictNat; intro w10 hw10
  rcases swarStep_of_eq (k := 9) (B := 512 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 9 f) hw10 rfl (by norm_num)
    (fun o ho => ⟨(hlo9 o ho).1, le_trans (hlo9 o ho).2 (by norm_num)⟩) hhi9 with ⟨hlo10, hhi10⟩
  unfold swarZetaGoal
  rcases swarStep_of_eq (k := 10) (B := 1024 * (255 * 2 ^ 60)) (by omega) (by norm_num) (zetaIter 10 f)
    (rfl : Nat.add w10 (Nat.shiftLeft (Nat.land w10 SWAR80_10) 81920) = _) rfl (by norm_num)
    (fun o ho => ⟨(hlo10 o ho).1, le_trans (hlo10 o ho).2 (by norm_num)⟩) hhi10 with ⟨hlo11, hhi11⟩
  refine ⟨fun off hoff => ⟨(hlo11 off hoff).1, ?_⟩, hhi11⟩
  exact lt_of_le_of_lt (hlo11 off hoff).2 (by norm_num)

/-! #### Algebraic Linearity and Single-Point Delta Evaluation of `zetaIter` -/

lemma zetaIter_zero : ∀ (k bm : Nat), zetaIter k (fun _ => 0) bm = 0
  | 0, _ => rfl
  | k + 1, bm => by
    unfold zetaIter zetaStage
    rw [zetaIter_zero k bm, zetaIter_zero k (bm - 2 ^ k)]
    split <;> rfl

lemma zetaIter_add (f g : Nat → Nat) :
    ∀ (k bm : Nat), zetaIter k (fun u => f u + g u) bm = zetaIter k f bm + zetaIter k g bm
  | 0, _ => rfl
  | k + 1, bm => by
    unfold zetaIter zetaStage
    rw [zetaIter_add f g k bm, zetaIter_add f g k (bm - 2 ^ k)]
    cases Nat.testBit bm k with
    | false => simp
    | true => simp; omega

private lemma testBit_sub_pow_other {x k j : Nat}
    (h : Nat.testBit x k = true) (hjk : j ≠ k) :
    Nat.testBit (x - 2 ^ k) j = Nat.testBit x j := by
  have hle := pow_le_of_testBit_true h
  let hi := x / 2 ^ (k + 1)
  let lo := x % 2 ^ k
  have hlo_lt : lo < 2 ^ k := Nat.mod_lt x (by positivity)
  have hq_mod : (x / 2 ^ k) % 2 = 1 := by
    have ht := h; rw [testBit_eq_div_mod2, decide_eq_true_eq] at ht; exact ht
  have hq_eq : x / 2 ^ k = 2 * hi + 1 := by
    have hdiv2 : (x / 2 ^ k) / 2 = hi := by
      dsimp only [hi]
      rw [Nat.div_div_eq_div_mul]
      have hp : 2 ^ k * 2 = 2 ^ (k + 1) := by ring
      rw [hp]
    have hdm := Nat.div_add_mod (x / 2 ^ k) 2
    omega
  have hx_eq : x = lo + 2 ^ k + 2 ^ (k + 1) * hi := by
    have hdm := Nat.div_add_mod x (2 ^ k)
    dsimp only [lo]
    rw [hq_eq] at hdm
    have hp : 2 ^ k * (2 * hi + 1) = 2 ^ k + 2 ^ (k + 1) * hi := by ring
    omega
  have hsub_eq : x - 2 ^ k = lo + 2 ^ (k + 1) * hi := by omega
  by_cases hlt : j < k
  · have hm1 : (x - 2 ^ k) % 2 ^ k = lo := by
      have h1 : x - 2 ^ k = lo + 2 ^ k * (2 * hi) := by
        rw [hsub_eq]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    have hm2 : x % 2 ^ k = lo := rfl
    have ht1 := Nat.testBit_mod_two_pow (x - 2 ^ k) k j
    have ht2 := Nat.testBit_mod_two_pow x k j
    simp only [decide_eq_true hlt, Bool.true_and, hm1] at ht1
    simp only [decide_eq_true hlt, Bool.true_and, hm2] at ht2
    rw [← ht1, ← ht2]
  · have hgt : k + 1 ≤ j := by omega
    let d := j - (k + 1)
    have hj_eq : j = (k + 1) + d := by omega
    have hlo1 : lo < 2 ^ (k + 1) :=
      lt_trans hlo_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
    have hd1 : (x - 2 ^ k) / 2 ^ (k + 1) = hi := by
      rw [hsub_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo1, Nat.zero_add]
    have hd2 : x / 2 ^ (k + 1) = hi := rfl
    rw [hj_eq, ← testBit_div_pow2 (x - 2 ^ k) (k + 1) d, ← testBit_div_pow2 x (k + 1) d, hd1, hd2]

def zetaBitCond (k u bm : Nat) : Bool :=
  (List.range k).all (fun j => !(Nat.testBit u j) || Nat.testBit bm j) &&
  decide (u / 2 ^ k = bm / 2 ^ k)

private lemma zetaBitCond_iff (k u bm : Nat) :
    zetaBitCond k u bm = true ↔
      (∀ j < k, Nat.testBit u j = true → Nat.testBit bm j = true) ∧
      (∀ j, k ≤ j → Nat.testBit u j = Nat.testBit bm j) := by
  unfold zetaBitCond
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hlo, hdiv⟩
    refine ⟨fun j hj hu => ?_, fun j hj => ?_⟩
    · rcases hlo j hj with huf | hbt
      · rw [hu] at huf; exact Bool.noConfusion huf
      · exact hbt
    · have hj_eq : j = k + (j - k) := by omega
      rw [hj_eq, ← testBit_div_pow2 u k (j - k), ← testBit_div_pow2 bm k (j - k), hdiv]
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · cases hu : Nat.testBit u j with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hlo j hj hu)
    · apply Nat.eq_of_testBit_eq
      intro d
      rw [testBit_div_pow2, testBit_div_pow2]
      exact hhi (k + d) (by omega)

lemma zetaIter_delta_aux (u0 c : Nat) :
    ∀ (k bm : Nat),
      zetaIter k (fun u => if u = u0 then c else 0) bm =
        if zetaBitCond k u0 bm then c else 0
  | 0, bm => by
    unfold zetaIter
    dsimp only
    have hiff : (bm = u0) ↔ (zetaBitCond 0 u0 bm = true) := by
      rw [zetaBitCond_iff]
      constructor
      · intro h; subst h; exact ⟨fun _ hj => by omega, fun _ _ => rfl⟩
      · rintro ⟨_, hhi⟩
        apply Nat.eq_of_testBit_eq
        intro j; exact (hhi j (by omega)).symm
    by_cases h : bm = u0
    · rw [ite_true h, hiff.mp h]; rfl
    · have hf : zetaBitCond 0 u0 bm = false := by
        cases hb : zetaBitCond 0 u0 bm with
        | false => rfl
        | true => exact absurd (hiff.mpr hb) h
      rw [ite_false h, hf]; rfl
  | k + 1, bm => by
    unfold zetaIter zetaStage
    rw [zetaIter_delta_aux u0 c k bm, zetaIter_delta_aux u0 c k (bm - 2 ^ k)]
    cases hbk : Nat.testBit bm k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have heq : zetaBitCond k u0 bm = zetaBitCond (k + 1) u0 bm := by
        apply Bool.eq_iff_iff.mpr
        rw [zetaBitCond_iff, zetaBitCond_iff]
        constructor
        · rintro ⟨hlo, hhi⟩
          refine ⟨fun j hj hu => ?_, fun j hj => hhi j (by omega)⟩
          by_cases hjk : j = k
          · subst hjk
            have hk_eq := hhi j le_rfl
            rw [hu, hbk] at hk_eq
            exact Bool.noConfusion hk_eq
          · exact hlo j (by omega) hu
        · rintro ⟨hlo, hhi⟩
          refine ⟨fun j hj => hlo j (by omega), fun j hj => ?_⟩
          by_cases hjk : j = k
          · subst hjk
            rw [hbk]
            cases hu : Nat.testBit u0 j with
            | false => rfl
            | true =>
              have := hlo j (Nat.lt_succ_self j) hu
              rw [hbk] at this; exact Bool.noConfusion this
          · exact hhi j (by omega)
      rw [heq]
    | true =>
      simp only [↓reduceIte]
      have hsub_k := testBit_sub_pow_self_of_true hbk
      have hsub_other : ∀ j ≠ k, Nat.testBit (bm - 2 ^ k) j = Nat.testBit bm j :=
        fun j hj => testBit_sub_pow_other hbk hj
      cases huk : Nat.testBit u0 k with
      | true =>
        have h2_false : zetaBitCond k u0 (bm - 2 ^ k) = false := by
          cases hb : zetaBitCond k u0 (bm - 2 ^ k) with
          | false => rfl
          | true =>
            have hk_eq := ((zetaBitCond_iff k u0 (bm - 2 ^ k)).mp hb).2 k le_rfl
            rw [huk, hsub_k] at hk_eq; exact Bool.noConfusion hk_eq
        have h1_eq : zetaBitCond k u0 bm = zetaBitCond (k + 1) u0 bm := by
          apply Bool.eq_iff_iff.mpr
          rw [zetaBitCond_iff, zetaBitCond_iff]
          constructor
          · rintro ⟨hlo, hhi⟩
            refine ⟨fun j hj hu => ?_, fun j hj => hhi j (by omega)⟩
            by_cases hjk : j = k
            · subst hjk; exact hbk
            · exact hlo j (by omega) hu
          · rintro ⟨hlo, hhi⟩
            refine ⟨fun j hj => hlo j (by omega), fun j hj => ?_⟩
            by_cases hjk : j = k
            · subst hjk; rw [huk, hbk]
            · exact hhi j (by omega)
        rw [h2_false, h1_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      | false =>
        have h1_false : zetaBitCond k u0 bm = false := by
          cases hb : zetaBitCond k u0 bm with
          | false => rfl
          | true =>
            have hk_eq := ((zetaBitCond_iff k u0 bm).mp hb).2 k le_rfl
            rw [huk, hbk] at hk_eq; exact Bool.noConfusion hk_eq
        have h2_eq : zetaBitCond k u0 (bm - 2 ^ k) = zetaBitCond (k + 1) u0 bm := by
          apply Bool.eq_iff_iff.mpr
          rw [zetaBitCond_iff, zetaBitCond_iff]
          constructor
          · rintro ⟨hlo, hhi⟩
            refine ⟨fun j hj hu => ?_, fun j hj => ?_⟩
            · by_cases hjk : j = k
              · subst hjk; exact hbk
              · rw [← hsub_other j hjk]; exact hlo j (by omega) hu
            · rw [← hsub_other j (by omega)]; exact hhi j (by omega)
          · rintro ⟨hlo, hhi⟩
            refine ⟨fun j hj => ?_, fun j hj => ?_⟩
            · rw [hsub_other j (by omega)]; exact hlo j (by omega)
            · by_cases hjk : j = k
              · subst hjk; rw [huk, hsub_k]
              · rw [hsub_other j hjk]; exact hhi j (by omega)
        rw [h1_false, h2_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem zetaIter_delta {u0 bm : Nat} (hu0 : u0 < 2048) (hbm : bm < 2048) (c : Nat) :
    zetaIter 11 (fun u => if u = u0 then c else 0) bm =
      if Nat.land u0 bm = u0 then c else 0 := by
  rw [zetaIter_delta_aux u0 c 11 bm]
  have hiff : (zetaBitCond 11 u0 bm = true) ↔ (Nat.land u0 bm = u0) := by
    rw [zetaBitCond_iff, submask_iff_testBit (n := 11) (by simpa using hu0)]
    constructor
    · exact fun h => h.1
    · intro hlo
      refine ⟨hlo, fun j hj => ?_⟩
      have hpow : 2048 ≤ 2 ^ j :=
        le_trans (by norm_num : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by norm_num) hj)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu0 hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hbm hpow)]
  by_cases hc : Nat.land u0 bm = u0
  · rw [ite_true hc, hiff.mpr hc]; rfl
  · have hf : zetaBitCond 11 u0 bm = false := by
      cases hb : zetaBitCond 11 u0 bm with
      | false => rfl
      | true => exact absurd (hiff.mp hb) hc
    rw [ite_false hc, hf]; rfl

theorem guarded_diff_nonneg {pZ nZ signMask bm : Nat}
    (hbm : bm < 2048)
    (hp_lo : ∀ off < 2048, slot80 pZ off < 2 ^ 79)
    (hn_lo : ∀ off < 2048, slot80 nZ off < 2 ^ 79)
    (hp_hi : ∀ off, 2048 ≤ off → slot80 pZ off = 0)
    (hn_hi : ∀ off, 2048 ≤ off → slot80 nZ off = 0)
    (hsign : slot80 signMask bm = 2 ^ 79)
    (hchk : Nat.beq (Nat.land (Nat.sub (Nat.add pZ GUARD_ALL80) nZ) signMask) signMask = true) :
    slot80 nZ bm ≤ slot80 pZ bm := by
  rw [Nat.beq_eq, nat_add_eq, nat_sub_eq] at hchk
  have hno_carry : ∀ off, slot80 pZ off + slot80 GUARD_ALL80 off < 2 ^ 80 := by
    intro off
    rw [slot80_GUARD_ALL80 off]
    by_cases hoff : off < 2048
    · simp only [hoff, ↓reduceIte]
      calc slot80 pZ off + 2 ^ 79
          < 2 ^ 79 + 2 ^ 79 := Nat.add_lt_add_right (hp_lo off hoff) _
        _ = 2 ^ 80 := by norm_num
    · simp only [hoff, ↓reduceIte, hp_hi off (by omega), Nat.add_zero]
      positivity
  have hno_borrow : ∀ off, slot80 nZ off ≤ slot80 (pZ + GUARD_ALL80) off := by
    intro off
    rw [slot80_add hno_carry, slot80_GUARD_ALL80 off]
    by_cases hoff : off < 2048
    · simp only [hoff, ↓reduceIte]
      exact le_trans (le_of_lt (hn_lo off hoff)) (Nat.le_add_left _ _)
    · simp only [hoff, ↓reduceIte, hn_hi off (by omega)]
      exact Nat.zero_le _
  have hland_bm := congrArg (fun W => slot80 W bm) hchk
  rw [slot80_land, nat_land_eq, hsign, slot80_sub hno_borrow, slot80_add hno_carry,
    slot80_GUARD_ALL80 bm, ite_true hbm] at hland_bm
  let d := slot80 pZ bm + 2 ^ 79 - slot80 nZ bm
  change d &&& 2 ^ 79 = 2 ^ 79 at hland_bm
  have hd_ge : 2 ^ 79 ≤ d := by
    by_contra hlt
    have htb : Nat.testBit (d &&& 2 ^ 79) 79 = false := by
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : d < 2 ^ 79), Bool.false_and]
    rw [hland_bm, Nat.testBit_two_pow_self] at htb
    exact Bool.noConfusion htb
  have hn_lt := hn_lo bm hbm
  dsimp only [d] at hd_ge
  have hcancel : ∀ {a b G : Nat}, b < G → G ≤ a + G - b → b ≤ a := by omega
  exact hcancel hn_lt hd_ge

/-! ### 3. `unpackRow80Loop`, `sumSubRows80Loop`, and Submask Completeness -/

lemma unpackRow80Loop_sound :
    ∀ {n blob minBm : Nat},
      ValidRowBlob n blob minBm →
      minBm ≤ 2048 →
      ∀ (f pAcc nAcc : Nat),
        n ≤ f →
        (∀ off < 2048, slot80 pAcc off < 2 ^ 60 ∧ slot80 nAcc off < 2 ^ 60) →
        (∀ off, minBm ≤ off → slot80 pAcc off = 0 ∧ slot80 nAcc off = 0) →
        let pn := unpackRow80Loop (fuelOfNat f) blob pAcc nAcc
        (∀ off < 2048, slot80 pn.a off < 2 ^ 60 ∧ slot80 pn.b off < 2 ^ 60) ∧
        (∀ off, 2048 ≤ off → slot80 pn.a off = 0 ∧ slot80 pn.b off = 0) ∧
        (∀ bmX < 2048,
          (zetaIter 11 (slot80 pn.a) bmX : Int) - (zetaIter 11 (slot80 pn.b) bmX : Int) =
            (zetaIter 11 (slot80 pAcc) bmX : Int) - (zetaIter 11 (slot80 nAcc) bmX : Int) +
              rowBlobEvalZ bmX (fuelOfNat f) blob) := by
  intro n blob minBm hv
  induction hv with
  | nil minBm =>
    intro hmin_le f pAcc nAcc _ hlo hhi
    have hunp : unpackRow80Loop (fuelOfNat f) 0 pAcc nAcc = ⟨pAcc, nAcc⟩ := by
      cases f <;> rfl
    have hev : ∀ bmX, rowBlobEvalZ bmX (fuelOfNat f) 0 = 0 := by
      intro bmX; cases f <;> rfl
    dsimp only
    rw [hunp]
    dsimp only
    refine ⟨hlo, fun off hoff => hhi off (le_trans hmin_le hoff), fun bmX _ => ?_⟩
    rw [hev bmX]; omega
  | @cons rem blob minBm h_nz h_min h_bm h_mag_lo h_mag_hi h_tail ih =>
    intro _ f pAcc nAcc hnf hlo hhi
    cases f with
    | zero => omega
    | succ f1 =>
      let bm := Nat.land blob 0x7ff
      let neg := Nat.beq (Nat.land (Nat.shiftRight blob 11) 1) 1
      let mag := Nat.land (Nat.shiftRight blob 12) 0xffffffffffffffff
      let term := Nat.shiftLeft mag (80 * bm)
      have h_bm' : bm < 2048 := h_bm
      have hmag80 : mag < 2 ^ 80 := lt_trans h_mag_hi (by norm_num)
      have hbq0 : Nat.beq blob 0 = false := by
        cases hb : Nat.beq blob 0 with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hb) h_nz
      have hstep_unp :
          unpackRow80Loop (fuelOfNat (f1 + 1)) blob pAcc nAcc =
            if neg then
              unpackRow80Loop (fuelOfNat f1) (Nat.shiftRight blob 76) pAcc (Nat.lor nAcc term)
            else
              unpackRow80Loop (fuelOfNat f1) (Nat.shiftRight blob 76) (Nat.lor pAcc term) nAcc := by
        change (if Nat.beq blob 0 then PairNat.mk pAcc nAcc else _) = _
        rw [hbq0]; rfl
      have hstep_ev : ∀ bmX,
          rowBlobEvalZ bmX (fuelOfNat (f1 + 1)) blob =
            (if Nat.land bm bmX = bm then (if neg then -(mag : Int) else (mag : Int)) else 0) +
              rowBlobEvalZ bmX (fuelOfNat f1) (Nat.shiftRight blob 76) := by
        intro bmX
        change (if Nat.beq blob 0 then 0 else _) = _
        rw [hbq0]; rfl
      have hlor_p : slot80 (Nat.lor pAcc term) =
          fun off => slot80 pAcc off + (if off = bm then mag else 0) := by
        funext off
        rw [slot80_lor, nat_lor_eq, slot80_shl_single hmag80 bm off]
        by_cases hob : off = bm
        · rw [hob, (hhi bm h_min).1, ite_true rfl, Nat.zero_or, Nat.zero_add]
        · rw [ite_false hob, Nat.or_zero, Nat.add_zero]
      have hlor_n : slot80 (Nat.lor nAcc term) =
          fun off => slot80 nAcc off + (if off = bm then mag else 0) := by
        funext off
        rw [slot80_lor, nat_lor_eq, slot80_shl_single hmag80 bm off]
        by_cases hob : off = bm
        · rw [hob, (hhi bm h_min).2, ite_true rfl, Nat.zero_or, Nat.zero_add]
        · rw [ite_false hob, Nat.or_zero, Nat.add_zero]
      dsimp only
      rw [hstep_unp]
      cases hneg : neg with
      | true =>
        simp only [↓reduceIte]
        have hlo' : ∀ off < 2048, slot80 pAcc off < 2 ^ 60 ∧ slot80 (Nat.lor nAcc term) off < 2 ^ 60 := by
          intro off hoff
          rw [congrFun hlor_n off]
          by_cases hob : off = bm
          · rw [hob, (hhi bm h_min).2, ite_true rfl, Nat.zero_add]
            exact ⟨(hlo bm (hob ▸ hoff)).1, h_mag_hi⟩
          · rw [ite_false hob, Nat.add_zero]; exact hlo off hoff
        have hhi' : ∀ off, bm + 1 ≤ off → slot80 pAcc off = 0 ∧ slot80 (Nat.lor nAcc term) off = 0 := by
          intro off hoff
          rw [congrFun hlor_n off, ite_false (by omega : off ≠ bm), Nat.add_zero]
          exact hhi off (by omega)
        rcases ih (by omega) f1 pAcc (Nat.lor nAcc term) (by omega) hlo' hhi' with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun bmX hbmX => ?_⟩
        rw [h3 bmX hbmX, hstep_ev bmX, hneg, hlor_n, zetaIter_add, zetaIter_delta h_bm' hbmX mag]
        by_cases hc : Nat.land bm bmX = bm <;> simp only [hc, ↓reduceIte] <;> push_cast <;> ring
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlo' : ∀ off < 2048, slot80 (Nat.lor pAcc term) off < 2 ^ 60 ∧ slot80 nAcc off < 2 ^ 60 := by
          intro off hoff
          rw [congrFun hlor_p off]
          by_cases hob : off = bm
          · rw [hob, (hhi bm h_min).1, ite_true rfl, Nat.zero_add]
            exact ⟨h_mag_hi, (hlo bm (hob ▸ hoff)).2⟩
          · rw [ite_false hob, Nat.add_zero]; exact hlo off hoff
        have hhi' : ∀ off, bm + 1 ≤ off → slot80 (Nat.lor pAcc term) off = 0 ∧ slot80 nAcc off = 0 := by
          intro off hoff
          rw [congrFun hlor_p off, ite_false (by omega : off ≠ bm), Nat.add_zero]
          exact hhi off (by omega)
        rcases ih (by omega) f1 (Nat.lor pAcc term) nAcc (by omega) hlo' hhi' with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun bmX hbmX => ?_⟩
        rw [h3 bmX hbmX, hstep_ev bmX, hneg, hlor_p, zetaIter_add, zetaIter_delta h_bm' hbmX mag]
        by_cases hc : Nat.land bm bmX = bm <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

def decodeSubPack : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, sp => (Nat.land sp 0xfff) :: decodeSubPack rem (Nat.shiftRight sp 12)

lemma checkSubPackValid_sound (tTrie : NatTrie) (tmR : Nat) :
    ∀ (f rem sp prevBound : Nat),
      rem ≤ f →
      prevBound ≤ 2269 →
      checkSubPackValid tTrie tmR (fuelOfNat f) rem sp prevBound = true →
      let idxs := decodeSubPack rem sp
      idxs.length = rem ∧
      idxs.Nodup ∧
      (∀ r ∈ idxs, r < prevBound ∧
        Nat.land (lookupTopMask20 tTrie r) tmR = lookupTopMask20 tTrie r) := by
  intro f
  induction f with
  | zero =>
    intro rem sp prevBound hrf _ _
    have hr0 : rem = 0 := by omega
    subst hr0
    exact ⟨rfl, List.nodup_nil, fun _ h => by simp [decodeSubPack] at h⟩
  | succ f ih =>
    intro rem sp prevBound hrf hpv hchk
    cases rem with
    | zero =>
      exact ⟨rfl, List.nodup_nil, fun _ h => by simp [decodeSubPack] at h⟩
    | succ rem1 =>
      let idx := Nat.land sp 0xfff
      have hstep :
          checkSubPackValid tTrie tmR (fuelOfNat (f + 1)) (rem1 + 1) sp prevBound =
            if !(Nat.ble (Nat.add idx 1) prevBound) then false
            else if !(Nat.beq (Nat.land (lookupTopMask20 tTrie idx) tmR)
                        (lookupTopMask20 tTrie idx)) then false
            else checkSubPackValid tTrie tmR (fuelOfNat f) rem1
              (Nat.shiftRight sp 12) idx := rfl
      rw [hstep] at hchk
      rcases ite_false_eq_true hchk with ⟨hc1, hchk⟩
      rcases ite_false_eq_true hchk with ⟨hc2, hchk⟩
      rw [bnot_false_iff, Nat.ble_eq, nat_add_eq] at hc1
      rw [bnot_false_iff, Nat.beq_eq] at hc2
      rcases ih rem1 (Nat.shiftRight sp 12) idx (by omega) (by omega) hchk with
        ⟨hlen, hnd, hall⟩
      dsimp only [decodeSubPack]
      refine ⟨by rw [List.length_cons, hlen], List.nodup_cons.mpr ⟨?_, hnd⟩, fun r hr => ?_⟩
      · intro hmem
        have hlt := (hall idx hmem).1
        omega
      · rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨by omega, hc2⟩
        · exact ⟨lt_trans (hall r hmem).1 (by omega), (hall r hmem).2⟩

private lemma checkSubPackValid_fuel512 {T : NatTrie} {tmR subCnt sp : Nat}
    (h : checkSubPackValid T tmR fuel512 subCnt sp 2269 = true) :
    checkSubPackValid T tmR (fuelOfNat 512) subCnt sp 2269 = true := by
  rwa [← fuelOfNat_512] at h

def rowTrieEvalZ (rTrie : BlobTrie) (r bmX : Nat) : Int :=
  BlobTrie.casesOn (motive := fun _ => Int) (blobTrieGet12 rTrie r)
    (fun _ blob => rowBlobEvalZ bmX fuel2048 blob) (fun _ _ => 0)

lemma sumSubRows80Loop_sound (rTrie : BlobTrie)
    (hwf : ∀ r < 2269, ∃ n blob, n ≤ 2048 ∧
      (∃ cnt, blobTrieGet12 rTrie r = .l cnt blob) ∧ ValidRowBlob n blob 0) :
    ∀ (f rem sp pSum nSum done : Nat),
      rem ≤ f →
      done + rem ≤ 255 →
      (∀ r ∈ decodeSubPack rem sp, r < 2269) →
      (∀ off < 2048, slot80 pSum off ≤ done * 2 ^ 60 ∧ slot80 nSum off ≤ done * 2 ^ 60) →
      (∀ off, 2048 ≤ off → slot80 pSum off = 0 ∧ slot80 nSum off = 0) →
      let pn := sumSubRows80Loop rTrie (fuelOfNat f) rem sp pSum nSum
      (∀ off < 2048, slot80 pn.a off ≤ 255 * 2 ^ 60 ∧ slot80 pn.b off ≤ 255 * 2 ^ 60) ∧
      (∀ off, 2048 ≤ off → slot80 pn.a off = 0 ∧ slot80 pn.b off = 0) ∧
      (∀ bmX < 2048,
        (zetaIter 11 (slot80 pn.a) bmX : Int) - (zetaIter 11 (slot80 pn.b) bmX : Int) =
          (zetaIter 11 (slot80 pSum) bmX : Int) - (zetaIter 11 (slot80 nSum) bmX : Int) +
            ((decodeSubPack rem sp).map (fun r => rowTrieEvalZ rTrie r bmX)).sum) := by
  intro f
  induction f with
  | zero =>
    intro rem sp pSum nSum done hrf htot _ hlo hhi
    have hr0 : rem = 0 := by omega
    subst hr0
    have h0 : sumSubRows80Loop rTrie (fuelOfNat 0) 0 sp pSum nSum = ⟨pSum, nSum⟩ := rfl
    dsimp only
    rw [h0]
    dsimp only
    refine ⟨fun off hoff => ?_, hhi, fun bmX _ => by simp [decodeSubPack]⟩
    have hle : done * 2 ^ 60 ≤ 255 * 2 ^ 60 := Nat.mul_le_mul_right _ (by omega)
    exact ⟨le_trans (hlo off hoff).1 hle, le_trans (hlo off hoff).2 hle⟩
  | succ f ih =>
    intro rem sp pSum nSum done hrf htot hr_lt hlo hhi
    cases rem with
    | zero =>
      have h0 : sumSubRows80Loop rTrie (fuelOfNat (f + 1)) 0 sp pSum nSum = ⟨pSum, nSum⟩ := rfl
      dsimp only
      rw [h0]
      dsimp only
      refine ⟨fun off hoff => ?_, hhi, fun bmX _ => by simp [decodeSubPack]⟩
      have hle : done * 2 ^ 60 ≤ 255 * 2 ^ 60 := Nat.mul_le_mul_right _ (by omega)
      exact ⟨le_trans (hlo off hoff).1 hle, le_trans (hlo off hoff).2 hle⟩
    | succ rem1 =>
      let idx := Nat.land sp 0xfff
      have hidx_lt : idx < 2269 := hr_lt idx List.mem_cons_self
      rcases hwf idx hidx_lt with ⟨n, blob, hn_le, ⟨cnt, htr⟩, hv⟩
      have h0_lo : ∀ off < 2048, slot80 0 off < 2 ^ 60 ∧ slot80 0 off < 2 ^ 60 :=
        fun off _ => by rw [slot80_zero]; exact ⟨by positivity, by positivity⟩
      have h0_hi : ∀ off, 0 ≤ off → slot80 0 off = 0 ∧ slot80 0 off = 0 :=
        fun off _ => ⟨slot80_zero off, slot80_zero off⟩
      rcases unpackRow80Loop_sound hv (by omega) 2048 0 0 hn_le h0_lo h0_hi with
        ⟨hu_lo, hu_hi, hu_ev⟩
      rw [fuelOfNat_2048] at hu_lo hu_hi hu_ev
      rcases hunp : unpackRow80Loop fuel2048 blob 0 0 with ⟨rp, rn⟩
      rw [hunp] at hu_lo hu_hi hu_ev
      dsimp only at hu_lo hu_hi hu_ev
      have hstep :
          sumSubRows80Loop rTrie (fuelOfNat (f + 1)) (rem1 + 1) sp pSum nSum =
            sumSubRows80Loop rTrie (fuelOfNat f) rem1 (Nat.shiftRight sp 12)
              (pSum + rp) (nSum + rn) := by
        change (if Nat.beq (rem1 + 1) 0 then ⟨pSum, nSum⟩
          else BlobTrie.casesOn (motive := fun _ => PairNat) (blobTrieGet12 rTrie idx)
            (fun _ b => PairNat.casesOn (motive := fun _ => PairNat) (unpackRow80Loop fuel2048 b 0 0)
              (fun rp' rn' => sumSubRows80Loop rTrie (fuelOfNat f) rem1
                (Nat.shiftRight sp 12) (Nat.add pSum rp') (Nat.add nSum rn')))
            (fun _ _ => ⟨0, 0⟩)) = _
        have hbq : Nat.beq (rem1 + 1) 0 = false := rfl
        rw [hbq]; dsimp only; rw [htr]; dsimp only; rw [hunp]; rfl
      have hadd_p : ∀ off, slot80 pSum off + slot80 rp off < 2 ^ 80 := by
        intro off
        by_cases hoff : off < 2048
        · calc slot80 pSum off + slot80 rp off
              < done * 2 ^ 60 + 2 ^ 60 :=
                Nat.add_lt_add_of_le_of_lt (hlo off hoff).1 (hu_lo off hoff).1
            _ = (done + 1) * 2 ^ 60 := by ring
            _ ≤ 255 * 2 ^ 60 := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 80 := by norm_num
        · rw [(hhi off (by omega)).1, (hu_hi off (by omega)).1]; positivity
      have hadd_n : ∀ off, slot80 nSum off + slot80 rn off < 2 ^ 80 := by
        intro off
        by_cases hoff : off < 2048
        · calc slot80 nSum off + slot80 rn off
              < done * 2 ^ 60 + 2 ^ 60 :=
                Nat.add_lt_add_of_le_of_lt (hlo off hoff).2 (hu_lo off hoff).2
            _ = (done + 1) * 2 ^ 60 := by ring
            _ ≤ 255 * 2 ^ 60 := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 80 := by norm_num
        · rw [(hhi off (by omega)).2, (hu_hi off (by omega)).2]; positivity
      have hlo' : ∀ off < 2048,
          slot80 (pSum + rp) off ≤ (done + 1) * 2 ^ 60 ∧
          slot80 (nSum + rn) off ≤ (done + 1) * 2 ^ 60 := by
        intro off hoff
        rw [slot80_add hadd_p, slot80_add hadd_n]
        have heq1 : done * 2 ^ 60 + 2 ^ 60 = (done + 1) * 2 ^ 60 := by ring
        rw [← heq1]
        exact ⟨Nat.add_le_add (hlo off hoff).1 (le_of_lt (hu_lo off hoff).1),
               Nat.add_le_add (hlo off hoff).2 (le_of_lt (hu_lo off hoff).2)⟩
      have hhi' : ∀ off, 2048 ≤ off → slot80 (pSum + rp) off = 0 ∧ slot80 (nSum + rn) off = 0 := by
        intro off hoff
        rw [slot80_add hadd_p, slot80_add hadd_n, (hhi off hoff).1, (hhi off hoff).2,
          (hu_hi off hoff).1, (hu_hi off hoff).2]
        exact ⟨rfl, rfl⟩
      dsimp only
      rw [hstep]
      rcases ih rem1 (Nat.shiftRight sp 12) (pSum + rp) (nSum + rn) (done + 1)
        (by omega) (by omega) (fun r hr => hr_lt r (List.mem_cons_of_mem idx hr)) hlo' hhi' with
        ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun bmX hbmX => ?_⟩
      rw [h3 bmX hbmX]
      have hsp_p : slot80 (pSum + rp) = fun off => slot80 pSum off + slot80 rp off := by
        funext off; exact slot80_add hadd_p off
      have hsp_n : slot80 (nSum + rn) = fun off => slot80 nSum off + slot80 rn off := by
        funext off; exact slot80_add hadd_n off
      have hrow_eq : rowTrieEvalZ rTrie idx bmX = rowBlobEvalZ bmX fuel2048 blob := by
        unfold rowTrieEvalZ; rw [htr]
      have hu_bmX := hu_ev bmX hbmX
      have hz0 : slot80 0 = fun _ => 0 := by funext o; exact slot80_zero o
      rw [hz0, zetaIter_zero] at hu_bmX
      rw [hsp_p, hsp_n, zetaIter_add, zetaIter_add]
      have hdec : decodeSubPack (rem1 + 1) sp = idx :: decodeSubPack rem1 (Nat.shiftRight sp 12) := rfl
      rw [hdec, List.map_cons, List.sum_cons, hrow_eq]
      push_cast at hu_bmX ⊢
      linarith

/-! #### `popcount20` Submask Cardinality and Complete Row Coverage -/

def popcntAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (m % 2) + popcntAux k (m / 2)

private lemma popcntAux_zero : ∀ k : Nat, popcntAux k 0 = 0
  | 0 => rfl
  | k + 1 => by
    have h : popcntAux (k + 1) 0 = 0 + popcntAux k 0 := rfl
    rw [h, popcntAux_zero k]

lemma popcount20_eq_aux :
    ∀ (f m acc : Nat),
      m < 2 ^ f →
      popcount20 (fuelOfNat f) m acc = acc + popcntAux f m := by
  intro f
  induction f with
  | zero =>
    intro m acc _
    have h1 : popcount20 (fuelOfNat 0) m acc = acc := rfl
    have h2 : popcntAux 0 m = 0 := rfl
    rw [h1, h2, Nat.add_zero]
  | succ f ih =>
    intro m acc hm
    have hstep :
        popcount20 (fuelOfNat (f + 1)) m acc =
          if Nat.beq m 0 then acc
          else popcount20 (fuelOfNat f) (Nat.shiftRight m 1) (Nat.add acc (Nat.land m 1)) := rfl
    rw [hstep]
    by_cases hm0 : m = 0
    · rw [hm0]
      have hbq0 : Nat.beq 0 0 = true := rfl
      rw [hbq0, ite_true rfl, popcntAux_zero (f + 1), Nat.add_zero]
    · have hbq : Nat.beq m 0 = false := by
        cases hb : Nat.beq m 0 with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hb) hm0
      have hne : ¬ (false = true) := Bool.noConfusion
      rw [hbq, ite_false hne, nat_shr_eq, nat_add_eq, nat_land_eq]
      have hshr : m >>> 1 = m / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hland : m &&& 1 = m % 2 := by
        have h1 : (1 : Nat) = 2 ^ 1 - 1 := rfl
        rw [h1, Nat.and_two_pow_sub_one_eq_mod, pow_one]
      have hdiv_lt : m / 2 < 2 ^ f :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rwa [← pow_succ])
      have hp : popcntAux (f + 1) m = m % 2 + popcntAux f (m / 2) := rfl
      rw [hshr, hland, ih (m / 2) (acc + m % 2) hdiv_lt, hp, Nat.add_assoc]

lemma card_submasks_eq_two_pow_popcnt :
    ∀ (k m : Nat),
      m < 2 ^ k →
      ((Finset.range (2 ^ k)).filter (fun s => Nat.land s m = s)).card =
        2 ^ (popcntAux k m) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    decide
  | succ k ih =>
    intro m hm
    let m1 := m / 2
    have hm1_lt : m1 < 2 ^ k := by rw [pow_succ'] at hm; omega
    have hrec := ih m1 hm1_lt
    let S0 := (Finset.range (2 ^ k)).filter (fun s => Nat.land s m1 = s)
    have hinj_even : Function.Injective (fun t : Nat => 2 * t) :=
      fun a b h => by dsimp only at h; omega
    have hinj_odd : Function.Injective (fun t : Nat => 2 * t + 1) :=
      fun a b h => by dsimp only at h; omega
    have hbit_iff : ∀ s : Nat,
        (Nat.land s m = s) ↔ ((s % 2 ≤ m % 2) ∧ Nat.land (s / 2) m1 = s / 2) := by
      intro s
      rw [nat_land_eq, nat_land_eq]
      constructor
      · intro h
        have h0 := congrArg (fun w => Nat.testBit w 0) h
        rw [Nat.testBit_and, testBit_zero_eq_mod2, testBit_zero_eq_mod2] at h0
        have hm02 : s % 2 ≤ m % 2 := by
          have hs2 : s % 2 < 2 := Nat.mod_lt s (by omega)
          have hm2 : m % 2 < 2 := Nat.mod_lt m (by omega)
          by_cases hs1 : s % 2 = 1
          · simp [hs1] at h0; omega
          · omega
        refine ⟨hm02, ?_⟩
        apply Nat.eq_of_testBit_eq
        intro j
        have hj := congrArg (fun w => Nat.testBit w (1 + j)) h
        rw [Nat.testBit_and] at hj ⊢
        have hd1 := testBit_div_pow2 s 1 j
        have hd2 := testBit_div_pow2 m 1 j
        simp only [pow_one] at hd1 hd2
        rwa [hd1, hd2]
      · rintro ⟨h0, hdiv⟩
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero =>
          rw [testBit_zero_eq_mod2, testBit_zero_eq_mod2]
          have hs2 : s % 2 < 2 := Nat.mod_lt s (by omega)
          have hm2 : m % 2 < 2 := Nat.mod_lt m (by omega)
          by_cases hs1 : s % 2 = 1
          · have hm1_eq : m % 2 = 1 := by omega
            simp [hs1, hm1_eq]
          · have hs0_eq : s % 2 = 0 := by omega
            simp [hs0_eq]
        | succ j1 =>
          have hj := congrArg (fun w => Nat.testBit w j1) hdiv
          rw [Nat.testBit_and] at hj
          have hd1 := testBit_div_pow2 s 1 j1
          have hd2 := testBit_div_pow2 m 1 j1
          simp only [pow_one] at hd1 hd2
          have ha : j1 + 1 = 1 + j1 := by omega
          rwa [ha, ← hd1, ← hd2]
    have hm2_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm2_cases with hm_even | hm_odd
    · have hset_eq :
          (Finset.range (2 ^ (k + 1))).filter (fun s => Nat.land s m = s) =
            S0.image (fun t => 2 * t) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, S0, hbit_iff, hm_even]
        constructor
        · rintro ⟨hslt, hs0, hsdiv⟩
          exact ⟨s / 2, ⟨by rw [pow_succ'] at hslt; omega, hsdiv⟩, by omega⟩
        · rintro ⟨t, ⟨htlt, htdiv⟩, rfl⟩
          have hd : (2 * t) / 2 = t := by omega
          exact ⟨by rw [pow_succ']; omega, by omega, by rwa [hd]⟩
      rw [hset_eq, Finset.card_image_of_injective S0 hinj_even, popcntAux, hm_even, Nat.zero_add]
      exact hrec
    · have hdisj : Disjoint (S0.image (fun t => 2 * t)) (S0.image (fun t => 2 * t + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, heq⟩
        omega
      have hset_eq :
          (Finset.range (2 ^ (k + 1))).filter (fun s => Nat.land s m = s) =
            S0.image (fun t => 2 * t) ∪ S0.image (fun t => 2 * t + 1) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
          S0, hbit_iff, hm_odd]
        constructor
        · rintro ⟨hslt, _, hsdiv⟩
          have htlt : s / 2 < 2 ^ k := by rw [pow_succ'] at hslt; omega
          by_cases hs_ev : s % 2 = 0
          · exact Or.inl ⟨s / 2, ⟨htlt, hsdiv⟩, by omega⟩
          · exact Or.inr ⟨s / 2, ⟨htlt, hsdiv⟩, by omega⟩
        · rintro (⟨t, ⟨htlt, htdiv⟩, rfl⟩ | ⟨t, ⟨htlt, htdiv⟩, rfl⟩)
          · have hd : (2 * t) / 2 = t := by omega
            exact ⟨by rw [pow_succ']; omega, by omega, by rwa [hd]⟩
          · have hd : (2 * t + 1) / 2 = t := by omega
            exact ⟨by rw [pow_succ']; omega, by omega, by rwa [hd]⟩
      rw [hset_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S0 hinj_even,
        Finset.card_image_of_injective S0 hinj_odd,
        popcntAux, hm_odd]
      change S0.card + S0.card = 2 ^ (1 + popcntAux k m1)
      rw [hrec, pow_add, pow_one]
      ring

theorem subPack_sum_eq_all_subrows {tTrie : NatTrie}
    (hT_lt : ∀ {r : Nat}, r < 2269 → lookupTopMask20 tTrie r < 2 ^ 20)
    (hT_mono : ∀ {r1 r2 : Nat}, r1 < r2 → r2 < 2269 →
      lookupTopMask20 tTrie r1 < lookupTopMask20 tTrie r2)
    {tmR subCnt sp : Nat} (val : Nat → Int)
    (htmR : tmR < 2 ^ 20)
    (hcnt_le : subCnt ≤ 512)
    (hcnt_eq : subCnt = Nat.shiftLeft 1 (popcount20 fuel20 tmR 0))
    (hvalid : checkSubPackValid tTrie tmR fuel512 subCnt sp 2269 = true) :
    ((decodeSubPack subCnt sp).map val).sum =
      ∑ r ∈ Finset.range 2269,
        if Nat.land (lookupTopMask20 tTrie r) tmR =
            lookupTopMask20 tTrie r then
          val r
        else 0 := by
  have hvalid' := checkSubPackValid_fuel512 hvalid
  rcases checkSubPackValid_sound tTrie tmR 512 subCnt sp 2269 hcnt_le le_rfl hvalid' with
    ⟨hlen, hnd, hall⟩
  let idxs := decodeSubPack subCnt sp
  let Rsub := (Finset.range 2269).filter
    (fun r => Nat.land (lookupTopMask20 tTrie r) tmR = lookupTopMask20 tTrie r)
  let Ssub := (Finset.range (2 ^ 20)).filter (fun m => Nat.land m tmR = m)
  have hsub_R : idxs.toFinset ⊆ Rsub := by
    intro r hr
    rw [List.mem_toFinset] at hr
    rcases hall r hr with ⟨hr_lt, hr_sub⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_sub⟩
  have hR_le_S : Rsub.card ≤ Ssub.card := by
    refine Finset.card_le_card_of_injOn (fun r => lookupTopMask20 tTrie r)
      (fun r hr => ?_) (fun r1 hr1 r2 hr2 heq => ?_)
    · rcases Finset.mem_filter.mp hr with ⟨hr_rng, hr_sub⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hT_lt (Finset.mem_range.mp hr_rng)), hr_sub⟩
    · have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (hT_mono hlt h2))
      · rfl
      · exact absurd heq.symm (ne_of_lt (hT_mono hgt h1))
  have hS_card : Ssub.card = subCnt := by
    dsimp only [Ssub]
    rw [card_submasks_eq_two_pow_popcnt 20 tmR htmR, hcnt_eq,
      nat_shl_eq, Nat.shiftLeft_eq, one_mul, ← fuelOfNat_20,
      popcount20_eq_aux 20 tmR 0 htmR, Nat.zero_add]
  have hcard_idxs : idxs.toFinset.card = subCnt := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hfin_eq : idxs.toFinset = Rsub :=
    Finset.eq_of_subset_of_card_le hsub_R (by omega)
  rw [← List.sum_toFinset _ hnd, hfin_eq, Finset.sum_filter]

/-! ### 4. Sign Mask, `checkIndepRowRange`, Top-20 DFS Completeness, and `x31Cert` -/

lemma permBit_nbPerm_false {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1)
    {u v : Nat} (hu : u < 31) (hv : v < 31)
    (hxu : permBit x u = true) (hxv : permBit x v = true) :
    Nat.testBit (listGetDflt 0 x31NbPerm u) v = false := by
  have hoi_lt : listGetDflt 0 x31PermOrder u < 31 := (x31_perm_bijection hu).1
  have hoj_lt : listGetDflt 0 x31PermOrder v < 31 := (x31_perm_bijection hv).1
  unfold permBit at hxu hxv
  simp only [hoi_lt, hoj_lt, ↓reduceDIte] at hxu hxv
  have hne1 := hindep ⟨_, hoi_lt⟩ ⟨_, hoj_lt⟩ hxu hxv
  have hadj := (x31_dist_and_adj ⟨u, hu⟩ ⟨v, hv⟩).2.2.2
  dsimp only at hadj
  rw [hadj]
  cases hnb : Nat.testBit (listGetDflt 0 x31NbOrig (listGetDflt 0 x31PermOrder u))
      (listGetDflt 0 x31PermOrder v) with
  | false => rfl
  | true => exact absurd (sqDist_eq_one_of_nbOrig (i := ⟨_, hoi_lt⟩) (j := ⟨_, hoj_lt⟩) hnb) hne1

private lemma isBot11IndepLoop_of_disj {bm : Nat} (hbm_lt : bm < 2048)
    (hdisj : ∀ u < 11, ∀ v < 11,
      Nat.testBit bm u = true → Nat.testBit bm v = true →
      Nat.testBit (listGetDflt 0 x31NbPerm (Nat.add 20 u)) (20 + v) = false) :
    ∀ u ≤ 10, isBot11IndepLoop bm u = true := by
  have hsingle : ∀ u ≤ 10,
      (if Nat.testBit bm u then
        Nat.beq (Nat.land (Nat.shiftRight (listGetDflt 0 x31NbPerm (Nat.add 20 u)) 20) bm) 0
       else true) = true := by
    intro u hu
    cases hbu : Nat.testBit bm u with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.beq_eq]
      apply Nat.eq_of_testBit_eq
      intro b
      rw [nat_land_eq, nat_shr_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
      by_cases hb : b < 11
      · cases hbb : Nat.testBit bm b with
        | false => simp
        | true =>
          rw [hdisj u (by omega) b hb hbu hbb]
          rfl
      · have hpow : 2048 ≤ 2 ^ b :=
          le_trans (by norm_num : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hbm_lt hpow), Bool.and_false]
  intro u
  induction u with
  | zero =>
    intro _
    exact hsingle 0 (by omega)
  | succ u ih =>
    intro hu
    change ((if Nat.testBit bm (Nat.add u 1) then
              Nat.beq (Nat.land (Nat.shiftRight (listGetDflt 0 x31NbPerm (Nat.add 20 (Nat.add u 1))) 20) bm) 0
             else true) && isBot11IndepLoop bm u) = true
    rw [Bool.and_eq_true]
    exact ⟨hsingle (Nat.add u 1) (by rw [nat_add_eq]; omega), ih (by omega)⟩

private lemma isBot11IndepLoop_bmOf {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1) :
    ∀ u ≤ 10, isBot11IndepLoop (bmOf x) u = true := by
  refine isBot11IndepLoop_of_disj (bmOf_lt x) (fun u hu v hv hbu hbv => ?_)
  rw [bmOf, testBit_packBits, decide_eq_true hu, Bool.true_and] at hbu
  rw [bmOf, testBit_packBits, decide_eq_true hv, Bool.true_and] at hbv
  rw [nat_add_eq]
  exact permBit_nbPerm_false hindep (by omega) (by omega) hbu hbv

private lemma checkBotSignMask80_sound_aux :
    ∀ (f b rem : Nat),
      b ≤ 2048 →
      2048 - b ≤ f →
      checkBotSignMask80 (fuelOfNat f) b rem = true →
      ∀ off, b + off < 2048 →
        slot80 rem off = if isBot11IndepLoop (b + off) 10 then 2 ^ 79 else 0 := by
  intro f
  induction f with
  | zero =>
    intro b rem _ hdf _ off hoff
    omega
  | succ f ih =>
    intro b rem _ hdf hchk off hoff
    have hble : Bool.not (Nat.ble (Nat.add b 1) 2048) = false := by
      rw [bnot_false_iff, Nat.ble_eq, nat_add_eq]; omega
    have hstep :
        checkBotSignMask80 (fuelOfNat (f + 1)) b rem =
          if Bool.not (Nat.ble (Nat.add b 1) 2048) then Nat.beq rem 0
          else
            let slot := Nat.land rem MASK80
            let expected := if isBot11IndepLoop b 10 then Nat.shiftLeft 1 79 else 0
            if Nat.beq slot expected then
              checkBotSignMask80 (fuelOfNat f) (Nat.add b 1) (Nat.shiftRight rem 80)
            else false := rfl
    rw [hstep, hble] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases heq : Nat.beq (Nat.land rem MASK80)
        (if isBot11IndepLoop b 10 then Nat.shiftLeft 1 79 else 0) with
    | false => rw [heq] at hchk; simp at hchk
    | true =>
      rw [heq] at hchk
      simp only [↓reduceIte] at hchk
      rw [Nat.beq_eq, land_mask80_eq_slot80_zero] at heq
      cases off with
      | zero =>
        rw [Nat.add_zero, heq]
        have h79 : Nat.shiftLeft 1 79 = 2 ^ 79 := by rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul]
        rw [h79]
      | succ o1 =>
        have hrec := ih (b + 1) (Nat.shiftRight rem 80) (by omega) (by omega)
          (by simpa [nat_add_eq] using hchk) o1 (by omega)
        have hshr : slot80 (Nat.shiftRight rem 80) o1 = slot80 rem (o1 + 1) := by
          change slot80 (Nat.shiftRight rem (80 * 1)) o1 = _
          rw [slot80_shr]; congr 1; omega
        rw [hshr] at hrec
        have ha : b + 1 + o1 = b + (o1 + 1) := by omega
        rwa [ha] at hrec

private lemma checkBotSignMask80_fuel4096 {M : Nat}
    (h : checkBotSignMask80 fuel4096 0 M = true) :
    checkBotSignMask80 (fuelOfNat 4096) 0 M = true := by
  rwa [← fuelOfNat_4096] at h

lemma slot80_BOT_INDEP_SIGN80_bmOf {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1) :
    slot80 BOT_INDEP_SIGN80 (bmOf x) = 2 ^ 79 := by
  have hbot_chk := checkBotSignMask80_fuel4096 (and_right_true x31GeomAndBase_valid)
  have h1 := checkBotSignMask80_sound_aux 4096 0 BOT_INDEP_SIGN80 (by omega) (by omega)
    hbot_chk (bmOf x) (by simpa using bmOf_lt x)
  rw [Nat.zero_add, isBot11IndepLoop_bmOf hindep 10 le_rfl] at h1
  simpa using h1

private lemma computeForbBot20_of_disj {tm bm : Nat}
    (hdisj : ∀ u < 20, ∀ b < 11,
      Nat.testBit tm u = true → Nat.testBit bm b = true →
      Nat.testBit (listGetDflt 0 x31NbPerm u) (20 + b) = false) :
    ∀ (f u acc : Nat),
      (∀ k < 11, Nat.testBit acc k = true → Nat.testBit bm k = false) →
      ∀ k < 11,
        Nat.testBit (computeForbBot20 (fuelOfNat f) u tm acc) k = true →
        Nat.testBit bm k = false := by
  intro f
  induction f with
  | zero => intro _ acc hacc k hk h; exact hacc k hk h
  | succ f ih =>
    intro u acc hacc k hk h
    have hstep :
        computeForbBot20 (fuelOfNat (f + 1)) u tm acc =
          if Bool.not (Nat.ble (Nat.add u 1) 20) then acc
          else
            let acc' :=
              if Nat.testBit tm u then
                Nat.lor acc (Nat.shiftRight (listGetDflt 0 x31NbPerm u) 20)
              else acc
            computeForbBot20 (fuelOfNat f) (Nat.add u 1) tm acc' := rfl
    rw [hstep] at h
    cases hble : Bool.not (Nat.ble (Nat.add u 1) 20) with
    | true =>
      rw [hble] at h; simp only [↓reduceIte] at h
      exact hacc k hk h
    | false =>
      rw [hble] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [bnot_false_iff, Nat.ble_eq, nat_add_eq] at hble
      have hu20 : u < 20 := by omega
      refine ih (Nat.add u 1) _ (fun b hb hacc' => ?_) k hk h
      cases htu : Nat.testBit tm u with
      | false =>
        rw [htu] at hacc'
        simp only [Bool.false_eq_true, ↓reduceIte] at hacc'
        exact hacc b hb hacc'
      | true =>
        rw [htu] at hacc'
        simp only [↓reduceIte, nat_lor_eq, nat_shr_eq, Nat.testBit_or,
          Nat.testBit_shiftRight, Bool.or_eq_true] at hacc'
        rcases hacc' with ha | hnb
        · exact hacc b hb ha
        · cases hbb : Nat.testBit bm b with
          | false => rfl
          | true =>
            have hf := hdisj u hu20 b hb htu hbb
            rw [hf] at hnb
            exact Bool.noConfusion hnb

private lemma slot80_swarStepMask {k : Nat} (hk : k < 11) {fb m bm : Nat}
    (hbm : bm < 2048)
    (hfb : Nat.testBit fb k = true → Nat.testBit bm k = false)
    (hm : slot80 m bm = 2 ^ 79) :
    slot80 (if Nat.beq (Nat.land fb (2 ^ k)) 0 then m else Nat.land m (swarWord k)) bm = 2 ^ 79 := by
  cases hbq : Nat.beq (Nat.land fb (2 ^ k)) 0 with
  | true => simp only [↓reduceIte, hm]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfb_k : Nat.testBit fb k = true := by
      cases ht : Nat.testBit fb k with
      | true => rfl
      | false =>
        have hz : Nat.land fb (2 ^ k) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [nat_land_eq, Nat.testBit_and, Nat.testBit_two_pow]
          by_cases hkj : k = j
          · subst hkj; simp [ht]
          · simp [hkj]
        rw [hz] at hbq; simp at hbq
    rw [slot80_land_swarWord hk, ite_true ⟨hbm, hfb hfb_k⟩, hm]

private def signMaskGoal (bm : Nat) (W : Nat) : Prop :=
  slot80 W bm = 2 ^ 79

private lemma signMaskGoal_strictNat {bm : Nat} {x : Nat} {k : Nat → Nat}
    (h : ∀ v : Nat, v = x → signMaskGoal bm (k v)) :
    signMaskGoal bm (strictNat x 0 k) :=
  h x rfl

private lemma slot80_swarStepMask_of_eq {k : Nat} (hk : k < 11) {fb m m' bitVal sw bm : Nat}
    (hm' : m' = if Nat.beq (Nat.land fb bitVal) 0 then m else Nat.land m sw)
    (hbit : bitVal = 2 ^ k) (hsw : sw = swarWord k)
    (hbm : bm < 2048)
    (hfb : Nat.testBit fb k = true → Nat.testBit bm k = false)
    (hm : slot80 m bm = 2 ^ 79) :
    slot80 m' bm = 2 ^ 79 := by
  rw [hm', hbit, hsw]
  exact slot80_swarStepMask hk hbm hfb hm

lemma slot80_mkSignMask80_bmOf {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1)
    {fb : Nat} (hfb_eq : fb = computeForbBot20 fuel20 0 (tmOf x) 0) :
    slot80 (mkSignMask80 fb) (bmOf x) = 2 ^ 79 := by
  have hdisj_tb : ∀ u < 20, ∀ b < 11,
      Nat.testBit (tmOf x) u = true → Nat.testBit (bmOf x) b = true →
      Nat.testBit (listGetDflt 0 x31NbPerm u) (20 + b) = false := by
    intro u hu b hb htu hbb
    rw [tmOf, testBit_packBits, decide_eq_true hu, Bool.true_and] at htu
    rw [bmOf, testBit_packBits, decide_eq_true hb, Bool.true_and] at hbb
    exact permBit_nbPerm_false hindep (by omega) (by omega) htu hbb
  have hdisj : ∀ k < 11, Nat.testBit fb k = true → Nat.testBit (bmOf x) k = false := by
    rw [hfb_eq, ← fuelOfNat_20]
    exact computeForbBot20_of_disj hdisj_tb 20 0 0 (fun _ _ h => by simp at h)
  have hbm := bmOf_lt x
  have h0 := slot80_BOT_INDEP_SIGN80_bmOf hindep
  change signMaskGoal (bmOf x) (mkSignMask80 fb)
  unfold mkSignMask80
  apply signMaskGoal_strictNat; intro m0 hm0
  have s0 := slot80_swarStepMask_of_eq (k := 0) (by omega) hm0 (by norm_num) rfl hbm (hdisj 0 (by omega)) h0
  apply signMaskGoal_strictNat; intro m1 hm1
  have s1 := slot80_swarStepMask_of_eq (k := 1) (by omega) hm1 (by norm_num) rfl hbm (hdisj 1 (by omega)) s0
  apply signMaskGoal_strictNat; intro m2 hm2
  have s2 := slot80_swarStepMask_of_eq (k := 2) (by omega) hm2 (by norm_num) rfl hbm (hdisj 2 (by omega)) s1
  apply signMaskGoal_strictNat; intro m3 hm3
  have s3 := slot80_swarStepMask_of_eq (k := 3) (by omega) hm3 (by norm_num) rfl hbm (hdisj 3 (by omega)) s2
  apply signMaskGoal_strictNat; intro m4 hm4
  have s4 := slot80_swarStepMask_of_eq (k := 4) (by omega) hm4 (by norm_num) rfl hbm (hdisj 4 (by omega)) s3
  apply signMaskGoal_strictNat; intro m5 hm5
  have s5 := slot80_swarStepMask_of_eq (k := 5) (by omega) hm5 (by norm_num) rfl hbm (hdisj 5 (by omega)) s4
  apply signMaskGoal_strictNat; intro m6 hm6
  have s6 := slot80_swarStepMask_of_eq (k := 6) (by omega) hm6 (by norm_num) rfl hbm (hdisj 6 (by omega)) s5
  apply signMaskGoal_strictNat; intro m7 hm7
  have s7 := slot80_swarStepMask_of_eq (k := 7) (by omega) hm7 (by norm_num) rfl hbm (hdisj 7 (by omega)) s6
  apply signMaskGoal_strictNat; intro m8 hm8
  have s8 := slot80_swarStepMask_of_eq (k := 8) (by omega) hm8 (by norm_num) rfl hbm (hdisj 8 (by omega)) s7
  apply signMaskGoal_strictNat; intro m9 hm9
  have s9 := slot80_swarStepMask_of_eq (k := 9) (by omega) hm9 (by norm_num) rfl hbm (hdisj 9 (by omega)) s8
  unfold signMaskGoal
  exact slot80_swarStepMask_of_eq (k := 10) (by omega)
    (rfl : (if Nat.beq (Nat.land fb 1024) 0 then m9 else Nat.land m9 SWAR80_10) = _)
    (by norm_num) rfl hbm (hdisj 10 (by omega)) s9

private lemma ite_true_eq_true {c r : Bool}
    (h : (if c then r else false) = true) : c = true ∧ r = true := by
  cases c with
  | false => simp at h
  | true => exact ⟨rfl, h⟩

private lemma pairNat_strictNat_any (pn : PairNat) (f : Nat → Nat → Nat) (m : Nat) (r : Bool) :
    PairNat.casesOn (motive := fun _ => Bool) pn
      (fun pSum nSum =>
        strictNat m false fun signMask =>
          if Nat.beq (Nat.land (f pSum nSum) signMask) signMask then r else false) =
    (if Nat.beq (Nat.land (f pn.a pn.b) m) m then r else false) := by
  cases pn
  rfl

private lemma sumSubRows80Loop_fuel512_eq (R : BlobTrie) (subCnt subPack : Nat) :
    sumSubRows80Loop R fuel512 subCnt subPack 0 0 =
      sumSubRows80Loop R (fuelOfNat 512) subCnt subPack 0 0 :=
  congrArg (fun f => sumSubRows80Loop R f subCnt subPack 0 0) fuelOfNat_512.symm

private lemma checkIndepRowRange_add1 {T : NatTrie} {R : BlobTrie}
    {startR endR : Nat} {rest : List Nat}
    (h : checkIndepRowRange T R (Nat.add startR 1) endR rest = true) :
    checkIndepRowRange T R (startR + 1) endR rest = true :=
  Eq.mp (congrArg (fun s => checkIndepRowRange T R s endR rest = true) (nat_add_eq startR 1)) h

private lemma sumSubRows80_fuel512_sound {rTrie : BlobTrie}
    (hwf : ∀ r < 2269, ∃ n blob, n ≤ 2048 ∧
      (∃ cnt, blobTrieGet12 rTrie r = .l cnt blob) ∧ ValidRowBlob n blob 0)
    {subCnt subPack : Nat}
    (hcnt : subCnt ≤ 255)
    (hidx_lt : ∀ idx ∈ decodeSubPack subCnt subPack, idx < 2269) :
    let pn := sumSubRows80Loop rTrie (fuelOfNat 512) subCnt subPack 0 0
    (∀ off < 2048, slot80 pn.a off ≤ 255 * 2 ^ 60 ∧ slot80 pn.b off ≤ 255 * 2 ^ 60) ∧
    (∀ off, 2048 ≤ off → slot80 pn.a off = 0 ∧ slot80 pn.b off = 0) ∧
    (∀ bmX < 2048,
      (zetaIter 11 (slot80 pn.a) bmX : Int) - (zetaIter 11 (slot80 pn.b) bmX : Int) =
        (zetaIter 11 (slot80 0) bmX : Int) - (zetaIter 11 (slot80 0) bmX : Int) +
          ((decodeSubPack subCnt subPack).map (fun r => rowTrieEvalZ rTrie r bmX)).sum) := by
  have h0_lo : ∀ off < 2048, slot80 0 off ≤ 0 * 2 ^ 60 ∧ slot80 0 off ≤ 0 * 2 ^ 60 :=
    fun off _ => by rw [slot80_zero]; exact ⟨le_rfl, le_rfl⟩
  have h0_hi : ∀ off, 2048 ≤ off → slot80 0 off = 0 ∧ slot80 0 off = 0 :=
    fun off _ => ⟨slot80_zero off, slot80_zero off⟩
  exact sumSubRows80Loop_sound rTrie hwf 512 subCnt subPack 0 0 0 (by omega) (by omega) hidx_lt h0_lo h0_hi

lemma checkIndepRowRange_sound {tTrie : NatTrie} {rTrie : BlobTrie}
    (hT_lt : ∀ {r : Nat}, r < 2269 → lookupTopMask20 tTrie r < 2 ^ 20)
    (hT_mono : ∀ {r1 r2 : Nat}, r1 < r2 → r2 < 2269 →
      lookupTopMask20 tTrie r1 < lookupTopMask20 tTrie r2)
    (hwf : ∀ r < 2269, ∃ n blob, n ≤ 2048 ∧
      (∃ cnt, blobTrieGet12 rTrie r = .l cnt blob) ∧ ValidRowBlob n blob 0)
    {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1) :
    ∀ (descs : List Nat) (startR endR : Nat),
      checkIndepRowRange tTrie rTrie startR endR descs = true →
      ∀ r0, startR ≤ r0 → r0 < endR →
        lookupTopMask20 tTrie r0 = tmOf x →
        0 ≤ ∑ r ∈ Finset.range 2269,
          if Nat.land (lookupTopMask20 tTrie r) (tmOf x) =
              lookupTopMask20 tTrie r then
            rowTrieEvalZ rTrie r (bmOf x)
          else 0 := by
  intro descs
  induction descs with
  | nil =>
    intro startR endR hchk r0 hge hlt _
    change Nat.beq startR endR = true at hchk
    have heq := Nat.beq_eq.mp hchk
    omega
  | cons desc rest ih =>
    intro startR endR hchk r0 hge hlt htm_eq
    let r := Nat.land desc 0xfff
    let subCnt := Nat.land (Nat.shiftRight desc 12) 0xff
    let fb := Nat.land (Nat.shiftRight desc 20) 0x7ff
    let subPack := Nat.shiftRight desc 31
    let tmR := lookupTopMask20 tTrie r
    let expCnt := Nat.shiftLeft 1 (popcount20 fuel20 tmR 0)
    have hstep :
        checkIndepRowRange tTrie rTrie startR endR (desc :: rest) =
          if Bool.not (Nat.beq r startR) || Bool.not (Nat.ble (Nat.add r 1) 2269) then false
          else if Bool.not (Nat.beq subCnt expCnt) then false
          else if Bool.not (Nat.beq fb (computeForbBot20 fuel20 0 tmR 0)) then false
          else if Bool.not (checkSubPackValid tTrie tmR fuel512 subCnt subPack 2269) then false
          else
            PairNat.casesOn (motive := fun _ => Bool)
              (sumSubRows80Loop rTrie fuel512 subCnt subPack 0 0)
              (fun pSum nSum =>
                let pZ := swarZeta80_11 pSum
                let nZ := swarZeta80_11 nSum
                let diff := Nat.sub (Nat.add pZ GUARD_ALL80) nZ
                strictNat (mkSignMask80 fb) false fun signMask =>
                  if Nat.beq (Nat.land diff signMask) signMask then
                    checkIndepRowRange tTrie rTrie (Nat.add startR 1) endR rest
                  else false) := rfl
    rw [hstep] at hchk
    rcases ite_false_eq_true hchk with ⟨hc1, hchk⟩
    rcases ite_false_eq_true hchk with ⟨hc2, hchk⟩
    rcases ite_false_eq_true hchk with ⟨hc3, hchk⟩
    rcases ite_false_eq_true hchk with ⟨hc4, hchk⟩
    simp only [Bool.or_eq_false_iff, bnot_false_iff, Nat.beq_eq, Nat.ble_eq,
      nat_add_eq] at hc1 hc2 hc3 hc4
    rw [pairNat_strictNat_any _
      (fun pSum nSum => Nat.sub (Nat.add (swarZeta80_11 pSum) GUARD_ALL80) (swarZeta80_11 nSum))] at hchk
    rcases ite_true_eq_true hchk with ⟨hdiff, hchk⟩
    by_cases hr0 : r0 = startR
    · subst hr0
      have hr_eq : r = r0 := hc1.1
      have htmR_eq : tmR = tmOf x := by dsimp only [tmR]; rw [hr_eq, htm_eq]
      have hsubCnt_le255 : subCnt ≤ 255 := by
        dsimp only [subCnt]
        have hm : (0xff : Nat) = 2 ^ 8 - 1 := by norm_num
        rw [nat_land_eq, hm, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hsub_all := subPack_sum_eq_all_subrows hT_lt hT_mono
        (fun r => rowTrieEvalZ rTrie r (bmOf x))
        (by rw [htmR_eq]; exact tmOf_lt x) (by omega) hc2 hc4
      have hidx_lt : ∀ idx ∈ decodeSubPack subCnt subPack, idx < 2269 := by
        have hc4' := checkSubPackValid_fuel512 hc4
        have hv := (checkSubPackValid_sound tTrie tmR 512 subCnt subPack 2269 (by omega) le_rfl hc4').2.2
        exact fun idx hmem => (hv idx hmem).1
      let pn := sumSubRows80Loop rTrie (fuelOfNat 512) subCnt subPack 0 0
      have hdiff' :
          Nat.beq (Nat.land (Nat.sub (Nat.add (swarZeta80_11 pn.a) GUARD_ALL80)
            (swarZeta80_11 pn.b)) (mkSignMask80 fb)) (mkSignMask80 fb) = true :=
        Eq.mp (congrArg (fun q : PairNat =>
          Nat.beq (Nat.land (Nat.sub (Nat.add (swarZeta80_11 q.a) GUARD_ALL80)
            (swarZeta80_11 q.b)) (mkSignMask80 fb)) (mkSignMask80 fb) = true)
          (sumSubRows80Loop_fuel512_eq rTrie subCnt subPack)) hdiff
      rcases sumSubRows80_fuel512_sound hwf hsubCnt_le255 hidx_lt with ⟨hsum_lo, hsum_hi, hsum_ev⟩
      rcases swarZeta80_11_sound pn.a (slot80 pn.a)
        (fun o ho => ⟨rfl, (hsum_lo o ho).1⟩) (fun o ho => (hsum_hi o ho).1) with ⟨hpZ_lo, hpZ_hi⟩
      rcases swarZeta80_11_sound pn.b (slot80 pn.b)
        (fun o ho => ⟨rfl, (hsum_lo o ho).2⟩) (fun o ho => (hsum_hi o ho).2) with ⟨hnZ_lo, hnZ_hi⟩
      have hsign : slot80 (mkSignMask80 fb) (bmOf x) = 2 ^ 79 :=
        slot80_mkSignMask80_bmOf hindep (by rw [hc3, htmR_eq])
      have hle_z : slot80 (swarZeta80_11 pn.b) (bmOf x) ≤ slot80 (swarZeta80_11 pn.a) (bmOf x) :=
        guarded_diff_nonneg (bmOf_lt x)
          (fun o ho => by rw [(hpZ_lo o ho).1]; exact (hpZ_lo o ho).2)
          (fun o ho => by rw [(hnZ_lo o ho).1]; exact (hnZ_lo o ho).2)
          hpZ_hi hnZ_hi hsign hdiff'
      rw [(hpZ_lo (bmOf x) (bmOf_lt x)).1, (hnZ_lo (bmOf x) (bmOf_lt x)).1] at hle_z
      dsimp only [pn] at hle_z
      have hev_bm := hsum_ev (bmOf x) (bmOf_lt x)
      have hz0 : slot80 0 = fun _ => 0 := by funext o; exact slot80_zero o
      rw [hz0, zetaIter_zero] at hev_bm
      rw [← htmR_eq, ← hsub_all]
      omega
    · have hchk' : checkIndepRowRange tTrie rTrie (startR + 1) endR rest = true :=
        checkIndepRowRange_add1 hchk
      exact ih (startR + 1) endR hchk' r0 (by omega) hlt htm_eq

lemma all_indep_rows_nonneg {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1)
    {r0 : Nat} (hr0 : r0 < 2269)
    (htm_eq : lookupTopMask20 x31TopMaskTrie r0 = tmOf x) :
    0 ≤ ∑ r ∈ Finset.range 2269,
      if Nat.land (lookupTopMask20 x31TopMaskTrie r) (tmOf x) =
          lookupTopMask20 x31TopMaskTrie r then
        rowEvalZ r (bmOf x)
      else 0 := by
  have hwf : ∀ r < 2269, ∃ n blob, n ≤ 2048 ∧
      (∃ cnt, blobTrieGet12 x31RowTrie r = .l cnt blob) ∧ ValidRowBlob n blob 0 :=
    fun _ h => all_rows_wellFormed h
  have hrun := checkIndepRowRange_sound (tTrie := x31TopMaskTrie) (rTrie := x31RowTrie)
    (fun h => lookupTopMask20_lt_pow20 h) (fun h1 h2 => lookupTopMask20_strictMono h1 h2)
    hwf hindep
  change 0 ≤ ∑ r ∈ Finset.range 2269,
      if Nat.land (lookupTopMask20 x31TopMaskTrie r) (tmOf x) =
          lookupTopMask20 x31TopMaskTrie r then
        rowTrieEvalZ x31RowTrie r (bmOf x)
      else 0
  by_cases c1 : r0 < 142
  · exact hrun indepRowsAlpha 0 142 x31IndepBandAlpha_valid r0 (by omega) c1 htm_eq
  · by_cases c2 : r0 < 284
    · exact hrun indepRowsBeta 142 284 x31IndepBandBeta_valid r0 (by omega) c2 htm_eq
    · by_cases c3 : r0 < 426
      · exact hrun indepRowsGamma 284 426 x31IndepBandGamma_valid r0 (by omega) c3 htm_eq
      · by_cases c4 : r0 < 568
        · exact hrun indepRowsDelta 426 568 x31IndepBandDelta_valid r0 (by omega) c4 htm_eq
        · by_cases c5 : r0 < 710
          · exact hrun indepRowsEpsilon 568 710 x31IndepBandEpsilon_valid r0 (by omega) c5 htm_eq
          · by_cases c6 : r0 < 852
            · exact hrun indepRowsZeta 710 852 x31IndepBandZeta_valid r0 (by omega) c6 htm_eq
            · by_cases c7 : r0 < 994
              · exact hrun indepRowsEta 852 994 x31IndepBandEta_valid r0 (by omega) c7 htm_eq
              · by_cases c8 : r0 < 1136
                · exact hrun indepRowsTheta 994 1136 x31IndepBandTheta_valid r0 (by omega) c8 htm_eq
                · by_cases c9 : r0 < 1278
                  · exact hrun indepRowsIota 1136 1278 x31IndepBandIota_valid r0 (by omega) c9 htm_eq
                  · by_cases c10 : r0 < 1420
                    · exact hrun indepRowsKappa 1278 1420 x31IndepBandKappa_valid r0 (by omega) c10 htm_eq
                    · by_cases c11 : r0 < 1562
                      · exact hrun indepRowsLambda 1420 1562 x31IndepBandLambda_valid r0 (by omega) c11 htm_eq
                      · by_cases c12 : r0 < 1704
                        · exact hrun indepRowsMu 1562 1704 x31IndepBandMu_valid r0 (by omega) c12 htm_eq
                        · by_cases c13 : r0 < 1846
                          · exact hrun indepRowsNu 1704 1846 x31IndepBandNu_valid r0 (by omega) c13 htm_eq
                          · by_cases c14 : r0 < 1988
                            · exact hrun indepRowsXi 1846 1988 x31IndepBandXi_valid r0 (by omega) c14 htm_eq
                            · by_cases c15 : r0 < 2130
                              · exact hrun indepRowsOmicron 1988 2130 x31IndepBandOmicron_valid r0 (by omega) c15 htm_eq
                              · exact hrun indepRowsPi 2130 2269 x31IndepBandPi_valid r0 (by omega) hr0 htm_eq

/-! #### Top-20 Independent-Set DFS Completeness (`checkTop20SortedDFS`) -/

private lemma checkTop20SortedDFS_mono (tTrie : NatTrie) :
    ∀ (f bitPos cur forb idx0 idxEnd : Nat),
      checkTop20SortedDFS tTrie (fuelOfNat f) bitPos cur forb idx0 = some idxEnd →
      idx0 ≤ idxEnd := by
  intro f
  induction f with
  | zero =>
    intro _ cur forb idx0 idxEnd hchk
    change (if _ then some (Nat.add idx0 1) else none) = some idxEnd at hchk
    split at hchk
    · simp only [Option.some.injEq, nat_add_eq] at hchk; omega
    · simp at hchk
  | succ f ih =>
    intro bitPos cur forb idx0 idxEnd hchk
    let v := Nat.sub bitPos 1
    have hstep :
        checkTop20SortedDFS tTrie (fuelOfNat (f + 1)) bitPos cur forb idx0 =
          Option.casesOn (motive := fun _ => Option Nat)
            (checkTop20SortedDFS tTrie (fuelOfNat f) v cur forb idx0)
            none
            (fun idx1 =>
              if Nat.testBit forb v then some idx1
              else
                let nbv := Nat.land (listGetDflt 0 x31NbPerm v) 0xfffff
                checkTop20SortedDFS tTrie (fuelOfNat f) v
                  (Nat.lor cur (Nat.shiftLeft 1 v)) (Nat.lor forb nbv) idx1) := rfl
    rw [hstep] at hchk
    cases h1 : checkTop20SortedDFS tTrie (fuelOfNat f) v cur forb idx0 with
    | none => rw [h1] at hchk; simp at hchk
    | some idx1 =>
      rw [h1] at hchk
      dsimp only at hchk
      have hle1 := ih v cur forb idx0 idx1 h1
      cases hfb : Nat.testBit forb v with
      | true =>
        rw [hfb] at hchk; simp only [↓reduceIte, Option.some.injEq] at hchk
        omega
      | false =>
        rw [hfb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        exact le_trans hle1 (ih v _ _ idx1 idxEnd hchk)

lemma checkTop20SortedDFS_complete {tTrie : NatTrie} {tm : Nat}
    (htm_indep : ∀ u < 20, ∀ w < 20,
      Nat.testBit tm u = true → Nat.testBit tm w = true →
      Nat.testBit (listGetDflt 0 x31NbPerm u) w = false) :
    ∀ (f cur forb idx0 idxEnd : Nat),
      f ≤ 20 →
      (∀ j < f, Nat.testBit cur j = false) →
      (∀ j, f ≤ j → Nat.testBit tm j = Nat.testBit cur j) →
      (∀ w < 20, Nat.testBit forb w = true → Nat.testBit tm w = false) →
      checkTop20SortedDFS tTrie (fuelOfNat f) f cur forb idx0 = some idxEnd →
      ∃ r, idx0 ≤ r ∧ r < idxEnd ∧ lookupTopMask20 tTrie r = tm := by
  intro f
  induction f with
  | zero =>
    intro cur forb idx0 idxEnd _ _ hhi _ hchk
    have htm_cur : tm = cur := by
      apply Nat.eq_of_testBit_eq
      intro j; exact hhi j (Nat.zero_le j)
    change (if (Nat.beq (Nat.land cur forb) 0 && Nat.ble (Nat.add idx0 1) 2269 &&
        Nat.beq (lookupTopMask20 tTrie idx0) cur) then
        some (Nat.add idx0 1) else none) = some idxEnd at hchk
    cases hc : (Nat.beq (Nat.land cur forb) 0 && Nat.ble (Nat.add idx0 1) 2269 &&
        Nat.beq (lookupTopMask20 tTrie idx0) cur) with
    | false => rw [hc] at hchk; simp at hchk
    | true =>
      rw [hc] at hchk
      simp only [↓reduceIte, Option.some.injEq, nat_add_eq] at hchk
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      exact ⟨idx0, le_rfl, by omega, by rw [hc.2, htm_cur]⟩
  | succ f ih =>
    intro cur forb idx0 idxEnd hf hcur_lo hhi hforb hchk
    have hstep :
        checkTop20SortedDFS tTrie (fuelOfNat (f + 1)) (f + 1) cur forb idx0 =
          Option.casesOn (motive := fun _ => Option Nat)
            (checkTop20SortedDFS tTrie (fuelOfNat f) f cur forb idx0)
            none
            (fun idx1 =>
              if Nat.testBit forb f then some idx1
              else
                let nbv := Nat.land (listGetDflt 0 x31NbPerm f) 0xfffff
                checkTop20SortedDFS tTrie (fuelOfNat f) f
                  (Nat.lor cur (Nat.shiftLeft 1 f)) (Nat.lor forb nbv) idx1) := rfl
    rw [hstep] at hchk
    cases h1 : checkTop20SortedDFS tTrie (fuelOfNat f) f cur forb idx0 with
    | none => rw [h1] at hchk; simp at hchk
    | some idx1 =>
      rw [h1] at hchk
      dsimp only at hchk
      have hle01 : idx0 ≤ idx1 := checkTop20SortedDFS_mono tTrie f f cur forb idx0 idx1 h1
      cases htm_f : Nat.testBit tm f with
      | false =>
        have hhi' : ∀ j, f ≤ j → Nat.testBit tm j = Nat.testBit cur j := by
          intro j hj
          by_cases hjf : j = f
          · subst hjf; rw [htm_f, hcur_lo j (Nat.lt_succ_self j)]
          · exact hhi j (by omega)
        rcases ih cur forb idx0 idx1 (by omega) (fun j hj => hcur_lo j (by omega))
          hhi' hforb h1 with ⟨r, hr_lo, hr_hi, hr_eq⟩
        have h1_end : idx1 ≤ idxEnd := by
          cases hfb : Nat.testBit forb f with
          | true =>
            rw [hfb] at hchk; simp only [↓reduceIte, Option.some.injEq] at hchk; omega
          | false =>
            rw [hfb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            exact checkTop20SortedDFS_mono tTrie f f _ _ idx1 idxEnd hchk
        exact ⟨r, hr_lo, lt_of_lt_of_le hr_hi h1_end, hr_eq⟩
      | true =>
        have hfb_f : Nat.testBit forb f = false := by
          cases hfb : Nat.testBit forb f with
          | false => rfl
          | true =>
            have hf0 := hforb f (by omega) hfb
            rw [htm_f] at hf0; exact Bool.noConfusion hf0
        rw [hfb_f] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        let cur' := Nat.lor cur (Nat.shiftLeft 1 f)
        let nbv := Nat.land (listGetDflt 0 x31NbPerm f) 0xfffff
        let forb' := Nat.lor forb nbv
        have hcur'_lo : ∀ j < f, Nat.testBit cur' j = false := by
          intro j hj
          dsimp only [cur']
          rw [nat_lor_eq, nat_shl_eq, Nat.testBit_or, hcur_lo j (by omega), Bool.false_or,
            Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false (by omega)]
        have hhi' : ∀ j, f ≤ j → Nat.testBit tm j = Nat.testBit cur' j := by
          intro j hj
          dsimp only [cur']
          rw [nat_lor_eq, nat_shl_eq, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow]
          by_cases hjf : j = f
          · subst hjf; simp [htm_f]
          · simp only [decide_eq_false (by omega : ¬ (f = j)), Bool.or_false]
            exact hhi j (by omega)
        have hforb' : ∀ w < 20, Nat.testBit forb' w = true → Nat.testBit tm w = false := by
          intro w hw hfw
          dsimp only [forb', nbv] at hfw
          rw [nat_lor_eq, nat_land_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
            Bool.and_eq_true] at hfw
          rcases hfw with hfb_w | ⟨hnb_w, _⟩
          · exact hforb w hw hfb_w
          · cases htw : Nat.testBit tm w with
            | false => rfl
            | true =>
              have hf0 := htm_indep f (by omega) w hw htm_f htw
              rw [hf0] at hnb_w; exact Bool.noConfusion hnb_w
        rcases ih cur' forb' idx1 idxEnd (by omega) hcur'_lo hhi' hforb' hchk with
          ⟨r, hr_lo, hr_hi, hr_eq⟩
        exact ⟨r, le_trans hle01 hr_lo, hr_hi, hr_eq⟩

private lemma checkTop20SortedDFS_fuel20 {T : NatTrie}
    (h : decide (checkTop20SortedDFS T fuel20 20 0 0 0 = some 2269) = true) :
    checkTop20SortedDFS T (fuelOfNat 20) 20 0 0 0 = some 2269 := by
  have h1 : checkTop20SortedDFS T fuel20 20 0 0 0 = some 2269 := of_decide_eq_true h
  rwa [← fuelOfNat_20] at h1

theorem exists_row_eq_tmOf {x : Fin 31 → Bool}
    (hindep : ∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1) :
    ∃ r0 < 2269, lookupTopMask20 x31TopMaskTrie r0 = tmOf x := by
  have hdfs := checkTop20SortedDFS_fuel20 (and_right_true (and_left_true x31GeomAndBase_valid))
  have htm_indep : ∀ u < 20, ∀ w < 20,
      Nat.testBit (tmOf x) u = true → Nat.testBit (tmOf x) w = true →
      Nat.testBit (listGetDflt 0 x31NbPerm u) w = false := by
    intro u hu w hw htu htw
    rw [tmOf, testBit_packBits, decide_eq_true hu, Bool.true_and] at htu
    rw [tmOf, testBit_packBits, decide_eq_true hw, Bool.true_and] at htw
    exact permBit_nbPerm_false hindep (by omega) (by omega) htu htw
  rcases checkTop20SortedDFS_complete htm_indep 20 0 0 0 2269 le_rfl
    (fun _ _ => Nat.zero_testBit _)
    (fun j hj => by
      have hpow : 2 ^ 20 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tmOf_lt x) hpow), Nat.zero_testBit])
    (fun _ _ h => by simp at h) hdfs with ⟨r0, _, hr0_lt, hr0_eq⟩
  exact ⟨r0, hr0_lt, hr0_eq⟩

theorem x31_indep_nonneg :
    ∀ x : Fin 31 → Bool,
      (∀ i j : Fin 31, x i = true → x j = true → ‖x31Pts j - x31Pts i‖ ^ 2 ≠ 1) →
      0 ≤ (3044 : ℝ) / 12500 +
        (∑ i : Fin 31, if x i then x31Lam i else 0) +
        (∑ i : Fin 31, ∑ j : Fin 31, if x i && x j then x31U i j else 0) +
        (x31Congs.map fun c =>
          c.weight *
            ((∏ a : Fin c.arity, if x (c.idxI a) then (1 : ℝ) else 0) -
             (∏ a : Fin c.arity, if x (c.idxJ a) then (1 : ℝ) else 0))).sum := by
  intro x hindep
  rcases exists_row_eq_tmOf hindep with ⟨r0, hr0_lt, hr0_eq⟩
  have hrow_nn : (0 : Int) ≤ ∑ r ∈ Finset.range 2269,
      if Nat.land (lookupTopMask20 x31TopMaskTrie r) (tmOf x) =
          lookupTopMask20 x31TopMaskTrie r then
        rowEvalZ r (bmOf x)
      else 0 := all_indep_rows_nonneg hindep hr0_lt hr0_eq
  have hscaled := scaled_indep_poly_eq_slot_sum x
  rw [slot_sum_eq_row_sum x] at hscaled
  have hcast_nn : (0 : ℝ) ≤
      (((∑ r ∈ Finset.range 2269,
          if Nat.land (lookupTopMask20 x31TopMaskTrie r) (tmOf x) =
              lookupTopMask20 x31TopMaskTrie r then
            rowEvalZ r (bmOf x)
          else 0) : Int) : ℝ) := by exact_mod_cast hrow_nn
  rw [← hscaled] at hcast_nn
  have hpos : (0 : ℝ) < 3125 * 17592186044416 := by norm_num
  exact nonneg_of_mul_nonneg_right hcast_nn hpos

/-- The certified 31-point planar Ambrus–congruence certificate `X₃₁` establishing
`m₁(ℝ²) ≤ 3044 / 12500 = 761 / 3125 = 0.24352`. -/
def x31Cert : AmbrusBooleanCert where
  N := 31
  pts := x31Pts
  bound := 3044 / 12500
  bound_nonneg := by norm_num
  psi0 := (x31Psi0Num : ℝ) / 17592186044416
  lam := x31Lam
  u := x31U
  congs := x31Congs
  cuts := []
  congs_valid := x31Congs_valid
  indep_nonneg := x31_indep_nonneg

theorem x31Cert_profile_eq (t : ℝ) :
    x31Cert.profile t = 1 + radialExcess2D t / 17592186044416 := by
  unfold AmbrusBooleanCert.profile x31Cert
  dsimp only
  rw [List.map_nil, List.sum_nil, sub_zero]
  exact x31_radial_profile_identity t

theorem one_le_x31Cert_profile : ∀ t : ℝ, 0 ≤ t → 1 ≤ x31Cert.profile t := by
  intro t ht
  rw [x31Cert_profile_eq t]
  have hex : 0 ≤ radialExcess2D t := radialExcess2D_nonneg t ht
  linarith

end

end TruthMines.UnitDistanceDensity2D
