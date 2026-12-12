import TruthMines.UnitDistanceDensity2D.SpectralDual
import TruthMines.UnitDistanceDensity2D.GraphCertificateCheck
import TruthMines.UnitDistanceDensity2D.ProfileSoundness

/-!
# Soundness of the Pure-Kernel Algebraic, Slot-Band, and SWAR Subset-Zeta Graph Verifier for `X₃₁`

Bridges the pure-kernel `decide +kernel` theorems in `GraphCertificateCheck.lean` and
`Congruence*Data.lean` to an `AmbrusBooleanCert` over `ℝ²` (`N = 31`, `bound = 3044 / 12500`),
and identifies `x31Cert.profile t` with `1 + radialExcess2D t / 2^44`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

/-! ### 1. Core `Nat` Normalization, `Fuel` Indexing, and 80-Bit Slot (`slot80`) Algebra -/

private lemma nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_land_def (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_def (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_shl_def (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_def (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private lemma bnot_eq_false (b : Bool) : ((!b) = false) ↔ (b = true) := by
  cases b <;> simp

private lemma ite_false_left_eq_true {c rest : Bool}
    (h : (if c then false else rest) = true) : c = false ∧ rest = true := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, by simpa using h⟩

private lemma ite_none_left_eq_some {α : Type} {c : Bool} {rest : Option α} {v : α}
    (h : (if c then none else rest) = some v) : c = false ∧ rest = some v := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, by simpa using h⟩

def fuelOfNat : Nat → Fuel
  | 0 => .zero
  | n + 1 => .succ (fuelOfNat n)

lemma fuelOfNat_10 : fuelOfNat 10 = fuel10 := rfl
lemma fuelOfNat_16 : fuelOfNat 16 = fuel16 := rfl
lemma fuelOfNat_20 : fuelOfNat 20 = fuel20 := rfl
lemma fuelOfNat_64 : fuelOfNat 64 = fuel64 := rfl
lemma fuelOfNat_512 : fuelOfNat 512 = fuel512 := rfl
lemma fuelOfNat_2048 : fuelOfNat 2048 = fuel2048 := rfl
lemma fuelOfNat_4096 : fuelOfNat 4096 = fuel4096 := rfl

/-- Extracts the `off`-th 80-bit unsigned lane of a packed `Nat` word `W`. -/
def slot80 (W off : Nat) : Nat :=
  (W / 2 ^ (80 * off)) % 2 ^ 80

theorem slot80_zero (off : Nat) : slot80 0 off = 0 := by
  simp [slot80]

theorem slot80_lt (W off : Nat) : slot80 W off < 2 ^ 80 :=
  Nat.mod_lt _ (by positivity)

theorem slot80_zero_idx (W : Nat) : slot80 W 0 = W % 2 ^ 80 := by
  simp [slot80]

theorem slot80_succ (W off : Nat) : slot80 W (off + 1) = slot80 (W / 2 ^ 80) off := by
  unfold slot80
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  ring_nf

theorem testBit_slot80 (W off i : Nat) :
    Nat.testBit (slot80 W off) i = (decide (i < 80) && Nat.testBit W (80 * off + i)) := by
  unfold slot80
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i (80 * off)]

private lemma testBit_mask80 (i : Nat) : Nat.testBit MASK80 i = decide (i < 80) := by
  have hm : MASK80 = 2 ^ 80 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]

theorem slot80_eq_land_shr (W off : Nat) :
    slot80 W off = Nat.land (Nat.shiftRight W (80 * off)) MASK80 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slot80, nat_land_def, nat_shr_def, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_mask80, Bool.and_comm]

theorem land_mask80_eq_slot80_zero (W : Nat) : Nat.land W MASK80 = slot80 W 0 := by
  have h := slot80_eq_land_shr W 0
  simpa [nat_shr_def] using h.symm

theorem shr80_eq_div (W : Nat) : Nat.shiftRight W 80 = W / 2 ^ 80 := by
  rw [nat_shr_def, Nat.shiftRight_eq_div_pow]

theorem slot80_shr (W d off : Nat) :
    slot80 (Nat.shiftRight W (80 * d)) off = slot80 W (d + off) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_slot80, testBit_slot80, nat_shr_def, Nat.testBit_shiftRight]
  congr 2
  ring

theorem slot80_shl (W d off : Nat) :
    slot80 (Nat.shiftLeft W (80 * d)) off = if off < d then 0 else slot80 W (off - d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hlt : off < d
  · simp only [hlt, ↓reduceIte, Nat.zero_testBit, testBit_slot80, nat_shl_def]
    by_cases hi : i < 80
    · have hge : ¬ (80 * d ≤ 80 * off + i) := by omega
      simp [hi, Nat.testBit_shiftLeft, hge]
    · simp [hi]
  · simp only [hlt, ↓reduceIte, testBit_slot80, nat_shl_def]
    by_cases hi : i < 80
    · have hle : 80 * d ≤ 80 * off + i := by omega
      have hsub : 80 * off + i - 80 * d = 80 * (off - d) + i := by omega
      simp [hi, Nat.testBit_shiftLeft, hle, hsub]
    · simp [hi]

theorem slot80_shl_single {wt : Nat} (hwt : wt < 2 ^ 80) (j off : Nat) :
    slot80 (Nat.shiftLeft wt (80 * j)) off = if off = j then wt else 0 := by
  rw [slot80_shl]
  by_cases hlt : off < j
  · have hne : off ≠ j := by omega
    simp [hlt, hne]
  · by_cases heq : off = j
    · subst heq
      simp only [hlt, ↓reduceIte, Nat.sub_self, slot80_zero_idx]
      exact Nat.mod_eq_of_lt hwt
    · have hpow : 2 ^ 80 ≤ 2 ^ (80 * (off - j)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hdiv : wt / 2 ^ (80 * (off - j)) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hwt hpow)
      simp [hlt, heq, slot80, hdiv]

theorem slot80_land (W1 W2 off : Nat) :
    slot80 (Nat.land W1 W2) off = Nat.land (slot80 W1 off) (slot80 W2 off) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [nat_land_def, Nat.testBit_and, testBit_slot80]
  cases decide (i < 80) <;> simp

theorem slot80_lor (W1 W2 off : Nat) :
    slot80 (Nat.lor W1 W2) off = Nat.lor (slot80 W1 off) (slot80 W2 off) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [nat_lor_def, Nat.testBit_or, testBit_slot80]
  cases decide (i < 80) <;> simp

/-- Carry-free multi-lane addition across all 80-bit slots. -/
theorem slot80_add {W1 W2 : Nat}
    (h : ∀ off : Nat, slot80 W1 off + slot80 W2 off < 2 ^ 80) (off : Nat) :
    slot80 (W1 + W2) off = slot80 W1 off + slot80 W2 off := by
  induction off generalizing W1 W2 with
  | zero =>
    have h0 := h 0
    simp only [slot80_zero_idx] at h0 ⊢
    have hdecomp : W1 + W2 = (W1 % 2 ^ 80 + W2 % 2 ^ 80) + 2 ^ 80 * (W1 / 2 ^ 80 + W2 / 2 ^ 80) := by
      have h1 := Nat.div_add_mod W1 (2 ^ 80)
      have h2 := Nat.div_add_mod W2 (2 ^ 80)
      omega
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    have h0 := h 0
    simp only [slot80_zero_idx] at h0
    have hdiv : (W1 + W2) / 2 ^ 80 = W1 / 2 ^ 80 + W2 / 2 ^ 80 := by
      have hdecomp : W1 + W2 = (W1 % 2 ^ 80 + W2 % 2 ^ 80) + 2 ^ 80 * (W1 / 2 ^ 80 + W2 / 2 ^ 80) := by
        have h1 := Nat.div_add_mod W1 (2 ^ 80)
        have h2 := Nat.div_add_mod W2 (2 ^ 80)
        omega
      rw [hdecomp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
    rw [slot80_succ, hdiv, ih (fun m => by rw [← slot80_succ, ← slot80_succ]; exact h (m + 1)),
      ← slot80_succ, ← slot80_succ]

theorem le_of_forall_slot80_le :
    ∀ {C A : Nat}, (∀ off : Nat, slot80 C off ≤ slot80 A off) → C ≤ A := by
  intro C A
  generalize hS : A + C = S
  induction S using Nat.strong_induction_on generalizing A C with
  | h S ih =>
    intro hle
    by_cases hsmall : A < 2 ^ 80 ∧ C < 2 ^ 80
    · have h0 := hle 0
      rw [slot80_zero_idx, slot80_zero_idx, Nat.mod_eq_of_lt hsmall.2,
        Nat.mod_eq_of_lt hsmall.1] at h0
      exact h0
    · have hltS : A / 2 ^ 80 + C / 2 ^ 80 < S := by
        have hB : 2 ≤ 2 ^ 80 := by decide
        omega
      have hdiv_le : C / 2 ^ 80 ≤ A / 2 ^ 80 :=
        ih (A / 2 ^ 80 + C / 2 ^ 80) hltS rfl (fun off => by
          rw [← slot80_succ, ← slot80_succ]; exact hle (off + 1))
      have h0 : C % 2 ^ 80 ≤ A % 2 ^ 80 := by
        have hle0 := hle 0
        rwa [slot80_zero_idx, slot80_zero_idx] at hle0
      have h1 := Nat.div_add_mod C (2 ^ 80)
      have h2 := Nat.div_add_mod A (2 ^ 80)
      have hmul : 2 ^ 80 * (C / 2 ^ 80) ≤ 2 ^ 80 * (A / 2 ^ 80) :=
        Nat.mul_le_mul_left _ hdiv_le
      omega

/-- Borrow-free multi-lane subtraction across all 80-bit slots. -/
theorem slot80_sub {A C : Nat}
    (h : ∀ off : Nat, slot80 C off ≤ slot80 A off) (off : Nat) :
    slot80 (A - C) off = slot80 A off - slot80 C off := by
  induction off generalizing A C with
  | zero =>
    have h0 : C % 2 ^ 80 ≤ A % 2 ^ 80 := by
      have hle0 := h 0
      rwa [slot80_zero_idx, slot80_zero_idx] at hle0
    have hdiv_le : C / 2 ^ 80 ≤ A / 2 ^ 80 :=
      le_of_forall_slot80_le (fun m => by rw [← slot80_succ, ← slot80_succ]; exact h (m + 1))
    have hsub : A - C = (A % 2 ^ 80 - C % 2 ^ 80) + 2 ^ 80 * (A / 2 ^ 80 - C / 2 ^ 80) := by
      have h1 := Nat.div_add_mod C (2 ^ 80)
      have h2 := Nat.div_add_mod A (2 ^ 80)
      have hmul : 2 ^ 80 * (C / 2 ^ 80) ≤ 2 ^ 80 * (A / 2 ^ 80) :=
        Nat.mul_le_mul_left _ hdiv_le
      have hrem : A % 2 ^ 80 < 2 ^ 80 := Nat.mod_lt _ (by positivity)
      omega
    have hlt : A % 2 ^ 80 - C % 2 ^ 80 < 2 ^ 80 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by positivity))
    simp only [slot80_zero_idx]
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  | succ k ih =>
    have h0 : C % 2 ^ 80 ≤ A % 2 ^ 80 := by
      have hle0 := h 0
      rwa [slot80_zero_idx, slot80_zero_idx] at hle0
    have hdiv_le : C / 2 ^ 80 ≤ A / 2 ^ 80 :=
      le_of_forall_slot80_le (fun m => by rw [← slot80_succ, ← slot80_succ]; exact h (m + 1))
    have hsub : A - C = (A % 2 ^ 80 - C % 2 ^ 80) + 2 ^ 80 * (A / 2 ^ 80 - C / 2 ^ 80) := by
      have h1 := Nat.div_add_mod C (2 ^ 80)
      have h2 := Nat.div_add_mod A (2 ^ 80)
      have hmul : 2 ^ 80 * (C / 2 ^ 80) ≤ 2 ^ 80 * (A / 2 ^ 80) :=
        Nat.mul_le_mul_left _ hdiv_le
      omega
    have hlt : A % 2 ^ 80 - C % 2 ^ 80 < 2 ^ 80 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by positivity))
    have hdiv : (A - C) / 2 ^ 80 = A / 2 ^ 80 - C / 2 ^ 80 := by
      rw [hsub, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    rw [slot80_succ, hdiv, ih (fun m => by rw [← slot80_succ, ← slot80_succ]; exact h (m + 1)),
      ← slot80_succ, ← slot80_succ]

theorem eq_zero_of_forall_slot80_zero :
    ∀ {W : Nat}, (∀ off : Nat, slot80 W off = 0) → W = 0 := by
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro hz
    by_cases h0 : W = 0
    · exact h0
    · have hrem : W % 2 ^ 80 = 0 := by
        have hz0 := hz 0
        rwa [slot80_zero_idx] at hz0
      have hlt : W / 2 ^ 80 < W := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hdiv0 : W / 2 ^ 80 = 0 :=
        ih (W / 2 ^ 80) hlt (fun m => by rw [← slot80_succ]; exact hz (m + 1))
      have h1 := Nat.div_add_mod W (2 ^ 80)
      omega

attribute [irreducible] slot80

/-! ### 2. Auxiliary Pure-Kernel Structural Invariants (`decide +kernel`) -/

def x31AllCongBlobs : List (Nat × Nat) :=
  List.append smallTuplesAllBlobs
    (List.append quintuplesAllBlobs
      (List.append sextuplesAllBlobs largeTuplesAllBlobs))

def repSlots80 : Nat → Nat → Nat → Nat
  | 0, _, w => w
  | m + 1, span, w =>
    strictNat (Nat.lor w (Nat.shiftLeft w (Nat.mul 80 span))) 0 fun w' =>
      strictNat (Nat.mul 2 span) 0 fun span' =>
        repSlots80 m span' w'

def buildSwar80 (k : Nat) : Nat :=
  strictNat (repSlots80 k 1 MASK80) 0 fun blk =>
    repSlots80 (Nat.sub 10 k) (Nat.shiftLeft 1 (Nat.add k 1)) blk

def buildGuard80 : Nat :=
  repSlots80 11 1 (Nat.shiftLeft 1 79)

noncomputable def checkCongBlobMag16 : Fuel → Nat → Nat → Bool :=
  Fuel.rec
    (fun _ _ => true)
    (fun _ ih rem blob =>
      if Nat.beq rem 0 then true
      else
        let mag := Nat.land (Nat.shiftRight blob 105) MASK55
        if Nat.ble mag 0x100000000000 then
          strictNat (Nat.sub rem 1) false fun rem1 =>
            strictNat (Nat.shiftRight blob 192) false fun blob1 =>
              ih rem1 blob1
        else false)

noncomputable def checkCongListMeta (L : List (Nat × Nat)) (tot0 : Nat) : Bool :=
  List.rec
    (fun tot => Nat.ble tot 25000)
    (fun hd _ ih tot =>
      Prod.casesOn (motive := fun _ => Bool) hd fun cnt blob =>
        if !(Nat.ble cnt 16) then false
        else if !(checkCongBlobMag16 fuel16 cnt blob) then false
        else strictNat (Nat.add tot cnt) false fun tot1 => ih tot1)
    L tot0

def checkTop20Mono : Nat → Bool
  | 0 => Nat.ble (Nat.add (lookupTopMask20 x31TopMaskTrie 2268) 1) 0x100000
  | k + 1 =>
    if Nat.ble (Nat.add (lookupTopMask20 x31TopMaskTrie k) 1)
        (lookupTopMask20 x31TopMaskTrie (Nat.add k 1)) then
      checkTop20Mono k
    else false

def checkExpChunksMeta (L : List (Nat × Nat)) (acc0 target : Nat) : Bool :=
  List.rec
    (fun acc => Nat.beq acc target)
    (fun hd _ ih acc =>
      Prod.casesOn (motive := fun _ => Bool) hd fun cnt _ =>
        if Nat.ble cnt 64 then
          strictNat (Nat.add acc cnt) false fun acc1 => ih acc1
        else false)
    L acc0

def checkUPairsDistRange : List (Nat × Nat × Bool × Nat) → Bool
  | [] => true
  | (u, v, _, _) :: rest =>
    Nat.ble (Nat.add u 1) 31 &&
    Nat.ble (Nat.add v 1) 31 &&
    Nat.ble 1 (getDistId u v) &&
    Nat.ble (getDistId u v) 35 &&
    checkUPairsDistRange rest

def checkBaseChunksLe16 (L : List (Nat × Nat)) (tot0 : Nat) : Bool :=
  List.rec
    (fun tot => Nat.ble tot 420)
    (fun hd _ ih tot =>
      Prod.casesOn (motive := fun _ => Bool) hd fun cnt _ =>
        if Nat.ble cnt 16 then
          strictNat (Nat.add tot cnt) false fun tot1 => ih tot1
        else false)
    L tot0

theorem x31SwarAndMeta_valid :
    (Nat.beq SWAR80_0 (buildSwar80 0) &&
     Nat.beq SWAR80_1 (buildSwar80 1) &&
     Nat.beq SWAR80_2 (buildSwar80 2) &&
     Nat.beq SWAR80_3 (buildSwar80 3) &&
     Nat.beq SWAR80_4 (buildSwar80 4) &&
     Nat.beq SWAR80_5 (buildSwar80 5) &&
     Nat.beq SWAR80_6 (buildSwar80 6) &&
     Nat.beq SWAR80_7 (buildSwar80 7) &&
     Nat.beq SWAR80_8 (buildSwar80 8) &&
     Nat.beq SWAR80_9 (buildSwar80 9) &&
     Nat.beq SWAR80_10 (buildSwar80 10) &&
     Nat.beq GUARD_ALL80 buildGuard80 &&
     Nat.beq x31Points.length 31 &&
     Nat.beq x31LamList.length 31 &&
     Nat.beq x31RadialWeights35.length 35 &&
     checkBaseChunksLe16 x31BaseTermBlobs 0 &&
     checkUPairsDistRange x31UPairs &&
     checkTop20Mono 2268 &&
     checkExpChunksMeta expectedBandAlpha 0 4096 &&
     checkExpChunksMeta expectedBandBeta 0 4096 &&
     checkExpChunksMeta expectedBandGamma 0 4096 &&
     checkExpChunksMeta expectedBandDelta 0 4096 &&
     checkExpChunksMeta expectedBandEpsilon 0 4096 &&
     checkExpChunksMeta expectedBandZeta 0 4096 &&
     checkExpChunksMeta expectedBandEta 0 4096 &&
     checkExpChunksMeta expectedBandTheta 0 4096 &&
     checkExpChunksMeta expectedBandIota 0 4096 &&
     checkExpChunksMeta expectedBandKappa 0 255) = true := by
  decide +kernel

theorem x31CongMeta_valid :
    checkCongListMeta x31AllCongBlobs 0 = true := by
  decide +kernel

/-! ### 3. Real Embedding of `X₃₁`, Exact Distance Table, and Radial Bessel `J₀` Profile -/

def QQuad.toReal12 (q : QQuad) : ℝ :=
  ((q.a : ℝ) + (q.b : ℝ) * Real.sqrt 3 + (q.c : ℝ) * Real.sqrt 11 +
    (q.d : ℝ) * Real.sqrt 33) / 12

def QQuad2.toSpace2 (p : QQuad2) : Space2 :=
  mk2 p.x.toReal12 p.y.toReal12

def x31Pts (i : Fin 31) : Space2 :=
  (listGetDflt ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ x31Points i.1).toSpace2

private lemma sqrt3_mul_sqrt11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma sqrt3_mul_sqrt33 : Real.sqrt 3 * Real.sqrt 33 = 3 * Real.sqrt 11 := by
  rw [← Real.sqrt_mul (by norm_num)]
  have h99 : (3 : ℝ) * 33 = 3 ^ 2 * 11 := by norm_num
  rw [h99, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma sqrt11_mul_sqrt33 : Real.sqrt 11 * Real.sqrt 33 = 11 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]
  have h363 : (11 : ℝ) * 33 = 11 ^ 2 * 3 := by norm_num
  rw [h363, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma qSub_toReal12 (p q : QQuad) :
    (qSub p q).toReal12 = p.toReal12 - q.toReal12 := by
  unfold qSub QQuad.toReal12
  push_cast
  ring

private lemma qSq144_toReal144 (u : QQuad) :
    (qSq144 u).toReal144 = u.toReal12 ^ 2 := by
  unfold qSq144 QQuad4.toReal144 QQuad.toReal12
  push_cast
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  have h33 : Real.sqrt 33 * Real.sqrt 33 = 33 := Real.mul_self_sqrt (by norm_num)
  have h3_11 := sqrt3_mul_sqrt11
  have h3_33 := sqrt3_mul_sqrt33
  have h11_33 := sqrt11_mul_sqrt33
  calc
    (((u.a : ℝ) * (u.a : ℝ) + 3 * (u.b : ℝ) * (u.b : ℝ) +
        11 * (u.c : ℝ) * (u.c : ℝ) + 33 * (u.d : ℝ) * (u.d : ℝ)) +
      (2 * (u.a : ℝ) * (u.b : ℝ) + 22 * (u.c : ℝ) * (u.d : ℝ)) * Real.sqrt 3 +
      (2 * (u.a : ℝ) * (u.c : ℝ) + 6 * (u.b : ℝ) * (u.d : ℝ)) * Real.sqrt 11 +
      (2 * (u.a : ℝ) * (u.d : ℝ) + 2 * (u.b : ℝ) * (u.c : ℝ)) * Real.sqrt 33) / 144
    _ = ((u.a : ℝ) ^ 2 +
          (u.b : ℝ) ^ 2 * (Real.sqrt 3 * Real.sqrt 3) +
          (u.c : ℝ) ^ 2 * (Real.sqrt 11 * Real.sqrt 11) +
          (u.d : ℝ) ^ 2 * (Real.sqrt 33 * Real.sqrt 33) +
          2 * (u.a : ℝ) * (u.b : ℝ) * Real.sqrt 3 +
          2 * (u.a : ℝ) * (u.c : ℝ) * Real.sqrt 11 +
          2 * (u.a : ℝ) * (u.d : ℝ) * Real.sqrt 33 +
          2 * (u.b : ℝ) * (u.c : ℝ) * (Real.sqrt 3 * Real.sqrt 11) +
          2 * (u.b : ℝ) * (u.d : ℝ) * (Real.sqrt 3 * Real.sqrt 33) +
          2 * (u.c : ℝ) * (u.d : ℝ) * (Real.sqrt 11 * Real.sqrt 33)) / 144 := by
        rw [h3, h11, h33, h3_11, h3_33, h11_33]
        ring
    _ = (((u.a : ℝ) + (u.b : ℝ) * Real.sqrt 3 + (u.c : ℝ) * Real.sqrt 11 +
          (u.d : ℝ) * Real.sqrt 33) / 12) ^ 2 := by
        ring

private lemma qAdd4_toReal144 (u v : QQuad4) :
    (qAdd4 u v).toReal144 = u.toReal144 + v.toReal144 := by
  unfold qAdd4 QQuad4.toReal144
  push_cast
  ring

theorem qSqDist144_toReal144 (p q : QQuad2) :
    ‖p.toSpace2 - q.toSpace2‖ ^ 2 = (qSqDist144 p q).toReal144 := by
  rw [norm_sq_eq_two]
  unfold QQuad2.toSpace2 qSqDist144
  simp only [PiLp.sub_apply, mk2_apply_zero, mk2_apply_one]
  rw [qAdd4_toReal144, qSq144_toReal144, qSq144_toReal144, qSub_toReal12, qSub_toReal12]

private lemma qEq4_sound {u v : QQuad4} (h : qEq4 u v = true) : u = v := by
  unfold qEq4 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases u; cases v
  simp_all

private lemma boolEqB_sound {a b : Bool} (h : boolEqB a b = true) : a = b := by
  unfold boolEqB at h
  cases a <;> cases b <;> simp at h ⊢

private lemma checkDistRow_at {i : Nat} {pi : QQuad2} {nbi nbPermNi ni : Nat} :
    ∀ {k j : Nat}, j ≤ k → checkDistRow i pi nbi nbPermNi ni k = true →
      getDistId i j < 36 ∧
      qSqDist144 pi (listGetDflt pi x31Points j) =
        listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (getDistId i j) ∧
      Nat.testBit nbi j = Nat.beq (getDistId i j) 1 ∧
      Nat.testBit nbPermNi j =
        Nat.testBit (listGetDflt 0 x31NbOrig ni) (listGetDflt 0 x31PermOrder j) := by
  intro k
  induction k with
  | zero =>
    intro j hj h
    have hj0 : j = 0 := by omega
    subst hj0
    unfold checkDistRow at h
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at h
    exact ⟨by omega, qEq4_sound h.1.1.2, boolEqB_sound h.1.2, boolEqB_sound h.2⟩
  | succ k ih =>
    intro j hj h
    unfold checkDistRow at h
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at h
    by_cases hjk : j = k + 1
    · subst hjk
      exact ⟨by omega, qEq4_sound h.1.1.1.2, boolEqB_sound h.1.1.2, boolEqB_sound h.1.2⟩
    · exact ih (by omega) h.2

private lemma listGetDflt_inBounds {α : Type} (d1 d2 : α) :
    ∀ (L : List α) (n : Nat), n < L.length → listGetDflt d1 L n = listGetDflt d2 L n := by
  intro L
  induction L with
  | nil => intro n hn; simp at hn
  | cons x xs ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m => exact ih m (by simpa using hn)

private lemma x31Points_length : x31Points.length = 31 := by
  have h := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private lemma checkAllDistRows_at :
    ∀ {k i : Nat}, i ≤ k → checkAllDistRows k = true →
      let pi := listGetDflt ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ x31Points i
      checkDistRow i pi (listGetDflt 0 x31NbOrig i) (listGetDflt 0 x31NbPerm i)
        (listGetDflt 0 x31PermOrder i) 30 = true := by
  intro k
  induction k with
  | zero =>
    intro i hi h
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [checkAllDistRows] using h
  | succ k ih =>
    intro i hi h
    unfold checkAllDistRows at h
    simp only [Bool.and_eq_true, nat_add_def] at h
    by_cases hik : i = k + 1
    · subst hik; exact h.1
    · exact ih (by omega) h.2

theorem x31_dist_and_adj (i j : Fin 31) :
    getDistId i.1 j.1 < 36 ∧
    ‖x31Pts i - x31Pts j‖ ^ 2 =
      (listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (getDistId i.1 j.1)).toReal144 ∧
    Nat.testBit (listGetDflt 0 x31NbOrig i.1) j.1 = Nat.beq (getDistId i.1 j.1) 1 ∧
    Nat.testBit (listGetDflt 0 x31NbPerm i.1) j.1 =
      Nat.testBit (listGetDflt 0 x31NbOrig (listGetDflt 0 x31PermOrder i.1))
        (listGetDflt 0 x31PermOrder j.1) := by
  have hg := x31GeomAndBase_valid
  simp only [Bool.and_eq_true] at hg
  have hall : checkAllDistRows 30 = true := hg.1.1.1.1.1.1.2
  have hrow := checkAllDistRows_at (i := i.1) (by omega) hall
  have hcell := checkDistRow_at (j := j.1) (by omega) hrow
  have hj_len : j.1 < x31Points.length := by rw [x31Points_length]; exact j.2
  have hdflt :
      listGetDflt (listGetDflt ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ x31Points i.1) x31Points j.1 =
        listGetDflt ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ x31Points j.1 :=
    listGetDflt_inBounds _ _ x31Points j.1 hj_len
  refine ⟨hcell.1, ?_, hcell.2.2.1, hcell.2.2.2⟩
  unfold x31Pts
  rw [qSqDist144_toReal144, ← hdflt, hcell.2.1]

theorem x31DistTable_one_toReal144 :
    (listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable 1).toReal144 = 1 := by
  have hg := x31GeomAndBase_valid
  simp only [Bool.and_eq_true] at hg
  have h1 : listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable 1 = ⟨144, 0, 0, 0⟩ :=
    qEq4_sound hg.1.1.1.1.1.1.1.2
  rw [h1]
  unfold QQuad4.toReal144
  norm_num

theorem sqDist_eq_one_of_nbOrig {i j : Fin 31}
    (hnb : Nat.testBit (listGetDflt 0 x31NbOrig i.1) j.1 = true) :
    ‖x31Pts j - x31Pts i‖ ^ 2 = 1 := by
  have hda := x31_dist_and_adj i j
  rw [hda.2.2.1, Nat.beq_eq] at hnb
  rw [norm_sub_rev, hda.2.1, hnb, x31DistTable_one_toReal144]

def signedPairToInt (p : Bool × Nat) : Int :=
  if p.1 then -(Int.ofNat p.2) else Int.ofNat p.2

def x31Lam (i : Fin 31) : ℝ :=
  ((signedPairToInt (listGetDflt (false, 0) x31LamList i.1) : Int) : ℝ) / 17592186044416

def sumUPairInt : List (Nat × Nat × Bool × Nat) → Nat → Nat → Int
  | [], _, _ => 0
  | (u, v, ng, mg) :: rest, i, j =>
    (if u == i && v == j then (if ng then -(Int.ofNat mg) else Int.ofNat mg) else 0) +
      sumUPairInt rest i j

def x31U (i j : Fin 31) : ℝ :=
  ((sumUPairInt x31UPairs i.1 j.1 : Int) : ℝ) / 17592186044416

private lemma sumSignedList_eq (L : List (Bool × Nat)) (acc : Int) :
    sumSignedList L acc = acc + (L.map signedPairToInt).sum := by
  induction L generalizing acc with
  | nil => simp [sumSignedList]
  | cons p rest ih =>
    rcases p with ⟨ng, mg⟩
    unfold sumSignedList
    rw [ih]
    simp only [List.map_cons, List.sum_cons, signedPairToInt]
    cases ng <;> simp <;> omega

private lemma list_sum_eq_fin_sum_getDflt :
    ∀ (L : List (Bool × Nat)) {n : Nat},
      L.length = n →
      (∑ i : Fin n, ((signedPairToInt (listGetDflt (false, 0) L i.1) : Int) : ℝ)) =
        (((L.map signedPairToInt).sum : Int) : ℝ) := by
  intro L
  induction L with
  | nil =>
    intro n hn; subst hn; simp
  | cons p xs ih =>
    intro n hn; subst hn
    change (∑ i : Fin (xs.length + 1),
      ((signedPairToInt (listGetDflt (false, 0) (p :: xs) i.1) : Int) : ℝ)) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, listGetDflt, List.map_cons, List.sum_cons,
      Int.cast_add, ih rfl]

theorem sum_x31Lam_eq :
    -(∑ i : Fin 31, x31Lam i) = 1 + (x31C0MinusOneNum : ℝ) / 17592186044416 := by
  have hg := x31GeomAndBase_valid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hsum : sumSignedList x31LamList 0 = -18850999249451 := hg.1.1.1.1.1.2
  rw [sumSignedList_eq, zero_add] at hsum
  have hlen : x31LamList.length = 31 := by
    have hm := x31SwarAndMeta_valid
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    exact hm.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  unfold x31Lam
  rw [← Finset.sum_div, list_sum_eq_fin_sum_getDflt x31LamList hlen, hsum]
  unfold x31C0MinusOneNum
  norm_num

private lemma fin_double_sum_sumUPairInt (F : Fin 31 → Fin 31 → ℝ) :
    ∀ (L : List (Nat × Nat × Bool × Nat)),
      checkUPairsDistRange L = true →
      (∑ i : Fin 31, ∑ j : Fin 31, ((sumUPairInt L i.1 j.1 : Int) : ℝ) * F i j) =
        (L.map fun e =>
          if h : e.1 < 31 ∧ e.2.1 < 31 then
            ((if e.2.2.1 then -(Int.ofNat e.2.2.2) else Int.ofNat e.2.2.2 : Int) : ℝ) *
              F ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩
          else 0).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [sumUPairInt]
  | cons hd rest ih =>
    rcases hd with ⟨u, v, ng, mg⟩
    intro hok
    unfold checkUPairsDistRange at hok
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hok
    have hu : u < 31 := by omega
    have hv : v < 31 := by omega
    have hsplit :
        (∑ i : Fin 31, ∑ j : Fin 31,
          ((sumUPairInt ((u, v, ng, mg) :: rest) i.1 j.1 : Int) : ℝ) * F i j) =
        (∑ i : Fin 31, ∑ j : Fin 31,
          ((if u == i.1 && v == j.1 then
              (if ng then -(Int.ofNat mg) else Int.ofNat mg) else 0 : Int) : ℝ) * F i j) +
        (∑ i : Fin 31, ∑ j : Fin 31, ((sumUPairInt rest i.1 j.1 : Int) : ℝ) * F i j) := by
      simp only [sumUPairInt, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hsplit, ih hok.2, List.map_cons, List.sum_cons]
    simp only [hu, hv, and_self, ↓reduceDIte]
    congr 1
    let iu : Fin 31 := ⟨u, hu⟩
    let jv : Fin 31 := ⟨v, hv⟩
    rw [Finset.sum_eq_single iu]
    · rw [Finset.sum_eq_single jv]
      · simp [iu, jv]
      · intro j _ hne
        have hvn : (v == j.1) = false := beq_false_of_ne fun h => hne (Fin.ext h.symm)
        simp [iu, hvn]
      · intro habs; exact absurd (Finset.mem_univ jv) habs
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      have hun : (u == i.1) = false := beq_false_of_ne fun h => hne (Fin.ext h.symm)
      simp [hun]
    · intro habs; exact absurd (Finset.mem_univ iu) habs

private lemma aggRadialForD_eq (d : Nat) (L : List (Nat × Nat × Bool × Nat)) (acc : Int) :
    aggRadialForD d L acc =
      acc + (L.map fun e =>
        if getDistId e.1 e.2.1 = d then
          if e.2.2.1 then Int.ofNat e.2.2.2 else -(Int.ofNat e.2.2.2)
        else 0).sum := by
  induction L generalizing acc with
  | nil => simp [aggRadialForD]
  | cons hd rest ih =>
    rcases hd with ⟨i, j, ng, mg⟩
    unfold aggRadialForD
    rw [ih]
    simp only [List.map_cons, List.sum_cons, Nat.beq_eq]
    by_cases hd_eq : getDistId i j = d <;> cases ng <;> simp [hd_eq] <;> omega

private lemma checkAllRadialWeights_at :
    ∀ (W : List (Bool × Nat)) (start idx : Nat),
      idx < W.length →
      checkAllRadialWeights start W = true →
      aggRadialForD (start + idx) x31UPairs
          (if start + idx = 1 then Int.ofNat x31Psi0Num else 0) =
        signedPairToInt (listGetDflt (false, 0) W idx) := by
  intro W
  induction W with
  | nil => intro _ idx hlt; simp at hlt
  | cons w rest ih =>
    rcases w with ⟨ng, mg⟩
    intro start idx hlt hchk
    unfold checkAllRadialWeights at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, nat_add_def] at hchk
    cases idx with
    | zero =>
      dsimp only [Nat.add_zero, listGetDflt, signedPairToInt]
      exact hchk.1
    | succ m =>
      have hm : m < rest.length := by simpa using hlt
      have hrec := ih (start + 1) m hm hchk.2
      have hadd : start + 1 + m = start + (m + 1) := by omega
      simpa [listGetDflt, hadd] using hrec

private lemma list_range_sum_eq_finset (n : Nat) (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ idx ∈ Finset.range n, f idx := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem x31_radial_profile_identity (t : ℝ) :
    ((x31Psi0Num : ℝ) / 17592186044416) * besselJ 0 t -
      (∑ i : Fin 31, x31Lam i) -
      (∑ i : Fin 31, ∑ j : Fin 31, x31U i j * besselJ 0 (‖x31Pts j - x31Pts i‖ * t)) =
    1 + radialExcess2D t / 17592186044416 := by
  have hg := x31GeomAndBase_valid
  simp only [Bool.and_eq_true] at hg
  have hrad_chk : checkAllRadialWeights 1 x31RadialWeights35 = true := hg.1.1.1.2
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true, Nat.beq_eq] at hm
  have hlen35 : x31RadialWeights35.length = 35 := hm.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hup_ok : checkUPairsDistRange x31UPairs = true := hm.1.1.1.1.1.1.1.1.1.1.1.2
  have hlam := sum_x31Lam_eq
  let g (d : Nat) : ℝ :=
    besselJ 0 (Real.sqrt ((listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable d).toReal144) * t)
  have hg1 : g 1 = besselJ 0 t := by
    dsimp only [g]
    rw [x31DistTable_one_toReal144, Real.sqrt_one, one_mul]
  have hu_list :
      ∀ L : List (Nat × Nat × Bool × Nat),
        checkUPairsDistRange L = true →
        -(L.map fun e =>
          if h : e.1 < 31 ∧ e.2.1 < 31 then
            ((if e.2.2.1 then -(Int.ofNat e.2.2.2) else Int.ofNat e.2.2.2 : Int) : ℝ) *
              besselJ 0 (‖x31Pts ⟨e.2.1, h.2⟩ - x31Pts ⟨e.1, h.1⟩‖ * t)
          else 0).sum =
        (L.map fun e =>
          ((if e.2.2.1 then Int.ofNat e.2.2.2 else -(Int.ofNat e.2.2.2) : Int) : ℝ) *
            g (getDistId e.1 e.2.1)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons hd rest ih =>
      rcases hd with ⟨u, v, ng, mg⟩
      intro hok
      unfold checkUPairsDistRange at hok
      simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hok
      have hu : u < 31 := by omega
      have hv : v < 31 := by omega
      simp only [List.map_cons, List.sum_cons, hu, hv, and_self, ↓reduceDIte, neg_add]
      rw [ih hok.2]
      congr 1
      have hnorm :
          ‖x31Pts ⟨v, hv⟩ - x31Pts ⟨u, hu⟩‖ =
            Real.sqrt ((listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (getDistId u v)).toReal144) := by
        have hsq := (x31_dist_and_adj ⟨u, hu⟩ ⟨v, hv⟩).2.1
        rw [norm_sub_rev, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [g]
      rw [hnorm]
      cases ng <;> simp [neg_mul]
  have hu_sum :
      -(∑ i : Fin 31, ∑ j : Fin 31, x31U i j * besselJ 0 (‖x31Pts j - x31Pts i‖ * t)) =
        ((x31UPairs.map fun e =>
          ((if e.2.2.1 then Int.ofNat e.2.2.2 else -(Int.ofNat e.2.2.2) : Int) : ℝ) *
            g (getDistId e.1 e.2.1)).sum) / 17592186044416 := by
    unfold x31U
    have hdiv :
        (∑ i : Fin 31, ∑ j : Fin 31,
          (((sumUPairInt x31UPairs i.1 j.1 : Int) : ℝ) / 17592186044416) *
            besselJ 0 (‖x31Pts j - x31Pts i‖ * t)) =
        (∑ i : Fin 31, ∑ j : Fin 31,
          ((sumUPairInt x31UPairs i.1 j.1 : Int) : ℝ) *
            besselJ 0 (‖x31Pts j - x31Pts i‖ * t)) / 17592186044416 := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hdiv, fin_double_sum_sumUPairInt _ x31UPairs hup_ok, ← neg_div, hu_list x31UPairs hup_ok]
  have hpart :
      ∀ L : List (Nat × Nat × Bool × Nat),
        checkUPairsDistRange L = true →
        (L.map fun e =>
          ((if e.2.2.1 then Int.ofNat e.2.2.2 else -(Int.ofNat e.2.2.2) : Int) : ℝ) *
            g (getDistId e.1 e.2.1)).sum =
        ∑ idx ∈ Finset.range 35,
          (((L.map fun e =>
            if getDistId e.1 e.2.1 = idx + 1 then
              if e.2.2.1 then Int.ofNat e.2.2.2 else -(Int.ofNat e.2.2.2)
            else 0).sum : Int) : ℝ) * g (idx + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons hd rest ih =>
      rcases hd with ⟨u, v, ng, mg⟩
      intro hok
      unfold checkUPairsDistRange at hok
      simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hok
      have hd1 : 1 ≤ getDistId u v := hok.1.1.2
      have hd35 : getDistId u v ≤ 35 := hok.1.2
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [ih hok.2]
      congr 1
      let idx0 : Nat := getDistId u v - 1
      have hmem : idx0 ∈ Finset.range 35 := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single idx0]
      · have heq : idx0 + 1 = getDistId u v := by omega
        simp [heq]
      · intro idx _ hne
        have hneq : getDistId u v ≠ idx + 1 := by omega
        simp [hneq]
      · intro habs; exact absurd hmem habs
  have hpsi_sum :
      (x31Psi0Num : ℝ) * g 1 =
        ∑ idx ∈ Finset.range 35,
          ((if idx + 1 = 1 then Int.ofNat x31Psi0Num else 0 : Int) : ℝ) * g (idx + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro idx _ hne
      have h1 : ¬ (idx + 1 = 1) := by omega
      simp only [h1, ↓reduceIte, Int.cast_zero, zero_mul]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega : 0 < 35)) habs
  have hrad_sum :
      (x31Psi0Num : ℝ) * besselJ 0 t +
        (x31UPairs.map fun e =>
          ((if e.2.2.1 then Int.ofNat e.2.2.2 else -(Int.ofNat e.2.2.2) : Int) : ℝ) *
            g (getDistId e.1 e.2.1)).sum =
      ((List.range 35).map fun idx =>
        let w := listGetDflt (false, 0) x31RadialWeights35 idx
        (if w.1 then -(w.2 : ℝ) else (w.2 : ℝ)) * g (idx + 1)).sum := by
    rw [← hg1, hpsi_sum, hpart x31UPairs hup_ok, ← Finset.sum_add_distrib, list_range_sum_eq_finset]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    have hidx_lt : idx < 35 := Finset.mem_range.mp hidx
    have hchk := checkAllRadialWeights_at x31RadialWeights35 1 idx (by omega) hrad_chk
    rw [aggRadialForD_eq] at hchk
    have hadd_idx : 1 + idx = idx + 1 := by omega
    rw [hadd_idx] at hchk
    have hc := congrArg (Int.cast (R := ℝ)) hchk
    rw [Int.cast_add] at hc
    rw [← add_mul, hc]
    dsimp only [signedPairToInt]
    rcases listGetDflt (false, 0) x31RadialWeights35 idx with ⟨wn, wm⟩
    cases wn <;> simp
  unfold radialExcess2D
  have hex :
      ((List.range 35).map fun idx =>
        let w := listGetDflt (false, 0) x31RadialWeights35 idx
        let q := listGetDflt ⟨0, 0, 0, 0⟩ x31DistTable (idx + 1)
        (if w.1 then -(w.2 : ℝ) else (w.2 : ℝ)) * besselJ 0 (Real.sqrt q.toReal144 * t)).sum =
      ((List.range 35).map fun idx =>
        let w := listGetDflt (false, 0) x31RadialWeights35 idx
        (if w.1 then -(w.2 : ℝ) else (w.2 : ℝ)) * g (idx + 1)).sum := rfl
  rw [hex, ← hrad_sum]
  linear_combination hlam + hu_sum

/-! ### 4. Geometric Congruence Verification (`x31Congs` and `x31Congs_valid`) -/

def unpackIdx5 (p a : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (5 * a)) 31

def rawCongToTerm (r : RawCongRec) : CongruenceTerm 31 where
  arity := r.k
  idxI a := ⟨if unpackIdx5 r.pI a.1 < 31 then unpackIdx5 r.pI a.1 else 0, by split <;> omega⟩
  idxJ a := ⟨if unpackIdx5 r.pJ a.1 < 31 then unpackIdx5 r.pJ a.1 else 0, by split <;> omega⟩
  weight := (if r.neg then -(r.mag : ℝ) else (r.mag : ℝ)) / 17592186044416

def x31Congs : List (CongruenceTerm 31) :=
  (decodeCongList x31AllCongBlobs).map rawCongToTerm

private lemma checkCongList_append {m : NatTrie} {l1 l2 : List (Nat × Nat)}
    (h1 : checkCongList m l1 = true) (h2 : checkCongList m l2 = true) :
    checkCongList m (List.append l1 l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨c, b⟩
    have hs1 : checkCongList m ((c, b) :: tl) =
        (if checkCongBlob16 m fuel16 c b then checkCongList m tl else false) := rfl
    have hs2 : checkCongList m (List.append ((c, b) :: tl) l2) =
        (if checkCongBlob16 m fuel16 c b then checkCongList m (List.append tl l2) else false) := rfl
    rw [hs1] at h1
    rw [hs2]
    cases hcb : checkCongBlob16 m fuel16 c b with
    | false => simp [hcb] at h1
    | true =>
      simp only [hcb, ↓reduceIte] at h1 ⊢
      exact ih h1

theorem x31AllCongBlobs_valid :
    checkCongList x31SlotMaskTrie x31AllCongBlobs = true := by
  unfold x31AllCongBlobs
  refine checkCongList_append ?_ (checkCongList_append ?_ (checkCongList_append ?_ ?_))
  · unfold smallTuplesAllBlobs
    exact checkCongList_append smallTuplesCongAlpha_valid
      (checkCongList_append smallTuplesCongBeta_valid
      (checkCongList_append smallTuplesCongGamma_valid
      (checkCongList_append smallTuplesCongDelta_valid
      (checkCongList_append smallTuplesCongEpsilon_valid
      (checkCongList_append smallTuplesCongZeta_valid
      (checkCongList_append smallTuplesCongEta_valid
      (checkCongList_append smallTuplesCongTheta_valid smallTuplesCongIota_valid)))))))
  · unfold quintuplesAllBlobs
    exact checkCongList_append quintuplesCongAlpha_valid
      (checkCongList_append quintuplesCongBeta_valid
      (checkCongList_append quintuplesCongGamma_valid
      (checkCongList_append quintuplesCongDelta_valid
      (checkCongList_append quintuplesCongEpsilon_valid
      (checkCongList_append quintuplesCongZeta_valid
      (checkCongList_append quintuplesCongEta_valid
      (checkCongList_append quintuplesCongTheta_valid quintuplesCongIota_valid)))))))
  · unfold sextuplesAllBlobs
    exact checkCongList_append sextuplesCongAlpha_valid
      (checkCongList_append sextuplesCongBeta_valid
      (checkCongList_append sextuplesCongGamma_valid
      (checkCongList_append sextuplesCongDelta_valid
      (checkCongList_append sextuplesCongEpsilon_valid
      (checkCongList_append sextuplesCongZeta_valid sextuplesCongEta_valid)))))
  · unfold largeTuplesAllBlobs
    exact checkCongList_append largeTuplesCongAlpha_valid
      (checkCongList_append largeTuplesCongBeta_valid
      (checkCongList_append largeTuplesCongGamma_valid largeTuplesCongDelta_valid))

private lemma unpackIdx5_shr5 (p b : Nat) :
    unpackIdx5 (Nat.shiftRight p 5) b = unpackIdx5 p (b + 1) := by
  unfold unpackIdx5
  simp only [nat_shr_def, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  have he : 5 + 5 * b = 5 * (b + 1) := by ring
  rw [he]

private lemma checkPairInner_sound (uI uJ : Nat) :
    ∀ (f rem : Nat) (rI rJ : Nat),
      rem ≤ f →
      checkPairInner uI uJ (fuelOfNat f) rem rI rJ = true →
      ∀ b < rem, getDistId uI (unpackIdx5 rI b) = getDistId uJ (unpackIdx5 rJ b) := by
  intro f
  induction f with
  | zero =>
    intro rem _ _ hle _ b hb
    omega
  | succ f ih =>
    intro rem rI rJ hle hchk b hb
    cases rem with
    | zero => omega
    | succ rem1 =>
      have hstep :
          checkPairInner uI uJ (fuelOfNat (f + 1)) (rem1 + 1) rI rJ =
            if Nat.beq (getDistId uI (Nat.land rI 31)) (getDistId uJ (Nat.land rJ 31)) then
              checkPairInner uI uJ (fuelOfNat f) rem1 (Nat.shiftRight rI 5) (Nat.shiftRight rJ 5)
            else false := rfl
      change (if Nat.beq (getDistId uI (Nat.land rI 31)) (getDistId uJ (Nat.land rJ 31)) then
          checkPairInner uI uJ (fuelOfNat f) rem1 (Nat.shiftRight rI 5) (Nat.shiftRight rJ 5)
        else false) = true at hchk
      cases h0 : Nat.beq (getDistId uI (Nat.land rI 31)) (getDistId uJ (Nat.land rJ 31)) with
      | false => simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      | true =>
        simp only [h0, ↓reduceIte] at hchk
        cases b with
        | zero =>
          have heq := Nat.beq_eq.mp h0
          simpa [unpackIdx5, nat_shr_def] using heq
        | succ b1 =>
          have hrec := ih rem1 (Nat.shiftRight rI 5) (Nat.shiftRight rJ 5) (by omega) hchk b1 (by omega)
          rwa [unpackIdx5_shr5, unpackIdx5_shr5] at hrec

def packTupleMask (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor (1 <<< unpackIdx5 p 0) (packTupleMask (Nat.shiftRight p 5) k)

theorem testBit_packTupleMask (p : Nat) :
    ∀ (k v : Nat),
      Nat.testBit (packTupleMask p k) v = decide (∃ a < k, unpackIdx5 p a = v) := by
  intro k
  induction k generalizing p with
  | zero =>
    intro v; simp [packTupleMask]
  | succ k ih =>
    intro v
    simp only [packTupleMask, nat_lor_def, Nat.testBit_or, ih (Nat.shiftRight p 5) v]
    have h0 : Nat.testBit (1 <<< unpackIdx5 p 0) v = decide (unpackIdx5 p 0 = v) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rw [h0]
    by_cases hv0 : unpackIdx5 p 0 = v
    · simp only [hv0, decide_true, Bool.true_or]
      exact (decide_eq_true ⟨0, Nat.zero_lt_succ k, hv0⟩).symm
    · simp only [hv0, decide_false, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨b, hb, hvb⟩
        exact ⟨b + 1, Nat.succ_lt_succ hb, by rwa [← unpackIdx5_shr5]⟩
      · rintro ⟨a, ha, hva⟩
        cases a with
        | zero => exact absurd hva hv0
        | succ b =>
          exact ⟨b, Nat.lt_of_succ_lt_succ ha, by rwa [unpackIdx5_shr5]⟩

private lemma checkCongPairs_sound :
    ∀ (f k pI pJ mI mJ : Nat),
      k ≤ f → k ≤ 10 → mI < 2 ^ 31 →
      (checkCongPairs (fuelOfNat f) k pI pJ mI mJ).a ≠ 0xffffffff →
      checkCongPairs (fuelOfNat f) k pI pJ mI mJ =
        ⟨Nat.lor mI (packTupleMask pI k), Nat.lor mJ (packTupleMask pJ k)⟩ ∧
      (∀ a < k, unpackIdx5 pI a < 31 ∧ unpackIdx5 pJ a < 31) ∧
      (∀ a b, a < b → b < k →
        getDistId (unpackIdx5 pI a) (unpackIdx5 pI b) =
          getDistId (unpackIdx5 pJ a) (unpackIdx5 pJ b)) := by
  intro f
  induction f with
  | zero =>
    intro k pI pJ mI mJ hkf _ _ _
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨?_, fun _ h => by omega, fun _ _ _ h => by omega⟩
    change PairNat.mk mI mJ = ⟨mI ||| 0, mJ ||| 0⟩
    simp
  | succ f ih =>
    intro k pI pJ mI mJ hkf hk10 hmI hne
    cases k with
    | zero =>
      refine ⟨?_, fun _ h => by omega, fun _ _ _ h => by omega⟩
      change PairNat.mk mI mJ = ⟨mI ||| 0, mJ ||| 0⟩
      simp
    | succ k1 =>
      let uI := Nat.land pI 31
      let uJ := Nat.land pJ 31
      let bitI := Nat.shiftLeft 1 uI
      let bitJ := Nat.shiftLeft 1 uJ
      let rI := Nat.shiftRight pI 5
      let rJ := Nat.shiftRight pJ 5
      have hstep :
          checkCongPairs (fuelOfNat (f + 1)) (k1 + 1) pI pJ mI mJ =
            if !(Nat.ble (Nat.add uI 1) 31) || !(Nat.ble (Nat.add uJ 1) 31) then ⟨0xffffffff, 0⟩
            else if !(Nat.beq (Nat.land mI bitI) 0) || !(Nat.beq (Nat.land mJ bitJ) 0) then ⟨0xffffffff, 0⟩
            else if checkPairInner uI uJ fuel10 k1 rI rJ then
              checkCongPairs (fuelOfNat f) k1 rI rJ (Nat.lor mI bitI) (Nat.lor mJ bitJ)
            else ⟨0xffffffff, 0⟩ := rfl
      rw [hstep] at hne ⊢
      cases h1 : (!(Nat.ble (Nat.add uI 1) 31) || !(Nat.ble (Nat.add uJ 1) 31)) with
      | true => simp only [h1, ↓reduceIte] at hne; exact absurd rfl hne
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        cases h2 : (!(Nat.beq (Nat.land mI bitI) 0) || !(Nat.beq (Nat.land mJ bitJ) 0)) with
        | true => simp only [h2, ↓reduceIte] at hne; exact absurd rfl hne
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          cases h3 : checkPairInner uI uJ fuel10 k1 rI rJ with
          | false => simp only [h3, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
          | true =>
            simp only [h3, ↓reduceIte] at hne ⊢
            simp only [Bool.or_eq_false_iff, bnot_eq_false, Nat.ble_eq, nat_add_def] at h1
            have huI : uI < 31 := by omega
            have huJ : uJ < 31 := by omega
            have hbitI_lt : bitI < 2 ^ 31 := by
              dsimp only [bitI]
              rw [nat_shl_def, Nat.shiftLeft_eq, one_mul]
              exact Nat.pow_lt_pow_right (by norm_num) huI
            have hmI' : Nat.lor mI bitI < 2 ^ 31 := by
              rw [nat_lor_def]
              exact Nat.or_lt_two_pow hmI hbitI_lt
            rcases ih k1 rI rJ (Nat.lor mI bitI) (Nat.lor mJ bitJ)
                (by omega) (by omega) hmI' hne with ⟨hpair, hbounds, hdists⟩
            have hinner := checkPairInner_sound uI uJ 10 k1 rI rJ (by omega)
              (by simpa [fuelOfNat_10] using h3)
            refine ⟨?_, ?_, ?_⟩
            · rw [hpair]
              dsimp only [packTupleMask, bitI, bitJ, rI, rJ]
              have huI0 : unpackIdx5 pI 0 = uI := by simp [unpackIdx5, uI]
              have huJ0 : unpackIdx5 pJ 0 = uJ := by simp [unpackIdx5, uJ]
              simp only [huI0, huJ0, nat_lor_def, nat_shl_def, Nat.or_assoc]
            · intro a ha
              cases a with
              | zero =>
                simpa [unpackIdx5, uI, uJ] using And.intro huI huJ
              | succ a1 =>
                have hb := hbounds a1 (by omega)
                rwa [unpackIdx5_shr5, unpackIdx5_shr5] at hb
            · intro a b hab hbk
              cases a with
              | zero =>
                cases b with
                | zero => omega
                | succ b1 =>
                  have hi := hinner b1 (by omega)
                  have huI0 : unpackIdx5 pI 0 = uI := by simp [unpackIdx5, uI]
                  have huJ0 : unpackIdx5 pJ 0 = uJ := by simp [unpackIdx5, uJ]
                  rw [unpackIdx5_shr5, unpackIdx5_shr5] at hi
                  rwa [huI0, huJ0]
              | succ a1 =>
                cases b with
                | zero => omega
                | succ b1 =>
                  have hd := hdists a1 b1 (by omega) (by omega)
                  rwa [unpackIdx5_shr5, unpackIdx5_shr5, unpackIdx5_shr5, unpackIdx5_shr5] at hd

structure ValidRawCong (r : RawCongRec) : Prop where
  k_ge : 3 ≤ r.k
  k_le : r.k ≤ 10
  sI_lt : r.sI < 37119
  sJ_lt : r.sJ < 37119
  maskI_eq : lookupMask32 x31SlotMaskTrie r.sI = packTupleMask r.pI r.k
  maskJ_eq : lookupMask32 x31SlotMaskTrie r.sJ = packTupleMask r.pJ r.k
  idx_lt : ∀ a < r.k, unpackIdx5 r.pI a < 31 ∧ unpackIdx5 r.pJ a < 31
  dist_eq : ∀ a b, a < b → b < r.k →
    getDistId (unpackIdx5 r.pI a) (unpackIdx5 r.pI b) =
      getDistId (unpackIdx5 r.pJ a) (unpackIdx5 r.pJ b)

private lemma checkCongBlob16_sound :
    ∀ (f cnt blob : Nat),
      cnt ≤ f →
      checkCongBlob16 x31SlotMaskTrie (fuelOfNat f) cnt blob = true →
      ∀ r ∈ decodeCongBlob16 (fuelOfNat f) cnt blob, ValidRawCong r := by
  intro f
  induction f with
  | zero =>
    intro cnt blob hle _ r hr
    have hc0 : cnt = 0 := by omega
    subst hc0
    change r ∈ ([] : List RawCongRec) at hr
    simp at hr
  | succ f ih =>
    intro cnt blob hle hchk r hr
    cases cnt with
    | zero =>
      change r ∈ ([] : List RawCongRec) at hr
      simp at hr
    | succ cnt1 =>
      let k := Nat.land blob 15
      let pI := Nat.land (Nat.shiftRight blob 4) MASK50
      let pJ := Nat.land (Nat.shiftRight blob 54) MASK50
      let neg := Nat.beq (Nat.land (Nat.shiftRight blob 104) 1) 1
      let mag := Nat.land (Nat.shiftRight blob 105) MASK55
      let sI := Nat.land (Nat.shiftRight blob 160) 0xffff
      let sJ := Nat.land (Nat.shiftRight blob 176) 0xffff
      let rec0 : RawCongRec := ⟨k, pI, pJ, neg, mag, sI, sJ⟩
      have hdec : decodeCongBlob16 (fuelOfNat (f + 1)) (cnt1 + 1) blob =
          rec0 :: decodeCongBlob16 (fuelOfNat f) cnt1 (Nat.shiftRight blob 192) := rfl
      rw [hdec] at hr
      have hstep :
          checkCongBlob16 x31SlotMaskTrie (fuelOfNat (f + 1)) (cnt1 + 1) blob =
            if !(Nat.ble 3 k) || !(Nat.ble k 10) then false
            else if !(Nat.ble 1 mag) || !(Nat.ble (Nat.add sI 1) 37119) || !(Nat.ble (Nat.add sJ 1) 37119) then false
            else
              PairNat.casesOn (motive := fun _ => Bool) (checkCongPairs fuel10 k pI pJ 0 0) fun mI mJ =>
                if Nat.beq mI 0xffffffff then false
                else if !(Nat.beq (lookupMask32 x31SlotMaskTrie sI) mI) ||
                        !(Nat.beq (lookupMask32 x31SlotMaskTrie sJ) mJ) then false
                else checkCongBlob16 x31SlotMaskTrie (fuelOfNat f) cnt1 (Nat.shiftRight blob 192) := rfl
      rw [hstep] at hchk
      rcases ite_false_left_eq_true hchk with ⟨hk, hchk⟩
      rcases ite_false_left_eq_true hchk with ⟨hms, hchk⟩
      rcases hcp : checkCongPairs fuel10 k pI pJ 0 0 with ⟨mI, mJ⟩
      rw [hcp] at hchk
      dsimp only at hchk
      rcases ite_false_left_eq_true hchk with ⟨hbad, hchk⟩
      rcases ite_false_left_eq_true hchk with ⟨hlk, hchk⟩
      rcases List.mem_cons.mp hr with rfl | htail
      · simp only [Bool.or_eq_false_iff, bnot_eq_false, Nat.ble_eq, Nat.beq_eq,
          nat_add_def] at hk hms hlk
        have hmI_ne : (checkCongPairs (fuelOfNat 10) k pI pJ 0 0).a ≠ 0xffffffff := by
          rw [fuelOfNat_10, hcp]
          intro heq
          exact absurd (Nat.beq_eq.mpr heq) (by simp [hbad])
        rcases checkCongPairs_sound 10 k pI pJ 0 0 hk.2 hk.2 (by positivity) hmI_ne with
          ⟨hpair_eq, hidx, hdist⟩
        rw [fuelOfNat_10, hcp] at hpair_eq
        simp only [nat_lor_def, Nat.zero_or, PairNat.mk.injEq] at hpair_eq
        have hsI_lt : sI < 37119 := by omega
        have hsJ_lt : sJ < 37119 := by omega
        exact ⟨hk.1, hk.2, hsI_lt, hsJ_lt,
          hlk.1.trans hpair_eq.1, hlk.2.trans hpair_eq.2, hidx, hdist⟩
      · exact ih cnt1 (Nat.shiftRight blob 192) (by omega) hchk r htail

theorem checkCongList_all_valid :
    ∀ (L : List (Nat × Nat)) (tot : Nat),
      checkCongList x31SlotMaskTrie L = true →
      checkCongListMeta L tot = true →
      ∀ r ∈ decodeCongList L, ValidRawCong r := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ r hr
    simp [decodeCongList] at hr
  | cons hd rest ih =>
    rcases hd with ⟨cnt, blob⟩
    intro tot hchk hmeta r hr
    have hmstep : checkCongListMeta ((cnt, blob) :: rest) tot =
        (if !(Nat.ble cnt 16) then false
         else if !(checkCongBlobMag16 fuel16 cnt blob) then false
         else checkCongListMeta rest (Nat.add tot cnt)) := rfl
    rw [hmstep] at hmeta
    rcases ite_false_left_eq_true hmeta with ⟨hle, hmeta⟩
    rcases ite_false_left_eq_true hmeta with ⟨_hmg, hmeta⟩
    rw [bnot_eq_false, Nat.ble_eq] at hle
    have hstep : checkCongList x31SlotMaskTrie ((cnt, blob) :: rest) =
        (if checkCongBlob16 x31SlotMaskTrie fuel16 cnt blob then
          checkCongList x31SlotMaskTrie rest else false) := rfl
    rw [hstep] at hchk
    cases h1 : checkCongBlob16 x31SlotMaskTrie fuel16 cnt blob with
    | false => simp [h1] at hchk
    | true =>
      simp only [h1, ↓reduceIte] at hchk
      change r ∈ List.append (decodeCongBlob16 fuel16 cnt blob) (decodeCongList rest) at hr
      rcases List.mem_append.mp hr with hhead | htail
      · rw [← fuelOfNat_16] at h1 hhead
        exact checkCongBlob16_sound 16 cnt blob hle h1 r hhead
      · exact ih (Nat.add tot cnt) hchk hmeta r htail

theorem validRawCong_sqDist_eq {r : RawCongRec} (hv : ValidRawCong r) :
    let c := rawCongToTerm r
    ∀ a b : Fin c.arity,
      ‖x31Pts (c.idxI a) - x31Pts (c.idxI b)‖ ^ 2 =
        ‖x31Pts (c.idxJ a) - x31Pts (c.idxJ b)‖ ^ 2 := by
  intro c a b
  have ha : a.1 < r.k := a.2
  have hb : b.1 < r.k := b.2
  have hIa : (c.idxI a).1 = unpackIdx5 r.pI a.1 := by
    dsimp only [c, rawCongToTerm]
    simp [(hv.idx_lt a.1 ha).1]
  have hIb : (c.idxI b).1 = unpackIdx5 r.pI b.1 := by
    dsimp only [c, rawCongToTerm]
    simp [(hv.idx_lt b.1 hb).1]
  have hJa : (c.idxJ a).1 = unpackIdx5 r.pJ a.1 := by
    dsimp only [c, rawCongToTerm]
    simp [(hv.idx_lt a.1 ha).2]
  have hJb : (c.idxJ b).1 = unpackIdx5 r.pJ b.1 := by
    dsimp only [c, rawCongToTerm]
    simp [(hv.idx_lt b.1 hb).2]
  rcases lt_trichotomy a.1 b.1 with hab | heq | hba
  · rw [(x31_dist_and_adj (c.idxI a) (c.idxI b)).2.1,
        (x31_dist_and_adj (c.idxJ a) (c.idxJ b)).2.1,
        hIa, hIb, hJa, hJb, hv.dist_eq a.1 b.1 hab hb]
  · have hab_eq : a = b := Fin.ext heq
    subst hab_eq
    simp
  · rw [norm_sub_rev (x31Pts (c.idxI a)) (x31Pts (c.idxI b)),
        norm_sub_rev (x31Pts (c.idxJ a)) (x31Pts (c.idxJ b)),
        (x31_dist_and_adj (c.idxI b) (c.idxI a)).2.1,
        (x31_dist_and_adj (c.idxJ b) (c.idxJ a)).2.1,
        hIa, hIb, hJa, hJb, hv.dist_eq b.1 a.1 hba ha]

theorem x31Congs_valid :
    ∀ c ∈ x31Congs, ∀ a b : Fin c.arity,
      ‖x31Pts (c.idxI a) - x31Pts (c.idxI b)‖ ^ 2 =
        ‖x31Pts (c.idxJ a) - x31Pts (c.idxJ b)‖ ^ 2 := by
  intro c hc
  unfold x31Congs at hc
  rcases List.mem_map.mp hc with ⟨r, hr, rfl⟩
  exact validRawCong_sqDist_eq
    (checkCongList_all_valid x31AllCongBlobs 0 x31AllCongBlobs_valid x31CongMeta_valid r hr)


/-! ### 5. Permutation Bijection, 80-Bit Slot-Band Equivalence, and `x31RowTrie` Layout -/

private lemma checkPermBijection_at :
    ∀ {m k : Nat}, k ≤ m → checkPermBijection m = true →
      listGetDflt 99 x31PermOrder k < 31 ∧
      listGetDflt 99 x31InvPerm k < 31 ∧
      listGetDflt 99 x31InvPerm (listGetDflt 99 x31PermOrder k) = k ∧
      listGetDflt 99 x31PermOrder (listGetDflt 99 x31InvPerm k) = k := by
  intro m
  induction m with
  | zero =>
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    unfold checkPermBijection at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def] at h
    exact ⟨by omega, by omega, h.1.2, h.2⟩
  | succ m ih =>
    intro k hk h
    unfold checkPermBijection at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def] at h
    by_cases hkm : k = m + 1
    · subst hkm
      exact ⟨by omega, by omega, h.1.1.2, h.1.2⟩
    · exact ih (by omega) h.2

theorem x31_perm_bijection {k : Nat} (hk : k < 31) :
    listGetDflt 0 x31PermOrder k < 31 ∧
    listGetDflt 0 x31InvPerm k < 31 ∧
    listGetDflt 0 x31InvPerm (listGetDflt 0 x31PermOrder k) = k ∧
    listGetDflt 0 x31PermOrder (listGetDflt 0 x31InvPerm k) = k := by
  have hg := x31GeomAndBase_valid
  simp only [Bool.and_eq_true] at hg
  have hp := checkPermBijection_at (m := 30) (k := k) (by omega) hg.1.1.1.1.1.1.1.1.1
  have hlenP : x31PermOrder.length = 31 := by decide
  have hlenI : x31InvPerm.length = 31 := by decide
  have hP_eq : listGetDflt 0 x31PermOrder k = listGetDflt 99 x31PermOrder k :=
    listGetDflt_inBounds 0 99 x31PermOrder k (by omega)
  have hI_eq : listGetDflt 0 x31InvPerm k = listGetDflt 99 x31InvPerm k :=
    listGetDflt_inBounds 0 99 x31InvPerm k (by omega)
  have hpk_lt : listGetDflt 99 x31PermOrder k < 31 := hp.1
  have hik_lt : listGetDflt 99 x31InvPerm k < 31 := hp.2.1
  have hI_pk : listGetDflt 0 x31InvPerm (listGetDflt 99 x31PermOrder k) =
      listGetDflt 99 x31InvPerm (listGetDflt 99 x31PermOrder k) :=
    listGetDflt_inBounds 0 99 x31InvPerm _ (by omega)
  have hP_ik : listGetDflt 0 x31PermOrder (listGetDflt 99 x31InvPerm k) =
      listGetDflt 99 x31PermOrder (listGetDflt 99 x31InvPerm k) :=
    listGetDflt_inBounds 0 99 x31PermOrder _ (by omega)
  rw [hP_eq, hI_eq, hI_pk, hP_ik]
  exact hp

private lemma beq_land_pow2_zero (m i : Nat) :
    Nat.beq (Nat.land m (2 ^ i)) 0 = !Nat.testBit m i := by
  cases ht : Nat.testBit m i with
  | true =>
    have hne : Nat.land m (2 ^ i) ≠ 0 := by
      intro h0
      have hb : Nat.testBit (Nat.land m (2 ^ i)) i = true := by
        rw [nat_land_def, Nat.testBit_and, ht, Nat.testBit_two_pow]
        simp
      rw [h0, Nat.zero_testBit] at hb
      exact Bool.noConfusion hb
    cases hbq : Nat.beq (Nat.land m (2 ^ i)) 0 with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp hbq) hne
  | false =>
    have h0 : Nat.land m (2 ^ i) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [nat_land_def, Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hij : i = j
      · subst hij; simp [ht]
      · simp [hij]
    rw [h0]; rfl

private lemma testBit_perm_step0 (m ni : Nat) :
    Nat.testBit (if Nat.beq (Nat.land m 0x1) 0 then 0 else 0x4000) ni =
      (decide (14 = ni) && Nat.testBit m 0) := by
  have h := beq_land_pow2_zero m 0
  change Nat.beq (Nat.land m 0x1) 0 = !Nat.testBit m 0 at h
  rw [h]
  cases Nat.testBit m 0 with
  | false => simp
  | true =>
    have hc : (0x4000 : Nat) = 2 ^ 14 := by decide
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, Nat.testBit_two_pow,
      Bool.and_true]

private lemma testBit_perm_step (m p i acc c nv ni : Nat)
    (hp : p = 2 ^ i) (hc : c = 2 ^ nv) :
    Nat.testBit (if Nat.beq (Nat.land m p) 0 then acc else Nat.lor acc c) ni =
      (Nat.testBit acc ni || (decide (nv = ni) && Nat.testBit m i)) := by
  subst hp hc
  rw [beq_land_pow2_zero]
  cases Nat.testBit m i with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, nat_lor_def,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true]

theorem testBit_permMask31Fast {ni : Nat} (hni : ni < 31) (m : Nat) :
    Nat.testBit (permMask31Fast m) ni =
      Nat.testBit m (listGetDflt 0 x31PermOrder ni) := by
  let a0 := if Nat.beq (Nat.land m 0x1) 0 then 0 else 0x4000
  let a1 := if Nat.beq (Nat.land m 0x2) 0 then a0 else Nat.lor a0 0x2
  let a2 := if Nat.beq (Nat.land m 0x4) 0 then a1 else Nat.lor a1 0x200
  let a3 := if Nat.beq (Nat.land m 0x8) 0 then a2 else Nat.lor a2 0x400
  let a4 := if Nat.beq (Nat.land m 0x10) 0 then a3 else Nat.lor a3 0x4
  let a5 := if Nat.beq (Nat.land m 0x20) 0 then a4 else Nat.lor a4 0x10
  let a6 := if Nat.beq (Nat.land m 0x40) 0 then a5 else Nat.lor a5 0x8000
  let a7 := if Nat.beq (Nat.land m 0x80) 0 then a6 else Nat.lor a6 0x800
  let a8 := if Nat.beq (Nat.land m 0x100) 0 then a7 else Nat.lor a7 0x10000000
  let a9 := if Nat.beq (Nat.land m 0x200) 0 then a8 else Nat.lor a8 0x8
  let a10 := if Nat.beq (Nat.land m 0x400) 0 then a9 else Nat.lor a9 0x20
  let a11 := if Nat.beq (Nat.land m 0x800) 0 then a10 else Nat.lor a10 0x1
  let a12 := if Nat.beq (Nat.land m 0x1000) 0 then a11 else Nat.lor a11 0x100000
  let a13 := if Nat.beq (Nat.land m 0x2000) 0 then a12 else Nat.lor a12 0x20000000
  let a14 := if Nat.beq (Nat.land m 0x4000) 0 then a13 else Nat.lor a13 0x200000
  let a15 := if Nat.beq (Nat.land m 0x8000) 0 then a14 else Nat.lor a14 0x400000
  let a16 := if Nat.beq (Nat.land m 0x10000) 0 then a15 else Nat.lor a15 0x40
  let a17 := if Nat.beq (Nat.land m 0x20000) 0 then a16 else Nat.lor a16 0x10000
  let a18 := if Nat.beq (Nat.land m 0x40000) 0 then a17 else Nat.lor a17 0x800000
  let a19 := if Nat.beq (Nat.land m 0x80000) 0 then a18 else Nat.lor a18 0x1000000
  let a20 := if Nat.beq (Nat.land m 0x100000) 0 then a19 else Nat.lor a19 0x20000
  let a21 := if Nat.beq (Nat.land m 0x200000) 0 then a20 else Nat.lor a20 0x80
  let a22 := if Nat.beq (Nat.land m 0x400000) 0 then a21 else Nat.lor a21 0x40000000
  let a23 := if Nat.beq (Nat.land m 0x800000) 0 then a22 else Nat.lor a22 0x100
  let a24 := if Nat.beq (Nat.land m 0x1000000) 0 then a23 else Nat.lor a23 0x1000
  let a25 := if Nat.beq (Nat.land m 0x2000000) 0 then a24 else Nat.lor a24 0x2000000
  let a26 := if Nat.beq (Nat.land m 0x4000000) 0 then a25 else Nat.lor a25 0x2000
  let a27 := if Nat.beq (Nat.land m 0x8000000) 0 then a26 else Nat.lor a26 0x40000
  let a28 := if Nat.beq (Nat.land m 0x10000000) 0 then a27 else Nat.lor a27 0x80000
  let a29 := if Nat.beq (Nat.land m 0x20000000) 0 then a28 else Nat.lor a28 0x4000000
  let a30 := if Nat.beq (Nat.land m 0x40000000) 0 then a29 else Nat.lor a29 0x8000000
  change Nat.testBit a30 ni = _
  have h0 := testBit_perm_step0 m ni
  have h1 := testBit_perm_step m 0x2 1 a0 0x2 1 ni rfl rfl
  have h2 := testBit_perm_step m 0x4 2 a1 0x200 9 ni rfl rfl
  have h3 := testBit_perm_step m 0x8 3 a2 0x400 10 ni rfl rfl
  have h4 := testBit_perm_step m 0x10 4 a3 0x4 2 ni rfl rfl
  have h5 := testBit_perm_step m 0x20 5 a4 0x10 4 ni rfl rfl
  have h6 := testBit_perm_step m 0x40 6 a5 0x8000 15 ni rfl rfl
  have h7 := testBit_perm_step m 0x80 7 a6 0x800 11 ni rfl rfl
  have h8 := testBit_perm_step m 0x100 8 a7 0x10000000 28 ni rfl rfl
  have h9 := testBit_perm_step m 0x200 9 a8 0x8 3 ni rfl rfl
  have h10 := testBit_perm_step m 0x400 10 a9 0x20 5 ni rfl rfl
  have h11 := testBit_perm_step m 0x800 11 a10 0x1 0 ni rfl rfl
  have h12 := testBit_perm_step m 0x1000 12 a11 0x100000 20 ni rfl rfl
  have h13 := testBit_perm_step m 0x2000 13 a12 0x20000000 29 ni rfl rfl
  have h14 := testBit_perm_step m 0x4000 14 a13 0x200000 21 ni rfl rfl
  have h15 := testBit_perm_step m 0x8000 15 a14 0x400000 22 ni rfl rfl
  have h16 := testBit_perm_step m 0x10000 16 a15 0x40 6 ni rfl rfl
  have h17 := testBit_perm_step m 0x20000 17 a16 0x10000 16 ni rfl rfl
  have h18 := testBit_perm_step m 0x40000 18 a17 0x800000 23 ni rfl rfl
  have h19 := testBit_perm_step m 0x80000 19 a18 0x1000000 24 ni rfl rfl
  have h20 := testBit_perm_step m 0x100000 20 a19 0x20000 17 ni rfl rfl
  have h21 := testBit_perm_step m 0x200000 21 a20 0x80 7 ni rfl rfl
  have h22 := testBit_perm_step m 0x400000 22 a21 0x40000000 30 ni rfl rfl
  have h23 := testBit_perm_step m 0x800000 23 a22 0x100 8 ni rfl rfl
  have h24 := testBit_perm_step m 0x1000000 24 a23 0x1000 12 ni rfl rfl
  have h25 := testBit_perm_step m 0x2000000 25 a24 0x2000000 25 ni rfl rfl
  have h26 := testBit_perm_step m 0x4000000 26 a25 0x2000 13 ni rfl rfl
  have h27 := testBit_perm_step m 0x8000000 27 a26 0x40000 18 ni rfl rfl
  have h28 := testBit_perm_step m 0x10000000 28 a27 0x80000 19 ni rfl rfl
  have h29 := testBit_perm_step m 0x20000000 29 a28 0x4000000 26 ni rfl rfl
  have h30 := testBit_perm_step m 0x40000000 30 a29 0x8000000 27 ni rfl rfl
  change Nat.testBit a0 ni = _ at h0
  rw [h30, h29, h28, h27, h26, h25, h24, h23, h22, h21,
      h20, h19, h18, h17, h16, h15, h14, h13, h12, h11,
      h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  clear a30 a29 a28 a27 a26 a25 a24 a23 a22 a21 a20 a19 a18 a17 a16 a15 a14 a13 a12 a11
    a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0
    h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11
    h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
  interval_cases ni <;> simp [x31PermOrder, listGetDflt]

/-- Monomial satisfaction `∀ i : Fin 31, m.testBit i = true → x i = true` on `X₃₁`. -/
def origMaskSat (x : Fin 31 → Bool) (m : Nat) : Prop :=
  ∀ i : Fin 31, Nat.testBit m i.1 = true → x i = true

instance instDecidableOrigMaskSat (x : Fin 31 → Bool) (m : Nat) :
    Decidable (origMaskSat x m) := by
  unfold origMaskSat
  infer_instance

private lemma ite_prop_true {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private lemma ite_prop_false {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

def evalOrigMaskZ (x : Fin 31 → Bool) (m : Nat) : Int :=
  if origMaskSat x m then 1 else 0

def evalOrigMaskR (x : Fin 31 → Bool) (m : Nat) : ℝ :=
  ((evalOrigMaskZ x m : Int) : ℝ)

private lemma evalOrigMaskR_zero (x : Fin 31 → Bool) : evalOrigMaskR x 0 = 1 := by
  unfold evalOrigMaskR evalOrigMaskZ
  have hs : origMaskSat x 0 := fun _ h => by simp at h
  rw [ite_prop_true hs]
  norm_num

private lemma evalOrigMaskR_single (x : Fin 31 → Bool) (i : Fin 31) :
    evalOrigMaskR x (Nat.shiftLeft 1 i.1) = if x i then 1 else 0 := by
  unfold evalOrigMaskR evalOrigMaskZ
  have hiff : origMaskSat x (Nat.shiftLeft 1 i.1) ↔ x i = true := by
    unfold origMaskSat
    constructor
    · intro h
      apply h i
      rw [nat_shl_def, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    · intro hxi j hj
      rw [nat_shl_def, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hj
      rwa [Fin.ext hj.symm]
  cases hxi : x i with
  | true =>
    rw [ite_prop_true (hiff.mpr hxi)]
    norm_num
  | false =>
    have hns : ¬ origMaskSat x (Nat.shiftLeft 1 i.1) := by
      intro h; have := hiff.mp h; rw [hxi] at this; exact Bool.noConfusion this
    rw [ite_prop_false hns]
    simp

private lemma evalOrigMaskR_pair (x : Fin 31 → Bool) (i j : Fin 31) :
    evalOrigMaskR x (Nat.lor (Nat.shiftLeft 1 i.1) (Nat.shiftLeft 1 j.1)) =
      if x i && x j then 1 else 0 := by
  unfold evalOrigMaskR evalOrigMaskZ
  have hiff :
      origMaskSat x (Nat.lor (Nat.shiftLeft 1 i.1) (Nat.shiftLeft 1 j.1)) ↔
      (x i && x j) = true := by
    unfold origMaskSat
    simp only [nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩
    · rintro ⟨hi, hj⟩ v (hvi | hvj)
      · rwa [Fin.ext hvi.symm]
      · rwa [Fin.ext hvj.symm]
  cases hxy : (x i && x j) with
  | true =>
    rw [ite_prop_true (hiff.mpr hxy)]
    norm_num
  | false =>
    have hns : ¬ origMaskSat x (Nat.lor (Nat.shiftLeft 1 i.1) (Nat.shiftLeft 1 j.1)) := by
      intro h; have := hiff.mp h; rw [hxy] at this; exact Bool.noConfusion this
    rw [ite_prop_false hns]
    simp

private lemma evalOrigMaskR_tuple (x : Fin 31 → Bool) {p k : Nat}
    (hidx : ∀ a < k, unpackIdx5 p a < 31) :
    evalOrigMaskR x (packTupleMask p k) =
      ∏ a : Fin k,
        if x ⟨if unpackIdx5 p a.1 < 31 then unpackIdx5 p a.1 else 0, by split <;> omega⟩ then
          (1 : ℝ)
        else 0 := by
  unfold evalOrigMaskR evalOrigMaskZ
  let idxFn (a : Fin k) : Fin 31 :=
    ⟨if unpackIdx5 p a.1 < 31 then unpackIdx5 p a.1 else 0, by split <;> omega⟩
  have hiff : origMaskSat x (packTupleMask p k) ↔ (∀ a : Fin k, x (idxFn a) = true) := by
    unfold origMaskSat
    constructor
    · intro hv a
      have ha_lt := hidx a.1 a.2
      have hval : (idxFn a).1 = unpackIdx5 p a.1 := by dsimp [idxFn]; exact ite_prop_true ha_lt _ _
      apply hv (idxFn a)
      rw [testBit_packTupleMask, decide_eq_true_eq]
      exact ⟨a.1, a.2, hval.symm⟩
    · intro ha v hv
      rw [testBit_packTupleMask, decide_eq_true_eq] at hv
      rcases hv with ⟨a, ha_lt, hva⟩
      have h1 := ha ⟨a, ha_lt⟩
      have h2 : idxFn ⟨a, ha_lt⟩ = v := by
        apply Fin.ext
        dsimp [idxFn]
        rw [ite_prop_true (hidx a ha_lt), hva]
      rwa [← h2]
  by_cases hall : ∀ a : Fin k, x (idxFn a) = true
  · rw [ite_prop_true (hiff.mpr hall), Int.cast_one]
    symm
    refine Finset.prod_eq_one fun a _ => ?_
    change (if x (idxFn a) = true then (1 : ℝ) else 0) = 1
    exact ite_prop_true (hall a) _ _
  · rw [ite_prop_false (fun h => hall (hiff.mp h)), Int.cast_zero]
    push Not at hall
    rcases hall with ⟨a0, ha0⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ a0) ?_
    change (if x (idxFn a0) = true then (1 : ℝ) else 0) = 0
    exact ite_prop_false ha0 _ _

def permBit (x : Fin 31 → Bool) (ni : Nat) : Bool :=
  let oi := listGetDflt 0 x31PermOrder ni
  if h : oi < 31 then x ⟨oi, h⟩ else false

def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor (packBits f k) (if f k then 1 <<< k else 0)

def tmOf (x : Fin 31 → Bool) : Nat := packBits (permBit x) 20
def bmOf (x : Fin 31 → Bool) : Nat := packBits (fun b => permBit x (20 + b)) 11

theorem packBits_lt (f : Nat → Bool) : ∀ n : Nat, packBits f n < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [packBits]
  | succ k ih =>
    unfold packBits
    rw [nat_lor_def]
    refine Nat.or_lt_two_pow (lt_trans ih (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))) ?_
    cases f k with
    | false => positivity
    | true =>
      simp only [↓reduceIte, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)

theorem testBit_packBits (f : Nat → Bool) :
    ∀ (n j : Nat), Nat.testBit (packBits f n) j = (decide (j < n) && f j) := by
  intro n
  induction n with
  | zero => intro j; simp [packBits]
  | succ k ih =>
    intro j
    unfold packBits
    rw [nat_lor_def, Nat.testBit_or, ih j]
    by_cases hjk : j = k
    · subst hjk
      have h1 : decide (j < j) = false := by simp
      have h2 : decide (j < j + 1) = true := by simp
      rw [h1, h2]
      cases f j <;> simp [Nat.shiftLeft_eq]
    · by_cases hlt : j < k
      · have h1 : decide (j < k) = true := decide_eq_true hlt
        have h2 : decide (j < k + 1) = true := decide_eq_true (by omega)
        rw [h1, h2]
        cases f k with
        | false => simp
        | true => simp [Nat.shiftLeft_eq, Ne.symm hjk]
      · have h1 : decide (j < k) = false := decide_eq_false hlt
        have h2 : decide (j < k + 1) = false := decide_eq_false (by omega)
        rw [h1, h2]
        cases f k with
        | false => simp
        | true => simp [Nat.shiftLeft_eq, Ne.symm hjk]

theorem tmOf_lt (x : Fin 31 → Bool) : tmOf x < 2 ^ 20 := packBits_lt _ 20
theorem bmOf_lt (x : Fin 31 → Bool) : bmOf x < 2048 := packBits_lt _ 11

lemma submask_iff_testBit {a b n : Nat} (ha : a < 2 ^ n) :
    Nat.land a b = a ↔ ∀ j < n, Nat.testBit a j = true → Nat.testBit b j = true := by
  rw [nat_land_def]
  constructor
  · intro h j _ haj
    have h1 := congrArg (fun w => Nat.testBit w j) h
    rw [Nat.testBit_and, haj, Bool.true_and] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hlt : j < n
    · cases haj : Nat.testBit a j with
      | false => simp
      | true => simp [h j hlt haj]
    · have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have haj : Nat.testBit a j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)
      simp [haj]

theorem evalOrigMaskZ_eq_perm_submask (x : Fin 31 → Bool) {origM tmR bm : Nat}
    (htmR : tmR < 2 ^ 20) (hbm : bm < 2048)
    (hperm : permMask31Fast origM = Nat.lor tmR (Nat.shiftLeft bm 20)) :
    evalOrigMaskZ x origM =
      if Nat.land tmR (tmOf x) = tmR ∧ Nat.land bm (bmOf x) = bm then 1 else 0 := by
  unfold evalOrigMaskZ
  have hiff : origMaskSat x origM ↔
      (Nat.land tmR (tmOf x) = tmR ∧ Nat.land bm (bmOf x) = bm) := by
    rw [submask_iff_testBit htmR, submask_iff_testBit (n := 11) hbm]
    unfold origMaskSat
    constructor
    · intro horig
      refine ⟨fun u hu htu => ?_, fun b hb hbb => ?_⟩
      · rw [tmOf, testBit_packBits, decide_eq_true hu, Bool.true_and]
        have hp := testBit_permMask31Fast (ni := u) (by omega) origM
        rw [hperm, nat_lor_def, nat_shl_def, Nat.testBit_or,
          Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ (20 ≤ u)), Bool.false_and,
          Bool.or_false, htu] at hp
        have hoi_lt : listGetDflt 0 x31PermOrder u < 31 := (x31_perm_bijection (by omega)).1
        unfold permBit
        simp only [hoi_lt, ↓reduceDIte]
        exact horig ⟨listGetDflt 0 x31PermOrder u, hoi_lt⟩ hp.symm
      · rw [bmOf, testBit_packBits, decide_eq_true hb, Bool.true_and]
        have hp := testBit_permMask31Fast (ni := 20 + b) (by omega) origM
        have htm0 : Nat.testBit tmR (20 + b) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le htmR
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [hperm, nat_lor_def, nat_shl_def, Nat.testBit_or, htm0, Bool.false_or,
          Nat.testBit_shiftLeft, decide_eq_true (by omega : 20 ≤ 20 + b), Bool.true_and,
          Nat.add_sub_cancel_left, hbb] at hp
        have hoi_lt : listGetDflt 0 x31PermOrder (20 + b) < 31 :=
          (x31_perm_bijection (by omega)).1
        unfold permBit
        simp only [hoi_lt, ↓reduceDIte]
        exact horig ⟨listGetDflt 0 x31PermOrder (20 + b), hoi_lt⟩ hp.symm
    · rintro ⟨htop, hbot⟩ i hmi
      let ni := listGetDflt 0 x31InvPerm i.1
      have hbij := x31_perm_bijection i.2
      have hni_lt : ni < 31 := hbij.2.1
      have hP_ni : listGetDflt 0 x31PermOrder ni = i.1 := hbij.2.2.2
      have hp := testBit_permMask31Fast hni_lt origM
      rw [hP_ni, hmi, hperm, nat_lor_def, nat_shl_def, Nat.testBit_or] at hp
      by_cases h20 : ni < 20
      · rw [Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ (20 ≤ ni)),
          Bool.false_and, Bool.or_false] at hp
        have ht := htop ni h20 hp
        rw [tmOf, testBit_packBits, decide_eq_true h20, Bool.true_and] at ht
        unfold permBit at ht
        simp only [hP_ni, i.2, ↓reduceDIte] at ht
        exact ht
      · let b := ni - 20
        have hb_lt : b < 11 := by omega
        have hni_eq : ni = 20 + b := by omega
        have htm0 : Nat.testBit tmR ni = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le htmR
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [htm0, Bool.false_or, Nat.testBit_shiftLeft,
          decide_eq_true (by omega : 20 ≤ ni), Bool.true_and] at hp
        have hb := hbot b hb_lt hp
        rw [bmOf, testBit_packBits, decide_eq_true hb_lt, Bool.true_and] at hb
        unfold permBit at hb
        rw [← hni_eq] at hb
        simp only [hP_ni, i.2, ↓reduceDIte] at hb
        exact hb
  by_cases hc : Nat.land tmR (tmOf x) = tmR ∧ Nat.land bm (bmOf x) = bm
  · rw [ite_prop_true (hiff.mpr hc), ite_prop_true hc]
  · rw [ite_prop_false (fun h => hc (hiff.mp h)), ite_prop_false hc]

/-- Band-level positive and negative 80-bit slot accumulators matching `x31SlotBand*`. -/
noncomputable def computeBandPNGen (bi : Nat)
    (B L1 L2 L3 L4 : List (Nat × Nat)) : PairNat :=
  PairNat.casesOn (motive := fun _ => PairNat) (accumBaseBandList bi B 0 0) fun p0 n0 =>
  PairNat.casesOn (motive := fun _ => PairNat) (accumCongBandList bi L1 p0 n0) fun p1 n1 =>
  PairNat.casesOn (motive := fun _ => PairNat) (accumCongBandList bi L2 p1 n1) fun p2 n2 =>
  PairNat.casesOn (motive := fun _ => PairNat) (accumCongBandList bi L3 p2 n2) fun p3 n3 =>
    accumCongBandList bi L4 p3 n3

noncomputable def computeBandPN (bi : Nat) : PairNat :=
  computeBandPNGen bi x31BaseTermBlobs
    smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs

noncomputable def slotAccCoeffZ (s : Nat) : Int :=
  let pn := computeBandPN (Nat.shiftRight s 12)
  (slot80 pn.a (Nat.land s 0xfff) : Int) - (slot80 pn.b (Nat.land s 0xfff) : Int)

private lemma accumCongBandList_append (bi : Nat) (L1 L2 : List (Nat × Nat)) (p n : Nat) :
    accumCongBandList bi (List.append L1 L2) p n =
      PairNat.casesOn (motive := fun _ => PairNat) (accumCongBandList bi L1 p n)
        (fun p1 n1 => accumCongBandList bi L2 p1 n1) := by
  induction L1 generalizing p n with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨cnt, blob⟩
    change PairNat.casesOn (motive := fun _ => PairNat) (accumCongBand16 bi fuel16 cnt blob p n)
        (fun p1 n1 => accumCongBandList bi (List.append tl L2) p1 n1) =
      PairNat.casesOn (motive := fun _ => PairNat)
        (PairNat.casesOn (motive := fun _ => PairNat) (accumCongBand16 bi fuel16 cnt blob p n)
          (fun p1 n1 => accumCongBandList bi tl p1 n1))
        (fun p1 n1 => accumCongBandList bi L2 p1 n1)
    rcases accumCongBand16 bi fuel16 cnt blob p n with ⟨pa, na⟩
    exact ih pa na

private lemma computeBandPNGen_eq_append (bi : Nat) (B L1 L2 L3 L4 : List (Nat × Nat)) :
    computeBandPNGen bi B L1 L2 L3 L4 =
      PairNat.casesOn (motive := fun _ => PairNat) (accumBaseBandList bi B 0 0)
        (fun p0 n0 => accumCongBandList bi
          (List.append L1 (List.append L2 (List.append L3 L4))) p0 n0) := by
  unfold computeBandPNGen
  rcases accumBaseBandList bi B 0 0 with ⟨p0, n0⟩
  dsimp only
  rw [accumCongBandList_append]
  rcases accumCongBandList bi L1 p0 n0 with ⟨p1, n1⟩
  dsimp only
  rw [accumCongBandList_append]
  rcases accumCongBandList bi L2 p1 n1 with ⟨p2, n2⟩
  dsimp only
  rw [accumCongBandList_append]

private lemma computeBandPN_eq_all (bi : Nat) :
    computeBandPN bi =
      PairNat.casesOn (motive := fun _ => PairNat) (accumBaseBandList bi x31BaseTermBlobs 0 0)
        (fun p0 n0 => accumCongBandList bi x31AllCongBlobs p0 n0) :=
  computeBandPNGen_eq_append bi x31BaseTermBlobs
    smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs

def baseSlotContrib (s : Nat) (e : Nat × Bool × Nat) : Int :=
  if e.1 = s then
    if e.2.1 then -(e.2.2 : Int) else (e.2.2 : Int)
  else 0

def congSlotContrib (s : Nat) (r : RawCongRec) : Int :=
  let wt : Int := ((r.mag * 3125 : Nat) : Int)
  (if r.sI = s then (if r.neg then -wt else wt) else 0) +
  (if r.sJ = s then (if !r.neg then -wt else wt) else 0)

private lemma shr12_land_fff_iff {sl bi off : Nat} (hoff : off < 4096) :
    (Nat.beq (Nat.shiftRight sl 12) bi = true ∧ Nat.land sl 0xfff = off) ↔
      sl = 4096 * bi + off := by
  have hshr : Nat.shiftRight sl 12 = sl / 4096 := by
    rw [nat_shr_def, Nat.shiftRight_eq_div_pow]
  have hland : Nat.land sl 0xfff = sl % 4096 := by
    have hm : (0xfff : Nat) = 2 ^ 12 - 1 := by norm_num
    rw [nat_land_def, hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.beq_eq, hshr, hland]
  omega

private lemma ite_app2 {α β γ : Type} (b : Bool) (f : α → β → γ)
    (x1 x2 : α) (y1 y2 : β) :
    (if b then f x1 y1 else f x2 y2) = f (if b then x1 else x2) (if b then y1 else y2) := by
  cases b <;> rfl

private lemma bound_drop_one {M c K B : Nat} (h : M + (c + 1) * K < B) :
    M + c * K < B :=
  lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.le_succ c)) M) h

private lemma bound_shift_one {M c K B : Nat} (h : M + (c + 1) * K < B) :
    (M + K) + c * K < B := by
  have heq : (M + K) + c * K = M + (c + 1) * K := by ring
  rwa [heq]

private lemma add_lt_of_step {a w M c K B : Nat}
    (ha : a ≤ M) (hw : w < K) (h : M + (c + 1) * K < B) :
    a + w < B := by
  have h1 : a + w < M + 1 * K := by
    rw [one_mul]
    exact Nat.add_lt_add_of_le_of_lt ha hw
  have h2 : M + 1 * K ≤ M + (c + 1) * K :=
    Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.succ_pos c)) M
  exact lt_trans (lt_of_lt_of_le h1 h2) h

private lemma le_step_mul {a M c K : Nat} (ha : a ≤ M + c * K) :
    a ≤ M + (c + 1) * K :=
  le_trans ha (Nat.add_le_add_left (Nat.mul_le_mul_right K (Nat.le_succ c)) M)

private lemma accumBaseBand16_sound (bi : Nat) :
    ∀ (f cnt blob pB nB M : Nat),
      cnt ≤ f →
      M + cnt * 2 ^ 63 < 2 ^ 80 →
      (∀ off, slot80 pB off ≤ M ∧ slot80 nB off ≤ M) →
      (∀ off,
        slot80 (accumBaseBand16 bi (fuelOfNat f) cnt blob pB nB).a off ≤ M + cnt * 2 ^ 63 ∧
        slot80 (accumBaseBand16 bi (fuelOfNat f) cnt blob pB nB).b off ≤ M + cnt * 2 ^ 63) ∧
      (∀ off < 4096,
        (slot80 (accumBaseBand16 bi (fuelOfNat f) cnt blob pB nB).a off : Int) -
          (slot80 (accumBaseBand16 bi (fuelOfNat f) cnt blob pB nB).b off : Int) =
          (slot80 pB off : Int) - (slot80 nB off : Int) +
            ((decodeBaseBlobs16 (fuelOfNat f) cnt blob).map
              (baseSlotContrib (4096 * bi + off))).sum) := by
  intro f
  induction f with
  | zero =>
    intro cnt blob pB nB M hcf _ hM
    have hc0 : cnt = 0 := by omega
    subst hc0
    refine ⟨fun off => ?_, fun _ _ => ?_⟩
    · change slot80 pB off ≤ M + 0 * 2 ^ 63 ∧ slot80 nB off ≤ M + 0 * 2 ^ 63
      rw [Nat.zero_mul, Nat.add_zero]; exact hM off
    · change (slot80 pB _ : Int) - (slot80 nB _ : Int) =
        (slot80 pB _ : Int) - (slot80 nB _ : Int) + 0
      omega
  | succ f ih =>
    intro cnt blob pB nB M hcf hbound hM
    cases cnt with
    | zero =>
      refine ⟨fun off => ?_, fun _ _ => ?_⟩
      · change slot80 pB off ≤ M + 0 * 2 ^ 63 ∧ slot80 nB off ≤ M + 0 * 2 ^ 63
        rw [Nat.zero_mul, Nat.add_zero]; exact hM off
      · change (slot80 pB _ : Int) - (slot80 nB _ : Int) =
          (slot80 pB _ : Int) - (slot80 nB _ : Int) + 0
        omega
    | succ c1 =>
      let sl := Nat.land blob 0xffff
      let ng := Nat.beq (Nat.land (Nat.shiftRight blob 16) 1) 1
      let wt := Nat.land (Nat.shiftRight blob 17) 0x7fffffffffffffff
      have hwt_lt : wt < 2 ^ 63 := by
        dsimp only [wt]
        have hm : (0x7fffffffffffffff : Nat) = 2 ^ 63 - 1 := by norm_num
        rw [nat_land_def, hm, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by positivity)
      have hwt80 : wt < 2 ^ 80 := lt_trans hwt_lt (by norm_num)
      have hdec : decodeBaseBlobs16 (fuelOfNat (f + 1)) (c1 + 1) blob =
          (sl, ng, wt) :: decodeBaseBlobs16 (fuelOfNat f) c1 (Nat.shiftRight blob 80) := rfl
      have hstep :
          accumBaseBand16 bi (fuelOfNat (f + 1)) (c1 + 1) blob pB nB =
            if !(Nat.beq (Nat.shiftRight sl 12) bi) then
              accumBaseBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 80) pB nB
            else
              let term := Nat.shiftLeft wt (Nat.mul 80 (Nat.land sl 0xfff))
              if ng then
                accumBaseBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 80) pB (Nat.add nB term)
              else
                accumBaseBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 80) (Nat.add pB term) nB := rfl
      rw [hstep, hdec]
      cases hhit : Nat.beq (Nat.shiftRight sl 12) bi with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
        rcases ih c1 (Nat.shiftRight blob 80) pB nB M (by omega)
          (bound_drop_one hbound) hM with ⟨hB1, hV1⟩
        refine ⟨fun off => ⟨le_step_mul (hB1 off).1, le_step_mul (hB1 off).2⟩, fun off hoff => ?_⟩
        rw [hV1 off hoff]
        have hne : sl ≠ 4096 * bi + off := by
          intro heq
          have h1 := (shr12_land_fff_iff hoff).mpr heq
          rw [hhit] at h1
          exact Bool.noConfusion h1.1
        simp only [baseSlotContrib, hne, ↓reduceIte, zero_add]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        let j := Nat.land sl 0xfff
        let term := Nat.shiftLeft wt (80 * j)
        have hadd_p : ∀ off, slot80 pB off + slot80 term off < 2 ^ 80 := by
          intro off
          rw [slot80_shl_single hwt80 j off]
          by_cases hoj : off = j
          · rw [ite_prop_true hoj]
            exact add_lt_of_step (hM off).1 hwt_lt hbound
          · rw [ite_prop_false hoj, Nat.add_zero]
            exact slot80_lt pB off
        have hadd_n : ∀ off, slot80 nB off + slot80 term off < 2 ^ 80 := by
          intro off
          rw [slot80_shl_single hwt80 j off]
          by_cases hoj : off = j
          · rw [ite_prop_true hoj]
            exact add_lt_of_step (hM off).2 hwt_lt hbound
          · rw [ite_prop_false hoj, Nat.add_zero]
            exact slot80_lt nB off
        have hM1_eq : (M + 2 ^ 63) + c1 * 2 ^ 63 = M + (c1 + 1) * 2 ^ 63 := by ring
        cases hng : ng with
        | true =>
          simp only [↓reduceIte, nat_mul_def, nat_add_def]
          have hMn : ∀ off, slot80 pB off ≤ M + 2 ^ 63 ∧ slot80 (nB + term) off ≤ M + 2 ^ 63 := by
            intro off
            rw [slot80_add hadd_n, slot80_shl_single hwt80 j off]
            have hm := hM off
            by_cases hoj : off = j
            · rw [ite_prop_true hoj]
              exact ⟨le_trans hm.1 (Nat.le_add_right _ _), Nat.add_le_add hm.2 (le_of_lt hwt_lt)⟩
            · rw [ite_prop_false hoj, Nat.add_zero]
              exact ⟨le_trans hm.1 (Nat.le_add_right _ _), le_trans hm.2 (Nat.le_add_right _ _)⟩
          rcases ih c1 (Nat.shiftRight blob 80) pB (nB + term) (M + 2 ^ 63)
            (by omega) (bound_shift_one hbound) hMn with ⟨hB1, hV1⟩
          refine ⟨fun off => by rw [← hM1_eq]; exact hB1 off, fun off hoff => ?_⟩
          rw [hV1 off hoff, slot80_add hadd_n, slot80_shl_single hwt80 j off]
          have hiff : (off = j) ↔ (sl = 4096 * bi + off) := by
            rw [← shr12_land_fff_iff hoff, hhit]
            exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
          by_cases hoj : off = j
          · have hsl : sl = 4096 * bi + off := hiff.mp hoj
            rw [ite_prop_true hoj]
            dsimp only [baseSlotContrib]
            rw [ite_prop_true hsl]
            simp only [↓reduceIte]
            push_cast
            ring
          · have hnsl : sl ≠ 4096 * bi + off := fun h => hoj (hiff.mpr h)
            rw [ite_prop_false hoj]
            dsimp only [baseSlotContrib]
            rw [ite_prop_false hnsl]
            simp only [Nat.add_zero, zero_add]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def, nat_add_def]
          have hMp : ∀ off, slot80 (pB + term) off ≤ M + 2 ^ 63 ∧ slot80 nB off ≤ M + 2 ^ 63 := by
            intro off
            rw [slot80_add hadd_p, slot80_shl_single hwt80 j off]
            have hm := hM off
            by_cases hoj : off = j
            · rw [ite_prop_true hoj]
              exact ⟨Nat.add_le_add hm.1 (le_of_lt hwt_lt), le_trans hm.2 (Nat.le_add_right _ _)⟩
            · rw [ite_prop_false hoj, Nat.add_zero]
              exact ⟨le_trans hm.1 (Nat.le_add_right _ _), le_trans hm.2 (Nat.le_add_right _ _)⟩
          rcases ih c1 (Nat.shiftRight blob 80) (pB + term) nB (M + 2 ^ 63)
            (by omega) (bound_shift_one hbound) hMp with ⟨hB1, hV1⟩
          refine ⟨fun off => by rw [← hM1_eq]; exact hB1 off, fun off hoff => ?_⟩
          rw [hV1 off hoff, slot80_add hadd_p, slot80_shl_single hwt80 j off]
          have hiff : (off = j) ↔ (sl = 4096 * bi + off) := by
            rw [← shr12_land_fff_iff hoff, hhit]
            exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
          by_cases hoj : off = j
          · have hsl : sl = 4096 * bi + off := hiff.mp hoj
            rw [ite_prop_true hoj]
            dsimp only [baseSlotContrib]
            rw [ite_prop_true hsl]
            simp only [Bool.false_eq_true, ↓reduceIte]
            push_cast
            ring
          · have hnsl : sl ≠ 4096 * bi + off := fun h => hoj (hiff.mpr h)
            rw [ite_prop_false hoj]
            dsimp only [baseSlotContrib]
            rw [ite_prop_false hnsl]
            simp only [Nat.add_zero, zero_add]

private lemma checkBaseChunksLe16_tot_le :
    ∀ (L : List (Nat × Nat)) (tot : Nat),
      checkBaseChunksLe16 L tot = true → tot ≤ 420 := by
  intro L
  induction L with
  | nil =>
    intro tot h
    change Nat.ble tot 420 = true at h
    exact Nat.ble_eq.mp h
  | cons hd rest ih =>
    rcases hd with ⟨cnt, blob⟩
    intro tot h
    have hs : checkBaseChunksLe16 ((cnt, blob) :: rest) tot =
        (if Nat.ble cnt 16 then checkBaseChunksLe16 rest (Nat.add tot cnt) else false) := rfl
    rw [hs] at h
    cases hc : Nat.ble cnt 16 with
    | false => simp [hc] at h
    | true =>
      simp only [hc, ↓reduceIte] at h
      have hrec := ih (Nat.add tot cnt) h
      rw [nat_add_def] at hrec
      omega

private lemma accumBaseBandList_sound (bi : Nat) :
    ∀ (L : List (Nat × Nat)) (tot pB nB : Nat),
      checkBaseChunksLe16 L tot = true →
      (∀ off, slot80 pB off ≤ tot * 2 ^ 63 ∧ slot80 nB off ≤ tot * 2 ^ 63) →
      (∀ off,
        slot80 (accumBaseBandList bi L pB nB).a off ≤ 420 * 2 ^ 63 ∧
        slot80 (accumBaseBandList bi L pB nB).b off ≤ 420 * 2 ^ 63) ∧
      (∀ off < 4096,
        (slot80 (accumBaseBandList bi L pB nB).a off : Int) -
          (slot80 (accumBaseBandList bi L pB nB).b off : Int) =
          (slot80 pB off : Int) - (slot80 nB off : Int) +
            ((decodeAllBaseTerms L).map (baseSlotContrib (4096 * bi + off))).sum) := by
  intro L
  induction L with
  | nil =>
    intro tot pB nB hchk hM
    change Nat.ble tot 420 = true at hchk
    rw [Nat.ble_eq] at hchk
    refine ⟨fun off => ?_, fun _ _ => ?_⟩
    · have hm := hM off
      have hle : tot * 2 ^ 63 ≤ 420 * 2 ^ 63 := Nat.mul_le_mul_right _ hchk
      exact ⟨le_trans hm.1 hle, le_trans hm.2 hle⟩
    · change (slot80 pB _ : Int) - (slot80 nB _ : Int) = _
      simp [decodeAllBaseTerms]
  | cons hd rest ih =>
    rcases hd with ⟨cnt, blob⟩
    intro tot pB nB hchk hM
    have hcs : checkBaseChunksLe16 ((cnt, blob) :: rest) tot =
        (if Nat.ble cnt 16 then checkBaseChunksLe16 rest (Nat.add tot cnt) else false) := rfl
    rw [hcs] at hchk
    cases hle16 : Nat.ble cnt 16 with
    | false => simp [hle16] at hchk
    | true =>
      simp only [hle16, ↓reduceIte] at hchk
      have hcnt16 : cnt ≤ 16 := Nat.ble_eq.mp hle16
      have htot_le : tot + cnt ≤ 420 := by
        have h1 := checkBaseChunksLe16_tot_le rest (Nat.add tot cnt) hchk
        rwa [nat_add_def] at h1
      have hbound : tot * 2 ^ 63 + cnt * 2 ^ 63 < 2 ^ 80 := by
        calc tot * 2 ^ 63 + cnt * 2 ^ 63
            = (tot + cnt) * 2 ^ 63 := by ring
          _ ≤ 420 * 2 ^ 63 := Nat.mul_le_mul_right _ htot_le
          _ < 2 ^ 80 := by norm_num
      rcases accumBaseBand16_sound bi 16 cnt blob pB nB (tot * 2 ^ 63) hcnt16 hbound hM with
        ⟨hB1, hV1⟩
      rw [fuelOfNat_16] at hB1 hV1
      rcases h1 : accumBaseBand16 bi fuel16 cnt blob pB nB with ⟨p1, n1⟩
      rw [h1] at hB1 hV1
      have heq_tot : tot * 2 ^ 63 + cnt * 2 ^ 63 = (Nat.add tot cnt) * 2 ^ 63 := by
        rw [nat_add_def]; ring
      have hB1' : ∀ off,
          slot80 p1 off ≤ (Nat.add tot cnt) * 2 ^ 63 ∧
          slot80 n1 off ≤ (Nat.add tot cnt) * 2 ^ 63 := by
        intro off; rw [← heq_tot]; exact hB1 off
      rcases ih (Nat.add tot cnt) p1 n1 hchk hB1' with ⟨hB2, hV2⟩
      have hstep_list : accumBaseBandList bi ((cnt, blob) :: rest) pB nB =
          accumBaseBandList bi rest p1 n1 := by
        change PairNat.casesOn (motive := fun _ => PairNat)
          (accumBaseBand16 bi fuel16 cnt blob pB nB)
          (fun pa na => accumBaseBandList bi rest pa na) = _
        rw [h1]
      rw [hstep_list]
      refine ⟨hB2, fun off hoff => ?_⟩
      rw [hV2 off hoff, hV1 off hoff]
      have happ : List.append (decodeBaseBlobs16 fuel16 cnt blob) (decodeAllBaseTerms rest) =
          decodeBaseBlobs16 fuel16 cnt blob ++ decodeAllBaseTerms rest := rfl
      change _ = _ + (((List.append (decodeBaseBlobs16 fuel16 cnt blob)
        (decodeAllBaseTerms rest)).map (baseSlotContrib (4096 * bi + off))).sum)
      rw [happ, List.map_append, List.sum_append]
      ring

private lemma congUpd_sound (bi s : Nat) (isN : Bool) {wt M : Nat} (p0 n0 : Nat)
    (hwt : wt < 2 ^ 56)
    (hbound : M + 2 ^ 56 < 2 ^ 80)
    (hM : ∀ off, slot80 p0 off ≤ M ∧ slot80 n0 off ≤ M) :
    let term := Nat.shiftLeft wt (Nat.mul 80 (Nat.land s 0xfff))
    let p1 := if isN then p0 else Nat.add p0 term
    let n1 := if isN then Nat.add n0 term else n0
    (∀ off, slot80 p1 off ≤ M + 2 ^ 56 ∧ slot80 n1 off ≤ M + 2 ^ 56) ∧
    (∀ off < 4096,
      Nat.beq (Nat.shiftRight s 12) bi = true →
      (slot80 p1 off : Int) - (slot80 n1 off : Int) =
        (slot80 p0 off : Int) - (slot80 n0 off : Int) +
          (if s = 4096 * bi + off then (if isN then -(wt : Int) else (wt : Int)) else 0)) := by
  intro term p1 n1
  have hwt80 : wt < 2 ^ 80 := lt_trans hwt (by norm_num)
  let j := Nat.land s 0xfff
  have hterm_eq : term = Nat.shiftLeft wt (80 * j) := rfl
  have hadd_p : ∀ off, slot80 p0 off + slot80 term off < 2 ^ 80 := by
    intro off
    rw [hterm_eq, slot80_shl_single hwt80 j off]
    by_cases hoj : off = j
    · rw [ite_prop_true hoj]
      exact lt_trans (Nat.add_lt_add_of_le_of_lt (hM off).1 hwt) hbound
    · rw [ite_prop_false hoj, Nat.add_zero]
      exact slot80_lt p0 off
  have hadd_n : ∀ off, slot80 n0 off + slot80 term off < 2 ^ 80 := by
    intro off
    rw [hterm_eq, slot80_shl_single hwt80 j off]
    by_cases hoj : off = j
    · rw [ite_prop_true hoj]
      exact lt_trans (Nat.add_lt_add_of_le_of_lt (hM off).2 hwt) hbound
    · rw [ite_prop_false hoj, Nat.add_zero]
      exact slot80_lt n0 off
  cases isN with
  | true =>
    dsimp only [p1, n1]
    simp only [↓reduceIte, nat_add_def]
    refine ⟨fun off => ?_, fun off hoff hhit => ?_⟩
    · rw [slot80_add hadd_n, hterm_eq, slot80_shl_single hwt80 j off]
      have hm := hM off
      by_cases hoj : off = j
      · rw [ite_prop_true hoj]
        exact ⟨le_trans hm.1 (Nat.le_add_right _ _), Nat.add_le_add hm.2 (le_of_lt hwt)⟩
      · rw [ite_prop_false hoj, Nat.add_zero]
        exact ⟨le_trans hm.1 (Nat.le_add_right _ _), le_trans hm.2 (Nat.le_add_right _ _)⟩
    · rw [slot80_add hadd_n, hterm_eq, slot80_shl_single hwt80 j off]
      have hiff : (off = j) ↔ (s = 4096 * bi + off) := by
        rw [← shr12_land_fff_iff hoff, hhit]
        exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
      by_cases hoj : off = j
      · rw [ite_prop_true hoj, ite_prop_true (hiff.mp hoj)]
        push_cast; ring
      · have hns : s ≠ 4096 * bi + off := fun h => hoj (hiff.mpr h)
        rw [ite_prop_false hoj, ite_prop_false hns, Nat.add_zero, add_zero]
  | false =>
    dsimp only [p1, n1]
    simp only [Bool.false_eq_true, ↓reduceIte, nat_add_def]
    refine ⟨fun off => ?_, fun off hoff hhit => ?_⟩
    · rw [slot80_add hadd_p, hterm_eq, slot80_shl_single hwt80 j off]
      have hm := hM off
      by_cases hoj : off = j
      · rw [ite_prop_true hoj]
        exact ⟨Nat.add_le_add hm.1 (le_of_lt hwt), le_trans hm.2 (Nat.le_add_right _ _)⟩
      · rw [ite_prop_false hoj, Nat.add_zero]
        exact ⟨le_trans hm.1 (Nat.le_add_right _ _), le_trans hm.2 (Nat.le_add_right _ _)⟩
    · rw [slot80_add hadd_p, hterm_eq, slot80_shl_single hwt80 j off]
      have hiff : (off = j) ↔ (s = 4096 * bi + off) := by
        rw [← shr12_land_fff_iff hoff, hhit]
        exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
      by_cases hoj : off = j
      · rw [ite_prop_true hoj, ite_prop_true (hiff.mp hoj)]
        push_cast; ring
      · have hns : s ≠ 4096 * bi + off := fun h => hoj (hiff.mpr h)
        rw [ite_prop_false hoj, ite_prop_false hns, Nat.add_zero, add_zero]

private lemma accumCongBand16_sound (bi : Nat) :
    ∀ (f cnt blob pB nB M : Nat),
      cnt ≤ f →
      checkCongBlobMag16 (fuelOfNat f) cnt blob = true →
      M + cnt * 2 ^ 57 < 2 ^ 80 →
      (∀ off, slot80 pB off ≤ M ∧ slot80 nB off ≤ M) →
      (∀ off,
        slot80 (accumCongBand16 bi (fuelOfNat f) cnt blob pB nB).a off ≤ M + cnt * 2 ^ 57 ∧
        slot80 (accumCongBand16 bi (fuelOfNat f) cnt blob pB nB).b off ≤ M + cnt * 2 ^ 57) ∧
      (∀ off < 4096,
        (slot80 (accumCongBand16 bi (fuelOfNat f) cnt blob pB nB).a off : Int) -
          (slot80 (accumCongBand16 bi (fuelOfNat f) cnt blob pB nB).b off : Int) =
          (slot80 pB off : Int) - (slot80 nB off : Int) +
            ((decodeCongBlob16 (fuelOfNat f) cnt blob).map
              (congSlotContrib (4096 * bi + off))).sum) := by
  intro f
  induction f with
  | zero =>
    intro cnt blob pB nB M hcf _ _ hM
    have hc0 : cnt = 0 := by omega
    subst hc0
    refine ⟨fun off => ?_, fun _ _ => ?_⟩
    · change slot80 pB off ≤ M + 0 * 2 ^ 57 ∧ slot80 nB off ≤ M + 0 * 2 ^ 57
      rw [Nat.zero_mul, Nat.add_zero]; exact hM off
    · change (slot80 pB _ : Int) - (slot80 nB _ : Int) =
        (slot80 pB _ : Int) - (slot80 nB _ : Int) + 0
      omega
  | succ f ih =>
    intro cnt blob pB nB M hcf hmag hbound hM
    cases cnt with
    | zero =>
      refine ⟨fun off => ?_, fun _ _ => ?_⟩
      · change slot80 pB off ≤ M + 0 * 2 ^ 57 ∧ slot80 nB off ≤ M + 0 * 2 ^ 57
        rw [Nat.zero_mul, Nat.add_zero]; exact hM off
      · change (slot80 pB _ : Int) - (slot80 nB _ : Int) =
          (slot80 pB _ : Int) - (slot80 nB _ : Int) + 0
        omega
    | succ c1 =>
      let k := Nat.land blob 15
      let pI := Nat.land (Nat.shiftRight blob 4) MASK50
      let pJ := Nat.land (Nat.shiftRight blob 54) MASK50
      let neg := Nat.beq (Nat.land (Nat.shiftRight blob 104) 1) 1
      let mag := Nat.land (Nat.shiftRight blob 105) MASK55
      let sI := Nat.land (Nat.shiftRight blob 160) 0xffff
      let sJ := Nat.land (Nat.shiftRight blob 176) 0xffff
      let hitI := Nat.beq (Nat.shiftRight sI 12) bi
      let hitJ := Nat.beq (Nat.shiftRight sJ 12) bi
      let wt := Nat.mul mag 3125
      let rec0 : RawCongRec := ⟨k, pI, pJ, neg, mag, sI, sJ⟩
      have hm_step :
          checkCongBlobMag16 (fuelOfNat (f + 1)) (c1 + 1) blob =
            if Nat.ble mag 0x100000000000 then
              checkCongBlobMag16 (fuelOfNat f) c1 (Nat.shiftRight blob 192)
            else false := rfl
      rw [hm_step] at hmag
      cases hle_m : Nat.ble mag 0x100000000000 with
      | false => simp [hle_m] at hmag
      | true =>
        simp only [hle_m, ↓reduceIte] at hmag
        have hmag_le : mag ≤ 0x100000000000 := Nat.ble_eq.mp hle_m
        have hwt_lt : wt < 2 ^ 56 := by
          dsimp only [wt]
          rw [nat_mul_def]
          calc mag * 3125
              ≤ 0x100000000000 * 3125 := Nat.mul_le_mul_right 3125 hmag_le
            _ < 2 ^ 56 := by norm_num
        have hdec : decodeCongBlob16 (fuelOfNat (f + 1)) (c1 + 1) blob =
            rec0 :: decodeCongBlob16 (fuelOfNat f) c1 (Nat.shiftRight blob 192) := rfl
        let tI := Nat.shiftLeft wt (Nat.mul 80 (Nat.land sI 0xfff))
        let tJ := Nat.shiftLeft wt (Nat.mul 80 (Nat.land sJ 0xfff))
        let pI1 := if neg then pB else Nat.add pB tI
        let nI1 := if neg then Nat.add nB tI else nB
        have hstep :
            accumCongBand16 bi (fuelOfNat (f + 1)) (c1 + 1) blob pB nB =
              if !hitI && !hitJ then
                accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pB nB
              else if hitI then
                if hitJ then
                  let pIJ := if !neg then pI1 else Nat.add pI1 tJ
                  let nIJ := if !neg then Nat.add nI1 tJ else nI1
                  accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pIJ nIJ
                else
                  accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pI1 nI1
              else
                let pJ1 := if !neg then pB else Nat.add pB tJ
                let nJ1 := if !neg then Nat.add nB tJ else nB
                accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pJ1 nJ1 := by
          change (if !hitI && !hitJ then
              accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pB nB
            else if hitI then
              if hitJ then
                if neg then
                  if !neg then accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pB (Nat.add (Nat.add nB tI) tJ)
                  else accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) (Nat.add pB tJ) (Nat.add nB tI)
                else
                  if !neg then accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) (Nat.add pB tI) (Nat.add nB tJ)
                  else accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) (Nat.add (Nat.add pB tI) tJ) nB
              else
                if neg then accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pB (Nat.add nB tI)
                else accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) (Nat.add pB tI) nB
            else
              if !neg then accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) pB (Nat.add nB tJ)
              else accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192) (Nat.add pB tJ) nB) = _
          dsimp only [pI1, nI1]
          rw [ite_app2 (!neg) (accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192)),
              ite_app2 (!neg) (accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192)),
              ite_app2 neg (fun a b => accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192)
                (if !neg then a else Nat.add a tJ) (if !neg then Nat.add b tJ else b)),
              ite_app2 neg (accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192)),
              ite_app2 (!neg) (accumCongBand16 bi (fuelOfNat f) c1 (Nat.shiftRight blob 192))]
        rw [hstep, hdec]
        have h2_56_le : (2 : Nat) ^ 56 ≤ 2 ^ 57 := by norm_num
        have h2_56_add : (2 : Nat) ^ 56 + 2 ^ 56 = 2 ^ 57 := by norm_num
        have hM_57 : M + 2 ^ 57 ≤ M + (c1 + 1) * 2 ^ 57 :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left (2 ^ 57) (Nat.succ_pos c1)) M
        have hM56_lt80 : M + 2 ^ 56 < 2 ^ 80 :=
          lt_of_le_of_lt (le_trans (Nat.add_le_add_left h2_56_le M) hM_57) hbound
        have hM56_56_lt80 : (M + 2 ^ 56) + 2 ^ 56 < 2 ^ 80 := by
          have heq : (M + 2 ^ 56) + 2 ^ 56 = M + 2 ^ 57 := by rw [Nat.add_assoc, h2_56_add]
          exact lt_of_le_of_lt (by rw [heq]; exact hM_57) hbound
        have hM1_eq : (M + 2 ^ 57) + c1 * 2 ^ 57 = M + (c1 + 1) * 2 ^ 57 := by ring
        cases hhI : hitI with
        | false =>
          cases hhJ : hitJ with
          | false =>
            simp only [Bool.not_false, Bool.and_self, ↓reduceIte, List.map_cons, List.sum_cons]
            rcases ih c1 (Nat.shiftRight blob 192) pB nB M (by omega) hmag
              (bound_drop_one hbound) hM with ⟨hB1, hV1⟩
            refine ⟨fun off => ⟨le_step_mul (hB1 off).1, le_step_mul (hB1 off).2⟩,
              fun off hoff => ?_⟩
            rw [hV1 off hoff]
            have hnI : sI ≠ 4096 * bi + off := fun h => by
              have h1 := (shr12_land_fff_iff hoff).mpr h
              dsimp only [hitI] at hhI; rw [hhI] at h1; exact Bool.noConfusion h1.1
            have hnJ : sJ ≠ 4096 * bi + off := fun h => by
              have h1 := (shr12_land_fff_iff hoff).mpr h
              dsimp only [hitJ] at hhJ; rw [hhJ] at h1; exact Bool.noConfusion h1.1
            simp only [congSlotContrib, rec0, hnI, hnJ, ↓reduceIte, add_zero, zero_add]
          | true =>
            simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, List.map_cons, List.sum_cons]
            rcases congUpd_sound bi sJ (!neg) pB nB hwt_lt hM56_lt80 hM with ⟨hMJ, hVJ⟩
            have hMJ' : ∀ off,
                slot80 (if !neg then pB else Nat.add pB tJ) off ≤ M + 2 ^ 57 ∧
                slot80 (if !neg then Nat.add nB tJ else nB) off ≤ M + 2 ^ 57 := fun off =>
              ⟨le_trans (hMJ off).1 (Nat.add_le_add_left h2_56_le M),
               le_trans (hMJ off).2 (Nat.add_le_add_left h2_56_le M)⟩
            rcases ih c1 (Nat.shiftRight blob 192) (if !neg then pB else Nat.add pB tJ) (if !neg then Nat.add nB tJ else nB) (M + 2 ^ 57)
              (by omega) hmag (bound_shift_one hbound) hMJ' with ⟨hB1, hV1⟩
            refine ⟨fun off => by rw [← hM1_eq]; exact hB1 off, fun off hoff => ?_⟩
            rw [hV1 off hoff, hVJ off hoff hhJ]
            have hnI : sI ≠ 4096 * bi + off := fun h => by
              have h1 := (shr12_land_fff_iff hoff).mpr h
              dsimp only [hitI] at hhI; rw [hhI] at h1; exact Bool.noConfusion h1.1
            simp only [congSlotContrib, rec0, wt, nat_mul_def, hnI, ↓reduceIte, zero_add]; ring
        | true =>
          cases hhJ : hitJ with
          | false =>
            simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons]
            rcases congUpd_sound bi sI neg pB nB hwt_lt hM56_lt80 hM with ⟨hMI, hVI⟩
            have hMI' : ∀ off, slot80 pI1 off ≤ M + 2 ^ 57 ∧ slot80 nI1 off ≤ M + 2 ^ 57 :=
              fun off =>
                ⟨le_trans (hMI off).1 (Nat.add_le_add_left h2_56_le M),
                 le_trans (hMI off).2 (Nat.add_le_add_left h2_56_le M)⟩
            rcases ih c1 (Nat.shiftRight blob 192) pI1 nI1 (M + 2 ^ 57)
              (by omega) hmag (bound_shift_one hbound) hMI' with ⟨hB1, hV1⟩
            refine ⟨fun off => by rw [← hM1_eq]; exact hB1 off, fun off hoff => ?_⟩
            rw [hV1 off hoff, hVI off hoff hhI]
            have hnJ : sJ ≠ 4096 * bi + off := fun h => by
              have h1 := (shr12_land_fff_iff hoff).mpr h
              dsimp only [hitJ] at hhJ; rw [hhJ] at h1; exact Bool.noConfusion h1.1
            simp only [congSlotContrib, rec0, wt, nat_mul_def, hnJ, ↓reduceIte, add_zero]; ring
          | true =>
            simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons]
            rcases congUpd_sound bi sI neg pB nB hwt_lt hM56_lt80 hM with ⟨hMI, hVI⟩
            rcases congUpd_sound bi sJ (!neg) pI1 nI1 hwt_lt hM56_56_lt80 hMI with ⟨hMIJ, hVIJ⟩
            have hM2_eq : (M + 2 ^ 56 + 2 ^ 56) = M + 2 ^ 57 := by
              rw [Nat.add_assoc, h2_56_add]
            have hMIJ' : ∀ off,
                slot80 (if !neg then pI1 else Nat.add pI1 tJ) off ≤ M + 2 ^ 57 ∧
                slot80 (if !neg then Nat.add nI1 tJ else nI1) off ≤ M + 2 ^ 57 := by
              intro off; rw [← hM2_eq]; exact hMIJ off
            rcases ih c1 (Nat.shiftRight blob 192) (if !neg then pI1 else Nat.add pI1 tJ) (if !neg then Nat.add nI1 tJ else nI1) (M + 2 ^ 57)
              (by omega) hmag (bound_shift_one hbound) hMIJ' with ⟨hB1, hV1⟩
            refine ⟨fun off => by rw [← hM1_eq]; exact hB1 off, fun off hoff => ?_⟩
            rw [hV1 off hoff, hVIJ off hoff hhJ, hVI off hoff hhI]
            simp only [congSlotContrib, rec0, wt, nat_mul_def]
            ring

private lemma checkCongListMeta_tot_le :
    ∀ (L : List (Nat × Nat)) (tot : Nat),
      checkCongListMeta L tot = true → tot ≤ 25000 := by
  intro L
  induction L with
  | nil =>
    intro tot h
    change Nat.ble tot 25000 = true at h
    exact Nat.ble_eq.mp h
  | cons hd rest ih =>
    rcases hd with ⟨cnt, blob⟩
    intro tot h
    have hs : checkCongListMeta ((cnt, blob) :: rest) tot =
        (if !(Nat.ble cnt 16) then false
         else if !(checkCongBlobMag16 fuel16 cnt blob) then false
         else checkCongListMeta rest (Nat.add tot cnt)) := rfl
    rw [hs] at h
    rcases ite_false_left_eq_true h with ⟨_, h⟩
    rcases ite_false_left_eq_true h with ⟨_, h⟩
    have hrec := ih (Nat.add tot cnt) h
    rw [nat_add_def] at hrec
    omega

private lemma accumCongBandList_sound (bi : Nat) :
    ∀ (L : List (Nat × Nat)) (tot pB nB : Nat),
      checkCongListMeta L tot = true →
      (∀ off, slot80 pB off ≤ 420 * 2 ^ 63 + tot * 2 ^ 57 ∧
              slot80 nB off ≤ 420 * 2 ^ 63 + tot * 2 ^ 57) →
      ∀ off < 4096,
        (slot80 (accumCongBandList bi L pB nB).a off : Int) -
          (slot80 (accumCongBandList bi L pB nB).b off : Int) =
          (slot80 pB off : Int) - (slot80 nB off : Int) +
            ((decodeCongList L).map (congSlotContrib (4096 * bi + off))).sum := by
  intro L
  induction L with
  | nil =>
    intro _ pB nB _ _ off _
    change (slot80 pB off : Int) - (slot80 nB off : Int) = _
    simp [decodeCongList]
  | cons hd rest ih =>
    rcases hd with ⟨cnt, blob⟩
    intro tot pB nB hmeta hM
    have hs : checkCongListMeta ((cnt, blob) :: rest) tot =
        (if !(Nat.ble cnt 16) then false
         else if !(checkCongBlobMag16 fuel16 cnt blob) then false
         else checkCongListMeta rest (Nat.add tot cnt)) := rfl
    rw [hs] at hmeta
    rcases ite_false_left_eq_true hmeta with ⟨hle, hmeta⟩
    rcases ite_false_left_eq_true hmeta with ⟨hmg, hmeta⟩
    rw [bnot_eq_false, Nat.ble_eq] at hle
    rw [bnot_eq_false, ← fuelOfNat_16] at hmg
    have htot1 : tot + cnt ≤ 25000 := by
      have h1 := checkCongListMeta_tot_le rest (Nat.add tot cnt) hmeta
      rwa [nat_add_def] at h1
    have hbound : (420 * 2 ^ 63 + tot * 2 ^ 57) + cnt * 2 ^ 57 < 2 ^ 80 := by
      calc (420 * 2 ^ 63 + tot * 2 ^ 57) + cnt * 2 ^ 57
          = 420 * 2 ^ 63 + (tot + cnt) * 2 ^ 57 := by ring
        _ ≤ 420 * 2 ^ 63 + 25000 * 2 ^ 57 :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ htot1) _
        _ < 2 ^ 80 := by norm_num
    rcases accumCongBand16_sound bi 16 cnt blob pB nB (420 * 2 ^ 63 + tot * 2 ^ 57)
      hle hmg hbound hM with ⟨hB1, hV1⟩
    rw [fuelOfNat_16] at hB1 hV1
    rcases h1 : accumCongBand16 bi fuel16 cnt blob pB nB with ⟨p1, n1⟩
    rw [h1] at hB1 hV1
    have heq : (420 * 2 ^ 63 + tot * 2 ^ 57) + cnt * 2 ^ 57 =
        420 * 2 ^ 63 + (Nat.add tot cnt) * 2 ^ 57 := by rw [nat_add_def]; ring
    have hB1' : ∀ off,
        slot80 p1 off ≤ 420 * 2 ^ 63 + (Nat.add tot cnt) * 2 ^ 57 ∧
        slot80 n1 off ≤ 420 * 2 ^ 63 + (Nat.add tot cnt) * 2 ^ 57 := by
      intro off; rw [← heq]; exact hB1 off
    have hV2 := ih (Nat.add tot cnt) p1 n1 hmeta hB1'
    have hstep_list : accumCongBandList bi ((cnt, blob) :: rest) pB nB =
        accumCongBandList bi rest p1 n1 := by
      change PairNat.casesOn (motive := fun _ => PairNat)
        (accumCongBand16 bi fuel16 cnt blob pB nB)
        (fun pa na => accumCongBandList bi rest pa na) = _
      rw [h1]
    intro off hoff
    rw [hstep_list, hV2 off hoff, hV1 off hoff]
    have happ : List.append (decodeCongBlob16 fuel16 cnt blob) (decodeCongList rest) =
        decodeCongBlob16 fuel16 cnt blob ++ decodeCongList rest := rfl
    change _ = _ + (((List.append (decodeCongBlob16 fuel16 cnt blob)
      (decodeCongList rest)).map (congSlotContrib (4096 * bi + off))).sum)
    rw [happ, List.map_append, List.sum_append]
    ring

private lemma slotAccCoeffZ_gen (s : Nat) (B C : List (Nat × Nat))
    (hB : checkBaseChunksLe16 B 0 = true)
    (hC : checkCongListMeta C 0 = true) :
    (slot80 (PairNat.casesOn (motive := fun _ => PairNat)
        (accumBaseBandList (Nat.shiftRight s 12) B 0 0)
        (fun p0 n0 => accumCongBandList (Nat.shiftRight s 12) C p0 n0)).a
        (Nat.land s 0xfff) : Int) -
      (slot80 (PairNat.casesOn (motive := fun _ => PairNat)
        (accumBaseBandList (Nat.shiftRight s 12) B 0 0)
        (fun p0 n0 => accumCongBandList (Nat.shiftRight s 12) C p0 n0)).b
        (Nat.land s 0xfff) : Int) =
      ((decodeAllBaseTerms B).map (baseSlotContrib s)).sum +
      ((decodeCongList C).map (congSlotContrib s)).sum := by
  let bi := Nat.shiftRight s 12
  let off := Nat.land s 0xfff
  have hoff : off < 4096 := by
    dsimp only [off]
    have hm : (0xfff : Nat) = 2 ^ 12 - 1 := by norm_num
    rw [nat_land_def, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  have hs_eq : 4096 * bi + off = s := by
    have h1 := (shr12_land_fff_iff (sl := s) (bi := bi) (off := off) hoff).mp
      ⟨Nat.beq_eq.mpr rfl, rfl⟩
    exact h1.symm
  have hzero0 : ∀ o, slot80 0 o ≤ 0 * 2 ^ 63 ∧ slot80 0 o ≤ 0 * 2 ^ 63 :=
    fun o => by rw [slot80_zero, Nat.zero_mul]; exact ⟨le_rfl, le_rfl⟩
  rcases accumBaseBandList_sound bi B 0 0 0 hB hzero0 with ⟨hB0, hV0⟩
  rcases h0 : accumBaseBandList (Nat.shiftRight s 12) B 0 0 with ⟨p0, n0⟩
  have h0' : accumBaseBandList bi B 0 0 = ⟨p0, n0⟩ := h0
  rw [h0'] at hB0 hV0
  dsimp only
  have hB0' : ∀ o, slot80 p0 o ≤ 420 * 2 ^ 63 + 0 * 2 ^ 57 ∧
                   slot80 n0 o ≤ 420 * 2 ^ 63 + 0 * 2 ^ 57 := by
    intro o; rw [Nat.zero_mul, Nat.add_zero]; exact hB0 o
  have hV1 := accumCongBandList_sound bi C 0 p0 n0 hC hB0' off hoff
  rw [hV1, hV0 off hoff, slot80_zero, hs_eq]
  ring

theorem slotAccCoeffZ_eq_sum (s : Nat) :
    slotAccCoeffZ s =
      ((decodeAllBaseTerms x31BaseTermBlobs).map (baseSlotContrib s)).sum +
      ((decodeCongList x31AllCongBlobs).map (congSlotContrib s)).sum := by
  unfold slotAccCoeffZ
  rw [computeBandPN_eq_all]
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true] at hm
  exact slotAccCoeffZ_gen s x31BaseTermBlobs x31AllCongBlobs
    hm.1.1.1.1.1.1.1.1.1.1.1.1.2 x31CongMeta_valid

private lemma finset_sum_baseSlotContrib (x : Fin 31 → Bool) {sl : Nat} (ng : Bool) (wt : Nat)
    (hsl : sl < 37119) :
    (∑ s ∈ Finset.range 37119,
      ((baseSlotContrib s (sl, ng, wt) : Int) : ℝ) *
        evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) =
    ((if ng then -(wt : Int) else (wt : Int) : Int) : ℝ) *
      evalOrigMaskR x (lookupMask32 x31SlotMaskTrie sl) := by
  rw [Finset.sum_eq_single sl]
  · simp [baseSlotContrib]
  · intro s _ hne
    simp [baseSlotContrib, Ne.symm hne]
  · intro habs; exact absurd (Finset.mem_range.mpr hsl) habs

private lemma checkBaseUs_eval_eq (x : Fin 31 → Bool) :
    ∀ (U : List (Nat × Nat × Bool × Nat)) (B : List (Nat × Bool × Nat)),
      checkUPairsDistRange U = true →
      checkBaseUs x31SlotMaskTrie U B = true →
      (∑ s ∈ Finset.range 37119,
        (((B.map (baseSlotContrib s)).sum : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) =
      (3125 * 17592186044416 : ℝ) *
        ((U.map fun e =>
          if h : e.1 < 31 ∧ e.2.1 < 31 then
            (((if e.2.2.1 then -(Int.ofNat e.2.2.2) else Int.ofNat e.2.2.2 : Int) : ℝ) /
                17592186044416) *
              (if x ⟨e.1, h.1⟩ && x ⟨e.2.1, h.2⟩ then (1 : ℝ) else 0)
          else 0).sum) := by
  intro U
  induction U with
  | nil =>
    intro B _ hB
    cases B with
    | nil => simp
    | cons _ _ => simp [checkBaseUs] at hB
  | cons u0 urest ih =>
    rcases u0 with ⟨i, j, ng, mg⟩
    intro B hup hB
    cases B with
    | nil => simp [checkBaseUs] at hB
    | cons b0 brest =>
      rcases b0 with ⟨sl, sng, swt⟩
      unfold checkUPairsDistRange at hup
      unfold checkBaseUs at hB
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def, nat_mul_def] at hup hB
      have hi : i < 31 := by omega
      have hj : j < 31 := by omega
      have hsl : sl < 37119 := by omega
      have hsng : ng = sng := boolEqB_sound hB.1.1.2
      subst hsng
      have hswt : swt = mg * 3125 := hB.1.2
      subst hswt
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib,
        hi, hj, and_self, ↓reduceDIte, mul_add]
      rw [ih brest hup.2 hB.2, finset_sum_baseSlotContrib x ng (mg * 3125) hsl,
        hB.1.1.1.2, evalOrigMaskR_pair x ⟨i, hi⟩ ⟨j, hj⟩]
      congr 1
      cases (x ⟨i, hi⟩ && x ⟨j, hj⟩) <;> cases ng <;> simp [Nat.cast_mul] <;> ring

private lemma checkBaseLams_eval_eq (x : Fin 31 → Bool) :
    ∀ (L : List (Bool × Nat)) (idx : Nat) (B remU : List (Nat × Bool × Nat))
      (hlen : idx + L.length = 31),
      (∀ k < L.length, listGetDflt (false, 0) x31LamList (idx + k) = listGetDflt (false, 0) L k) →
      checkBaseLams x31SlotMaskTrie idx L B = some remU →
      (∑ s ∈ Finset.range 37119,
        (((B.map (baseSlotContrib s)).sum : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) =
      (3125 * 17592186044416 : ℝ) *
        (∑ k : Fin L.length,
          if x ⟨idx + k.1, by have := k.2; omega⟩ then x31Lam ⟨idx + k.1, by have := k.2; omega⟩ else 0) +
      (∑ s ∈ Finset.range 37119,
        (((remU.map (baseSlotContrib s)).sum : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) := by
  intro L
  induction L with
  | nil =>
    intro idx B remU _ _ hchk
    simp only [checkBaseLams, Option.some.injEq] at hchk
    subst hchk
    simp
  | cons l0 lrest ih =>
    rcases l0 with ⟨ng, mg⟩
    intro idx B remU hlen hget hchk
    cases B with
    | nil => simp [checkBaseLams] at hchk
    | cons b0 brest =>
      rcases b0 with ⟨sl, sng, swt⟩
      unfold checkBaseLams at hchk
      cases hcond : (Nat.ble (Nat.add sl 1) 37119 &&
              Nat.beq (lookupMask32 x31SlotMaskTrie sl) (Nat.shiftLeft 1 idx) &&
              boolEqB ng sng &&
              Nat.beq swt (Nat.mul mg 3125)) with
      | false => rw [hcond] at hchk; simp at hchk
      | true =>
        rw [hcond] at hchk
        simp only [↓reduceIte] at hchk
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def, nat_mul_def] at hcond
        have hsl : sl < 37119 := by omega
        have hsng : ng = sng := boolEqB_sound hcond.1.2
        subst hsng
        have hswt : swt = mg * 3125 := hcond.2
        subst hswt
        have hidx_lt : idx < 31 := by simp at hlen; omega
        have hrec := ih (idx + 1) brest remU (by simp at hlen ⊢; omega)
          (fun k hk => by
            have hk1 := hget (k + 1) (by simpa using hk)
            have ha : idx + (k + 1) = idx + 1 + k := by omega
            simpa [ha, listGetDflt] using hk1)
          (by simpa [nat_add_def] using hchk)
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
        rw [hrec, finset_sum_baseSlotContrib x ng (mg * 3125) hsl, hcond.1.1.2,
          evalOrigMaskR_single x ⟨idx, hidx_lt⟩]
        change _ = (3125 * 17592186044416 : ℝ) *
          (∑ k : Fin (lrest.length + 1),
            if x ⟨idx + k.1, _⟩ then x31Lam ⟨idx + k.1, _⟩ else 0) + _
        rw [Fin.sum_univ_succ]
        have h0_get := hget 0 (by simp)
        simp only [Nat.add_zero, listGetDflt] at h0_get
        have hlam0 : x31Lam ⟨idx, hidx_lt⟩ =
            ((if ng then -(Int.ofNat mg) else Int.ofNat mg : Int) : ℝ) / 17592186044416 := by
          unfold x31Lam signedPairToInt
          rw [h0_get]
        have hhead_eq :
            ((if ng then -((mg * 3125 : Nat) : Int) else ((mg * 3125 : Nat) : Int) : Int) : ℝ) *
              (if x ⟨idx, hidx_lt⟩ then (1 : ℝ) else 0) =
            (3125 * 17592186044416 : ℝ) *
              (if x ⟨idx, hidx_lt⟩ then x31Lam ⟨idx, hidx_lt⟩ else 0) := by
          rw [hlam0]
          cases x ⟨idx, hidx_lt⟩ <;> cases ng <;> simp <;> ring
        have htail_eq :
            (∑ i : Fin lrest.length,
              if x ⟨idx + (Fin.succ i).1, by have := i.2; simp at hlen; simp [Fin.val_succ]; omega⟩ then
                x31Lam ⟨idx + (Fin.succ i).1, by have := i.2; simp at hlen; simp [Fin.val_succ]; omega⟩
              else 0) =
            (∑ k : Fin lrest.length,
              if x ⟨idx + 1 + k.1, by have := k.2; simp at hlen; omega⟩ then
                x31Lam ⟨idx + 1 + k.1, by have := k.2; simp at hlen; omega⟩
              else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfin : (⟨idx + (Fin.succ k).1, by have := k.2; simp at hlen; simp [Fin.val_succ]; omega⟩ : Fin 31) =
              ⟨idx + 1 + k.1, by have := k.2; simp at hlen; omega⟩ := by
            apply Fin.ext; simp [Fin.val_succ]; omega
          rw [hfin]
        have h0_lt : idx + (0 : Fin (lrest.length + 1)).1 < 31 := by
          simp only [Fin.val_zero, Nat.add_zero]; exact hidx_lt
        have hz0 :
            (if x ⟨idx + (0 : Fin (lrest.length + 1)).1, h0_lt⟩ then
              x31Lam ⟨idx + (0 : Fin (lrest.length + 1)).1, h0_lt⟩
             else 0) =
            (if x ⟨idx, hidx_lt⟩ then x31Lam ⟨idx, hidx_lt⟩ else 0) := by
          let a0 : Fin 31 := ⟨idx + (0 : Fin (lrest.length + 1)).1, h0_lt⟩
          change (if x a0 then x31Lam a0 else 0) = _
          have ha0 : a0 = ⟨idx, hidx_lt⟩ := Fin.ext (by dsimp only [a0]; simp only [Fin.val_zero, Nat.add_zero])
          rw [ha0]
        rw [hz0, htail_eq, mul_add, ← add_assoc, hhead_eq]

private lemma baseTerms_eval_of_valid (x : Fin 31 → Bool)
    (terms : List (Nat × Bool × Nat))
    (hlam_len : x31LamList.length = 31)
    (hup_ok : checkUPairsDistRange x31UPairs = true)
    (hbase_chk :
      (match terms with
       | [] => false
       | (sl0, ng0, wt0) :: rest =>
         Nat.ble (Nat.add sl0 1) 37119 &&
         Nat.beq (lookupMask32 x31SlotMaskTrie sl0) 0 &&
         (!ng0) &&
         Nat.beq wt0 (Nat.mul 761 17592186044416) &&
         match checkBaseLams x31SlotMaskTrie 0 x31LamList rest with
         | none => false
         | some remU => checkBaseUs x31SlotMaskTrie x31UPairs remU) = true) :
    (∑ s ∈ Finset.range 37119,
      (((terms.map (baseSlotContrib s)).sum : Int) : ℝ) *
        evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) =
    (3125 * 17592186044416 : ℝ) *
      ((3044 : ℝ) / 12500 +
        (∑ i : Fin 31, if x i then x31Lam i else 0) +
        (∑ i : Fin 31, ∑ j : Fin 31, if x i && x j then x31U i j else 0)) := by
  cases terms with
  | nil => simp at hbase_chk
  | cons b0 rest =>
    rcases b0 with ⟨sl0, ng0, wt0⟩
    dsimp only at hbase_chk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
      nat_add_def, nat_mul_def] at hbase_chk
    have hsl0 : sl0 < 37119 := by omega
    have hng0 : ng0 = false := by cases ng0 <;> simp_all
    subst hng0
    have hwt0 : wt0 = 761 * 17592186044416 := hbase_chk.1.2
    subst hwt0
    cases hlams : checkBaseLams x31SlotMaskTrie 0 x31LamList rest with
    | none => rw [hlams] at hbase_chk; simp at hbase_chk
    | some remU =>
      rw [hlams] at hbase_chk
      dsimp only at hbase_chk
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [finset_sum_baseSlotContrib x false (761 * 17592186044416) hsl0,
        hbase_chk.1.1.1.2, evalOrigMaskR_zero x]
      rw [checkBaseLams_eval_eq x x31LamList 0 rest remU (by omega)
        (fun k _ => by rw [Nat.zero_add]) hlams]
      rw [checkBaseUs_eval_eq x x31UPairs remU hup_ok hbase_chk.2]
      have hlam_cast :
          (∑ k : Fin x31LamList.length,
            if x ⟨0 + k.1, by have := k.2; omega⟩ then x31Lam ⟨0 + k.1, by have := k.2; omega⟩ else 0) =
          (∑ i : Fin 31, if x i then x31Lam i else 0) := by
        refine Finset.sum_bij (fun (k : Fin x31LamList.length) _ => (⟨k.1, by have := k.2; omega⟩ : Fin 31))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.1, by have := b.2; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun k _ => by
            have hf : (⟨0 + k.1, by have := k.2; omega⟩ : Fin 31) = ⟨k.1, by have := k.2; omega⟩ :=
              Fin.ext (Nat.zero_add k.1)
            rw [hf])
      have hu_cast :
          (∑ i : Fin 31, ∑ j : Fin 31, if x i && x j then x31U i j else 0) =
          (x31UPairs.map fun e =>
            if h : e.1 < 31 ∧ e.2.1 < 31 then
              (((if e.2.2.1 then -(Int.ofNat e.2.2.2) else Int.ofNat e.2.2.2 : Int) : ℝ) /
                  17592186044416) *
                (if x ⟨e.1, h.1⟩ && x ⟨e.2.1, h.2⟩ then (1 : ℝ) else 0)
            else 0).sum := by
        unfold x31U
        have hrew :
            (∑ i : Fin 31, ∑ j : Fin 31,
              if x i && x j then ((sumUPairInt x31UPairs i.1 j.1 : Int) : ℝ) / 17592186044416 else 0) =
            (∑ i : Fin 31, ∑ j : Fin 31,
              ((sumUPairInt x31UPairs i.1 j.1 : Int) : ℝ) *
                ((if x i && x j then (1 : ℝ) else 0) / 17592186044416)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          cases x i && x j
          · simp
          · simp; ring
        rw [hrew, fin_double_sum_sumUPairInt _ x31UPairs hup_ok]
        congr 2
        funext e
        rcases e with ⟨i, j, ng, mg⟩
        by_cases hi : i < 31
        · by_cases hj : j < 31
          · simp only [hi, hj, and_self, ↓reduceDIte]
            cases (x ⟨i, hi⟩ && x ⟨j, hj⟩)
            · cases ng <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
            · cases ng <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
          · simp only [hj, and_false, ↓reduceDIte]
        · simp only [hi, false_and, ↓reduceDIte]
      rw [hlam_cast, ← hu_cast]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring

private lemma congRecs_eval_of_valid (x : Fin 31 → Bool) :
    ∀ (recs : List RawCongRec),
      (∀ r ∈ recs, ValidRawCong r) →
      (∑ s ∈ Finset.range 37119,
        (((recs.map (congSlotContrib s)).sum : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) =
      (3125 * 17592186044416 : ℝ) *
        ((recs.map rawCongToTerm).map fun c =>
          c.weight *
            ((∏ a : Fin c.arity, if x (c.idxI a) then (1 : ℝ) else 0) -
             (∏ a : Fin c.arity, if x (c.idxJ a) then (1 : ℝ) else 0))).sum := by
  intro recs
  induction recs with
  | nil => intro _; simp
  | cons r rrest ihr =>
    intro hall
    have hv : ValidRawCong r := hall r List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib,
      mul_add]
    rw [ihr (fun r' hr' => hall r' (List.mem_cons_of_mem r hr'))]
    congr 1
    have hsingle :
        (∑ s ∈ Finset.range 37119,
          ((congSlotContrib s r : Int) : ℝ) *
            evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) =
        ((if r.neg then -((r.mag * 3125 : Nat) : Int) else ((r.mag * 3125 : Nat) : Int) : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie r.sI) +
        ((if !r.neg then -((r.mag * 3125 : Nat) : Int) else ((r.mag * 3125 : Nat) : Int) : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie r.sJ) := by
      unfold congSlotContrib
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single r.sI]
        · simp
        · intro s _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_range.mpr hv.sI_lt) habs
      · rw [Finset.sum_eq_single r.sJ]
        · simp
        · intro s _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_range.mpr hv.sJ_lt) habs
    rw [hsingle, hv.maskI_eq, hv.maskJ_eq,
      evalOrigMaskR_tuple x (fun a ha => (hv.idx_lt a ha).1),
      evalOrigMaskR_tuple x (fun a ha => (hv.idx_lt a ha).2)]
    dsimp only [rawCongToTerm]
    cases hneg : r.neg
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      ring_nf
      rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      ring_nf
      rfl

theorem scaled_indep_poly_eq_slot_sum (x : Fin 31 → Bool) :
    (3125 * 17592186044416 : ℝ) *
      ((3044 : ℝ) / 12500 +
        (∑ i : Fin 31, if x i then x31Lam i else 0) +
        (∑ i : Fin 31, ∑ j : Fin 31, if x i && x j then x31U i j else 0) +
        (x31Congs.map fun c =>
          c.weight *
            ((∏ a : Fin c.arity, if x (c.idxI a) then (1 : ℝ) else 0) -
             (∏ a : Fin c.arity, if x (c.idxJ a) then (1 : ℝ) else 0))).sum) =
    (((∑ s ∈ Finset.range 37119,
        slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) : Int) : ℝ) := by
  have hrhs_split :
      (((∑ s ∈ Finset.range 37119,
          slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) : Int) : ℝ) =
      (∑ s ∈ Finset.range 37119,
        ((((decodeAllBaseTerms x31BaseTermBlobs).map (baseSlotContrib s)).sum : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) +
      (∑ s ∈ Finset.range 37119,
        ((((decodeCongList x31AllCongBlobs).map (congSlotContrib s)).sum : Int) : ℝ) *
          evalOrigMaskR x (lookupMask32 x31SlotMaskTrie s)) := by
    rw [Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Int.cast_mul, slotAccCoeffZ_eq_sum s, Int.cast_add, add_mul]
    rfl
  rw [hrhs_split]
  have hg := x31GeomAndBase_valid
  simp only [Bool.and_eq_true] at hg
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true, Nat.beq_eq] at hm
  have hbase_eval := baseTerms_eval_of_valid x (decodeAllBaseTerms x31BaseTermBlobs)
    hm.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hm.1.1.1.1.1.1.1.1.1.1.1.2 hg.1.1.2
  have hcong_eval := congRecs_eval_of_valid x (decodeCongList x31AllCongBlobs)
    (checkCongList_all_valid x31AllCongBlobs 0 x31AllCongBlobs_valid x31CongMeta_valid)
  rw [hbase_eval, hcong_eval]
  unfold x31Congs
  ring

private lemma cmpBandChunk64_sound :
    ∀ (f cnt eBlob pB nB pEnd nEnd : Nat),
      cnt ≤ f →
      cmpBandChunk64 (fuelOfNat f) cnt eBlob pB nB = some ⟨pEnd, nEnd⟩ →
      (∀ o, slot80 pEnd o = slot80 pB (cnt + o) ∧ slot80 nEnd o = slot80 nB (cnt + o)) ∧
      (∀ off < cnt,
        let w := Nat.land (Nat.shiftRight eBlob (Nat.shiftLeft off 6)) 0xffffffffffffffff
        (slot80 pB off : Int) - (slot80 nB off : Int) =
          if Nat.beq (Nat.land w 1) 1 then -((Nat.shiftRight w 1 : Nat) : Int)
          else ((Nat.shiftRight w 1 : Nat) : Int)) := by
  intro f
  induction f with
  | zero =>
    intro cnt eBlob pB nB pEnd nEnd hcf hcmp
    have hc0 : cnt = 0 := by omega
    subst hc0
    change some (PairNat.mk pB nB) = some ⟨pEnd, nEnd⟩ at hcmp
    simp only [Option.some.injEq, PairNat.mk.injEq] at hcmp
    rcases hcmp with ⟨rfl, rfl⟩
    exact ⟨fun _ => ⟨by simp, by simp⟩, fun _ h => by omega⟩
  | succ f ih =>
    intro cnt eBlob pB nB pEnd nEnd hcf hcmp
    cases cnt with
    | zero =>
      change some (PairNat.mk pB nB) = some ⟨pEnd, nEnd⟩ at hcmp
      simp only [Option.some.injEq, PairNat.mk.injEq] at hcmp
      rcases hcmp with ⟨rfl, rfl⟩
      exact ⟨fun _ => ⟨by simp, by simp⟩, fun _ h => by omega⟩
    | succ c1 =>
      let pSlot := Nat.land pB MASK80
      let nSlot := Nat.land nB MASK80
      let w0 := Nat.land eBlob 0xffffffffffffffff
      let expNeg := Nat.beq (Nat.land w0 1) 1
      let expMag := Nat.shiftRight w0 1
      let ok :=
        if expNeg then Nat.ble pSlot nSlot && Nat.beq (Nat.sub nSlot pSlot) expMag
        else Nat.ble nSlot pSlot && Nat.beq (Nat.sub pSlot nSlot) expMag
      have hstep :
          cmpBandChunk64 (fuelOfNat (f + 1)) (c1 + 1) eBlob pB nB =
            if !ok then none
            else cmpBandChunk64 (fuelOfNat f) c1
              (Nat.shiftRight eBlob 64) (Nat.shiftRight pB 80) (Nat.shiftRight nB 80) := rfl
      rw [hstep] at hcmp
      rcases ite_none_left_eq_some hcmp with ⟨hok, hcmp1⟩
      rw [bnot_eq_false] at hok
      rcases ih c1 (Nat.shiftRight eBlob 64) (Nat.shiftRight pB 80) (Nat.shiftRight nB 80)
        pEnd nEnd (by omega) hcmp1 with ⟨hsh, hval⟩
      refine ⟨fun o => ?_, fun off hoff => ?_⟩
      · have h1 := hsh o
        have hp80 : Nat.shiftRight pB 80 = Nat.shiftRight pB (80 * 1) := rfl
        have hn80 : Nat.shiftRight nB 80 = Nat.shiftRight nB (80 * 1) := rfl
        rw [hp80, hn80, slot80_shr, slot80_shr] at h1
        have ha : 1 + (c1 + o) = c1 + 1 + o := by omega
        simpa [ha] using h1
      · cases off with
        | zero =>
          have hp0 : pSlot = slot80 pB 0 := land_mask80_eq_slot80_zero pB
          have hn0 : nSlot = slot80 nB 0 := land_mask80_eq_slot80_zero nB
          have hw0 : Nat.land (Nat.shiftRight eBlob (Nat.shiftLeft 0 6)) 0xffffffffffffffff = w0 := rfl
          dsimp only [ok] at hok
          dsimp only
          rw [hw0]
          change (slot80 pB 0 : Int) - (slot80 nB 0 : Int) =
            if expNeg then -(expMag : Int) else (expMag : Int)
          cases hneg : expNeg with
          | true =>
            rw [hneg] at hok
            simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_sub_def] at hok ⊢
            rw [← hp0, ← hn0]; omega
          | false =>
            rw [hneg] at hok
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq,
              Nat.beq_eq, nat_sub_def] at hok ⊢
            rw [← hp0, ← hn0]; omega
        | succ o1 =>
          have hv1 := hval o1 (by omega)
          dsimp only at hv1 ⊢
          have hp80 : slot80 (Nat.shiftRight pB 80) o1 = slot80 pB (o1 + 1) := by
            change slot80 (Nat.shiftRight pB (80 * 1)) o1 = _
            rw [slot80_shr]; congr 1; omega
          have hn80 : slot80 (Nat.shiftRight nB 80) o1 = slot80 nB (o1 + 1) := by
            change slot80 (Nat.shiftRight nB (80 * 1)) o1 = _
            rw [slot80_shr]; congr 1; omega
          have he64 :
              Nat.shiftRight (Nat.shiftRight eBlob 64) (Nat.shiftLeft o1 6) =
                Nat.shiftRight eBlob (Nat.shiftLeft (o1 + 1) 6) := by
            simp only [nat_shr_def, nat_shl_def, Nat.shiftLeft_eq,
              Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
            congr 2
            have h64 : (2 : Nat) ^ 6 = 64 := by norm_num
            rw [h64]; ring
          rw [hp80, hn80, he64] at hv1
          exact hv1

private lemma cmpBandExpected_sound :
    ∀ (chunks : List (Nat × Nat)) (acc target pB nB : Nat),
      checkExpChunksMeta chunks acc target = true →
      cmpBandExpected chunks pB nB = true →
      ∀ off, off + acc < target →
        let w := lookupExpChunkRec chunks off
        (slot80 pB off : Int) - (slot80 nB off : Int) =
          if Nat.beq (Nat.land w 1) 1 then -((Nat.shiftRight w 1 : Nat) : Int)
          else ((Nat.shiftRight w 1 : Nat) : Int) := by
  intro chunks
  induction chunks with
  | nil =>
    intro acc target _ _ hmeta _ off hoff
    change Nat.beq acc target = true at hmeta
    have heq := Nat.beq_eq.mp hmeta
    omega
  | cons hd rest ih =>
    rcases hd with ⟨cnt, eBlob⟩
    intro acc target pB nB hmeta hcmp off hoff
    have hms : checkExpChunksMeta ((cnt, eBlob) :: rest) acc target =
        (if Nat.ble cnt 64 then checkExpChunksMeta rest (Nat.add acc cnt) target else false) := rfl
    rw [hms] at hmeta
    cases hle64 : Nat.ble cnt 64 with
    | false => simp [hle64] at hmeta
    | true =>
      simp only [hle64, ↓reduceIte] at hmeta
      have hcnt64 : cnt ≤ 64 := Nat.ble_eq.mp hle64
      have hcs : cmpBandExpected ((cnt, eBlob) :: rest) pB nB =
          Option.casesOn (motive := fun _ => Bool) (cmpBandChunk64 fuel64 cnt eBlob pB nB) false
            (fun pn => PairNat.casesOn (motive := fun _ => Bool) pn fun p1 n1 => cmpBandExpected rest p1 n1) := rfl
      rw [hcs] at hcmp
      cases hck : cmpBandChunk64 fuel64 cnt eBlob pB nB with
      | none => rw [hck] at hcmp; simp at hcmp
      | some pn =>
        rcases pn with ⟨p1, n1⟩
        rw [hck] at hcmp
        dsimp only at hcmp
        rw [← fuelOfNat_64] at hck
        rcases cmpBandChunk64_sound 64 cnt eBlob pB nB p1 n1 hcnt64 hck with ⟨hsh, hval⟩
        have hlk : lookupExpChunkRec ((cnt, eBlob) :: rest) off =
            (if Nat.ble (Nat.add off 1) cnt then
              Nat.land (Nat.shiftRight eBlob (Nat.shiftLeft off 6)) 0xffffffffffffffff
             else lookupExpChunkRec rest (Nat.sub off cnt)) := rfl
        by_cases hlt : off < cnt
        · have hble : Nat.ble (Nat.add off 1) cnt = true := by
            rw [Nat.ble_eq, nat_add_def]; omega
          dsimp only
          rw [hlk]
          simp only [hble, ↓reduceIte]
          exact hval off hlt
        · have hble : Nat.ble (Nat.add off 1) cnt = false := by
            cases hb : Nat.ble (Nat.add off 1) cnt with
            | false => rfl
            | true => rw [Nat.ble_eq, nat_add_def] at hb; omega
          have hsub_lt : (off - cnt) + Nat.add acc cnt < target := by
            rw [nat_add_def]; omega
          have hrec := ih (Nat.add acc cnt) target p1 n1 hmeta hcmp (off - cnt) hsub_lt
          have hs_p := (hsh (off - cnt)).1
          have hs_n := (hsh (off - cnt)).2
          have hadd_off : cnt + (off - cnt) = off := by omega
          rw [hadd_off] at hs_p hs_n
          rw [hs_p, hs_n] at hrec
          dsimp only
          rw [hlk]
          simp only [hble, Bool.false_eq_true, ↓reduceIte, nat_sub_def]
          exact hrec

private lemma pairCases_cmp_gen (bi : Nat) (B L1 L2 L3 L4 chunks : List (Nat × Nat))
    (h : (let pn0 := accumBaseBandList bi B 0 0
          PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
          PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList bi L1 p0 n0) fun p1 n1 =>
          PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList bi L2 p1 n1) fun p2 n2 =>
          PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList bi L3 p2 n2) fun p3 n3 =>
          PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList bi L4 p3 n3) fun p4 n4 =>
            cmpBandExpected chunks p4 n4) = true) :
    cmpBandExpected chunks
      (computeBandPNGen bi B L1 L2 L3 L4).a
      (computeBandPNGen bi B L1 L2 L3 L4).b = true := by
  unfold computeBandPNGen
  exact h

attribute [irreducible] computeBandPNGen

private lemma getExpBand_0 : getExpBand 0 = expectedBandAlpha := rfl
private lemma getExpBand_1 : getExpBand 1 = expectedBandBeta := rfl
private lemma getExpBand_2 : getExpBand 2 = expectedBandGamma := rfl
private lemma getExpBand_3 : getExpBand 3 = expectedBandDelta := rfl
private lemma getExpBand_4 : getExpBand 4 = expectedBandEpsilon := rfl
private lemma getExpBand_5 : getExpBand 5 = expectedBandZeta := rfl
private lemma getExpBand_6 : getExpBand 6 = expectedBandEta := rfl
private lemma getExpBand_7 : getExpBand 7 = expectedBandTheta := rfl
private lemma getExpBand_8 : getExpBand 8 = expectedBandIota := rfl
private lemma getExpBand_9 : getExpBand 9 = expectedBandKappa := rfl

theorem slotAccCoeffZ_eq_expWord {s : Nat} (hs : s < 37119) :
    let w := lookupExpChunkRec (getExpBand (Nat.shiftRight s 12)) (Nat.land s 0xfff)
    slotAccCoeffZ s =
      if Nat.beq (Nat.land w 1) 1 then -((Nat.shiftRight w 1 : Nat) : Int)
      else ((Nat.shiftRight w 1 : Nat) : Int) := by
  unfold slotAccCoeffZ
  let bi := Nat.shiftRight s 12
  let off := Nat.land s 0xfff
  have hbi_div : bi = s / 4096 := by dsimp only [bi]; rw [nat_shr_def, Nat.shiftRight_eq_div_pow]
  have hoff_mod : off = s % 4096 := by
    dsimp only [off]
    have hm : (0xfff : Nat) = 2 ^ 12 - 1 := by norm_num
    rw [nat_land_def, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hbi_lt : bi < 10 := by omega
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true] at hm
  have hband : ∀ b < 10,
      checkExpChunksMeta (getExpBand b) 0 (if b < 9 then 4096 else 255) = true ∧
      cmpBandExpected (getExpBand b) (computeBandPN b).a (computeBandPN b).b = true := by
    unfold computeBandPN
    intro b hb
    interval_cases b
    · rw [getExpBand_0, ite_prop_true (by omega : 0 < 9)]; exact ⟨hm.1.1.1.1.1.1.1.1.1.2, pairCases_cmp_gen 0 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandAlpha x31SlotBandAlpha_valid⟩
    · rw [getExpBand_1, ite_prop_true (by omega : 1 < 9)]; exact ⟨hm.1.1.1.1.1.1.1.1.2, pairCases_cmp_gen 1 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandBeta x31SlotBandBeta_valid⟩
    · rw [getExpBand_2, ite_prop_true (by omega : 2 < 9)]; exact ⟨hm.1.1.1.1.1.1.1.2, pairCases_cmp_gen 2 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandGamma x31SlotBandGamma_valid⟩
    · rw [getExpBand_3, ite_prop_true (by omega : 3 < 9)]; exact ⟨hm.1.1.1.1.1.1.2, pairCases_cmp_gen 3 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandDelta x31SlotBandDelta_valid⟩
    · rw [getExpBand_4, ite_prop_true (by omega : 4 < 9)]; exact ⟨hm.1.1.1.1.1.2, pairCases_cmp_gen 4 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandEpsilon x31SlotBandEpsilon_valid⟩
    · rw [getExpBand_5, ite_prop_true (by omega : 5 < 9)]; exact ⟨hm.1.1.1.1.2, pairCases_cmp_gen 5 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandZeta x31SlotBandZeta_valid⟩
    · rw [getExpBand_6, ite_prop_true (by omega : 6 < 9)]; exact ⟨hm.1.1.1.2, pairCases_cmp_gen 6 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandEta x31SlotBandEta_valid⟩
    · rw [getExpBand_7, ite_prop_true (by omega : 7 < 9)]; exact ⟨hm.1.1.2, pairCases_cmp_gen 7 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandTheta x31SlotBandTheta_valid⟩
    · rw [getExpBand_8, ite_prop_true (by omega : 8 < 9)]; exact ⟨hm.1.2, pairCases_cmp_gen 8 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandIota x31SlotBandIota_valid⟩
    · rw [getExpBand_9, ite_prop_false (by omega : ¬ (9 < 9))]; exact ⟨hm.2, pairCases_cmp_gen 9 x31BaseTermBlobs smallTuplesAllBlobs quintuplesAllBlobs sextuplesAllBlobs largeTuplesAllBlobs expectedBandKappa x31SlotBandKappa_valid⟩
  rcases hband bi hbi_lt with ⟨hmeta, hcmp⟩
  have hoff_lt : off + 0 < (if bi < 9 then 4096 else 255) := by
    by_cases h9 : bi < 9
    · simp only [h9, ↓reduceIte]; omega
    · simp only [h9, ↓reduceIte]; omega
  exact cmpBandExpected_sound (getExpBand bi) 0 (if bi < 9 then 4096 else 255) (computeBandPN bi).a (computeBandPN bi).b
    hmeta hcmp off hoff_lt

/-! #### Top-20 Monotonicity and `x31RowTrie` Layout Soundness -/

private lemma checkTop20Mono_sound_aux :
    ∀ k : Nat, checkTop20Mono k = true →
      lookupTopMask20 x31TopMaskTrie 2268 < 2 ^ 20 ∧
      ∀ r < k, lookupTopMask20 x31TopMaskTrie r < lookupTopMask20 x31TopMaskTrie (r + 1) := by
  intro k
  induction k with
  | zero =>
    intro h
    unfold checkTop20Mono at h
    rw [Nat.ble_eq, nat_add_def] at h
    exact ⟨by omega, fun _ hr => by omega⟩
  | succ k ih =>
    intro h
    unfold checkTop20Mono at h
    cases hle : Nat.ble (Nat.add (lookupTopMask20 x31TopMaskTrie k) 1)
        (lookupTopMask20 x31TopMaskTrie (Nat.add k 1)) with
    | false => simp [hle] at h
    | true =>
      simp only [hle, ↓reduceIte] at h
      rw [Nat.ble_eq, nat_add_def, nat_add_def] at hle
      rcases ih h with ⟨hub, hlt⟩
      refine ⟨hub, fun r hr => ?_⟩
      by_cases hrk : r = k
      · subst hrk; omega
      · exact hlt r (by omega)

theorem lookupTopMask20_strictMono {r1 r2 : Nat} (h12 : r1 < r2) (h2 : r2 < 2269) :
    lookupTopMask20 x31TopMaskTrie r1 < lookupTopMask20 x31TopMaskTrie r2 := by
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true] at hm
  have hmono := (checkTop20Mono_sound_aux 2268 hm.1.1.1.1.1.1.1.1.1.1.2).2
  induction r2 with
  | zero => omega
  | succ m ih =>
    have hstep := hmono m (by omega)
    by_cases hrm : r1 = m
    · subst hrm; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

theorem lookupTopMask20_lt_pow20 {r : Nat} (hr : r < 2269) :
    lookupTopMask20 x31TopMaskTrie r < 2 ^ 20 := by
  have hm := x31SwarAndMeta_valid
  simp only [Bool.and_eq_true] at hm
  have hub := (checkTop20Mono_sound_aux 2268 hm.1.1.1.1.1.1.1.1.1.1.2).1
  by_cases hlast : r = 2268
  · subst hlast; exact hub
  · exact lt_trans (lookupTopMask20_strictMono (by omega) (by omega : 2268 < 2269)) hub

/-- Structured valid row blob predicate matching `checkRowEntriesFast` and `unpackRow80Loop`. -/
inductive ValidRowBlob : Nat → Nat → Nat → Prop
  | nil (minBm : Nat) : ValidRowBlob 0 0 minBm
  | cons {rem blob minBm : Nat}
      (h_nz : blob ≠ 0)
      (h_min : minBm ≤ Nat.land blob 0x7ff)
      (h_bm : Nat.land blob 0x7ff < 2048)
      (h_mag_lo : 1 ≤ Nat.land (Nat.shiftRight blob 12) 0xffffffffffffffff)
      (h_mag_hi : Nat.land (Nat.shiftRight blob 12) 0xffffffffffffffff < 2 ^ 60)
      (h_tail : ValidRowBlob rem (Nat.shiftRight blob 76) (Nat.land blob 0x7ff + 1)) :
      ValidRowBlob (rem + 1) blob minBm

def RowWellFormed (r : Nat) : Prop :=
  ∃ n blob, n ≤ 2048 ∧ (∃ cnt, blobTrieGet12 x31RowTrie r = .l cnt blob) ∧ ValidRowBlob n blob 0

noncomputable def rowBlobEvalZ (bmX : Nat) : Fuel → Nat → Int :=
  Fuel.rec
    (fun _ => 0)
    (fun _ ih blob =>
      if Nat.beq blob 0 then 0
      else
        let bm := Nat.land blob 0x7ff
        let neg := Nat.beq (Nat.land (Nat.shiftRight blob 11) 1) 1
        let mag := Nat.land (Nat.shiftRight blob 12) 0xffffffffffffffff
        let c : Int := if neg then -(mag : Int) else (mag : Int)
        (if Nat.land bm bmX = bm then c else 0) + ih (Nat.shiftRight blob 76))

noncomputable def rowEvalZ (r bmX : Nat) : Int :=
  BlobTrie.casesOn (motive := fun _ => Int) (blobTrieGet12 x31RowTrie r)
    (fun _ blob => rowBlobEvalZ bmX fuel2048 blob)
    (fun _ _ => 0)

private lemma checkRowEntriesFast_sound (x : Fin 31 → Bool) {tmR : Nat} (htmR : tmR < 2 ^ 20) :
    ∀ (f rem blob minBm sStart sEnd : Nat),
      checkRowEntriesFast x31SlotMaskTrie tmR (fuelOfNat f) rem blob minBm sStart = some sEnd →
      sEnd = sStart + min rem f ∧
      ValidRowBlob (min rem f) blob minBm ∧
      (∑ s ∈ Finset.Ico sStart sEnd,
        slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) =
      (if Nat.land tmR (tmOf x) = tmR then rowBlobEvalZ (bmOf x) (fuelOfNat f) blob else 0) := by
  intro f
  induction f with
  | zero =>
    intro rem blob minBm sStart sEnd hchk
    change (if Nat.beq blob 0 then some sStart else none) = some sEnd at hchk
    cases hb : Nat.beq blob 0 with
    | false => rw [hb] at hchk; simp at hchk
    | true =>
      rw [hb] at hchk
      simp only [↓reduceIte, Option.some.injEq] at hchk
      have hb0 := Nat.beq_eq.mp hb
      subst hb0 hchk
      have hm0 : min rem 0 = 0 := Nat.min_zero rem
      rw [hm0]
      refine ⟨by simp, ValidRowBlob.nil minBm, ?_⟩
      change (∑ s ∈ Finset.Ico sStart sStart, _) = if _ then (0 : Int) else 0
      simp
  | succ f ih =>
    intro rem blob minBm sStart sEnd hchk
    cases rem with
    | zero =>
      change (if Nat.beq blob 0 then some sStart else none) = some sEnd at hchk
      cases hb : Nat.beq blob 0 with
      | false => rw [hb] at hchk; simp at hchk
      | true =>
        rw [hb] at hchk
        simp only [↓reduceIte, Option.some.injEq] at hchk
        have hb0 := Nat.beq_eq.mp hb
        subst hb0 hchk
        have hm0 : min 0 (f + 1) = 0 := Nat.zero_min (f + 1)
        rw [hm0]
        refine ⟨by simp, ValidRowBlob.nil minBm, ?_⟩
        change (∑ s ∈ Finset.Ico sStart sStart, _) =
          if Nat.land tmR (tmOf x) = tmR then (if Nat.beq 0 0 then 0 else _) else 0
        simp
    | succ rem1 =>
      let bm := Nat.land blob 0x7ff
      let ngBit := Nat.land (Nat.shiftRight blob 11) 1
      let mag := Nat.land (Nat.shiftRight blob 12) 0xffffffffffffffff
      let origM := lookupMask32 x31SlotMaskTrie sStart
      let expWord := lookupExpChunkRec (getExpBand (Nat.shiftRight sStart 12)) (Nat.land sStart 0xfff)
      have hstep :
          checkRowEntriesFast x31SlotMaskTrie tmR (fuelOfNat (f + 1)) (rem1 + 1) blob minBm sStart =
            if !(Nat.ble minBm bm) || !(Nat.ble (Nat.add bm 1) 2048) then none
            else if !(Nat.ble 1 mag) || !(Nat.ble mag 0xfffffffffffffff) then none
            else if !(Nat.ble (Nat.add sStart 1) 37119) then none
            else if !(Nat.beq (permMask31Fast origM) (Nat.lor tmR (Nat.shiftLeft bm 20))) then none
            else if !(Nat.beq expWord (Nat.lor ngBit (Nat.shiftLeft mag 1))) then none
            else checkRowEntriesFast x31SlotMaskTrie tmR (fuelOfNat f) rem1
              (Nat.shiftRight blob 76) (Nat.add bm 1) (Nat.add sStart 1) := rfl
      rw [hstep] at hchk
      rcases ite_none_left_eq_some hchk with ⟨hc1, hchk⟩
      rcases ite_none_left_eq_some hchk with ⟨hc2, hchk⟩
      rcases ite_none_left_eq_some hchk with ⟨hc3, hchk⟩
      rcases ite_none_left_eq_some hchk with ⟨hc4, hchk⟩
      rcases ite_none_left_eq_some hchk with ⟨hc5, hchk⟩
      simp only [Bool.or_eq_false_iff, bnot_eq_false, Nat.ble_eq, Nat.beq_eq,
        nat_add_def] at hc1 hc2 hc3 hc4 hc5
      have hmin : minBm ≤ bm := hc1.1
      have hbm : bm < 2048 := by omega
      have hmag_lo : 1 ≤ mag := hc2.1
      have hmag_hi : mag < 2 ^ 60 := by
        have : (0xfffffffffffffff : Nat) < 2 ^ 60 := by norm_num
        omega
      have hs_lt : sStart < 37119 := by omega
      have hblob_nz : blob ≠ 0 := by
        intro h0
        have : mag = 0 := by dsimp [mag]; rw [h0]; rfl
        omega
      rcases ih rem1 (Nat.shiftRight blob 76) (bm + 1) (sStart + 1) sEnd
        (by simpa [nat_add_def] using hchk) with ⟨hsEnd, hv_tail, hsum_tail⟩
      have hmin_succ : min (rem1 + 1) (f + 1) = min rem1 f + 1 := Nat.succ_min_succ rem1 f
      rw [hmin_succ]
      refine ⟨by omega,
        ValidRowBlob.cons hblob_nz hmin hbm hmag_lo hmag_hi hv_tail, ?_⟩
      have hsplit :
          (∑ s ∈ Finset.Ico sStart sEnd,
            slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) =
          slotAccCoeffZ sStart * evalOrigMaskZ x origM +
            (∑ s ∈ Finset.Ico (sStart + 1) sEnd,
              slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) := by
        have hlt_se : sStart < sEnd := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt_se]
      rw [hsplit, hsum_tail]
      have hexp : slotAccCoeffZ sStart =
          if Nat.beq (Nat.land expWord 1) 1 then -((Nat.shiftRight expWord 1 : Nat) : Int)
          else ((Nat.shiftRight expWord 1 : Nat) : Int) := slotAccCoeffZ_eq_expWord hs_lt
      rw [hc5] at hexp
      have hng_le : ngBit ≤ 1 := by
        dsimp only [ngBit]
        rw [nat_land_def]
        have : (1 : Nat) = 2 ^ 1 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hw_bit : Nat.land (Nat.lor ngBit (Nat.shiftLeft mag 1)) 1 = ngBit := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [nat_land_def, nat_lor_def, nat_shl_def, Nat.testBit_and, Nat.testBit_or,
          Nat.testBit_shiftLeft]
        cases j with
        | zero =>
          have : Nat.testBit (1 : Nat) 0 = true := rfl
          simp [this]
        | succ j1 =>
          have h1 : Nat.testBit (1 : Nat) (j1 + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
          have h2 : Nat.testBit ngBit (j1 + 1) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : ngBit < 2 ^ 1)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [h1, h2]
      have hw_shr : Nat.shiftRight (Nat.lor ngBit (Nat.shiftLeft mag 1)) 1 = mag := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [nat_shr_def, nat_lor_def, nat_shl_def, Nat.testBit_shiftRight,
          Nat.testBit_or, Nat.testBit_shiftLeft]
        have hng0 : Nat.testBit ngBit (1 + j) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : ngBit < 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hng0]
      rw [hw_bit, hw_shr] at hexp
      have heval := evalOrigMaskZ_eq_perm_submask x htmR hbm hc4
      have hbq0 : Nat.beq blob 0 = false := by
        cases hb : Nat.beq blob 0 with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hb) hblob_nz
      have hrow_step :
          rowBlobEvalZ (bmOf x) (fuelOfNat (f + 1)) blob =
            (if Nat.land bm (bmOf x) = bm then
              (if Nat.beq ngBit 1 then -(mag : Int) else (mag : Int))
             else 0) +
            rowBlobEvalZ (bmOf x) (fuelOfNat f) (Nat.shiftRight blob 76) := by
        change (if Nat.beq blob 0 then 0
          else (if Nat.land bm (bmOf x) = bm then
                  (if Nat.beq ngBit 1 then -(mag : Int) else (mag : Int))
                else 0) +
               rowBlobEvalZ (bmOf x) (fuelOfNat f) (Nat.shiftRight blob 76)) = _
        rw [hbq0]; rfl
      rw [hrow_step, hexp, heval]
      by_cases htop : Nat.land tmR (tmOf x) = tmR
      · by_cases hbot : Nat.land bm (bmOf x) = bm
        · cases hng1 : Nat.beq ngBit 1 <;>
            simp only [htop, hbot, and_self, Bool.false_eq_true, ↓reduceIte] <;>
            ring
        · simp only [htop, hbot, and_false, ↓reduceIte]; ring
      · simp only [htop, false_and, ↓reduceIte]; ring

private lemma checkRowsLayoutFast_sound (x : Fin 31 → Bool) (rTrie : BlobTrie) :
    ∀ (f endR startR sStart sEnd : Nat),
      startR ≤ endR →
      endR ≤ 2269 →
      endR - startR ≤ f →
      checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie rTrie endR
          (fuelOfNat f) startR sStart = some sEnd →
      sStart ≤ sEnd ∧
      (∀ r, startR ≤ r → r < endR →
        ∃ n blob, n ≤ 2048 ∧ (∃ cnt, blobTrieGet12 rTrie r = .l cnt blob) ∧ ValidRowBlob n blob 0) ∧
      (∑ s ∈ Finset.Ico sStart sEnd,
        slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) =
      (∑ r ∈ Finset.Ico startR endR,
        if Nat.land (lookupTopMask20 x31TopMaskTrie r) (tmOf x) =
            lookupTopMask20 x31TopMaskTrie r then
          BlobTrie.casesOn (motive := fun _ => Int) (blobTrieGet12 rTrie r)
            (fun _ blob => rowBlobEvalZ (bmOf x) fuel2048 blob) (fun _ _ => 0)
        else 0) := by
  intro f
  induction f with
  | zero =>
    intro endR startR sStart sEnd hle _ hdf hchk
    have heq : startR = endR := by omega
    subst heq
    change some sStart = some sEnd at hchk
    simp only [Option.some.injEq] at hchk
    subst hchk
    exact ⟨le_rfl, fun _ h1 h2 => by omega, by simp⟩
  | succ f ih =>
    intro endR startR sStart sEnd hle hend hdf hchk
    by_cases hdone : startR = endR
    · subst hdone
      have hble : Bool.not (Nat.ble (Nat.add startR 1) startR) = true := by
        cases hb : Nat.ble (Nat.add startR 1) startR with
        | false => rfl
        | true => rw [Nat.ble_eq, nat_add_def] at hb; omega
      change (if Bool.not (Nat.ble (Nat.add startR 1) startR) then some sStart else _) = some sEnd at hchk
      rw [hble] at hchk
      simp only [↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      exact ⟨le_rfl, fun _ h1 h2 => by omega, by simp⟩
    · have hlt : startR < endR := by omega
      have hble : Bool.not (Nat.ble (Nat.add startR 1) endR) = false := by
        rw [bnot_eq_false, Nat.ble_eq, nat_add_def]; omega
      let tmR := lookupTopMask20 x31TopMaskTrie startR
      have hstep :
          checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie rTrie endR
              (fuelOfNat (f + 1)) startR sStart =
            if !(Nat.ble (Nat.add startR 1) endR) then some sStart
            else
              BlobTrie.casesOn (motive := fun _ => Option Nat) (blobTrieGet12 rTrie startR)
                (fun cnt blob =>
                  Option.casesOn (motive := fun _ => Option Nat)
                    (checkRowEntriesFast x31SlotMaskTrie tmR fuel2048 cnt blob 0 sStart)
                    none
                    (fun s' => checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie rTrie
                      endR (fuelOfNat f) (Nat.add startR 1) s'))
                (fun _ _ => none) := rfl
      rw [hstep] at hchk
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hchk
      cases htr : blobTrieGet12 rTrie startR with
      | b _ _ => rw [htr] at hchk; simp at hchk
      | l cnt blob =>
        rw [htr] at hchk
        dsimp only at hchk
        cases hre : checkRowEntriesFast x31SlotMaskTrie tmR fuel2048 cnt blob 0 sStart with
        | none => rw [hre] at hchk; simp at hchk
        | some sMid =>
          rw [hre] at hchk
          dsimp only at hchk
          have htmR : tmR < 2 ^ 20 := lookupTopMask20_lt_pow20 (by omega)
          have hre' : checkRowEntriesFast x31SlotMaskTrie tmR (fuelOfNat 2048) cnt blob 0 sStart = some sMid := hre
          rcases checkRowEntriesFast_sound x htmR 2048 cnt blob 0 sStart sMid hre' with
            ⟨hsMid_eq, hv_row, hsum_row⟩
          have hchk' : checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie rTrie
              endR (fuelOfNat f) (startR + 1) sMid = some sEnd := by simpa [nat_add_def] using hchk
          rcases ih endR (startR + 1) sMid sEnd (by omega) hend (by omega) hchk' with
            ⟨hsMid_le, hwf_rest, hsum_rest⟩
          refine ⟨by omega, fun r hr1 hr2 => ?_, ?_⟩
          · by_cases hrs : r = startR
            · subst hrs
              exact ⟨min cnt 2048, blob, Nat.min_le_right cnt 2048, ⟨cnt, htr⟩, hv_row⟩
            · exact hwf_rest r (by omega) hr2
          · rw [← Finset.sum_Ico_consecutive _ (by omega : sStart ≤ sMid) hsMid_le,
              hsum_row, hsum_rest, Finset.sum_eq_sum_Ico_succ_bot hlt]
            congr 1
            rw [htr]
            rfl

theorem all_rows_wellFormed {r : Nat} (hr : r < 2269) : RowWellFormed r := by
  have x0 : Fin 31 → Bool := fun _ => false
  have h1 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 99 0 0 4673 (by omega) (by omega) (by omega) x31RowLayoutAlpha_valid
  have h2 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 226 99 4673 9285 (by omega) (by omega) (by omega) x31RowLayoutBeta_valid
  have h3 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 431 226 9285 13921 (by omega) (by omega) (by omega) x31RowLayoutGamma_valid
  have h4 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 784 431 13921 18560 (by omega) (by omega) (by omega) x31RowLayoutDelta_valid
  have h5 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 1149 784 18560 23217 (by omega) (by omega) (by omega) x31RowLayoutEpsilon_valid
  have h6 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 1434 1149 23217 27852 (by omega) (by omega) (by omega) x31RowLayoutZeta_valid
  have h7 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 1721 1434 27852 32506 (by omega) (by omega) (by omega) x31RowLayoutEta_valid
  have h8 := checkRowsLayoutFast_sound x0 x31RowTrie 2048 2269 1721 32506 37119 (by omega) (by omega) (by omega) x31RowLayoutTheta_valid
  by_cases c1 : r < 99
  · exact h1.2.1 r (by omega) c1
  · by_cases c2 : r < 226
    · exact h2.2.1 r (by omega) c2
    · by_cases c3 : r < 431
      · exact h3.2.1 r (by omega) c3
      · by_cases c4 : r < 784
        · exact h4.2.1 r (by omega) c4
        · by_cases c5 : r < 1149
          · exact h5.2.1 r (by omega) c5
          · by_cases c6 : r < 1434
            · exact h6.2.1 r (by omega) c6
            · by_cases c7 : r < 1721
              · exact h7.2.1 r (by omega) c7
              · exact h8.2.1 r (by omega) hr

theorem slot_sum_eq_row_sum (x : Fin 31 → Bool) :
    (∑ s ∈ Finset.range 37119,
      slotAccCoeffZ s * evalOrigMaskZ x (lookupMask32 x31SlotMaskTrie s)) =
    (∑ r ∈ Finset.range 2269,
      if Nat.land (lookupTopMask20 x31TopMaskTrie r) (tmOf x) =
          lookupTopMask20 x31TopMaskTrie r then
        rowEvalZ r (bmOf x)
      else 0) := by
  have h1 := (checkRowsLayoutFast_sound x x31RowTrie 2048 99 0 0 4673 (by omega) (by omega) (by omega) x31RowLayoutAlpha_valid).2.2
  have h2 := (checkRowsLayoutFast_sound x x31RowTrie 2048 226 99 4673 9285 (by omega) (by omega) (by omega) x31RowLayoutBeta_valid).2.2
  have h3 := (checkRowsLayoutFast_sound x x31RowTrie 2048 431 226 9285 13921 (by omega) (by omega) (by omega) x31RowLayoutGamma_valid).2.2
  have h4 := (checkRowsLayoutFast_sound x x31RowTrie 2048 784 431 13921 18560 (by omega) (by omega) (by omega) x31RowLayoutDelta_valid).2.2
  have h5 := (checkRowsLayoutFast_sound x x31RowTrie 2048 1149 784 18560 23217 (by omega) (by omega) (by omega) x31RowLayoutEpsilon_valid).2.2
  have h6 := (checkRowsLayoutFast_sound x x31RowTrie 2048 1434 1149 23217 27852 (by omega) (by omega) (by omega) x31RowLayoutZeta_valid).2.2
  have h7 := (checkRowsLayoutFast_sound x x31RowTrie 2048 1721 1434 27852 32506 (by omega) (by omega) (by omega) x31RowLayoutEta_valid).2.2
  have h8 := (checkRowsLayoutFast_sound x x31RowTrie 2048 2269 1721 32506 37119 (by omega) (by omega) (by omega) x31RowLayoutTheta_valid).2.2
  rw [← Nat.Ico_zero_eq_range 37119, ← Nat.Ico_zero_eq_range 2269]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 32506) (by omega : 32506 ≤ 37119),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 27852) (by omega : 27852 ≤ 32506),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 23217) (by omega : 23217 ≤ 27852),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 18560) (by omega : 18560 ≤ 23217),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 13921) (by omega : 13921 ≤ 18560),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 9285) (by omega : 9285 ≤ 13921),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 4673) (by omega : 4673 ≤ 9285)]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  unfold rowEvalZ
  rw [Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 99) (by omega : 99 ≤ 226),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 226) (by omega : 226 ≤ 431),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 431) (by omega : 431 ≤ 784),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 784) (by omega : 784 ≤ 1149),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1149) (by omega : 1149 ≤ 1434),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1434) (by omega : 1434 ≤ 1721),
      Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1721) (by omega : 1721 ≤ 2269)]

end

end TruthMines.UnitDistanceDensity2D
