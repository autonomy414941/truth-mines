module

public import TruthMines.Results.LonelyRunnerCodimensionFour.F5Masks

set_option autoImplicit false

/-!
# Precompiled `125`-Bit and `625`-Bit `𝔽_5` Covering Masks for Codimension Five

Pure `ℕ`/`Bool` finite bitmask primitives and `s = 2` (`4 × 3 × 3` box, `125`-bit mask) plus
`s = 1` Case B (`3 × 4 × 4` box, `625`-bit mask) certificates over `ℤ/5ℤ` used in the
codimension-`5` no-free-coordinate Lonely Runner collapse (`n ≥ 8`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFive

open TruthMines.LonelyRunnerCodimensionFour

abbrev Vec4Nat := ℕ × ℕ × ℕ × ℕ

def m4_1D (p : ℕ) : ℕ :=
  match p with
  | 0 => 30
  | 1 => 29
  | 2 => 27
  | 3 => 23
  | _ => 15

def m4_3D (p : ℕ) : ℕ :=
  match p with
  | 0 => 1267650638007162390353805312000
  | 1 => 1267650638007162390353771757569
  | 2 => 1267650638007161264453898469377
  | 3 => 1267650600228230527396643602433
  | _ => 37778932988857102106625

def m4_4D (p : ℕ) : ℕ :=
  match p with
  | 0 => 3273390607896141870013189696827599152293599089395397756694773868291726792119530172040230983402733964346814858022765439290901496446006940490331586560000
  | 1 => 3273390607896141870013189696827599152293599089395397756694773868291726792119530172040230983402733964346814858022722903995036379138074018664402615533569
  | 2 => 3273390607896141870013189696827599152293599089395397756694773868291726792117720920645897917849240667706054109462558095780500862632890415740207943909377
  | 3 => 3273390607896141870013189696827599152216642046043064789483291368096133796406483806277603157879397453791647432687809949815483007666934839629381141266433
  | _ => 76957043352332967211482500195592995714855617156960891076829807195928173895205368281684239900121547437003058970625

def full625Mask : ℕ :=
  139234637988958594318883410818490335842688858253435056475195084164406590796163250320615014993816265862385324388842602762167013693889631286567769205313788274787963704661873320009853338386431

private def pow25_1 : ℕ := 33554432

private def pow25 : ℕ → ℕ
  | 0 => 1
  | t + 1 => pow25_1 * pow25 t

private def pow125_1 : ℕ := 42535295865117307932921825928971026432

private def pow125 : ℕ → ℕ
  | 0 => 1
  | t + 1 => pow125_1 * pow125 t

private lemma pow25_eq : ∀ t : ℕ, pow25 t = 2 ^ (25 * t)
  | 0 => rfl
  | t + 1 => by
      have h1 : pow25_1 = 2 ^ 25 := by decide
      rw [pow25, h1, pow25_eq t, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private lemma pow125_eq : ∀ t : ℕ, pow125 t = 2 ^ (125 * t)
  | 0 => rfl
  | t + 1 => by
      have h1 : pow125_1 = 2 ^ 125 := by decide
      rw [pow125, h1, pow125_eq t, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

lemma full625Mask_bit_ok :
    ∀ t0 < 5, ∀ t1 < 5, ∀ t2 < 5, ∀ t3 < 5,
      full625Mask.testBit (125 * t0 + 25 * t1 + 5 * t2 + t3) = true := by
  decide

lemma m4_1D_bit_iff :
    ∀ p < 5, ∀ t < 5,
      (m4_1D p).testBit t = decide ((p + 5 - t) % 5 ≠ 0) := by
  decide

private lemma m4_3D_decomp :
    ∀ p < 5, ∀ t < 5,
      m4_3D p % pow25 t * (pow25 1 - 1) < pow25 t ∧
      (m4_3D p / pow25 t) % pow25 1 =
        if (m4_1D p).testBit t then 1 else 0 := by
  decide

private lemma m4_4D_decomp :
    ∀ p < 5, ∀ t < 5,
      m4_4D p % pow125 t * (pow125 1 - 1) < pow125 t ∧
      (m4_4D p / pow125 t) % pow125 1 =
        if (m4_1D p).testBit t then 1 else 0 := by
  decide

private lemma mask2D_lt_pow25 :
    ∀ p1 < 5, ∀ p2 < 5, mY2D p1 * mZ1D p2 ≤ pow25 1 - 1 := by
  decide

private lemma mask3D_lt_pow125 :
    ∀ p1 < 5, ∀ p2 < 5, ∀ p3 < 5, mX3D p1 * mY2D p2 * mZ1D p3 ≤ pow125 1 - 1 := by
  decide

private lemma testBit_block_mul {W M mask t k : ℕ}
    (hk : k < W) (hmask : mask ≤ 2 ^ W - 1)
    (hlow : (M % (2 ^ (W * t))) * (2 ^ W - 1) < 2 ^ (W * t))
    (hmid : (M / (2 ^ (W * t))) % (2 ^ W) = 0 ∨ (M / (2 ^ (W * t))) % (2 ^ W) = 1) :
    (M * mask).testBit (W * t + k) =
      (decide ((M / (2 ^ (W * t))) % (2 ^ W) = 1) && mask.testBit k) := by
  let A : ℕ := 2 ^ (W * t)
  let B : ℕ := 2 ^ W
  have hA_pos : 0 < A := Nat.two_pow_pos (W * t)
  have hB_pos : 0 < B := Nat.two_pow_pos W
  let L : ℕ := M % A
  let Q : ℕ := M / A
  let b : ℕ := Q % B
  let H : ℕ := Q / B
  have hM_eq : M = L + (b + B * H) * A := by
    have h1 : Q = b + B * H := (Nat.mod_add_div Q B).symm
    have h2 : M = L + A * Q := (Nat.mod_add_div M A).symm
    rw [h1, Nat.mul_comm A (b + B * H)] at h2
    exact h2
  have hLmask_lt : L * mask < A :=
    lt_of_le_of_lt (Nat.mul_le_mul_left L hmask) hlow
  have hdivA : (M * mask) / A = (b + B * H) * mask := by
    have hmul : M * mask = L * mask + ((b + B * H) * mask) * A := by
      rw [hM_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm A mask, ← Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_right _ _ hA_pos, Nat.div_eq_of_lt hLmask_lt, zero_add]
  have hmodB : ((M * mask) / A) % B = (b * mask) % B := by
    rw [hdivA]
    have h1 : (b + B * H) * mask = b * mask + B * (H * mask) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [h1, Nat.add_mul_mod_self_left]
  have hmask_lt_B : mask < B := by
    have h1 : 1 ≤ B := hB_pos
    omega
  have htb : (M * mask).testBit (W * t + k) = (((M * mask) / A) % B).testBit k := by
    rw [Nat.add_comm (W * t) k, Nat.testBit_add]
    dsimp [A, B]
    rw [Nat.testBit_mod_two_pow]
    simp [hk]
  rw [htb, hmodB]
  dsimp [b, Q, A, B]
  rcases hmid with hb0 | hb1
  · rw [hb0]; simp
  · rw [hb1, one_mul, Nat.mod_eq_of_lt hmask_lt_B]; simp

lemma mask3D_433_bit_iff {p0 p1 p2 t0 t1 t2 : ℕ}
    (hp0 : p0 < 5) (hp1 : p1 < 5) (hp2 : p2 < 5)
    (ht0 : t0 < 5) (ht1 : t1 < 5) (ht2 : t2 < 5) :
    (m4_3D p0 * (mY2D p1 * mZ1D p2)).testBit (25 * t0 + (5 * t1 + t2)) =
      (decide ((p0 + 5 - t0) % 5 ≠ 0) &&
        decide (1 ≤ (p1 + 5 - t1) % 5 ∧ (p1 + 5 - t1) % 5 ≤ 3 ∧
                1 ≤ (p2 + 5 - t2) % 5 ∧ (p2 + 5 - t2) % 5 ≤ 3)) := by
  rcases m4_3D_decomp p0 hp0 t0 ht0 with ⟨hlow, hmid⟩
  rw [pow25_eq t0, pow25_eq 1] at hlow hmid
  simp only [Nat.mul_one] at hlow hmid
  have h25 := mask2D_lt_pow25 p1 hp1 p2 hp2
  rw [pow25_eq 1, Nat.mul_one] at h25
  have hmid01 : (m4_3D p0 / 2 ^ (25 * t0)) % 2 ^ 25 = 0 ∨
      (m4_3D p0 / 2 ^ (25 * t0)) % 2 ^ 25 = 1 := by
    rw [hmid]; split_ifs <;> simp
  rw [testBit_block_mul (by omega : 5 * t1 + t2 < 25) h25 hlow hmid01]
  rw [hmid, mask2D_bit_iff p1 hp1 p2 hp2 t1 ht1 t2 ht2, ← m4_1D_bit_iff p0 hp0 t0 ht0]
  cases (m4_1D p0).testBit t0 <;> rfl

lemma mask4D_4333_bit_iff {p0 p1 p2 p3 t0 t1 t2 t3 : ℕ}
    (hp0 : p0 < 5) (hp1 : p1 < 5) (hp2 : p2 < 5) (hp3 : p3 < 5)
    (ht0 : t0 < 5) (ht1 : t1 < 5) (ht2 : t2 < 5) (ht3 : t3 < 5) :
    (m4_4D p0 * (mX3D p1 * mY2D p2 * mZ1D p3)).testBit
        (125 * t0 + (25 * t1 + 5 * t2 + t3)) =
      (decide ((p0 + 5 - t0) % 5 ≠ 0) &&
        decide (1 ≤ (p1 + 5 - t1) % 5 ∧ (p1 + 5 - t1) % 5 ≤ 3 ∧
                1 ≤ (p2 + 5 - t2) % 5 ∧ (p2 + 5 - t2) % 5 ≤ 3 ∧
                1 ≤ (p3 + 5 - t3) % 5 ∧ (p3 + 5 - t3) % 5 ≤ 3)) := by
  rcases m4_4D_decomp p0 hp0 t0 ht0 with ⟨hlow, hmid⟩
  rw [pow125_eq t0, pow125_eq 1] at hlow hmid
  simp only [Nat.mul_one] at hlow hmid
  have h125 := mask3D_lt_pow125 p1 hp1 p2 hp2 p3 hp3
  rw [pow125_eq 1, Nat.mul_one] at h125
  have hmid01 : (m4_4D p0 / 2 ^ (125 * t0)) % 2 ^ 125 = 0 ∨
      (m4_4D p0 / 2 ^ (125 * t0)) % 2 ^ 125 = 1 := by
    rw [hmid]; split_ifs <;> simp
  rw [testBit_block_mul (by omega : 25 * t1 + 5 * t2 + t3 < 125) h125 hlow hmid01]
  rw [hmid, mask3D_bit_iff p1 hp1 p2 hp2 p3 hp3 t1 ht1 t2 ht2 t3 ht3,
    ← m4_1D_bit_iff p0 hp0 t0 ht0]
  cases (m4_1D p0).testBit t0 <;> rfl

def eqVec3B (u v : Vec3Nat) : Bool :=
  Nat.beq u.1 v.1 && Nat.beq u.2.1 v.2.1 && Nat.beq u.2.2 v.2.2

def eqVec4B (u v : Vec4Nat) : Bool :=
  Nat.beq u.1 v.1 && Nat.beq u.2.1 v.2.1 && Nat.beq u.2.2.1 v.2.2.1 && Nat.beq u.2.2.2 v.2.2.2

def projLine3B (v : Vec3Nat) : Vec3Nat :=
  let s :=
    if !(Nat.beq v.1 0) then invMod5Nat v.1
    else if !(Nat.beq v.2.1 0) then invMod5Nat v.2.1
    else invMod5Nat v.2.2
  (Nat.mod (Nat.mul v.1 s) 5, Nat.mod (Nat.mul v.2.1 s) 5, Nat.mod (Nat.mul v.2.2 s) 5)

def projLine4B (v : Vec4Nat) : Vec4Nat :=
  let s :=
    if !(Nat.beq v.1 0) then invMod5Nat v.1
    else if !(Nat.beq v.2.1 0) then invMod5Nat v.2.1
    else if !(Nat.beq v.2.2.1 0) then invMod5Nat v.2.2.1
    else invMod5Nat v.2.2.2
  (Nat.mod (Nat.mul v.1 s) 5, Nat.mod (Nat.mul v.2.1 s) 5,
   Nat.mod (Nat.mul v.2.2.1 s) 5, Nat.mod (Nat.mul v.2.2.2 s) 5)

def wtVec3B (v : Vec3Nat) : ℕ :=
  Nat.add (Nat.add (if Nat.beq v.1 0 then 0 else 1) (if Nat.beq v.2.1 0 then 0 else 1))
    (if Nat.beq v.2.2 0 then 0 else 1)

def wtVec4B (v : Vec4Nat) : ℕ :=
  Nat.add
    (Nat.add (if Nat.beq v.1 0 then 0 else 1) (if Nat.beq v.2.1 0 then 0 else 1))
    (Nat.add (if Nat.beq v.2.2.1 0 then 0 else 1) (if Nat.beq v.2.2.2 0 then 0 else 1))

def isExcS2B (r0 r1 r2 : Vec3Nat) : Bool :=
  let c0 : Vec3Nat := (r0.1, r1.1, r2.1)
  let c1 : Vec3Nat := (r0.2.1, r1.2.1, r2.2.1)
  let c2 : Vec3Nat := (r0.2.2, r1.2.2, r2.2.2)
  if Nat.blt (wtVec3B c0) 2 || Nat.blt (wtVec3B c1) 2 || Nat.blt (wtVec3B c2) 2 then true
  else
    let p0 := projLine3B c0
    let p1 := projLine3B c1
    let p2 := projLine3B c2
    eqVec3B p0 p1 || eqVec3B p0 p2 || eqVec3B p1 p2

def dot3Mod5 (r : Vec3Nat) (x0 x1 x2 : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.add (Nat.mul r.1 x0) (Nat.mul r.2.1 x1)) (Nat.mul r.2.2 x2)) 5

def checkS2First4B (r0 r1 r2 : Vec3Nat) : Bool :=
  let step (acc x0 x1 x2 : ℕ) : ℕ :=
    let p0 := dot3Mod5 r0 x0 x1 x2
    let p1 := dot3Mod5 r1 x0 x1 x2
    let p2 := dot3Mod5 r2 x0 x1 x2
    Nat.lor acc (Nat.mul (m4_3D p0) (Nat.mul (mY2D p1) (mZ1D p2)))
  let acc :=
    ([1, 2, 3, 4] : List ℕ).foldl
      (fun acc0 x0 ↦ ([1, 2, 3] : List ℕ).foldl
        (fun acc1 x1 ↦ ([1, 2, 3] : List ℕ).foldl
          (fun acc2 x2 ↦ step acc2 x0 x1 x2) acc1) acc0) 0
  Nat.beq acc full125Mask

def checkS2Any4B (r0 r1 r2 : Vec3Nat) : Bool :=
  checkS2First4B r0 r1 r2 || checkS2First4B r1 r0 r2 || checkS2First4B r2 r0 r1

def s2PairPred (b0 c0 : ℕ) (r1 r2 : Vec3Nat) : Bool :=
  checkS2Any4B (1, b0, c0) r1 r2 || isExcS2B (1, b0, c0) r1 r2

lemma f5_s2_ok_00 : allUnorderedPairsVec (s2PairPred 0 0) sign62Nat = true := by decide
lemma f5_s2_ok_01 : allUnorderedPairsVec (s2PairPred 0 1) sign62Nat = true := by decide
lemma f5_s2_ok_02 : allUnorderedPairsVec (s2PairPred 0 2) sign62Nat = true := by decide
lemma f5_s2_ok_11 : allUnorderedPairsVec (s2PairPred 1 1) sign62Nat = true := by decide
lemma f5_s2_ok_12 : allUnorderedPairsVec (s2PairPred 1 2) sign62Nat = true := by decide
lemma f5_s2_ok_22 : allUnorderedPairsVec (s2PairPred 2 2) sign62Nat = true := by decide

def isE0RowB (v : Vec3Nat) : Bool :=
  Nat.beq v.2.1 0 && Nat.beq v.2.2 0

def isExcS1B (r0 r1 r2 r3 : Vec3Nat) : Bool :=
  let c0 : Vec4Nat := (r0.1, r1.1, r2.1, r3.1)
  let c1 : Vec4Nat := (r0.2.1, r1.2.1, r2.2.1, r3.2.1)
  let c2 : Vec4Nat := (r0.2.2, r1.2.2, r2.2.2, r3.2.2)
  if Nat.blt (wtVec4B c0) 2 || Nat.blt (wtVec4B c1) 2 || Nat.blt (wtVec4B c2) 2 then true
  else
    let pc0 := projLine4B c0
    let pc1 := projLine4B c1
    let pc2 := projLine4B c2
    if eqVec4B pc0 pc1 || eqVec4B pc0 pc2 || eqVec4B pc1 pc2 then true
    else
      let e0cnt :=
        Nat.add
          (Nat.add (if isE0RowB r0 then 1 else 0) (if isE0RowB r1 then 1 else 0))
          (Nat.add (if isE0RowB r2 then 1 else 0) (if isE0RowB r3 then 1 else 0))
      if Nat.ble 2 e0cnt then true
      else
        let pr0 := projLine3B r0
        let pr1 := projLine3B r1
        let pr2 := projLine3B r2
        let pr3 := projLine3B r3
        (eqVec3B pr0 pr1 && eqVec3B pr0 pr2) ||
        (eqVec3B pr0 pr1 && eqVec3B pr0 pr3) ||
        (eqVec3B pr0 pr2 && eqVec3B pr0 pr3) ||
        (eqVec3B pr1 pr2 && eqVec3B pr1 pr3)

def checkS1First4B (r0 r1 r2 r3 : Vec3Nat) : Bool :=
  let step (acc x0 x1 x2 : ℕ) : ℕ :=
    let p0 := dot3Mod5 r0 x0 x1 x2
    let p1 := dot3Mod5 r1 x0 x1 x2
    let p2 := dot3Mod5 r2 x0 x1 x2
    let p3 := dot3Mod5 r3 x0 x1 x2
    Nat.lor acc (Nat.mul (m4_4D p0) (Nat.mul (mX3D p1) (Nat.mul (mY2D p2) (mZ1D p3))))
  let acc :=
    ([1, 2, 3] : List ℕ).foldl
      (fun acc0 x0 ↦ ([1, 2, 3, 4] : List ℕ).foldl
        (fun acc1 x1 ↦ ([1, 2, 3, 4] : List ℕ).foldl
          (fun acc2 x2 ↦ step acc2 x0 x1 x2) acc1) acc0) 0
  Nat.beq acc full625Mask

def checkS1Any4B (r0 r1 r2 r3 : Vec3Nat) : Bool :=
  checkS1First4B r0 r1 r2 r3 || checkS1First4B r1 r0 r2 r3 ||
    checkS1First4B r2 r0 r1 r3 || checkS1First4B r3 r0 r1 r2

def signC1OnlyNat : List Vec3Nat :=
  sign62Nat.filter fun v ↦ Nat.beq v.2.2 0 && !(Nat.beq v.2.1 0)

def signC2OnlyNat : List Vec3Nat :=
  sign62Nat.filter fun v ↦ Nat.beq v.2.1 0 && !(Nat.beq v.2.2 0)

lemma f5_s1_codim5_caseB_ok :
    (([0, 1, 2] : List ℕ).all fun a0 ↦
      signC1OnlyNat.all fun r1 ↦
        ([0, 1, 2, 3, 4] : List ℕ).all fun a2 ↦
          signC2OnlyNat.all fun r3 ↦
            checkS1Any4B (a0, 1, 0) r1 (a2, 0, 1) r3 ||
              isExcS1B (a0, 1, 0) r1 (a2, 0, 1) r3) = true := by
  decide

def idxVec3 (v : Vec3Nat) : ℕ :=
  Nat.add (Nat.add (Nat.mul 25 v.1) (Nat.mul 5 v.2.1)) v.2.2

def minNat (a b : ℕ) : ℕ :=
  if Nat.ble a b then a else b

def minIdx3 (u v w : Vec3Nat) : ℕ :=
  minNat (idxVec3 u) (minNat (idxVec3 v) (idxVec3 w))

def isSignNorm3B (v : Vec3Nat) : Bool :=
  if !(Nat.beq v.1 0) then Nat.beq v.1 1 || Nat.beq v.1 2
  else if !(Nat.beq v.2.1 0) then Nat.beq v.2.1 1 || Nat.beq v.2.1 2
  else Nat.beq v.2.2 1 || Nat.beq v.2.2 2

def swap12Sign (v : Vec3Nat) : Vec3Nat :=
  let w : Vec3Nat := (v.1, v.2.2, v.2.1)
  if isSignNorm3B w then w
  else (Nat.mod (Nat.sub 5 w.1) 5, Nat.mod (Nat.sub 5 w.2.1) 5, Nat.mod (Nat.sub 5 w.2.2) 5)

lemma swap12Sign_mem_and_invol :
    (sign62Nat.all fun v ↦
      decide (swap12Sign v ∈ sign62Nat ∧ swap12Sign (swap12Sign v) = v)) = true := by
  decide

lemma ble_total_nat (a b : ℕ) : Nat.ble a b = true ∨ Nat.ble b a = true := by
  by_cases h : a ≤ b
  · exact Or.inl (Nat.ble_eq_true_of_le h)
  · exact Or.inr (Nat.ble_eq_true_of_le (Nat.le_of_not_le h))

def s1SymPred (a0 : ℕ) (r1 r2 r3 : Vec3Nat) : Bool :=
  let s1 := swap12Sign r1
  let s2 := swap12Sign r2
  let s3 := swap12Sign r3
  if !(Nat.ble (minIdx3 r1 r2 r3) (minIdx3 s1 s2 s3)) then true
  else checkS1Any4B (a0, 1, 1) r1 r2 r3 || isExcS1B (a0, 1, 1) r1 r2 r3

def allUnorderedTriplesVec (P : Vec3Nat → Vec3Nat → Vec3Nat → Bool) : List Vec3Nat → Bool
  | [] => true
  | x :: xs => allUnorderedPairsVec (P x) (x :: xs) && allUnorderedTriplesVec P xs

def allUnorderedTriplesChunk (P : Vec3Nat → Vec3Nat → Vec3Nat → Bool) :
    ℕ → List Vec3Nat → Bool
  | 0, _ => true
  | _, [] => true
  | n + 1, x :: xs => allUnorderedPairsVec (P x) (x :: xs) && allUnorderedTriplesChunk P n xs

lemma allUnorderedTriplesVec_of_chunk {P : Vec3Nat → Vec3Nat → Vec3Nat → Bool} :
    ∀ (n : ℕ) (L : List Vec3Nat),
      allUnorderedTriplesChunk P n L = true →
      allUnorderedTriplesVec P (L.drop n) = true →
      allUnorderedTriplesVec P L = true
  | 0, L, _, hrest => by simpa using hrest
  | _ + 1, [], _, _ => rfl
  | n + 1, x :: xs, hchunk, hrest => by
      unfold allUnorderedTriplesChunk at hchunk
      rw [Bool.and_eq_true] at hchunk
      unfold allUnorderedTriplesVec
      rw [Bool.and_eq_true]
      exact ⟨hchunk.1, allUnorderedTriplesVec_of_chunk n xs hchunk.2 (by simpa using hrest)⟩

lemma of_allUnorderedTriplesVec {P : Vec3Nat → Vec3Nat → Vec3Nat → Bool} {L : List Vec3Nat}
    (h : allUnorderedTriplesVec P L = true) {x y z : Vec3Nat}
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    P x y z = true ∨ P x z y = true ∨ P y x z = true ∨
      P y z x = true ∨ P z x y = true ∨ P z y x = true := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    unfold allUnorderedTriplesVec at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxa
    · rcases of_allUnorderedPairsVec h.1 hy hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases List.mem_cons.mp hy with rfl | hya
      · rcases of_allUnorderedPairsVec h.1 hx hz with h1 | h2
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · rcases List.mem_cons.mp hz with rfl | hza
        · rcases of_allUnorderedPairsVec h.1 hx hy with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
        · exact ih h.2 hxa hya hza

end TruthMines.LonelyRunnerCodimensionFive
