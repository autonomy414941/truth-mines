module

public import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

/-!
# Precompiled `25`-Bit and `125`-Bit `𝔽_5` Covering Masks

Pure `ℕ`/`Bool` finite bitmask certificates for `2 × 2`, `2 × 3`, and `3 × 3` affine box/cube
hitting over `ℤ/5ℤ`, isolated into a standalone module so `decide` runs once and is cached as
precompiled `.olean` data for `F5ShiftScale.lean` and `CodimensionFourCollapse.lean`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

abbrev Vec3Nat := ℕ × ℕ × ℕ

def mZ1D (p : ℕ) : ℕ :=
  match p with
  | 0 => 28
  | 1 => 25
  | 2 => 19
  | 3 => 7
  | _ => 14

def mY2D (p : ℕ) : ℕ :=
  match p with
  | 0 => 1082368
  | 1 => 1081345
  | 2 => 1048609
  | 3 => 1057
  | _ => 33824

def mX3D (p : ℕ) : ℕ :=
  match p with
  | 0 => 1267650638007162390353771757568
  | 1 => 1267650638007161264453864914945
  | 2 => 1267650600228229401496736759809
  | 3 => 1125899940397057
  | _ => 37778932988857102106624

def full25Mask : ℕ := 33554431

def full125Mask : ℕ := 42535295865117307932921825928971026431

lemma full25Mask_bit_ok :
    ∀ t0 < 5, ∀ t1 < 5, full25Mask.testBit (5 * t0 + t1) = true := by
  decide

lemma full125Mask_bit_ok :
    ∀ t0 < 5, ∀ t1 < 5, ∀ t2 < 5, full125Mask.testBit (25 * t0 + 5 * t1 + t2) = true := by
  decide

lemma mask2D_bit_iff :
    ∀ p0 < 5, ∀ p1 < 5, ∀ t0 < 5, ∀ t1 < 5,
      (mY2D p0 * mZ1D p1).testBit (5 * t0 + t1) =
        decide (1 ≤ (p0 + 5 - t0) % 5 ∧ (p0 + 5 - t0) % 5 ≤ 3 ∧
                1 ≤ (p1 + 5 - t1) % 5 ∧ (p1 + 5 - t1) % 5 ≤ 3) := by
  decide

lemma mask3D_bit_iff :
    ∀ p0 < 5, ∀ p1 < 5, ∀ p2 < 5, ∀ t0 < 5, ∀ t1 < 5, ∀ t2 < 5,
      (mX3D p0 * mY2D p1 * mZ1D p2).testBit (25 * t0 + 5 * t1 + t2) =
        decide (1 ≤ (p0 + 5 - t0) % 5 ∧ (p0 + 5 - t0) % 5 ≤ 3 ∧
                1 ≤ (p1 + 5 - t1) % 5 ∧ (p1 + 5 - t1) % 5 ≤ 3 ∧
                1 ≤ (p2 + 5 - t2) % 5 ∧ (p2 + 5 - t2) % 5 ≤ 3) := by
  decide

lemma foldl_or_init {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (init : ℕ),
      L.foldl (fun acc x ↦ acc ||| f x) init =
        init ||| L.foldl (fun acc x ↦ acc ||| f x) 0
  | [], init => by simp
  | a :: as, init => by
    simp only [List.foldl_cons, Nat.zero_or]
    rw [foldl_or_init f as (init ||| f a), foldl_or_init f as (f a), Nat.or_assoc]

lemma testBit_foldl_or {α : Type*} (f : α → ℕ) (idx : ℕ) :
    ∀ (L : List α) (init : ℕ),
      (L.foldl (fun acc x ↦ acc ||| f x) init).testBit idx = true ↔
        init.testBit idx = true ∨ ∃ x ∈ L, (f x).testBit idx = true
  | [], init => by simp
  | a :: as, init => by
    simp only [List.foldl_cons, testBit_foldl_or f idx as (init ||| f a),
      Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h0 | ha) | ⟨x, hx, hfx⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨x, Or.inr hx, hfx⟩
    · rintro (h0 | ⟨x, rfl | hx, hfx⟩)
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr hfx)
      · exact Or.inr ⟨x, hx, hfx⟩

lemma testBit_foldl2_or (L0 L1 : List ℕ) (g : ℕ → ℕ → ℕ) (idx : ℕ)
    (h : (L0.foldl (fun acc0 x0 ↦
      L1.foldl (fun acc1 x1 ↦ acc1 ||| g x0 x1) acc0) 0).testBit idx = true) :
    ∃ x0 ∈ L0, ∃ x1 ∈ L1, (g x0 x1).testBit idx = true := by
  let f0 (x0 : ℕ) : ℕ := L1.foldl (fun acc1 x1 ↦ acc1 ||| g x0 x1) 0
  have h0 : ∀ (M : List ℕ) (init : ℕ),
      M.foldl (fun acc0 x0 ↦ L1.foldl (fun acc1 x1 ↦ acc1 ||| g x0 x1) acc0) init =
      M.foldl (fun acc0 x0 ↦ acc0 ||| f0 x0) init := by
    intro M
    induction M with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons]
      rw [foldl_or_init (g a) L1 init]
      exact ih (init ||| f0 a)
  rw [h0 L0 0, testBit_foldl_or] at h
  rcases h with hfalse | ⟨x0, hx0, hb0⟩
  · simp at hfalse
  · dsimp [f0] at hb0
    rw [testBit_foldl_or] at hb0
    rcases hb0 with hfalse | ⟨x1, hx1, hb1⟩
    · simp at hfalse
    · exact ⟨x0, hx0, x1, hx1, hb1⟩

lemma testBit_foldl3_or (L0 L1 L2 : List ℕ) (g : ℕ → ℕ → ℕ → ℕ) (idx : ℕ)
    (h : (L0.foldl (fun acc0 x0 ↦ L1.foldl (fun acc1 x1 ↦
      L2.foldl (fun acc2 x2 ↦ acc2 ||| g x0 x1 x2) acc1) acc0) 0).testBit idx = true) :
    ∃ x0 ∈ L0, ∃ x1 ∈ L1, ∃ x2 ∈ L2, (g x0 x1 x2).testBit idx = true := by
  let f1 (x0 x1 : ℕ) : ℕ := L2.foldl (fun acc2 x2 ↦ acc2 ||| g x0 x1 x2) 0
  let f0 (x0 : ℕ) : ℕ := L1.foldl (fun acc1 x1 ↦ acc1 ||| f1 x0 x1) 0
  have h1 : ∀ (x0 : ℕ) (M : List ℕ) (init : ℕ),
      M.foldl (fun acc1 x1 ↦ L2.foldl (fun acc2 x2 ↦ acc2 ||| g x0 x1 x2) acc1) init =
        M.foldl (fun acc1 x1 ↦ acc1 ||| f1 x0 x1) init := by
    intro x0 M
    induction M with
    | nil => intro init; rfl
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [foldl_or_init (fun x2 ↦ g x0 b x2) L2 init]
      exact ih (init ||| f1 x0 b)
  have h0 : ∀ (M : List ℕ) (init : ℕ),
      M.foldl (fun acc0 x0 ↦ L1.foldl (fun acc1 x1 ↦
        L2.foldl (fun acc2 x2 ↦ acc2 ||| g x0 x1 x2) acc1) acc0) init =
      M.foldl (fun acc0 x0 ↦ acc0 ||| f0 x0) init := by
    intro M
    induction M with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, h1 a L1 init]
      rw [foldl_or_init (f1 a) L1 init]
      exact ih (init ||| f0 a)
  rw [h0 L0 0, testBit_foldl_or] at h
  rcases h with hfalse | ⟨x0, hx0, hb0⟩
  · simp at hfalse
  · dsimp [f0] at hb0
    rw [testBit_foldl_or] at hb0
    rcases hb0 with hfalse | ⟨x1, hx1, hb1⟩
    · simp at hfalse
    · dsimp [f1] at hb1
      rw [testBit_foldl_or] at hb1
      rcases hb1 with hfalse | ⟨x2, hx2, hb2⟩
      · simp at hfalse
      · exact ⟨x0, hx0, x1, hx1, x2, hx2, hb2⟩

def check2x2BoxNat (a b c d : ℕ) : Bool :=
  let step (acc y1 y2 : ℕ) : ℕ :=
    let p0 := (a * y1 + b * y2) % 5
    let p1 := (c * y1 + d * y2) % 5
    acc ||| (mY2D p0 * mZ1D p1)
  let acc :=
    ([1, 2, 3, 4] : List ℕ).foldl
      (fun acc1 y1 ↦ ([1, 2, 3, 4] : List ℕ).foldl (fun acc2 y2 ↦ step acc2 y1 y2) acc1) 0
  decide (acc = full25Mask)

lemma f5_2x2_box_ok :
    (([0, 1, 2, 3, 4] : List ℕ).all fun a ↦
      ([0, 1, 2, 3, 4] : List ℕ).all fun b ↦
        ([0, 1, 2, 3, 4] : List ℕ).all fun c ↦
          ([0, 1, 2, 3, 4] : List ℕ).all fun d ↦
            if (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) then true
            else check2x2BoxNat a b c d) = true := by
  decide

def isSignNorm3 (v : Vec3Nat) : Bool :=
  if v.1 ≠ 0 then decide (v.1 = 1 ∨ v.1 = 2)
  else if v.2.1 ≠ 0 then decide (v.2.1 = 1 ∨ v.2.1 = 2)
  else decide (v.2.2 = 1 ∨ v.2.2 = 2)

def sign62Nat : List Vec3Nat :=
  (([0, 1, 2, 3, 4] : List ℕ).flatMap fun a ↦
    ([0, 1, 2, 3, 4] : List ℕ).flatMap fun b ↦
      ([0, 1, 2, 3, 4] : List ℕ).map fun c ↦ (a, b, c)).filter isSignNorm3

def sign60Nat : List Vec3Nat :=
  sign62Nat.filter fun v ↦ decide (¬ (v.2.1 = 0 ∧ v.2.2 = 0))

def check2x3BoxNat (r0 r1 : Vec3Nat) : Bool :=
  let step (acc u0 u1 y2 : ℕ) : ℕ :=
    let p0 := (r0.1 * u0 + r0.2.1 * u1 + r0.2.2 * y2) % 5
    let p1 := (r1.1 * u0 + r1.2.1 * u1 + r1.2.2 * y2) % 5
    acc ||| (mY2D p0 * mZ1D p1)
  let acc :=
    ([1, 2, 3] : List ℕ).foldl
      (fun acc1 u0 ↦ ([1, 2, 3] : List ℕ).foldl
        (fun acc2 u1 ↦ ([1, 2, 3, 4] : List ℕ).foldl
          (fun acc3 y2 ↦ step acc3 u0 u1 y2) acc2) acc1) 0
  decide (acc = full25Mask)

lemma f5_s2_2x3_ok :
    (([0, 1, 2, 3, 4] : List ℕ).all fun a0 ↦
      ([0, 1, 2, 3, 4] : List ℕ).all fun b0 ↦
        sign62Nat.all fun r1 ↦
          if (a0 = 0 ∧ r1.1 = 0) ∨ (b0 = 0 ∧ r1.2.1 = 0) then true
          else check2x3BoxNat (a0, b0, 1) r1) = true := by
  decide

def invMod5Nat (x : ℕ) : ℕ :=
  match x with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

def projLine3 (v : Vec3Nat) : Vec3Nat :=
  let s :=
    if v.1 ≠ 0 then invMod5Nat v.1
    else if v.2.1 ≠ 0 then invMod5Nat v.2.1
    else invMod5Nat v.2.2
  ((v.1 * s) % 5, (v.2.1 * s) % 5, (v.2.2 * s) % 5)

def isE1Row (v : Vec3Nat) : Bool :=
  decide (v.1 = 0 ∧ v.2.2 = 0)

def isE2Row (v : Vec3Nat) : Bool :=
  decide (v.1 = 0 ∧ v.2.1 = 0)

def isExc3x3 (r0 r1 r2 : Vec3Nat) : Bool :=
  let zc0 := decide (r0.1 = 0 ∧ r1.1 = 0 ∧ r2.1 = 0)
  let zc1 := decide (r0.2.1 = 0 ∧ r1.2.1 = 0 ∧ r2.2.1 = 0)
  let zc2 := decide (r0.2.2 = 0 ∧ r1.2.2 = 0 ∧ r2.2.2 = 0)
  let e1cnt := (if isE1Row r0 then 1 else 0) + (if isE1Row r1 then 1 else 0) +
    (if isE1Row r2 then 1 else 0)
  let e2cnt := (if isE2Row r0 then 1 else 0) + (if isE2Row r1 then 1 else 0) +
    (if isE2Row r2 then 1 else 0)
  let p0 := projLine3 r0
  let allProp := decide (projLine3 r1 = p0 ∧ projLine3 r2 = p0)
  zc0 || zc1 || zc2 || decide (2 ≤ e1cnt) || decide (2 ≤ e2cnt) || allProp

def check3x3CubeNat (r0 r1 r2 : Vec3Nat) : Bool :=
  let step (acc u0 y1 y2 : ℕ) : ℕ :=
    let p0 := (r0.1 * u0 + r0.2.1 * y1 + r0.2.2 * y2) % 5
    let p1 := (r1.1 * u0 + r1.2.1 * y1 + r1.2.2 * y2) % 5
    let p2 := (r2.1 * u0 + r2.2.1 * y1 + r2.2.2 * y2) % 5
    acc ||| (mX3D p0 * mY2D p1 * mZ1D p2)
  let acc :=
    ([1, 2, 3] : List ℕ).foldl
      (fun acc1 u0 ↦ ([1, 2, 3, 4] : List ℕ).foldl
        (fun acc2 y1 ↦ ([1, 2, 3, 4] : List ℕ).foldl
          (fun acc3 y2 ↦ step acc3 u0 y1 y2) acc2) acc1) 0
  decide (acc = full125Mask)

def allUnorderedPairsVec (P : Vec3Nat → Vec3Nat → Bool) : List Vec3Nat → Bool
  | [] => true
  | x :: xs => (x :: xs).all (P x) && allUnorderedPairsVec P xs

lemma of_allUnorderedPairsVec {P : Vec3Nat → Vec3Nat → Bool} {L : List Vec3Nat}
    (h : allUnorderedPairsVec P L = true) {x y : Vec3Nat} (hx : x ∈ L) (hy : y ∈ L) :
    P x y = true ∨ P y x = true := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    unfold allUnorderedPairsVec at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxa
    · exact Or.inl (h.1 y hy)
    · rcases List.mem_cons.mp hy with rfl | hya
      · exact Or.inr (h.1 x hx)
      · exact ih h.2 hxa hya

lemma f5_s1_caseA_ok_0 :
    allUnorderedPairsVec
      (fun r1 r2 ↦ if isExc3x3 (0, 1, 1) r1 r2 then true else check3x3CubeNat (0, 1, 1) r1 r2)
      sign60Nat = true := by
  decide

lemma f5_s1_caseA_ok_1 :
    allUnorderedPairsVec
      (fun r1 r2 ↦ if isExc3x3 (1, 1, 1) r1 r2 then true else check3x3CubeNat (1, 1, 1) r1 r2)
      sign60Nat = true := by
  decide

lemma f5_s1_caseA_ok_2 :
    allUnorderedPairsVec
      (fun r1 r2 ↦ if isExc3x3 (2, 1, 1) r1 r2 then true else check3x3CubeNat (2, 1, 1) r1 r2)
      sign60Nat = true := by
  decide

lemma f5_s1_caseB_ok_0 :
    (([0, 1, 2, 3, 4] : List ℕ).all fun a1 ↦
      ([0, 1, 2, 3, 4] : List ℕ).all fun b1 ↦
        sign60Nat.all fun r2 ↦
          if isExc3x3 (0, 1, 0) (a1, b1, 1) r2 then true
          else check3x3CubeNat (0, 1, 0) (a1, b1, 1) r2) = true := by
  decide

lemma f5_s1_caseB_ok_1 :
    (([0, 1, 2, 3, 4] : List ℕ).all fun a1 ↦
      ([0, 1, 2, 3, 4] : List ℕ).all fun b1 ↦
        sign60Nat.all fun r2 ↦
          if isExc3x3 (1, 1, 0) (a1, b1, 1) r2 then true
          else check3x3CubeNat (1, 1, 0) (a1, b1, 1) r2) = true := by
  decide

lemma f5_s1_caseB_ok_2 :
    (([0, 1, 2, 3, 4] : List ℕ).all fun a1 ↦
      ([0, 1, 2, 3, 4] : List ℕ).all fun b1 ↦
        sign60Nat.all fun r2 ↦
          if isExc3x3 (2, 1, 0) (a1, b1, 1) r2 then true
          else check3x3CubeNat (2, 1, 0) (a1, b1, 1) r2) = true := by
  decide

end TruthMines.LonelyRunnerCodimensionFour
