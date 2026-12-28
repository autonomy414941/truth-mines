module

public import TruthMines.Results.TuranPowerSum.CertCore

/-!
# Typeclass-Free Tree-Cached Kernel Evaluator (`CertFast`)

Eliminates all typeclass dictionary unfolding and `@ite` `Decidable` proof-term
construction from `decide +kernel` reduction via `bcond` (`Bool` pattern matching),
direct C++ kernel GMP primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.mod`, `Nat.ble`, `Nat.beq`), strict `forceNat`/`forceInt`/`forceIv` CBV bindings,
and tree-level caching (`ZUCache`, `HCache`, `YCache`, `WCache`) across inner splits
and scoped witness subtrees.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

def SC_NAT : Nat := 68719476736
def SC2_INT : Int := Int.ofNat 4722366482869645213696
def SC_INT : Int := Int.ofNat 68719476736
def NEG_SC_INT : Int := Int.negSucc 68719476735
def ZERO_INT : Int := Int.ofNat 0
def ONE_INT : Int := Int.ofNat 1
def TWO_INT : Int := Int.ofNat 2
def TWO_SC_INT : Int := Int.ofNat 137438953472
def THREE_INT : Int := Int.ofNat 3
def FOUR_INT : Int := Int.ofNat 4
def FIVE_INT : Int := Int.ofNat 5

/-! ### Direct `Bool` Conditional (`bcond`) and Strict CBV Helpers -/

@[inline] def bcond {α : Type} (b : Bool) (t e : α) : α :=
  match b with
  | true => t
  | false => e

@[simp] theorem bcond_eq_ite {α : Type} (b : Bool) (t e : α) :
    bcond b t e = (if b then t else e) := by
  cases b <;> rfl

def forceNat {α : Type} (x : Nat) (fk : Nat → α) : α :=
  match x with
  | 0 => fk 0
  | n + 1 => fk (Nat.add n 1)

@[simp] theorem forceNat_eq {α : Type} (x : Nat) (fk : Nat → α) : forceNat x fk = fk x := by
  cases x <;> rfl

def forceInt {α : Type} (x : Int) (fk : Int → α) : α :=
  match x with
  | Int.ofNat 0 => fk (Int.ofNat 0)
  | Int.ofNat (n + 1) => fk (Int.ofNat (Nat.add n 1))
  | Int.negSucc 0 => fk (Int.negSucc 0)
  | Int.negSucc (n + 1) => fk (Int.negSucc (Nat.add n 1))

@[simp] theorem forceInt_eq {α : Type} (x : Int) (fk : Int → α) : forceInt x fk = fk x := by
  rcases x with (_ | n) | (_ | n) <;> rfl

def forceIv {α : Type} (a : Iv) (fk : Iv → α) : α :=
  forceInt a.lo fun l =>
  forceInt a.hi fun h =>
  fk ⟨l, h⟩

@[simp] theorem forceIv_eq {α : Type} (a : Iv) (fk : Iv → α) : forceIv a fk = fk a := by
  rcases a with ⟨l, h⟩
  simp [forceIv]

def forceIvPair {α : Type} (p : Iv × Iv) (fk : Iv → Iv → α) : α :=
  forceIv p.1 fun a =>
  forceIv p.2 fun b =>
  fk a b

@[simp] theorem forceIvPair_eq {α : Type} (p : Iv × Iv) (fk : Iv → Iv → α) :
    forceIvPair p fk = fk p.1 p.2 := by
  rcases p with ⟨a, b⟩
  simp [forceIvPair]

/-! ### Direct Kernel-Primitive `Int` Operations -/

def isubNatNat (m n : Nat) : Int :=
  match Nat.sub n m with
  | 0 => Int.ofNat (Nat.sub m n)
  | k + 1 => Int.negSucc k

def iadd (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (Nat.add m n)
  | Int.ofNat m, Int.negSucc n => isubNatNat m (Nat.succ n)
  | Int.negSucc m, Int.ofNat n => isubNatNat n (Nat.succ m)
  | Int.negSucc m, Int.negSucc n => Int.negSucc (Nat.succ (Nat.add m n))

@[simp] theorem iadd_eq (a b : Int) : iadd a b = a + b := by
  cases a <;> cases b <;> rfl

def ineg (a : Int) : Int :=
  match a with
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (n + 1) => Int.negSucc n
  | Int.negSucc n => Int.ofNat (Nat.succ n)

@[simp] theorem ineg_eq (a : Int) : ineg a = -a := by
  rcases a with (_ | n) | n <;> rfl

def isub (a b : Int) : Int := iadd a (ineg b)

@[simp] theorem isub_eq (a b : Int) : isub a b = a - b := by
  rw [isub, iadd_eq, ineg_eq, Int.sub_eq_add_neg]

def inegOfNat : Nat → Int
  | 0 => Int.ofNat 0
  | k + 1 => Int.negSucc k

def imul (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (Nat.mul m n)
  | Int.ofNat m, Int.negSucc n => inegOfNat (Nat.mul m (Nat.succ n))
  | Int.negSucc m, Int.ofNat n => inegOfNat (Nat.mul (Nat.succ m) n)
  | Int.negSucc m, Int.negSucc n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))

@[simp] theorem imul_eq (a b : Int) : imul a b = a * b := by
  cases a <;> cases b <;> rfl

def ifdiv (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (Nat.div m n)
  | Int.ofNat m, Int.negSucc n => inegOfNat (Nat.div m (Nat.succ n))
  | Int.negSucc _, Int.ofNat 0 => Int.ofNat 0
  | Int.negSucc m, Int.ofNat (n + 1) => Int.negSucc (Nat.div m (Nat.succ n))
  | Int.negSucc m, Int.negSucc n => Int.ofNat (Nat.succ (Nat.div m (Nat.succ n)))

@[simp] theorem ifdiv_eq (a b : Int) : ifdiv a b = fdiv a b := by
  rcases a with m | m <;> rcases b with (_ | n) | n <;> rfl

def icdiv (a b : Int) : Int := ineg (ifdiv (ineg a) b)

@[simp] theorem icdiv_eq (a b : Int) : icdiv a b = cdiv a b := by
  simp [icdiv, cdiv, fdiv]

def itoNat (a : Int) : Nat :=
  match a with
  | Int.ofNat n => n
  | Int.negSucc _ => 0

@[simp] theorem itoNat_eq (a : Int) : itoNat a = a.toNat := by
  cases a <;> rfl

def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

def intBlt (a b : Int) : Bool := !(intBle b a)

theorem intBle_eq_true_iff (a b : Int) : intBle a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [intBle, Nat.ble_eq] <;> omega

theorem intBlt_eq_true_iff (a b : Int) : intBlt a b = true ↔ a < b := by
  unfold intBlt
  rw [Bool.not_eq_true', ← Bool.not_eq_true, intBle_eq_true_iff]
  omega

theorem intBle_ite {α : Type} (a b : Int) (x y : α) :
    (if intBle a b then x else y) = (if a ≤ b then x else y) := by
  by_cases h : a ≤ b
  · have hb : intBle a b = true := (intBle_eq_true_iff a b).2 h
    simp [hb, h]
  · have hb : intBle a b = false := Bool.eq_false_iff.2 fun ht => h ((intBle_eq_true_iff a b).1 ht)
    simp [hb, h]

theorem intBlt_ite {α : Type} (a b : Int) (x y : α) :
    (if intBlt a b then x else y) = (if a < b then x else y) := by
  by_cases h : a < b
  · have hb : intBlt a b = true := (intBlt_eq_true_iff a b).2 h
    simp [hb, h]
  · have hb : intBlt a b = false := Bool.eq_false_iff.2 fun ht => h ((intBlt_eq_true_iff a b).1 ht)
    simp [hb, h]

theorem intBgt_eq_decide (a b : Int) : intBlt b a = decide (a > b) := by
  change intBlt b a = decide (b < a)
  by_cases h : b < a
  · rw [decide_eq_true h, (intBlt_eq_true_iff b a).2 h]
  · rw [decide_eq_false h, Bool.eq_false_iff]
    exact fun hb => h ((intBlt_eq_true_iff b a).1 hb)

def fmin (a b : Int) : Int := bcond (intBle a b) a b
def fmax (a b : Int) : Int := bcond (intBle a b) b a

@[simp] theorem fmin_eq (a b : Int) : fmin a b = min a b := by
  unfold fmin; rw [bcond_eq_ite, intBle_ite]
  by_cases h : a ≤ b
  · simp [h, Int.min_eq_left h]
  · have h' : b ≤ a := by omega
    simp [h, Int.min_eq_right h']

@[simp] theorem fmax_eq (a b : Int) : fmax a b = max a b := by
  unfold fmax; rw [bcond_eq_ite, intBle_ite]
  by_cases h : a ≤ b
  · simp [h, Int.max_eq_right h]
  · have h' : b ≤ a := by omega
    simp [h, Int.max_eq_left h']

def fmin4 (a b c d : Int) : Int := fmin (fmin a b) (fmin c d)
def fmax4 (a b c d : Int) : Int := fmax (fmax a b) (fmax c d)

@[simp] theorem fmin4_eq (a b c d : Int) : fmin4 a b c d = min4 a b c d := by simp [fmin4, min4]
@[simp] theorem fmax4_eq (a b c d : Int) : fmax4 a b c d = max4 a b c d := by simp [fmax4, max4]

/-! ### Typeclass-Free Interval Arithmetic and Square-Root Mirrors -/

def fastIvAdd (a b : Iv) : Iv := ⟨iadd a.lo b.lo, iadd a.hi b.hi⟩
@[simp] theorem fastIvAdd_eq (a b : Iv) : fastIvAdd a b = Iv.add a b := by simp [fastIvAdd, Iv.add]

def fastIvSub (a b : Iv) : Iv := ⟨isub a.lo b.hi, isub a.hi b.lo⟩
@[simp] theorem fastIvSub_eq (a b : Iv) : fastIvSub a b = Iv.sub a b := by simp [fastIvSub, Iv.sub]

def fastIvNeg (a : Iv) : Iv := ⟨ineg a.hi, ineg a.lo⟩
@[simp] theorem fastIvNeg_eq (a : Iv) : fastIvNeg a = Iv.neg a := by simp [fastIvNeg, Iv.neg]

def fastIvScaleInt (a : Iv) (k : Int) : Iv :=
  bcond (intBle ZERO_INT k) ⟨imul a.lo k, imul a.hi k⟩ ⟨imul a.hi k, imul a.lo k⟩

@[simp] theorem fastIvScaleInt_eq (a : Iv) (k : Int) :
    fastIvScaleInt a k = Iv.scaleInt a k := by
  unfold fastIvScaleInt Iv.scaleInt ZERO_INT
  simp only [bcond_eq_ite, imul_eq]
  exact intBle_ite 0 k _ _

def fastIvMulRaw (a b : Iv) : Iv :=
  forceInt (imul a.lo b.lo) fun p1 =>
  forceInt (imul a.lo b.hi) fun p2 =>
  forceInt (imul a.hi b.lo) fun p3 =>
  forceInt (imul a.hi b.hi) fun p4 =>
  ⟨ifdiv (fmin4 p1 p2 p3 p4) SC_INT, icdiv (fmax4 p1 p2 p3 p4) SC_INT⟩

def fastIvMul (a b : Iv) : Iv :=
  bcond (intBle a.lo a.hi && intBle b.lo b.hi)
    (bcond (intBle ZERO_INT a.lo)
      (bcond (intBle ZERO_INT b.lo)
        ⟨ifdiv (imul a.lo b.lo) SC_INT, icdiv (imul a.hi b.hi) SC_INT⟩
        (bcond (intBle b.hi ZERO_INT)
          ⟨ifdiv (imul a.hi b.lo) SC_INT, icdiv (imul a.lo b.hi) SC_INT⟩
          ⟨ifdiv (imul a.hi b.lo) SC_INT, icdiv (imul a.hi b.hi) SC_INT⟩))
      (bcond (intBle a.hi ZERO_INT)
        (bcond (intBle ZERO_INT b.lo)
          ⟨ifdiv (imul a.lo b.hi) SC_INT, icdiv (imul a.hi b.lo) SC_INT⟩
          (bcond (intBle b.hi ZERO_INT)
            ⟨ifdiv (imul a.hi b.hi) SC_INT, icdiv (imul a.lo b.lo) SC_INT⟩
            ⟨ifdiv (imul a.lo b.hi) SC_INT, icdiv (imul a.lo b.lo) SC_INT⟩))
        (bcond (intBle ZERO_INT b.lo)
          ⟨ifdiv (imul a.lo b.hi) SC_INT, icdiv (imul a.hi b.hi) SC_INT⟩
          (bcond (intBle b.hi ZERO_INT)
            ⟨ifdiv (imul a.hi b.lo) SC_INT, icdiv (imul a.lo b.lo) SC_INT⟩
            (fastIvMulRaw a b)))))
    (fastIvMulRaw a b)

@[simp] theorem fastIvMul_eq (a b : Iv) : fastIvMul a b = Iv.mul a b := by
  rcases a with ⟨al, ah⟩; rcases b with ⟨bl, bh⟩
  have hz : ZERO_INT = 0 := rfl
  have hsc : SC_INT = SC := rfl
  unfold fastIvMul fastIvMulRaw Iv.mul
  dsimp only
  simp only [hz, hsc, bcond_eq_ite, forceInt_eq, fmin4_eq, fmax4_eq, imul_eq, ifdiv_eq, icdiv_eq,
    intBle_ite]
  by_cases hab : al ≤ ah ∧ bl ≤ bh
  · have hcond : (intBle al ah && intBle bl bh) = true :=
      Bool.and_eq_true_iff.mpr ⟨(intBle_eq_true_iff al ah).2 hab.1, (intBle_eq_true_iff bl bh).2 hab.2⟩
    simp only [hcond, ↓reduceIte]
    rcases hab with ⟨ha, hb⟩
    by_cases ha0 : 0 ≤ al
    · simp only [ha0, ↓reduceIte]
      have hah0 : 0 ≤ ah := Int.le_trans ha0 ha
      by_cases hb0 : 0 ≤ bl
      · simp only [hb0, ↓reduceIte]
        have h12 : al * bl ≤ al * bh := Int.mul_le_mul_of_nonneg_left hb ha0
        have h13 : al * bl ≤ ah * bl := Int.mul_le_mul_of_nonneg_right ha hb0
        have h24 : al * bh ≤ ah * bh := Int.mul_le_mul_of_nonneg_right ha (Int.le_trans hb0 hb)
        have h34 : ah * bl ≤ ah * bh := Int.mul_le_mul_of_nonneg_left hb hah0
        have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bl := by unfold min4; omega
        have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bh := by unfold max4; omega
        rw [hmin, hmax]
      · simp only [hb0, ↓reduceIte]
        have hbl0 : bl ≤ 0 := by omega
        by_cases hbh0 : bh ≤ 0
        · simp only [hbh0, ↓reduceIte]
          have h31 : ah * bl ≤ al * bl := Int.mul_le_mul_of_nonpos_right ha hbl0
          have h12 : al * bl ≤ al * bh := Int.mul_le_mul_of_nonneg_left hb ha0
          have h34 : ah * bl ≤ ah * bh := Int.mul_le_mul_of_nonneg_left hb hah0
          have h42 : ah * bh ≤ al * bh := Int.mul_le_mul_of_nonpos_right ha hbh0
          have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bl := by unfold min4; omega
          have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bh := by unfold max4; omega
          rw [hmin, hmax]
        · simp only [hbh0, ↓reduceIte]
          have hbh_nn : 0 ≤ bh := by omega
          have h31 : ah * bl ≤ al * bl := Int.mul_le_mul_of_nonpos_right ha hbl0
          have h12 : al * bl ≤ al * bh := Int.mul_le_mul_of_nonneg_left hb ha0
          have h24 : al * bh ≤ ah * bh := Int.mul_le_mul_of_nonneg_right ha hbh_nn
          have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bl := by unfold min4; omega
          have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bh := by unfold max4; omega
          rw [hmin, hmax]
    · simp only [ha0, ↓reduceIte]
      have hal0 : al ≤ 0 := by omega
      by_cases hah0 : ah ≤ 0
      · simp only [hah0, ↓reduceIte]
        by_cases hb0 : 0 ≤ bl
        · simp only [hb0, ↓reduceIte]
          have hbh_nn : 0 ≤ bh := Int.le_trans hb0 hb
          have h21 : al * bh ≤ al * bl := Int.mul_le_mul_of_nonpos_left hal0 hb
          have h13 : al * bl ≤ ah * bl := Int.mul_le_mul_of_nonneg_right ha hb0
          have h24 : al * bh ≤ ah * bh := Int.mul_le_mul_of_nonneg_right ha hbh_nn
          have h43 : ah * bh ≤ ah * bl := Int.mul_le_mul_of_nonpos_left hah0 hb
          have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bh := by unfold min4; omega
          have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bl := by unfold max4; omega
          rw [hmin, hmax]
        · simp only [hb0, ↓reduceIte]
          have hbl0 : bl ≤ 0 := by omega
          by_cases hbh0 : bh ≤ 0
          · simp only [hbh0, ↓reduceIte]
            have h42 : ah * bh ≤ al * bh := Int.mul_le_mul_of_nonpos_right ha hbh0
            have h21 : al * bh ≤ al * bl := Int.mul_le_mul_of_nonpos_left hal0 hb
            have h43 : ah * bh ≤ ah * bl := Int.mul_le_mul_of_nonpos_left hah0 hb
            have h31 : ah * bl ≤ al * bl := Int.mul_le_mul_of_nonpos_right ha hbl0
            have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bh := by unfold min4; omega
            have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bl := by unfold max4; omega
            rw [hmin, hmax]
          · simp only [hbh0, ↓reduceIte]
            have hbh_nn : 0 ≤ bh := by omega
            have h24 : al * bh ≤ ah * bh := Int.mul_le_mul_of_nonneg_right ha hbh_nn
            have h43 : ah * bh ≤ ah * bl := Int.mul_le_mul_of_nonpos_left hah0 hb
            have h31 : ah * bl ≤ al * bl := Int.mul_le_mul_of_nonpos_right ha hbl0
            have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bh := by unfold min4; omega
            have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bl := by unfold max4; omega
            rw [hmin, hmax]
      · simp only [hah0, ↓reduceIte]
        have hah_nn : 0 ≤ ah := by omega
        by_cases hb0 : 0 ≤ bl
        · simp only [hb0, ↓reduceIte]
          have hbh_nn : 0 ≤ bh := Int.le_trans hb0 hb
          have h21 : al * bh ≤ al * bl := Int.mul_le_mul_of_nonpos_left hal0 hb
          have h13 : al * bl ≤ ah * bl := Int.mul_le_mul_of_nonneg_right ha hb0
          have h34 : ah * bl ≤ ah * bh := Int.mul_le_mul_of_nonneg_left hb hah_nn
          have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bh := by unfold min4; omega
          have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bh := by unfold max4; omega
          rw [hmin, hmax]
        · simp only [hb0, ↓reduceIte]
          have hbl0 : bl ≤ 0 := by omega
          by_cases hbh0 : bh ≤ 0
          · simp only [hbh0, ↓reduceIte]
            have h34 : ah * bl ≤ ah * bh := Int.mul_le_mul_of_nonneg_left hb hah_nn
            have h42 : ah * bh ≤ al * bh := Int.mul_le_mul_of_nonpos_right ha hbh0
            have h21 : al * bh ≤ al * bl := Int.mul_le_mul_of_nonpos_left hal0 hb
            have hmin : min4 (al * bl) (al * bh) (ah * bl) (ah * bh) = ah * bl := by unfold min4; omega
            have hmax : max4 (al * bl) (al * bh) (ah * bl) (ah * bh) = al * bl := by unfold max4; omega
            rw [hmin, hmax]
          · simp only [hbh0, ↓reduceIte]
  · have hcond : (intBle al ah && intBle bl bh) = false := Bool.eq_false_iff.2 fun ht => by
      rcases Bool.and_eq_true_iff.mp ht with ⟨h1, h2⟩
      exact hab ⟨(intBle_eq_true_iff al ah).1 h1, (intBle_eq_true_iff bl bh).1 h2⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

def fastIvMulPtR (a : Iv) (k : Int) : Iv :=
  bcond (intBle a.lo a.hi)
    (bcond (intBle ZERO_INT k)
      ⟨ifdiv (imul a.lo k) SC_INT, icdiv (imul a.hi k) SC_INT⟩
      ⟨ifdiv (imul a.hi k) SC_INT, icdiv (imul a.lo k) SC_INT⟩)
    (fastIvMul a (Iv.pt k))

@[simp] theorem fastIvMulPtR_eq (a : Iv) (k : Int) : fastIvMulPtR a k = Iv.mul a (Iv.pt k) := by
  rcases a with ⟨al, ah⟩
  have hz : ZERO_INT = 0 := rfl
  have hsc : SC_INT = SC := rfl
  unfold fastIvMulPtR
  dsimp only
  simp only [hz, hsc, bcond_eq_ite, fastIvMul_eq, imul_eq, ifdiv_eq, icdiv_eq, intBle_ite]
  by_cases ha : al ≤ ah
  · simp only [ha, ↓reduceIte, Iv.pt, Iv.mul]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      have hle : al * k ≤ ah * k := Int.mul_le_mul_of_nonneg_right ha hk
      have hmin : min4 (al * k) (al * k) (ah * k) (ah * k) = al * k := by unfold min4; omega
      have hmax : max4 (al * k) (al * k) (ah * k) (ah * k) = ah * k := by unfold max4; omega
      rw [hmin, hmax]
    · simp only [hk, ↓reduceIte]
      have hk0 : k ≤ 0 := by omega
      have hle : ah * k ≤ al * k := Int.mul_le_mul_of_nonpos_right ha hk0
      have hmin : min4 (al * k) (al * k) (ah * k) (ah * k) = ah * k := by unfold min4; omega
      have hmax : max4 (al * k) (al * k) (ah * k) (ah * k) = al * k := by unfold max4; omega
      rw [hmin, hmax]
  · simp only [ha, ↓reduceIte]

def fastIvSq (a : Iv) : Iv :=
  bcond (intBle ZERO_INT a.lo)
    ⟨ifdiv (imul a.lo a.lo) SC_INT, icdiv (imul a.hi a.hi) SC_INT⟩
    (bcond (intBle a.hi ZERO_INT)
      ⟨ifdiv (imul a.hi a.hi) SC_INT, icdiv (imul a.lo a.lo) SC_INT⟩
      (forceInt (fmax (ineg a.lo) a.hi) fun m =>
       ⟨ZERO_INT, icdiv (imul m m) SC_INT⟩))

@[simp] theorem fastIvSq_eq (a : Iv) : fastIvSq a = Iv.sq a := by
  unfold fastIvSq Iv.sq ZERO_INT SC_INT SC
  simp only [bcond_eq_ite, forceInt_eq, fmax_eq, ineg_eq, imul_eq, ifdiv_eq, icdiv_eq, intBle_ite]
  rfl

def fastIvDivPos (a b : Iv) : Iv :=
  let lo := bcond (intBle ZERO_INT a.lo) (ifdiv (imul a.lo SC_INT) b.hi) (ifdiv (imul a.lo SC_INT) b.lo)
  let hi := bcond (intBle ZERO_INT a.hi) (icdiv (imul a.hi SC_INT) b.lo) (icdiv (imul a.hi SC_INT) b.hi)
  ⟨lo, hi⟩

@[simp] theorem fastIvDivPos_eq (a b : Iv) : fastIvDivPos a b = Iv.divPos a b := by
  unfold fastIvDivPos Iv.divPos ZERO_INT SC_INT SC
  simp only [bcond_eq_ite, imul_eq, ifdiv_eq, icdiv_eq, intBle_ite]
  rfl

def fastIvClampNN (a : Iv) : Iv := ⟨fmax ZERO_INT a.lo, fmax ZERO_INT a.hi⟩
@[simp] theorem fastIvClampNN_eq (a : Iv) : fastIvClampNN a = Iv.clampNN a := by
  simp [fastIvClampNN, Iv.clampNN, ZERO_INT]

def fastCmul (aRe aIm bRe bIm : Iv) : Iv × Iv :=
  forceIv (fastIvMul aRe bRe) fun p1 =>
  forceIv (fastIvMul aIm bIm) fun p2 =>
  forceIv (fastIvMul aRe bIm) fun p3 =>
  forceIv (fastIvMul aIm bRe) fun p4 =>
  (fastIvSub p1 p2, fastIvAdd p3 p4)

@[simp] theorem fastCmul_eq (aRe aIm bRe bIm : Iv) :
    fastCmul aRe aIm bRe bIm = cmul aRe aIm bRe bIm := by
  simp [fastCmul, cmul]

def fastCmulReLo (aRe aIm bRe bIm : Iv) : Int :=
  isub (fastIvMul aRe bRe).lo (fastIvMul aIm bIm).hi

@[simp] theorem fastCmulReLo_eq (aRe aIm bRe bIm : Iv) :
    fastCmulReLo aRe aIm bRe bIm = (cmul aRe aIm bRe bIm).1.lo := by
  simp [fastCmulReLo, cmul, Iv.sub]

def fastCmulReHi (aRe aIm bRe bIm : Iv) : Int :=
  isub (fastIvMul aRe bRe).hi (fastIvMul aIm bIm).lo

@[simp] theorem fastCmulReHi_eq (aRe aIm bRe bIm : Iv) :
    fastCmulReHi aRe aIm bRe bIm = (cmul aRe aIm bRe bIm).1.hi := by
  simp [fastCmulReHi, cmul, Iv.sub]

def fastCmulPtReLo (kr ki : Int) (bRe bIm : Iv) : Int :=
  isub (fastIvMulPtR bRe kr).lo (fastIvMulPtR bIm ki).hi

theorem fastIvMul_comm_pt (k : Int) (b : Iv) : Iv.mul b (Iv.pt k) = Iv.mul (Iv.pt k) b := by
  rcases b with ⟨bl, bh⟩
  unfold Iv.mul Iv.pt
  dsimp only
  have h1 : bl * k = k * bl := Int.mul_comm bl k
  have h2 : bh * k = k * bh := Int.mul_comm bh k
  rw [h1, h2]
  have hmin : min4 (k * bl) (k * bl) (k * bh) (k * bh) = min4 (k * bl) (k * bh) (k * bl) (k * bh) := by
    unfold min4; omega
  have hmax : max4 (k * bl) (k * bl) (k * bh) (k * bh) = max4 (k * bl) (k * bh) (k * bl) (k * bh) := by
    unfold max4; omega
  rw [hmin, hmax]

private theorem iv_pt_lo (k : Int) : (Iv.pt k).lo = k := rfl

@[simp] theorem fastCmulPtReLo_eq (kr ki : Int) (bRe bIm : Iv) :
    fastCmulPtReLo kr ki bRe bIm = (cmul (Iv.pt kr) (Iv.pt ki) bRe bIm).1.lo := by
  simp [fastCmulPtReLo, cmul, Iv.sub, fastIvMul_comm_pt]

def fastCmulPtReHi (kr ki : Int) (bRe bIm : Iv) : Int :=
  isub (fastIvMulPtR bRe kr).hi (fastIvMulPtR bIm ki).lo

@[simp] theorem fastCmulPtReHi_eq (kr ki : Int) (bRe bIm : Iv) :
    fastCmulPtReHi kr ki bRe bIm = (cmul (Iv.pt kr) (Iv.pt ki) bRe bIm).1.hi := by
  simp [fastCmulPtReHi, cmul, Iv.sub, fastIvMul_comm_pt]

def fastInitSqrtGuess (u : Nat) : Nat :=
  bcond (Nat.ble 281474976710656 u)
    (bcond (Nat.ble 4722366482869645213696 u)
      (bcond (Nat.ble 19342813113834066795298816 u)
        (bcond (Nat.ble 4951760157141521099596496896 u)
          (bcond (Nat.ble 79228162514264337593543950336 u) 562949953421312 140737488355328)
          (bcond (Nat.ble 309485009821345068724781056 u) 35184372088832 8796093022208))
        (bcond (Nat.ble 75557863725914323419136 u)
          (bcond (Nat.ble 1208925819614629174706176 u) 2199023255552 549755813888)
          137438953472))
      (bcond (Nat.ble 1152921504606846976 u)
        (bcond (Nat.ble 18446744073709551616 u)
          (bcond (Nat.ble 295147905179352825856 u) 34359738368 8589934592)
          2147483648)
        (bcond (Nat.ble 4503599627370496 u)
          (bcond (Nat.ble 72057594037927936 u) 536870912 134217728)
          33554432)))
    (bcond (Nat.ble 16777216 u)
      (bcond (Nat.ble 68719476736 u)
        (bcond (Nat.ble 1099511627776 u)
          (bcond (Nat.ble 17592186044416 u) 8388608 2097152)
          524288)
        (bcond (Nat.ble 268435456 u)
          (bcond (Nat.ble 4294967296 u) 131072 32768)
          8192))
      (bcond (Nat.ble 4096 u)
        (bcond (Nat.ble 65536 u)
          (bcond (Nat.ble 1048576 u) 2048 512)
          128)
        (bcond (Nat.ble 16 u)
          (bcond (Nat.ble 256 u) 32 8)
          2)))

private theorem nat_ble_ite {α : Type} (a b : Nat) (x y : α) :
    (if Nat.ble a b then x else y) = (if b ≥ a then x else y) := by
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, h]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.2 fun ht => h (Nat.ble_eq.mp ht)
    simp [hb, h]

private theorem nat_beq_eq (a b : Nat) : Nat.beq a b = (a == b) := rfl

@[simp] theorem fastInitSqrtGuess_eq (u : Nat) : fastInitSqrtGuess u = initSqrtGuess u := by
  unfold fastInitSqrtGuess initSqrtGuess
  simp only [bcond_eq_ite, nat_ble_ite]

def fastApproxSqrt (n : Int) : Int :=
  bcond (intBle n ZERO_INT) ZERO_INT
    (forceNat (itoNat n) fun u =>
     forceNat (fastInitSqrtGuess u) fun g0 =>
     forceNat (Nat.div (Nat.add g0 (Nat.div u g0)) 2) fun g1 =>
     forceNat (Nat.div (Nat.add g1 (Nat.div u g1)) 2) fun g2 =>
     forceNat (Nat.div (Nat.add g2 (Nat.div u g2)) 2) fun g3 =>
     forceNat (Nat.div (Nat.add g3 (Nat.div u g3)) 2) fun g4 =>
     forceNat (Nat.div (Nat.add g4 (Nat.div u g4)) 2) fun g5 =>
     Int.ofNat g5)

@[simp] theorem fastApproxSqrt_eq (n : Int) : fastApproxSqrt n = approxSqrt n := by
  unfold fastApproxSqrt approxSqrt ZERO_INT
  simp only [bcond_eq_ite, forceNat_eq, itoNat_eq, fastInitSqrtGuess_eq, intBle_ite]
  rfl

private theorem bool_and_ite {α : Type} (b1 b2 : Bool) (P1 P2 : Prop)
    [Decidable P1] [Decidable P2]
    (h1 : b1 = true ↔ P1) (h2 : b2 = true ↔ P2) (x y : α) :
    (if (b1 && b2) then x else y) = (if P1 ∧ P2 then x else y) := by
  by_cases hp : P1 ∧ P2
  · have hb : (b1 && b2) = true := Bool.and_eq_true_iff.mpr ⟨h1.2 hp.1, h2.2 hp.2⟩
    simp [hb, hp.1, hp.2]
  · have hb : (b1 && b2) = false := Bool.eq_false_iff.2 fun ht => by
      rcases Bool.and_eq_true_iff.mp ht with ⟨t1, t2⟩
      exact hp ⟨h1.1 t1, h2.1 t2⟩
    rw [hb]
    by_cases hp1 : P1
    · have hnp2 : ¬ P2 := fun hp2 => hp ⟨hp1, hp2⟩
      simp [hp1, hnp2]
    · simp [hp1]

private theorem bool_or_ite {α : Type} (b1 b2 : Bool) (P1 P2 : Prop)
    [Decidable P1] [Decidable P2]
    (h1 : b1 = true ↔ P1) (h2 : b2 = true ↔ P2) (x y : α) :
    (if (b1 || b2) then x else y) = (if P1 ∨ P2 then x else y) := by
  by_cases hp1 : P1
  · simp [h1.2 hp1, hp1]
  · have hb1 : b1 = false := Bool.eq_false_iff.2 fun ht => hp1 (h1.1 ht)
    by_cases hp2 : P2
    · simp [hb1, h2.2 hp2, hp1, hp2]
    · have hb2 : b2 = false := Bool.eq_false_iff.2 fun ht => hp2 (h2.1 ht)
      simp [hb1, hb2, hp1, hp2]

private theorem bool_or3_ite {α : Type} (b1 b2 b3 : Bool) (P1 P2 P3 : Prop)
    [Decidable P1] [Decidable P2] [Decidable P3]
    (h1 : b1 = true ↔ P1) (h2 : b2 = true ↔ P2) (h3 : b3 = true ↔ P3) (x y : α) :
    (if (b1 || (b2 || b3)) then x else y) = (if P1 ∨ P2 ∨ P3 then x else y) := by
  by_cases hp1 : P1
  · simp [h1.2 hp1, hp1]
  · have hb1 : b1 = false := Bool.eq_false_iff.2 fun ht => hp1 (h1.1 ht)
    simp only [hb1, Bool.false_or, hp1, false_or]
    exact bool_or_ite b2 b3 P2 P3 h2 h3 x y

def fastClampSqrtLo (n g : Int) : Int :=
  bcond (intBle n ZERO_INT) ZERO_INT
    (forceInt (imul g g) fun gg =>
     bcond (intBle ZERO_INT g && intBle gg n) g
       (forceInt (isub g ONE_INT) fun gm1 =>
        bcond (intBle ONE_INT g && intBle (imul gm1 gm1) n) gm1 ZERO_INT))

@[simp] theorem fastClampSqrtLo_eq (n g : Int) : fastClampSqrtLo n g = clampSqrtLo n g := by
  unfold fastClampSqrtLo clampSqrtLo ZERO_INT ONE_INT
  simp only [bcond_eq_ite, forceInt_eq, imul_eq, isub_eq, intBle_ite]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBle_eq_true_iff _ _)]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBle_eq_true_iff _ _)]
  rfl

def fastCertSqrtHi (n g : Int) : Int :=
  bcond (intBle n ZERO_INT) ZERO_INT
    (forceInt (isub g ONE_INT) fun gm1 =>
     bcond (intBle ZERO_INT gm1 && intBle n (imul gm1 gm1)) gm1
       (bcond (intBle ZERO_INT g && intBle n (imul g g)) g
         (forceInt (iadd g ONE_INT) fun gp1 =>
          bcond (intBle ZERO_INT gp1 && intBle n (imul gp1 gp1)) gp1 n)))

@[simp] theorem fastCertSqrtHi_eq (n g : Int) : fastCertSqrtHi n g = certSqrtHi n g := by
  unfold fastCertSqrtHi certSqrtHi ZERO_INT ONE_INT
  simp only [bcond_eq_ite, forceInt_eq, isub_eq, iadd_eq, imul_eq, intBle_ite]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBle_eq_true_iff _ _)]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBle_eq_true_iff _ _)]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBle_eq_true_iff _ _)]
  rfl

def fastIsqrtLo (n : Int) : Int :=
  forceInt n fun n =>
  forceInt (fastApproxSqrt n) fun g =>
  fastClampSqrtLo n g

@[simp] theorem fastIsqrtLo_eq (n : Int) : fastIsqrtLo n = isqrtLo n := by
  simp [fastIsqrtLo, isqrtLo]

def fastIsqrtHi (n : Int) : Int :=
  forceInt n fun n =>
  forceInt (fastApproxSqrt n) fun g =>
  fastCertSqrtHi n g

@[simp] theorem fastIsqrtHi_eq (n : Int) : fastIsqrtHi n = isqrtHi n := by
  simp [fastIsqrtHi, isqrtHi]

def fastIvSqrtNN (a : Iv) : Iv :=
  let lo := bcond (intBlt ZERO_INT a.lo) (fastIsqrtLo (imul a.lo SC_INT)) ZERO_INT
  let hi := bcond (intBlt ZERO_INT a.hi) (fastIsqrtHi (imul a.hi SC_INT)) ZERO_INT
  ⟨lo, hi⟩

@[simp] theorem fastIvSqrtNN_eq (a : Iv) : fastIvSqrtNN a = ivSqrtNN a := by
  unfold fastIvSqrtNN ivSqrtNN ZERO_INT SC_INT SC
  simp only [bcond_eq_ite, imul_eq, fastIsqrtLo_eq, fastIsqrtHi_eq, intBlt_ite]
  rfl

/-! ### Endpoint-Cached Circle-Arc Bound (`fastArcDotHiCached`) -/

def fastArcOneSidePre (br t0 x0Lo x0Hi t1 x1Lo x1Hi bi : Int) : Int :=
  let fHi (xLo xHi t : Int) : Int :=
    let tTerm := icdiv (imul (ineg bi) t) SC_INT
    let xTerm := bcond (intBle ZERO_INT br) (icdiv (imul br xHi) SC_INT) (icdiv (imul br xLo) SC_INT)
    iadd xTerm tTerm
  bcond (intBle br ZERO_INT)
    (fmax (fHi x0Lo x0Hi t0) (fHi x1Lo x1Hi t1))
    (forceInt (iadd (imul br t0) (bcond (intBle ZERO_INT bi) (imul bi x0Lo) (imul bi x0Hi))) fun g0Lo =>
     bcond (intBle ZERO_INT g0Lo && intBlt ZERO_INT x0Lo)
       (fHi x0Lo x0Hi t0)
       (forceInt (iadd (imul br t1) (bcond (intBle ZERO_INT bi) (imul bi x1Hi) (imul bi x1Lo))) fun g1Hi =>
        bcond (intBle g1Hi ZERO_INT && intBlt ZERO_INT x1Lo)
          (fHi x1Lo x1Hi t1)
          (fastIsqrtHi (iadd (imul br br) (imul bi bi)))))

theorem fastArcOneSidePre_eq (br t0 t1 bi : Int) :
    fastArcOneSidePre br
      t0 (isqrtLo (max 0 (SC * SC - t0 * t0))) (isqrtHi (max 0 (SC * SC - t0 * t0)))
      t1 (isqrtLo (max 0 (SC * SC - t1 * t1))) (isqrtHi (max 0 (SC * SC - t1 * t1))) bi =
    arcOneSideHi br t0 t1 bi := by
  unfold fastArcOneSidePre arcOneSideHi ZERO_INT SC_INT
  simp only [bcond_eq_ite, forceInt_eq, fmax_eq, iadd_eq, imul_eq, ineg_eq, icdiv_eq,
    fastIsqrtHi_eq, intBle_ite]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBlt_eq_true_iff _ _)]
  rw [bool_and_ite _ _ _ _ (intBle_eq_true_iff _ _) (intBlt_eq_true_iff _ _)]
  rfl

private theorem isqrtLo_sc2 : isqrtLo (max 0 (SC * SC - 0 * 0)) = SC_INT := by decide
private theorem isqrtHi_sc2 : isqrtHi (max 0 (SC * SC - 0 * 0)) = SC_INT := by decide

def fastArcDotHiPre (ByRe ByIm : Iv) (tLo tHi xLoLo xLoHi xHiLo xHiHi : Int) : Int :=
  forceInt ByRe.hi fun br =>
  bcond (intBle tHi ZERO_INT)
    (bcond (intBlt tLo ZERO_INT)
      (fastArcOneSidePre br tLo xLoLo xLoHi tHi xHiLo xHiHi ByIm.hi)
      br)
    (bcond (intBlt tLo ZERO_INT)
      (fmax (fastArcOneSidePre br tLo xLoLo xLoHi ZERO_INT SC_INT SC_INT ByIm.hi)
            (fastArcOneSidePre br ZERO_INT SC_INT SC_INT tHi xHiLo xHiHi ByIm.lo))
      (fastArcOneSidePre br tLo xLoLo xLoHi tHi xHiLo xHiHi ByIm.lo))

theorem fastArcDotHiPre_eq (ByRe ByIm : Iv) (yLo yHi : Int) :
    fastArcDotHiPre ByRe ByIm (max (-SC) yLo) (min SC yHi)
      (isqrtLo (max 0 (SC * SC - max (-SC) yLo * max (-SC) yLo)))
      (isqrtHi (max 0 (SC * SC - max (-SC) yLo * max (-SC) yLo)))
      (isqrtLo (max 0 (SC * SC - min SC yHi * min SC yHi)))
      (isqrtHi (max 0 (SC * SC - min SC yHi * min SC yHi))) =
    arcDotHi ByRe ByIm { lo := yLo, hi := yHi } := by
  unfold fastArcDotHiPre arcDotHi
  dsimp only
  simp only [bcond_eq_ite, forceInt_eq, fmax_eq, intBle_ite, intBlt_ite]
  have hz : ZERO_INT = 0 := rfl
  rw [hz]
  have h1 : fastArcOneSidePre ByRe.hi (max (-SC) yLo)
      (isqrtLo (max 0 (SC * SC - max (-SC) yLo * max (-SC) yLo)))
      (isqrtHi (max 0 (SC * SC - max (-SC) yLo * max (-SC) yLo)))
      0 SC_INT SC_INT ByIm.hi =
      arcOneSideHi ByRe.hi (max (-SC) yLo) 0 ByIm.hi := by
    rw [← isqrtLo_sc2]
    conv => lhs; arg 7; rw [isqrtLo_sc2, ← isqrtHi_sc2]
    exact fastArcOneSidePre_eq _ _ _ _
  have h2 : fastArcOneSidePre ByRe.hi 0 SC_INT SC_INT (min SC yHi)
      (isqrtLo (max 0 (SC * SC - min SC yHi * min SC yHi)))
      (isqrtHi (max 0 (SC * SC - min SC yHi * min SC yHi))) ByIm.lo =
      arcOneSideHi ByRe.hi 0 (min SC yHi) ByIm.lo := by
    rw [← isqrtLo_sc2]
    conv => lhs; arg 4; rw [isqrtLo_sc2, ← isqrtHi_sc2]
    exact fastArcOneSidePre_eq _ _ _ _
  rw [h1, h2, fastArcOneSidePre_eq, fastArcOneSidePre_eq]

/-! ### Structure Forcing for `EvalCtx` and `OData` -/

def forceAmgm1Entry (e : Amgm1Entry) : Amgm1Entry :=
  forceInt e.mug fun mug =>
  forceInt e.nug fun nug =>
  forceInt e.m3 fun m3 =>
  forceInt e.phi0 fun phi0 =>
  forceInt e.dphi1 fun dphi1 =>
  forceInt e.dphi2 fun dphi2 =>
  forceInt e.dphi3 fun dphi3 =>
  forceInt e.kapDiv2M3 fun kapDiv2M3 =>
  ⟨mug, nug, m3, phi0, dphi1, dphi2, dphi3, kapDiv2M3⟩

@[simp] theorem forceAmgm1Entry_eq (e : Amgm1Entry) : forceAmgm1Entry e = e := by
  rcases e with ⟨_, _, _, _, _, _, _, _⟩; simp [forceAmgm1Entry]

def forceAmgm1List : List Amgm1Entry → List Amgm1Entry
  | [] => []
  | e :: es => match forceAmgm1Entry e with | e' => e' :: forceAmgm1List es

@[simp] theorem forceAmgm1List_eq : ∀ es : List Amgm1Entry, forceAmgm1List es = es
  | [] => rfl
  | e :: es => by simp [forceAmgm1List, forceAmgm1List_eq es]

def forceAmgm2Entry (e : Amgm2Entry) : Amgm2Entry :=
  forceInt e.mug fun mug =>
  forceInt e.nug fun nug =>
  forceInt e.phi0 fun phi0 =>
  forceInt e.dphi1 fun dphi1 =>
  forceInt e.dphi2 fun dphi2 =>
  ⟨mug, nug, phi0, dphi1, dphi2⟩

@[simp] theorem forceAmgm2Entry_eq (e : Amgm2Entry) : forceAmgm2Entry e = e := by
  rcases e with ⟨_, _, _, _, _⟩; simp [forceAmgm2Entry]

def forceAmgm2List : List Amgm2Entry → List Amgm2Entry
  | [] => []
  | e :: es => match forceAmgm2Entry e with | e' => e' :: forceAmgm2List es

@[simp] theorem forceAmgm2List_eq : ∀ es : List Amgm2Entry, forceAmgm2List es = es
  | [] => rfl
  | e :: es => by simp [forceAmgm2List, forceAmgm2List_eq es]

def forceCtx {α : Type} (c : EvalCtx) (fk : EvalCtx → α) : α :=
  forceIv c.qIv fun qIv =>
  forceIv c.q2Iv fun q2Iv =>
  forceIv c.omqIv fun omqIv =>
  forceIv c.rIv fun rIv =>
  forceIv c.r2Iv fun r2Iv =>
  forceIv c.omrIv fun omrIv =>
  forceIv c.omr2Iv fun omr2Iv =>
  forceIv c.rPlusInvr fun rPlusInvr =>
  forceIv c.invRIv fun invRIv =>
  forceIv c.xiIv fun xiIv =>
  forceIv c.kapIv fun kapIv =>
  forceIv c.cIv fun cIv =>
  forceIv c.tMaxIv fun tMaxIv =>
  forceIv c.c100_61 fun c100_61 =>
  forceIv c.c397_65 fun c397_65 =>
  forceIv c.c3_2 fun c3_2 =>
  forceIv c.c60_13 fun c60_13 =>
  forceInt c.omTh1Hi0 fun omTh1Hi0 =>
  forceInt c.omTh1Hi1 fun omTh1Hi1 =>
  forceInt c.omTh1Hi2 fun omTh1Hi2 =>
  forceInt c.omTh2Hi0 fun omTh2Hi0 =>
  forceInt c.omTh2Hi1 fun omTh2Hi1 =>
  forceIv c.cm2Iv fun cm2Iv =>
  forceIv c.bm2Iv fun bm2Iv =>
  forceInt c.termXHi fun termXHi =>
  forceInt c.coefSBHi fun coefSBHi =>
  fk {
    qIv := qIv, q2Iv := q2Iv, omqIv := omqIv, rIv := rIv, r2Iv := r2Iv,
    omrIv := omrIv, omr2Iv := omr2Iv, rPlusInvr := rPlusInvr, invRIv := invRIv,
    xiIv := xiIv, kapIv := kapIv, cIv := cIv, tMaxIv := tMaxIv,
    c100_61 := c100_61, c397_65 := c397_65, c3_2 := c3_2, c60_13 := c60_13,
    omTh1Hi0 := omTh1Hi0, omTh1Hi1 := omTh1Hi1, omTh1Hi2 := omTh1Hi2,
    omTh2Hi0 := omTh2Hi0, omTh2Hi1 := omTh2Hi1,
    cm2Iv := cm2Iv, bm2Iv := bm2Iv, termXHi := termXHi, coefSBHi := coefSBHi,
    amgm1 := forceAmgm1List c.amgm1, amgm2 := forceAmgm2List c.amgm2
  }

@[simp] theorem forceCtx_eq {α : Type} (c : EvalCtx) (fk : EvalCtx → α) :
    forceCtx c fk = fk c := by
  rcases c with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp [forceCtx]

def forceOData {α : Type} (o : OData) (fk : OData → α) : α :=
  forceIv o.sIv fun sIv =>
  forceIv o.rsIv fun rsIv =>
  forceIv o.pIv fun pIv =>
  forceIv o.sqrtPIv fun sqrtPIv =>
  forceIv o.omr2S fun omr2S =>
  forceIv o.rBigIv fun rBigIv =>
  forceInt o.hRootLo fun hRootLo =>
  forceInt o.rhsYHi fun rhsYHi =>
  forceInt o.m2Hi fun m2Hi =>
  forceInt o.vSqLo fun vSqLo =>
  forceInt o.rgRatioHi fun rgRatioHi =>
  forceInt o.epsVmHi fun epsVmHi =>
  forceInt o.rvLo fun rvLo =>
  forceInt o.lHi fun lHi =>
  forceInt o.k1sHi fun k1sHi =>
  forceInt o.b1uBaseHi fun b1uBaseHi =>
  forceInt o.b1sBaseHi fun b1sBaseHi =>
  forceIv o.r2SD fun r2SD =>
  forceIv o.r2VD fun r2VD =>
  fk {
    sIv := sIv, rsIv := rsIv, pIv := pIv, sqrtPIv := sqrtPIv, omr2S := omr2S,
    rBigIv := rBigIv, hRootLo := hRootLo, rhsYHi := rhsYHi, m2Hi := m2Hi,
    vSqLo := vSqLo, rgRatioHi := rgRatioHi, epsVmHi := epsVmHi, rvLo := rvLo,
    lHi := lHi, k1sHi := k1sHi, b1uBaseHi := b1uBaseHi, b1sBaseHi := b1sBaseHi,
    r2SD := r2SD, r2VD := r2VD
  }

@[simp] theorem forceOData_eq {α : Type} (o : OData) (fk : OData → α) :
    forceOData o fk = fk o := by
  rcases o with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp [forceOData]

/-! ### Typeclass-Free `evalOuter` Mirror -/

def fastFoldAmgm1 (base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo : Int) :
    List Amgm1Entry → Int → Int
  | [], best => best
  | e :: es, best =>
      forceInt (isub
        (iadd (iadd (iadd (iadd (iadd (iadd base (imul e.mug dVeffHi)) (imul e.nug emDvHi))
          (icdiv (imul e.phi0 vh) SC_INT))
          (icdiv (imul e.dphi1 mVs1) SC_INT))
          (icdiv (imul e.dphi2 mVs2) SC_INT))
          (icdiv (imul e.dphi3 mVs3) SC_INT))
        (ifdiv (imul e.kapDiv2M3 dVshLo) SC_INT)) fun val =>
      forceInt (bcond (intBlt val best) val best) fun nextBest =>
      fastFoldAmgm1 base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo es nextBest

@[simp] theorem fastFoldAmgm1_eq (base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo : Int) :
    ∀ (es : List Amgm1Entry) (best : Int),
      fastFoldAmgm1 base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo es best =
        foldAmgm1 base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo es best
  | [], _ => rfl
  | e :: es, best => by
      unfold fastFoldAmgm1 foldAmgm1 SC_INT
      simp only [bcond_eq_ite, forceInt_eq, isub_eq, iadd_eq, imul_eq, icdiv_eq, ifdiv_eq,
        intBlt_ite, fastFoldAmgm1_eq base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo es]
      rfl

def fastGetBstarHi (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv) (invkHi vh : Int) :
    Int × Int :=
  forceInt (fmax ZERO_INT (isub dVIv.lo (icdiv (imul tIv.hi invkHi) SC_INT))) fun dVshLo =>
  forceInt (fmax ZERO_INT (isub (iadd (icdiv (imul (imul TWO_INT ctx.xiIv.hi) vh) SC_INT)
    (imul TWO_INT emDvIv.hi)) (ifdiv (imul ctx.kapIv.lo dVshLo) SC_INT))) fun remNHi =>
  forceInt (icdiv (imul ctx.rIv.hi invkHi) SC_INT) fun base =>
  forceInt (iadd base (fastIsqrtHi (imul (icdiv (imul vh remNHi) SC_INT) SC_INT))) fun csHi =>
  forceInt (fmin vh (icdiv (imul ctx.omTh1Hi0 sIv.hi) SC_INT)) fun mVs1 =>
  forceInt (fmin vh (icdiv (imul ctx.omTh1Hi1 sIv.hi) SC_INT)) fun mVs2 =>
  forceInt (fmin vh (icdiv (imul ctx.omTh1Hi2 sIv.hi) SC_INT)) fun mVs3 =>
  forceInt (fastFoldAmgm1 base dVeffIv.hi emDvIv.hi vh mVs1 mVs2 mVs3 dVshLo ctx.amgm1 csHi)
    fun bstHi =>
  (bstHi, remNHi)

@[simp] theorem fastGetBstarHi_eq (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv)
    (invkHi vh : Int) :
    fastGetBstarHi ctx tIv sIv dVIv dVeffIv emDvIv invkHi vh =
      getBstarHi ctx tIv sIv dVIv dVeffIv emDvIv invkHi vh := by
  unfold fastGetBstarHi getBstarHi ZERO_INT TWO_INT SC_INT
  simp only [forceInt_eq, fmax_eq, fmin_eq, isub_eq, iadd_eq, imul_eq, icdiv_eq, ifdiv_eq,
    fastIsqrtHi_eq, fastFoldAmgm1_eq]
  rfl

def fastRefineVRoot (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv) (invkHi : Int) :
    Nat → Int → Int → Int × Int
  | 0, vlo, vhi => (vlo, vhi)
  | k + 1, vlo, vhi =>
      let p := fastGetBstarHi ctx tIv sIv dVIv dVeffIv emDvIv invkHi vhi
      forceInt p.1 fun bh =>
      forceInt (isub (iadd SC_INT (ifdiv (imul dVIv.lo SC_INT) ctx.rIv.hi)) bh) fun numLo =>
      forceInt (iadd (iadd SC_INT (icdiv (imul dVIv.hi SC_INT) ctx.rIv.lo)) bh) fun numHi =>
      forceInt (fmax vlo (ifdiv (imul numLo SC_INT) ctx.rPlusInvr.hi)) fun vlo' =>
      forceInt (fmin vhi (icdiv (imul numHi SC_INT) ctx.rPlusInvr.lo)) fun vhi' =>
      fastRefineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi k vlo' vhi'

@[simp] theorem fastRefineVRoot_eq (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv)
    (invkHi : Int) :
    ∀ (k : Nat) (vlo vhi : Int),
      fastRefineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi k vlo vhi =
        refineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi k vlo vhi
  | 0, _, _ => rfl
  | k + 1, vlo, vhi => by
      unfold fastRefineVRoot refineVRoot SC_INT
      simp only [forceInt_eq, fastGetBstarHi_eq, isub_eq, iadd_eq, imul_eq, ifdiv_eq, icdiv_eq,
        fmax_eq, fmin_eq, fastRefineVRoot_eq ctx tIv sIv dVIv dVeffIv emDvIv invkHi k]
      rfl

def fastFoldAmgm2 (base dVeffHi emDvHi v1Hi mVs1 mVs2 : Int) :
    List Amgm2Entry → Int → Int
  | [], best => best
  | e :: es, best =>
      forceInt (iadd (iadd (iadd (iadd (iadd base (imul e.mug dVeffHi)) (imul e.nug emDvHi))
        (icdiv (imul e.phi0 v1Hi) SC_INT))
        (icdiv (imul e.dphi1 mVs1) SC_INT))
        (icdiv (imul e.dphi2 mVs2) SC_INT)) fun val =>
      forceInt (bcond (intBlt val best) val best) fun nextBest =>
      fastFoldAmgm2 base dVeffHi emDvHi v1Hi mVs1 mVs2 es nextBest

@[simp] theorem fastFoldAmgm2_eq (base dVeffHi emDvHi v1Hi mVs1 mVs2 : Int) :
    ∀ (es : List Amgm2Entry) (best : Int),
      fastFoldAmgm2 base dVeffHi emDvHi v1Hi mVs1 mVs2 es best =
        foldAmgm2 base dVeffHi emDvHi v1Hi mVs1 mVs2 es best
  | [], _ => rfl
  | e :: es, best => by
      unfold fastFoldAmgm2 foldAmgm2 SC_INT
      simp only [bcond_eq_ite, forceInt_eq, iadd_eq, imul_eq, icdiv_eq, intBlt_ite,
        fastFoldAmgm2_eq base dVeffHi emDvHi v1Hi mVs1 mVs2 es]
      rfl

def fastGetB2Hi (ctx : EvalCtx) (sIv dVeffIv emDvIv : Iv) (svHi invkHi v1Hi : Int) : Int :=
  forceInt (icdiv (imul (icdiv (imul ctx.rIv.hi svHi) SC_INT) invkHi) SC_INT) fun base =>
  forceInt (iadd base (fastIsqrtHi (imul (icdiv (imul v1Hi
    (iadd (icdiv (imul (imul TWO_INT ctx.xiIv.hi) v1Hi) SC_INT) (imul TWO_INT emDvIv.hi))) SC_INT) SC_INT)))
    fun csHi =>
  forceInt (fmin v1Hi (icdiv (imul ctx.omTh2Hi0 sIv.hi) SC_INT)) fun mVs1 =>
  forceInt (fmin v1Hi (icdiv (imul ctx.omTh2Hi1 sIv.hi) SC_INT)) fun mVs2 =>
  fastFoldAmgm2 base dVeffIv.hi emDvIv.hi v1Hi mVs1 mVs2 ctx.amgm2 csHi

@[simp] theorem fastGetB2Hi_eq (ctx : EvalCtx) (sIv dVeffIv emDvIv : Iv)
    (svHi invkHi v1Hi : Int) :
    fastGetB2Hi ctx sIv dVeffIv emDvIv svHi invkHi v1Hi =
      getB2Hi ctx sIv dVeffIv emDvIv svHi invkHi v1Hi := by
  unfold fastGetB2Hi getB2Hi TWO_INT SC_INT
  simp only [forceInt_eq, iadd_eq, imul_eq, icdiv_eq, fmin_eq, fastIsqrtHi_eq, fastFoldAmgm2_eq]
  rfl

def fastEvalOuter (ctx : EvalCtx) (uIv wIv rhoIv vRawIv : Iv) : OuterRes :=
  forceIv (fastIvMul uIv ctx.tMaxIv) fun tIv =>
  forceIv (fastIvAdd ctx.rIv tIv) fun sIv =>
  forceIv (fastIvMul ctx.rIv sIv) fun rsIv =>
  forceIv (fastIvMul ctx.omr2Iv (fastIvSq sIv)) fun omr2S2 =>
  bcond (intBlt ctx.q2Iv.hi omr2S2.lo) .pruned
    (forceIv (fastIvClampNN (fastIvSub ctx.q2Iv omr2S2)) fun pIv =>
     forceIv (fastIvSqrtNN pIv) fun sqrtPIv =>
     forceIv (fastIvMul wIv tIv) fun eIv =>
     forceIv (fastIvMul rhoIv eIv) fun dVeffIv =>
     forceIv (fastIvSub (Iv.pt SC_INT) rhoIv) fun omRhoIv =>
     forceIv (fastIvMul omRhoIv eIv) fun emDvIv =>
     forceIv (fastIvMul (fastIvSub (Iv.pt SC_INT) (fastIvMul wIv omRhoIv)) tIv) fun dVIv =>
     forceIv (fastIvSub (Iv.pt SC_INT) wIv) fun omWIv =>
     forceInt (fastIvAdd (fastIvDivPos (fastIvMul omWIv tIv) ctx.omrIv)
       (fastIvMul ctx.c100_61 eIv)).hi fun invkCHi =>
     forceInt (isub SC_INT (fastIvMul ctx.c397_65 eIv).hi) fun denomSubLo =>
     forceInt (
       bcond (intBlt ZERO_INT denomSubLo)
         (forceInt (fastIvAdd (fastIvAdd (fastIvDivPos (fastIvMul omWIv tIv) ctx.omrIv)
           (fastIvMul (fastIvMul ctx.c3_2 ctx.rIv) tIv)) (fastIvMul ctx.c60_13 dVeffIv)).hi
           fun numSubHi =>
          forceInt (icdiv (imul numSubHi SC_INT) denomSubLo) fun qUpHi =>
          forceInt (icdiv (imul FOUR_INT qUpHi) THREE_INT) fun x43Hi =>
          forceInt (icdiv (imul x43Hi (fastIsqrtHi (imul x43Hi SC_INT))) SC_INT) fun invkSubHi =>
          fmin invkCHi invkSubHi)
         invkCHi) fun invkHi =>
     let vr := fastRefineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi 5 ZERO_INT sIv.hi
     forceInt (fmax vRawIv.lo vr.1) fun vLo =>
     forceInt (fmin vRawIv.hi vr.2) fun vHi =>
     bcond (intBlt vHi vLo) .pruned
       (let vIv : Iv := ⟨vLo, vHi⟩
        bcond (intBle vIv.lo ZERO_INT) .failed
          (let bp := fastGetBstarHi ctx tIv sIv dVIv dVeffIv emDvIv invkHi vIv.hi
           forceInt bp.1 fun bstHi =>
           forceInt bp.2 fun remNHi =>
           forceIv (fastIvSub (fastIvAdd (Iv.pt SC_INT) (fastIvDivPos dVIv ctx.rIv))
             (fastIvMul ctx.rPlusInvr vIv)) fun tauIv =>
           bcond (intBlt bstHi tauIv.lo || intBlt tauIv.hi (ineg bstHi)) .pruned
             (forceInt (icdiv (imul sIv.hi invkHi) SC_INT) fun sInvkHi =>
              forceInt (isub vIv.lo sInvkHi) fun vmLo =>
              forceIv (fastIvSub (fastIvAdd ctx.rIv dVIv) vIv) fun denomC1s =>
              forceIv (fastIvSub (fastIvDivPos (fastIvAdd (Iv.pt SC_INT) (fastIvDivPos dVIv ctx.rIv)) vIv)
                ctx.invRIv) fun gamIv =>
              bcond (intBle denomC1s.lo ZERO_INT || (intBle vmLo ZERO_INT || intBle gamIv.lo ZERO_INT)) .failed
                (forceIv (fastIvDivPos sIv vIv) fun rBigIv =>
                 forceIv (fastIvDivPos denomC1s ctx.rIv) fun m1ExactIv =>
                 forceInt (fmax ZERO_INT (fmax m1ExactIv.lo (isub (ifdiv (imul ctx.rIv.lo vIv.lo) SC_INT) bstHi))) fun m1Lo =>
                 forceInt (fmin m1ExactIv.hi (iadd (icdiv (imul ctx.rIv.hi vIv.hi) SC_INT) bstHi)) fun m1Hi =>
                 forceInt (fmin (icdiv tIv.hi TWO_INT) dVIv.hi) fun dV1Hi =>
                 forceInt (ifdiv (imul m1Lo m1Lo) SC_INT) fun m2Lo0 =>
                 forceInt (fmax ZERO_INT (isub sIv.hi vIv.lo)) fun svHi =>
                 forceInt (iadd (icdiv (imul ctx.rIv.hi (isub SC_INT m2Lo0)) TWO_SC_INT) dV1Hi) fun v1Hi1 =>
                 forceInt (fastGetB2Hi ctx sIv dVeffIv emDvIv svHi invkHi v1Hi1) fun b2Hi1 =>
                 forceInt (fmax m2Lo0 (isub (ifdiv (imul ctx.bm2Iv.lo (isub SC_INT invkHi)) SC_INT)
                   (icdiv (imul ctx.cm2Iv.hi b2Hi1) SC_INT))) fun m2Lo1 =>
                 forceInt (iadd (icdiv (imul ctx.rIv.hi (isub SC_INT m2Lo1)) TWO_SC_INT) dV1Hi) fun v1Hi2 =>
                 forceInt (fastGetB2Hi ctx sIv dVeffIv emDvIv svHi invkHi v1Hi2) fun b2Hi2 =>
                 forceInt (fmin m1Hi (iadd ctx.bm2Iv.hi
                   (icdiv (imul ctx.cm2Iv.hi (iadd (icdiv (imul ctx.rIv.hi dV1Hi) SC_INT) b2Hi2)) SC_INT))) fun m2Hi =>
                 forceInt (icdiv (imul FIVE_INT vIv.hi) THREE_INT) fun vEffHi =>
                 forceInt (fastIsqrtHi (imul (icdiv (imul (imul TWO_INT vEffHi)
                   (iadd (icdiv (imul ctx.xiIv.hi vEffHi) SC_INT) dVeffIv.hi)) SC_INT) SC_INT)) fun bWHi =>
                 forceInt (icdiv (imul ctx.coefSBHi
                   (iadd dVeffIv.hi (icdiv (imul ctx.rIv.hi bWHi) SC_INT))) vIv.lo) fun termEHi =>
                 forceInt (fmax ctx.cIv.lo (isub SC_INT (iadd ctx.termXHi termEHi))) fun hRootLo =>
                 bcond (intBlt SC_INT hRootLo) .pruned
                   (forceInt (fastIvDivPos ctx.rIv gamIv).hi fun rgRatioHi =>
                    forceInt (icdiv (imul (icdiv (imul (iadd rsIv.hi sqrtPIv.hi) invkHi) SC_INT) SC_INT) vIv.lo) fun lHi =>
                    let rsInvkIv : Iv := ⟨ZERO_INT, icdiv (imul rsIv.hi invkHi) SC_INT⟩
                    forceInt (ifdiv (imul (fastIvSq (fastIvAdd tauIv rsInvkIv)).lo SC_INT) vIv.hi) fun pythSubLo =>
                    forceInt (fmax ZERO_INT (isub remNHi pythSubLo)) fun remNumHi =>
                    forceInt (icdiv (imul remNumHi SC_INT) vIv.lo) fun remVarHi =>
                    forceInt (icdiv (imul (fastIsqrtHi (imul remVarHi SC_INT)) SC_INT) gamIv.lo) fun k1sHi =>
                    forceInt (fastIvMul ctx.rIv vIv).lo fun rvLo =>
                    forceInt (icdiv (imul (icdiv (imul ctx.qIv.hi bstHi) SC_INT) SC_INT) rvLo) fun b1uBaseHi =>
                    forceInt (icdiv (imul sInvkHi SC_INT) vIv.lo) fun epsVmHi =>
                    forceInt (icdiv (imul epsVmHi ctx.qIv.hi) SC_INT) fun b1sBaseHi =>
                    forceInt (iadd ctx.qIv.hi (icdiv (imul (icdiv (imul ctx.omqIv.hi rBigIv.hi) SC_INT) invkHi) SC_INT)) fun rhsYHi =>
                    forceIv (fastIvMul ctx.r2Iv (fastIvDivPos sIv denomC1s)) fun r2SD =>
                    forceIv (fastIvMul ctx.r2Iv (fastIvDivPos vIv denomC1s)) fun r2VD =>
                    forceIv (fastIvMul ctx.omr2Iv sIv) fun omr2S =>
                    forceInt (fastIvSq vIv).lo fun vSqLo =>
                    .ok {
                      sIv := sIv, rsIv := rsIv, pIv := pIv, sqrtPIv := sqrtPIv, omr2S := omr2S,
                      rBigIv := rBigIv, hRootLo := hRootLo, rhsYHi := rhsYHi, m2Hi := m2Hi,
                      vSqLo := vSqLo, rgRatioHi := rgRatioHi, epsVmHi := epsVmHi, rvLo := rvLo,
                      lHi := lHi, k1sHi := k1sHi, b1uBaseHi := b1uBaseHi, b1sBaseHi := b1sBaseHi,
                      r2SD := r2SD, r2VD := r2VD }))))))

set_option maxHeartbeats 400000 in
@[simp] theorem fastEvalOuter_eq (ctx : EvalCtx) (uIv wIv rhoIv vRawIv : Iv) :
    fastEvalOuter ctx uIv wIv rhoIv vRawIv = evalOuter ctx uIv wIv rhoIv vRawIv := by
  have h2sc : TWO_SC_INT = 2 * SC := by decide
  unfold fastEvalOuter evalOuter ZERO_INT TWO_INT THREE_INT FOUR_INT FIVE_INT SC_INT
  rw [h2sc]
  simp only [bcond_eq_ite, forceIv_eq, forceInt_eq, fastIvMul_eq, fastIvAdd_eq, fastIvSub_eq,
    fastIvSq_eq, fastIvDivPos_eq, fastIvClampNN_eq, fastIvSqrtNN_eq, fastIsqrtHi_eq,
    fastRefineVRoot_eq, fastGetBstarHi_eq, fastGetB2Hi_eq, fmin_eq, fmax_eq,
    iadd_eq, isub_eq, imul_eq, ineg_eq, ifdiv_eq, icdiv_eq,
    intBlt_ite, intBle_ite, gt_iff_lt]
  rw [bool_or_ite _ _ _ _ (intBlt_eq_true_iff _ _) (intBlt_eq_true_iff _ _)]
  rw [bool_or3_ite _ _ _ _ _ _ (intBle_eq_true_iff _ _) (intBle_eq_true_iff _ _)
    (intBle_eq_true_iff _ _)]
  rfl

/-! ### Tree-Level Inner Caches (`ZUCache`, `HCache`, `YCache`, `WCache`) -/

structure ZUCache where
  sig2Hi : Int
  mu0Re : Iv
  mu0Im : Iv
  dMuRe : Iv
  dMuIm : Iv

def mkZUCache (ctx : EvalCtx) (odata : OData) (zetaIv uReIv : Iv) : ZUCache :=
  forceIv (fastIvSq zetaIv) fun zetaSqIv =>
  forceInt (fastIvMul (fastIvSub (Iv.pt SC_INT) zetaSqIv) odata.pIv).hi fun sig2Hi =>
  forceIv (fastIvMul zetaIv odata.sqrtPIv) fun zetaSqrtPIv =>
  forceIv (fastIvAdd odata.omr2S (fastIvMul uReIv (fastIvMul ctx.rIv zetaSqrtPIv))) fun reDIv =>
  forceIv (fastIvMul ctx.omr2Iv
    (fastIvSq (fastIvSub odata.rsIv (fastIvMul uReIv zetaSqrtPIv)))) fun termA =>
  forceIv (fastIvClampNN (fastIvSub (Iv.pt SC_INT) (fastIvSq uReIv))) fun omUReSq =>
  forceIv (fastIvMul omUReSq (fastIvMul zetaSqIv odata.pIv)) fun termB =>
  forceIv (fastIvSqrtNN (fastIvAdd termA termB)) fun imDIv =>
  forceIv (fastIvDivPos reDIv ctx.rIv) fun muReIv =>
  forceIv (fastIvDivPos imDIv ctx.rIv) fun muImIv =>
  forceIv (Iv.pt (ifdiv (iadd muReIv.lo muReIv.hi) TWO_INT)) fun mu0Re =>
  forceIv (Iv.pt (ifdiv (iadd muImIv.lo muImIv.hi) TWO_INT)) fun mu0Im =>
  forceIv (fastIvSub muReIv mu0Re) fun dMuRe =>
  forceIv (fastIvSub muImIv mu0Im) fun dMuIm =>
  ⟨sig2Hi, mu0Re, mu0Im, dMuRe, dMuIm⟩

structure HCache where
  status : Nat
  hIv : Iv
  hSqLo : Int
  rSqLo : Int
  yimMaxHi : Int
  rhIv : Iv
  b2Hi : Int
  k2Hi : Int

def mkHCache (odata : OData) (hRawIv : Iv) : HCache :=
  forceInt (fmax hRawIv.lo odata.hRootLo) fun hLo =>
  forceInt (fmin hRawIv.hi SC_INT) fun hHi =>
  bcond (intBlt hHi hLo)
    ⟨0, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT, ZERO_INT, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT⟩
    (let hIv : Iv := ⟨hLo, hHi⟩
     forceInt (fastIvSq hIv).lo fun hSqLo =>
     forceInt (fastIvSq odata.rBigIv).lo fun rSqLo =>
     forceInt (isub (iadd (imul FOUR_INT hSqLo) rSqLo) (icdiv (imul odata.rhsYHi odata.rhsYHi) SC_INT)) fun numReyLo =>
     bcond (intBle numReyLo ZERO_INT)
       ⟨1, hIv, hSqLo, rSqLo, ZERO_INT, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT⟩
       (forceInt (imul FOUR_INT (fastIvMul hIv odata.rBigIv).hi) fun denReyHi =>
        forceInt (ifdiv (imul numReyLo SC_INT) denReyHi) fun reyMinLo =>
        bcond (intBlt SC_INT reyMinLo)
          ⟨0, hIv, hSqLo, rSqLo, ZERO_INT, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT⟩
          (forceInt (fastIsqrtHi (imul (fmax ZERO_INT (isub SC_INT (ifdiv (imul reyMinLo reyMinLo) SC_INT))) SC_INT)) fun yimMaxHi =>
           forceIv (fastIvDivPos odata.rBigIv hIv) fun rhIv =>
           forceInt (icdiv (imul odata.lHi SC_INT) hIv.lo) fun b2Hi =>
           forceInt (icdiv (imul (fastIsqrtHi (imul (fmax ZERO_INT (isub SC_INT hSqLo)) SC_INT)) SC_INT) hIv.lo) fun k2Hi =>
           ⟨2, hIv, hSqLo, rSqLo, yimMaxHi, rhIv, b2Hi, k2Hi⟩)))

structure YCache where
  status : Nat
  hyRe : Iv
  hyIm : Iv
  m2RemHi : Int
  tLo : Int
  tHi : Int
  xLoLo : Int
  xLoHi : Int
  xHiLo : Int
  xHiHi : Int

def mkYCache (odata : OData) (hc : HCache) (yRawIv : Iv) : YCache :=
  bcond (Nat.beq hc.status 0)
    ⟨0, ⟨ZERO_INT, ZERO_INT⟩, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT⟩
    (bcond (Nat.beq hc.status 1)
      ⟨1, ⟨ZERO_INT, ZERO_INT⟩, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT⟩
      (forceInt (fmax yRawIv.lo (ineg hc.yimMaxHi)) fun yLo =>
       forceInt (fmin yRawIv.hi hc.yimMaxHi) fun yHi =>
       bcond (intBlt yHi yLo)
         ⟨0, ⟨ZERO_INT, ZERO_INT⟩, ⟨ZERO_INT, ZERO_INT⟩, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT⟩
         (let yImIv : Iv := ⟨yLo, yHi⟩
          forceIv (fastIvSqrtNN (fastIvClampNN (fastIvSub (Iv.pt SC_INT) (fastIvSq yImIv)))) fun yReIv =>
          forceIv (fastIvMul hc.hIv yReIv) fun hyRe =>
          forceIv (fastIvMul hc.hIv yImIv) fun hyIm =>
          forceIv (fastIvMul (fastIvMul odata.rBigIv hc.hIv) yReIv) fun rhYRe =>
          forceInt (fmax ZERO_INT (isub (iadd hc.rSqLo hc.hSqLo) (imul TWO_INT rhYRe.hi))) fun zSqLo =>
          forceInt (fmax ZERO_INT (isub odata.m2Hi (ifdiv (imul odata.vSqLo zSqLo) SC_INT))) fun m2RemHi =>
          forceInt (fmax NEG_SC_INT yImIv.lo) fun tLo =>
          forceInt (fmin SC_INT yImIv.hi) fun tHi =>
          forceInt (fmax ZERO_INT (isub SC2_INT (imul tLo tLo))) fun rLo =>
          forceInt (fmax ZERO_INT (isub SC2_INT (imul tHi tHi))) fun rHi =>
          forceInt (fastIsqrtLo rLo) fun xLoLo =>
          forceInt (fastIsqrtHi rLo) fun xLoHi =>
          forceInt (fastIsqrtLo rHi) fun xHiLo =>
          forceInt (fastIsqrtHi rHi) fun xHiHi =>
          ⟨2, hyRe, hyIm, m2RemHi, tLo, tHi, xLoLo, xLoHi, xHiLo, xHiHi⟩)))

structure WCache where
  w2r : Int
  negW2i : Int
  twoW2rSC : Int
  n1Hi : Int
  n2Hi : Int
  n3Hi : Int
  wsSqSC2 : Int
  q1Re : Iv
  q1Im : Iv
  p1Re : Iv
  p1Im : Iv
  q2Re : Iv
  q2Im : Iv
  p2Re : Iv
  p2Im : Iv

def mkWCache (odata : OData) (w : Int × Int × Int × Int × Int × Int) : WCache :=
  let (w1r, w1i, w2r, w2i, w3r, w3i) := w
  forceInt (ineg w1i) fun nw1i =>
  forceInt (ineg w2i) fun nw2i =>
  forceInt (ineg w3i) fun nw3i =>
  forceInt (imul (imul TWO_INT w2r) SC_INT) fun twoW2rSC =>
  forceInt (fastIsqrtHi (iadd (imul w1r w1r) (imul w1i w1i))) fun n1Hi =>
  forceInt (fastIsqrtHi (iadd (imul w2r w2r) (imul w2i w2i))) fun n2Hi =>
  forceInt (fastIsqrtHi (iadd (imul w3r w3r) (imul w3i w3i))) fun n3Hi =>
  forceInt (iadd (iadd w1r w2r) w3r) fun wsr =>
  forceInt (iadd (iadd w1i w2i) w3i) fun wsi =>
  forceInt (imul (iadd (imul wsr wsr) (imul wsi wsi)) SC2_INT) fun wsSqSC2 =>
  forceIv (fastIvScaleInt odata.r2SD w1r) fun q1Re =>
  forceIv (fastIvScaleInt odata.r2SD nw1i) fun q1Im =>
  forceIv (fastIvAdd q1Re (fastIvScaleInt odata.rBigIv w3r)) fun p1Re =>
  forceIv (fastIvAdd q1Im (fastIvScaleInt odata.rBigIv nw3i)) fun p1Im =>
  forceIv (fastIvScaleInt odata.r2VD w1r) fun q2Re =>
  forceIv (fastIvScaleInt odata.r2VD nw1i) fun q2Im =>
  forceIv (fastIvAdd q2Re (Iv.pt (imul w3r SC_INT))) fun p2Re =>
  forceIv (fastIvAdd q2Im (Iv.pt (imul nw3i SC_INT))) fun p2Im =>
  ⟨w2r, nw2i, twoW2rSC, n1Hi, n2Hi, n3Hi, wsSqSC2, q1Re, q1Im, p1Re, p1Im, q2Re, q2Im, p2Re, p2Im⟩

def fastEvalInnerYEmptyCached (yc : YCache) : Bool :=
  Nat.beq yc.status 0

theorem fastEvalInnerYEmptyCached_eq (odata : OData) (hRawIv yRawIv : Iv) :
    fastEvalInnerYEmptyCached (mkYCache odata (mkHCache odata hRawIv) yRawIv) =
      evalInnerYEmpty odata hRawIv yRawIv := by
  have hsc : SC_INT = SC := rfl
  have hz : ZERO_INT = 0 := rfl
  have hf : FOUR_INT = 4 := rfl
  unfold mkHCache evalInnerYEmpty
  simp only [hsc, hz, hf, bcond_eq_ite, forceInt_eq, forceIv_eq, fastIvSq_eq, fastIvMul_eq,
    fastIvDivPos_eq, fastIsqrtHi_eq, iadd_eq, isub_eq, imul_eq, ifdiv_eq, icdiv_eq,
    fmax_eq, fmin_eq, intBlt_ite, intBle_ite, gt_iff_lt]
  by_cases hh1 : min hRawIv.hi SC < max hRawIv.lo odata.hRootLo
  · simp [hh1, mkYCache, fastEvalInnerYEmptyCached]
  · simp only [hh1, ↓reduceIte]
    by_cases hh2 : 4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
        odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC ≤ 0
    · simp [hh2, mkYCache, fastEvalInnerYEmptyCached]; rfl
    · simp only [hh2, ↓reduceIte]
      by_cases hh3 : SC < fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
          odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
          (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi)
      · simp [hh3, mkYCache, fastEvalInnerYEmptyCached]
      · simp only [hh3, ↓reduceIte, mkYCache, fastEvalInnerYEmptyCached, bcond_eq_ite,
          forceInt_eq, forceIv_eq, fmax_eq, fmin_eq, ineg_eq, intBlt_ite]
        have hb0 : Nat.beq 2 0 = false := rfl
        have hb1 : Nat.beq 2 1 = false := rfl
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hy : min yRawIv.hi
            (isqrtHi (max 0 (SC - fdiv (fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi) *
              fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi)) SC) * SC)) <
            max yRawIv.lo (-(isqrtHi (max 0 (SC - fdiv (fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi) *
              fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi)) SC) * SC)))
        · simp [hy]; try rfl
        · simp [hy]; try rfl

def fastEvalInnerCs3Cached (ctx : EvalCtx) (odata : OData)
    (zuc : ZUCache) (hc : HCache) (yc : YCache) (wc : WCache) : Bool :=
  bcond (Nat.beq yc.status 0) true
    (bcond (Nat.beq yc.status 1) false
      (forceInt (fastIsqrtHi (imul (icdiv (imul zuc.sig2Hi yc.m2RemHi) SC_INT) SC_INT)) fun t2uNumHi =>
       forceInt (icdiv (imul t2uNumHi SC_INT) odata.rvLo) fun t2uHi =>
       forceInt (iadd t2uHi odata.b1uBaseHi) fun b1uHi =>
       forceInt (iadd (icdiv (imul odata.rgRatioHi t2uHi) SC_INT) odata.b1sBaseHi) fun b1sHi =>
       forceIvPair (fastCmul yc.hyRe yc.hyIm wc.p2Re wc.p2Im) fun hyP2Re hyP2Im =>
       forceIv (fastIvSub wc.p1Re hyP2Re) fun diffPRe =>
       forceIv (fastIvSub wc.p1Im hyP2Im) fun diffPIm =>
       forceInt (fastCmulReLo zuc.dMuRe zuc.dMuIm diffPRe diffPIm) fun dmDiffPReLo =>
       forceInt (fastCmulPtReLo zuc.mu0Re.lo zuc.mu0Im.lo wc.p1Re wc.p1Im) fun m0P1ReLo =>
       forceInt (iadd (iadd wc.twoW2rSC m0P1ReLo) dmDiffPReLo) fun aReLo =>
       forceIv (fastIvMulPtR hc.hIv zuc.mu0Re.lo) fun hm0Re =>
       forceIv (fastIvMulPtR hc.hIv zuc.mu0Im.lo) fun hm0Im =>
       forceIvPair (fastCmul hm0Re hm0Im wc.p2Re wc.p2Im) fun hm0P2Re hm0P2Im =>
       forceIv (fastIvAdd hm0P2Re (fastIvScaleInt hc.rhIv wc.w2r)) fun byRe =>
       forceIv (fastIvAdd hm0P2Im (fastIvScaleInt hc.rhIv wc.negW2i)) fun byIm =>
       forceIvPair (fastCmul yc.hyRe yc.hyIm wc.q2Re wc.q2Im) fun hyQ2Re hyQ2Im =>
       forceIv (fastIvSub wc.q1Re hyQ2Re) fun diffQRe =>
       forceIv (fastIvSub wc.q1Im hyQ2Im) fun diffQIm =>
       forceInt (fastCmulReHi zuc.dMuRe zuc.dMuIm diffQRe diffQIm) fun dmDiffQReHi =>
       forceInt (fastCmulPtReHi zuc.mu0Re.lo zuc.mu0Im.lo wc.q1Re wc.q1Im) fun m0Q1ReHi =>
       forceIvPair (fastCmul hm0Re hm0Im wc.q2Re wc.q2Im) fun hm0Q2Re hm0Q2Im =>
       forceInt (iadd (iadd m0Q1ReHi dmDiffQReHi)
         (fastArcDotHiPre (fastIvNeg hm0Q2Re) (fastIvNeg hm0Q2Im)
           yc.tLo yc.tHi yc.xLoLo yc.xLoHi yc.xHiLo yc.xHiHi)) fun c1sDotHi =>
       forceInt (icdiv (imul odata.epsVmHi (fmax ZERO_INT c1sDotHi)) SC_INT) fun shiftLossHi =>
       forceInt (isub (isub aReLo
         (fastArcDotHiPre byRe byIm yc.tLo yc.tHi yc.xLoLo yc.xLoHi yc.xHiLo yc.xHiHi)) shiftLossHi)
         fun lhsLo =>
       bcond (intBle lhsLo ZERO_INT) false
         (forceInt (iadd (imul wc.n1Hi odata.k1sHi) (imul wc.n2Hi hc.k2Hi)) fun kwHi =>
          forceInt (fastIsqrtHi (iadd wc.wsSqSC2 (imul kwHi kwHi))) fun radHi =>
          forceInt (iadd (iadd (iadd (imul wc.n1Hi b1sHi) (imul wc.n2Hi hc.b2Hi)) (imul wc.n3Hi b1uHi))
            (icdiv (imul ctx.qIv.hi radHi) SC_INT)) fun rhsHi =>
          intBlt rhsHi lhsLo)))

set_option maxHeartbeats 1200000 in
theorem fastEvalInnerCs3Cached_eq (ctx : EvalCtx) (odata : OData)
    (zetaIv uReIv hRawIv yRawIv : Iv) (w : Int × Int × Int × Int × Int × Int) :
    fastEvalInnerCs3Cached ctx odata
      (mkZUCache ctx odata zetaIv uReIv)
      (mkHCache odata hRawIv)
      (mkYCache odata (mkHCache odata hRawIv) yRawIv)
      (mkWCache odata w) =
    evalInnerCs3 ctx odata zetaIv uReIv hRawIv yRawIv
      w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 := by
  rcases w with ⟨w1r, w1i, w2r, w2i, w3r, w3i⟩
  have hsc2 : SC2_INT = SC * SC := by decide
  have hnsc : NEG_SC_INT = -SC := by decide
  have hsc : SC_INT = SC := rfl
  have hz : ZERO_INT = 0 := rfl
  have ht : TWO_INT = 2 := rfl
  have hf : FOUR_INT = 4 := rfl
  unfold mkHCache evalInnerCs3
  simp only [hsc, hz, hf, bcond_eq_ite, forceInt_eq, forceIv_eq,
    fastIvSq_eq, fastIvMul_eq, fastIvDivPos_eq, fastIsqrtHi_eq,
    iadd_eq, isub_eq, imul_eq, ifdiv_eq, icdiv_eq,
    fmax_eq, fmin_eq, intBlt_ite, intBle_ite, gt_iff_lt]
  by_cases hh1 : min hRawIv.hi SC < max hRawIv.lo odata.hRootLo
  · simp [hh1, mkYCache, fastEvalInnerCs3Cached]
  · simp only [hh1, ↓reduceIte]
    by_cases hh2 : 4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
        odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC ≤ 0
    · simp [hh2, mkYCache, fastEvalInnerCs3Cached]; try rfl
    · simp only [hh2, ↓reduceIte]
      by_cases hh3 : SC < fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
          odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
          (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi)
      · simp [hh3, mkYCache, fastEvalInnerCs3Cached]; try rfl
      · simp only [hh3, ↓reduceIte]
        unfold mkYCache
        have hb0 : Nat.beq 2 0 = false := rfl
        have hb1 : Nat.beq 2 1 = false := rfl
        simp only [bcond_eq_ite, hb0, hb1, Bool.false_eq_true, ↓reduceIte,
          hsc, hz, ht, hsc2, hnsc, forceInt_eq, forceIv_eq,
          fastIvSq_eq, fastIvMul_eq, fastIvSub_eq, fastIvClampNN_eq, fastIvSqrtNN_eq,
          fastIsqrtLo_eq, fastIsqrtHi_eq, fmax_eq, fmin_eq,
          iadd_eq, isub_eq, imul_eq, ineg_eq, ifdiv_eq, intBlt_ite]
        by_cases hy : min yRawIv.hi
            (isqrtHi (max 0 (SC - fdiv (fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi) *
              fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi)) SC) * SC)) <
            max yRawIv.lo (-(isqrtHi (max 0 (SC - fdiv (fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi) *
              fdiv ((4 * ({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).sq.lo +
              odata.rBigIv.sq.lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
              (4 * (({ lo := max hRawIv.lo odata.hRootLo, hi := min hRawIv.hi SC } : Iv).mul odata.rBigIv).hi)) SC) * SC)))
        · simp [hy, fastEvalInnerCs3Cached]; try rfl
        · simp only [hy, ↓reduceIte]
          unfold fastEvalInnerCs3Cached mkZUCache mkWCache
          simp only [bcond_eq_ite, hb0, hb1, Bool.false_eq_true, ↓reduceIte,
            hsc, hz, ht, hsc2, forceInt_eq, forceIv_eq, forceIvPair_eq,
            fastIvSq_eq, fastIvMul_eq, fastIvMulPtR_eq, fastIvAdd_eq, fastIvSub_eq, fastIvNeg_eq,
            fastIvDivPos_eq, fastIvClampNN_eq, fastIvSqrtNN_eq, fastIvScaleInt_eq,
            fastCmul_eq, fastCmulReLo_eq, fastCmulReHi_eq, fastCmulPtReLo_eq, fastCmulPtReHi_eq,
            fastIsqrtHi_eq, iv_pt_lo,
            iadd_eq, isub_eq, imul_eq, ineg_eq, ifdiv_eq, icdiv_eq,
            fmax_eq, intBle_ite]
          rw [fastArcDotHiPre_eq, fastArcDotHiPre_eq, intBgt_eq_decide]

/-! ### Typeclass-Free ByteStream and Tree-Cached Verifier -/

def fastReadByte (bs : ByteStream) : Option (Nat × ByteStream) :=
  match bs.rem with
  | k + 1 =>
      forceNat (Nat.mod bs.cur 256) fun b =>
      forceNat (Nat.div bs.cur 256) fun nextCur =>
      some (b, ⟨bs.words, nextCur, k⟩)
  | 0 =>
      match bs.words with
      | [] => none
      | w :: ws =>
          forceNat (Nat.mod w 256) fun b =>
          forceNat (Nat.div w 256) fun nextCur =>
          some (b, ⟨ws, nextCur, 31⟩)

@[simp] theorem fastReadByte_eq (bs : ByteStream) : fastReadByte bs = bs.readByte := by
  rcases bs with ⟨ws, cur, _ | k⟩
  · cases ws with
    | nil => rfl
    | cons w ws => simp [fastReadByte, ByteStream.readByte]; exact ⟨rfl, rfl⟩
  · simp [fastReadByte, ByteStream.readByte]; exact ⟨rfl, rfl⟩

def fastReadSigned8 (bs : ByteStream) : Option (Int × ByteStream) :=
  match fastReadByte bs with
  | none => none
  | some (b0, bs1) =>
      forceInt (isub (Int.ofNat b0) (Int.ofNat 128)) fun v =>
      some (v, bs1)

@[simp] theorem fastReadSigned8_eq (bs : ByteStream) : fastReadSigned8 bs = bs.readSigned8 := by
  unfold fastReadSigned8 ByteStream.readSigned8
  rw [fastReadByte_eq]
  cases bs.readByte <;> simp

def fastReadWitness6 (bs : ByteStream) :
    Option ((Int × Int × Int × Int × Int × Int) × ByteStream) :=
  match fastReadSigned8 bs with
  | none => none
  | some (w1r, bs) =>
    match fastReadSigned8 bs with
    | none => none
    | some (w1i, bs) =>
      match fastReadSigned8 bs with
      | none => none
      | some (w2r, bs) =>
        match fastReadSigned8 bs with
        | none => none
        | some (w2i, bs) =>
          match fastReadSigned8 bs with
          | none => none
          | some (w3r, bs) =>
            match fastReadSigned8 bs with
            | none => none
            | some (w3i, bs) =>
              some ((w1r, w1i, w2r, w2i, w3r, w3i), bs)

@[simp] theorem fastReadWitness6_eq (bs : ByteStream) :
    fastReadWitness6 bs = bs.readWitness6 := by
  unfold fastReadWitness6 ByteStream.readWitness6
  simp only [fastReadSigned8_eq]; rfl

def fastSplitMid {α : Type} (a : Iv) (fk : Iv → Iv → α) : α :=
  forceInt (ifdiv (iadd a.lo a.hi) TWO_INT) fun m =>
  fk ⟨a.lo, m⟩ ⟨m, a.hi⟩

@[simp] theorem fastSplitMid_eq {α : Type} (a : Iv) (fk : Iv → Iv → α) :
    fastSplitMid a fk = fk a.splitMid.1 a.splitMid.2 := by
  simp [fastSplitMid, Iv.splitMid, TWO_INT]

def forceZUCache {α : Type} (c : ZUCache) (fk : ZUCache → α) : α :=
  forceInt c.sig2Hi fun sig2Hi =>
  forceIv c.mu0Re fun mu0Re =>
  forceIv c.mu0Im fun mu0Im =>
  forceIv c.dMuRe fun dMuRe =>
  forceIv c.dMuIm fun dMuIm =>
  fk ⟨sig2Hi, mu0Re, mu0Im, dMuRe, dMuIm⟩

@[simp] theorem forceZUCache_eq {α : Type} (c : ZUCache) (fk : ZUCache → α) :
    forceZUCache c fk = fk c := by
  rcases c with ⟨_, _, _, _, _⟩; simp [forceZUCache]

def forceHCache {α : Type} (c : HCache) (fk : HCache → α) : α :=
  forceNat c.status fun status =>
  forceIv c.hIv fun hIv =>
  forceInt c.hSqLo fun hSqLo =>
  forceInt c.rSqLo fun rSqLo =>
  forceInt c.yimMaxHi fun yimMaxHi =>
  forceIv c.rhIv fun rhIv =>
  forceInt c.b2Hi fun b2Hi =>
  forceInt c.k2Hi fun k2Hi =>
  fk ⟨status, hIv, hSqLo, rSqLo, yimMaxHi, rhIv, b2Hi, k2Hi⟩

@[simp] theorem forceHCache_eq {α : Type} (c : HCache) (fk : HCache → α) :
    forceHCache c fk = fk c := by
  rcases c with ⟨_, _, _, _, _, _, _, _⟩; simp [forceHCache]

def forceYCache {α : Type} (c : YCache) (fk : YCache → α) : α :=
  forceNat c.status fun status =>
  forceIv c.hyRe fun hyRe =>
  forceIv c.hyIm fun hyIm =>
  forceInt c.m2RemHi fun m2RemHi =>
  forceInt c.tLo fun tLo =>
  forceInt c.tHi fun tHi =>
  forceInt c.xLoLo fun xLoLo =>
  forceInt c.xLoHi fun xLoHi =>
  forceInt c.xHiLo fun xHiLo =>
  forceInt c.xHiHi fun xHiHi =>
  fk ⟨status, hyRe, hyIm, m2RemHi, tLo, tHi, xLoLo, xLoHi, xHiLo, xHiHi⟩

@[simp] theorem forceYCache_eq {α : Type} (c : YCache) (fk : YCache → α) :
    forceYCache c fk = fk c := by
  rcases c with ⟨_, _, _, _, _, _, _, _, _, _⟩; simp [forceYCache]

def forceWCache {α : Type} (c : WCache) (fk : WCache → α) : α :=
  forceInt c.w2r fun w2r =>
  forceInt c.negW2i fun negW2i =>
  forceInt c.twoW2rSC fun twoW2rSC =>
  forceInt c.n1Hi fun n1Hi =>
  forceInt c.n2Hi fun n2Hi =>
  forceInt c.n3Hi fun n3Hi =>
  forceInt c.wsSqSC2 fun wsSqSC2 =>
  forceIv c.q1Re fun q1Re =>
  forceIv c.q1Im fun q1Im =>
  forceIv c.p1Re fun p1Re =>
  forceIv c.p1Im fun p1Im =>
  forceIv c.q2Re fun q2Re =>
  forceIv c.q2Im fun q2Im =>
  forceIv c.p2Re fun p2Re =>
  forceIv c.p2Im fun p2Im =>
  fk ⟨w2r, negW2i, twoW2rSC, n1Hi, n2Hi, n3Hi, wsSqSC2, q1Re, q1Im, p1Re, p1Im, q2Re, q2Im, p2Re, p2Im⟩

@[simp] theorem forceWCache_eq {α : Type} (c : WCache) (fk : WCache → α) :
    forceWCache c fk = fk c := by
  rcases c with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; simp [forceWCache]

def withZUCache {α : Type} (ctx : EvalCtx) (odata : OData) (zIv uIv : Iv)
    (ozuc : Option ZUCache) (fk : ZUCache → α) : α :=
  match ozuc with
  | some zuc => fk zuc
  | none => forceZUCache (mkZUCache ctx odata zIv uIv) fk

def withHCache {α : Type} (odata : OData) (hIv : Iv)
    (ohc : Option HCache) (fk : HCache → α) : α :=
  match ohc with
  | some hc => fk hc
  | none => forceHCache (mkHCache odata hIv) fk

def withYCache {α : Type} (odata : OData) (hc : HCache) (yIv : Iv)
    (oyc : Option YCache) (fk : YCache → α) : α :=
  match oyc with
  | some yc => fk yc
  | none => forceYCache (mkYCache odata hc yIv) fk

def ZUOptValid (ctx : EvalCtx) (odata : OData) (zIv uIv : Iv) : Option ZUCache → Prop
  | none => True
  | some zuc => zuc = mkZUCache ctx odata zIv uIv

def HOptValid (odata : OData) (hIv : Iv) : Option HCache → Prop
  | none => True
  | some hc => hc = mkHCache odata hIv

def YOptValid (odata : OData) (hIv yIv : Iv) : Option YCache → Prop
  | none => True
  | some yc => yc = mkYCache odata (mkHCache odata hIv) yIv

theorem withZUCache_eq {α : Type} {ctx : EvalCtx} {odata : OData} {zIv uIv : Iv}
    {ozuc : Option ZUCache} (h : ZUOptValid ctx odata zIv uIv ozuc) (fk : ZUCache → α) :
    withZUCache ctx odata zIv uIv ozuc fk = fk (mkZUCache ctx odata zIv uIv) := by
  cases ozuc with
  | none => simp [withZUCache]
  | some zuc => dsimp [ZUOptValid] at h; subst h; rfl

theorem withHCache_eq {α : Type} {odata : OData} {hIv : Iv}
    {ohc : Option HCache} (h : HOptValid odata hIv ohc) (fk : HCache → α) :
    withHCache odata hIv ohc fk = fk (mkHCache odata hIv) := by
  cases ohc with
  | none => simp [withHCache]
  | some hc => dsimp [HOptValid] at h; subst h; rfl

theorem withYCache_eq {α : Type} {odata : OData} {hIv yIv : Iv}
    {oyc : Option YCache} (h : YOptValid odata hIv yIv oyc) (fk : YCache → α) :
    withYCache odata (mkHCache odata hIv) yIv oyc fk =
      fk (mkYCache odata (mkHCache odata hIv) yIv) := by
  cases oyc with
  | none => simp [withYCache]
  | some yc => dsimp [YOptValid] at h; subst h; rfl

def fastCheckInnerFuelCached (ctx : EvalCtx) (odata : OData) :
    Nat → WCache → Iv → Iv → Iv → Iv →
      Option ZUCache → Option HCache → Option YCache → ByteStream → Option ByteStream
  | 0, _, _, _, _, _, _, _, _, _ => none
  | fuel + 1, wc, zIv, uIv, hIv, yIv, ozuc, ohc, oyc, bs =>
      match fastReadByte bs with
      | none => none
      | some (tag, bs1) =>
          bcond (Nat.beq tag 0)
            (withHCache odata hIv ohc fun hc =>
             withYCache odata hc yIv oyc fun yc =>
             bcond (fastEvalInnerYEmptyCached yc) (some bs1) none)
          (bcond (Nat.beq tag 1)
            (fastSplitMid zIv fun zL zR =>
             match fastCheckInnerFuelCached ctx odata fuel wc zL uIv hIv yIv none ohc oyc bs1 with
             | none => none
             | some bs2 =>
                 fastCheckInnerFuelCached ctx odata fuel wc zR uIv hIv yIv none ohc oyc bs2)
          (bcond (Nat.beq tag 2)
            (fastSplitMid uIv fun uL uR =>
             match fastCheckInnerFuelCached ctx odata fuel wc zIv uL hIv yIv none ohc oyc bs1 with
             | none => none
             | some bs2 =>
                 fastCheckInnerFuelCached ctx odata fuel wc zIv uR hIv yIv none ohc oyc bs2)
          (bcond (Nat.beq tag 3)
            (fastSplitMid hIv fun hL hR =>
             match fastCheckInnerFuelCached ctx odata fuel wc zIv uIv hL yIv ozuc none none bs1 with
             | none => none
             | some bs2 =>
                 fastCheckInnerFuelCached ctx odata fuel wc zIv uIv hR yIv ozuc none none bs2)
          (bcond (Nat.beq tag 4)
            (fastSplitMid yIv fun yL yR =>
             match fastCheckInnerFuelCached ctx odata fuel wc zIv uIv hIv yL ozuc ohc none bs1 with
             | none => none
             | some bs2 =>
                 fastCheckInnerFuelCached ctx odata fuel wc zIv uIv hIv yR ozuc ohc none bs2)
          (bcond (Nat.beq tag 5)
            (match fastReadWitness6 bs1 with
             | none => none
             | some (wNew, bs2) =>
                 withZUCache ctx odata zIv uIv ozuc fun zuc =>
                 withHCache odata hIv ohc fun hc =>
                 withYCache odata hc yIv oyc fun yc =>
                 forceWCache (mkWCache odata wNew) fun wcNew =>
                 bcond (fastEvalInnerCs3Cached ctx odata zuc hc yc wcNew) (some bs2) none)
          (bcond (Nat.beq tag 6)
            (match fastReadWitness6 bs1 with
             | none => none
             | some (newW, bs2) =>
                 withZUCache ctx odata zIv uIv ozuc fun zuc =>
                 withHCache odata hIv ohc fun hc =>
                 withYCache odata hc yIv oyc fun yc =>
                 forceWCache (mkWCache odata newW) fun wcNew =>
                 fastCheckInnerFuelCached ctx odata fuel wcNew zIv uIv hIv yIv
                   (some zuc) (some hc) (some yc) bs2)
          (bcond (Nat.beq tag 7)
            (withZUCache ctx odata zIv uIv ozuc fun zuc =>
             withHCache odata hIv ohc fun hc =>
             withYCache odata hc yIv oyc fun yc =>
             bcond (fastEvalInnerCs3Cached ctx odata zuc hc yc wc) (some bs1) none)
            none)))))))

theorem fastCheckInnerFuelCached_eq (ctx : EvalCtx) (odata : OData) :
    ∀ (fuel : Nat) (curW : Int × Int × Int × Int × Int × Int)
      (zIv uIv hIv yIv : Iv)
      (ozuc : Option ZUCache) (ohc : Option HCache) (oyc : Option YCache)
      (bs : ByteStream),
      ZUOptValid ctx odata zIv uIv ozuc →
      HOptValid odata hIv ohc →
      YOptValid odata hIv yIv oyc →
      fastCheckInnerFuelCached ctx odata fuel
        (mkWCache odata curW) zIv uIv hIv yIv ozuc ohc oyc bs =
      checkInnerFuel ctx odata curW fuel zIv uIv hIv yIv bs
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, curW, zIv, uIv, hIv, yIv, ozuc, ohc, oyc, bs, hzu, hh, hy => by
      unfold fastCheckInnerFuelCached checkInnerFuel
      rw [fastReadByte_eq]
      cases bs.readByte with
      | none => rfl
      | some p =>
          rcases p with ⟨tag, bs1⟩
          simp only [bcond_eq_ite, nat_beq_eq, fastSplitMid_eq, fastReadWitness6_eq,
            forceWCache_eq]
          by_cases h0 : tag == 0
          · simp only [h0, ↓reduceIte, withHCache_eq hh, withYCache_eq hy,
              fastEvalInnerYEmptyCached_eq]
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]
            by_cases h1 : tag == 1
            · simp only [h1, ↓reduceIte,
                fastCheckInnerFuelCached_eq ctx odata fuel curW _ _ _ _ none ohc oyc _ trivial hh hy]
              cases checkInnerFuel ctx odata curW fuel zIv.splitMid.1 uIv hIv yIv bs1 <;> rfl
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : tag == 2
              · simp only [h2, ↓reduceIte,
                  fastCheckInnerFuelCached_eq ctx odata fuel curW _ _ _ _ none ohc oyc _ trivial hh hy]
                cases checkInnerFuel ctx odata curW fuel zIv uIv.splitMid.1 hIv yIv bs1 <;> rfl
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : tag == 3
                · simp only [h3, ↓reduceIte,
                    fastCheckInnerFuelCached_eq ctx odata fuel curW _ _ _ _ ozuc none none _ hzu trivial trivial]
                  cases checkInnerFuel ctx odata curW fuel zIv uIv hIv.splitMid.1 yIv bs1 <;> rfl
                · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                  by_cases h4 : tag == 4
                  · simp only [h4, ↓reduceIte,
                      fastCheckInnerFuelCached_eq ctx odata fuel curW _ _ _ _ ozuc ohc none _ hzu hh trivial]
                    cases checkInnerFuel ctx odata curW fuel zIv uIv hIv yIv.splitMid.1 bs1 <;> rfl
                  · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                    by_cases h5 : tag == 5
                    · simp only [h5, ↓reduceIte]
                      cases bs1.readWitness6 with
                      | none => rfl
                      | some wp =>
                          rcases wp with ⟨⟨w1r, w1i, w2r, w2i, w3r, w3i⟩, bs2⟩
                          simp only [withZUCache_eq hzu, withHCache_eq hh, withYCache_eq hy,
                            fastEvalInnerCs3Cached_eq]
                    · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                      by_cases h6 : tag == 6
                      · simp only [h6, ↓reduceIte]
                        cases bs1.readWitness6 with
                        | none => rfl
                        | some wp =>
                            rcases wp with ⟨newW, bs2⟩
                            simp only [withZUCache_eq hzu, withHCache_eq hh, withYCache_eq hy]
                            exact fastCheckInnerFuelCached_eq ctx odata fuel newW zIv uIv hIv yIv
                              (some _) (some _) (some _) bs2 rfl rfl rfl
                      · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                        by_cases h7 : tag == 7
                        · rcases curW with ⟨w1r, w1i, w2r, w2i, w3r, w3i⟩
                          simp only [h7, ↓reduceIte, withZUCache_eq hzu, withHCache_eq hh,
                            withYCache_eq hy, fastEvalInnerCs3Cached_eq]
                        · simp [h7]

def fastCheckOuterFuel (ctx : EvalCtx) (ifuel : Nat) :
    Nat → Iv → Iv → Iv → Iv → ByteStream → Option ByteStream
  | 0, _, _, _, _, _ => none
  | ofuel + 1, uIv, wIv, rhoIv, vF, bs =>
      match fastReadByte bs with
      | none => none
      | some (tag, bs1) =>
          bcond (Nat.beq tag 0)
            (match fastEvalOuter ctx uIv wIv rhoIv vF with
             | .pruned => some bs1
             | _ => none)
          (bcond (Nat.beq tag 1)
            (fastSplitMid uIv fun uL uR =>
             match fastCheckOuterFuel ctx ifuel ofuel uL wIv rhoIv vF bs1 with
             | none => none
             | some bs2 => fastCheckOuterFuel ctx ifuel ofuel uR wIv rhoIv vF bs2)
          (bcond (Nat.beq tag 2)
            (fastSplitMid wIv fun wL wR =>
             match fastCheckOuterFuel ctx ifuel ofuel uIv wL rhoIv vF bs1 with
             | none => none
             | some bs2 => fastCheckOuterFuel ctx ifuel ofuel uIv wR rhoIv vF bs2)
          (bcond (Nat.beq tag 3)
            (fastSplitMid rhoIv fun rL rR =>
             match fastCheckOuterFuel ctx ifuel ofuel uIv wIv rL vF bs1 with
             | none => none
             | some bs2 => fastCheckOuterFuel ctx ifuel ofuel uIv wIv rR vF bs2)
          (bcond (Nat.beq tag 4)
            (fastSplitMid vF fun vL vR =>
             match fastCheckOuterFuel ctx ifuel ofuel uIv wIv rhoIv vL bs1 with
             | none => none
             | some bs2 => fastCheckOuterFuel ctx ifuel ofuel uIv wIv rhoIv vR bs2)
          (bcond (Nat.beq tag 5)
            (match fastEvalOuter ctx uIv wIv rhoIv vF with
             | .ok odataRaw =>
                 forceOData odataRaw fun odata =>
                 let unitIv : Iv := ⟨ZERO_INT, SC_INT⟩
                 let symIv : Iv := ⟨NEG_SC_INT, SC_INT⟩
                 let hInitIv : Iv := ⟨odata.hRootLo, SC_INT⟩
                 forceInt (fastIvSq hInitIv).lo fun hSq0 =>
                 forceInt (fastIvSq odata.rBigIv).lo fun rSq0 =>
                 forceInt (isub (iadd (imul FOUR_INT hSq0) rSq0) (icdiv (imul odata.rhsYHi odata.rhsYHi) SC_INT)) fun numRey0 =>
                 forceInt (
                   bcond (intBle numRey0 ZERO_INT) SC_INT
                     (forceInt (imul FOUR_INT (fastIvMul hInitIv odata.rBigIv).hi) fun den0 =>
                      forceInt (ifdiv (imul numRey0 SC_INT) den0) fun rey0 =>
                      bcond (intBlt SC_INT rey0) ZERO_INT
                        (fmin SC_INT (fastIsqrtHi (imul (fmax ZERO_INT (isub SC_INT (ifdiv (imul rey0 rey0) SC_INT))) SC_INT)))))
                   fun yInitHi =>
                 let yInitIv : Iv := ⟨ineg yInitHi, yInitHi⟩
                 let zeroW := (ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT, ZERO_INT)
                 forceWCache (mkWCache odata zeroW) fun wc0 =>
                 fastCheckInnerFuelCached ctx odata ifuel
                   wc0 unitIv symIv hInitIv yInitIv
                   none none none bs1
             | _ => none)
            none)))))

theorem fastCheckOuterFuel_eq (ctx : EvalCtx) (ifuel : Nat) :
    ∀ (ofuel : Nat) (uIv wIv rhoIv vF : Iv) (bs : ByteStream),
      fastCheckOuterFuel ctx ifuel ofuel uIv wIv rhoIv vF bs =
        checkOuterFuel ctx ifuel ofuel uIv wIv rhoIv vF bs
  | 0, _, _, _, _, _ => rfl
  | ofuel + 1, uIv, wIv, rhoIv, vF, bs => by
      have hnsc : NEG_SC_INT = -SC := by decide
      unfold fastCheckOuterFuel checkOuterFuel ZERO_INT FOUR_INT SC_INT
      rw [hnsc, fastReadByte_eq]
      cases bs.readByte with
      | none => rfl
      | some p =>
          rcases p with ⟨tag, bs1⟩
          simp only [bcond_eq_ite, nat_beq_eq, fastEvalOuter_eq, fastSplitMid_eq,
            forceOData_eq, forceWCache_eq,
            forceInt_eq, fastIvSq_eq, fastIvMul_eq, fastIsqrtHi_eq,
            fmin_eq, fmax_eq, iadd_eq, isub_eq, imul_eq, ineg_eq, ifdiv_eq, icdiv_eq,
            intBle_ite, intBlt_ite, gt_iff_lt,
            fastCheckInnerFuelCached_eq _ _ _ _ _ _ _ _ none none none _ trivial trivial trivial,
            fastCheckOuterFuel_eq ctx ifuel ofuel]
          rfl

def fastCheckShard (ofuel ifuel : Nat) (uIv wIv rhoIv vF : Iv) (words : List Nat) : Bool :=
  forceCtx mkEvalCtx fun ctx =>
  forceIv uIv fun uIv =>
  forceIv wIv fun wIv =>
  forceIv rhoIv fun rhoIv =>
  forceIv vF fun vF =>
  match fastCheckOuterFuel ctx ifuel ofuel uIv wIv rhoIv vF (ByteStream.ofWords words) with
  | some _ => true
  | none => false

theorem fastCheckShard_eq (ofuel ifuel : Nat) (uIv wIv rhoIv vF : Iv) (words : List Nat) :
    fastCheckShard ofuel ifuel uIv wIv rhoIv vF words =
      checkShard ofuel ifuel uIv wIv rhoIv vF words := by
  unfold fastCheckShard checkShard
  simp only [forceCtx_eq, forceIv_eq, fastCheckOuterFuel_eq]
  rfl

theorem checkShard_of_fast {ofuel ifuel : Nat} {uIv wIv rhoIv vF : Iv} {words : List Nat}
    (h : fastCheckShard ofuel ifuel uIv wIv rhoIv vF words = true) :
    checkShard ofuel ifuel uIv wIv rhoIv vF words = true := by
  rwa [← fastCheckShard_eq]

end TruthMines.TuranPowerSum
