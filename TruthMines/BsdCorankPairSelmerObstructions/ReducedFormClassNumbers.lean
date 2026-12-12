import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Reduced Binary Quadratic Forms and Pure-Kernel Imaginary Quadratic Class Numbers

Certifies exact Gauss class numbers `h(D)` of negative fundamental discriminants `D < 0`
(`D(-m) = -m` for squarefree `m ≡ 3 (mod 4)` and `D(-m) = -4 m` for squarefree `m ≡ 1 or 2 (mod 4)`)
directly from the canonical `Finset` of reduced primitive positive-definite binary quadratic forms
`(a, b, c) ∈ ℤ × ℤ × ℤ`, with zero `native_decide` and zero unproved oracle assumptions:

1. `IsReducedPosDefForm D a b c` and `reducedPosDefFormsFinset D` (`mem_reducedPosDefFormsFinset_iff`).
2. Fail-closed modular arithmetic and prime-power root certification (`certifiedModRoots_sound`),
   combining an untrusted Tonelli–Shanks / Hensel / CRT witness generator with a short verified
   checker based on Euler's criterion, squarefree ramification, Euclid's lemma, and coprime
   residue injectivity.
3. Exact pure-kernel class-number evaluations for the explicit `4`-prime counterexample to
   Das–De–Mondal (`arXiv:2604.23482v1`, Theorem 1.2, p. 3):
   - `P* = 5 * 13 * 101 * 109 = 715585` (`D(-P*) = -2862340`):
     `imagQuadFormClassNumber 715585 = 480` (`480 ≡ 32 (mod 64)`),
   - `n* = P* * 131 = 93741635` (`D(-n*) = -93741635`):
     `imagQuadFormClassNumber 93741635 = 2336` (`2336 ≡ 32 (mod 64)`),
   as well as the auxiliary product `P₀ = 5 * 29 * 37 * 53 = 284345` (`D(-P₀) = -1137380`):
   `imagQuadFormClassNumber 284345 = 800` (`800 ≡ 32 (mod 64)`).
-/

set_option autoImplicit false

namespace TruthMines.BsdCorankPairSelmerObstructions

open Finset

/-! ## Section 1: Gauss Reduced Positive-Definite Binary Quadratic Forms -/

/-- Standard Gauss reduction and primitivity predicate for a positive-definite integral binary
quadratic form `a X² + b X Y + c Y²` of negative discriminant `D = b² - 4 a c < 0`:
`0 < a`, `-a < b ≤ a`, `a ≤ c`, `(a = c → 0 ≤ b)`, and `gcd(a, b, c) = 1`. -/
def IsReducedPosDefForm (D a b c : ℤ) : Prop :=
  0 < a ∧
  b ^ 2 - 4 * a * c = D ∧
  -a < b ∧ b ≤ a ∧
  a ≤ c ∧
  (a = c → 0 ≤ b) ∧
  Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1

/-- Slice of reduced primitive forms `(a, b, c)` of discriminant `D` at a fixed positive first
coefficient `a : ℕ`. -/
def reducedFormsForA (D : ℤ) (a : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let ai : ℤ := (a : ℤ)
  ((Finset.Ioc (-ai) ai).filter (fun b =>
    (4 * ai) ∣ (b ^ 2 - D) ∧
    ai ≤ (b ^ 2 - D) / (4 * ai) ∧
    (ai = (b ^ 2 - D) / (4 * ai) → 0 ≤ b) ∧
    Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - D) / (4 * ai)).natAbs) = 1)).image
    (fun b => (ai, b, (b ^ 2 - D) / (4 * ai)))

/-- The finite set of all reduced primitive positive-definite binary quadratic forms of negative
discriminant `D < 0` (`1 ≤ a ≤ ⌊√((-D) / 3)⌋`). -/
def reducedPosDefFormsFinset (D : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc 1 (Nat.sqrt ((-D).toNat / 3))).biUnion (reducedFormsForA D)

/-- Fundamental discriminant `D(-m)` of the imaginary quadratic field `ℚ(√(-m))` for positive
squarefree `m`: `-m` when `m ≡ 3 (mod 4)` (so `-m ≡ 1 (mod 4)`), and `-4 m` when
`m ≡ 1 or 2 (mod 4)` (matching Das–De–Mondal, `arXiv:2604.23482v1`, §3, p. 9 for odd squarefree `m`,
and returning `-4 m` for even squarefree `m ≡ 2 (mod 4)`). -/
def imagQuadDiscriminant (m : ℕ) : ℤ :=
  if m % 4 = 3 then -(m : ℤ) else -4 * (m : ℤ)

/-- Gauss form class number `h(D(-m))`: cardinality of reduced primitive positive-definite binary
quadratic forms of discriminant `imagQuadDiscriminant m`. Note: this count equals the ideal class
number `h(ℚ(√(-m)))` of the imaginary quadratic field `ℚ(√(-m))` when `m` is positive and
squarefree (`Squarefree m`, verified below for `715585`, `93741635`, and `284345`). -/
def imagQuadFormClassNumber (m : ℕ) : ℕ :=
  (reducedPosDefFormsFinset (imagQuadDiscriminant m)).card

theorem mem_reducedFormsForA_iff {D : ℤ} {a : ℕ} (ha : 1 ≤ a) {x y z : ℤ} :
    (x, y, z) ∈ reducedFormsForA D a ↔
      x = (a : ℤ) ∧ IsReducedPosDefForm D x y z := by
  dsimp [reducedFormsForA, IsReducedPosDefForm]
  have hai_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfour_ne : (4 * (a : ℤ)) ≠ 0 := by omega
  constructor
  · intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨b, hb, hpair⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hb
    rcases hb with ⟨⟨hb_lo, hb_hi⟩, hdvd, hle_c, heq_c, hgcd⟩
    injection hpair with hx hrest
    injection hrest with hy hz
    subst hx hy hz
    have hdisc : b ^ 2 - 4 * (a : ℤ) * ((b ^ 2 - D) / (4 * (a : ℤ))) = D := by
      have hmul := Int.ediv_mul_cancel hdvd
      linarith
    have ha_abs : (a : ℤ).natAbs = a := Int.natAbs_natCast a
    rw [ha_abs]
    exact ⟨rfl, hai_pos, hdisc, hb_lo, hb_hi, hle_c, heq_c, hgcd⟩
  · rintro ⟨rfl, _, hdisc, hb_lo, hb_hi, hle_c, heq_c, hgcd⟩
    rw [Finset.mem_image]
    have hb_sub : y ^ 2 - D = (4 * (a : ℤ)) * z := by linarith
    have hdvd : (4 * (a : ℤ)) ∣ (y ^ 2 - D) := ⟨z, hb_sub⟩
    have hquot : (y ^ 2 - D) / (4 * (a : ℤ)) = z := by
      rw [hb_sub]
      exact Int.mul_ediv_cancel_left z hfour_ne
    have ha_abs : (a : ℤ).natAbs = a := Int.natAbs_natCast a
    refine ⟨y, ?_, by rw [hquot]⟩
    rw [Finset.mem_filter, Finset.mem_Ioc, hquot]
    rw [ha_abs] at hgcd
    exact ⟨⟨hb_lo, hb_hi⟩, hdvd, hle_c, heq_c, hgcd⟩

/-- Exact equivalence between membership in `reducedPosDefFormsFinset D` and `IsReducedPosDefForm`
for every negative discriminant `D < 0`. -/
theorem mem_reducedPosDefFormsFinset_iff {D a b c : ℤ} (hD : D < 0) :
    (a, b, c) ∈ reducedPosDefFormsFinset D ↔ IsReducedPosDefForm D a b c := by
  dsimp [reducedPosDefFormsFinset]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rw [Finset.mem_Icc] at hk
    exact ((mem_reducedFormsForA_iff hk.1).mp hmem).2
  · intro hred
    rcases hred with ⟨ha_pos, hdisc, hb_lo, hb_hi, hac, heq_c, hgcd⟩
    have ha_eq : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
    have hk_lo : 1 ≤ a.toNat := by
      have : (1 : ℤ) ≤ a := by omega
      omega
    have hbsq : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hac_mul : a ^ 2 ≤ a * c := by nlinarith
    have hthree : 3 * a ^ 2 ≤ -D := by nlinarith
    have hthree_nat : 3 * (a.toNat * a.toNat) ≤ (-D).toNat := by
      have hD_pos : 0 ≤ -D := by omega
      have hD_eq : (((-D).toNat : ℕ) : ℤ) = -D := Int.toNat_of_nonneg hD_pos
      have hcast : ((3 * (a.toNat * a.toNat) : ℕ) : ℤ) ≤ (((-D).toNat : ℕ) : ℤ) := by
        push_cast
        rw [ha_eq, hD_eq]
        linarith
      exact_mod_cast hcast
    have hdiv : a.toNat * a.toNat ≤ (-D).toNat / 3 := by
      omega
    have hk_hi : a.toNat ≤ Nat.sqrt ((-D).toNat / 3) := Nat.le_sqrt.mpr hdiv
    refine ⟨a.toNat, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
    rw [mem_reducedFormsForA_iff hk_lo]
    exact ⟨ha_eq.symm, ha_pos, hdisc, hb_lo, hb_hi, hac, heq_c, hgcd⟩

theorem card_reducedPosDefFormsFinset_eq_sum (D : ℤ) :
    (reducedPosDefFormsFinset D).card =
      (Finset.Icc 1 (Nat.sqrt ((-D).toNat / 3))).sum (fun a => (reducedFormsForA D a).card) := by
  dsimp [reducedPosDefFormsFinset]
  refine Finset.card_biUnion ?_
  intro a₁ ha₁ a₂ ha₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases p with ⟨x, y, z⟩
  have hx₁ := ((mem_reducedFormsForA_iff ha₁.1).mp hp₁).1
  have hx₂ := ((mem_reducedFormsForA_iff ha₂.1).mp hp₂).1
  have : (a₁ : ℤ) = (a₂ : ℤ) := hx₁.symm.trans hx₂
  exact hne (Int.ofNat.inj this)

theorem card_reducedFormsForA_eq_filter (D : ℤ) (a : ℕ) :
    (reducedFormsForA D a).card =
      ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b =>
        (4 * (a : ℤ)) ∣ (b ^ 2 - D) ∧
        (a : ℤ) ≤ (b ^ 2 - D) / (4 * (a : ℤ)) ∧
        ((a : ℤ) = (b ^ 2 - D) / (4 * (a : ℤ)) → 0 ≤ b) ∧
        Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - D) / (4 * (a : ℤ))).natAbs) = 1)).card := by
  dsimp [reducedFormsForA]
  refine Finset.card_image_of_injective _ ?_
  intro b₁ b₂ h
  exact (Prod.mk.inj (Prod.mk.inj h).2).1

/-! ## Section 2: Fail-Closed Pure-Kernel Arithmetic Primitives -/

/-- Fail-closed Euclidean GCD using only C++ kernel primitives. -/
def gcdOpt (fuel a b : ℕ) : Option ℕ :=
  match Nat.beq b 0 with
  | true => some a
  | false =>
    match fuel with
    | 0 => none
    | f + 1 => gcdOpt f b ((a % b))

theorem gcdOpt_sound : ∀ (fuel a b g : ℕ), gcdOpt fuel a b = some g → Nat.gcd a b = g
  | fuel, a, b, g, h => by
    unfold gcdOpt at h
    cases hb : Nat.beq b 0 with
    | true =>
      rw [hb] at h
      have hb0 : b = 0 := Nat.eq_of_beq_eq_true hb
      injection h with hg
      rw [hb0, Nat.gcd_zero_right, hg]
    | false =>
      rw [hb] at h
      cases fuel with
      | zero => simp at h
      | succ f =>
        have ih := gcdOpt_sound f b (a % b) g h
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
        exact ih

/-- Fail-closed binary exponentiation in `ℕ`. -/
def powNatOpt (fuel base exp acc : ℕ) : Option ℕ :=
  match Nat.beq exp 0 with
  | true => some acc
  | false =>
    match fuel with
    | 0 => none
    | f + 1 =>
      let acc' := match Nat.beq ((exp % 2)) 1 with
        | true => (acc * base)
        | false => acc
      powNatOpt f ((base * base)) ((exp / 2)) acc'

theorem powNatOpt_sound :
    ∀ (fuel base exp acc r : ℕ), powNatOpt fuel base exp acc = some r → r = acc * base ^ exp
  | fuel, base, exp, acc, r, h => by
    unfold powNatOpt at h
    cases he : Nat.beq exp 0 with
    | true =>
      rw [he] at h
      have he0 : exp = 0 := Nat.eq_of_beq_eq_true he
      injection h with hr
      rw [he0, pow_zero, mul_one, hr]
    | false =>
      rw [he] at h
      cases fuel with
      | zero => simp at h
      | succ f =>
        dsimp at h
        cases hodd : Nat.beq (exp % 2) 1 with
        | true =>
          rw [hodd] at h
          have ih := powNatOpt_sound f (base * base) (exp / 2) (acc * base) r h
          have hm1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
          have hdiv : 2 * (exp / 2) + 1 = exp := by omega
          have hpow : base ^ exp = (base * base) ^ (exp / 2) * base := by
            conv_lhs => rw [← hdiv]
            rw [pow_add, pow_one, pow_mul, sq]
          rw [ih, hpow]
          ring
        | false =>
          rw [hodd] at h
          have ih := powNatOpt_sound f (base * base) (exp / 2) acc r h
          have hm0 : exp % 2 ≠ 1 := fun h1 => by rw [Nat.beq_eq.mpr h1] at hodd; cases hodd
          have hdiv : 2 * (exp / 2) = exp := by omega
          have hpow : base ^ exp = (base * base) ^ (exp / 2) := by
            conv_lhs => rw [← hdiv]
            rw [pow_mul, sq]
          rw [ih, hpow]

/-- Fail-closed modular binary exponentiation. -/
def powModOpt (fuel base exp mod acc : ℕ) : Option ℕ :=
  match Nat.beq exp 0 with
  | true => some ((acc % mod))
  | false =>
    match fuel with
    | 0 => none
    | f + 1 =>
      let acc' := match Nat.beq ((exp % 2)) 1 with
        | true => (((acc * base)) % mod)
        | false => acc
      powModOpt f ((((base * base)) % mod)) ((exp / 2)) mod acc'

theorem powModOpt_sound :
    ∀ (fuel base exp mod acc r : ℕ),
      powModOpt fuel base exp mod acc = some r →
      (r : ZMod mod) = (acc : ZMod mod) * (base : ZMod mod) ^ exp
  | fuel, base, exp, mod, acc, r, h => by
    unfold powModOpt at h
    cases he : Nat.beq exp 0 with
    | true =>
      rw [he] at h
      have he0 : exp = 0 := Nat.eq_of_beq_eq_true he
      injection h with hr
      rw [← hr, ZMod.natCast_mod, he0, pow_zero, mul_one]
    | false =>
      rw [he] at h
      cases fuel with
      | zero => simp at h
      | succ f =>
        dsimp at h
        cases hodd : Nat.beq (exp % 2) 1 with
        | true =>
          rw [hodd] at h
          have ih := powModOpt_sound f ((base * base) % mod) (exp / 2) mod ((acc * base) % mod) r h
          have hm1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
          have hdiv : 2 * (exp / 2) + 1 = exp := by omega
          have hpow : (base : ZMod mod) ^ exp = ((base : ZMod mod) * (base : ZMod mod)) ^ (exp / 2) * (base : ZMod mod) := by
            conv_lhs => rw [← hdiv]
            rw [pow_add, pow_one, pow_mul, sq]
          rw [ih, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hpow]
          ring
        | false =>
          rw [hodd] at h
          have ih := powModOpt_sound f ((base * base) % mod) (exp / 2) mod acc r h
          have hm0 : exp % 2 ≠ 1 := fun h1 => by rw [Nat.beq_eq.mpr h1] at hodd; cases hodd
          have hdiv : 2 * (exp / 2) = exp := by omega
          have hpow : (base : ZMod mod) ^ exp = ((base : ZMod mod) * (base : ZMod mod)) ^ (exp / 2) := by
            conv_lhs => rw [← hdiv]
            rw [pow_mul, sq]
          rw [ih, ZMod.natCast_mod, Nat.cast_mul, hpow]

/-- Fail-closed balanced binary-tree summation over `[lo, lo + len)`. -/
def sumTreeOpt (depth : ℕ) (f : ℕ → Option ℕ) (lo len : ℕ) : Option ℕ :=
  match Nat.beq len 0 with
  | true => some 0
  | false =>
    match Nat.beq len 1 with
    | true => f lo
    | false =>
      match depth with
      | 0 => none
      | d + 1 =>
        let half := (len / 2)
        match sumTreeOpt d f lo half, sumTreeOpt d f ((lo + half)) ((len - half)) with
        | some s₁, some s₂ => some (Nat.add s₁ s₂)
        | _, _ => none

theorem sumTreeOpt_sound :
    ∀ (depth : ℕ) (f : ℕ → Option ℕ) (g : ℕ → ℕ) (lo len s : ℕ),
      (∀ i v : ℕ, lo ≤ i → i < lo + len → f i = some v → g i = v) →
      sumTreeOpt depth f lo len = some s →
      (Finset.Ico lo (lo + len)).sum g = s
  | depth, f, g, lo, len, s, hfg, h => by
    unfold sumTreeOpt at h
    cases h0 : Nat.beq len 0 with
    | true =>
      rw [h0] at h
      have hlen0 : len = 0 := Nat.eq_of_beq_eq_true h0
      injection h with hs
      simp [hlen0, ← hs]
    | false =>
      rw [h0] at h
      dsimp at h
      have hlen_ne0 : len ≠ 0 := fun h' => by rw [Nat.beq_eq.mpr h'] at h0; cases h0
      cases h1 : Nat.beq len 1 with
      | true =>
        rw [h1] at h
        have hlen1 : len = 1 := Nat.eq_of_beq_eq_true h1
        have hg := hfg lo s (le_refl lo) (by omega) h
        simp [hlen1, hg]
      | false =>
        rw [h1] at h
        dsimp at h
        have hlen_ne1 : len ≠ 1 := fun h' => by rw [Nat.beq_eq.mpr h'] at h1; cases h1
        cases depth with
        | zero => simp at h
        | succ d =>
          dsimp at h
          cases hs₁ : sumTreeOpt d f lo (len / 2) with
          | none => rw [hs₁] at h; simp at h
          | some s₁ =>
            rw [hs₁] at h
            cases hs₂ : sumTreeOpt d f (lo + len / 2) (len - len / 2) with
            | none => rw [hs₂] at h; simp at h
            | some s₂ =>
              rw [hs₂] at h
              injection h with hs
              have ih₁ := sumTreeOpt_sound d f g lo (len / 2) s₁
                (fun i v hlo hhi hfi => hfg i v hlo (by omega) hfi) hs₁
              have ih₂ := sumTreeOpt_sound d f g (lo + len / 2) (len - len / 2) s₂
                (fun i v hlo hhi hfi => hfg i v (by omega) (by omega) hfi) hs₂
              have hend : lo + len / 2 + (len - len / 2) = lo + len := by omega
              rw [hend] at ih₂
              rw [← Finset.sum_Ico_consecutive g (by omega : lo ≤ lo + len / 2)
                (by omega : lo + len / 2 ≤ lo + len), ih₁, ih₂, hs]

/-- Fail-closed odd-divisor scan certifying primality of odd integers. -/
def noOddDivFrom (fuel d p : ℕ) : Bool :=
  match Nat.ble ((d * d)) p with
  | false => true
  | true =>
    match fuel with
    | 0 => false
    | f + 1 =>
      match Nat.beq ((p % d)) 0 with
      | true => false
      | false => noOddDivFrom f ((d + 2)) p

def isOddPrimeBool (p : ℕ) : Bool :=
  Nat.ble 3 p && Nat.beq ((p % 2)) 1 && noOddDivFrom 64 3 p

private theorem noOddDivFrom_sound :
    ∀ (fuel d p : ℕ), d % 2 = 1 → noOddDivFrom fuel d p = true →
      ∀ m : ℕ, d ≤ m → m % 2 = 1 → m * m ≤ p → ¬ (m ∣ p)
  | fuel, d, p, hd_odd, hok, m, hdm, hm_odd, hmsq, hdvd => by
    unfold noOddDivFrom at hok
    cases hble : Nat.ble (d * d) p with
    | false =>
      have hgt : p < d * d := by
        by_contra hnotlt
        have hle : d * d ≤ p := by omega
        have hb : Nat.ble (d * d) p = true := Nat.ble_eq.mpr hle
        rw [hb] at hble; cases hble
      have hle : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    | true =>
      rw [hble] at hok
      cases fuel with
      | zero => cases hok
      | succ f =>
        cases hrem : Nat.beq (p % d) 0 with
        | true => rw [hrem] at hok; cases hok
        | false =>
          rw [hrem] at hok
          by_cases hmd : m = d
          · subst hmd
            have hp0 : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
            rw [Nat.beq_eq.mpr hp0] at hrem
            cases hrem
          · have hdm2 : d + 2 ≤ m := by omega
            exact noOddDivFrom_sound f (d + 2) p (by omega) hok m hdm2 hm_odd hmsq hdvd

theorem isOddPrimeBool_sound {p : ℕ} (hp : isOddPrimeBool p = true) :
    p.Prime ∧ p % 2 = 1 ∧ 3 ≤ p := by
  dsimp [isOddPrimeBool] at hp
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp12, hnodiv⟩
  rcases Bool.and_eq_true_iff.mp hp12 with ⟨h3, hodd_b⟩
  have hp3 : 3 ≤ p := Nat.le_of_ble_eq_true h3
  have hp_odd : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd_b
  refine ⟨?_, hp_odd, hp3⟩
  by_contra hnotp
  let q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  rcases hq_dvd with ⟨k, hk⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hklt
    interval_cases k
    · omega
    · rw [mul_one] at hk
      exact hnotp (hk ▸ hq_prime)
  have hqk_dvd : k.minFac ∣ p := dvd_trans (Nat.minFac_dvd k) ⟨q, by linarith⟩
  have hq_le_kmin : q ≤ k.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hqk_dvd
  have hkmin_le_k : k.minFac ≤ k := Nat.minFac_le (by omega)
  have hq_sq : q * q ≤ p := by
    calc q * q ≤ q * k := Nat.mul_le_mul_left q (hq_le_kmin.trans hkmin_le_k)
    _ = p := hk.symm
  have hq_odd : q % 2 = 1 := by
    by_contra hq_ev
    have h2q : 2 ∣ q := by omega
    have h2p : 2 ∣ p := dvd_trans h2q ⟨k, hk⟩
    omega
  have hq_ge3 : 3 ≤ q := by
    have h2 := hq_prime.two_le
    omega
  exact noOddDivFrom_sound 64 3 p (by norm_num) hnodiv q hq_ge3 hq_odd hq_sq ⟨k, hk⟩

/-! ## Section 3: Modular Square-Root Finsets and Prime-Power / Coprime Bounds -/

/-- The set of residues `r ∈ [0, m)` satisfying `r² + N ≡ 0 (mod m)`. -/
def modRootFinset (N m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun r => m ∣ (r * r + N))

/-- Euler non-residue obstruction: if `p` is an odd prime not dividing `N` and
`(-N)^((p - 1)/2) ≡ -1 (mod p)`, then `p ∣ (r² + N)` has no solution `r : ℕ`. -/
theorem euler_no_modRoot {N p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hN : N % p ≠ 0) (heuler : ((p - N % p : ℕ) : ZMod p) ^ ((p - 1) / 2) = -1) :
    ∀ r : ℕ, ¬ (p ∣ (r * r + N)) := by
  intro r hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have hlt : N % p < p := Nat.mod_lt N (by omega)
  have hcast_neg : ((p - N % p : ℕ) : ZMod p) = -(N : ZMod p) := by
    have hsum : ((p - N % p : ℕ) : ZMod p) + ((N % p : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
    rw [ZMod.natCast_mod] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  rw [hcast_neg] at heuler
  have hzero : ((r * r + N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hzero
  have hrsq : (r : ZMod p) ^ 2 = -(N : ZMod p) := by
    have : (r : ZMod p) * (r : ZMod p) + (N : ZMod p) = 0 := hzero
    linear_combination this
  have hr_ne0 : (r : ZMod p) ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow (by norm_num)] at hrsq
    have hN0 : (N : ZMod p) = 0 := neg_eq_zero.mp hrsq.symm
    have hpN : p ∣ N := (ZMod.natCast_eq_zero_iff N p).mp hN0
    exact hN (Nat.mod_eq_zero_of_dvd hpN)
  have hexp : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hfermat : (r : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
  have hpow : (-(N : ZMod p)) ^ ((p - 1) / 2) = 1 := by
    rw [← hrsq, ← pow_mul, hexp, hfermat]
  rw [heuler] at hpow
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by linear_combination -hpow
    exact_mod_cast this
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  have hple2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
  omega

/-- Squarefree ramification obstruction: if `Squarefree N`, `p` is prime, `p ∣ N`, and `p² ∣ m`,
then `modRootFinset N m = ∅`. -/
theorem ramified_sq_no_modRoot {N m p : ℕ} (hsq : Squarefree N) (hp : p.Prime)
    (hpN : N % p = 0) (hp2m : (p * p) ∣ m) :
    modRootFinset N m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [modRootFinset, Finset.mem_filter] at hr
  have hp2_sum : (p * p) ∣ (r * r + N) := dvd_trans hp2m hr.2
  have hp_sum : p ∣ (r * r + N) := dvd_trans ⟨p, rfl⟩ hp2_sum
  have hp_N : p ∣ N := Nat.dvd_of_mod_eq_zero hpN
  have hp_rr : p ∣ r * r := (Nat.dvd_add_iff_left hp_N).mpr hp_sum
  have hp_r : p ∣ r := (hp.dvd_mul.mp hp_rr).elim id id
  have hp2_rr : (p * p) ∣ r * r := Nat.mul_dvd_mul hp_r hp_r
  have hp2_N : (p * p) ∣ N := (Nat.dvd_add_iff_right hp2_rr).mpr hp2_sum
  exact hp.not_isUnit (hsq p hp2_N)

/-- At a ramified prime `p ∣ N` of exponent `e = 1`, `modRootFinset N p` has cardinality `≤ 1`. -/
theorem prime_ramified_modRoot_card_le_one {N p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    (modRootFinset N p).card ≤ 1 := by
  have hsub : modRootFinset N p ⊆ ({0} : Finset ℕ) := by
    intro r hr
    rw [modRootFinset, Finset.mem_filter, Finset.mem_range] at hr
    have hp_rr : p ∣ r * r := (Nat.dvd_add_iff_left hpN).mpr hr.2
    have hp_r : p ∣ r := (hp.dvd_mul.mp hp_rr).elim id id
    have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hp_r hr.1
    simp [hr0]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- At an unramified odd prime power `pe = p ^ e` (`p ∤ N`) with witnessed root `r₀`,
`modRootFinset N pe` has cardinality `≤ 2`. -/
theorem primePower_unramified_modRoot_card_le_two {N p e r₀ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (he : 1 ≤ e)
    (hpN : ¬ (p ∣ N)) (hr₀ : (p ^ e) ∣ (r₀ * r₀ + N)) :
    (modRootFinset N (p ^ e)).card ≤ 2 := by
  set pe := p ^ e
  have hpe_pos : 0 < pe := pow_pos hp.pos e
  let r₁ := r₀ % pe
  let r₂ := (pe - r₁) % pe
  have hsub : modRootFinset N pe ⊆ ({r₁, r₂} : Finset ℕ) := by
    intro r hr
    rw [modRootFinset, Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hr_lt, hr_dvd⟩
    have hdiff_z : ((pe : ℕ) : ℤ) ∣ (((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ))) := by
      have h1 : ((pe : ℕ) : ℤ) ∣ ((r : ℤ) * (r : ℤ) + (N : ℤ)) := by exact_mod_cast hr_dvd
      have h2 : ((pe : ℕ) : ℤ) ∣ ((r₀ : ℤ) * (r₀ : ℤ) + (N : ℤ)) := by exact_mod_cast hr₀
      have hsubz := dvd_sub h1 h2
      have hid : ((r : ℤ) * (r : ℤ) + (N : ℤ)) - ((r₀ : ℤ) * (r₀ : ℤ) + (N : ℤ)) =
          ((r : ℤ) - (r₀ : ℤ)) * ((r : ℤ) + (r₀ : ℤ)) := by ring
      rwa [hid] at hsubz
    have hnot_both : ¬ (((p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ))) ∧ ((p : ℤ) ∣ ((r : ℤ) + (r₀ : ℤ)))) := by
      rintro ⟨hd₁, hd₂⟩
      have hd_2r : (p : ℤ) ∣ (2 * (r₀ : ℤ)) := by
        have := dvd_sub hd₂ hd₁
        have hid : ((r : ℤ) + (r₀ : ℤ)) - ((r : ℤ) - (r₀ : ℤ)) = 2 * (r₀ : ℤ) := by ring
        rwa [hid] at this
      have hcop2 : IsCoprime (p : ℤ) 2 := by
        have hp_gt2 : 2 < p := by
          have := hp.two_le
          omega
        have hnd : ¬ (p ∣ 2) := Nat.not_dvd_of_pos_of_lt (by norm_num) hp_gt2
        have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact hpz.coprime_iff_not_dvd.mpr (fun h => hnd (Int.ofNat_dvd.mp h))
      have hpr₀_z : (p : ℤ) ∣ (r₀ : ℤ) := hcop2.dvd_of_dvd_mul_left hd_2r
      have hpr₀ : p ∣ r₀ := Int.ofNat_dvd.mp hpr₀_z
      have hp_pe : p ∣ pe := dvd_pow_self p (by omega)
      have hp_sum : p ∣ (r₀ * r₀ + N) := dvd_trans hp_pe hr₀
      have hp_rr₀ : p ∣ r₀ * r₀ := dvd_mul_of_dvd_left hpr₀ r₀
      exact hpN ((Nat.dvd_add_iff_right hp_rr₀).mpr hp_sum)
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpe_z : ((pe : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast [pe]; rfl
    rw [hpe_z] at hdiff_z
    by_cases hd₁ : (p : ℤ) ∣ ((r : ℤ) - (r₀ : ℤ))
    · have hnd₂ : ¬ ((p : ℤ) ∣ ((r : ℤ) + (r₀ : ℤ))) := fun hd₂ => hnot_both ⟨hd₁, hd₂⟩
      have hcop₂ : IsCoprime ((p : ℤ) ^ e) ((r : ℤ) + (r₀ : ℤ)) :=
        (hpz.coprime_iff_not_dvd.mpr hnd₂).pow_left
      have hdvd₁ : ((p : ℤ) ^ e) ∣ ((r : ℤ) - (r₀ : ℤ)) := hcop₂.dvd_of_dvd_mul_right hdiff_z
      rw [← hpe_z] at hdvd₁
      have hmod_eq : (r : ℤ) % (pe : ℤ) = (r₀ : ℤ) % (pe : ℤ) :=
        Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by
          rcases hdvd₁ with ⟨k, hk⟩; exact ⟨-k, by linarith⟩))
      have hr_eq : r = r₁ := by
        have h1 : (r : ℤ) % (pe : ℤ) = (r : ℤ) :=
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr_lt)
        have h2 : (r₀ : ℤ) % (pe : ℤ) = (r₁ : ℤ) := (Int.natCast_emod r₀ pe).symm
        rw [h1, h2] at hmod_eq
        exact Int.ofNat.inj hmod_eq
      simp [hr_eq]
    · have hcop₁ : IsCoprime ((p : ℤ) ^ e) ((r : ℤ) - (r₀ : ℤ)) :=
        (hpz.coprime_iff_not_dvd.mpr hd₁).pow_left
      have hdvd₂ : ((p : ℤ) ^ e) ∣ ((r : ℤ) + (r₀ : ℤ)) := hcop₁.dvd_of_dvd_mul_left hdiff_z
      rw [← hpe_z] at hdvd₂
      have hdvd_nat : pe ∣ (r + r₀) := Int.ofNat_dvd.mp (by exact_mod_cast hdvd₂)
      have hr₁_lt : r₁ < pe := Nat.mod_lt r₀ hpe_pos
      have hdvd_r₁ : pe ∣ (r + r₁) := by
        have hmod : (r + r₁) % pe = (r + r₀) % pe := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd r₀ (dvd_refl pe), ← Nat.add_mod]
        rw [Nat.mod_eq_zero_of_dvd hdvd_nat] at hmod
        exact Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd_r₁ with ⟨k, hk⟩
      have hr_eq : r = r₂ := by
        dsimp [r₂]
        have hk_le : k ≤ 1 := by
          by_contra hk2
          have hk_ge2 : 2 ≤ k := by omega
          have : pe * 2 ≤ pe * k := Nat.mul_le_mul_left pe hk_ge2
          omega
        interval_cases k
        · have hr0 : r = 0 := by omega
          have hr₁0 : r₁ = 0 := by omega
          simp [hr0, hr₁0]
        · have hr_sub : r = pe - r₁ := by omega
          have hr₁_pos : 0 < r₁ := by omega
          rw [hr_sub, Nat.mod_eq_of_lt (by omega)]
      simp [hr_eq]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Coprime submultiplicativity of `modRootFinset`: `(modRootFinset N (M * K)).card ≤
(modRootFinset N M).card * (modRootFinset N K).card` whenever `Nat.Coprime M K`. -/
theorem coprime_modRoot_card_mul_le {N M K : ℕ} (hcop : Nat.Coprime M K) :
    (modRootFinset N (M * K)).card ≤ (modRootFinset N M).card * (modRootFinset N K).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (x % M, x % K)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, modRootFinset, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hx_lt, hx_dvd⟩
    have hM_pos : 0 < M := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx_lt
    have hK_pos : 0 < K := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx_lt
    rw [Finset.mem_coe, Finset.mem_product]
    constructor
    · rw [modRootFinset, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt x hM_pos, ?_⟩
      have hdM : M ∣ (x * x + N) := dvd_trans ⟨K, rfl⟩ hx_dvd
      have hmod : ((x % M) * (x % M) + N) % M = (x * x + N) % M := by
        rw [Nat.add_mod, Nat.mul_mod (x % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.mod_eq_zero_of_dvd hdM] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    · rw [modRootFinset, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt x hK_pos, ?_⟩
      have hdK : K ∣ (x * x + N) := dvd_trans ⟨M, mul_comm M K⟩ hx_dvd
      have hmod : ((x % K) * (x % K) + N) % K = (x * x + N) % K := by
        rw [Nat.add_mod, Nat.mul_mod (x % K), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.mod_eq_zero_of_dvd hdK] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
  · intro x hx y hy hpair
    rw [Finset.mem_coe, modRootFinset, Finset.mem_filter, Finset.mem_range] at hx hy
    injection hpair with hM hK
    have hmeq : x ≡ y [MOD M * K] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hM, hK⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmeq
    exact hmeq

/-! ## Section 4: Untrusted Root-Finding Oracle and Verified Soundness Guard -/

/-- Untrusted insertion into a strictly ascending list of `ℕ` (deduplicating equal elements). -/
def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    match Nat.beq x y with
    | true => y :: ys
    | false =>
      match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: insertSortedNat x ys

def sortUniqueNats : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedNat x (sortUniqueNats xs)

/-- Untrusted modular inverse via extended Euclidean division. -/
def invModOracleFuel (fuel r oldR t oldT mod : ℕ) : ℕ :=
  match fuel with
  | 0 => oldT
  | f + 1 =>
    match Nat.beq r 0 with
    | true => oldT
    | false =>
      let q := Nat.div oldR r
      let r' := Nat.sub oldR (Nat.mul q r)
      let subT := Nat.mod (Nat.mul q t) mod
      let t' := Nat.mod (Nat.add oldT (Nat.sub mod subT)) mod
      invModOracleFuel f r' r t' t mod

def invModOracle (a mod : ℕ) : ℕ :=
  invModOracleFuel 24 (Nat.mod a mod) mod 1 0 mod

def powModOracle (fuel base exp mod acc : ℕ) : ℕ :=
  match fuel with
  | 0 => Nat.mod acc mod
  | f + 1 =>
    match Nat.beq exp 0 with
    | true => Nat.mod acc mod
    | false =>
      let acc' := match Nat.beq (Nat.mod exp 2) 1 with
        | true => Nat.mod (Nat.mul acc base) mod
        | false => acc
      powModOracle f (Nat.mod (Nat.mul base base) mod) (Nat.div exp 2) mod acc'

def powTwoOracle : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.mul 2 (powTwoOracle k)

def findNonResOracle (fuel z p half : ℕ) : ℕ :=
  match fuel with
  | 0 => z
  | f + 1 =>
    match Nat.beq (powModOracle 16 z half p 1) (Nat.sub p 1) with
    | true => z
    | false => findNonResOracle f (Nat.add z 1) p half

def findOrderTwoOracle (fuel t i p : ℕ) : ℕ :=
  match fuel with
  | 0 => i
  | f + 1 =>
    match Nat.beq t 1 with
    | true => i
    | false => findOrderTwoOracle f (Nat.mod (Nat.mul t t) p) (Nat.add i 1) p

def tsLoopOracle (fuel m c t r p : ℕ) : ℕ :=
  match fuel with
  | 0 => r
  | f + 1 =>
    match Nat.beq t 1 with
    | true => r
    | false =>
      let i := findOrderTwoOracle 16 t 0 p
      let b := powModOracle 16 c (powTwoOracle (Nat.sub (Nat.sub m i) 1)) p 1
      let bsq := Nat.mod (Nat.mul b b) p
      tsLoopOracle f i bsq (Nat.mod (Nat.mul t bsq) p) (Nat.mod (Nat.mul r b) p) p

def tsInitOracle (fuel q s xm p half : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | f + 1 =>
    match Nat.beq (Nat.mod q 2) 0 with
    | true => tsInitOracle f (Nat.div q 2) (Nat.add s 1) xm p half
    | false =>
      let z := findNonResOracle 32 2 p half
      let c := powModOracle 16 z q p 1
      let t := powModOracle 16 xm q p 1
      let r := powModOracle 16 xm (Nat.div (Nat.add q 1) 2) p 1
      tsLoopOracle 16 s c t r p

def sqrtModPrimeOracle (xm p : ℕ) : ℕ :=
  match Nat.beq xm 0 with
  | true => 0
  | false =>
    let half := Nat.div (Nat.sub p 1) 2
    match Nat.beq (powModOracle 16 xm half p 1) 1 with
    | false => p
    | true =>
      match Nat.beq (Nat.mod p 4) 3 with
      | true => powModOracle 16 xm (Nat.div (Nat.add p 1) 4) p 1
      | false => tsInitOracle 16 (Nat.sub p 1) 0 xm p half

def henselLiftOracle (steps x p pk r : ℕ) : ℕ :=
  match steps with
  | 0 => r
  | s + 1 =>
    let pkNext := Nat.mul pk p
    let xm := Nat.mod x pkNext
    let rsq := Nat.mod (Nat.mul r r) pkNext
    let diff := Nat.mod (Nat.add xm (Nat.sub pkNext rsq)) pkNext
    let quot := Nat.div diff pk
    let invTwoR := invModOracle (Nat.mod (Nat.mul 2 r) p) p
    let t := Nat.mod (Nat.mul quot invTwoR) p
    henselLiftOracle s x p pkNext (Nat.add r (Nat.mul t pk))

def crtMergeSingleOracle (M pe invM rM rP : ℕ) : ℕ :=
  let rMm := Nat.mod rM pe
  let diff := Nat.mod (Nat.add rP (Nat.sub pe rMm)) pe
  let k := Nat.mod (Nat.mul diff invM) pe
  Nat.add rM (Nat.mul M k)

def mapAppendOracle (M pe invM rP : ℕ) (rs acc : List ℕ) : List ℕ :=
  match rs with
  | [] => acc
  | rM :: tail => mapAppendOracle M pe invM rP tail (crtMergeSingleOracle M pe invM rM rP :: acc)

def crtExpandSingleOracle (M pe rA : ℕ) (rs : List ℕ) : List ℕ :=
  mapAppendOracle M pe (invModOracle M pe) rA rs []

def crtExpandPairOracle (M pe rA rB : ℕ) (rs : List ℕ) : List ℕ :=
  let invM := invModOracle M pe
  mapAppendOracle M pe invM rB rs (mapAppendOracle M pe invM rA rs [])

/-- Witness produced by the untrusted oracle for `modRootFinset N m`:
either a single obstructing prime `Sum.inl p`, or `Sum.inr (factors, sortedRoots)`. -/
abbrev ModRootWitness := Sum ℕ (List (ℕ × ℕ × ℕ) × List ℕ)

def applyPrimePowerOracle (N p e pe M : ℕ)
    (facAcc : List (ℕ × ℕ × ℕ)) (rs : List ℕ) :
    Sum ℕ (List (ℕ × ℕ × ℕ) × List ℕ) :=
  match Nat.beq (Nat.mod N p) 0 with
  | true =>
    match Nat.beq e 1 with
    | false => Sum.inl p
    | true => Sum.inr ((p, 1, 0) :: facAcc, crtExpandSingleOracle M pe 0 rs)
  | false =>
    let xP := Nat.sub p (Nat.mod N p)
    let rZero := sqrtModPrimeOracle xP p
    match Nat.beq rZero p with
    | true => Sum.inl p
    | false =>
      let rLift := henselLiftOracle (Nat.sub e 1) (Nat.sub pe (Nat.mod N pe)) p p rZero
      let rNeg := Nat.sub pe rLift
      let rs' := match Nat.beq rLift rNeg with
        | true => crtExpandSingleOracle M pe rLift rs
        | false => crtExpandPairOracle M pe rLift rNeg rs
      Sum.inr ((p, e, rLift) :: facAcc, rs')

def peelPrimeOracle (fuel N t p e pe M : ℕ)
    (facAcc : List (ℕ × ℕ × ℕ)) (rs : List ℕ)
    (next : ℕ → ℕ → List (ℕ × ℕ × ℕ) → List ℕ → ModRootWitness) : ModRootWitness :=
  match fuel with
  | 0 =>
    match applyPrimePowerOracle N p e pe M facAcc rs with
    | Sum.inl q => Sum.inl q
    | Sum.inr (fac', rs') => next t (Nat.mul M pe) fac' rs'
  | f + 1 =>
    match Nat.beq (Nat.mod t p) 0 with
    | false =>
      match applyPrimePowerOracle N p e pe M facAcc rs with
      | Sum.inl q => Sum.inl q
      | Sum.inr (fac', rs') => next t (Nat.mul M pe) fac' rs'
    | true =>
      peelPrimeOracle f N (Nat.div t p) p (Nat.add e 1) (Nat.mul pe p) M facAcc rs next

def factorScanOracle (ps : List ℕ) (N t M : ℕ)
    (facAcc : List (ℕ × ℕ × ℕ)) (rs : List ℕ) : ModRootWitness :=
  match Nat.beq t 1 with
  | true => Sum.inr (facAcc.reverse, sortUniqueNats rs)
  | false =>
    match ps with
    | [] =>
      match applyPrimePowerOracle N t 1 t M facAcc rs with
      | Sum.inl q => Sum.inl q
      | Sum.inr (fac', rs') => Sum.inr (fac'.reverse, sortUniqueNats rs')
    | p :: rest =>
      match Nat.ble (Nat.mul p p) t with
      | false =>
        match applyPrimePowerOracle N t 1 t M facAcc rs with
        | Sum.inl q => Sum.inl q
        | Sum.inr (fac', rs') => Sum.inr (fac'.reverse, sortUniqueNats rs')
      | true =>
        match Nat.beq (Nat.mod t p) 0 with
        | false => factorScanOracle rest N t M facAcc rs
        | true =>
          peelPrimeOracle 14 N (Nat.div t p) p 1 p M facAcc rs (factorScanOracle rest N)

/-- Verified check that every prime `p ∈ nonRes` is an odd prime Euler non-residue for `-N`. -/
def checkEulerPrimeForN (N p : ℕ) : Bool :=
  isOddPrimeBool p &&
  !Nat.beq ((N % p)) 0 &&
  match powModOpt 16 (Nat.sub p ((N % p))) ((((p - 1)) / 2)) p 1 with
  | some r => Nat.beq r ((p - 1))
  | none => false

def checkNonResList (N : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkEulerPrimeForN N p && checkNonResList N ps

def hasDivisorInList (m : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps => Nat.beq ((m % p)) 0 || hasDivisorInList m ps

theorem checkEulerPrimeForN_no_root {N p : ℕ} (h : checkEulerPrimeForN N p = true) :
    ∀ r : ℕ, ¬ (p ∣ (r * r + N)) := by
  dsimp [checkEulerPrimeForN] at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h12, hpow⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hp_bool, hN_b⟩
  have ⟨hp_prime, hp_odd, hp3⟩ := isOddPrimeBool_sound hp_bool
  have hN_ne : N % p ≠ 0 := by
    intro h0; rw [Nat.beq_eq.mpr h0] at hN_b; cases hN_b
  cases hpm : powModOpt 16 (p - N % p) ((p - 1) / 2) p 1 with
  | none => rw [hpm] at hpow; cases hpow
  | some r =>
    rw [hpm] at hpow
    have hr_eq : r = p - 1 := Nat.eq_of_beq_eq_true hpow
    have hsound := powModOpt_sound 16 (p - N % p) ((p - 1) / 2) p 1 r hpm
    rw [Nat.cast_one, one_mul, hr_eq] at hsound
    have hneg1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h0 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      rw [Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [hneg1] at hsound
    exact euler_no_modRoot hp_prime hp_odd hN_ne hsound.symm

theorem hasDivisorInList_no_modRoot {N m : ℕ} {ps : List ℕ}
    (hlist : checkNonResList N ps = true) (hdiv : hasDivisorInList m ps = true) :
    modRootFinset N m = ∅ := by
  induction ps with
  | nil => cases hdiv
  | cons p rest ih =>
    dsimp [checkNonResList] at hlist
    dsimp [hasDivisorInList] at hdiv
    rcases Bool.and_eq_true_iff.mp hlist with ⟨hp_ok, hrest_ok⟩
    rcases Bool.or_eq_true_iff.mp hdiv with hmp | hrest_div
    · have hp_dvd_m : p ∣ m := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmp)
      have hnoroot := checkEulerPrimeForN_no_root hp_ok
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [modRootFinset, Finset.mem_filter] at hr
      exact hnoroot r (dvd_trans hp_dvd_m hr.2)
    · exact ih hrest_ok hrest_div

/-- Verified check for a single obstructing prime `p` (either Euler non-residue or `p² ∣ m` at a
ramified prime `p ∣ N` of squarefree `N`). -/
def checkSingleObstruction (N m p : ℕ) : Bool :=
  Nat.beq ((m % p)) 0 &&
  (checkEulerPrimeForN N p ||
   (isOddPrimeBool p && Nat.beq ((N % p)) 0 && Nat.beq ((m % ((p * p)))) 0))

theorem checkSingleObstruction_sound {N m p : ℕ} (hsq : Squarefree N)
    (h : checkSingleObstruction N m p = true) :
    modRootFinset N m = ∅ := by
  dsimp [checkSingleObstruction] at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hmp_b, hkind⟩
  have hp_dvd_m : p ∣ m := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmp_b)
  rcases Bool.or_eq_true_iff.mp hkind with heuler | hram
  · have hnoroot := checkEulerPrimeForN_no_root heuler
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [modRootFinset, Finset.mem_filter] at hr
    exact hnoroot r (dvd_trans hp_dvd_m hr.2)
  · rcases Bool.and_eq_true_iff.mp hram with ⟨h12, hp2m_b⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hp_b, hNp_b⟩
    have ⟨hp_prime, _, _⟩ := isOddPrimeBool_sound hp_b
    exact ramified_sq_no_modRoot hsq hp_prime (Nat.eq_of_beq_eq_true hNp_b)
      (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hp2m_b))

/-- Verified check of a strictly increasing prime-power factorization `factors` of `prod`,
returning `some (prod, cardUpperBound)`. -/
def checkFactorsValid (N prevP : ℕ) : List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (1, 1)
  | (p, e, r₀) :: rest =>
    match Nat.ble ((prevP + 1)) p && isOddPrimeBool p && Nat.ble 1 e with
    | false => none
    | true =>
      match powNatOpt 16 p e 1 with
      | none => none
      | some pe =>
        let localOpt : Option ℕ :=
          match Nat.beq (N % p) 0 with
          | true => match Nat.beq e 1 with | true => some 1 | false => none
          | false =>
            match Nat.beq ((r₀ * r₀ + N) % pe) 0 with
            | true => some 2
            | false => none
        match localOpt, checkFactorsValid N p rest with
        | some cLoc, some (prodRest, cardRest) =>
          some ((pe * prodRest), (cLoc * cardRest))
        | _, _ => none

theorem checkFactorsValid_sound {N : ℕ} :
    ∀ (factors : List (ℕ × ℕ × ℕ)) (prevP prod bound : ℕ),
      checkFactorsValid N prevP factors = some (prod, bound) →
      (∀ q : ℕ, q.Prime → q ≤ prevP → ¬ (q ∣ prod)) ∧
      (modRootFinset N prod).card ≤ bound
  | [], prevP, prod, bound, h => by
    dsimp [checkFactorsValid] at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨hprod, hbound⟩
    subst hprod hbound
    refine ⟨?_, ?_⟩
    · intro q hq _ hdvd
      exact hq.not_dvd_one hdvd
    · have hsub : modRootFinset N 1 ⊆ ({0} : Finset ℕ) := by
        intro r hr
        rw [modRootFinset, Finset.mem_filter, Finset.mem_range] at hr
        have : r = 0 := by omega
        simp [this]
      exact (Finset.card_le_card hsub).trans (by simp)
  | (p, e, r₀) :: rest, prevP, prod, bound, h => by
    dsimp [checkFactorsValid] at h
    cases hguard : (Nat.ble (prevP + 1) p && isOddPrimeBool p && Nat.ble 1 e) with
    | false => rw [hguard] at h; simp at h
    | true =>
      rw [hguard] at h
      rcases Bool.and_eq_true_iff.mp hguard with ⟨hg12, he_b⟩
      rcases Bool.and_eq_true_iff.mp hg12 with ⟨hgt_b, hp_b⟩
      have hgt : prevP + 1 ≤ p := Nat.le_of_ble_eq_true hgt_b
      have ⟨hp_prime, hp_odd, _⟩ := isOddPrimeBool_sound hp_b
      have he1 : 1 ≤ e := Nat.le_of_ble_eq_true he_b
      cases hpe : powNatOpt 16 p e 1 with
      | none => rw [hpe] at h; simp at h
      | some pe =>
        rw [hpe] at h
        have hpe_eq : pe = p ^ e := by
          have hs := powNatOpt_sound 16 p e 1 pe hpe
          simpa using hs
        dsimp at h
        cases hrest : checkFactorsValid N p rest with
        | none =>
          rw [hrest] at h
          cases Nat.beq (N % p) 0 <;> simp at h
        | some pairRest =>
          rcases pairRest with ⟨prodRest, cardRest⟩
          rw [hrest] at h
          have ⟨hnodiv_rest, hcard_rest⟩ :=
            checkFactorsValid_sound rest p prodRest cardRest hrest
          have hp_not_rest : ¬ (p ∣ prodRest) := hnodiv_rest p hp_prime (le_refl p)
          have hcop : Nat.Coprime pe prodRest := by
            rw [hpe_eq]
            exact (hp_prime.coprime_iff_not_dvd.mpr hp_not_rest).pow_left e
          have hnodiv_all : ∀ q : ℕ, q.Prime → q ≤ prevP → ¬ (q ∣ pe * prodRest) := by
            intro q hq hq_le hdvd
            rcases hq.dvd_mul.mp hdvd with hq_pe | hq_rest
            · rw [hpe_eq] at hq_pe
              have hqp : q ∣ p := hq.dvd_of_dvd_pow hq_pe
              have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
              omega
            · exact hnodiv_rest q hq (by omega) hq_rest
          cases hNp : Nat.beq (N % p) 0 with
          | true =>
            rw [hNp] at h
            cases he1_b : Nat.beq e 1 with
            | false => rw [he1_b] at h; simp at h
            | true =>
              rw [he1_b] at h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨hprod, hbound⟩
              subst hprod hbound
              have he_eq1 : e = 1 := Nat.eq_of_beq_eq_true he1_b
              have hpe_p : pe = p := by rw [hpe_eq, he_eq1, pow_one]
              have hp_dvd_N : p ∣ N := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hNp)
              have hloc : (modRootFinset N pe).card ≤ 1 := by
                rw [hpe_p]
                exact prime_ramified_modRoot_card_le_one hp_prime hp_dvd_N
              exact ⟨hnodiv_all,
                (coprime_modRoot_card_mul_le hcop).trans (Nat.mul_le_mul hloc hcard_rest)⟩
          | false =>
            rw [hNp] at h
            cases hr₀_b : Nat.beq ((r₀ * r₀ + N) % pe) 0 with
            | false => rw [hr₀_b] at h; simp at h
            | true =>
              rw [hr₀_b] at h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨hprod, hbound⟩
              subst hprod hbound
              have hp_ndvd_N : ¬ (p ∣ N) := by
                intro hd
                rw [Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)] at hNp
                cases hNp
              have hr₀_dvd : (p ^ e) ∣ (r₀ * r₀ + N) := by
                rw [← hpe_eq]
                exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hr₀_b)
              have hloc : (modRootFinset N pe).card ≤ 2 := by
                rw [hpe_eq]
                exact primePower_unramified_modRoot_card_le_two hp_prime hp_odd he1
                  hp_ndvd_N hr₀_dvd
              exact ⟨hnodiv_all,
                (coprime_modRoot_card_mul_le hcop).trans (Nat.mul_le_mul hloc hcard_rest)⟩

/-- Verified check that `rs` is strictly increasing, bounded by `< m`, and consists of roots of
`r² + N ≡ 0 (mod m)`, returning `some rs.length`. -/
def checkSortedRoots (m N minVal : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | r :: rest =>
    match Nat.ble minVal r && Nat.ble (r + 1) m &&
          Nat.beq ((r * r + N) % m) 0 with
    | false => none
    | true =>
      match checkSortedRoots m N (r + 1) rest with
      | some k => some (k + 1)
      | none => none

theorem checkSortedRoots_sound {m N : ℕ} :
    ∀ (rs : List ℕ) (minVal len : ℕ),
      checkSortedRoots m N minVal rs = some len →
      rs.length = len ∧
      (∀ x ∈ rs, minVal ≤ x ∧ x ∈ modRootFinset N m) ∧
      rs.Nodup
  | [], _, len, h => by
    dsimp [checkSortedRoots] at h
    have hlen : 0 = len := Option.some.inj h
    exact ⟨by simp [← hlen], fun _ hx => False.elim (List.not_mem_nil hx), List.nodup_nil⟩
  | r :: rest, minVal, len, h => by
    dsimp [checkSortedRoots] at h
    cases hg : (Nat.ble minVal r && Nat.ble (r + 1) m && Nat.beq ((r * r + N) % m) 0) with
    | false => rw [hg] at h; simp at h
    | true =>
      rw [hg] at h
      rcases Bool.and_eq_true_iff.mp hg with ⟨hg12, hdvd_b⟩
      rcases Bool.and_eq_true_iff.mp hg12 with ⟨hmin_b, hlt_b⟩
      have hmin : minVal ≤ r := Nat.le_of_ble_eq_true hmin_b
      have hlt : r + 1 ≤ m := Nat.le_of_ble_eq_true hlt_b
      have hdvd : m ∣ (r * r + N) := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hdvd_b)
      cases hrec : checkSortedRoots m N (r + 1) rest with
      | none => rw [hrec] at h; simp at h
      | some k =>
        rw [hrec] at h
        injection h with hlen
        have ⟨hlen_rest, hmem_rest, hnodup_rest⟩ :=
          checkSortedRoots_sound rest (r + 1) k hrec
        have hr_mem : r ∈ modRootFinset N m := by
          rw [modRootFinset, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hdvd⟩
        have hr_not_in : r ∉ rest := by
          intro hin
          have hge := (hmem_rest r hin).1
          omega
        refine ⟨by simp [hlen_rest, hlen], ?_, List.nodup_cons.mpr ⟨hr_not_in, hnodup_rest⟩⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact ⟨hmin, hr_mem⟩
        · have ⟨hge, hm⟩ := hmem_rest x htail
          exact ⟨by omega, hm⟩

/-- Certified modular square-root list for `modRootFinset N m` (`m` odd, `Squarefree N`). -/
def certifiedModRoots (nonRes candPrimes : List ℕ) (N m : ℕ) : Option (List ℕ) :=
  match hasDivisorInList m nonRes with
  | true => some []
  | false =>
    match factorScanOracle candPrimes N m 1 [] [0] with
    | Sum.inl p =>
      match checkSingleObstruction N m p with
      | true => some []
      | false => none
    | Sum.inr (factors, rs) =>
      match checkFactorsValid N 1 factors, checkSortedRoots m N 0 rs with
      | some (prod, expectedCard), some actualCard =>
        match Nat.beq prod m && Nat.beq actualCard expectedCard with
        | true => some rs
        | false => none
      | _, _ => none

theorem certifiedModRoots_sound {nonRes candPrimes : List ℕ} {N m : ℕ} {rs : List ℕ}
    (hsq : Squarefree N) (hnonRes : checkNonResList N nonRes = true)
    (hcert : certifiedModRoots nonRes candPrimes N m = some rs) :
    rs.Nodup ∧ rs.toFinset = modRootFinset N m := by
  dsimp [certifiedModRoots] at hcert
  cases hdiv : hasDivisorInList m nonRes with
  | true =>
    rw [hdiv] at hcert
    injection hcert with hrs
    subst hrs
    exact ⟨List.nodup_nil, (hasDivisorInList_no_modRoot hnonRes hdiv).symm⟩
  | false =>
    rw [hdiv] at hcert
    dsimp at hcert
    cases horacle : factorScanOracle candPrimes N m 1 [] [0] with
    | inl p =>
      rw [horacle] at hcert
      dsimp at hcert
      cases hobs : checkSingleObstruction N m p with
      | false => rw [hobs] at hcert; simp at hcert
      | true =>
        rw [hobs] at hcert
        injection hcert with hrs
        subst hrs
        exact ⟨List.nodup_nil, (checkSingleObstruction_sound hsq hobs).symm⟩
    | inr pair =>
      rcases pair with ⟨factors, rsCand⟩
      rw [horacle] at hcert
      dsimp at hcert
      cases hfac : checkFactorsValid N 1 factors with
      | none => rw [hfac] at hcert; simp at hcert
      | some fpair =>
        rcases fpair with ⟨prod, expectedCard⟩
        rw [hfac] at hcert
        cases hroots : checkSortedRoots m N 0 rsCand with
        | none => rw [hroots] at hcert; simp at hcert
        | some actualCard =>
          rw [hroots] at hcert
          dsimp at hcert
          cases hmatch : (Nat.beq prod m && Nat.beq actualCard expectedCard) with
          | false => rw [hmatch] at hcert; simp at hcert
          | true =>
            rw [hmatch] at hcert
            have hrs : rsCand = rs := Option.some.inj hcert
            rcases Bool.and_eq_true_iff.mp hmatch with ⟨hprod_b, hcard_b⟩
            have hprod : prod = m := Nat.eq_of_beq_eq_true hprod_b
            have hcard_eq : actualCard = expectedCard := Nat.eq_of_beq_eq_true hcard_b
            have ⟨_, hbound⟩ := checkFactorsValid_sound factors 1 prod expectedCard hfac
            rw [hprod] at hbound
            have ⟨hlen, hmem, hnodup⟩ := checkSortedRoots_sound rsCand 0 actualCard hroots
            rw [hrs] at hlen hmem hnodup
            refine ⟨hnodup, ?_⟩
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              exact (hmem x (List.mem_toFinset.mp hx)).2
            · rw [List.card_toFinset, List.dedup_eq_self.mpr hnodup, hlen, hcard_eq]
              exact hbound

/-! ## Section 5: Exact Lift Bijections and Certified Form Class-Number Evaluators -/

/-- Fail-closed list counter for a verified `Option Bool` predicate on a duplicate-free list. -/
def countListOpt (check : ℕ → Option Bool) : List ℕ → Option ℕ
  | [] => some 0
  | r :: tail =>
    match check r, countListOpt check tail with
    | some b, some k => some (if b then (k + 1) else k)
    | _, _ => none

theorem countListOpt_sound
    {check : ℕ → Option Bool} (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ (rs : List ℕ) (cnt : ℕ),
      (∀ r ∈ rs, ∀ b : Bool, check r = some b → (b = true ↔ Q r)) →
      rs.Nodup →
      countListOpt check rs = some cnt →
      (rs.toFinset.filter Q).card = cnt
  | [], cnt, _, _, h => by
    dsimp [countListOpt] at h
    have hcnt : 0 = cnt := Option.some.inj h
    simp [← hcnt]
  | r :: tail, cnt, hcheck, hnodup, h => by
    dsimp [countListOpt] at h
    rcases List.nodup_cons.mp hnodup with ⟨hr_not, hnodup_tail⟩
    cases hcr : check r with
    | none => rw [hcr] at h; simp at h
    | some b =>
      rw [hcr] at h
      cases hct : countListOpt check tail with
      | none => rw [hct] at h; simp at h
      | some k =>
        rw [hct] at h
        injection h with hcnt
        have ih := countListOpt_sound Q tail k
          (fun x hx b' hb' => hcheck x (List.mem_cons_of_mem r hx) b' hb')
          hnodup_tail hct
        have hiff := hcheck r (List.mem_cons_self) b hcr
        rw [List.toFinset_cons, Finset.filter_insert]
        cases b with
        | false =>
          have hnotQ : ¬ Q r := fun hq => by simpa using hiff.mpr hq
          simp only [hnotQ, ↓reduceIte, ih]
          simpa using hcnt
        | true =>
          have hQ : Q r := hiff.mp rfl
          simp only [hQ, ↓reduceIte]; rw [Finset.card_insert_of_notMem, ih]
          · dsimp at hcnt; omega
          · intro hmem
            rw [Finset.mem_filter, List.mem_toFinset] at hmem
            exact hr_not hmem.1

/-- Canonical odd lift in `(-a, a]` of a residue `r ∈ [0, a)` for odd `a ≥ 1`. -/
def oddLiftInt (a r : ℕ) : ℤ :=
  if r = 0 then (a : ℤ) else if r % 2 = 1 then (r : ℤ) else (r : ℤ) - (a : ℤ)

/-- Canonical balanced lift in `(-a/2, a/2]` of a residue `r ∈ [0, a)` for odd `a ≥ 1`. -/
def halfLiftInt (a r : ℕ) : ℤ :=
  if 2 * r ≤ a then (r : ℤ) else (r : ℤ) - (a : ℤ)

private theorem oddLiftInt_props {a r : ℕ} (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1) (hr : r < a) :
    -(a : ℤ) < oddLiftInt a r ∧
    oddLiftInt a r ≤ (a : ℤ) ∧
    oddLiftInt a r % 2 = 1 ∧
    oddLiftInt a r % (a : ℤ) = (r : ℤ) := by
  dsimp [oddLiftInt]
  split_ifs with hr0 hrodd
  · subst hr0
    exact ⟨by omega, le_refl _, by omega, Int.emod_self⟩
  · exact ⟨by omega, by omega, by omega, Int.emod_eq_of_lt (by omega) (by omega)⟩
  · refine ⟨by omega, by omega, by omega, ?_⟩
    have hid : (r : ℤ) - (a : ℤ) = (r : ℤ) + (a : ℤ) * (-1) := by ring
    rw [hid, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem oddLiftInt_eq_of_mem {a : ℕ} {b : ℤ}
    (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1)
    (hb_lo : -(a : ℤ) < b) (hb_hi : b ≤ (a : ℤ)) (hb_odd : b % 2 = 1) :
    oddLiftInt a (b % (a : ℤ)).toNat = b := by
  have ha_z : (0 : ℤ) < (a : ℤ) := by omega
  set r : ℕ := (b % (a : ℤ)).toNat
  have hr_nonneg : 0 ≤ b % (a : ℤ) := Int.emod_nonneg b (by omega)
  have hr_lt_z : b % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos b ha_z
  have hr_cast : (r : ℤ) = b % (a : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < a := by omega
  set b' := oddLiftInt a r
  have ⟨hb'_lo, hb'_hi, hb'_odd, hb'_mod⟩ := oddLiftInt_props ha_pos ha_odd hr_lt
  have hdiv₁ := Int.mul_ediv_add_emod b (a : ℤ)
  have hdiv₂ := Int.mul_ediv_add_emod b' (a : ℤ)
  rw [← hr_cast] at hdiv₁
  rw [hb'_mod] at hdiv₂
  set q := b / (a : ℤ) - b' / (a : ℤ)
  have hdiff : b - b' = (a : ℤ) * q := by
    dsimp [q]; linarith
  have hq_even : q % 2 = 0 := by
    have hm := congrArg (· % 2) hdiff
    have ha2 : (a : ℤ) % 2 = 1 := by omega
    rw [Int.mul_emod, ha2, one_mul, Int.emod_emod] at hm
    omega
  set k := q / 2
  have hq_2k : q = 2 * k := by omega
  rw [hq_2k] at hdiff
  have hk0 : k = 0 := by
    have h1 : -2 * (a : ℤ) < 2 * (a : ℤ) * k := by linarith
    have h2 : 2 * (a : ℤ) * k < 2 * (a : ℤ) := by linarith
    have hk_gt : -1 < k := by nlinarith
    have hk_lt : k < 1 := by nlinarith
    omega
  linarith [show 2 * (a : ℤ) * (0 : ℤ) = 0 from mul_zero _, hk0 ▸ hdiff]

private theorem halfLiftInt_props {a r : ℕ} (ha_pos : 1 ≤ a) (_ : a % 2 = 1) (hr : r < a) :
    -(a : ℤ) < 2 * halfLiftInt a r ∧
    2 * halfLiftInt a r ≤ (a : ℤ) ∧
    halfLiftInt a r % (a : ℤ) = (r : ℤ) := by
  dsimp [halfLiftInt]
  split_ifs with h2
  · exact ⟨by omega, by omega, Int.emod_eq_of_lt (by omega) (by omega)⟩
  · refine ⟨by omega, by omega, ?_⟩
    have hid : (r : ℤ) - (a : ℤ) = (r : ℤ) + (a : ℤ) * (-1) := by ring
    rw [hid, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem halfLiftInt_eq_of_mem {a : ℕ} {b' : ℤ}
    (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1)
    (hb_lo : -(a : ℤ) < 2 * b') (hb_hi : 2 * b' ≤ (a : ℤ)) :
    halfLiftInt a (b' % (a : ℤ)).toNat = b' := by
  have ha_z : (0 : ℤ) < (a : ℤ) := by omega
  set r : ℕ := (b' % (a : ℤ)).toNat
  have hr_nonneg : 0 ≤ b' % (a : ℤ) := Int.emod_nonneg b' (by omega)
  have hr_lt_z : b' % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos b' ha_z
  have hr_cast : (r : ℤ) = b' % (a : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < a := by omega
  set h' := halfLiftInt a r
  have ⟨hh'_lo, hh'_hi, hh'_mod⟩ := halfLiftInt_props ha_pos ha_odd hr_lt
  have hdiv₁ := Int.mul_ediv_add_emod b' (a : ℤ)
  have hdiv₂ := Int.mul_ediv_add_emod h' (a : ℤ)
  rw [← hr_cast] at hdiv₁
  rw [hh'_mod] at hdiv₂
  set q := b' / (a : ℤ) - h' / (a : ℤ)
  have hdiff : b' - h' = (a : ℤ) * q := by
    dsimp [q]; linarith
  have hq0 : q = 0 := by
    have h1 : -2 * (a : ℤ) < 2 * ((a : ℤ) * q) := by linarith
    have h2 : 2 * ((a : ℤ) * q) < 2 * (a : ℤ) := by linarith
    have hq_gt : -1 < q := by nlinarith
    have hq_lt : q < 1 := by nlinarith
    omega
  linarith [show (a : ℤ) * (0 : ℤ) = 0 from mul_zero _, hq0 ▸ hdiff]

/-- Pure-`ℕ` fail-closed check of the Gauss reduction & primitivity conditions for `D = -n`
(`n % 8 = 3`), odd `a ≥ 1`, and modular root `r ∈ modRootFinset n a`. -/
def checkRoot3Mod8Opt (n a r : ℕ) : Option Bool :=
  let rZero := Nat.beq r 0
  let rOdd := Nat.beq ((r % 2)) 1
  let isNeg := match rZero with
    | true => false
    | false => match rOdd with | true => false | false => true
  let absB := match rZero with
    | true => a
    | false => match rOdd with | true => r | false => a - r
  let cNat := (absB * absB + n) / (4 * a)
  match gcdOpt 24 absB cNat with
  | none => none
  | some gbc =>
    match gcdOpt 24 a gbc with
    | none => none
    | some gabc =>
      some (Nat.ble a cNat &&
            (match Nat.beq a cNat with | true => !isNeg | false => true) &&
            Nat.beq gabc 1)

/-- Certified reduced-form count at slice `a` for `D = -n` (`Squarefree n`, `n % 8 = 3`). -/
def certifiedCountSlice3Mod8 (nonRes candPrimes : List ℕ) (n a : ℕ) : Option ℕ :=
  match Nat.beq ((a % 2)) 0 with
  | true => some 0
  | false =>
    match certifiedModRoots nonRes candPrimes n a with
    | none => none
    | some rs => countListOpt (checkRoot3Mod8Opt n a) rs

theorem certifiedCountSlice3Mod8_sound
    {nonRes candPrimes : List ℕ} {n a cnt : ℕ}
    (hsq : Squarefree n) (hn8 : n % 8 = 3) (hnonRes : checkNonResList n nonRes = true)
    (ha_pos : 1 ≤ a)
    (hcert : certifiedCountSlice3Mod8 nonRes candPrimes n a = some cnt) :
    (reducedFormsForA (-(n : ℤ)) a).card = cnt := by
  rw [card_reducedFormsForA_eq_filter]
  dsimp [certifiedCountSlice3Mod8] at hcert
  cases hev : Nat.beq (a % 2) 0 with
  | true =>
    rw [hev] at hcert
    injection hcert with hcnt
    subst hcnt
    have ha_ev : a % 2 = 0 := Nat.eq_of_beq_eq_true hev
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    rw [Finset.mem_filter] at hb
    rcases hb.2.1 with ⟨k, hk⟩
    have h8a : (8 : ℤ) ∣ (4 * (a : ℤ)) := ⟨(a / 2 : ℕ), by omega⟩
    have h8sum : (8 : ℤ) ∣ (b ^ 2 - -(n : ℤ)) := dvd_trans h8a ⟨k, hk⟩
    have hmod8 : (b ^ 2 + (n : ℤ)) % 8 = 0 := by
      have : b ^ 2 - -(n : ℤ) = b ^ 2 + (n : ℤ) := by ring
      rw [← this]
      exact Int.emod_eq_zero_of_dvd h8sum
    have hn8_z : (n : ℤ) % 8 = 3 := by omega
    have hsq8 : (b ^ 2 + (n : ℤ)) % 8 = (((b % 8) * (b % 8)) % 8 + 3) % 8 := by
      rw [sq, Int.add_emod, Int.mul_emod, hn8_z]
    rw [hsq8] at hmod8
    have hr8 : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨
               b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
    rcases hr8 with h | h | h | h | h | h | h | h <;> rw [h] at hmod8 <;> norm_num at hmod8
  | false =>
    rw [hev] at hcert
    have ha_odd : a % 2 = 1 := by
      have : a % 2 ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at hev; cases hev
      omega
    cases hmr : certifiedModRoots nonRes candPrimes n a with
    | none => rw [hmr] at hcert; simp at hcert
    | some rs =>
      rw [hmr] at hcert
      have ⟨hnodup, hrs_eq⟩ := certifiedModRoots_sound hsq hnonRes hmr
      let Q : ℕ → Prop := fun r =>
        let b := oddLiftInt a r
        (4 * (a : ℤ)) ∣ (b ^ 2 - -(n : ℤ)) ∧
        (a : ℤ) ≤ (b ^ 2 - -(n : ℤ)) / (4 * (a : ℤ)) ∧
        ((a : ℤ) = (b ^ 2 - -(n : ℤ)) / (4 * (a : ℤ)) → 0 ≤ b) ∧
        Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - -(n : ℤ)) / (4 * (a : ℤ))).natAbs) = 1
      -- First prove the filter cardinality equals ((modRootFinset n a).filter Q).card via Finset.card_bij
      have hbij :
          ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b =>
            (4 * (a : ℤ)) ∣ (b ^ 2 - -(n : ℤ)) ∧
            (a : ℤ) ≤ (b ^ 2 - -(n : ℤ)) / (4 * (a : ℤ)) ∧
            ((a : ℤ) = (b ^ 2 - -(n : ℤ)) / (4 * (a : ℤ)) → 0 ≤ b) ∧
            Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - -(n : ℤ)) / (4 * (a : ℤ))).natAbs) = 1)).card =
          ((modRootFinset n a).filter Q).card := by
        symm
        refine Finset.card_bij (fun r _ => oddLiftInt a r) ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range] at hr
          rcases hr with ⟨⟨hr_lt, _⟩, hQ⟩
          have ⟨hlo, hhi, _, _⟩ := oddLiftInt_props ha_pos ha_odd hr_lt
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨hlo, hhi⟩, hQ⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          have h1 := (oddLiftInt_props ha_pos ha_odd hr₁.1.1).2.2.2
          have h2 := (oddLiftInt_props ha_pos ha_odd hr₂.1.1).2.2.2
          rw [heq] at h1
          exact Int.ofNat.inj (h1.symm.trans h2)
        · intro b hb
          rw [Finset.mem_filter, Finset.mem_Ioc] at hb
          rcases hb with ⟨⟨hb_lo, hb_hi⟩, hdvd4a, hrest⟩
          have hb_odd : b % 2 = 1 := by
            have h4 : (4 : ℤ) ∣ (b ^ 2 + (n : ℤ)) := by
              have : b ^ 2 - -(n : ℤ) = b ^ 2 + (n : ℤ) := by ring
              rw [← this]
              exact dvd_trans ⟨(a : ℤ), by ring⟩ hdvd4a
            have hm4 := Int.emod_eq_zero_of_dvd h4
            have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases hb2 with hb0 | hb1
            · have : (b ^ 2 + (n : ℤ)) % 4 = 3 := by
                have hb_ev : b = 2 * (b / 2) := by omega
                have hbsq : b ^ 2 = 4 * ((b / 2) ^ 2) := by
                  calc b ^ 2 = (2 * (b / 2)) ^ 2 := by rw [← hb_ev]
                  _ = 4 * ((b / 2) ^ 2) := by ring
                omega
              omega
            · exact hb1
          let r := (b % (a : ℤ)).toNat
          have ha_z : (0 : ℤ) < (a : ℤ) := by omega
          have hr_nonneg : 0 ≤ b % (a : ℤ) := Int.emod_nonneg b (by omega)
          have hr_lt_z : b % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos b ha_z
          have hr_cast : (r : ℤ) = b % (a : ℤ) := Int.toNat_of_nonneg hr_nonneg
          have hr_lt : r < a := by omega
          have hlift : oddLiftInt a r = b := oddLiftInt_eq_of_mem ha_pos ha_odd hb_lo hb_hi hb_odd
          have hr_dvd : a ∣ (r * r + n) := by
            have ha_dvd : (a : ℤ) ∣ (b ^ 2 + (n : ℤ)) := by
              have : b ^ 2 - -(n : ℤ) = b ^ 2 + (n : ℤ) := by ring
              rw [← this]
              exact dvd_trans ⟨4, by ring⟩ hdvd4a
            have hmod0 : ((r : ℤ) * (r : ℤ) + (n : ℤ)) % (a : ℤ) = 0 := by
              rw [hr_cast, Int.add_emod, Int.mul_emod (b % (a : ℤ)), Int.emod_emod,
                ← Int.mul_emod, ← sq, ← Int.add_emod]
              exact Int.emod_eq_zero_of_dvd ha_dvd
            exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero (by exact_mod_cast hmod0))
          refine ⟨r, ?_, hlift⟩
          rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨hr_lt, hr_dvd⟩, ?_⟩
          dsimp [Q]
          rw [hlift]
          exact ⟨hdvd4a, hrest⟩
      dsimp at hcert
      rw [hbij, ← hrs_eq]
      refine countListOpt_sound Q rs cnt ?_ hnodup hcert
      intro r hr_in flag hflag
      have hr_mod : r ∈ modRootFinset n a := by
        rw [← hrs_eq]
        exact List.mem_toFinset.mpr hr_in
      rw [modRootFinset, Finset.mem_filter, Finset.mem_range] at hr_mod
      rcases hr_mod with ⟨hr_lt, hr_dvd⟩
      let rZero := Nat.beq r 0
      let rOdd := Nat.beq (r % 2) 1
      let isNeg := match rZero with
        | true => false
        | false => match rOdd with | true => false | false => true
      let absB := match rZero with
        | true => a
        | false => match rOdd with | true => r | false => a - r
      let cNat := (absB * absB + n) / (4 * a)
      change (match gcdOpt 24 absB cNat with
        | none => none
        | some gbc =>
          match gcdOpt 24 a gbc with
          | none => none
          | some gabc =>
            some ((Nat.ble a cNat &&
              (match Nat.beq a cNat with | true => !isNeg | false => true)) &&
              Nat.beq gabc 1)) = some flag at hflag
      cases hg₁ : gcdOpt 24 absB cNat with
      | none => rw [hg₁] at hflag; simp at hflag
      | some gbc =>
        rw [hg₁] at hflag
        dsimp only at hflag
        have hgbc : Nat.gcd absB cNat = gbc := gcdOpt_sound 24 absB cNat gbc hg₁
        cases hg₂ : gcdOpt 24 a gbc with
        | none => rw [hg₂] at hflag; simp at hflag
        | some gabc =>
          rw [hg₂] at hflag
          dsimp only at hflag
          have hgabc : Nat.gcd a gbc = gabc := gcdOpt_sound 24 a gbc gabc hg₂
          injection hflag with hflag_eq
          subst hflag_eq
          have hb_props :
              (oddLiftInt a r).natAbs = absB ∧
              (oddLiftInt a r) ^ 2 = ((absB * absB : ℕ) : ℤ) ∧
              (0 ≤ oddLiftInt a r ↔ isNeg = false) ∧
              absB % 2 = 1 ∧
              a ∣ (absB * absB + n) := by
            by_cases hr0 : r = 0
            · subst hr0
              have ho : oddLiftInt a 0 = (a : ℤ) := by simp [oddLiftInt]
              have hab : absB = a := rfl
              have his : isNeg = false := rfl
              rw [ho, hab, his]
              refine ⟨Int.natAbs_natCast a, by push_cast; ring,
                ⟨fun _ => rfl, fun _ => by omega⟩, ha_odd, ?_⟩
              rcases hr_dvd with ⟨k, hk⟩
              simp only [Nat.mul_zero, Nat.zero_add] at hk
              exact ⟨a + k, by rw [hk]; ring⟩
            · have hr0_b : rZero = false := beq_eq_false_iff_ne.mpr hr0
              by_cases hro : r % 2 = 1
              · have hro_b : rOdd = true := Nat.beq_eq.mpr hro
                have ho : oddLiftInt a r = (r : ℤ) := by simp [oddLiftInt, hr0, hro]
                have hab : absB = r := by dsimp [absB]; rw [hr0_b, hro_b]
                have his : isNeg = false := by dsimp [isNeg]; rw [hr0_b, hro_b]
                rw [ho, hab, his]
                refine ⟨Int.natAbs_natCast r, by push_cast; ring,
                  ⟨fun _ => rfl, fun _ => by omega⟩, hro, hr_dvd⟩
              · have hro_ne : r % 2 ≠ 1 := hro
                have hro_b : rOdd = false := beq_eq_false_iff_ne.mpr hro_ne
                have ho : oddLiftInt a r = (r : ℤ) - (a : ℤ) := by simp [oddLiftInt, hr0, hro]
                have hab : absB = a - r := by dsimp [absB]; rw [hr0_b, hro_b]
                have his : isNeg = true := by dsimp [isNeg]; rw [hr0_b, hro_b]
                rw [ho, hab, his]
                have hneg_eq : (r : ℤ) - (a : ℤ) = -((a - r : ℕ) : ℤ) := by omega
                refine ⟨by rw [hneg_eq, Int.natAbs_neg, Int.natAbs_natCast],
                  by rw [hneg_eq]; push_cast; ring,
                  ⟨fun hge => by omega, fun hf => by cases hf⟩, by omega, ?_⟩
                have hcast_dvd : (a : ℤ) ∣ (((a - r) * (a - r) + n : ℕ) : ℤ) := by
                  have h1 : (a : ℤ) ∣ ((r * r + n : ℕ) : ℤ) := by exact_mod_cast hr_dvd
                  rcases h1 with ⟨k, hk⟩
                  refine ⟨k + (a : ℤ) - 2 * (r : ℤ), ?_⟩
                  have hsub : ((a - r : ℕ) : ℤ) = (a : ℤ) - (r : ℤ) := by omega
                  push_cast at hk ⊢
                  rw [hsub]
                  linarith
                exact Int.ofNat_dvd.mp hcast_dvd
          rcases hb_props with ⟨habs, hbsq, hnonneg_iff, habs_odd, ha_dvd_sum⟩
          have h4_dvd_sum : 4 ∣ (absB * absB + n) := by
            have habs_mod4 : (absB * absB) % 4 = 1 := by
              have : absB = 2 * (absB / 2) + 1 := by omega
              have hsq_exp : absB * absB = 4 * ((absB / 2) * (absB / 2) + (absB / 2)) + 1 := by
                calc absB * absB = (2 * (absB / 2) + 1) * (2 * (absB / 2) + 1) := by rw [← this]
                _ = 4 * ((absB / 2) * (absB / 2) + (absB / 2)) + 1 := by ring
              omega
            exact Nat.dvd_of_mod_eq_zero (by omega)
          have hcop4a : Nat.Coprime 4 a := by
            have hcop2 : Nat.Coprime 2 a :=
              Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha_odd)
            simpa using hcop2.pow_left 2
          have h4a_dvd_nat : (4 * a) ∣ (absB * absB + n) :=
            hcop4a.mul_dvd_of_dvd_of_dvd h4_dvd_sum ha_dvd_sum
          have hsum_z : (oddLiftInt a r) ^ 2 - -(n : ℤ) = ((absB * absB + n : ℕ) : ℤ) := by
            rw [hbsq]; push_cast; ring
          have h4a_dvd_z : (4 * (a : ℤ)) ∣ ((oddLiftInt a r) ^ 2 - -(n : ℤ)) := by
            rw [hsum_z]
            exact_mod_cast h4a_dvd_nat
          have hc_eq : ((oddLiftInt a r) ^ 2 - -(n : ℤ)) / (4 * (a : ℤ)) = (cNat : ℤ) := by
            rw [hsum_z]
            have h4cast : (4 * (a : ℤ)) = ((4 * a : ℕ) : ℤ) := by push_cast; ring
            rw [h4cast]
            dsimp [cNat]
          dsimp [Q]
          rw [hc_eq, habs, Int.natAbs_natCast, hgbc, hgabc]
          constructor
          · intro htrue
            rcases Bool.and_eq_true_iff.mp htrue with ⟨h12, hg_b⟩
            rcases Bool.and_eq_true_iff.mp h12 with ⟨hle_b, heq_b⟩
            have hle_n : a ≤ cNat := Nat.le_of_ble_eq_true hle_b
            have hg1 : gabc = 1 := Nat.eq_of_beq_eq_true hg_b
            refine ⟨h4a_dvd_z, by exact_mod_cast hle_n, ?_, hg1⟩
            intro hac_z
            have hac : a = cNat := Int.ofNat.inj hac_z
            rw [Nat.beq_eq.mpr hac] at heq_b
            have his_f : isNeg = false := by revert heq_b; cases isNeg <;> decide
            exact hnonneg_iff.mpr his_f
          · rintro ⟨_, hle_z, heq_imp, hg1⟩
            have hle_n : a ≤ cNat := Int.ofNat_le.mp hle_z
            rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
            refine ⟨⟨Nat.ble_eq.mpr hle_n, ?_⟩, Nat.beq_eq.mpr hg1⟩
            cases hac_b : Nat.beq a cNat with
            | false => rfl
            | true =>
              have hac : (a : ℤ) = (cNat : ℤ) :=
                congrArg Nat.cast (Nat.eq_of_beq_eq_true hac_b)
              have his_f : isNeg = false := hnonneg_iff.mp (heq_imp hac)
              rw [his_f]; rfl

/-- Pure-`ℕ` fail-closed check for `D = -4 P` (`P % 4 = 1`) at odd `a ≥ 1` with `b = 2 * halfLiftInt a r`. -/
def checkRoot1Mod4OddAOpt (P a r : ℕ) : Option Bool :=
  let leHalf := Nat.ble (2 * r) a
  let isNeg := !leHalf
  let absBPrime := match leHalf with | true => r | false => a - r
  let absB := 2 * absBPrime
  let cNat := (absBPrime * absBPrime + P) / a
  match gcdOpt 24 absB cNat with
  | none => none
  | some gbc =>
    match gcdOpt 24 a gbc with
    | none => none
    | some gabc =>
      some (Nat.ble a cNat &&
            (match Nat.beq a cNat with | true => !isNeg | false => true) &&
            Nat.beq gabc 1)

/-- Pure-`ℕ` fail-closed check for `D = -4 P` (`P % 4 = 1`) at `a = 2 m` (`m` odd) with
`b = 2 * oddLiftInt m r`. -/
def checkRoot1Mod4TwiceOddOpt (P m r : ℕ) : Option Bool :=
  let a := 2 * m
  let rZero := Nat.beq r 0
  let rOdd := Nat.beq (r % 2) 1
  let isNeg := match rZero with
    | true => false
    | false => match rOdd with | true => false | false => true
  let absBPrime := match rZero with
    | true => m
    | false => match rOdd with | true => r | false => m - r
  let absB := 2 * absBPrime
  let cNat := (absBPrime * absBPrime + P) / a
  match gcdOpt 24 absB cNat with
  | none => none
  | some gbc =>
    match gcdOpt 24 a gbc with
    | none => none
    | some gabc =>
      some (Nat.ble a cNat &&
            (match Nat.beq a cNat with | true => !isNeg | false => true) &&
            Nat.beq gabc 1)

/-- Certified reduced-form count at slice `a` for `D = -4 P` (`Squarefree P`, `P % 4 = 1`). -/
def certifiedCountSlice1Mod4 (nonRes candPrimes : List ℕ) (P a : ℕ) : Option ℕ :=
  match Nat.beq ((a % 4)) 0 with
  | true => some 0
  | false =>
    match Nat.beq ((a % 2)) 1 with
    | true =>
      match certifiedModRoots nonRes candPrimes P a with
      | none => none
      | some rs => countListOpt (checkRoot1Mod4OddAOpt P a) rs
    | false =>
      let m := (a / 2)
      match certifiedModRoots nonRes candPrimes P m with
      | none => none
      | some rs => countListOpt (checkRoot1Mod4TwiceOddOpt P m) rs

theorem certifiedCountSlice1Mod4_sound
    {nonRes candPrimes : List ℕ} {P a cnt : ℕ}
    (hsq : Squarefree P) (hP4 : P % 4 = 1) (hnonRes : checkNonResList P nonRes = true)
    (ha_pos : 1 ≤ a)
    (hcert : certifiedCountSlice1Mod4 nonRes candPrimes P a = some cnt) :
    (reducedFormsForA (-4 * (P : ℤ)) a).card = cnt := by
  rw [card_reducedFormsForA_eq_filter]
  dsimp [certifiedCountSlice1Mod4] at hcert
  cases hmod4 : Nat.beq (a % 4) 0 with
  | true =>
    rw [hmod4] at hcert
    injection hcert with hcnt
    subst hcnt
    have ha4 : a % 4 = 0 := Nat.eq_of_beq_eq_true hmod4
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    rw [Finset.mem_filter] at hb
    have hdvd4a := hb.2.1
    have h4_b2 : (4 : ℤ) ∣ b ^ 2 := by
      have : b ^ 2 - (-4 * (P : ℤ)) = b ^ 2 + 4 * (P : ℤ) := by ring
      rw [this] at hdvd4a
      have h4 : (4 : ℤ) ∣ (b ^ 2 + 4 * (P : ℤ)) := dvd_trans ⟨(a : ℤ), by ring⟩ hdvd4a
      exact (Int.dvd_add_left ⟨(P : ℤ), rfl⟩).mp h4
    have hb_ev : b % 2 = 0 := by
      have hm := Int.emod_eq_zero_of_dvd h4_b2
      have : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases this with h0 | h1
      · exact h0
      · have hbo : b = 2 * (b / 2) + 1 := by omega
        have hbs : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by
          calc b ^ 2 = (2 * (b / 2) + 1) ^ 2 := by rw [← hbo]
          _ = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by ring
        omega
    let b' := b / 2
    have hb_eq : b = 2 * b' := by omega
    have ha_dvd : (a : ℤ) ∣ (b' ^ 2 + (P : ℤ)) := by
      have hid : b ^ 2 - (-4 * (P : ℤ)) = 4 * (b' ^ 2 + (P : ℤ)) := by
        rw [hb_eq]; ring
      rw [hid, show (4 * (a : ℤ)) = 4 * (a : ℤ) from rfl] at hdvd4a
      exact (Int.mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd4a
    have h4_a : (4 : ℤ) ∣ (a : ℤ) := ⟨(a / 4 : ℕ), by omega⟩
    have h4_bp : (4 : ℤ) ∣ (b' ^ 2 + (P : ℤ)) := dvd_trans h4_a ha_dvd
    have hm4 := Int.emod_eq_zero_of_dvd h4_bp
    have hP4_z : (P : ℤ) % 4 = 1 := by omega
    have hsq4 : (b' ^ 2 + (P : ℤ)) % 4 = (((b' % 4) * (b' % 4)) % 4 + 1) % 4 := by
      rw [sq, Int.add_emod, Int.mul_emod, hP4_z]
    rw [hsq4] at hm4
    have hr4 : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
    rcases hr4 with h | h | h | h <;> rw [h] at hm4 <;> norm_num at hm4
  | false =>
    rw [hmod4] at hcert
    have ha4_ne : a % 4 ≠ 0 := fun h0 => by rw [Nat.beq_eq.mpr h0] at hmod4; cases hmod4
    cases hmod2 : Nat.beq (a % 2) 1 with
    | true =>
      rw [hmod2] at hcert
      have ha_odd : a % 2 = 1 := Nat.eq_of_beq_eq_true hmod2
      cases hmr : certifiedModRoots nonRes candPrimes P a with
      | none => rw [hmr] at hcert; simp at hcert
      | some rs =>
        rw [hmr] at hcert
        have ⟨hnodup, hrs_eq⟩ := certifiedModRoots_sound hsq hnonRes hmr
        let Q : ℕ → Prop := fun r =>
          let b := 2 * halfLiftInt a r
          (4 * (a : ℤ)) ∣ (b ^ 2 - (-4 * (P : ℤ))) ∧
          (a : ℤ) ≤ (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) ∧
          ((a : ℤ) = (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) → 0 ≤ b) ∧
          Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ))).natAbs) = 1
        have hbij :
            ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b =>
              (4 * (a : ℤ)) ∣ (b ^ 2 - (-4 * (P : ℤ))) ∧
              (a : ℤ) ≤ (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) ∧
              ((a : ℤ) = (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) → 0 ≤ b) ∧
              Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ))).natAbs) = 1)).card =
            ((modRootFinset P a).filter Q).card := by
          symm
          refine Finset.card_bij (fun r _ => 2 * halfLiftInt a r) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range] at hr
            rcases hr with ⟨⟨hr_lt, _⟩, hQ⟩
            have ⟨hlo, hhi, _⟩ := halfLiftInt_props ha_pos ha_odd hr_lt
            rw [Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨hlo, hhi⟩, hQ⟩
          · intro r₁ hr₁ r₂ hr₂ heq
            rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
            have hhalf_eq : halfLiftInt a r₁ = halfLiftInt a r₂ := by omega
            have h1 := (halfLiftInt_props ha_pos ha_odd hr₁.1.1).2.2
            have h2 := (halfLiftInt_props ha_pos ha_odd hr₂.1.1).2.2
            rw [hhalf_eq] at h1
            exact Int.ofNat.inj (h1.symm.trans h2)
          · intro b hb
            rw [Finset.mem_filter, Finset.mem_Ioc] at hb
            rcases hb with ⟨⟨hb_lo, hb_hi⟩, hdvd4a, hrest⟩
            have hb_ev : b % 2 = 0 := by
              have h4 : (4 : ℤ) ∣ (b ^ 2 + 4 * (P : ℤ)) := by
                have : b ^ 2 - (-4 * (P : ℤ)) = b ^ 2 + 4 * (P : ℤ) := by ring
                rw [← this]
                exact dvd_trans ⟨(a : ℤ), by ring⟩ hdvd4a
              have h4_b2 : (4 : ℤ) ∣ b ^ 2 := (Int.dvd_add_left ⟨(P : ℤ), rfl⟩).mp h4
              have hm := Int.emod_eq_zero_of_dvd h4_b2
              have : b % 2 = 0 ∨ b % 2 = 1 := by omega
              rcases this with h0 | h1
              · exact h0
              · have hbo : b = 2 * (b / 2) + 1 := by omega
                have hbs : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by
                  calc b ^ 2 = (2 * (b / 2) + 1) ^ 2 := by rw [← hbo]
                  _ = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by ring
                omega
            let b' := b / 2
            have hb_eq : b = 2 * b' := by omega
            let r := (b' % (a : ℤ)).toNat
            have ha_z : (0 : ℤ) < (a : ℤ) := by omega
            have hr_nonneg : 0 ≤ b' % (a : ℤ) := Int.emod_nonneg b' (by omega)
            have hr_lt_z : b' % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos b' ha_z
            have hr_cast : (r : ℤ) = b' % (a : ℤ) := Int.toNat_of_nonneg hr_nonneg
            have hr_lt : r < a := by omega
            have hlift' : halfLiftInt a r = b' :=
              halfLiftInt_eq_of_mem ha_pos ha_odd (by omega) (by omega)
            have hlift : 2 * halfLiftInt a r = b := by rw [hlift', ← hb_eq]
            have hr_dvd : a ∣ (r * r + P) := by
              have ha_dvd : (a : ℤ) ∣ (b' ^ 2 + (P : ℤ)) := by
                have hid : b ^ 2 - (-4 * (P : ℤ)) = 4 * (b' ^ 2 + (P : ℤ)) := by
                  rw [hb_eq]; ring
                rw [hid] at hdvd4a
                exact (Int.mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd4a
              have hmod0 : ((r : ℤ) * (r : ℤ) + (P : ℤ)) % (a : ℤ) = 0 := by
                rw [hr_cast, Int.add_emod, Int.mul_emod (b' % (a : ℤ)), Int.emod_emod,
                  ← Int.mul_emod, ← sq, ← Int.add_emod]
                exact Int.emod_eq_zero_of_dvd ha_dvd
              exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero (by exact_mod_cast hmod0))
            refine ⟨r, ?_, hlift⟩
            rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range]
            refine ⟨⟨hr_lt, hr_dvd⟩, ?_⟩
            dsimp [Q]
            rw [hlift]
            exact ⟨hdvd4a, hrest⟩
        dsimp at hcert
        rw [hbij, ← hrs_eq]
        refine countListOpt_sound Q rs cnt ?_ hnodup hcert
        intro r hr_in flag hflag
        have hr_mod : r ∈ modRootFinset P a := by
          rw [← hrs_eq]; exact List.mem_toFinset.mpr hr_in
        rw [modRootFinset, Finset.mem_filter, Finset.mem_range] at hr_mod
        rcases hr_mod with ⟨hr_lt, hr_dvd⟩
        let leHalf := Nat.ble (2 * r) a
        let isNeg := !leHalf
        let absBPrime := match leHalf with | true => r | false => a - r
        let absB := 2 * absBPrime
        let cNat := (absBPrime * absBPrime + P) / a
        change (match gcdOpt 24 absB cNat with
          | none => none
          | some gbc =>
            match gcdOpt 24 a gbc with
            | none => none
            | some gabc =>
              some ((Nat.ble a cNat &&
                (match Nat.beq a cNat with | true => !isNeg | false => true)) &&
                Nat.beq gabc 1)) = some flag at hflag
        cases hg₁ : gcdOpt 24 absB cNat with
        | none => rw [hg₁] at hflag; simp at hflag
        | some gbc =>
          rw [hg₁] at hflag
          dsimp only at hflag
          have hgbc : Nat.gcd absB cNat = gbc := gcdOpt_sound 24 absB cNat gbc hg₁
          cases hg₂ : gcdOpt 24 a gbc with
          | none => rw [hg₂] at hflag; simp at hflag
          | some gabc =>
            rw [hg₂] at hflag
            dsimp only at hflag
            have hgabc : Nat.gcd a gbc = gabc := gcdOpt_sound 24 a gbc gabc hg₂
            injection hflag with hflag_eq
            subst hflag_eq
            have hb_props :
                (2 * halfLiftInt a r).natAbs = absB ∧
                (halfLiftInt a r) ^ 2 = ((absBPrime * absBPrime : ℕ) : ℤ) ∧
                (0 ≤ 2 * halfLiftInt a r ↔ isNeg = false) ∧
                a ∣ (absBPrime * absBPrime + P) := by
              dsimp [halfLiftInt, absB, absBPrime, isNeg, leHalf]
              by_cases h2 : 2 * r ≤ a
              · have h2_b : Nat.ble (2 * r) a = true := Nat.ble_eq.mpr h2
                simp only [h2, ↓reduceIte, h2_b]
                have h2r : 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) := by push_cast; ring
                refine ⟨by rw [h2r, Int.natAbs_natCast], by push_cast; ring,
                  ⟨fun _ => rfl, fun _ => by omega⟩, hr_dvd⟩
              · have h2_b : Nat.ble (2 * r) a = false := by
                  cases hb : Nat.ble (2 * r) a
                  · rfl
                  · exact absurd (Nat.le_of_ble_eq_true hb) h2
                simp only [h2, ↓reduceIte, h2_b]
                have hneg : 2 * ((r : ℤ) - (a : ℤ)) = -((2 * (a - r) : ℕ) : ℤ) := by omega
                have hneg1 : (r : ℤ) - (a : ℤ) = -((a - r : ℕ) : ℤ) := by omega
                refine ⟨by rw [hneg, Int.natAbs_neg, Int.natAbs_natCast],
                  by rw [hneg1]; push_cast; ring,
                  ⟨fun hge => by omega, fun hf => by cases hf⟩, ?_⟩
                have hcast_dvd : (a : ℤ) ∣ (((a - r) * (a - r) + P : ℕ) : ℤ) := by
                  have h1 : (a : ℤ) ∣ ((r * r + P : ℕ) : ℤ) := by exact_mod_cast hr_dvd
                  rcases h1 with ⟨k, hk⟩
                  refine ⟨k + (a : ℤ) - 2 * (r : ℤ), ?_⟩
                  have hsub : ((a - r : ℕ) : ℤ) = (a : ℤ) - (r : ℤ) := by omega
                  push_cast at hk ⊢; rw [hsub]; linarith
                exact Int.ofNat_dvd.mp hcast_dvd
            rcases hb_props with ⟨habs, hbsq, hnonneg_iff, ha_dvd_sum⟩
            have hsum_z : (2 * halfLiftInt a r) ^ 2 - (-4 * (P : ℤ)) =
                4 * ((absBPrime * absBPrime + P : ℕ) : ℤ) := by
              have : (2 * halfLiftInt a r) ^ 2 = 4 * (halfLiftInt a r) ^ 2 := by ring
              rw [this, hbsq]; push_cast; ring
            have h4a_dvd_z : (4 * (a : ℤ)) ∣ ((2 * halfLiftInt a r) ^ 2 - (-4 * (P : ℤ))) := by
              rw [hsum_z]
              exact mul_dvd_mul_left 4 (by exact_mod_cast ha_dvd_sum)
            have hc_eq :
                ((2 * halfLiftInt a r) ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) = (cNat : ℤ) := by
              rw [hsum_z, Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 4)]
              dsimp [cNat]
            dsimp [Q]
            rw [hc_eq, habs, Int.natAbs_natCast, hgbc, hgabc]
            constructor
            · intro htrue
              rcases Bool.and_eq_true_iff.mp htrue with ⟨h12, hg_b⟩
              rcases Bool.and_eq_true_iff.mp h12 with ⟨hle_b, heq_b⟩
              have hle_n : a ≤ cNat := Nat.le_of_ble_eq_true hle_b
              have hg1 : gabc = 1 := Nat.eq_of_beq_eq_true hg_b
              refine ⟨h4a_dvd_z, by exact_mod_cast hle_n, ?_, hg1⟩
              intro hac_z
              have hac : a = cNat := Int.ofNat.inj hac_z
              rw [Nat.beq_eq.mpr hac] at heq_b
              have his_f : isNeg = false := by revert heq_b; cases isNeg <;> decide
              exact hnonneg_iff.mpr his_f
            · rintro ⟨_, hle_z, heq_imp, hg1⟩
              have hle_n : a ≤ cNat := Int.ofNat_le.mp hle_z
              rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
              refine ⟨⟨Nat.ble_eq.mpr hle_n, ?_⟩, Nat.beq_eq.mpr hg1⟩
              cases hac_b : Nat.beq a cNat with
              | false => rfl
              | true =>
                have hac : (a : ℤ) = (cNat : ℤ) :=
                  congrArg Nat.cast (Nat.eq_of_beq_eq_true hac_b)
                have his_f : isNeg = false := hnonneg_iff.mp (heq_imp hac)
                rw [his_f]; rfl
    | false =>
      rw [hmod2] at hcert
      have ha_mod4_eq2 : a % 4 = 2 := by
        have : a % 2 ≠ 1 := fun h1 => by rw [Nat.beq_eq.mpr h1] at hmod2; cases hmod2
        omega
      let m := a / 2
      have ha_2m : a = 2 * m := by omega
      have hm_pos : 1 ≤ m := by omega
      have hm_odd : m % 2 = 1 := by omega
      cases hmr : certifiedModRoots nonRes candPrimes P m with
      | none => rw [hmr] at hcert; simp at hcert
      | some rs =>
        rw [hmr] at hcert
        have ⟨hnodup, hrs_eq⟩ := certifiedModRoots_sound hsq hnonRes hmr
        let Q : ℕ → Prop := fun r =>
          let b := 2 * oddLiftInt m r
          (4 * (a : ℤ)) ∣ (b ^ 2 - (-4 * (P : ℤ))) ∧
          (a : ℤ) ≤ (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) ∧
          ((a : ℤ) = (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) → 0 ≤ b) ∧
          Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ))).natAbs) = 1
        have hbij :
            ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter (fun b =>
              (4 * (a : ℤ)) ∣ (b ^ 2 - (-4 * (P : ℤ))) ∧
              (a : ℤ) ≤ (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) ∧
              ((a : ℤ) = (b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) → 0 ≤ b) ∧
              Nat.gcd a (Nat.gcd b.natAbs ((b ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ))).natAbs) = 1)).card =
            ((modRootFinset P m).filter Q).card := by
          symm
          refine Finset.card_bij (fun r _ => 2 * oddLiftInt m r) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range] at hr
            rcases hr with ⟨⟨hr_lt, _⟩, hQ⟩
            have ⟨hlo, hhi, _, _⟩ := oddLiftInt_props hm_pos hm_odd hr_lt
            rw [Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨by omega, by omega⟩, hQ⟩
          · intro r₁ hr₁ r₂ hr₂ heq
            rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
            have hodd_eq : oddLiftInt m r₁ = oddLiftInt m r₂ := by omega
            have h1 := (oddLiftInt_props hm_pos hm_odd hr₁.1.1).2.2.2
            have h2 := (oddLiftInt_props hm_pos hm_odd hr₂.1.1).2.2.2
            rw [hodd_eq] at h1
            exact Int.ofNat.inj (h1.symm.trans h2)
          · intro b hb
            rw [Finset.mem_filter, Finset.mem_Ioc] at hb
            rcases hb with ⟨⟨hb_lo, hb_hi⟩, hdvd4a, hrest⟩
            have hb_ev : b % 2 = 0 := by
              have h4 : (4 : ℤ) ∣ (b ^ 2 + 4 * (P : ℤ)) := by
                have : b ^ 2 - (-4 * (P : ℤ)) = b ^ 2 + 4 * (P : ℤ) := by ring
                rw [← this]
                exact dvd_trans ⟨(a : ℤ), by ring⟩ hdvd4a
              have h4_b2 : (4 : ℤ) ∣ b ^ 2 := (Int.dvd_add_left ⟨(P : ℤ), rfl⟩).mp h4
              have hm := Int.emod_eq_zero_of_dvd h4_b2
              have : b % 2 = 0 ∨ b % 2 = 1 := by omega
              rcases this with h0 | h1
              · exact h0
              · have hbo : b = 2 * (b / 2) + 1 := by omega
                have hbs : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by
                  calc b ^ 2 = (2 * (b / 2) + 1) ^ 2 := by rw [← hbo]
                  _ = 4 * ((b / 2) ^ 2 + (b / 2)) + 1 := by ring
                omega
            let b' := b / 2
            have hb_eq : b = 2 * b' := by omega
            have ha_dvd : (a : ℤ) ∣ (b' ^ 2 + (P : ℤ)) := by
              have hid : b ^ 2 - (-4 * (P : ℤ)) = 4 * (b' ^ 2 + (P : ℤ)) := by
                rw [hb_eq]; ring
              rw [hid] at hdvd4a
              exact (Int.mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd4a
            have hb'_odd : b' % 2 = 1 := by
              have h2_a : (2 : ℤ) ∣ (a : ℤ) := ⟨(m : ℤ), by omega⟩
              have h2_sum : (2 : ℤ) ∣ (b' ^ 2 + (P : ℤ)) := dvd_trans h2_a ha_dvd
              have hm2 := Int.emod_eq_zero_of_dvd h2_sum
              have : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
              rcases this with h0 | h1
              · have hb'0 : b' = 2 * (b' / 2) := by omega
                have hb's : b' ^ 2 = 2 * (2 * (b' / 2) ^ 2) := by
                  calc b' ^ 2 = (2 * (b' / 2)) ^ 2 := by rw [← hb'0]
                  _ = 2 * (2 * (b' / 2) ^ 2) := by ring
                omega
              · exact h1
            let r := (b' % (m : ℤ)).toNat
            have hm_z : (0 : ℤ) < (m : ℤ) := by omega
            have hr_nonneg : 0 ≤ b' % (m : ℤ) := Int.emod_nonneg b' (by omega)
            have hr_lt_z : b' % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos b' hm_z
            have hr_cast : (r : ℤ) = b' % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
            have hr_lt : r < m := by omega
            have hlift' : oddLiftInt m r = b' :=
              oddLiftInt_eq_of_mem hm_pos hm_odd (by omega) (by omega) hb'_odd
            have hlift : 2 * oddLiftInt m r = b := by rw [hlift', ← hb_eq]
            have hr_dvd : m ∣ (r * r + P) := by
              have hm_dvd : (m : ℤ) ∣ (b' ^ 2 + (P : ℤ)) :=
                dvd_trans ⟨2, by omega⟩ ha_dvd
              have hmod0 : ((r : ℤ) * (r : ℤ) + (P : ℤ)) % (m : ℤ) = 0 := by
                rw [hr_cast, Int.add_emod, Int.mul_emod (b' % (m : ℤ)), Int.emod_emod,
                  ← Int.mul_emod, ← sq, ← Int.add_emod]
                exact Int.emod_eq_zero_of_dvd hm_dvd
              exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero (by exact_mod_cast hmod0))
            refine ⟨r, ?_, hlift⟩
            rw [Finset.mem_filter, modRootFinset, Finset.mem_filter, Finset.mem_range]
            refine ⟨⟨hr_lt, hr_dvd⟩, ?_⟩
            dsimp [Q]
            rw [hlift]
            exact ⟨hdvd4a, hrest⟩
        dsimp at hcert
        rw [hbij, ← hrs_eq]
        refine countListOpt_sound Q rs cnt ?_ hnodup hcert
        intro r hr_in flag hflag
        have hr_mod : r ∈ modRootFinset P m := by
          rw [← hrs_eq]; exact List.mem_toFinset.mpr hr_in
        rw [modRootFinset, Finset.mem_filter, Finset.mem_range] at hr_mod
        rcases hr_mod with ⟨hr_lt, hr_dvd⟩
        have hm_def : a / 2 = m := rfl
        rw [hm_def] at hflag
        unfold checkRoot1Mod4TwiceOddOpt at hflag
        have ha_mul : 2 * m = a := ha_2m.symm
        let rZero := Nat.beq r 0
        let rOdd := Nat.beq (r % 2) 1
        let isNeg := match rZero with
          | true => false
          | false => match rOdd with | true => false | false => true
        let absBPrime := match rZero with
          | true => m
          | false => match rOdd with | true => r | false => m - r
        let absB := 2 * absBPrime
        change (match gcdOpt 24 absB ((absBPrime * absBPrime + P) / (2 * m)) with
          | none => none
          | some gbc =>
            match gcdOpt 24 (2 * m) gbc with
            | none => none
            | some gabc =>
              some ((Nat.ble (2 * m) ((absBPrime * absBPrime + P) / (2 * m)) &&
                (match Nat.beq (2 * m) ((absBPrime * absBPrime + P) / (2 * m)) with
                  | true => !isNeg | false => true)) &&
                Nat.beq gabc 1)) = some flag at hflag
        rw [ha_mul] at hflag
        let cNat := (absBPrime * absBPrime + P) / a
        cases hg₁ : gcdOpt 24 absB cNat with
        | none => rw [hg₁] at hflag; simp at hflag
        | some gbc =>
          rw [hg₁] at hflag
          dsimp only at hflag
          have hgbc : Nat.gcd absB cNat = gbc := gcdOpt_sound 24 absB cNat gbc hg₁
          cases hg₂ : gcdOpt 24 a gbc with
          | none => rw [hg₂] at hflag; simp at hflag
          | some gabc =>
            rw [hg₂] at hflag
            dsimp only at hflag
            have hgabc : Nat.gcd a gbc = gabc := gcdOpt_sound 24 a gbc gabc hg₂
            injection hflag with hflag_eq
            subst hflag_eq
            have hb_props :
                (2 * oddLiftInt m r).natAbs = absB ∧
                (oddLiftInt m r) ^ 2 = ((absBPrime * absBPrime : ℕ) : ℤ) ∧
                (0 ≤ 2 * oddLiftInt m r ↔ isNeg = false) ∧
                absBPrime % 2 = 1 ∧
                m ∣ (absBPrime * absBPrime + P) := by
              by_cases hr0 : r = 0
              · subst hr0
                have ho : oddLiftInt m 0 = (m : ℤ) := by simp [oddLiftInt]
                have habp : absBPrime = m := rfl
                have hab : absB = 2 * m := rfl
                have his : isNeg = false := rfl
                rw [ho, hab, his, habp]
                have h2m : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
                refine ⟨by rw [h2m, Int.natAbs_natCast], by push_cast; ring,
                  ⟨fun _ => rfl, fun _ => by omega⟩, hm_odd, ?_⟩
                rcases hr_dvd with ⟨k, hk⟩
                simp only [Nat.mul_zero, Nat.zero_add] at hk
                exact ⟨m + k, by rw [hk]; ring⟩
              · have hr0_b : rZero = false := beq_eq_false_iff_ne.mpr hr0
                by_cases hro : r % 2 = 1
                · have hro_b : rOdd = true := Nat.beq_eq.mpr hro
                  have ho : oddLiftInt m r = (r : ℤ) := by simp [oddLiftInt, hr0, hro]
                  have habp : absBPrime = r := by dsimp [absBPrime]; rw [hr0_b, hro_b]
                  have hab : absB = 2 * r := by dsimp [absB]; rw [habp]
                  have his : isNeg = false := by dsimp [isNeg]; rw [hr0_b, hro_b]
                  rw [ho, hab, his, habp]
                  have h2r : 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) := by push_cast; ring
                  refine ⟨by rw [h2r, Int.natAbs_natCast], by push_cast; ring,
                    ⟨fun _ => rfl, fun _ => by omega⟩, hro, hr_dvd⟩
                · have hro_ne : r % 2 ≠ 1 := hro
                  have hro_b : rOdd = false := beq_eq_false_iff_ne.mpr hro_ne
                  have ho : oddLiftInt m r = (r : ℤ) - (m : ℤ) := by simp [oddLiftInt, hr0, hro]
                  have habp : absBPrime = m - r := by dsimp [absBPrime]; rw [hr0_b, hro_b]
                  have hab : absB = 2 * (m - r) := by dsimp [absB]; rw [habp]
                  have his : isNeg = true := by dsimp [isNeg]; rw [hr0_b, hro_b]
                  rw [ho, hab, his, habp]
                  have hneg : 2 * ((r : ℤ) - (m : ℤ)) = -((2 * (m - r) : ℕ) : ℤ) := by omega
                  have hneg1 : (r : ℤ) - (m : ℤ) = -((m - r : ℕ) : ℤ) := by omega
                  refine ⟨by rw [hneg, Int.natAbs_neg, Int.natAbs_natCast],
                    by rw [hneg1]; push_cast; ring,
                    ⟨fun hge => by omega, fun hf => by cases hf⟩, by omega, ?_⟩
                  have hcast_dvd : (m : ℤ) ∣ (((m - r) * (m - r) + P : ℕ) : ℤ) := by
                    have h1 : (m : ℤ) ∣ ((r * r + P : ℕ) : ℤ) := by exact_mod_cast hr_dvd
                    rcases h1 with ⟨k, hk⟩
                    refine ⟨k + (m : ℤ) - 2 * (r : ℤ), ?_⟩
                    have hsub : ((m - r : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) := by omega
                    push_cast at hk ⊢; rw [hsub]; linarith
                  exact Int.ofNat_dvd.mp hcast_dvd
            rcases hb_props with ⟨habs, hbsq, hnonneg_iff, habs_odd, hm_dvd_sum⟩
            have h2_dvd_sum : 2 ∣ (absBPrime * absBPrime + P) := by
              have : (absBPrime * absBPrime) % 2 = 1 := by
                rw [Nat.mul_mod, habs_odd]
              exact Nat.dvd_of_mod_eq_zero (by omega)
            have hcop2m : Nat.Coprime 2 m :=
              Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)
            have ha_dvd_sum : a ∣ (absBPrime * absBPrime + P) := by
              rw [ha_2m]
              exact hcop2m.mul_dvd_of_dvd_of_dvd h2_dvd_sum hm_dvd_sum
            have hsum_z : (2 * oddLiftInt m r) ^ 2 - (-4 * (P : ℤ)) =
                4 * ((absBPrime * absBPrime + P : ℕ) : ℤ) := by
              have : (2 * oddLiftInt m r) ^ 2 = 4 * (oddLiftInt m r) ^ 2 := by ring
              rw [this, hbsq]; push_cast; ring
            have h4a_dvd_z : (4 * (a : ℤ)) ∣ ((2 * oddLiftInt m r) ^ 2 - (-4 * (P : ℤ))) := by
              rw [hsum_z]
              exact mul_dvd_mul_left 4 (by exact_mod_cast ha_dvd_sum)
            have hc_eq :
                ((2 * oddLiftInt m r) ^ 2 - (-4 * (P : ℤ))) / (4 * (a : ℤ)) = (cNat : ℤ) := by
              rw [hsum_z, Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 4)]
              dsimp [cNat]
            dsimp [Q]
            rw [hc_eq, habs, Int.natAbs_natCast, hgbc, hgabc]
            constructor
            · intro htrue
              rcases Bool.and_eq_true_iff.mp htrue with ⟨h12, hg_b⟩
              rcases Bool.and_eq_true_iff.mp h12 with ⟨hle_b, heq_b⟩
              have hle_n : a ≤ cNat := Nat.le_of_ble_eq_true hle_b
              have hg1 : gabc = 1 := Nat.eq_of_beq_eq_true hg_b
              refine ⟨h4a_dvd_z, by exact_mod_cast hle_n, ?_, hg1⟩
              intro hac_z
              have hac : a = cNat := Int.ofNat.inj hac_z
              rw [Nat.beq_eq.mpr hac] at heq_b
              have his_f : isNeg = false := by revert heq_b; cases isNeg <;> decide
              exact hnonneg_iff.mpr his_f
            · rintro ⟨_, hle_z, heq_imp, hg1⟩
              have hle_n : a ≤ cNat := Int.ofNat_le.mp hle_z
              rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
              refine ⟨⟨Nat.ble_eq.mpr hle_n, ?_⟩, Nat.beq_eq.mpr hg1⟩
              cases hac_b : Nat.beq a cNat with
              | false => rfl
              | true =>
                have hac : (a : ℤ) = (cNat : ℤ) :=
                  congrArg Nat.cast (Nat.eq_of_beq_eq_true hac_b)
                have his_f : isNeg = false := hnonneg_iff.mp (heq_imp hac)
                rw [his_f]; rfl

/-- Full fail-closed class-number evaluator for `imagQuadFormClassNumber n` (`n % 8 = 3`).
Note: even `a` contribute `0`, so we sum directly over odd `a = 2 k + 1` for `k ∈ [0, oddLen)`
where `maxA` is verified via `maxA * maxA ≤ n / 3 < (maxA + 1) * (maxA + 1)` and
`oddLen = (maxA + 1) / 2`. -/
def certifiedClassNumber3Mod8
    (nonRes candPrimes : List ℕ) (n maxA : ℕ) : Option ℕ :=
  match checkNonResList n nonRes &&
        Nat.ble ((maxA * maxA)) ((n / 3)) &&
        Nat.ble (Nat.add ((n / 3)) 1) ((((maxA + 1)) * ((maxA + 1)))) with
  | false => none
  | true =>
    let oddLen := (((maxA + 1)) / 2)
    sumTreeOpt 14 (fun k =>
      let a := Nat.add ((2 * k)) 1
      match certifiedModRoots nonRes candPrimes n a with
      | none => none
      | some rs => countListOpt (checkRoot3Mod8Opt n a) rs) 0 oddLen

theorem certifiedClassNumber3Mod8_sound
    {nonRes candPrimes : List ℕ} {n maxA h : ℕ}
    (hsq : Squarefree n) (hn8 : n % 8 = 3)
    (hcert : certifiedClassNumber3Mod8 nonRes candPrimes n maxA = some h) :
    imagQuadFormClassNumber n = h := by
  dsimp [certifiedClassNumber3Mod8] at hcert
  cases hg : (checkNonResList n nonRes &&
      Nat.ble (maxA * maxA) (n / 3) &&
      Nat.ble (n / 3 + 1) ((maxA + 1) * (maxA + 1))) with
  | false => rw [hg] at hcert; simp at hcert
  | true =>
    rw [hg] at hcert
    rcases Bool.and_eq_true_iff.mp hg with ⟨hg12, hhi_b⟩
    rcases Bool.and_eq_true_iff.mp hg12 with ⟨hnonRes, hlo_b⟩
    have hlo : maxA * maxA ≤ n / 3 := Nat.le_of_ble_eq_true hlo_b
    have hhi : n / 3 < (maxA + 1) * (maxA + 1) := Nat.le_of_ble_eq_true hhi_b
    have hsqrt : Nat.sqrt (n / 3) = maxA := by
      apply le_antisymm
      · by_contra hgt
        have hge : maxA + 1 ≤ Nat.sqrt (n / 3) := by omega
        have hmul : (maxA + 1) * (maxA + 1) ≤ Nat.sqrt (n / 3) * Nat.sqrt (n / 3) := Nat.mul_le_mul hge hge
        have hle := Nat.sqrt_le (n / 3)
        omega
      · exact Nat.le_sqrt.mpr hlo
    have hdisc : imagQuadDiscriminant n = -(n : ℤ) := by
      dsimp [imagQuadDiscriminant]
      have : n % 4 = 3 := by omega
      simp only [this, ↓reduceIte]
    dsimp [imagQuadFormClassNumber]
    rw [hdisc, card_reducedPosDefFormsFinset_eq_sum]
    have htonat : ((- -(n : ℤ)).toNat) = n := by
      have : - -(n : ℤ) = (n : ℤ) := by ring
      rw [this, Int.toNat_natCast]
    rw [htonat, hsqrt]
    set oddLen := (maxA + 1) / 2
    have hsum_odd := sumTreeOpt_sound 14
      (fun k =>
        match certifiedModRoots nonRes candPrimes n (2 * k + 1) with
        | none => none
        | some rs => countListOpt (checkRoot3Mod8Opt n (2 * k + 1)) rs)
      (fun k => (reducedFormsForA (-(n : ℤ)) (2 * k + 1)).card)
      0 oddLen h
      (fun k v _ _ hfk => by
        have hslice : certifiedCountSlice3Mod8 nonRes candPrimes n (2 * k + 1) = some v := by
          dsimp [certifiedCountSlice3Mod8]
          have : Nat.beq ((2 * k + 1) % 2) 0 = false := by
            cases hb : Nat.beq ((2 * k + 1) % 2) 0
            · rfl
            · have := Nat.eq_of_beq_eq_true hb; omega
          rw [this]
          exact hfk
        exact certifiedCountSlice3Mod8_sound hsq hn8 hnonRes (by omega) hslice)
      hcert
    rw [← hsum_odd, zero_add]
    -- Equate sum over Icc 1 maxA with sum over odd values 2 * k + 1 (k ∈ Ico 0 oddLen), since even slices are 0!
    have heven_zero : ∀ a : ℕ, 1 ≤ a → a % 2 = 0 →
        (reducedFormsForA (-(n : ℤ)) a).card = 0 := by
      intro a ha_pos ha_ev
      have hslice : certifiedCountSlice3Mod8 nonRes candPrimes n a = some 0 := by
        dsimp [certifiedCountSlice3Mod8]
        rw [Nat.beq_eq.mpr ha_ev]
      exact certifiedCountSlice3Mod8_sound hsq hn8 hnonRes ha_pos hslice
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 maxA) (fun a => a % 2 = 1)]
    have hnot_zero :
        ((Finset.Icc 1 maxA).filter (fun a => ¬ a % 2 = 1)).sum
          (fun a => (reducedFormsForA (-(n : ℤ)) a).card) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      exact heven_zero a ha.1.1 (by omega)
    rw [hnot_zero, add_zero]
    refine Finset.sum_bij (fun a _ => a / 2) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_Ico]
      dsimp [oddLen]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter] at ha₁ ha₂
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      dsimp [oddLen] at hk
      refine ⟨2 * k + 1, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_filter] at ha
      have : 2 * (a / 2) + 1 = a := by omega
      rw [this]

/-- Full fail-closed class-number evaluator for `imagQuadFormClassNumber P` (`P % 4 = 1`). -/
def certifiedClassNumber1Mod4
    (nonRes candPrimes : List ℕ) (P maxA : ℕ) : Option ℕ :=
  match checkNonResList P nonRes &&
        Nat.ble ((maxA * maxA)) ((((4 * P)) / 3)) &&
        Nat.ble (Nat.add ((((4 * P)) / 3)) 1)
          ((((maxA + 1)) * ((maxA + 1)))) with
  | false => none
  | true =>
    sumTreeOpt 12 (certifiedCountSlice1Mod4 nonRes candPrimes P) 1 maxA

theorem certifiedClassNumber1Mod4_sound
    {nonRes candPrimes : List ℕ} {P maxA h : ℕ}
    (hsq : Squarefree P) (hP4 : P % 4 = 1)
    (hcert : certifiedClassNumber1Mod4 nonRes candPrimes P maxA = some h) :
    imagQuadFormClassNumber P = h := by
  dsimp [certifiedClassNumber1Mod4] at hcert
  cases hg : (checkNonResList P nonRes &&
      Nat.ble (maxA * maxA) (4 * P / 3) &&
      Nat.ble (4 * P / 3 + 1) ((maxA + 1) * (maxA + 1))) with
  | false => rw [hg] at hcert; simp at hcert
  | true =>
    rw [hg] at hcert
    rcases Bool.and_eq_true_iff.mp hg with ⟨hg12, hhi_b⟩
    rcases Bool.and_eq_true_iff.mp hg12 with ⟨hnonRes, hlo_b⟩
    have hlo : maxA * maxA ≤ 4 * P / 3 := Nat.le_of_ble_eq_true hlo_b
    have hhi : 4 * P / 3 < (maxA + 1) * (maxA + 1) := Nat.le_of_ble_eq_true hhi_b
    have hsqrt : Nat.sqrt (4 * P / 3) = maxA := by
      apply le_antisymm
      · by_contra hgt
        have hge : maxA + 1 ≤ Nat.sqrt (4 * P / 3) := by omega
        have hmul : (maxA + 1) * (maxA + 1) ≤ Nat.sqrt (4 * P / 3) * Nat.sqrt (4 * P / 3) := Nat.mul_le_mul hge hge
        have hle := Nat.sqrt_le (4 * P / 3)
        omega
      · exact Nat.le_sqrt.mpr hlo
    have hdisc : imagQuadDiscriminant P = -4 * (P : ℤ) := by
      dsimp [imagQuadDiscriminant]
      have : P % 4 ≠ 3 := by omega
      simp only [this, ↓reduceIte]
    dsimp [imagQuadFormClassNumber]
    rw [hdisc, card_reducedPosDefFormsFinset_eq_sum]
    have htonat : ((-(-4 * (P : ℤ))).toNat) = 4 * P := by
      have : -(-4 * (P : ℤ)) = ((4 * P : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [htonat, hsqrt]
    have hsum := sumTreeOpt_sound 12
      (certifiedCountSlice1Mod4 nonRes candPrimes P)
      (fun a => (reducedFormsForA (-4 * (P : ℤ)) a).card)
      1 maxA h
      (fun a v h1 _ hfa => certifiedCountSlice1Mod4_sound hsq hP4 hnonRes h1 hfa)
      hcert
    rw [← hsum, ← Finset.Ico_add_one_right_eq_Icc, Nat.add_comm 1 maxA]

/-! ## Section 6: Machine-Checked Class Numbers for `715585`, `93741635`, and `284345` -/

/-- Squarefree proof helper for products of pairwise distinct primes. -/
theorem squarefree_4_primes {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    Squarefree (p₁ * p₂ * p₃ * p₄) := by
  have hsq12 : Squarefree (p₁ * p₂) :=
    (Nat.squarefree_mul (hp₁.coprime_iff_not_dvd.mpr
      (fun h => h12 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)))).mpr
      ⟨hp₁.squarefree, hp₂.squarefree⟩
  have hcop12_3 : Nat.Coprime (p₁ * p₂) p₃ :=
    Nat.Coprime.mul_left
      (hp₁.coprime_iff_not_dvd.mpr (fun h => h13 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp h)))
      (hp₂.coprime_iff_not_dvd.mpr (fun h => h23 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp h)))
  have hsq123 : Squarefree (p₁ * p₂ * p₃) :=
    (Nat.squarefree_mul hcop12_3).mpr ⟨hsq12, hp₃.squarefree⟩
  have hcop123_4 : Nat.Coprime (p₁ * p₂ * p₃) p₄ :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (hp₁.coprime_iff_not_dvd.mpr (fun h => h14 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₄).mp h)))
        (hp₂.coprime_iff_not_dvd.mpr (fun h => h24 ((Nat.prime_dvd_prime_iff_eq hp₂ hp₄).mp h))))
      (hp₃.coprime_iff_not_dvd.mpr (fun h => h34 ((Nat.prime_dvd_prime_iff_eq hp₃ hp₄).mp h)))
  exact (Nat.squarefree_mul hcop123_4).mpr ⟨hsq123, hp₄.squarefree⟩

theorem squarefree_715585 : Squarefree 715585 := by
  have heq : (715585 : ℕ) = 5 * 13 * 101 * 109 := by norm_num
  rw [heq]
  exact squarefree_4_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem squarefree_93741635 : Squarefree 93741635 := by
  have heq : (93741635 : ℕ) = 715585 * 131 := by norm_num
  rw [heq]
  have hq : Nat.Prime 131 := by norm_num
  have hcop : Nat.Coprime 715585 131 := by decide
  exact (Nat.squarefree_mul hcop).mpr ⟨squarefree_715585, hq.squarefree⟩

theorem squarefree_284345 : Squarefree 284345 := by
  have heq : (284345 : ℕ) = 5 * 29 * 37 * 53 := by norm_num
  rw [heq]
  exact squarefree_4_primes (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- Exact Gauss form class number `h(-715585) = h(D(-715585)) = 480` (`D = -2862340`,
`480 ≡ 32 (mod 64)`). -/
theorem imagQuadFormClassNumber_715585 :
    imagQuadFormClassNumber 715585 = 480 := by
  apply certifiedClassNumber1Mod4_sound squarefree_715585 (by decide)
    (nonRes := [3, 19, 23, 29])
    (candPrimes := [5, 7, 11, 13, 17, 31])
    (maxA := 976)
  decide

set_option maxHeartbeats 16000000 in
/-- Exact Gauss form class number `h(-93741635) = h(D(-93741635)) = 2336` (`D = -93741635`,
`2336 ≡ 32 (mod 64)`). -/
theorem imagQuadFormClassNumber_93741635 :
    imagQuadFormClassNumber 93741635 = 2336 := by
  apply certifiedClassNumber3Mod8_sound squarefree_93741635 (by decide)
    (nonRes := [7, 11, 17, 19, 23, 41, 43, 53, 59, 61, 67])
    (candPrimes := [3, 5, 13, 29, 31, 37, 47, 71, 73])
    (maxA := 5589)
  decide

set_option maxHeartbeats 4000000 in
/-- Exact Gauss form class number `h(-284345) = h(D(-284345)) = 800` (`D = -1137380`,
`800 ≡ 32 (mod 64)`). -/
theorem imagQuadFormClassNumber_284345 :
    imagQuadFormClassNumber 284345 = 800 := by
  apply certifiedClassNumber1Mod4_sound squarefree_284345 (by decide)
    (nonRes := [17])
    (candPrimes := [3, 5, 7, 11, 13, 19, 23])
    (maxA := 615)
  decide

end TruthMines.BsdCorankPairSelmerObstructions
