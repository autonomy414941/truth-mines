import TruthMines.Core.Verification.TrigHornerSoundness
import TruthMines.HadamardMaximalDeterminant.FourierDiagonalization

/-!
# Certified Fixed-Point Cosine-Interval Verifier for Bordered Bicirculant Determinants

Connects the Wiener–Khinchin cosine-product formula `abs_det_borderedBicirculant_odd` to the
zero-Mathlib `2^31`-scale range-reduced trigonometric Horner evaluator in
`TruthMines.Core.Verification.KernelFixedPoint` (`evalSinCosNat` / `evalSinCosNat_sound`), using balanced
binary-tree reduction (`treeSumSInt`, `treeSumChecked`, `treeProdOptionNat`, `treeAllBool`,
`fastPowNat`) so pure-kernel `rfl` certification runs at logarithmic recursion depth (`≤ 8` per
layer, well inside Lean's default `maxRecDepth = 512` and `maxHeartbeats = 200000`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HadamardMaximalDeterminant

open scoped BigOperators
open TruthMines.KernelFixedPoint

/-! ### Balanced Binary-Tree Kernel Combinators -/

/-- Binary exponentiation `base ^ exp` bounded by `fuel` halving steps (`exp < 2 ^ fuel`),
keeping pure-kernel `rfl` recursion depth logarithmic (`≤ 8` for `exp < 256`). -/
def fastPowNat : Nat → Nat → Nat → Nat
  | _, _, 0 => 1
  | 0, _, _ => 1
  | fuel + 1, base, exp =>
      let half := fastPowNat fuel (Nat.mul base base) (Nat.div exp 2)
      if Nat.beq (Nat.mod exp 2) 0 then half else Nat.mul base half

theorem fastPowNat_eq_pow :
    ∀ (fuel base exp : ℕ), exp < 2 ^ fuel → fastPowNat fuel base exp = base ^ exp
  | fuel, _, 0, _ => by cases fuel <;> rfl
  | 0, _, exp + 1, hlt => by simp at hlt
  | fuel + 1, base, exp + 1, hlt => by
      have hdiv_lt : (exp + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hlt; omega
      unfold fastPowNat
      simp only [nat_mul_def, nat_div_def, nat_mod_def, nat_beq_def]
      rw [fastPowNat_eq_pow fuel (base * base) ((exp + 1) / 2) hdiv_lt]
      have hsq : (base * base) ^ ((exp + 1) / 2) = base ^ (2 * ((exp + 1) / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hsq]
      rcases Nat.mod_two_eq_zero_or_one (exp + 1) with h0 | h1
      · have hbeq : ((exp + 1) % 2 == 0) = true := by rw [h0]; rfl
        rw [hbeq]
        simp only [↓reduceIte]
        congr 1
        omega
      · have hbeq : ((exp + 1) % 2 == 0) = false := by rw [h1]; rfl
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, ← pow_succ']
        congr 1
        omega

/-- Balanced binary-tree `SInt` sum over `start, start + 1, ..., start + len - 1`. -/
def treeSumSInt (f : Nat → SInt) : Nat → Nat → Nat → SInt
  | _, _, 0 => sZero
  | _, start, 1 => f start
  | 0, _, _ => sZero
  | fuel + 1, start, len =>
      let half := Nat.div len 2
      sAdd (treeSumSInt f fuel start half)
           (treeSumSInt f fuel (Nat.add start half) (Nat.sub len half))

theorem treeSumSInt_toReal (f : ℕ → SInt) :
    ∀ (fuel start len : ℕ), len ≤ 2 ^ fuel →
      (treeSumSInt f fuel start len).toReal =
        ∑ j ∈ Finset.range len, (f (start + j)).toReal
  | fuel, start, 0, _ => by cases fuel <;> simp [treeSumSInt]
  | fuel, start, 1, _ => by cases fuel <;> simp [treeSumSInt]
  | 0, _, len + 2, hle => by simp at hle
  | fuel + 1, start, len + 2, hle => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf_le : (len + 2) / 2 ≤ 2 ^ fuel := by omega
      have hrem_le : (len + 2) - (len + 2) / 2 ≤ 2 ^ fuel := by omega
      change (sAdd (treeSumSInt f fuel start ((len + 2) / 2))
        (treeSumSInt f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2))).toReal = _
      rw [sAdd_toReal,
        treeSumSInt_toReal f fuel start ((len + 2) / 2) hhalf_le,
        treeSumSInt_toReal f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2) hrem_le]
      have hsplit : len + 2 = (len + 2) / 2 + ((len + 2) - (len + 2) / 2) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_assoc]

/-- Balanced binary-tree checked `SInt` sum over `start .. start + len - 1`. -/
def treeSumChecked (f : Nat → Bool × SInt) : Nat → Nat → Nat → Bool × SInt
  | _, _, 0 => (true, sZero)
  | _, start, 1 => f start
  | 0, _, _ => (false, sZero)
  | fuel + 1, start, len =>
      let half := Nat.div len 2
      let l := treeSumChecked f fuel start half
      let r := treeSumChecked f fuel (Nat.add start half) (Nat.sub len half)
      (Bool.and l.1 r.1, sAdd l.2 r.2)

theorem treeSumChecked_le (f : ℕ → Bool × SInt) (g : ℕ → ℝ) :
    ∀ (fuel start len : ℕ), len ≤ 2 ^ fuel →
      (treeSumChecked f fuel start len).1 = true →
      (∀ j, j < len → (f (start + j)).1 = true → ((f (start + j)).2).toReal ≤ g (start + j)) →
      ((treeSumChecked f fuel start len).2).toReal ≤ ∑ j ∈ Finset.range len, g (start + j)
  | fuel, start, 0, _, _, _ => by cases fuel <;> simp [treeSumChecked]
  | fuel, start, 1, _, hok, hleaf => by
      have hok' : (f (start + 0)).1 = true := by cases fuel <;> simpa [treeSumChecked] using hok
      have hval : ((treeSumChecked f fuel start 1).2).toReal = ((f (start + 0)).2).toReal := by
        cases fuel <;> simp [treeSumChecked]
      rw [hval, Finset.sum_range_one]
      exact hleaf 0 (by omega) hok'
  | 0, _, len + 2, hle, _, _ => by simp at hle
  | fuel + 1, start, len + 2, hle, hok, hleaf => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf_le : (len + 2) / 2 ≤ 2 ^ fuel := by omega
      have hrem_le : (len + 2) - (len + 2) / 2 ≤ 2 ^ fuel := by omega
      change Bool.and (treeSumChecked f fuel start ((len + 2) / 2)).1
        (treeSumChecked f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2)).1 = true at hok
      rw [Bool.and_eq_true] at hok
      rcases hok with ⟨hok_l, hok_r⟩
      change (sAdd (treeSumChecked f fuel start ((len + 2) / 2)).2
        (treeSumChecked f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2)).2).toReal ≤ _
      rw [sAdd_toReal]
      have hl := treeSumChecked_le f g fuel start ((len + 2) / 2) hhalf_le hok_l
        (fun j hj => hleaf j (by omega))
      have hr := treeSumChecked_le f g fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2)
        hrem_le hok_r (fun j hj hfj => by
          rw [Nat.add_assoc] at hfj ⊢
          exact hleaf ((len + 2) / 2 + j) (by omega) hfj)
      have hsplit : len + 2 = (len + 2) / 2 + ((len + 2) - (len + 2) / 2) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      have hr_shift :
          (∑ x ∈ Finset.range ((len + 2) - (len + 2) / 2), g (start + (len + 2) / 2 + x)) =
          (∑ x ∈ Finset.range ((len + 2) - (len + 2) / 2), g (start + ((len + 2) / 2 + x))) := by
        refine Finset.sum_congr rfl fun x _ => by rw [Nat.add_assoc]
      rw [hr_shift] at hr
      exact add_le_add hl hr

/-- Balanced binary-tree `Option Nat` product over `start .. start + len - 1`. -/
def treeProdOptionNat (f : Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | _, _, 0 => some 1
  | _, start, 1 => f start
  | 0, _, _ => none
  | fuel + 1, start, len =>
      let half := Nat.div len 2
      match treeProdOptionNat f fuel start half,
            treeProdOptionNat f fuel (Nat.add start half) (Nat.sub len half) with
      | some a, some b => some (Nat.mul a b)
      | _, _ => none

theorem treeProdOptionNat_le (f : ℕ → Option ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (scale : ℝ)
    (hscale : 0 < scale) :
    ∀ (fuel start len : ℕ), len ≤ 2 ^ fuel →
      ∀ {val : ℕ}, treeProdOptionNat f fuel start len = some val →
      (∀ j, j < len → ∀ {v : ℕ}, f (start + j) = some v → (v : ℝ) / scale ≤ g (start + j)) →
      (val : ℝ) / (scale ^ len) ≤ ∏ j ∈ Finset.range len, g (start + j)
  | fuel, start, 0, _, val, hres, _ => by
      have hv : val = 1 := by cases fuel <;> simpa [treeProdOptionNat] using hres.symm
      subst hv
      simp
  | fuel, start, 1, _, val, hres, hleaf => by
      have hf : f (start + 0) = some val := by cases fuel <;> simpa [treeProdOptionNat] using hres
      rw [pow_one, Finset.prod_range_one]
      exact hleaf 0 (by omega) hf
  | 0, _, len + 2, hle, _, _, _ => by simp at hle
  | fuel + 1, start, len + 2, hle, val, hres, hleaf => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf_le : (len + 2) / 2 ≤ 2 ^ fuel := by omega
      have hrem_le : (len + 2) - (len + 2) / 2 ≤ 2 ^ fuel := by omega
      change (match treeProdOptionNat f fuel start ((len + 2) / 2),
          treeProdOptionNat f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2) with
        | some a, some b => some (Nat.mul a b)
        | _, _ => none) = some val at hres
      cases hl_opt : treeProdOptionNat f fuel start ((len + 2) / 2) with
      | none => rw [hl_opt] at hres; simp at hres
      | some a =>
        cases hr_opt :
            treeProdOptionNat f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2) with
        | none => rw [hl_opt, hr_opt] at hres; simp at hres
        | some b =>
          rw [hl_opt, hr_opt] at hres
          simp only [nat_mul_def, Option.some.injEq] at hres
          subst hres
          have hl := treeProdOptionNat_le f g hg scale hscale fuel start ((len + 2) / 2)
            hhalf_le hl_opt (fun j hj _ hv => hleaf j (by omega) hv)
          have hr := treeProdOptionNat_le f g hg scale hscale fuel (start + (len + 2) / 2)
            ((len + 2) - (len + 2) / 2) hrem_le hr_opt (fun j hj _ hv => by
              rw [Nat.add_assoc] at hv ⊢
              exact hleaf ((len + 2) / 2 + j) (by omega) hv)
          have hsplit : len + 2 = (len + 2) / 2 + ((len + 2) - (len + 2) / 2) := by omega
          have hdiv_eq :
              (((a * b : ℕ) : ℝ) / (scale ^ (len + 2))) =
                ((a : ℝ) / (scale ^ ((len + 2) / 2))) *
                  ((b : ℝ) / (scale ^ ((len + 2) - (len + 2) / 2))) := by
            conv_lhs => rw [hsplit, pow_add]
            push_cast
            field_simp [hscale.ne']
          rw [hdiv_eq]
          conv_rhs => rw [hsplit, Finset.prod_range_add]
          have hr_shift :
              (∏ x ∈ Finset.range ((len + 2) - (len + 2) / 2), g (start + (len + 2) / 2 + x)) =
              (∏ x ∈ Finset.range ((len + 2) - (len + 2) / 2), g (start + ((len + 2) / 2 + x))) := by
            refine Finset.prod_congr rfl fun x _ => by rw [Nat.add_assoc]
          rw [hr_shift] at hr
          have ha_nn : 0 ≤ (a : ℝ) / (scale ^ ((len + 2) / 2)) := by positivity
          have hpl_nn : 0 ≤ ∏ x ∈ Finset.range ((len + 2) / 2), g (start + x) :=
            Finset.prod_nonneg fun x _ => hg (start + x)
          have hb_nn : 0 ≤ (b : ℝ) / (scale ^ ((len + 2) - (len + 2) / 2)) := by positivity
          exact mul_le_mul hl hr hb_nn hpl_nn

/-- Balanced binary-tree `Bool` universal quantifier over `start .. start + len - 1`. -/
def treeAllBool (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | _, start, 1 => f start
  | 0, _, _ => false
  | fuel + 1, start, len =>
      let half := Nat.div len 2
      Bool.and (treeAllBool f fuel start half)
               (treeAllBool f fuel (Nat.add start half) (Nat.sub len half))

theorem treeAllBool_sound (f : ℕ → Bool) :
    ∀ (fuel start len : ℕ), len ≤ 2 ^ fuel →
      treeAllBool f fuel start len = true →
      ∀ j, j < len → f (start + j) = true
  | _, _, 0, _, _, _, hj => by omega
  | fuel, start, 1, _, hok, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      cases fuel <;> simpa [treeAllBool] using hok
  | 0, _, len + 2, hle, _, _, _ => by simp at hle
  | fuel + 1, start, len + 2, hle, hok, j, hj => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf_le : (len + 2) / 2 ≤ 2 ^ fuel := by omega
      have hrem_le : (len + 2) - (len + 2) / 2 ≤ 2 ^ fuel := by omega
      change Bool.and (treeAllBool f fuel start ((len + 2) / 2))
        (treeAllBool f fuel (start + (len + 2) / 2) ((len + 2) - (len + 2) / 2)) = true at hok
      rw [Bool.and_eq_true] at hok
      rcases hok with ⟨hl, hr⟩
      by_cases hlt : j < (len + 2) / 2
      · exact treeAllBool_sound f fuel start ((len + 2) / 2) hhalf_le hl j hlt
      · have hsub := treeAllBool_sound f fuel (start + (len + 2) / 2)
          ((len + 2) - (len + 2) / 2) hrem_le hr (j - (len + 2) / 2) (by omega)
        have hidx : start + (len + 2) / 2 + (j - (len + 2) / 2) = start + j := by omega
        rwa [hidx] at hsub

/-! ### Sign Sequence & Periodic Autocorrelation Evaluators -/

/-- Pure tail-recursive `Bool` lookup with `false` fallback. -/
def boolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => boolAt bs n

/-- Pure tail-recursive `SInt` lookup with `sZero` fallback. -/
def sIntAt : List SInt → Nat → SInt
  | [], _ => sZero
  | x :: _, 0 => x
  | _ :: xs, n + 1 => sIntAt xs n

/-- Sign vector `Fin m → ℤ` generated by a `List Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signVecOfBools (m : ℕ) (bs : List Bool) : Fin m → ℤ :=
  fun j => if boolAt bs j.1 then 1 else -1

theorem signVecOfBools_isSign (m : ℕ) (bs : List Bool) (j : Fin m) :
    signVecOfBools m bs j = 1 ∨ signVecOfBools m bs j = -1 := by
  unfold signVecOfBools
  cases boolAt bs j.1 <;> simp

/-- `SInt` sign value (`true ↦ +1`, `false ↦ -1`). -/
@[inline] def sSignOfBool (b : Bool) : SInt :=
  if b then sOfNat 1 else sNegNat 1

theorem sSignOfBool_toReal (b : Bool) :
    (sSignOfBool b).toReal = ((if b then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  unfold sSignOfBool
  cases b <;> simp

/-- Balanced-tree sequence sum over `0 .. m - 1` (`m ≤ 256`). -/
def fastSeqSum (bs : List Bool) (m : Nat) : SInt :=
  treeSumSInt (fun j => sSignOfBool (boolAt bs j)) 8 0 m

theorem fastSeqSum_eq_seqSum {m : ℕ} (hm : m ≤ 256) (bs : List Bool) :
    (fastSeqSum bs m).toReal = (seqSum (signVecOfBools m bs) : ℝ) := by
  unfold fastSeqSum
  have h256 : m ≤ 2 ^ 8 := by norm_num at *; exact hm
  rw [treeSumSInt_toReal _ 8 0 m h256]
  simp only [Nat.zero_add, sSignOfBool_toReal]
  unfold seqSum signVecOfBools
  rw [Int.cast_sum]
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun j => ((if boolAt bs j = true then (1 : ℤ) else -1 : ℤ) : ℝ)) m

/-- Balanced-tree periodic autocorrelation `∑_{j < m} a_j * a_{(j + s) mod m}` (`m ≤ 256`). -/
def fastPaf (m s : Nat) (bs : List Bool) : SInt :=
  treeSumSInt
    (fun j => sSignOfBool (Bool.beq (boolAt bs j) (boolAt bs (Nat.mod (Nat.add j s) m))))
    8 0 m

/-- Pure `SInt` evaluator for `pafSum` (`m ≤ 256`). -/
def fastPafSum (m s : Nat) (aBools bBools : List Bool) : SInt :=
  sAdd (fastPaf m s aBools) (fastPaf m s bBools)

theorem fastPaf_eq_paf {m : ℕ} [NeZero m] (hm : m ≤ 256) (bs : List Bool) (s : Fin m) :
    (fastPaf m s.1 bs).toReal = (paf (signVecOfBools m bs) s : ℝ) := by
  unfold fastPaf
  have h256 : m ≤ 2 ^ 8 := by norm_num at *; exact hm
  rw [treeSumSInt_toReal _ 8 0 m h256]
  have hterms :
      (∑ j ∈ Finset.range m,
        (sSignOfBool (Bool.beq (boolAt bs (0 + j))
          (boolAt bs (Nat.mod (Nat.add (0 + j) s.1) m)))).toReal) =
      ∑ j ∈ Finset.range m,
        ((if boolAt bs j = true then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((if boolAt bs ((j + s.1) % m) = true then (1 : ℤ) else -1 : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add, sSignOfBool_toReal, nat_add_def, nat_mod_def]
    cases boolAt bs j <;> cases boolAt bs ((j + s.1) % m) <;> simp
  rw [hterms]
  unfold paf signVecOfBools
  have hcast :
      (↑(∑ j : Fin m,
        (if boolAt bs j.1 = true then (1 : ℤ) else -1) *
          (if boolAt bs (j + s).1 = true then (1 : ℤ) else -1)) : ℝ) =
      ∑ j : Fin m,
        ((if boolAt bs j.1 = true then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((if boolAt bs ((j.1 + s.1) % m) = true then (1 : ℤ) else -1 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, Fin.val_add]
  rw [hcast]
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun j => ((if boolAt bs j = true then (1 : ℤ) else -1 : ℤ) : ℝ) *
      ((if boolAt bs ((j + s.1) % m) = true then (1 : ℤ) else -1 : ℤ) : ℝ)) m

theorem fastPafSum_eq_pafSum {m : ℕ} [NeZero m] (hm : m ≤ 256) (aBools bBools : List Bool)
    (s : Fin m) :
    (fastPafSum m s.1 aBools bBools).toReal =
      (pafSum (signVecOfBools m aBools) (signVecOfBools m bBools) s : ℝ) := by
  unfold fastPafSum pafSum
  rw [sAdd_toReal, fastPaf_eq_paf hm, fastPaf_eq_paf hm]
  push_cast
  rfl

/-- Precomputed table `[fastPafSum m start ..., ..., fastPafSum m (start + len - 1) ...]`. -/
def buildPafTableAux (m : Nat) (aBools bBools : List Bool) : Nat → Nat → List SInt
  | _, 0 => []
  | start, len + 1 =>
      fastPafSum m start aBools bBools ::
        buildPafTableAux m aBools bBools (Nat.add start 1) len

theorem sIntAt_buildPafTableAux (m : ℕ) (aBools bBools : List Bool) :
    ∀ (len start j : ℕ), j < len →
      sIntAt (buildPafTableAux m aBools bBools start len) j =
        fastPafSum m (start + j) aBools bBools
  | 0, _, _, hj => by omega
  | _ + 1, start, 0, _ => by simp [buildPafTableAux, sIntAt]
  | len + 1, start, j + 1, hj => by
      simp only [buildPafTableAux, sIntAt, nat_add_def]
      rw [sIntAt_buildPafTableAux m aBools bBools len (start + 1) j (by omega)]
      congr 1
      omega

/-! ### Fixed-Point Cosine Lower-Bound Combinators -/

/-- Lower-bound combiner `p * cApprox - 5 * |p|` from an already-evaluated `SinCosVal`. -/
def cosTermFromSc (sc : SinCosVal) (p : SInt) : SInt :=
  sSub (sMul p (sSigned (!sc.cosNeg) sc.cosMag)) (sOfNat (5 * p.mag))

/-- Pair wrapper `(sc.ok, cosTermFromSc sc p)` keeping `SinCosVal` projections abstract. -/
def cosTermFromScPair (sc : SinCosVal) (p : SInt) : Bool × SInt :=
  (sc.ok, cosTermFromSc sc p)

@[simp] theorem cosTermFromScPair_fst (sc : SinCosVal) (p : SInt) :
    (cosTermFromScPair sc p).1 = sc.ok := rfl

@[simp] theorem cosTermFromScPair_snd (sc : SinCosVal) (p : SInt) :
    (cosTermFromScPair sc p).2 = cosTermFromSc sc p := rfl

/-- Parameterized single-argument evaluator taking `rHi` and `t0Num` as flat variables. -/
def cosTermAt (rHi m t0Num : Nat) (p : SInt) : Bool × SInt :=
  cosTermFromScPair (evalSinCosNat m rHi t0Num) p

theorem cosTermAt_def (rHi m t0Num : Nat) (p : SInt) :
    cosTermAt rHi m t0Num p = cosTermFromScPair (evalSinCosNat m rHi t0Num) p := rfl

/-- Parameterized `2^31`-scale lower bound on `B_LO * p.toReal * cos(2 * π * (s * u) / m)`. -/
def cosTermLowerAux (rHi m u s : Nat) (p : SInt) : Bool × SInt :=
  cosTermAt rHi m (4 * ((s * u) % m)) p

theorem cosTermLowerAux_def (rHi m u s : Nat) (p : SInt) :
    cosTermLowerAux rHi m u s p = cosTermAt rHi m (4 * ((s * u) % m)) p := rfl

theorem cos_two_pi_mul_mod {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Real.cos (2 * Real.pi * (n : ℝ) / (m : ℝ)) =
      Real.cos (2 * Real.pi * ((n % m : ℕ) : ℝ) / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hdiv : (n : ℝ) = (m : ℝ) * ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n m).symm
  have harg :
      2 * Real.pi * (n : ℝ) / (m : ℝ) =
        2 * Real.pi * ((n % m : ℕ) : ℝ) / (m : ℝ) + ((n / m : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]
    field_simp [hm_ne]
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

theorem cosTermFromSc_sound (sc : SinCosVal) (p : SInt) (θ : ℝ)
    (hcos_err : |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos θ| ≤ 5) :
    (cosTermFromSc sc p).toReal ≤ (B_LO : ℝ) * (p.toReal * Real.cos θ) := by
  unfold cosTermFromSc
  let cApprox := sSigned (!sc.cosNeg) sc.cosMag
  change (sSub (sMul p cApprox) (sOfNat (5 * p.mag))).toReal ≤
    (B_LO : ℝ) * (p.toReal * Real.cos θ)
  rw [sSub_toReal, sMul_toReal, sOfNat_toReal]
  have hprod_err :
      |p.toReal * cApprox.toReal - (B_LO : ℝ) * (p.toReal * Real.cos θ)| ≤
        ((5 * p.mag : ℕ) : ℝ) := by
    have hfact :
        p.toReal * cApprox.toReal - (B_LO : ℝ) * (p.toReal * Real.cos θ) =
          p.toReal * (cApprox.toReal - (B_LO : ℝ) * Real.cos θ) := by ring
    rw [hfact, abs_mul, abs_sInt_toReal]
    push_cast
    calc (p.mag : ℝ) * |cApprox.toReal - (B_LO : ℝ) * Real.cos θ|
        ≤ (p.mag : ℝ) * 5 :=
          mul_le_mul_of_nonneg_left hcos_err (Nat.cast_nonneg p.mag)
      _ = 5 * (p.mag : ℝ) := by ring
  have habs := (abs_le.mp hprod_err).2
  exact sub_le_iff_le_add.mpr (by
    rw [add_comm ((B_LO : ℝ) * (p.toReal * Real.cos θ)) (((5 * p.mag : ℕ) : ℝ))]
    exact sub_le_iff_le_add.mp habs)

theorem cosTermAt_sound {rHi m t0Num : ℕ} (hm : 1 ≤ m)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * (Real.pi / 2))
    (hr_hi : (B_HI : ℝ) * (Real.pi / 2) ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ 26213 * m) (p : SInt)
    (hok : (cosTermAt rHi m t0Num p).1 = true) :
    ((cosTermAt rHi m t0Num p).2).toReal ≤
      (B_LO : ℝ) * (p.toReal * Real.cos ((Real.pi / 2) * ((t0Num : ℝ) / (m : ℝ)))) := by
  rw [cosTermAt_def, cosTermFromScPair_fst] at hok
  rw [cosTermAt_def, cosTermFromScPair_snd]
  have hcos := (evalSinCosNat_sound hm hr_lo hr_hi ht0 hok).2.2.2
  exact cosTermFromSc_sound (evalSinCosNat m rHi t0Num) p
    ((Real.pi / 2) * ((t0Num : ℝ) / (m : ℝ))) hcos

theorem cosTermLowerAux_sound {rHi m u s : ℕ} (hm : 1 ≤ m)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * (Real.pi / 2))
    (hr_hi : (B_HI : ℝ) * (Real.pi / 2) ≤ (rHi : ℝ) + 1)
    (p : SInt)
    (hok : (cosTermLowerAux rHi m u s p).1 = true) :
    ((cosTermLowerAux rHi m u s p).2).toReal ≤
      (B_LO : ℝ) * (p.toReal * Real.cos (2 * Real.pi * ((s * u : ℕ) : ℝ) / (m : ℝ))) := by
  rw [cosTermLowerAux_def] at hok ⊢
  have hk_lt : (s * u) % m < m := Nat.mod_lt (s * u) (by omega)
  have ht0 : 4 * ((s * u) % m) ≤ 26213 * m := by
    have h1 : 4 * ((s * u) % m) ≤ 4 * m := Nat.mul_le_mul_left 4 (Nat.le_of_lt hk_lt)
    have h2 : 4 * m ≤ 26213 * m := Nat.mul_le_mul_right m (Nat.ble_eq.mp rfl)
    exact h1.trans h2
  generalize hk : 4 * ((s * u) % m) = t0Num at hok ht0 ⊢
  have h1 := cosTermAt_sound hm hr_lo hr_hi ht0 p hok
  have hθ :
      Real.cos ((Real.pi / 2) * (((t0Num : ℕ) : ℝ) / (m : ℝ))) =
        Real.cos (2 * Real.pi * ((s * u : ℕ) : ℝ) / (m : ℝ)) := by
    rw [← hk]
    have ha : (Real.pi / 2) * (((4 * ((s * u) % m) : ℕ) : ℝ) / (m : ℝ)) =
        2 * Real.pi * (((s * u) % m : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      ring
    rw [ha, ← cos_two_pi_mul_mod hm (s * u)]
  rw [← hθ]
  exact h1

/-- Balanced-tree sum over lags `s = 1 .. h` using precomputed `pafTable`. -/
def wienerSumTree (rHi m u h : Nat) (pafTable : List SInt) : Bool × SInt :=
  treeSumChecked
    (fun s => cosTermLowerAux rHi m u (Nat.add s 1) (sIntAt pafTable s))
    8 0 h

/-- Certified nonnegative integer lower bound on `B_LO * wienerEigenvalue a b ⟨u + 1, _⟩`. -/
def wienerLowerNat (rHi m u h : Nat) (pafTable : List SInt) : Option Nat :=
  let sumRes := wienerSumTree rHi m u h pafTable
  let total := sAdd (sOfNat (Nat.mul B_LO (Nat.mul 2 m))) (sMulNat sumRes.2 2)
  if Bool.and sumRes.1 (!total.neg) then some total.mag else none

theorem wienerLowerNat_sound {rHi h : ℕ} (hh : 2 * h + 1 ≤ 256)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * (Real.pi / 2))
    (hr_hi : (B_HI : ℝ) * (Real.pi / 2) ≤ (rHi : ℝ) + 1)
    (aBools bBools : List Bool) (u : Fin h) {lam : ℕ}
    (hres : wienerLowerNat rHi (2 * h + 1) (u.1 + 1) h
      (buildPafTableAux (2 * h + 1) aBools bBools 1 h) = some lam) :
    ((lam : ℝ) / (B_LO : ℝ)) ≤
      wienerEigenvalue (signVecOfBools (2 * h + 1) aBools)
        (signVecOfBools (2 * h + 1) bBools) ⟨u.1 + 1, by omega⟩ := by
  unfold wienerLowerNat at hres
  generalize hsum_def :
    wienerSumTree rHi (2 * h + 1) (u.1 + 1) h
      (buildPafTableAux (2 * h + 1) aBools bBools 1 h) = sumRes at hres
  dsimp only at hres
  generalize htot_def :
    sAdd (sOfNat (Nat.mul B_LO (Nat.mul 2 (2 * h + 1)))) (sMulNat sumRes.2 2) = total at hres
  by_cases hcond : Bool.and sumRes.1 (!total.neg) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hres
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hok, hneg_false⟩
    have htot_real : total.toReal = (lam : ℝ) := by
      rw [← hres]
      unfold SInt.toReal
      simp [hneg_false]
    have hh_pow : h ≤ 2 ^ 8 := by norm_num; omega
    have hsum_le :
        sumRes.2.toReal ≤
          ∑ s ∈ Finset.range h,
            (B_LO : ℝ) *
              ((pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
                  ⟨(0 + s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) *
                Real.cos (2 * Real.pi * (((0 + s + 1) * (u.1 + 1) : ℕ) : ℝ) /
                  ((2 * h + 1 : ℕ) : ℝ))) := by
      rw [← hsum_def] at hok ⊢
      unfold wienerSumTree at hok ⊢
      refine treeSumChecked_le
        (fun s => cosTermLowerAux rHi (2 * h + 1) (u.1 + 1) (Nat.add s 1)
          (sIntAt (buildPafTableAux (2 * h + 1) aBools bBools 1 h) s))
        (fun s => (B_LO : ℝ) *
          ((pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
              ⟨(s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) *
            Real.cos (2 * Real.pi * (((s + 1) * (u.1 + 1) : ℕ) : ℝ) /
              ((2 * h + 1 : ℕ) : ℝ))))
        8 0 h hh_pow hok fun s hs hleaf_ok => ?_
      simp only [Nat.zero_add, nat_add_def] at hleaf_ok ⊢
      have hcur := cosTermLowerAux_sound (by omega : 1 ≤ 2 * h + 1) hr_lo hr_hi _ hleaf_ok
      have htab_real :
          (sIntAt (buildPafTableAux (2 * h + 1) aBools bBools 1 h) s).toReal =
            (fastPafSum (2 * h + 1) (s + 1) aBools bBools).toReal := by
        rw [sIntAt_buildPafTableAux _ _ _ h 1 s hs, Nat.add_comm 1 s]
      have hmod : (s + 1) % (2 * h + 1) = s + 1 := Nat.mod_eq_of_lt (by omega)
      have hpaf :
          (fastPafSum (2 * h + 1) (s + 1) aBools bBools).toReal =
            (pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
              ⟨(s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) := by
        have h1 := fastPafSum_eq_pafSum hh aBools bBools
          (⟨(s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h + 1))
        simpa [hmod] using h1
      rw [htab_real, hpaf] at hcur
      exact hcur
    have htot_expand :
        total.toReal =
          2 * ((2 * h + 1 : ℕ) : ℝ) * (B_LO : ℝ) + 2 * sumRes.2.toReal := by
      rw [← htot_def, sAdd_toReal, sOfNat_toReal, sMulNat_toReal, nat_mul_def, nat_mul_def]
      push_cast
      ring
    have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; norm_num
    rw [div_le_iff₀ hBLO_pos, ← htot_real, htot_expand]
    unfold wienerEigenvalue
    have hfin_eq' :
        (∑ s : Fin h,
          (pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
              ⟨s.1 + 1, by omega⟩ : ℝ) *
            Real.cos (2 * Real.pi * (((s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) /
              ((2 * h + 1 : ℕ) : ℝ))) * (B_LO : ℝ) =
        ∑ s ∈ Finset.range h,
          (B_LO : ℝ) *
            ((pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
                ⟨(0 + s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) *
              Real.cos (2 * Real.pi * (((0 + s + 1) * (u.1 + 1) : ℕ) : ℝ) /
                ((2 * h + 1 : ℕ) : ℝ))) := by
      have hlhs :
          (∑ s : Fin h,
            (pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
                ⟨s.1 + 1, by omega⟩ : ℝ) *
              Real.cos (2 * Real.pi * (((s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) /
                ((2 * h + 1 : ℕ) : ℝ))) =
          ∑ s : Fin h,
            (pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
                ⟨(0 + s.1 + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) *
              Real.cos (2 * Real.pi * (((0 + s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) /
                ((2 * h + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have hmod : (0 + s.1 + 1) % (2 * h + 1) = s.1 + 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨s.1 + 1, by omega⟩ : Fin (2 * h + 1)) =
            ⟨(0 + s.1 + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ := by
          ext; exact hmod.symm
        rw [hfin, Nat.zero_add]
      rw [hlhs, Fin.sum_univ_eq_sum_range (fun s =>
          (pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
              ⟨(0 + s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) *
            Real.cos (2 * Real.pi * (((0 + s + 1) * (u.1 + 1) : ℕ) : ℝ) /
              ((2 * h + 1 : ℕ) : ℝ))) h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hmul2 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    calc 2 * ((2 * h + 1 : ℕ) : ℝ) * (B_LO : ℝ) + 2 * sumRes.2.toReal
        ≤ 2 * ((2 * h + 1 : ℕ) : ℝ) * (B_LO : ℝ) +
            2 * (∑ s ∈ Finset.range h,
              (B_LO : ℝ) *
                ((pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
                    ⟨(0 + s + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : ℝ) *
                  Real.cos (2 * Real.pi * (((0 + s + 1) * (u.1 + 1) : ℕ) : ℝ) /
                    ((2 * h + 1 : ℕ) : ℝ)))) :=
          add_le_add_right hmul2 _
      _ = (2 * ((2 * h + 1 : ℕ) : ℝ) +
            2 * ∑ s : Fin h,
              (pafSum (signVecOfBools (2 * h + 1) aBools) (signVecOfBools (2 * h + 1) bBools)
                  ⟨s.1 + 1, by omega⟩ : ℝ) *
                Real.cos (2 * Real.pi * (((s.1 + 1) * (u.1 + 1) : ℕ) : ℝ) /
                  ((2 * h + 1 : ℕ) : ℝ))) * (B_LO : ℝ) := by
          rw [add_mul, mul_assoc, mul_assoc, hfin_eq']
  · simp [hcond] at hres

/-- Balanced-tree product `∏_{u < h} (lam_u)^2` over frequencies `1 .. h`. -/
def prodSqLowerTree (rHi m h : Nat) (pafTable : List SInt) : Option Nat :=
  treeProdOptionNat
    (fun u =>
      match wienerLowerNat rHi m (Nat.add u 1) h pafTable with
      | some lam => some (Nat.mul lam lam)
      | none => none)
    8 0 h

/-- Parameterized top-level boolean checker taking `rHi` as a variable (`2 * h + 1 ≤ 255`). -/
def checkBicirculantLowerBoundAux (rHi h : Nat) (aBools bBools : List Bool) (targetD : Nat) : Bool :=
  let m := Nat.add (Nat.mul 2 h) 1
  if !(Nat.ble m 255) then false else
  let sa := fastSeqSum aBools m
  let sb := fastSeqSum bBools m
  let zeroFac := sAdd (sAdd (sMul sa sa) (sMul sb sb)) (sMulNat sb (Nat.mul 2 m))
  let pafTable := buildPafTableAux m aBools bBools 1 h
  match prodSqLowerTree rHi m h pafTable with
  | none => false
  | some prodVal =>
      Nat.ble (Nat.mul targetD (fastPowNat 8 B_LO (Nat.mul 2 h))) (Nat.mul zeroFac.mag prodVal)

/-- Top-level pure-kernel boolean checker certifying `HadamardMaxDetLowerBound (4 * h + 3) targetD`. -/
def checkBicirculantLowerBound (h : Nat) (aBools bBools : List Bool) (targetD : Nat) : Bool :=
  checkBicirculantLowerBoundAux PI_HALF_HI h aBools bBools targetD

theorem hadamardMaxDetLowerBound_of_checkAux {rHi h : ℕ}
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * (Real.pi / 2))
    (hr_hi : (B_HI : ℝ) * (Real.pi / 2) ≤ (rHi : ℝ) + 1)
    {aBools bBools : List Bool} {targetD : ℕ}
    (hok : checkBicirculantLowerBoundAux rHi h aBools bBools targetD = true) :
    HadamardMaxDetLowerBound (1 + (2 * h + 1) + (2 * h + 1)) targetD := by
  let m := 2 * h + 1
  let a := signVecOfBools m aBools
  let b := signVecOfBools m bBools
  unfold checkBicirculantLowerBoundAux at hok
  simp only [nat_add_def, nat_mul_def] at hok
  by_cases hm_ble : Nat.ble (2 * h + 1) 255 = true
  · simp only [hm_ble, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hm_le : 2 * h + 1 ≤ 255 := Nat.ble_eq.mp hm_ble
    have hm_le256 : 2 * h + 1 ≤ 256 := by omega
    cases hprod :
        prodSqLowerTree rHi (2 * h + 1) h
          (buildPafTableAux (2 * h + 1) aBools bBools 1 h) with
    | none => simp [hprod] at hok
    | some prodVal =>
      simp only [hprod, Nat.ble_eq] at hok
      have h256 : 2 * h < 2 ^ 8 := by norm_num; omega
      rw [fastPowNat_eq_pow 8 B_LO (2 * h) h256] at hok
      let g : ℕ → ℝ := fun idx =>
        if hlt : idx < h then
          (wienerEigenvalue a b ⟨idx + 1, by omega⟩) ^ 2
        else 1
      have hg_nn : ∀ idx, 0 ≤ g idx := by
        intro idx; dsimp [g]; split_ifs <;> positivity
      have hBLO_sq_pos : (0 : ℝ) < ((B_LO : ℝ) ^ 2) := by unfold B_LO; positivity
      have hh_pow : h ≤ 2 ^ 8 := by norm_num; omega
      have htree_le := treeProdOptionNat_le
        (fun u =>
          match wienerLowerNat rHi (2 * h + 1) (Nat.add u 1) h
              (buildPafTableAux (2 * h + 1) aBools bBools 1 h) with
          | some lam => some (Nat.mul lam lam)
          | none => none)
        g hg_nn ((B_LO : ℝ) ^ 2) hBLO_sq_pos 8 0 h hh_pow hprod
        (fun j hj v hv => by
          simp only [Nat.zero_add, nat_add_def] at hv ⊢
          cases hlam :
              wienerLowerNat rHi (2 * h + 1) (j + 1) h
                (buildPafTableAux (2 * h + 1) aBools bBools 1 h) with
          | none => simp [hlam] at hv
          | some lam =>
            simp only [hlam, nat_mul_def, Option.some.injEq] at hv
            subst hv
            have hlam_le := wienerLowerNat_sound hm_le256 hr_lo hr_hi aBools bBools ⟨j, hj⟩ hlam
            have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; norm_num
            have hnn : 0 ≤ (lam : ℝ) / (B_LO : ℝ) := by positivity
            have hsq := pow_le_pow_left₀ hnn hlam_le 2
            have hdiv : ((lam * lam : ℕ) : ℝ) / ((B_LO : ℝ) ^ 2) =
                ((lam : ℝ) / (B_LO : ℝ)) ^ 2 := by
              push_cast; field_simp [hBLO_pos.ne']
            dsimp [g]
            simp only [hj, ↓reduceDIte]
            rwa [hdiv])
      have hpow_mul : ((B_LO : ℝ) ^ 2) ^ h = (B_LO : ℝ) ^ (2 * h) := by
        rw [← pow_mul]
      rw [hpow_mul] at htree_le
      have hprod_fin :
          (∏ j ∈ Finset.range h, g (0 + j)) =
            ∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2 := by
        symm
        calc (∏ u : Fin h, (wienerEigenvalue a b ⟨u.1 + 1, by omega⟩) ^ 2)
            = ∏ u : Fin h, g (0 + u.1) := by
                refine Finset.prod_congr rfl fun u _ => ?_
                simp [g, u.isLt]
          _ = ∏ j ∈ Finset.range h, g (0 + j) :=
                Fin.prod_univ_eq_prod_range (fun j => g (0 + j)) h
      rw [hprod_fin] at htree_le
      let sa := fastSeqSum aBools m
      let sb := fastSeqSum bBools m
      let zeroFac := sAdd (sAdd (sMul sa sa) (sMul sb sb)) (sMulNat sb (2 * m))
      have hzero_real :
          (zeroFac.mag : ℝ) =
            |(seqSum a : ℝ) ^ 2 + (seqSum b : ℝ) ^ 2 + 2 * ((m : ℕ) : ℝ) * (seqSum b : ℝ)| := by
        rw [← abs_sInt_toReal zeroFac]
        congr 1
        dsimp [zeroFac, sa, sb]
        rw [sAdd_toReal, sAdd_toReal, sMul_toReal, sMul_toReal, sMulNat_toReal,
          fastSeqSum_eq_seqSum hm_le256, fastSeqSum_eq_seqSum hm_le256]
        push_cast
        ring
      refine ⟨borderedBicirculant a b,
        isSignMatrix_borderedBicirculant (signVecOfBools_isSign m aBools)
          (signVecOfBools_isSign m bBools), ?_⟩
      have hBLO_pow_pos : (0 : ℝ) < ((B_LO : ℝ) ^ (2 * h)) := by
        unfold B_LO; positivity
      have hble_real :
          (targetD : ℝ) * ((B_LO : ℝ) ^ (2 * h)) ≤ (zeroFac.mag : ℝ) * (prodVal : ℝ) := by
        exact_mod_cast hok
      have htarget_le :
          (targetD : ℝ) ≤ (zeroFac.mag : ℝ) * ((prodVal : ℝ) / ((B_LO : ℝ) ^ (2 * h))) := by
        rw [← mul_div_assoc, le_div_iff₀ hBLO_pow_pos]
        exact hble_real
      have hdet_real : (targetD : ℝ) ≤ |((borderedBicirculant a b).det : ℝ)| := by
        rw [abs_det_borderedBicirculant_odd (signVecOfBools_isSign m aBools)
          (signVecOfBools_isSign m bBools)]
        refine htarget_le.trans ?_
        rw [hzero_real]
        exact mul_le_mul_of_nonneg_left htree_le (abs_nonneg _)
      have hnatAbs : |((borderedBicirculant a b).det : ℝ)| =
          (((borderedBicirculant a b).det.natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hnatAbs] at hdet_real
      exact Nat.cast_le.mp hdet_real
  · simp [hm_ble] at hok

/-- **Soundness of `checkBicirculantLowerBound`**: if `checkBicirculantLowerBound h aBools bBools D`
evaluates to `true`, then `borderedBicirculant` is a `{±1}` matrix with `|det| ≥ D`. -/
theorem hadamardMaxDetLowerBound_of_check {h : ℕ} {aBools bBools : List Bool} {targetD : ℕ}
    (hok : checkBicirculantLowerBound h aBools bBools targetD = true) :
    HadamardMaxDetLowerBound (1 + (2 * h + 1) + (2 * h + 1)) targetD := by
  have ⟨hpi_lo, hpi_hi⟩ := pi_half_hi_bounds
  have hr_lo : (PI_HALF_HI : ℝ) ≤ (B_HI : ℝ) * (Real.pi / 2) := by
    rw [mul_comm]; exact hpi_lo.le
  have hr_hi : (B_HI : ℝ) * (Real.pi / 2) ≤ (PI_HALF_HI : ℝ) + 1 := by
    rw [mul_comm]; exact hpi_hi.le
  exact hadamardMaxDetLowerBound_of_checkAux hr_lo hr_hi hok

/-- Pure-kernel balanced-tree checker for `EhlichAdmissible` (`m ≤ 256`). -/
def checkEhlichAdmissible (m : Nat) (aBools bBools : List Bool) : Bool :=
  Bool.and (Nat.ble m 256)
    (treeAllBool
      (fun j => Nat.beq (fastPafSum m (Nat.add j 1) aBools bBools).mag 2)
      8 0 (Nat.sub m 1))

theorem ehlichAdmissible_of_check {m : ℕ} [NeZero m] {aBools bBools : List Bool}
    (hok : checkEhlichAdmissible m aBools bBools = true) :
    EhlichAdmissible (signVecOfBools m aBools) (signVecOfBools m bBools) := by
  unfold checkEhlichAdmissible at hok
  rw [Bool.and_eq_true, Nat.ble_eq, nat_sub_def] at hok
  rcases hok with ⟨hm_le, hall⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_pow : m - 1 ≤ 2 ^ 8 := by norm_num; omega
  intro s hs0
  have hs_pos : 0 < s.1 := by
    by_contra h0
    apply hs0
    ext
    rw [Fin.val_zero]
    omega
  have hj_lt : s.1 - 1 < m - 1 := by omega
  have hleaf := treeAllBool_sound
    (fun j => Nat.beq (fastPafSum m (Nat.add j 1) aBools bBools).mag 2)
    8 0 (m - 1) hm_pow hall (s.1 - 1) hj_lt
  simp only [Nat.zero_add, nat_add_def, nat_beq_def, beq_iff_eq] at hleaf
  have hidx : s.1 - 1 + 1 = s.1 := by omega
  rw [hidx] at hleaf
  have hp := fastPafSum_eq_pafSum hm_le aBools bBools s
  have habs : |(pafSum (signVecOfBools m aBools) (signVecOfBools m bBools) s : ℝ)| = 2 := by
    rw [← hp, abs_sInt_toReal, hleaf]
    norm_num
  have habs_z : |pafSum (signVecOfBools m aBools) (signVecOfBools m bBools) s| = 2 := by
    exact_mod_cast habs
  exact abs_eq (by norm_num) |>.mp habs_z

/-! ### Exact Integer Ehlich Upper-Bound Ratio and Baseline Comparisons -/

/-- Exact integer numerator `4 * 11^6 * n * (n - 1)^6 * (n - 3)^(n - 7)` of `Ehlich(n)^2`
for `n ≡ 3 [MOD 4]`, `n ≥ 63` (Ehlich 1964; Browne–Egan–Hegarty–Ó Catháin `arXiv:2104.06756`,
Theorem 8 & Table 1). -/
def ehlichSquaredNumerator (n : ℕ) : ℕ :=
  4 * 11 ^ 6 * n * (n - 1) ^ 6 * (n - 3) ^ (n - 7)

/-- Exact integer denominator `7^7 = 823543` of `Ehlich(n)^2` for `n ≡ 3 [MOD 4]`, `n ≥ 63`. -/
def ehlichSquaredDenominator : ℕ :=
  7 ^ 7

/-- Pure-kernel boolean checker certifying
`ratioNum ^ 2 * ehlichSquaredNumerator n < ratioDen ^ 2 * ehlichSquaredDenominator * bound ^ 2`. -/
def checkEhlichRatio (n ratioNum ratioDen bound : Nat) : Bool :=
  let ehNum := Nat.mul
    (Nat.mul (Nat.mul 4 (fastPowNat 8 11 6)) (Nat.mul n (fastPowNat 8 (Nat.sub n 1) 6)))
    (fastPowNat 8 (Nat.sub n 3) (Nat.sub n 7))
  let ehDen := fastPowNat 8 7 7
  let lhs := Nat.mul (Nat.mul ratioNum ratioNum) ehNum
  let rhs := Nat.mul (Nat.mul (Nat.mul ratioDen ratioDen) ehDen) (Nat.mul bound bound)
  Nat.ble (Nat.add lhs 1) rhs

theorem ehlichRatio_of_check {n ratioNum ratioDen bound : ℕ}
    (hn : Nat.ble n 260 = true)
    (hok : checkEhlichRatio n ratioNum ratioDen bound = true) :
    ratioNum ^ 2 * ehlichSquaredNumerator n <
      ratioDen ^ 2 * ehlichSquaredDenominator * bound ^ 2 := by
  have hn_le : n ≤ 260 := Nat.ble_eq.mp hn
  have h256 : 2 ^ 8 = 256 := by norm_num
  unfold checkEhlichRatio at hok
  simp only [nat_mul_def, nat_sub_def, nat_add_def, Nat.ble_eq] at hok
  rw [fastPowNat_eq_pow 8 11 6 (by omega),
      fastPowNat_eq_pow 8 (n - 1) 6 (by omega),
      fastPowNat_eq_pow 8 (n - 3) (n - 7) (by omega),
      fastPowNat_eq_pow 8 7 7 (by omega)] at hok
  unfold ehlichSquaredNumerator ehlichSquaredDenominator
  have hlhs :
      ratioNum * ratioNum * (4 * 11 ^ 6 * (n * (n - 1) ^ 6) * (n - 3) ^ (n - 7)) =
        ratioNum ^ 2 * (4 * 11 ^ 6 * n * (n - 1) ^ 6 * (n - 3) ^ (n - 7)) := by ring
  have hrhs :
      ratioDen * ratioDen * 7 ^ 7 * (bound * bound) =
        ratioDen ^ 2 * 7 ^ 7 * bound ^ 2 := by ring
  rw [hlhs, hrhs] at hok
  exact hok

/-- Pure-kernel boolean checker certifying `(n + 1) ^ ((n - 1) / 2) < bound ∧
16 * (n - 3) ^ n < 27 * bound ^ 2`. -/
def checkBeatsPriorGeneralBounds (n bound : Nat) : Bool :=
  let bMinor := fastPowNat 8 (Nat.add n 1) (Nat.div (Nat.sub n 1) 2)
  let bAug := Nat.mul 16 (fastPowNat 8 (Nat.sub n 3) n)
  let rhsAug := Nat.mul 27 (Nat.mul bound bound)
  Bool.and (Nat.ble (Nat.add bMinor 1) bound) (Nat.ble (Nat.add bAug 1) rhsAug)

theorem beatsPriorGeneralBounds_of_check {n bound : ℕ}
    (hn : Nat.ble n 255 = true)
    (hok : checkBeatsPriorGeneralBounds n bound = true) :
    (n + 1) ^ ((n - 1) / 2) < bound ∧
      16 * (n - 3) ^ n < 27 * bound ^ 2 := by
  have hn_le : n ≤ 255 := Nat.ble_eq.mp hn
  have h256 : 2 ^ 8 = 256 := by norm_num
  unfold checkBeatsPriorGeneralBounds at hok
  rw [Bool.and_eq_true] at hok
  simp only [nat_add_def, nat_sub_def, nat_div_def, nat_mul_def, Nat.ble_eq] at hok
  rcases hok with ⟨h1, h2⟩
  rw [fastPowNat_eq_pow 8 (n + 1) ((n - 1) / 2) (by omega)] at h1
  rw [fastPowNat_eq_pow 8 (n - 3) n (by omega)] at h2
  have hsq : 27 * (bound * bound) = 27 * bound ^ 2 := by ring
  rw [hsq] at h2
  exact ⟨h1, h2⟩

end TruthMines.HadamardMaximalDeterminant
