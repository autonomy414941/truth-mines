module

public import TruthMines.Results.FanSubfieldObstruction.NrcConjugateSecants
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantReciprocal

/-! # The reciprocal height classes on conjugate secants -/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec allBelow_succ)

variable {K : Type*} [Field K]

private def qmoment (l c : F9) (b : Bool) (j : Fin 3) : F9 :=
  ∑ i : Fin 9, node i ^ j.val * quadraticDirection l c b i.castSucc

private def leading (l c : F9) : F9 :=
  qmoment l c true 0 * qmoment l c true 2 - (qmoment l c true 1)^2

private def f9PowC (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => f9Mul (f9PowC a n) a

private theorem f9OfNat_powC (a n : Nat) : f9OfNat a ^ n = f9OfNat (f9PowC a n) := by
  induction n with
  | zero => exact f9OfNat_one.symm
  | succ n ih => rw [pow_succ, ih, f9OfNat_mul]; rfl

private def qdirCode (l c : Nat) (b : Bool) (i : Nat) : Nat :=
  if i < 9 then
    let num := if b then 1 else i
    let den := f9Add (f9Add (f9Mul i i) (f9Mul l i)) c
    f9Mul num (f9Inv den)
  else 0

private def qmomentCode (l c : Nat) (b : Bool) (j : Nat) : Nat :=
  f9SumAux (fun i => f9Mul (f9PowC i j) (qdirCode l c b i)) 9

private def leadingCode (l c : Nat) : Nat :=
  f9Sub (f9Mul (qmomentCode l c true 0) (qmomentCode l c true 2))
    (f9Mul (qmomentCode l c true 1) (qmomentCode l c true 1))

private def isIrredCode (l c : Nat) : Bool :=
  allBelow (fun x => f9Add (f9Add (f9Mul x x) (f9Mul l x)) c != 0) 9

private def checkMomentFactors : Bool :=
  allBelow (fun l => allBelow (fun c =>
    !isIrredCode l c ||
    (let m0f := qmomentCode l c false 0
     let m1f := qmomentCode l c false 1
     let m2f := qmomentCode l c false 2
     let m0t := qmomentCode l c true 0
     let m1t := qmomentCode l c true 1
     let m2t := qmomentCode l c true 2
     let ld := leadingCode l c
     (f9Sub (f9Mul m0f m2f) (f9Mul m1f m1f) == f9Mul c ld) &&
     (f9Sub (f9Add (f9Mul m0f m2t) (f9Mul m0t m2f)) (f9Mul 2 (f9Mul m1f m1t)) ==
       f9Mul (f9Neg l) ld) &&
     (ld != 0))) 9) 9

private theorem checkMomentFactors_ok : checkMomentFactors = true := rfl

private theorem qmoment_eq_f9OfNat (l c : F9) (b : Bool) (j : Fin 3) :
    qmoment l c b j = f9OfNat (qmomentCode (f9ToNat l) (f9ToNat c) b j.val) := by
  unfold qmoment qmomentCode
  refine f9OfNat_sum_fin _ _ fun i => ?_
  have hl : l = f9OfNat (f9ToNat l) := (f9OfNat_toNat l).symm
  have hc : c = f9OfNat (f9ToNat c) := (f9OfNat_toNat c).symm
  have hqd : quadraticDirection l c b i.castSucc =
      f9OfNat (qdirCode (f9ToNat l) (f9ToNat c) b i.val) := by
    simp only [quadraticDirection, qdirCode, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte,
      div_eq_mul_inv, sq]
    conv_lhs => rw [hl, hc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, node, fin9ToF9_eq_f9OfNat,
        f9OfNat_mul, f9OfNat_add, f9OfNat_inv]
    · simp only [↓reduceIte, node, fin9ToF9_eq_f9OfNat,
        ← f9OfNat_one, f9OfNat_mul, f9OfNat_add, f9OfNat_inv]
  rw [hqd]
  simp only [node, fin9ToF9_eq_f9OfNat, f9OfNat_powC, f9OfNat_mul]

private theorem moment_factors : ∀ l c : F9, (∀ x : F9, x^2 + l*x + c ≠ 0) →
    qmoment l c false 0 * qmoment l c false 2 - (qmoment l c false 1)^2 = c * leading l c ∧
    qmoment l c false 0 * qmoment l c true 2 + qmoment l c true 0 * qmoment l c false 2 -
      2*qmoment l c false 1*qmoment l c true 1 = -l * leading l c ∧ leading l c ≠ 0 := by
  intro l c hq
  have hirr : isIrredCode (f9ToNat l) (f9ToNat c) = true := by
    have hall : ∀ n, allBelow (fun x =>
        f9Add (f9Add (f9Mul x x) (f9Mul (f9ToNat l) x)) (f9ToNat c) != 0) n = true := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        refine allBelow_succ ?_ ih
        have hx := hq (f9OfNat k)
        rw [← f9OfNat_toNat l, ← f9OfNat_toNat c, sq, f9OfNat_mul, f9OfNat_mul,
          f9OfNat_add, f9OfNat_add, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff] at hx
        simp only [bne_iff_ne, ne_eq]
        intro hz
        exact hx (by simp [hz])
    exact hall 9
  have hMomentFactorsL := allBelow_spec checkMomentFactors_ok (f9ToNat_lt l)
  have hchk := allBelow_spec hMomentFactorsL (f9ToNat_lt c)
  simp only [hirr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  have hv0 : (0 : Fin 3).val = 0 := rfl
  have hv1 : (1 : Fin 3).val = 1 := rfl
  have hv2 : (2 : Fin 3).val = 2 := rfl
  have hld : leading l c = f9OfNat (leadingCode (f9ToNat l) (f9ToNat c)) := by
    simp only [leading, leadingCode, qmoment_eq_f9OfNat, sq, f9OfNat_mul, f9OfNat_sub,
      hv0, hv1, hv2]
  have h2 : (2 : F9) = f9OfNat 2 := rfl
  have hr1 : c * leading l c =
      f9OfNat (f9Mul (f9ToNat c) (leadingCode (f9ToNat l) (f9ToNat c))) := by
    rw [← f9OfNat_mul, f9OfNat_toNat, hld]
  have hr2 : -l * leading l c =
      f9OfNat (f9Mul (f9Neg (f9ToNat l)) (leadingCode (f9ToNat l) (f9ToNat c))) := by
    rw [← f9OfNat_mul, ← f9OfNat_neg, f9OfNat_toNat, hld]
  refine ⟨?_, ?_, ?_⟩
  · rw [hr1]
    simp only [qmoment_eq_f9OfNat, sq, f9OfNat_mul, f9OfNat_sub, hv0, hv1, hv2, hchk.1.1]
  · rw [hr2, mul_assoc (2 : F9)]
    simp only [qmoment_eq_f9OfNat, h2, f9OfNat_mul, f9OfNat_add, f9OfNat_sub,
      hv0, hv1, hv2, hchk.1.2]
  · rw [hld, ← f9OfNat_zero, ne_eq, f9OfNat_eq_iff]
    have hlt : leadingCode (f9ToNat l) (f9ToNat c) < 9 := by
      simp only [leadingCode, f9Sub, f9Add]; omega
    rw [Nat.mod_eq_of_lt hlt]
    exact hchk.2

private theorem evaluated (φ : F9 →+* K) (l c : F9) (t : K) (j : Fin 3) :
    moment φ j.val (quadraticHeight φ l c t) =
      φ (qmoment l c false j) + t*φ (qmoment l c true j) := by
  simp only [moment,quadraticHeight,qmoment,mul_add,sum_add_distrib,map_sum,map_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The first Hankel minor of the height cuts out its two reciprocal classes,
even after allowing coordinate shifts and arbitrary nonzero rescaling. -/
theorem quadratic_reciprocal_iff (φ : F9 →+* K) (l c : F9)
    (hq : ∀ x : F9, x^2 + l*x + c ≠ 0) (t : K) (ht : ∀ x, t ≠ φ x) :
    ReciprocalClass φ (quadraticHeight φ l c t) ↔ t^2 - φ l*t + φ c = 0 := by
  constructor
  · intro hr
    obtain ⟨e0,e1,hn⟩ := moment_factors l c hq
    have a0 := congrArg φ e0
    have a1 := congrArg φ e1
    have a2 := congrArg φ (show qmoment l c true 0 * qmoment l c true 2 -
      (qmoment l c true 1)^2 = leading l c from rfl)
    simp only [map_sub,map_pow,map_mul,map_neg,map_ofNat,map_add] at a0 a1 a2
    have hm := reciprocal_moment_det φ hr
    have h0 := evaluated φ l c t 0
    have h1 := evaluated φ l c t 1
    have h2 := evaluated φ l c t 2
    change moment φ 0 _ = _ at h0
    change moment φ 1 _ = _ at h1
    change moment φ 2 _ = _ at h2
    rw [h0,h1,h2] at hm
    have e : φ (leading l c) * (t^2 - φ l*t + φ c) = 0 := by
      linear_combination hm - a0 - t*a1 - t^2*a2
    exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero φ).mpr hn)
  · intro hp
    let s := t - φ l
    have hs (x : F9) : s ≠ φ x := by
      intro e
      apply ht (x+l)
      rw [map_add]
      dsimp only [s] at e
      linear_combination e
    refine ⟨s,hs,1,one_ne_zero,0,fun i => ?_⟩
    change quadraticHeight φ l c t i = (∑ j, (0 : K) * φ (base i j)) + _
    by_cases hi : i.val < 9
    · let x := node ⟨i.val,hi⟩
      have hden := (map_ne_zero φ).mpr (hq x)
      simp only [map_add,map_mul,map_pow] at hden
      simp only [quadraticHeight,quadraticDirection,hi,↓reduceDIte,Bool.false_eq_true,↓reduceIte,
        map_div₀,map_add,map_pow,map_mul,map_one,zero_mul,sum_const_zero,zero_add,one_mul]
      change φ x/(φ x^2 + φ l*φ x + φ c) + t*(1/(φ x^2 + φ l*φ x + φ c)) = (φ x-s)⁻¹
      calc
        _ = (φ x+t)/(φ x^2 + φ l*φ x + φ c) := by ring
        _ = (φ x-s)⁻¹ := by
          rw [← one_div,div_eq_div_iff hden (sub_ne_zero.mpr (hs x).symm)]
          dsimp only [s]
          linear_combination -hp
    · simp [quadraticHeight,quadraticDirection,hi]

end TruthMines.FanSubfieldObstruction.NrcSecant
