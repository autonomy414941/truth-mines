module

public import TruthMines.TsallisMutualInformation.NearOne
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.BaseSound
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Cert.BaseBridge

/-!
# Unconditional 3-Coordinate Monotone Base Case (`GmBase3NearOne`) on `d ∈ (0, 1/50]`

Discharges `GmBase3NearOne.{u}` (`NearOne.lean`) unconditionally across all finite coordinate types
`ι` and all `d ∈ (0, 1/50]` (`|ρ| ∈ [24/25, 1)`):

1. Factors any monotone Boolean function `g : (ι → Bool) → ℝ` with `(activeSet g).card ≤ 3` onto
   `f₃ : (Fin 3 → Bool) → ℝ` preserving `E`, `y_gm d`, `z_gm d`, `IsConst`, and `IsDictator`.
2. Classifies monotone 3-bit Boolean functions into `±1`, positive coordinate dictators (for which
   `y_gm d = z_gm d = 1 = nearOnePolyProfile 0`), and coordinate permutations of the seven
   representatives `baseFun (baseSets idx)` (`idx : Fin 7`).
3. Eliminates the `d → 0⁺` `0 / 0` boundary singularity algebraically by cancelling `√d` from
   `b_kern(p_c(d)) / s_gm(d)` and certifies strict positivity of
   `y_gm d f * z_gm d f - nearOnePolyProfile (E f) ^ 2` across all `7 × 8 = 56` quadratic-mesh
   subintervals `[j² / 3200, (j + 1)² / 3200]` (`j = 0..7`) via 64-bit dyadic interval arithmetic
   (`ivArith`, `decide +kernel`).
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open Finset
open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.Interval64
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

universe u

/-! ## 1. `√d`-Cancelled Generic `Arith` Evaluator for `y_gm * z_gm - S_poly(E f)²` -/

def nearOnePhatList : List Int :=
  [1000000000, 205940967, 263733060, -1448740511, 7618971041,
   -20492673192, 31055943839, -24640713231, 8138614282]

def hornerNearOne {α : Type} (A : Arith α) (cs : List Int) (u : α) : α :=
  cs.foldr (fun c acc => A.add (A.ofRat c 1000000000) (A.mul u acc)) (A.ofInt 0)

def nearOnePolyA {α : Type} (A : Arith α) (m : α) : α :=
  let u := A.sq m
  A.mul (A.sub (A.ofInt 1) u) (hornerNearOne A nearOnePhatList u)

def qTermA {α : Type} (A : Arith α) (d : α) (c y : Nat) : α :=
  let om := A.sub (A.ofInt 1) d
  if (ptOf c 0 != ptOf y 0) then
    A.mul (if (ptOf c 1 != ptOf y 1) then d else om) (if (ptOf c 2 != ptOf y 2) then d else om)
  else if (ptOf c 1 != ptOf y 1) then
    A.mul om (if (ptOf c 2 != ptOf y 2) then d else om)
  else A.mul om om

def qSumA {α : Type} (A : Arith α) (d : α) (mem : Nat → Bool) (target : Bool) (c : Nat) : α :=
  (List.range 8).foldl
    (fun acc y => if (mem y == target) then A.add acc (qTermA A d c y) else acc)
    (A.ofInt 0)

def yzTermCoreA {α : Type} (A : Arith α) (d p omP prodOverD : α) (isY : Bool) : α :=
  let omD := A.sub (A.ofInt 1) d
  let numS := A.add (A.add (A.sqrt d) (A.sqrt omD)) (A.ofInt 1)
  let rad := A.sqrt (A.div prodOverD omD)
  let denP := A.add (A.add (A.sqrt p) (A.sqrt omP)) (A.ofInt 1)
  let bOverS := A.mul rad (A.div numS denP)
  let bp := A.div (A.mul (A.ofInt 4) (A.sqrt (A.mul p omP))) denP
  let btail := A.mul bp (A.add
    (A.add (A.ofRat 672 1000) (A.mul (A.ofRat (-174) 1000) bp))
    (A.mul (A.ofRat 197 1000) (A.sq bp)))
  let gden := A.add (A.ofInt 1) btail
  let fac := A.div (A.add (A.mul (A.ofInt 2) (if isY then p else omP)) btail) gden
  A.mul bOverS fac

def yzTermA {α : Type} (A : Arith α) (d : α) (mem : Nat → Bool) (isY : Bool) (c : Nat) : α :=
  if mem c then
    let q := qSumA A d mem false c
    let omP := A.mul d q
    let p := A.sub (A.ofInt 1) omP
    yzTermCoreA A d p omP (A.mul p q) isY
  else
    let q := qSumA A d mem true c
    let p := A.mul d q
    let omP := A.sub (A.ofInt 1) p
    yzTermCoreA A d p omP (A.mul q omP) isY

def yzAvgA {α : Type} (A : Arith α) (d : α) (mem : Nat → Bool) (isY : Bool) : α :=
  A.mul
    ((List.range 8).foldl (fun acc c => A.add acc (yzTermA A d mem isY c)) (A.ofInt 0))
    (A.ofRat 1 8)

def gmBaseGapA {α : Type} (A : Arith α) (idx : Nat) (d : α) : α :=
  let mem := memOf idx
  let yv := yzAvgA A d mem true
  let zv := yzAvgA A d mem false
  let sEf := nearOnePolyA A (Ef A mem)
  A.sub (A.mul yv zv) (A.sq sEf)

/-! ## 2. Relational Parametricity (`gmBaseGapA_rel`) & Kernel Check -/

section Rel

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

private lemma hornerNearOne_rel (h : ArithRel A B R) {u : α} {u' : β} (hu : R u u') :
    ∀ cs : List Int, R (hornerNearOne A cs u) (hornerNearOne B cs u')
  | [] => h.ofInt 0
  | c :: rest => h.add (h.ofRat c 1000000000) (h.mul hu (hornerNearOne_rel h hu rest))

private lemma nearOnePolyA_rel (h : ArithRel A B R) {m : α} {m' : β} (hm : R m m') :
    R (nearOnePolyA A m) (nearOnePolyA B m') :=
  h.mul (h.sub (h.ofInt 1) (h.sq hm)) (hornerNearOne_rel h (h.sq hm) nearOnePhatList)

private lemma qTermA_rel (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d') (c y : Nat) :
    R (qTermA A d c y) (qTermA B d' c y) := by
  unfold qTermA; dsimp only
  have hom := h.sub (h.ofInt 1) hd
  cases (ptOf c 0 != ptOf y 0) <;> cases (ptOf c 1 != ptOf y 1) <;> cases (ptOf c 2 != ptOf y 2) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact h.mul (by assumption) (by assumption)

private lemma qSumA_rel (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d')
    (mem : Nat → Bool) (target : Bool) (c : Nat) :
    R (qSumA A d mem target c) (qSumA B d' mem target c) := by
  unfold qSumA
  refine foldl_rel (fun _ _ y hab => ?_) _ (h.ofInt 0)
  split_ifs
  · exact h.add hab (qTermA_rel h hd c y)
  · exact hab

private lemma yzTermCoreA_rel (h : ArithRel A B R)
    {d p omP prod : α} {d' p' omP' prod' : β}
    (hd : R d d') (hp : R p p') (homP : R omP omP') (hprod : R prod prod') (isY : Bool) :
    R (yzTermCoreA A d p omP prod isY) (yzTermCoreA B d' p' omP' prod' isY) := by
  unfold yzTermCoreA; dsimp only
  have homD := h.sub (h.ofInt 1) hd
  have hnumS := h.add (h.add (h.sqrt hd) (h.sqrt homD)) (h.ofInt 1)
  have hrad := h.sqrt (h.div hprod homD)
  have hdenP := h.add (h.add (h.sqrt hp) (h.sqrt homP)) (h.ofInt 1)
  have hbOverS := h.mul hrad (h.div hnumS hdenP)
  have hbp := h.div (h.mul (h.ofInt 4) (h.sqrt (h.mul hp homP))) hdenP
  have hbtail := h.mul hbp (h.add
    (h.add (h.ofRat 672 1000) (h.mul (h.ofRat (-174) 1000) hbp))
    (h.mul (h.ofRat 197 1000) (h.sq hbp)))
  have hgden := h.add (h.ofInt 1) hbtail
  cases isY <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact h.mul hbOverS (h.div (h.add (h.mul (h.ofInt 2) homP) hbtail) hgden)
  · exact h.mul hbOverS (h.div (h.add (h.mul (h.ofInt 2) hp) hbtail) hgden)

private lemma yzTermA_rel (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d')
    (mem : Nat → Bool) (isY : Bool) (c : Nat) :
    R (yzTermA A d mem isY c) (yzTermA B d' mem isY c) := by
  unfold yzTermA
  cases mem c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hq := qSumA_rel h hd mem true c
    have hp := h.mul hd hq
    have homP := h.sub (h.ofInt 1) hp
    exact yzTermCoreA_rel h hd hp homP (h.mul hq homP) isY
  · have hq := qSumA_rel h hd mem false c
    have homP := h.mul hd hq
    have hp := h.sub (h.ofInt 1) homP
    exact yzTermCoreA_rel h hd hp homP (h.mul hp hq) isY

private lemma yzAvgA_rel (h : ArithRel A B R) {d : α} {d' : β} (hd : R d d')
    (mem : Nat → Bool) (isY : Bool) :
    R (yzAvgA A d mem isY) (yzAvgA B d' mem isY) :=
  h.mul (foldl_rel (fun _ _ c hab => h.add hab (yzTermA_rel h hd mem isY c)) _ (h.ofInt 0))
    (h.ofRat 1 8)

theorem gmBaseGapA_rel (h : ArithRel A B R) (idx : Nat) {d : α} {d' : β} (hd : R d d') :
    R (gmBaseGapA A idx d) (gmBaseGapA B idx d') :=
  h.sub (h.mul (yzAvgA_rel h hd (memOf idx) true) (yzAvgA_rel h hd (memOf idx) false))
    (h.sq (nearOnePolyA_rel h (BaseOrbit.Ef_rel h (memOf idx))))

end Rel

def ivSpan (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Iv :=
  Iv.hullUp (ivOfRat n1 d1) (ivOfRat n2 d2)

theorem ivSpan_mem {n1 : Int} {d1 : Nat} {n2 : Int} {d2 : Nat} {x : ℝ}
    (h1 : (n1 : ℝ) / (d1 : ℝ) ≤ x) (h2 : x ≤ (n2 : ℝ) / (d2 : ℝ)) :
    (ivSpan n1 d1 n2 d2).mem x :=
  Iv.mem_hullUp (ivOfRat_mem n1 d1) (ivOfRat_mem n2 d2) h1 h2

def checkBase3All : Bool :=
  (List.range 7).all fun idx =>
    (List.range 8).all fun j =>
      let n1 : Int := Int.ofNat (j * j)
      let n2 : Int := Int.ofNat ((j + 1) * (j + 1))
      Iv.posB (gmBaseGapA ivArith idx (ivSpan n1 3200 n2 3200))

theorem certBase3All : checkBase3All = true := by decide +kernel

/-! ## 3. Real Semantics of `gmBaseGapA` & `GmBase3NearOne` Proof -/

private lemma nearOnePolyA_real (m : ℝ) :
    nearOnePolyA realArith m = nearOnePolyProfile m := by
  have h0 : nearOneCoefs 0 = 205940967 := rfl
  have h1 : nearOneCoefs 1 = 263733060 := rfl
  have h2 : nearOneCoefs 2 = -1448740511 := rfl
  have h3 : nearOneCoefs 3 = 7618971041 := rfl
  have h4 : nearOneCoefs 4 = -20492673192 := rfl
  have h5 : nearOneCoefs 5 = 31055943839 := rfl
  have h6 : nearOneCoefs 6 = -24640713231 := rfl
  have h7 : nearOneCoefs 7 = 8138614282 := rfl
  unfold nearOnePolyA hornerNearOne nearOnePhatList nearOnePolyProfile nearOnePhat
  simp only [List.foldr, rA_add, rA_sub, rA_mul, rA_sq, rA_ofRat, rA_ofInt,
    h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

private lemma kfac_one_sub_two_d (d : ℝ) (a b : Bool) :
    kfac (1 - 2 * d) a b = if (a != b) then d else 1 - d := by
  cases a <;> cases b <;> simp [kfac] <;> ring

private lemma d_mul_qTermA_real (d : ℝ) {c y : Nat} (hc : c < 8) (hy : y < 8) (hne : c ≠ y) :
    d * qTermA realArith d c y = ∏ i : Fin 3, kfac (1 - 2 * d) (ptOf c i) (ptOf y i) := by
  rw [Fin.prod_univ_three]
  simp only [kfac_one_sub_two_d, qTermA, rA_sub, rA_mul, rA_ofInt]
  push_cast
  have hdiff : ((ptOf c 0 != ptOf y 0) || (ptOf c 1 != ptOf y 1) || (ptOf c 2 != ptOf y 2)) = true := by
    by_contra hall
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at hall
    have hpt : ptOf c = ptOf y := by
      funext i
      fin_cases i
      · exact hall.1.1
      · exact hall.1.2
      · exact hall.2
    have hcode : (⟨c, hc⟩ : Fin 8) = ⟨y, hy⟩ := by
      have h1 := code3_ptOf ⟨c, hc⟩
      have h2 := code3_ptOf ⟨y, hy⟩
      rw [hpt] at h1
      exact Fin.ext (h1.symm.trans h2)
    exact hne (congrArg Fin.val hcode)
  cases h0 : (ptOf c 0 != ptOf y 0) <;>
    cases h1 : (ptOf c 1 != ptOf y 1) <;>
    cases h2 : (ptOf c 2 != ptOf y 2)
  · simp [h0, h1, h2] at hdiff
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]; ring

private lemma d_mul_qSumA_real (d : ℝ) (idx : Fin 7) {c : Nat} (hc : c < 8)
    (target : Bool) (hnot : memOf idx.val c ≠ target) :
    d * qSumA realArith d (memOf idx.val) target c =
      wsum realArith (1 - 2 * d) (memOf idx.val) target c := by
  unfold qSumA wsum
  simp only [rA_add]
  rw [foldl_range_ite (fun y => (memOf idx.val y == target) = true)
        (fun y => qTermA realArith d c y),
      foldl_range_ite (fun y => memOf idx.val y = target)
        (fun y => wt realArith (1 - 2 * d) c y),
      rA_ofInt]
  push_cast
  rw [zero_add, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy8 : y < 8 := Finset.mem_range.mp hy
  by_cases hmy : memOf idx.val y = target
  · have hbeq : (memOf idx.val y == target) = true := beq_iff_eq.mpr hmy
    rw [ite_eq_left_of_eq_true _ _ (eq_true hbeq), ite_eq_left_of_eq_true _ _ (eq_true hmy), wt_real]
    refine d_mul_qTermA_real d hc hy8 ?_
    intro heq
    subst heq
    exact hnot hmy
  · have hbeq : ¬ ((memOf idx.val y == target) = true) := by
      rw [beq_iff_eq]; exact hmy
    rw [ite_eq_right_of_eq_false _ _ (eq_false hbeq), ite_eq_right_of_eq_false _ _ (eq_false hmy), mul_zero]

private lemma b_kern_rationalized {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    b_kern p = 4 * Real.sqrt (p * (1 - p)) / (Real.sqrt p + Real.sqrt (1 - p) + 1) := by
  have hden_pos : 0 < Real.sqrt p + Real.sqrt (1 - p) + 1 := by positivity
  rw [eq_div_iff hden_pos.ne']
  unfold b_kern tsallisHalf s1
  have hsq1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsq2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_mul hp0]
  nlinarith

private lemma qSumA_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (mem : Nat → Bool)
    (target : Bool) (c : Nat) :
    0 ≤ qSumA realArith d mem target c := by
  unfold qSumA
  simp only [rA_add]
  rw [foldl_range_ite (fun y => (mem y == target) = true) (fun y => qTermA realArith d c y),
      rA_ofInt]
  push_cast
  rw [zero_add]
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · unfold qTermA
    simp only [rA_sub, rA_mul, rA_ofInt]
    push_cast
    have hom : 0 ≤ 1 - d := by linarith
    split_ifs <;> positivity
  · exact le_rfl

private lemma yzTermCoreA_real {d p0 prodR : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hprod0 : 0 ≤ prodR) (hprod_id : p0 * (1 - p0) = d * prodR) :
    yzTermCoreA realArith d p0 (1 - p0) prodR true = G_kern p0 / s_gm d ∧
    yzTermCoreA realArith d p0 (1 - p0) prodR false = G_kern (1 - p0) / s_gm d := by
  have hs_pos : 0 < s_gm d := s_gm_pos hd0 hd1
  have homD_pos : 0 < 1 - d := by linarith
  have hnumS_pos : 0 < Real.sqrt d + Real.sqrt (1 - d) + 1 := by positivity
  have hdenP_pos : 0 < Real.sqrt p0 + Real.sqrt (1 - p0) + 1 := by positivity
  have hb_over_s :
      Real.sqrt (prodR / (1 - d)) *
        ((Real.sqrt d + Real.sqrt (1 - d) + 1) / (Real.sqrt p0 + Real.sqrt (1 - p0) + 1)) =
      b_kern p0 / s_gm d := by
    unfold s_gm
    rw [b_kern_rationalized hp0 hp1, b_kern_rationalized hd0.le hd1.le]
    have hs_rad : Real.sqrt (p0 * (1 - p0)) / Real.sqrt (d * (1 - d)) =
        Real.sqrt (prodR / (1 - d)) := by
      rw [hprod_id, Real.sqrt_mul hd0.le, Real.sqrt_mul hd0.le,
          mul_div_mul_left _ _ (Real.sqrt_pos.mpr hd0).ne', Real.sqrt_div hprod0]
    have hd_rad_pos : 0 < Real.sqrt (d * (1 - d)) := Real.sqrt_pos.mpr (mul_pos hd0 homD_pos)
    rw [← hs_rad]
    field_simp [hnumS_pos.ne', hdenP_pos.ne', hd_rad_pos.ne']
  have hbp_eq : 4 * Real.sqrt (p0 * (1 - p0)) / (Real.sqrt p0 + Real.sqrt (1 - p0) + 1) =
      b_kern p0 := (b_kern_rationalized hp0 hp1).symm
  have hgden_pos : 0 < G_kern_den p0 := lt_of_lt_of_le zero_lt_one (G_kern_den_ge_one hp0 hp1)
  have hgden_sym : G_kern_den (1 - p0) = G_kern_den p0 := by unfold G_kern_den; rw [b_kern_symm]
  have hbtail_eq : b_kern p0 * (672 / 1000 + -174 / 1000 * b_kern p0 + 197 / 1000 * b_kern p0 ^ 2) =
      G_kern_den p0 - 1 := by
    unfold G_kern_den cL_gm cU_gm cV_gm; ring
  unfold yzTermCoreA
  dsimp only
  simp only [rA_add, rA_sub, rA_mul, rA_div, rA_sqrt, rA_sq, rA_ofInt, rA_ofRat,
    Bool.false_eq_true, ↓reduceIte]
  push_cast
  rw [hbp_eq, hbtail_eq, show (1 : ℝ) + (G_kern_den p0 - 1) = G_kern_den p0 by ring, hb_over_s]
  constructor
  · unfold G_kern
    field_simp [hs_pos.ne', hgden_pos.ne']
    ring
  · unfold G_kern
    rw [b_kern_symm, hgden_sym]
    field_simp [hs_pos.ne', hgden_pos.ne']
    ring

private lemma yzTermA_real {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (idx : Fin 7)
    {c : Nat} (hc : c < 8) :
    let p0 := (1 + T (1 - 2 * d) (baseFun (baseSets idx)) (ptOf c)) / 2
    yzTermA realArith d (memOf idx.val) true c = G_kern p0 / s_gm d ∧
    yzTermA realArith d (memOf idx.val) false c = G_kern (1 - p0) / s_gm d := by
  dsimp only
  set f := baseFun (baseSets idx)
  set p0 := (1 + T (1 - 2 * d) f (ptOf c)) / 2
  have hfB : IsBoolean f := fun x => by unfold f baseFun; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hρ : |1 - 2 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hT := abs_le.mp (abs_T_le_one hρ (Compression.isBounded_of_isBoolean hfB) (ptOf c))
  have hp0_lo : 0 ≤ p0 := by dsimp [p0]; linarith
  have hp0_hi : p0 ≤ 1 := by dsimp [p0]; linarith
  unfold yzTermA
  by_cases hmc : memOf idx.val c = true
  · have hw := d_mul_qSumA_real d idx hc false (by simp [hmc])
    rw [wsum_false, ← one_sub_half] at hw
    change d * qSumA realArith d (memOf idx.val) false c = 1 - p0 at hw
    have hq0 := qSumA_nonneg hd0.le hd1.le (memOf idx.val) false c
    simp only [hmc, ↓reduceIte, rA_sub, rA_mul, rA_ofInt]
    push_cast
    have hp_eq : 1 - d * qSumA realArith d (memOf idx.val) false c = p0 := by linarith
    rw [hp_eq, hw]
    exact yzTermCoreA_real hd0 hd1 hp0_lo hp0_hi (mul_nonneg hp0_lo hq0)
      (by linear_combination -p0 * hw)
  · have hmc_f : memOf idx.val c = false := Bool.eq_false_iff.mpr hmc
    have hw := d_mul_qSumA_real d idx hc true (by simp [hmc_f])
    rw [wsum_true, ← half_one_add_T] at hw
    change d * qSumA realArith d (memOf idx.val) true c = p0 at hw
    have hq0 := qSumA_nonneg hd0.le hd1.le (memOf idx.val) true c
    simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, rA_sub, rA_mul, rA_ofInt]
    push_cast
    rw [hw]
    exact yzTermCoreA_real hd0 hd1 hp0_lo hp0_hi (mul_nonneg hq0 (by linarith))
      (by linear_combination -(1 - p0) * hw)

private lemma gmBaseGapA_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (idx : Fin 7) :
    gmBaseGapA realArith idx.val d =
      y_gm d (baseFun (baseSets idx)) * z_gm d (baseFun (baseSets idx)) -
        nearOnePolyProfile (E (baseFun (baseSets idx))) ^ 2 := by
  set f := baseFun (baseSets idx)
  have hy : yzAvgA realArith d (memOf idx.val) true = y_gm d f := by
    unfold yzAvgA y_gm E
    simp only [rA_mul, rA_add, rA_ofInt, rA_ofRat, foldl_range_add, sum_cube3]
    push_cast
    rw [zero_add, Finset.sum_congr rfl fun c hc => (yzTermA_real hd0 hd1 idx (Finset.mem_range.mp hc)).1]
    simp only [Fintype.card_fin, ← Finset.sum_div]
    norm_num; ring
  have hz : yzAvgA realArith d (memOf idx.val) false = z_gm d f := by
    unfold yzAvgA z_gm E
    simp only [rA_mul, rA_add, rA_ofInt, rA_ofRat, foldl_range_add, sum_cube3]
    push_cast
    have hpt : ∀ c ∈ Finset.range 8,
        yzTermA realArith d (memOf idx.val) false c =
          G_kern ((1 - T (1 - 2 * d) f (ptOf c)) / 2) / s_gm d := by
      intro c hc
      rw [(yzTermA_real hd0 hd1 idx (Finset.mem_range.mp hc)).2]
      exact congrArg (fun u => G_kern u / s_gm d) (by ring)
    rw [zero_add, Finset.sum_congr rfl hpt]
    simp only [Fintype.card_fin, ← Finset.sum_div]
    norm_num; ring
  unfold gmBaseGapA
  rw [rA_sub, rA_mul, rA_sq, hy, hz, Ef_real, nearOnePolyA_real]

private lemma base3_idx_lt {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 50) (idx : Fin 7) :
    nearOnePolyProfile (E (baseFun (baseSets idx))) <
      Real.sqrt (y_gm d (baseFun (baseSets idx)) * z_gm d (baseFun (baseSets idx))) := by
  set f := baseFun (baseSets idx)
  have hd_lt1 : d < 1 := by linarith
  have hcov : ∃ j : Fin 8,
      ((j.val * j.val : Nat) : ℝ) / 3200 ≤ d ∧
        d ≤ (((j.val + 1) * (j.val + 1) : Nat) : ℝ) / 3200 := by
    by_cases h0 : d ≤ 1 / 3200
    · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h1 : d ≤ 4 / 3200
    · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h2 : d ≤ 9 / 3200
    · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h3 : d ≤ 16 / 3200
    · exact ⟨3, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h4 : d ≤ 25 / 3200
    · exact ⟨4, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h5 : d ≤ 36 / 3200
    · exact ⟨5, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h6 : d ≤ 49 / 3200
    · exact ⟨6, by norm_num; linarith, by norm_num; linarith⟩
    exact ⟨7, by norm_num; linarith, by norm_num; linarith⟩
  obtain ⟨j, hjLo, hjHi⟩ := hcov
  have hall1 : (List.range 8).all (fun j' =>
      let n1 : Int := Int.ofNat (j' * j')
      let n2 : Int := Int.ofNat ((j' + 1) * (j' + 1))
      Iv.posB (gmBaseGapA ivArith idx.val (ivSpan n1 3200 n2 3200))) = true :=
    List.all_eq_true.mp certBase3All idx.val (List.mem_range.mpr idx.isLt)
  have hposB : Iv.posB (gmBaseGapA ivArith idx.val
      (ivSpan (Int.ofNat (j.val * j.val)) 3200 (Int.ofNat ((j.val + 1) * (j.val + 1))) 3200)) = true :=
    List.all_eq_true.mp hall1 j.val (List.mem_range.mpr j.isLt)
  have hmem : (ivSpan (Int.ofNat (j.val * j.val)) 3200
      (Int.ofNat ((j.val + 1) * (j.val + 1))) 3200).mem d :=
    ivSpan_mem (by simpa using hjLo) (by simpa using hjHi)
  have hgap_pos : 0 < gmBaseGapA realArith idx.val d :=
    Iv.pos_of_posB hposB (gmBaseGapA_rel ivArith_rel idx.val hmem)
  rw [gmBaseGapA_real_eq hd0 hd_lt1 idx] at hgap_pos
  have hfB : IsBoolean f := fun x => by unfold f baseFun; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hEf_abs : |E f| ≤ 1 := abs_le.mpr
    ⟨by rw [← E_const (ι := Fin 3) (-1)]; exact E_mono fun x => (abs_le.mp (Compression.isBounded_of_isBoolean hfB x)).1,
     by rw [← E_const (ι := Fin 3) 1]; exact E_mono fun x => (abs_le.mp (Compression.isBounded_of_isBoolean hfB x)).2⟩
  have hS_nn : 0 ≤ nearOnePolyProfile (E f) := nearOnePolyProfile_nonneg hEf_abs
  rw [← Real.sqrt_sq hS_nn]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-! ## 4. Coordinate-Projection Invariance, 3-Bit Classification & `GmBase3NearOne` -/

private lemma fc_eq_zero_of_not_mem_activeSet_nearOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} {i : ι} (hiS : i ∈ S) (hi : i ∉ activeSet f) :
    fc f S = 0 := by
  have hna : ∀ x, f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    by_contra hne
    apply hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hne⟩
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi S x)]
  have hzero : secS i (fun x => f x * chi S x) = fun _ => 0 := by
    funext x
    unfold secS
    dsimp only
    have hchi : ∀ b : Bool, chi S (Function.update x i b) =
        sgn b * ∏ j ∈ S.erase i, sgn (x j) := by
      intro b
      unfold chi
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hna x, hchi true, hchi false]
    simp [sgn]
  rw [hzero, E_const]

private lemma eq_of_eq_on_activeSet_nearOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : ∀ i ∈ activeSet f, x i = y i) :
    f x = f y := by
  rw [fourier_expansion f x, fourier_expansion f y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ activeSet f
  · congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hS hi)]
  · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
    rw [fc_eq_zero_of_not_mem_activeSet_nearOne hiS hiA, zero_mul, zero_mul]

private lemma chi_comp_proj_nearOne {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (U : Finset α) (x : β → Bool) :
    chi U (fun a => x (emb a)) = chi (U.map emb) x := by
  unfold chi
  rw [Finset.prod_map]

private lemma E_comp_proj_nearOne {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (g : (α → Bool) → ℝ) :
    E (fun x : β → Bool => g (fun a => x (emb a))) = E g := by
  have hchi_eq : ∀ S : Finset β, E (chi S) = if S = ∅ then 1 else 0 := by
    intro S
    have h := E_chi_mul_chi S ∅
    simpa only [chi_empty, mul_one] using h
  have hg : (fun x : β → Bool => g (fun a => x (emb a))) =
      fun x => ∑ U : Finset α, fc g U * chi (U.map emb) x := by
    funext x
    rw [fourier_expansion g (fun a => x (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj_nearOne]
  rw [hg, E_sum]
  simp_rw [E_smul, hchi_eq, Finset.map_eq_empty]
  simp [fc_empty]

private lemma T_comp_proj_nearOne {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (ρ : ℝ) (g : (α → Bool) → ℝ) (x : β → Bool) :
    T ρ (fun y : β → Bool => g (fun a => y (emb a))) x = T ρ g (fun a => x (emb a)) := by
  have hT_sum : ∀ (s : Finset (Finset α)) (F : Finset α → (β → Bool) → ℝ),
      T ρ (fun y => ∑ c ∈ s, F c y) x = ∑ c ∈ s, T ρ (F c) x := by
    intro s F
    unfold T
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hg : (fun y : β → Bool => g (fun a => y (emb a))) =
      fun y => ∑ U : Finset α, fc g U * chi (U.map emb) y := by
    funext y
    rw [fourier_expansion g (fun a => y (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj_nearOne]
  rw [hg, hT_sum, T_eq_sum_fc]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [T_smul, T_chi, Finset.card_map, ← chi_comp_proj_nearOne]
  ring

private def eval3Cube (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 3 → Bool) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => b0
  | true,  false, false => b1
  | false, true,  false => b2
  | true,  true,  false => b3
  | false, false, true  => b4
  | true,  false, true  => b5
  | false, true,  true  => b6
  | true,  true,  true  => b7

private def mono3Cube (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 || b1) && (!b0 || b2) && (!b0 || b4) &&
  (!b1 || b3) && (!b1 || b5) && (!b2 || b3) &&
  (!b2 || b6) && (!b4 || b5) && (!b4 || b6) &&
  (!b3 || b7) && (!b5 || b7) && (!b6 || b7)

private lemma classify_mono3Cube :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mono3Cube b0 b1 b2 b3 b4 b5 b6 b7 = true →
      (∀ x : Fin 3 → Bool, eval3Cube b0 b1 b2 b3 b4 b5 b6 b7 x = false) ∨
      (∀ x : Fin 3 → Bool, eval3Cube b0 b1 b2 b3 b4 b5 b6 b7 x = true) ∨
      (∃ i : Fin 3, ∀ x : Fin 3 → Bool, eval3Cube b0 b1 b2 b3 b4 b5 b6 b7 x = x i) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x : Fin 3 → Bool, eval3Cube b0 b1 b2 b3 b4 b5 b6 b7 x =
          decide (code3 (fun k => x (σ k)) ∈ baseSets idx)) := by
  decide

private def mkPt3 (b0 b1 b2 : Bool) : Fin 3 → Bool := ![b0, b1, b2]

private lemma classify_fin3_mono_nearOne {g : (Fin 3 → Bool) → ℝ}
    (hB : IsBoolean g) (hmono : Monotone g) :
    (∀ x, g x = -1) ∨ (∀ x, g x = 1) ∨ (∃ i : Fin 3, ∀ x, g x = sgn (x i)) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x, g x = baseFun (baseSets idx) (fun k => x (σ k))) := by
  classical
  let b (b0 b1 b2 : Bool) : Bool := decide (g (mkPt3 b0 b1 b2) = 1)
  have hb_sgn : ∀ b0 b1 b2, sgn (b b0 b1 b2) = g (mkPt3 b0 b1 b2) := by
    intro b0 b1 b2
    rcases hB (mkPt3 b0 b1 b2) with h | h <;> norm_num [b, h, sgn]
  have h_edge : ∀ {b0 b1 b2 c0 c1 c2 : Bool}, b0 ≤ c0 → b1 ≤ c1 → b2 ≤ c2 →
      (!b b0 b1 b2 || b c0 c1 c2) = true := by
    intro b0 b1 b2 c0 c1 c2 h0 h1 h2
    have hle : sgn (b b0 b1 b2) ≤ sgn (b c0 c1 c2) := by
      rw [hb_sgn, hb_sgn]
      exact hmono fun i => by fin_cases i <;> assumption
    cases hb1 : b b0 b1 b2 <;> cases hb2 : b c0 c1 c2 <;> simp
    norm_num [hb1, hb2, sgn] at hle
  have hmono8 : mono3Cube (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = true := by
    unfold mono3Cube
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact h_edge (by decide) (by decide) (by decide)
  have hgx : ∀ x : Fin 3 → Bool,
      g x = sgn (eval3Cube (b false false false) (b true false false) (b false true false)
        (b true true false) (b false false true) (b true false true)
        (b false true true) (b true true true) x) := by
    intro x
    have hpt : mkPt3 (x 0) (x 1) (x 2) = x := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [← hpt, ← hb_sgn (x 0) (x 1) (x 2)]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [eval3Cube, h0, h1, h2]
  rcases classify_mono3Cube _ _ _ _ _ _ _ _ hmono8 with h1 | h2 | ⟨i, hi⟩ | ⟨idx, σ, hidx⟩
  · left; intro x; rw [hgx x, h1 x]; rfl
  · right; left; intro x; rw [hgx x, h2 x]; rfl
  · right; right; left; exact ⟨i, fun x => by rw [hgx x, hi x]⟩
  · right; right; right
    refine ⟨idx, σ, fun x => ?_⟩
    rw [hgx x, hidx x]
    unfold baseFun sgn
    split_ifs <;> simp_all

private lemma yz_gm_dictator_fin3 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (k : Fin 3) :
    y_gm d (fun z : Fin 3 → Bool => sgn (z k)) = 1 ∧
    z_gm d (fun z : Fin 3 → Bool => sgn (z k)) = 1 := by
  have hs_pos : 0 < s_gm d := s_gm_pos hd0 hd1
  have hy : y_gm d (fun z : Fin 3 → Bool => sgn (z k)) = 1 := by
    unfold y_gm
    rw [div_eq_one_iff_eq hs_pos.ne']
    have hcomp := E_comp_not (fun x : Fin 3 → Bool =>
      G_kern ((1 + T (1 - 2 * d) (fun y => sgn (y k)) x) / 2))
    have hsum := E_add
      (fun x : Fin 3 → Bool => G_kern ((1 + T (1 - 2 * d) (fun y => sgn (y k)) x) / 2))
      (fun x : Fin 3 → Bool => G_kern ((1 + T (1 - 2 * d) (fun y => sgn (y k)) (fun j => !x j)) / 2))
    have hpt : (fun x : Fin 3 → Bool =>
        G_kern ((1 + T (1 - 2 * d) (fun y => sgn (y k)) x) / 2) +
          G_kern ((1 + T (1 - 2 * d) (fun y => sgn (y k)) (fun j => !x j)) / 2)) =
        fun _ => 2 * s_gm d := by
      funext x
      rw [T_sgn, T_sgn]
      cases hx : x k <;> simp only [sgn, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, mul_one, mul_neg]
      · rw [show (1 + -(1 - 2 * d)) / 2 = d by ring,
            show (1 + (1 - 2 * d)) / 2 = 1 - d by ring]
        exact G_kern_add_symm d
      · rw [show (1 + (1 - 2 * d)) / 2 = 1 - d by ring,
            show (1 + -(1 - 2 * d)) / 2 = d by ring, add_comm]
        exact G_kern_add_symm d
    rw [hpt, E_const, hcomp] at hsum
    linarith
  refine ⟨hy, ?_⟩
  rw [← y_gm_fDual]
  have hdual : fDual (fun z : Fin 3 → Bool => sgn (z k)) = fun z => sgn (z k) := by
    funext z; unfold fDual; cases hzk : z k <;> simp [hzk, sgn]
  rw [hdual, hy]

/-- **Unconditional 3-Bit Monotone Base Case (`GmBase3NearOne`)**:
every monotone Boolean function `g : (ι → Bool) → ℝ` with at most `3` active coordinates satisfies
`nearOnePolyProfile (E g) ≤ √(y_gm d g * z_gm d g)` across all `d ∈ (0, 1/50]`, with equality only
on constants and coordinate dictators. -/
theorem gmBase3NearOne_holds : GmBase3NearOne.{u} := by
  intro ι _ _ d hd0 hd1 g hg hmono hcard
  have hd_lt1 : d < 1 := by linarith
  classical
  let α := {i : ι // i ∈ activeSet g}
  have hcard_α : Fintype.card α ≤ Fintype.card (Fin 3) := by
    simpa [α, Fintype.card_coe] using hcard
  obtain ⟨emb3⟩ := Function.Embedding.nonempty_of_card_le hcard_α
  let emb_ι : α ↪ ι := Function.Embedding.subtype _
  let lift_ι (y : α → Bool) : ι → Bool :=
    fun i => if h : i ∈ activeSet g then y ⟨i, h⟩ else false
  let f_α (y : α → Bool) : ℝ := g (lift_ι y)
  have hg_eq : g = fun x : ι → Bool => f_α (fun a => x (emb_ι a)) := by
    funext x
    apply eq_of_eq_on_activeSet_nearOne
    intro i hi
    simp [lift_ι, hi, emb_ι]; rfl
  let f3 (z : Fin 3 → Bool) : ℝ := f_α (fun a => z (emb3 a))
  have hB3 : IsBoolean f3 := fun z => hg (lift_ι (fun a => z (emb3 a)))
  have hmono3 : Monotone f3 := by
    intro z1 z2 hz
    apply hmono
    intro i
    dsimp [lift_ι]
    split_ifs with hi
    · exact hz (emb3 ⟨i, hi⟩)
    · exact le_rfl
  have hEg : E g = E f3 := by
    rw [hg_eq, E_comp_proj_nearOne emb_ι f_α, ← E_comp_proj_nearOne emb3 f_α]
  have hTg : ∀ x : ι → Bool, T (1 - 2 * d) g x = T (1 - 2 * d) f_α (fun a => x (emb_ι a)) := by
    intro x; conv_lhs => rw [hg_eq]; exact T_comp_proj_nearOne emb_ι (1 - 2 * d) f_α x
  have hTf3 : ∀ z : Fin 3 → Bool, T (1 - 2 * d) f3 z = T (1 - 2 * d) f_α (fun a => z (emb3 a)) :=
    fun z => T_comp_proj_nearOne emb3 (1 - 2 * d) f_α z
  have hy_eq : y_gm d g = y_gm d f3 := by
    unfold y_gm
    simp_rw [hTg, hTf3]
    rw [E_comp_proj_nearOne emb_ι (fun y => G_kern ((1 + T (1 - 2 * d) f_α y) / 2)),
        E_comp_proj_nearOne emb3 (fun y => G_kern ((1 + T (1 - 2 * d) f_α y) / 2))]
  have hz_eq : z_gm d g = z_gm d f3 := by
    unfold z_gm
    simp_rw [hTg, hTf3]
    rw [E_comp_proj_nearOne emb_ι (fun y => G_kern ((1 - T (1 - 2 * d) f_α y) / 2)),
        E_comp_proj_nearOne emb3 (fun y => G_kern ((1 - T (1 - 2 * d) f_α y) / 2))]
  let lift3 (y : α → Bool) : Fin 3 → Bool :=
    fun k => if h : ∃ a : α, emb3 a = k then y (Classical.choose h) else false
  have hproj_lift3 : ∀ y : α → Bool, (fun a => lift3 y (emb3 a)) = y := by
    intro y; funext a
    have hex : ∃ a' : α, emb3 a' = emb3 a := ⟨a, rfl⟩
    dsimp [lift3]
    simp only [hex, ↓reduceDIte]
    rw [emb3.injective (Classical.choose_spec hex)]
  have hg_via_f3 : ∀ x : ι → Bool, g x = f3 (lift3 (fun a => x (emb_ι a))) := by
    intro x; conv_lhs => rw [hg_eq]
    exact congrArg f_α (hproj_lift3 (fun a => x (emb_ι a))).symm
  rcases classify_fin3_mono_nearOne hB3 hmono3 with hneg1 | hpos1 | ⟨k, hk⟩ | ⟨idx, σ, hidx⟩
  · have hf3_eq : f3 = fun _ => -1 := funext hneg1
    have hconst : IsConst g := fun x y => by rw [hg_via_f3 x, hg_via_f3 y, hf3_eq]
    rw [hEg, hf3_eq, E_const, nearOnePolyProfile_neg_one]
    exact ⟨Real.sqrt_nonneg _, fun _ => Or.inl hconst⟩
  · have hf3_eq : f3 = fun _ => 1 := funext hpos1
    have hconst : IsConst g := fun x y => by rw [hg_via_f3 x, hg_via_f3 y, hf3_eq]
    rw [hEg, hf3_eq, E_const, nearOnePolyProfile_one]
    exact ⟨Real.sqrt_nonneg _, fun _ => Or.inl hconst⟩
  · have hf3_eq : f3 = fun z => sgn (z k) := funext hk
    have hk_range : ∃ a : α, emb3 a = k := by
      by_contra hno
      have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
          (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
        funext a
        exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
      have heq : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
        dsimp [f3]; rw [hz]
      rw [hf3_eq] at heq
      norm_num [sgn] at heq
    obtain ⟨a, rfl⟩ := hk_range
    have hdict : IsDictator g := by
      refine ⟨a.val, Or.inl fun x => ?_⟩
      rw [hg_via_f3 x, hf3_eq]
      have h1 := congr_fun (hproj_lift3 (fun a' => x (emb_ι a'))) a
      dsimp only
      rw [h1]
      rfl
    obtain ⟨hy1, hz1⟩ := yz_gm_dictator_fin3 hd0 hd_lt1 (emb3 a)
    rw [hEg, hy_eq, hz_eq, hf3_eq, E_sgn, nearOnePolyProfile_zero, hy1, hz1]
    refine ⟨by norm_num, fun _ => Or.inr hdict⟩
  · have hf3_eq : f3 = fun z => baseFun (baseSets idx) (fun k => z (σ.toEmbedding k)) :=
      funext hidx
    have hEf_idx : E f3 = E (baseFun (baseSets idx)) := by
      rw [hf3_eq, E_comp_proj_nearOne σ.toEmbedding]
    have hT_idx : ∀ z, T (1 - 2 * d) f3 z =
        T (1 - 2 * d) (baseFun (baseSets idx)) (fun k => z (σ.toEmbedding k)) := by
      intro z; rw [hf3_eq]; exact T_comp_proj_nearOne σ.toEmbedding (1 - 2 * d) (baseFun (baseSets idx)) z
    have hy_idx : y_gm d f3 = y_gm d (baseFun (baseSets idx)) := by
      unfold y_gm
      simp_rw [hT_idx]
      rw [E_comp_proj_nearOne σ.toEmbedding
        (fun y => G_kern ((1 + T (1 - 2 * d) (baseFun (baseSets idx)) y) / 2))]
    have hz_idx : z_gm d f3 = z_gm d (baseFun (baseSets idx)) := by
      unfold z_gm
      simp_rw [hT_idx]
      rw [E_comp_proj_nearOne σ.toEmbedding
        (fun y => G_kern ((1 - T (1 - 2 * d) (baseFun (baseSets idx)) y) / 2))]
    have hlt := base3_idx_lt hd0 hd1 idx
    rw [hEg, hy_eq, hz_eq, hEf_idx, hy_idx, hz_idx]
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩

end TruthMines.TsallisMutualInformation
end
