/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact rational endpoint certificates for the classical stationary estimates

The finite arithmetic from the balanced-corner color-triple exclusion and
Bridge B Theorem 8 is evaluated using rational numbers and integer square
roots only. The inequalities below certify the numerical expressions;
they do not assume or prove the analytic stationary-field reduction.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

def certGrid : ℕ := 10^14

/-- Upward rounding of a nonnegative rational, matching the integer grid
used by the endpoint certificate. -/
def upRat (q : ℚ) : ℚ :=
  ((⌊q*(certGrid : ℚ)⌋+1 : ℤ) : ℚ)/(certGrid : ℚ)

private theorem upRat_eq_of_bracket (q : ℚ) (n : ℤ)
    (hlo : ((n-1:ℤ):ℚ) ≤ q*(certGrid:ℚ))
    (hhi : q*(certGrid:ℚ) < (n:ℚ)) :
    upRat q = (n:ℚ)/(certGrid:ℚ) := by
  have h : ⌊q*(certGrid:ℚ)⌋ = n-1 := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact hlo
    · push_cast
      linarith
  unfold upRat
  rw [h,sub_add_cancel]

/-- Integer ceiling followed by the outward integer square root. -/
def sqrtUpRat (q : ℚ) : ℚ :=
  let t := ⌈q*(certGrid : ℚ)^2⌉₊
  let m := Nat.sqrt t
  ((if m*m<t then m+1 else m : ℕ) : ℚ)/(certGrid : ℚ)

private theorem sqrtUpRat_eq_of_bracket (q : ℚ) (n : ℕ) (hn : 0<n)
    (hlo : (((n-1)^2 : ℕ):ℚ) < q*(certGrid:ℚ)^2)
    (hhi : q*(certGrid:ℚ)^2 ≤ ((n^2:ℕ):ℚ)) :
    sqrtUpRat q = (n:ℚ)/(certGrid:ℚ) := by
  let t := ⌈q*(certGrid:ℚ)^2⌉₊
  have htlo : (n-1)^2 < t := Nat.lt_ceil.mpr hlo
  have hthi : t ≤ n^2 := Nat.ceil_le.mpr hhi
  have ht : (if Nat.sqrt t*Nat.sqrt t<t then Nat.sqrt t+1 else Nat.sqrt t)=n := by
    by_cases h : t=n^2
    · simp [h,pow_two]
    · have hlt : t<n^2 := lt_of_le_of_ne hthi h
      have h1 := Nat.sqrt_lt'.mpr hlt
      have h2 := Nat.le_sqrt'.mpr htlo.le
      have he : Nat.sqrt t = n-1 := by omega
      rw [he]
      have h3 : (n-1)*(n-1)<t := by simpa [pow_two] using htlo
      rw [ite_eq_left h3]
      omega
  unfold sqrtUpRat
  change ((if Nat.sqrt t*Nat.sqrt t<t then Nat.sqrt t+1 else Nat.sqrt t : ℕ):ℚ)/_ = _
  rw [ht]

def gramProfileQ (r : ℚ) : ℚ := (1-r)^2*(1+2*r)

def colorRho : ℚ := 157/250
def colorMc : ℚ := 337/5000
def colorP : ℚ := 21/20
def colorClo : ℚ := 57088557/100000000
def colorChi : ℚ := 57088558/100000000
def colorT2 : ℚ := 1-colorMc^2/4
def colorTlo : ℚ := 99943199368441/100000000000000
def colorThi : ℚ := 49971599684221/50000000000000
def piUpperQ : ℚ := 314159265358980/100000000000000
def gnUpperQ : ℚ := 7418323/100000000
def totalEnergyUpperQ : ℚ := 2*(12/11)*piUpperQ^2
def energyRootUpperQ : ℚ := 92808797707221/20000000000000
def invRootSixUpperQ : ℚ := 40824829046387/100000000000000

theorem colorRootBracket :
    gramProfileQ colorChi ≤ colorRho^2 ∧ colorRho^2 ≤ gramProfileQ colorClo := by
  norm_num [gramProfileQ,colorChi,colorClo,colorRho]

theorem colorRoundingBounds :
    0 < colorTlo ∧ colorTlo^2 ≤ colorT2 ∧ colorT2 ≤ colorThi^2 ∧
      totalEnergyUpperQ ≤ energyRootUpperQ^2 ∧ (1/6:ℚ) ≤ invRootSixUpperQ^2 := by
  norm_num [colorTlo,colorT2,colorMc,colorThi,totalEnergyUpperQ,piUpperQ,
    energyRootUpperQ,invRootSixUpperQ]

theorem colorEndpointMonotonicity :
    (colorMc/colorTlo)^2*(1+2*colorClo) ≤ 4*colorClo^2 := by
  norm_num [colorMc,colorTlo,colorClo]

def colorPrefactor : ℚ :=
  8*colorRho + 12*colorChi*(colorMc/colorTlo) + 4*colorMc/(colorT2*colorTlo)

def colorEndpointRhs : ℚ :=
  colorPrefactor*invRootSixUpperQ*gnUpperQ/(colorP*(2-colorP))*energyRootUpperQ +
    ((3-colorP)/4)*colorPrefactor*colorMc*colorThi

/-- The sharp rational endpoint check for the Gram cap 157/250. -/
theorem colorEndpointStrict :
    colorEndpointRhs < 1 ∧ (6731/100000:ℚ) < colorMc := by
  norm_num [colorEndpointRhs,colorPrefactor,colorRho,colorChi,colorMc,colorTlo,colorT2,
    colorThi,invRootSixUpperQ,gnUpperQ,colorP,energyRootUpperQ]

/-! Four-step rational face-pair recurrence for the Bridge B cup loss.
Indices 0,...,5 are the unordered coordinate planes 01,02,03,12,13,23. -/

def planeAxes (p : Fin 6) : ℕ × ℕ := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] p

def planeIndex (i j : ℕ) : Fin 6 :=
  if min i j = 0 then
    if max i j = 1 then 0 else if max i j = 2 then 1 else 2
  else if min i j = 1 then
    if max i j = 2 then 3 else 4
  else 5

def cupRoundingFactor : ℚ := 10005/10000

@[ext] structure CupState where
  u : Fin 6 → ℚ
  t : Fin 6 → ℚ
  loss : ℚ
deriving DecidableEq

def cupPlaneA (k : ℕ) (p : Fin 6) : Fin 6 := planeIndex k (planeAxes p).1

def cupPlaneB (k : ℕ) (p : Fin 6) : Fin 6 := planeIndex k (planeAxes p).2

def cupDenominator (k : ℕ) (s : CupState) (p : Fin 6) : ℚ :=
  let i := (planeAxes p).1
  let j := (planeAxes p).2
  let A := s.u (cupPlaneA k p)
  let B := s.u (cupPlaneB k p)
  1-(if k<i then (A+B)^2 else if k<j then B^2 else 0)/8

def cupRawW (k : ℕ) (s : CupState) (p : Fin 6) : ℚ :=
  (s.u p+s.u (cupPlaneA k p)*s.u (cupPlaneB k p)/2)/cupDenominator k s p

def cupRawV (k : ℕ) (s : CupState) (p : Fin 6) : ℚ :=
  (s.t p+(s.u (cupPlaneA k p)*s.t (cupPlaneB k p)+
    s.u (cupPlaneB k p)*s.t (cupPlaneA k p))/4)/cupDenominator k s p

def cupRad (k : ℕ) (s : CupState) (p : Fin 6) (v : ℚ) : ℚ :=
  let a := cupPlaneA k p
  let b := cupPlaneB k p
  let A := s.u a
  let B := s.u b
  let I := s.t a
  let J := s.t b
  let Y := s.t p
  let delta : ℚ := if k=1 then 56/100 else 86/100
  (I+B*v/2)^2+((delta+B*Y)/2+(2*(A*J+B*I)+B^2*v)/4)^2

def cupRow (k : ℕ) (s : CupState) (p : Fin 6) : ℚ × ℚ × ℚ :=
  let i := (planeAxes p).1
  let j := (planeAxes p).2
  if k = i ∨ k = j then (s.u p,s.t p,0) else
  let l := 6-k-i-j
  let a := cupPlaneA k p
  let b := cupPlaneB k p
  let c := planeIndex k l
  let I := s.t a
  let J := s.t b
  let Y := s.t p
  let w := upRat (cupRawW k s p)
  let v := upRat (cupRawV k s p)
  let w' := if k<i then cupRoundingFactor*w else w
  let v' := if k<i then cupRoundingFactor*v else v
  let Y' := if k<i then ((1512/1000:ℚ)+4*cupRoundingFactor*w)*(I^2+J^2)/6
    else if k<j then J*sqrtUpRat (cupRad k s p v)/3
    else I*J/3
  (w',v',s.u c*Y'/3+(if k<l then (s.u c)^2*s.t c*Y/18 else 0))

def cupStep (k : ℕ) (s : CupState) : CupState :=
  ⟨fun p => (cupRow k s p).1,fun p => (cupRow k s p).2.1,
    s.loss + ∑ p : Fin 6, (cupRow k s p).2.2⟩

def bridgeMc : ℚ := 4/125

def cupStart : CupState := ⟨fun _ => bridgeMc*cupRoundingFactor, fun _ => cupRoundingFactor,0⟩

def cupState0 : CupState :=
  ⟨![(2001 : ℚ)/62500, (2001 : ℚ)/62500, (2001 : ℚ)/62500, (2001 : ℚ)/62500, (2001 : ℚ)/62500, (2001 : ℚ)/62500],
   ![(2001 : ℚ)/2000, (2001 : ℚ)/2000, (2001 : ℚ)/2000, (2001 : ℚ)/2000, (2001 : ℚ)/2000, (2001 : ℚ)/2000],
   (0 : ℚ)/1⟩

def cupState1 : CupState :=
  ⟨![(2001 : ℚ)/62500, (2001 : ℚ)/62500, (2001 : ℚ)/62500, (3256146452954679 : ℚ)/100000000000000000, (3256146452954679 : ℚ)/100000000000000000, (3256146452954679 : ℚ)/100000000000000000],
   ![(2001 : ℚ)/2000, (2001 : ℚ)/2000, (2001 : ℚ)/2000, (203509153309630419 : ℚ)/200000000000000000, (203509153309630419 : ℚ)/200000000000000000, (203509153309630419 : ℚ)/200000000000000000],
   (110716165520202650776342893 : ℚ)/6250000000000000000000000000⟩

def cupState2 : CupState :=
  ⟨![(2001 : ℚ)/62500, (81353891733 : ℚ)/2500000000000, (81353891733 : ℚ)/2500000000000, (3256146452954679 : ℚ)/100000000000000000, (3256146452954679 : ℚ)/100000000000000000, (3312569555255103 : ℚ)/100000000000000000],
   ![(2001 : ℚ)/2000, (12711545583279 : ℚ)/12500000000000, (12711545583279 : ℚ)/12500000000000, (203509153309630419 : ℚ)/200000000000000000, (203509153309630419 : ℚ)/200000000000000000, (51758899300838223 : ℚ)/50000000000000000],
   (15881217330485448335363729963224975200658935896296468071 : ℚ)/500000000000000000000000000000000000000000000000000000000⟩

def cupState3 : CupState :=
  ⟨![(3254580037201 : ℚ)/100000000000000, (81353891733 : ℚ)/2500000000000, (3308507562321 : ℚ)/100000000000000, (3256146452954679 : ℚ)/100000000000000000, (3310531596627 : ℚ)/100000000000000, (3312569555255103 : ℚ)/100000000000000000],
   ![(101705626162503 : ℚ)/100000000000000, (12711545583279 : ℚ)/12500000000000, (103390861322509 : ℚ)/100000000000000, (203509153309630419 : ℚ)/200000000000000000, (103454112394557 : ℚ)/100000000000000, (51758899300838223 : ℚ)/50000000000000000],
   (22087792547050429454507563495799320038038519079949573821 : ℚ)/500000000000000000000000000000000000000000000000000000000⟩

def cupState4 : CupState :=
  ⟨![(661868926263 : ℚ)/20000000000000, (1654476988221 : ℚ)/50000000000000, (3308507562321 : ℚ)/100000000000000, (3310978283849 : ℚ)/100000000000000, (3310531596627 : ℚ)/100000000000000, (3312569555255103 : ℚ)/100000000000000000],
   ![(103417019728557 : ℚ)/100000000000000, (4136192470551 : ℚ)/4000000000000, (103390861322509 : ℚ)/100000000000000, (25867017842559 : ℚ)/25000000000000, (103454112394557 : ℚ)/100000000000000, (51758899300838223 : ℚ)/50000000000000000],
   (27993115697013765450143205620008910908142634579949573821 : ℚ)/500000000000000000000000000000000000000000000000000000000⟩

theorem cupStart_exact : cupStart = cupState0 := by
  apply CupState.ext
  · funext p; fin_cases p <;> norm_num [cupStart,cupState0,bridgeMc,cupRoundingFactor]
  · funext p; fin_cases p <;> norm_num [cupStart,cupState0,bridgeMc,cupRoundingFactor]
  · norm_num [cupStart,cupState0]

private theorem cupRow_0_0 :
    cupRow 0 cupState0 0 = ((2001:ℚ)/62500,(2001:ℚ)/2000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,cupRoundingFactor]

private theorem cupRow_0_1 :
    cupRow 0 cupState0 1 = ((2001:ℚ)/62500,(2001:ℚ)/2000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,cupRoundingFactor]

private theorem cupRow_0_2 :
    cupRow 0 cupState0 2 = ((2001:ℚ)/62500,(2001:ℚ)/2000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_0_3 : upRat (cupRawW 0 cupState0 3) =
    (3254519193358:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,certGrid]

private theorem rowV_0_3 : upRat (cupRawV 0 cupState0 3) =
    (101703724792419:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,certGrid]

private theorem cupRow_0_3 :
    cupRow 0 cupState0 3 = ((3256146452954679:ℚ)/100000000000000000,(203509153309630419:ℚ)/200000000000000000,(36905388506734216925447631:ℚ)/6250000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_0_3, rowV_0_3]
  norm_num [cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem rowW_0_4 : upRat (cupRawW 0 cupState0 4) =
    (3254519193358:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,certGrid]

private theorem rowV_0_4 : upRat (cupRawV 0 cupState0 4) =
    (101703724792419:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,certGrid]

private theorem cupRow_0_4 :
    cupRow 0 cupState0 4 = ((3256146452954679:ℚ)/100000000000000000,(203509153309630419:ℚ)/200000000000000000,(36905388506734216925447631:ℚ)/6250000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_0_4, rowV_0_4]
  norm_num [cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem rowW_0_5 : upRat (cupRawW 0 cupState0 5) =
    (3254519193358:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,certGrid]

private theorem rowV_0_5 : upRat (cupRawV 0 cupState0 5) =
    (101703724792419:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,certGrid]

private theorem cupRow_0_5 :
    cupRow 0 cupState0 5 = ((3256146452954679:ℚ)/100000000000000000,(203509153309630419:ℚ)/200000000000000000,(36905388506734216925447631:ℚ)/6250000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_0_5, rowV_0_5]
  norm_num [cupPlaneA,cupPlaneB,cupState0,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_1_0 :
    cupRow 1 cupState1 0 = ((2001:ℚ)/62500,(2001:ℚ)/2000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_1_1 : upRat (cupRawW 1 cupState1 1) =
    (3254155669320:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem rowV_1_1 : upRat (cupRawV 1 cupState1 1) =
    (101692364666232:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem rowS_1_1 :
    sqrtUpRat (cupRad 1 cupState1 1 ((101692364666232:ℚ)/(certGrid:ℚ))) =
      (106898739704947:ℚ)/(certGrid:ℚ) := by
  apply sqrtUpRat_eq_of_bracket
  <;> norm_num [cupRad,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem cupRow_1_1 :
    cupRow 1 cupState1 1 = ((81353891733:ℚ)/2500000000000,(12711545583279:ℚ)/12500000000000,(31962862488880065587889088309603870816546045158919131:ℚ)/8000000000000000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_1_1, rowV_1_1, rowS_1_1]
  norm_num [cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem rowW_1_2 : upRat (cupRawW 1 cupState1 2) =
    (3254155669320:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem rowV_1_2 : upRat (cupRawV 1 cupState1 2) =
    (101692364666232:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem rowS_1_2 :
    sqrtUpRat (cupRad 1 cupState1 2 ((101692364666232:ℚ)/(certGrid:ℚ))) =
      (106898739704947:ℚ)/(certGrid:ℚ) := by
  apply sqrtUpRat_eq_of_bracket
  <;> norm_num [cupRad,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem cupRow_1_2 :
    cupRow 1 cupState1 2 = ((81353891733:ℚ)/2500000000000,(12711545583279:ℚ)/12500000000000,(31962862488880065587889088309603870816546045158919131:ℚ)/8000000000000000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_1_2, rowV_1_2, rowS_1_2]
  norm_num [cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_1_3 :
    cupRow 1 cupState1 3 = ((3256146452954679:ℚ)/100000000000000000,(203509153309630419:ℚ)/200000000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,cupRoundingFactor]

private theorem cupRow_1_4 :
    cupRow 1 cupState1 4 = ((3256146452954679:ℚ)/100000000000000000,(203509153309630419:ℚ)/200000000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_1_5 : upRat (cupRawW 1 cupState1 5) =
    (3310914098206:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem rowV_1_5 : upRat (cupRawV 1 cupState1 5) =
    (103466065568892:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,certGrid]

private theorem cupRow_1_5 :
    cupRow 1 cupState1 5 = ((3312569555255103:ℚ)/100000000000000000,(51758899300838223:ℚ)/50000000000000000,(378570784719903509346270310565561418573835031428947087:ℚ)/62500000000000000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_1_5, rowV_1_5]
  norm_num [cupPlaneA,cupPlaneB,cupState1,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem rowW_2_0 : upRat (cupRawW 2 cupState2 0) =
    (3254580037201:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem rowV_2_0 : upRat (cupRawV 2 cupState2 0) =
    (101705626162503:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem cupRow_2_0 :
    cupRow 2 cupState2 0 = ((3254580037201:ℚ)/100000000000000,(101705626162503:ℚ)/100000000000000,(7743465682000909111577754370139419988429932314612423:ℚ)/2000000000000000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_2_0, rowV_2_0]
  norm_num [cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_2_1 :
    cupRow 2 cupState2 1 = ((81353891733:ℚ)/2500000000000,(12711545583279:ℚ)/12500000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_2_2 : upRat (cupRawW 2 cupState2 2) =
    (3308507562321:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem rowV_2_2 : upRat (cupRawV 2 cupState2 2) =
    (103390861322509:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem rowS_2_2 :
    sqrtUpRat (cupRad 2 cupState2 2 ((103390861322509:ℚ)/(certGrid:ℚ))) =
      (114036692866585:ℚ)/(certGrid:ℚ) := by
  apply sqrtUpRat_eq_of_bracket
  <;> norm_num [cupRad,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem cupRow_2_2 :
    cupRow 2 cupState2 2 = ((3308507562321:ℚ)/100000000000000,(103390861322509:ℚ)/100000000000000,(427091632041326771749230711943118370488532021:ℚ)/100000000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_2_2, rowV_2_2, rowS_2_2]
  norm_num [cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_2_3 :
    cupRow 2 cupState2 3 = ((3256146452954679:ℚ)/100000000000000000,(203509153309630419:ℚ)/200000000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_2_4 : upRat (cupRawW 2 cupState2 4) =
    (3310531596627:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem rowV_2_4 : upRat (cupRawV 2 cupState2 4) =
    (103454112394557:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem rowS_2_4 :
    sqrtUpRat (cupRad 2 cupState2 4 ((103454112394557:ℚ)/(certGrid:ℚ))) =
      (114095367808936:ℚ)/(certGrid:ℚ) := by
  apply sqrtUpRat_eq_of_bracket
  <;> norm_num [cupRad,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,certGrid]

private theorem cupRow_2_4 :
    cupRow 2 cupState2 4 = ((3310531596627:ℚ)/100000000000000,(103454112394557:ℚ)/100000000000000,(6672658237056624945322629313512181211967:ℚ)/1562500000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_2_4, rowV_2_4, rowS_2_4]
  norm_num [cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_2_5 :
    cupRow 2 cupState2 5 = ((3312569555255103:ℚ)/100000000000000000,(51758899300838223:ℚ)/50000000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState2,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_3_0 : upRat (cupRawW 3 cupState3 0) =
    (3309344631315:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,certGrid]

private theorem rowV_3_0 : upRat (cupRawV 3 cupState3 0) =
    (103417019728557:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,certGrid]

private theorem cupRow_3_0 :
    cupRow 3 cupState3 0 = ((661868926263:ℚ)/20000000000000,(103417019728557:ℚ)/100000000000000,(3936882099975962937791652392408202814301871:ℚ)/1000000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_3_0, rowV_3_0]
  norm_num [cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem rowW_3_1 : upRat (cupRawW 3 cupState3 1) =
    (3308953976442:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,certGrid]

private theorem rowV_3_1 : upRat (cupRawV 3 cupState3 1) =
    (103404811763775:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,certGrid]

private theorem cupRow_3_1 :
    cupRow 3 cupState3 1 = ((1654476988221:ℚ)/50000000000000,(4136192470551:ℚ)/4000000000000,(1968441049987815081000000034934990973726321:ℚ)/500000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_3_1, rowV_3_1]
  norm_num [cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_3_2 :
    cupRow 3 cupState3 2 = ((3308507562321:ℚ)/100000000000000,(103390861322509:ℚ)/100000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,cupRoundingFactor]

private theorem rowW_3_3 : upRat (cupRawW 3 cupState3 3) =
    (3310978283849:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawW,cupDenominator,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,certGrid]

private theorem rowV_3_3 : upRat (cupRawV 3 cupState3 3) =
    (103468071370236:ℚ)/(certGrid:ℚ) := by
  apply upRat_eq_of_bracket
  <;> norm_num [cupRawV,cupDenominator,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,certGrid]

private theorem cupRow_3_3 :
    cupRow 3 cupState3 3 = ((3310978283849:ℚ)/100000000000000,(25867017842559:ℚ)/25000000000000,(1968441049987539445739815893070498489226859:ℚ)/500000000000000000000000000000000000000000000) := by
  unfold cupRow
  dsimp only
  rw [rowW_3_3, rowV_3_3]
  norm_num [cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,cupRoundingFactor,certGrid]

private theorem cupRow_3_4 :
    cupRow 3 cupState3 4 = ((3310531596627:ℚ)/100000000000000,(103454112394557:ℚ)/100000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,cupRoundingFactor]

private theorem cupRow_3_5 :
    cupRow 3 cupState3 5 = ((3312569555255103:ℚ)/100000000000000000,(51758899300838223:ℚ)/50000000000000000,(0:ℚ)/1) := by
  norm_num [cupRow,cupPlaneA,cupPlaneB,cupState3,planeAxes,planeIndex,cupRoundingFactor]

theorem cupStep0_exact : cupStep 0 cupState0 = cupState1 := by
  apply CupState.ext
  · funext p; fin_cases p <;> norm_num [cupStep,cupState1,cupRow_0_0,cupRow_0_1,cupRow_0_2,cupRow_0_3,cupRow_0_4,cupRow_0_5]
  · funext p; fin_cases p <;> norm_num [cupStep,cupState1,cupRow_0_0,cupRow_0_1,cupRow_0_2,cupRow_0_3,cupRow_0_4,cupRow_0_5]
  · change cupState0.loss + (∑ p : Fin 6, (cupRow 0 cupState0 p).2.2) = cupState1.loss
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change cupState0.loss + ((cupRow 0 cupState0 0).2.2+((cupRow 0 cupState0 1).2.2+((cupRow 0 cupState0 2).2.2+((cupRow 0 cupState0 3).2.2+((cupRow 0 cupState0 4).2.2+((cupRow 0 cupState0 5).2.2)))))) = cupState1.loss
    rw [cupRow_0_0,cupRow_0_1,cupRow_0_2,cupRow_0_3,cupRow_0_4,cupRow_0_5]
    norm_num [cupState0,cupState1]

theorem cupStep1_exact : cupStep 1 cupState1 = cupState2 := by
  apply CupState.ext
  · funext p; fin_cases p <;> norm_num [cupStep,cupState2,cupRow_1_0,cupRow_1_1,cupRow_1_2,cupRow_1_3,cupRow_1_4,cupRow_1_5]
  · funext p; fin_cases p <;> norm_num [cupStep,cupState2,cupRow_1_0,cupRow_1_1,cupRow_1_2,cupRow_1_3,cupRow_1_4,cupRow_1_5]
  · change cupState1.loss + (∑ p : Fin 6, (cupRow 1 cupState1 p).2.2) = cupState2.loss
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change cupState1.loss + ((cupRow 1 cupState1 0).2.2+((cupRow 1 cupState1 1).2.2+((cupRow 1 cupState1 2).2.2+((cupRow 1 cupState1 3).2.2+((cupRow 1 cupState1 4).2.2+((cupRow 1 cupState1 5).2.2)))))) = cupState2.loss
    rw [cupRow_1_0,cupRow_1_1,cupRow_1_2,cupRow_1_3,cupRow_1_4,cupRow_1_5]
    norm_num [cupState1,cupState2]

theorem cupStep2_exact : cupStep 2 cupState2 = cupState3 := by
  apply CupState.ext
  · funext p; fin_cases p <;> norm_num [cupStep,cupState3,cupRow_2_0,cupRow_2_1,cupRow_2_2,cupRow_2_3,cupRow_2_4,cupRow_2_5]
  · funext p; fin_cases p <;> norm_num [cupStep,cupState3,cupRow_2_0,cupRow_2_1,cupRow_2_2,cupRow_2_3,cupRow_2_4,cupRow_2_5]
  · change cupState2.loss + (∑ p : Fin 6, (cupRow 2 cupState2 p).2.2) = cupState3.loss
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change cupState2.loss + ((cupRow 2 cupState2 0).2.2+((cupRow 2 cupState2 1).2.2+((cupRow 2 cupState2 2).2.2+((cupRow 2 cupState2 3).2.2+((cupRow 2 cupState2 4).2.2+((cupRow 2 cupState2 5).2.2)))))) = cupState3.loss
    rw [cupRow_2_0,cupRow_2_1,cupRow_2_2,cupRow_2_3,cupRow_2_4,cupRow_2_5]
    norm_num [cupState2,cupState3]

theorem cupStep3_exact : cupStep 3 cupState3 = cupState4 := by
  apply CupState.ext
  · funext p; fin_cases p <;> norm_num [cupStep,cupState4,cupRow_3_0,cupRow_3_1,cupRow_3_2,cupRow_3_3,cupRow_3_4,cupRow_3_5]
  · funext p; fin_cases p <;> norm_num [cupStep,cupState4,cupRow_3_0,cupRow_3_1,cupRow_3_2,cupRow_3_3,cupRow_3_4,cupRow_3_5]
  · change cupState3.loss + (∑ p : Fin 6, (cupRow 3 cupState3 p).2.2) = cupState4.loss
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change cupState3.loss + ((cupRow 3 cupState3 0).2.2+((cupRow 3 cupState3 1).2.2+((cupRow 3 cupState3 2).2.2+((cupRow 3 cupState3 3).2.2+((cupRow 3 cupState3 4).2.2+((cupRow 3 cupState3 5).2.2)))))) = cupState4.loss
    rw [cupRow_3_0,cupRow_3_1,cupRow_3_2,cupRow_3_3,cupRow_3_4,cupRow_3_5]
    norm_num [cupState3,cupState4]

def cupFinal : CupState := cupStep 3 (cupStep 2 (cupStep 1 (cupStep 0 cupStart)))

theorem cupFinal_exact : cupFinal = cupState4 := by
  rw [cupFinal,cupStart_exact,cupStep0_exact,cupStep1_exact,cupStep2_exact,cupStep3_exact]

def cupLossUpper : ℚ := 5598623139403/100000000000000

theorem cupLoss_exact :
    upRat cupFinal.loss = cupLossUpper ∧ (∑ p : Fin 6,(cupFinal.t p)^2) < 7 := by
  rw [cupFinal_exact]
  constructor
  · change upRat cupState4.loss = (5598623139403:ℚ)/(certGrid:ℚ)
    apply upRat_eq_of_bracket
    <;> norm_num [cupState4,certGrid]
  · norm_num [cupState4,Fin.sum_univ_succ]

theorem cupLoss_rounding_safe : cupFinal.loss < cupLossUpper := by
  rw [cupFinal_exact]
  norm_num [cupState4,cupLossUpper]

/-! Theorem 8 endpoint arithmetic, with the precise fixed rational
root bounds checked directly. -/

def bridgeAlpha : ℚ := 23/200
def bridgeP : ℚ := 26/25
def bridgeRootInner : ℚ := 12498399897587/12500000000000
def bridgeM : ℚ := bridgeMc*bridgeRootInner
def bridgeTau2 : ℚ := 1/(1-bridgeMc^2/4)
def rootSixUpperQ : ℚ := 122474487139159/50000000000000
def rootTwoUpperQ : ℚ := 14142135623731/10000000000000
def chiralBaseUpperQ : ℚ := 326598632371091/100000000000000

def bridgeCdb : ℚ :=
  143/24+(79/12)*bridgeM+(28/3)*bridgeTau2*bridgeM+
    (11/6)*bridgeM^2+(31/6)*bridgeTau2*bridgeM^2+
    (89/24)*bridgeTau2^2*bridgeM^2

def bridgeC0 : ℚ := 1+bridgeTau2*bridgeM+(1/2)*bridgeTau2*bridgeM^2

def bridgeCsd : ℚ :=
  (10+24*bridgeAlpha/(2-bridgeAlpha))*((3*bridgeC0+bridgeM)^2/24)

def bridgeCubeUpper : ℚ :=
  (1+bridgeAlpha)/2+(3/4)*bridgeM+(1+1/bridgeAlpha)*bridgeCdb*bridgeM^2+
    bridgeCsd*bridgeM^2

def bridgeTauTilde2 : ℚ := 1/(1-bridgeM^2)

def bridgeAvailM : ℚ :=
  (1+bridgeAlpha)*(8+16*bridgeTauTilde2+8*bridgeTau2^2)*bridgeM^2

def bridgeAvailD : ℚ :=
  (1+bridgeAlpha)*(16/3+16*bridgeTau2^2+16*bridgeTauTilde2^2*bridgeM^4)*bridgeM^2

theorem bridgeAbsorptionStrict :
    bridgeAvailM < 2+4*bridgeAlpha ∧ bridgeAvailD < 4+4*bridgeAlpha := by
  norm_num [bridgeAvailM,bridgeAvailD,bridgeAlpha,bridgeTauTilde2,bridgeTau2,
    bridgeM,bridgeMc,bridgeRootInner]

def bridgeEnergyUpper : ℚ := (1/2)*(1+cupLossUpper)*totalEnergyUpperQ

def bridgeRootEnergyUpper : ℚ := 337188908857653/100000000000000

theorem bridgeRoundingBounds :
    (1-bridgeMc^2/4) ≤ bridgeRootInner^2 ∧
      (6:ℚ) ≤ rootSixUpperQ^2 ∧ (2:ℚ) ≤ rootTwoUpperQ^2 ∧
      (32/3:ℚ) ≤ chiralBaseUpperQ^2 ∧ bridgeEnergyUpper ≤ bridgeRootEnergyUpper^2 := by
  norm_num [bridgeMc,bridgeRootInner,rootSixUpperQ,rootTwoUpperQ,chiralBaseUpperQ,
    bridgeEnergyUpper,bridgeRootEnergyUpper,cupLossUpper,totalEnergyUpperQ,piUpperQ]

def bridgeKUpper : ℚ :=
  chiralBaseUpperQ + rootTwoUpperQ*((8/3)*bridgeCubeUpper*rootSixUpperQ*bridgeM+
    chiralBaseUpperQ*(bridgeMc^2/2))

def bridgeEndpointRhs : ℚ :=
  bridgeKUpper*gnUpperQ/(bridgeP*(2-bridgeP))*bridgeRootEnergyUpper +
    ((3-bridgeP)/4)*bridgeKUpper*rootSixUpperQ*bridgeM

/-- Exact rational numerical strictness of the stated Theorem 8
right-hand side at the requested endpoint. -/
theorem bridgeEndpointStrict : bridgeEndpointRhs < 1 := by
  norm_num [bridgeEndpointRhs,bridgeKUpper,bridgeCubeUpper,bridgeCdb,bridgeCsd,bridgeC0,
    bridgeTau2,bridgeAlpha,bridgeM,bridgeMc,bridgeRootInner,bridgeP,gnUpperQ,rootTwoUpperQ,
    rootSixUpperQ,chiralBaseUpperQ,bridgeRootEnergyUpper]

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
