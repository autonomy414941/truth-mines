/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SubboxThreshold.PhysicalRules
import Mathlib.Tactic

/-! # Exact finite subbox certificate

The finite derivation follows the published R1--R3 closure on extents
in multiples of L/4. Every rational inequality and permutation is
checked in Lean. No floating point is used in any proof.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set
namespace TruthMines.Results.YangMills4DMassGap.SubboxThreshold

variable (N d:ℕ)[NeZero d] {β:ℝ}(hb:0≤β)
  (hSeed:subboxRatio N d hb 4 ![8,8,8]≤(106094071349/100000000000:ℝ))

include hSeed
private theorem n46952 : subboxTail N d hb 4 ![8,8,8]≤(30498699377/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,8] (t:=4) (P:=(106094071349/100000000000:ℝ)) (E:=(30498699377/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n46953 : subboxTail N d hb 5 ![8,8,8]≤(6372673281/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=5) (Y:=(30498699377/1000000000000:ℝ)) (B:=(6372673281/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n46952 N d hb hSeed) (by norm_num)

private theorem n46954 : subboxRatio N d hb 5 ![8,8,8]≤(1025653136983/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![8,8,8] (t:=5) (Y:=(6372673281/500000000000:ℝ)) (P:=(1025653136983/1000000000000:ℝ)) (n46953 N d hb hSeed) (by norm_num)

private theorem n47037 : subboxTail N d hb 8 ![8,8,8]≤(116271333/125000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=8) (Y:=(30498699377/1000000000000:ℝ)) (B:=(116271333/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n46952 N d hb hSeed) (by norm_num)

private theorem n47038 : subboxRatio N d hb 4 ![8,8,10]≤(43112982571/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![4,8,8]) (c₂:=![8,8,8])
    (A:=(106094071349/100000000000:ℝ)) (P:=(43112982571/40000000000:ℝ)) (Y:=(116271333/125000000000:ℝ)) (E:=(30498699377/1000000000000:ℝ)) (C:=(174638768283/1000000000000:ℝ)) (L:=(162443859/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hSeed) (n47037 N d hb hSeed) (n46952 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47039 : subboxTail N d hb 4 ![8,8,10]≤(38971380887/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=4) (P:=(43112982571/40000000000:ℝ)) (E:=(38971380887/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47038 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47042 : subboxTail N d hb 8 ![8,8,10]≤(1518768529/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=4) (t:=8) (Y:=(38971380887/1000000000000:ℝ)) (B:=(1518768529/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47039 N d hb hSeed) (by norm_num)

private theorem n47043 : subboxRatio N d hb 5 ![8,8,10]≤(1033818535709/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(1033818535709/1000000000000:ℝ)) (Y:=(1518768529/1000000000000:ℝ)) (E:=(38971380887/1000000000000:ℝ)) (C:=(197411704077/1000000000000:ℝ)) (L:=(299822683/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n47042 N d hb hSeed) (n47039 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47045 : subboxTail N d hb 5 ![8,8,10]≤(528565793/31250000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1033818535709/1000000000000:ℝ)) (E:=(528565793/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47043 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47223 : subboxTail N d hb 8 ![8,8,10]≤(146284547/100000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(528565793/31250000000:ℝ)) (B:=(146284547/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47045 N d hb hSeed) (by norm_num)

private theorem n47224 : subboxRatio N d hb 4 ![8,10,10]≤(1099903084999/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![4,8,10]) (c₂:=![8,8,10])
    (A:=(43112982571/40000000000:ℝ)) (P:=(1099903084999/1000000000000:ℝ)) (Y:=(146284547/100000000000:ℝ)) (E:=(528565793/31250000000:ℝ)) (C:=(97784409423/500000000000:ℝ)) (L:=(3576087/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47038 N d hb hSeed) (n47223 N d hb hSeed) (n47045 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47226 : subboxTail N d hb 4 ![8,10,10]≤(10015361061/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=4) (P:=(1099903084999/1000000000000:ℝ)) (E:=(10015361061/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47224 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47229 : subboxTail N d hb 8 ![8,10,10]≤(250768643/100000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=4) (t:=8) (Y:=(10015361061/200000000000:ℝ)) (B:=(250768643/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47226 N d hb hSeed) (by norm_num)

private theorem n47230 : subboxRatio N d hb 5 ![8,10,10]≤(26128314667/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1033818535709/1000000000000:ℝ)) (P:=(26128314667/25000000000:ℝ)) (Y:=(250768643/100000000000:ℝ)) (E:=(10015361061/200000000000:ℝ)) (C:=(223778473751/1000000000000:ℝ)) (L:=(561166241/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47043 N d hb hSeed) (n47229 N d hb hSeed) (n47226 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47233 : subboxTail N d hb 5 ![8,10,10]≤(2822224583/125000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(26128314667/25000000000:ℝ)) (E:=(2822224583/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47230 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47431 : subboxTail N d hb 8 ![8,10,10]≤(2322151189/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2822224583/125000000000:ℝ)) (B:=(2322151189/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47233 N d hb hSeed) (by norm_num)

private theorem n47432 : subboxRatio N d hb 5 ![8,10,12]≤(1647968457/1562500000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,8,10]) (b:=![8,10,12]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1033818535709/1000000000000:ℝ)) (P:=(1647968457/1562500000:ℝ)) (Y:=(2322151189/1000000000000:ℝ)) (E:=(2822224583/125000000000:ℝ)) (C:=(48188703969/1000000000000:ℝ)) (L:=(6993841/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47043 N d hb hSeed) (n47431 N d hb hSeed) (n47233 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47522 : subboxRatio N d hb 4 ![10,10,10]≤(1129095970193/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![4,10,10]) (c₂:=![8,10,10])
    (A:=(1099903084999/1000000000000:ℝ)) (P:=(1129095970193/1000000000000:ℝ)) (Y:=(2322151189/1000000000000:ℝ)) (E:=(2822224583/125000000000:ℝ)) (C:=(27439907061/125000000000:ℝ)) (L:=(254878451/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47224 N d hb hSeed) (n47431 N d hb hSeed) (n47233 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47525 : subboxTail N d hb 4 ![10,10,10]≤(2025599537/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=4) (P:=(1129095970193/1000000000000:ℝ)) (E:=(2025599537/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47522 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47528 : subboxTail N d hb 8 ![10,10,10]≤(262595423/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=4) (t:=8) (Y:=(2025599537/31250000000:ℝ)) (B:=(262595423/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47525 N d hb hSeed) (by norm_num)

private theorem n47529 : subboxRatio N d hb 5 ![10,10,10]≤(530574073119/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(26128314667/25000000000:ℝ)) (P:=(530574073119/500000000000:ℝ)) (Y:=(262595423/62500000000:ℝ)) (E:=(2025599537/31250000000:ℝ)) (C:=(127298060851/500000000000:ℝ)) (L:=(53484621/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47230 N d hb hSeed) (n47528 N d hb hSeed) (n47525 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47533 : subboxTail N d hb 5 ![10,10,10]≤(30602706523/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(530574073119/500000000000:ℝ)) (E:=(30602706523/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47529 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47534 : subboxTail N d hb 6 ![10,10,10]≤(7618716429/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30602706523/1000000000000:ℝ)) (B:=(7618716429/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47533 N d hb hSeed) (by norm_num)

private theorem n47535 : subboxRatio N d hb 6 ![10,10,10]≤(1030707045077/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(7618716429/500000000000:ℝ)) (P:=(1030707045077/1000000000000:ℝ)) (n47534 N d hb hSeed) (by norm_num)

private theorem n47537 : subboxTail N d hb 7 ![10,10,10]≤(7586889739/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(30602706523/1000000000000:ℝ)) (B:=(7586889739/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47533 N d hb hSeed) (by norm_num)

private theorem n47956 : subboxTail N d hb 8 ![10,10,10]≤(1888799001/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30602706523/1000000000000:ℝ)) (B:=(1888799001/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47533 N d hb hSeed) (by norm_num)

private theorem n47957 : subboxRatio N d hb 5 ![10,10,12]≤(21485353581/20000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(26128314667/25000000000:ℝ)) (P:=(21485353581/20000000000:ℝ)) (Y:=(1888799001/500000000000:ℝ)) (E:=(30602706523/1000000000000:ℝ)) (C:=(61462167253/1000000000000:ℝ)) (L:=(1451121/6250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47230 N d hb hSeed) (n47956 N d hb hSeed) (n47533 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47960 : subboxTail N d hb 5 ![10,10,12]≤(18592592949/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(21485353581/20000000000:ℝ)) (E:=(18592592949/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47957 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n47964 : subboxTail N d hb 10 ![10,10,12]≤(1382738051/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(18592592949/500000000000:ℝ)) (B:=(1382738051/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47960 N d hb hSeed) (by norm_num)

private theorem n47965 : subboxRatio N d hb 6 ![10,10,12]≤(259574191357/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1030707045077/1000000000000:ℝ)) (P:=(259574191357/250000000000:ℝ)) (Y:=(1382738051/1000000000000:ℝ)) (E:=(18592592949/500000000000:ℝ)) (C:=(26800813887/100000000000:ℝ)) (L:=(370585051/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47535 N d hb hSeed) (n47964 N d hb hSeed) (n47960 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n47967 : subboxTail N d hb 6 ![10,10,12]≤(766216353/40000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(259574191357/250000000000:ℝ)) (E:=(766216353/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n47965 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n48407 : subboxTail N d hb 8 ![10,10,12]≤(1025066159/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(766216353/40000000000:ℝ)) (B:=(1025066159/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n47967 N d hb hSeed) (by norm_num)

private theorem n48408 : subboxRatio N d hb 5 ![10,12,12]≤(545549683683/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,12]) (b:=![10,12,12]) (c₁:=![5,10,12]) (c₂:=![10,10,12])
    (A:=(1647968457/1562500000:ℝ)) (P:=(545549683683/500000000000:ℝ)) (Y:=(1025066159/200000000000:ℝ)) (E:=(766216353/40000000000:ℝ)) (C:=(71591415661/1000000000000:ℝ)) (L:=(366929687/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47432 N d hb hSeed) (n48407 N d hb hSeed) (n47967 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n48413 : subboxTail N d hb 5 ![10,12,12]≤(45644583169/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=5) (P:=(545549683683/500000000000:ℝ)) (E:=(45644583169/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n48408 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n48417 : subboxTail N d hb 10 ![10,12,12]≤(2083427973/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=5) (t:=10) (Y:=(45644583169/1000000000000:ℝ)) (B:=(2083427973/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n48413 N d hb hSeed) (by norm_num)

private theorem n48418 : subboxRatio N d hb 6 ![10,12,12]≤(1048111092463/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(259574191357/250000000000:ℝ)) (P:=(1048111092463/1000000000000:ℝ)) (Y:=(2083427973/1000000000000:ℝ)) (E:=(45644583169/1000000000000:ℝ)) (C:=(72727005633/250000000000:ℝ)) (L:=(606085911/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n47965 N d hb hSeed) (n48417 N d hb hSeed) (n48413 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n48422 : subboxTail N d hb 6 ![10,12,12]≤(6017370643/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1048111092463/1000000000000:ℝ)) (E:=(6017370643/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n48418 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n49003 : subboxTail N d hb 10 ![10,12,12]≤(2006525071/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(6017370643/250000000000:ℝ)) (B:=(2006525071/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n48422 N d hb hSeed) (by norm_num)

private theorem n49004 : subboxRatio N d hb 5 ![12,12,12]≤(111232140087/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![5,12,12]) (c₂:=![10,12,12])
    (A:=(545549683683/500000000000:ℝ)) (P:=(111232140087/100000000000:ℝ)) (Y:=(2006525071/1000000000000:ℝ)) (E:=(6017370643/250000000000:ℝ)) (C:=(288728010369/1000000000000:ℝ)) (L:=(579339991/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n48408 N d hb hSeed) (n49003 N d hb hSeed) (n48422 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n49010 : subboxTail N d hb 5 ![12,12,12]≤(11267791779/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=5) (P:=(111232140087/100000000000:ℝ)) (E:=(11267791779/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n49004 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n49015 : subboxTail N d hb 10 ![12,12,12]≤(317407829/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=5) (t:=10) (Y:=(11267791779/200000000000:ℝ)) (B:=(317407829/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n49010 N d hb hSeed) (by norm_num)

private theorem n49016 : subboxRatio N d hb 6 ![12,12,12]≤(26524324367/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1048111092463/1000000000000:ℝ)) (P:=(26524324367/25000000000:ℝ)) (Y:=(317407829/100000000000:ℝ)) (E:=(11267791779/200000000000:ℝ)) (C:=(316463427123/1000000000000:ℝ)) (L:=(1004479693/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n48418 N d hb hSeed) (n49015 N d hb hSeed) (n49010 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n49022 : subboxTail N d hb 6 ![12,12,12]≤(6102975013/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(26524324367/25000000000:ℝ)) (E:=(6102975013/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n49016 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n49023 : subboxTail N d hb 7 ![12,12,12]≤(17058081913/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(6102975013/200000000000:ℝ)) (B:=(17058081913/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n49022 N d hb hSeed) (by norm_num)

private theorem n49024 : subboxRatio N d hb 7 ![12,12,12]≤(206881428397/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17058081913/1000000000000:ℝ)) (P:=(206881428397/200000000000:ℝ)) (n49023 N d hb hSeed) (by norm_num)

private theorem n49524 : subboxTail N d hb 10 ![12,12,12]≤(2979792301/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(6102975013/200000000000:ℝ)) (B:=(2979792301/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n49022 N d hb hSeed) (by norm_num)

private theorem n49525 : subboxRatio N d hb 6 ![12,12,14]≤(1072143578289/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1048111092463/1000000000000:ℝ)) (P:=(1072143578289/1000000000000:ℝ)) (Y:=(2979792301/1000000000000:ℝ)) (E:=(6102975013/200000000000:ℝ)) (C:=(97650483401/1000000000000:ℝ)) (L:=(145489079/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n48418 N d hb hSeed) (n49524 N d hb hSeed) (n49022 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n49528 : subboxTail N d hb 6 ![12,12,14]≤(56435699/1562500000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(1072143578289/1000000000000:ℝ)) (E:=(56435699/1562500000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n49525 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n49534 : subboxTail N d hb 12 ![12,12,14]≤(260914227/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(56435699/1562500000:ℝ)) (B:=(260914227/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n49528 N d hb hSeed) (by norm_num)

private theorem n49535 : subboxRatio N d hb 7 ![12,12,14]≤(1041390037971/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(206881428397/200000000000:ℝ)) (P:=(1041390037971/1000000000000:ℝ)) (Y:=(260914227/200000000000:ℝ)) (E:=(56435699/1562500000:ℝ)) (C:=(66111136519/200000000000:ℝ)) (L:=(215616701/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n49024 N d hb hSeed) (n49534 N d hb hSeed) (n49528 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n49537 : subboxTail N d hb 7 ![12,12,14]≤(2587986241/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(1041390037971/1000000000000:ℝ)) (E:=(2587986241/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n49535 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n50055 : subboxTail N d hb 12 ![12,12,14]≤(648936077/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(2587986241/125000000000:ℝ)) (B:=(648936077/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n49537 N d hb hSeed) (by norm_num)

private theorem n50056 : subboxRatio N d hb 6 ![12,14,14]≤(1085840813251/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(1072143578289/1000000000000:ℝ)) (P:=(1085840813251/1000000000000:ℝ)) (Y:=(648936077/500000000000:ℝ)) (E:=(2587986241/125000000000:ℝ)) (C:=(330272174513/1000000000000:ℝ)) (L:=(214325529/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n49525 N d hb hSeed) (n50055 N d hb hSeed) (n49537 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n50061 : subboxTail N d hb 6 ![12,14,14]≤(42999765593/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(1085840813251/1000000000000:ℝ)) (E:=(42999765593/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n50056 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n50067 : subboxTail N d hb 12 ![12,14,14]≤(924489921/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(42999765593/1000000000000:ℝ)) (B:=(924489921/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n50061 N d hb hSeed) (by norm_num)

private theorem n50068 : subboxRatio N d hb 7 ![12,14,14]≤(1050034883487/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1041390037971/1000000000000:ℝ)) (P:=(1050034883487/1000000000000:ℝ)) (Y:=(924489921/500000000000:ℝ)) (E:=(42999765593/1000000000000:ℝ)) (C:=(87584792373/250000000000:ℝ)) (L:=(323885031/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n49535 N d hb hSeed) (n50067 N d hb hSeed) (n50061 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n50073 : subboxTail N d hb 7 ![12,14,14]≤(250331191/10000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1050034883487/1000000000000:ℝ)) (E:=(250331191/10000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n50068 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n50466 : subboxTail N d hb 12 ![12,14,14]≤(179720279/100000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(250331191/10000000000:ℝ)) (B:=(179720279/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n50073 N d hb hSeed) (by norm_num)

private theorem n50467 : subboxRatio N d hb 6 ![14,14,14]≤(137808154457/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![6,14,14]) (c₂:=![12,14,14])
    (A:=(1085840813251/1000000000000:ℝ)) (P:=(137808154457/125000000000:ℝ)) (Y:=(179720279/100000000000:ℝ)) (E:=(250331191/10000000000:ℝ)) (C:=(174342332377/500000000000:ℝ)) (L:=(156664263/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n50056 N d hb hSeed) (n50466 N d hb hSeed) (n50073 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n50475 : subboxTail N d hb 6 ![14,14,14]≤(10273560567/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=6) (P:=(137808154457/125000000000:ℝ)) (E:=(10273560567/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n50467 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n50481 : subboxTail N d hb 12 ![14,14,14]≤(2638651169/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=6) (t:=12) (Y:=(10273560567/200000000000:ℝ)) (B:=(2638651169/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n50475 N d hb hSeed) (by norm_num)

private theorem n50482 : subboxRatio N d hb 7 ![14,14,14]≤(66302072397/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050034883487/1000000000000:ℝ)) (P:=(66302072397/62500000000:ℝ)) (Y:=(2638651169/1000000000000:ℝ)) (E:=(10273560567/200000000000:ℝ)) (C:=(185866163371/500000000000:ℝ)) (L:=(490435969/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n50068 N d hb hSeed) (n50481 N d hb hSeed) (n50475 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n50490 : subboxTail N d hb 7 ![14,14,14]≤(30444771821/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(66302072397/62500000000:ℝ)) (E:=(30444771821/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n50482 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n51222 : subboxRatio N d hb 5 ![8,8,10]≤(1033760573129/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(1033760573129/1000000000000:ℝ)) (Y:=(146284547/100000000000:ℝ)) (E:=(528565793/31250000000:ℝ)) (C:=(97784409423/500000000000:ℝ)) (L:=(3576087/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n47223 N d hb hSeed) (n47045 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n51224 : subboxTail N d hb 5 ![8,8,10]≤(8442549623/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1033760573129/1000000000000:ℝ)) (E:=(8442549623/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n51222 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n51403 : subboxRatio N d hb 5 ![8,10,10]≤(1044871269747/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1033760573129/1000000000000:ℝ)) (P:=(1044871269747/1000000000000:ℝ)) (Y:=(2322151189/1000000000000:ℝ)) (E:=(2822224583/125000000000:ℝ)) (C:=(27439907061/125000000000:ℝ)) (L:=(254878451/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n51222 N d hb hSeed) (n47431 N d hb hSeed) (n47233 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n51406 : subboxTail N d hb 5 ![8,10,10]≤(22446939407/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1044871269747/1000000000000:ℝ)) (E:=(22446939407/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n51403 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n51701 : subboxRatio N d hb 5 ![10,10,10]≤(1060397807003/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=7) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1044871269747/1000000000000:ℝ)) (P:=(1060397807003/1000000000000:ℝ)) (Y:=(1888799001/500000000000:ℝ)) (E:=(7586889739/1000000000000:ℝ)) (C:=(247915645487/1000000000000:ℝ)) (L:=(936525647/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n51403 N d hb hSeed) (n47956 N d hb hSeed) (n47537 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n51705 : subboxTail N d hb 5 ![10,10,10]≤(30226494457/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1060397807003/1000000000000:ℝ)) (E:=(30226494457/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n51701 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n51706 : subboxTail N d hb 6 ![10,10,10]≤(15012925827/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30226494457/1000000000000:ℝ)) (B:=(15012925827/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n51705 N d hb hSeed) (by norm_num)

private theorem n51707 : subboxRatio N d hb 6 ![10,10,10]≤(257562809899/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(15012925827/1000000000000:ℝ)) (P:=(257562809899/250000000000:ℝ)) (n51706 N d hb hSeed) (by norm_num)

private theorem n52118 : subboxTail N d hb 8 ![10,10,10]≤(37035691/10000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30226494457/1000000000000:ℝ)) (B:=(37035691/10000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n51705 N d hb hSeed) (by norm_num)

private theorem n52119 : subboxRatio N d hb 5 ![10,10,12]≤(1073753297787/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1044871269747/1000000000000:ℝ)) (P:=(1073753297787/1000000000000:ℝ)) (Y:=(37035691/10000000000:ℝ)) (E:=(15012925827/1000000000000:ℝ)) (C:=(7607119509/125000000000:ℝ)) (L:=(112693971/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n51403 N d hb hSeed) (n52118 N d hb hSeed) (n51706 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n52122 : subboxTail N d hb 5 ![10,10,12]≤(7385386767/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(1073753297787/1000000000000:ℝ)) (E:=(7385386767/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n52119 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n52127 : subboxTail N d hb 10 ![10,10,12]≤(1363598443/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(7385386767/200000000000:ℝ)) (B:=(1363598443/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n52122 N d hb hSeed) (by norm_num)

private theorem n52128 : subboxRatio N d hb 6 ![10,10,12]≤(1037728370557/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(257562809899/250000000000:ℝ)) (P:=(1037728370557/1000000000000:ℝ)) (Y:=(1363598443/1000000000000:ℝ)) (E:=(7385386767/200000000000:ℝ)) (C:=(267262052513/1000000000000:ℝ)) (L:=(182219059/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n51707 N d hb hSeed) (n52127 N d hb hSeed) (n52122 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n52130 : subboxTail N d hb 6 ![10,10,12]≤(18870903023/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1037728370557/1000000000000:ℝ)) (E:=(18870903023/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n52128 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n52565 : subboxRatio N d hb 6 ![10,12,12]≤(1047354146507/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1037728370557/1000000000000:ℝ)) (P:=(1047354146507/1000000000000:ℝ)) (Y:=(2006525071/1000000000000:ℝ)) (E:=(6017370643/250000000000:ℝ)) (C:=(288728010369/1000000000000:ℝ)) (L:=(579339991/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n52128 N d hb hSeed) (n49003 N d hb hSeed) (n48422 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n52569 : subboxTail N d hb 6 ![10,12,12]≤(11845180807/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1047354146507/1000000000000:ℝ)) (E:=(11845180807/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n52565 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n52583 : subboxTail N d hb 9 ![10,12,12]≤(1823171567/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=9) (Y:=(11845180807/500000000000:ℝ)) (B:=(1823171567/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n52569 N d hb hSeed) (by norm_num)

private theorem n53130 : subboxRatio N d hb 6 ![12,12,12]≤(529942418399/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1047354146507/1000000000000:ℝ)) (P:=(529942418399/500000000000:ℝ)) (Y:=(2979792301/1000000000000:ℝ)) (E:=(6102975013/200000000000:ℝ)) (C:=(62498154661/200000000000:ℝ)) (L:=(1163947/1250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n52565 N d hb hSeed) (n49524 N d hb hSeed) (n49022 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n53136 : subboxTail N d hb 6 ![12,12,12]≤(29969311471/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(529942418399/500000000000:ℝ)) (E:=(29969311471/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n53130 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n53137 : subboxTail N d hb 7 ![12,12,12]≤(104392567/6250000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(29969311471/1000000000000:ℝ)) (B:=(104392567/6250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53136 N d hb hSeed) (by norm_num)

private theorem n53138 : subboxRatio N d hb 7 ![12,12,12]≤(516842302663/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(104392567/6250000000:ℝ)) (P:=(516842302663/500000000000:ℝ)) (n53137 N d hb hSeed) (by norm_num)

private theorem n53146 : subboxTail N d hb 8 ![12,12,12]≤(9308985501/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(29969311471/1000000000000:ℝ)) (B:=(9308985501/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53136 N d hb hSeed) (by norm_num)

private theorem n53147 : subboxRatio N d hb 8 ![12,12,12]≤(509352314107/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9308985501/1000000000000:ℝ)) (P:=(509352314107/500000000000:ℝ)) (n53146 N d hb hSeed) (by norm_num)

private theorem n53604 : subboxTail N d hb 10 ![12,12,12]≤(2891531597/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(29969311471/1000000000000:ℝ)) (B:=(2891531597/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53136 N d hb hSeed) (by norm_num)

private theorem n53605 : subboxRatio N d hb 6 ![12,12,14]≤(1070940603231/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1047354146507/1000000000000:ℝ)) (P:=(1070940603231/1000000000000:ℝ)) (Y:=(2891531597/1000000000000:ℝ)) (E:=(29969311471/1000000000000:ℝ)) (C:=(96483084031/1000000000000:ℝ)) (L:=(139491943/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n52565 N d hb hSeed) (n53604 N d hb hSeed) (n53136 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n53608 : subboxTail N d hb 6 ![12,12,14]≤(35515040951/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(1070940603231/1000000000000:ℝ)) (E:=(35515040951/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n53605 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n53618 : subboxTail N d hb 12 ![12,12,14]≤(630659067/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(35515040951/1000000000000:ℝ)) (B:=(630659067/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53608 N d hb hSeed) (by norm_num)

private theorem n53619 : subboxRatio N d hb 7 ![12,12,14]≤(1040506298657/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(516842302663/500000000000:ℝ)) (P:=(1040506298657/1000000000000:ℝ)) (Y:=(630659067/500000000000:ℝ)) (E:=(35515040951/1000000000000:ℝ)) (C:=(164351666061/500000000000:ℝ)) (L:=(414599473/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n53138 N d hb hSeed) (n53618 N d hb hSeed) (n53608 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n53621 : subboxTail N d hb 7 ![12,12,14]≤(1266341487/62500000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(1040506298657/1000000000000:ℝ)) (E:=(1266341487/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n53619 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n53984 : subboxTail N d hb 12 ![12,12,14]≤(1250690853/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(1266341487/62500000000:ℝ)) (B:=(1250690853/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53621 N d hb hSeed) (by norm_num)

private theorem n53985 : subboxRatio N d hb 7 ![12,12,16]≤(1046765302067/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(516842302663/500000000000:ℝ)) (P:=(1046765302067/1000000000000:ℝ)) (Y:=(1250690853/1000000000000:ℝ)) (E:=(1266341487/62500000000:ℝ)) (C:=(4309663047/40000000000:ℝ)) (L:=(134751403/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n53138 N d hb hSeed) (n53984 N d hb hSeed) (n53621 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n53988 : subboxTail N d hb 7 ![12,12,16]≤(23395449459/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(1046765302067/1000000000000:ℝ)) (E:=(23395449459/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n53985 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n53995 : subboxTail N d hb 12 ![12,12,16]≤(1600387849/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(23395449459/1000000000000:ℝ)) (B:=(1600387849/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53988 N d hb hSeed) (by norm_num)

private theorem n53996 : subboxRatio N d hb 8 ![12,12,16]≤(1027012492731/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509352314107/500000000000:ℝ)) (P:=(1027012492731/1000000000000:ℝ)) (Y:=(1600387849/1000000000000:ℝ)) (E:=(23395449459/1000000000000:ℝ)) (C:=(116970159431/1000000000000:ℝ)) (L:=(187197621/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n53147 N d hb hSeed) (n53995 N d hb hSeed) (n53988 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n53999 : subboxTail N d hb 8 ![12,12,16]≤(13508711057/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1027012492731/1000000000000:ℝ)) (E:=(13508711057/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n53996 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54100 : subboxRatio N d hb 6 ![12,14,14]≤(1084379576091/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(1070940603231/1000000000000:ℝ)) (P:=(1084379576091/1000000000000:ℝ)) (Y:=(1250690853/1000000000000:ℝ)) (E:=(1266341487/62500000000:ℝ)) (C:=(328240119691/1000000000000:ℝ)) (L:=(82105383/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n53605 N d hb hSeed) (n53984 N d hb hSeed) (n53621 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54105 : subboxTail N d hb 6 ![12,14,14]≤(42265153487/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(1084379576091/1000000000000:ℝ)) (E:=(42265153487/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54100 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54112 : subboxTail N d hb 12 ![12,14,14]≤(2232929/1250000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(42265153487/1000000000000:ℝ)) (B:=(2232929/1250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54105 N d hb hSeed) (by norm_num)

private theorem n54113 : subboxRatio N d hb 7 ![12,14,14]≤(1048945615007/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1040506298657/1000000000000:ℝ)) (P:=(1048945615007/1000000000000:ℝ)) (Y:=(2232929/1250000000:ℝ)) (E:=(42265153487/1000000000000:ℝ)) (C:=(348332623093/1000000000000:ℝ)) (L:=(155560403/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n53619 N d hb hSeed) (n54112 N d hb hSeed) (n54105 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54118 : subboxTail N d hb 7 ![12,14,14]≤(244874823/10000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048945615007/1000000000000:ℝ)) (E:=(244874823/10000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54113 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54499 : subboxTail N d hb 12 ![14,14,14]≤(125683287/50000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(30444771821/1000000000000:ℝ)) (B:=(125683287/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n50490 N d hb hSeed) (by norm_num)

private theorem n54500 : subboxRatio N d hb 7 ![14,14,14]≤(529726218751/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048945615007/1000000000000:ℝ)) (P:=(529726218751/500000000000:ℝ)) (Y:=(125683287/50000000000:ℝ)) (E:=(30444771821/1000000000000:ℝ)) (C:=(368738021423/1000000000000:ℝ)) (L:=(926884131/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54113 N d hb hSeed) (n54499 N d hb hSeed) (n50490 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54508 : subboxTail N d hb 7 ![14,14,14]≤(29752532793/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(529726218751/500000000000:ℝ)) (E:=(29752532793/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54500 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54509 : subboxTail N d hb 8 ![14,14,14]≤(1125475257/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(29752532793/1000000000000:ℝ)) (B:=(1125475257/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54508 N d hb hSeed) (by norm_num)

private theorem n54510 : subboxRatio N d hb 8 ![14,14,14]≤(103633948203/100000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(1125475257/62500000000:ℝ)) (P:=(103633948203/100000000000:ℝ)) (n54509 N d hb hSeed) (by norm_num)

private theorem n54775 : subboxTail N d hb 12 ![14,14,14]≤(604120969/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(29752532793/1000000000000:ℝ)) (B:=(604120969/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54508 N d hb hSeed) (by norm_num)

private theorem n54776 : subboxRatio N d hb 7 ![14,14,16]≤(1068876234603/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048945615007/1000000000000:ℝ)) (P:=(1068876234603/1000000000000:ℝ)) (Y:=(604120969/250000000000:ℝ)) (E:=(29752532793/1000000000000:ℝ)) (C:=(26838482909/200000000000:ℝ)) (L:=(162136903/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54113 N d hb hSeed) (n54775 N d hb hSeed) (n54508 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54779 : subboxTail N d hb 7 ![14,14,16]≤(17239528761/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(1068876234603/1000000000000:ℝ)) (E:=(17239528761/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54776 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54791 : subboxTail N d hb 14 ![14,14,16]≤(37150169/31250000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(17239528761/500000000000:ℝ)) (B:=(37150169/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54779 N d hb hSeed) (by norm_num)

private theorem n54792 : subboxRatio N d hb 8 ![14,14,16]≤(521289648861/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(103633948203/100000000000:ℝ)) (P:=(521289648861/500000000000:ℝ)) (Y:=(37150169/31250000000:ℝ)) (E:=(17239528761/500000000000:ℝ)) (C:=(382083850457/1000000000000:ℝ)) (L:=(454223347/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54510 N d hb hSeed) (n54791 N d hb hSeed) (n54779 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54794 : subboxTail N d hb 8 ![14,14,16]≤(10649653567/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(521289648861/500000000000:ℝ)) (E:=(10649653567/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54792 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54913 : subboxTail N d hb 14 ![14,14,16]≤(118751631/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(10649653567/500000000000:ℝ)) (B:=(118751631/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54794 N d hb hSeed) (by norm_num)

private theorem n54914 : subboxRatio N d hb 7 ![14,16,16]≤(270017554091/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(1068876234603/1000000000000:ℝ)) (P:=(270017554091/250000000000:ℝ)) (Y:=(118751631/100000000000:ℝ)) (E:=(10649653567/500000000000:ℝ)) (C:=(382024634629/1000000000000:ℝ)) (L:=(113415121/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54776 N d hb hSeed) (n54913 N d hb hSeed) (n54794 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54919 : subboxTail N d hb 7 ![14,16,16]≤(20049741689/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(270017554091/250000000000:ℝ)) (E:=(20049741689/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54914 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n54929 : subboxTail N d hb 14 ![14,16,16]≤(200996071/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=14) (Y:=(20049741689/500000000000:ℝ)) (B:=(200996071/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54919 N d hb hSeed) (by norm_num)

private theorem n54930 : subboxRatio N d hb 8 ![14,16,16]≤(525031150863/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(521289648861/500000000000:ℝ)) (P:=(525031150863/500000000000:ℝ)) (Y:=(200996071/125000000000:ℝ)) (E:=(20049741689/500000000000:ℝ)) (C:=(99732522189/250000000000:ℝ)) (L:=(641467043/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54792 N d hb hSeed) (n54929 N d hb hSeed) (n54919 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n54936 : subboxTail N d hb 8 ![14,16,16]≤(6261713507/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(525031150863/500000000000:ℝ)) (E:=(6261713507/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n54930 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n55052 : subboxTail N d hb 14 ![14,16,16]≤(98559409/62500000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6261713507/250000000000:ℝ)) (B:=(98559409/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54936 N d hb hSeed) (by norm_num)

private theorem n55053 : subboxRatio N d hb 7 ![16,16,16]≤(546651526367/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(270017554091/250000000000:ℝ)) (P:=(546651526367/500000000000:ℝ)) (Y:=(98559409/62500000000:ℝ)) (E:=(6261713507/250000000000:ℝ)) (C:=(15912861671/40000000000:ℝ)) (L:=(1225283/1953125000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54914 N d hb hSeed) (n55052 N d hb hSeed) (n54936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n55061 : subboxTail N d hb 7 ![16,16,16]≤(11688375367/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=7) (P:=(546651526367/500000000000:ℝ)) (E:=(11688375367/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n55053 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n55067 : subboxTail N d hb 14 ![16,16,16]≤(21858899/10000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=7) (t:=14) (Y:=(11688375367/250000000000:ℝ)) (B:=(21858899/10000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55061 N d hb hSeed) (by norm_num)

private theorem n55068 : subboxRatio N d hb 8 ![16,16,16]≤(529546417769/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(525031150863/500000000000:ℝ)) (P:=(529546417769/500000000000:ℝ)) (Y:=(21858899/10000000000:ℝ)) (E:=(11688375367/250000000000:ℝ)) (C:=(416818414843/1000000000000:ℝ)) (L:=(911119163/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n54930 N d hb hSeed) (n55067 N d hb hSeed) (n55061 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n55078 : subboxTail N d hb 8 ![16,16,16]≤(14786128327/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(529546417769/500000000000:ℝ)) (E:=(14786128327/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n55068 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n55082 : subboxTail N d hb 10 ![16,16,16]≤(6131625021/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=10) (Y:=(14786128327/500000000000:ℝ)) (B:=(6131625021/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55078 N d hb hSeed) (by norm_num)

private theorem n55211 : subboxTail N d hb 8 ![8,8,10]≤(182354213/125000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8442549623/500000000000:ℝ)) (B:=(182354213/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n51224 N d hb hSeed) (by norm_num)

private theorem n55212 : subboxRatio N d hb 5 ![8,8,10]≤(206751281977/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(206751281977/200000000000:ℝ)) (Y:=(182354213/125000000000:ℝ)) (E:=(8442549623/500000000000:ℝ)) (C:=(9771729841/50000000000:ℝ)) (L:=(17819161/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n55211 N d hb hSeed) (n51224 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n55214 : subboxTail N d hb 5 ![8,8,10]≤(16883015843/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(206751281977/200000000000:ℝ)) (E:=(16883015843/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n55212 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n55381 : subboxTail N d hb 8 ![8,10,10]≤(14379091/6250000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(22446939407/1000000000000:ℝ)) (B:=(14379091/6250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n51406 N d hb hSeed) (by norm_num)

private theorem n55382 : subboxRatio N d hb 5 ![8,10,10]≤(1044844151403/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(206751281977/200000000000:ℝ)) (P:=(1044844151403/1000000000000:ℝ)) (Y:=(14379091/6250000000:ℝ)) (E:=(22446939407/1000000000000:ℝ)) (C:=(54752362401/250000000000:ℝ)) (L:=(1968223/3906250000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n55212 N d hb hSeed) (n55381 N d hb hSeed) (n51406 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n55385 : subboxTail N d hb 5 ![8,10,10]≤(11216679869/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1044844151403/1000000000000:ℝ)) (E:=(11216679869/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n55382 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n55665 : subboxRatio N d hb 5 ![10,10,10]≤(106028989541/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1044844151403/1000000000000:ℝ)) (P:=(106028989541/100000000000:ℝ)) (Y:=(37035691/10000000000:ℝ)) (E:=(30226494457/1000000000000:ℝ)) (C:=(49338405351/200000000000:ℝ)) (L:=(913640967/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n55382 N d hb hSeed) (n52118 N d hb hSeed) (n51705 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n55669 : subboxTail N d hb 5 ![10,10,10]≤(30172390857/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(106028989541/100000000000:ℝ)) (E:=(30172390857/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n55665 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n55670 : subboxTail N d hb 6 ![10,10,10]≤(599227397/40000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30172390857/1000000000000:ℝ)) (B:=(599227397/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55669 N d hb hSeed) (by norm_num)

private theorem n55671 : subboxRatio N d hb 6 ![10,10,10]≤(1030185790771/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(599227397/40000000000:ℝ)) (P:=(1030185790771/1000000000000:ℝ)) (n55670 N d hb hSeed) (by norm_num)

private theorem n56074 : subboxTail N d hb 10 ![10,10,12]≤(53503369/40000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(18870903023/1000000000000:ℝ)) (B:=(53503369/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n52130 N d hb hSeed) (by norm_num)

private theorem n56075 : subboxRatio N d hb 6 ![10,10,12]≤(207525110321/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1030185790771/1000000000000:ℝ)) (P:=(207525110321/200000000000:ℝ)) (Y:=(53503369/40000000000:ℝ)) (E:=(18870903023/1000000000000:ℝ)) (C:=(133117217773/500000000000:ℝ)) (L:=(356110981/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n55671 N d hb hSeed) (n56074 N d hb hSeed) (n52130 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n56077 : subboxTail N d hb 6 ![10,10,12]≤(4704859687/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(207525110321/200000000000:ℝ)) (E:=(4704859687/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n56075 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n56488 : subboxTail N d hb 10 ![10,12,12]≤(1954127141/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(11845180807/500000000000:ℝ)) (B:=(1954127141/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n52569 N d hb hSeed) (by norm_num)

private theorem n56489 : subboxRatio N d hb 6 ![10,12,12]≤(261795713909/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(207525110321/200000000000:ℝ)) (P:=(261795713909/250000000000:ℝ)) (Y:=(1954127141/1000000000000:ℝ)) (E:=(1823171567/500000000000:ℝ)) (C:=(287204052519/1000000000000:ℝ)) (L:=(280616617/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n56075 N d hb hSeed) (n56488 N d hb hSeed) (n52583 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n56493 : subboxTail N d hb 6 ![10,12,12]≤(2950571549/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(261795713909/250000000000:ℝ)) (E:=(2950571549/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n56489 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n57027 : subboxRatio N d hb 6 ![12,12,12]≤(1059599865091/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(261795713909/250000000000:ℝ)) (P:=(1059599865091/1000000000000:ℝ)) (Y:=(2891531597/1000000000000:ℝ)) (E:=(29969311471/1000000000000:ℝ)) (C:=(310617262931/1000000000000:ℝ)) (L:=(89815963/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n56489 N d hb hSeed) (n53604 N d hb hSeed) (n53136 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n57033 : subboxTail N d hb 6 ![12,12,12]≤(3728305383/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1059599865091/1000000000000:ℝ)) (E:=(3728305383/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n57027 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n57034 : subboxTail N d hb 7 ![12,12,12]≤(259530499/15625000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(3728305383/125000000000:ℝ)) (B:=(259530499/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n57033 N d hb hSeed) (by norm_num)

private theorem n57035 : subboxRatio N d hb 7 ![12,12,12]≤(129186974297/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(259530499/15625000000:ℝ)) (P:=(129186974297/125000000000:ℝ)) (n57034 N d hb hSeed) (by norm_num)

private theorem n57043 : subboxTail N d hb 8 ![12,12,12]≤(578116419/62500000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(3728305383/125000000000:ℝ)) (B:=(578116419/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n57033 N d hb hSeed) (by norm_num)

private theorem n57044 : subboxRatio N d hb 8 ![12,12,12]≤(1018585285369/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(578116419/62500000000:ℝ)) (P:=(1018585285369/1000000000000:ℝ)) (n57043 N d hb hSeed) (by norm_num)

private theorem n57496 : subboxRatio N d hb 7 ![12,12,14]≤(208055184401/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(129186974297/125000000000:ℝ)) (P:=(208055184401/200000000000:ℝ)) (Y:=(1250690853/1000000000000:ℝ)) (E:=(1266341487/62500000000:ℝ)) (C:=(328240119691/1000000000000:ℝ)) (L:=(82105383/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n57035 N d hb hSeed) (n53984 N d hb hSeed) (n53621 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n57504 : subboxTail N d hb 12 ![12,12,16]≤(1570076701/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13508711057/1000000000000:ℝ)) (B:=(1570076701/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n53999 N d hb hSeed) (by norm_num)

private theorem n57505 : subboxRatio N d hb 8 ![12,12,14]≤(1023040417939/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018585285369/1000000000000:ℝ)) (P:=(1023040417939/1000000000000:ℝ)) (Y:=(1570076701/1000000000000:ℝ)) (E:=(13508711057/1000000000000:ℝ)) (C:=(340920783799/1000000000000:ℝ)) (L:=(535271779/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n57044 N d hb hSeed) (n57504 N d hb hSeed) (n53999 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n57507 : subboxTail N d hb 8 ![12,12,14]≤(11521738283/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1023040417939/1000000000000:ℝ)) (E:=(11521738283/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n57505 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n57857 : subboxRatio N d hb 8 ![12,12,16]≤(513407739301/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018585285369/1000000000000:ℝ)) (P:=(513407739301/500000000000:ℝ)) (Y:=(1570076701/1000000000000:ℝ)) (E:=(13508711057/1000000000000:ℝ)) (C:=(58113490413/500000000000:ℝ)) (L:=(91242637/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n57044 N d hb hSeed) (n57504 N d hb hSeed) (n53999 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n57860 : subboxTail N d hb 8 ![12,12,16]≤(3352537611/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(513407739301/500000000000:ℝ)) (E:=(3352537611/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n57857 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n57965 : subboxTail N d hb 12 ![12,14,14]≤(1730573089/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(244874823/10000000000:ℝ)) (B:=(1730573089/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n54118 N d hb hSeed) (by norm_num)

private theorem n57966 : subboxRatio N d hb 7 ![12,14,14]≤(1048630246481/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(208055184401/200000000000:ℝ)) (P:=(1048630246481/1000000000000:ℝ)) (Y:=(1730573089/1000000000000:ℝ)) (E:=(244874823/10000000000:ℝ)) (C:=(69299215789/200000000000:ℝ)) (L:=(599636789/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n57496 N d hb hSeed) (n57965 N d hb hSeed) (n54118 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n57971 : subboxTail N d hb 7 ![12,14,14]≤(24329515979/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048630246481/1000000000000:ℝ)) (E:=(24329515979/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n57966 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n58337 : subboxRatio N d hb 7 ![14,14,14]≤(52950257251/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048630246481/1000000000000:ℝ)) (P:=(52950257251/50000000000:ℝ)) (Y:=(604120969/250000000000:ℝ)) (E:=(29752532793/1000000000000:ℝ)) (C:=(73264565663/200000000000:ℝ)) (L:=(110651651/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n57966 N d hb hSeed) (n54775 N d hb hSeed) (n54508 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n58345 : subboxTail N d hb 7 ![14,14,14]≤(14764148201/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(52950257251/50000000000:ℝ)) (E:=(14764148201/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n58337 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n58346 : subboxTail N d hb 8 ![14,14,14]≤(17852581279/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(14764148201/500000000000:ℝ)) (B:=(17852581279/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n58345 N d hb hSeed) (by norm_num)

private theorem n58347 : subboxRatio N d hb 8 ![14,14,14]≤(1036023877217/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(17852581279/1000000000000:ℝ)) (P:=(1036023877217/1000000000000:ℝ)) (n58346 N d hb hSeed) (by norm_num)

private theorem n58595 : subboxTail N d hb 12 ![14,14,14]≤(2385346797/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(14764148201/500000000000:ℝ)) (B:=(2385346797/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n58345 N d hb hSeed) (by norm_num)

private theorem n58596 : subboxRatio N d hb 7 ![14,14,16]≤(1068409462001/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048630246481/1000000000000:ℝ)) (P:=(1068409462001/1000000000000:ℝ)) (Y:=(2385346797/1000000000000:ℝ)) (E:=(14764148201/500000000000:ℝ)) (C:=(66806776001/500000000000:ℝ)) (L:=(159357329/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n57966 N d hb hSeed) (n58595 N d hb hSeed) (n58345 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n58599 : subboxTail N d hb 7 ![14,14,16]≤(34244843207/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(1068409462001/1000000000000:ℝ)) (E:=(34244843207/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n58596 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n58610 : subboxTail N d hb 14 ![14,14,16]≤(1172709287/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(34244843207/1000000000000:ℝ)) (B:=(1172709287/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n58599 N d hb hSeed) (by norm_num)

private theorem n58611 : subboxRatio N d hb 8 ![14,14,16]≤(208440921631/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1036023877217/1000000000000:ℝ)) (P:=(208440921631/200000000000:ℝ)) (Y:=(1172709287/1000000000000:ℝ)) (E:=(34244843207/1000000000000:ℝ)) (C:=(381340480317/1000000000000:ℝ)) (L:=(223600761/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n58347 N d hb hSeed) (n58610 N d hb hSeed) (n58599 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n58743 : subboxRatio N d hb 8 ![14,16,16]≤(262402171791/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(208440921631/200000000000:ℝ)) (P:=(262402171791/250000000000:ℝ)) (Y:=(98559409/62500000000:ℝ)) (E:=(6261713507/250000000000:ℝ)) (C:=(15912861671/40000000000:ℝ)) (L:=(1225283/1953125000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n58611 N d hb hSeed) (n55052 N d hb hSeed) (n54936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n58748 : subboxTail N d hb 8 ![14,16,16]≤(12409811699/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(262402171791/250000000000:ℝ)) (E:=(12409811699/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n58743 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n58874 : subboxTail N d hb 14 ![16,16,16]≤(263607541/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(14786128327/500000000000:ℝ)) (B:=(263607541/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55078 N d hb hSeed) (by norm_num)

private theorem n58875 : subboxRatio N d hb 8 ![16,16,16]≤(529257848869/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(262402171791/250000000000:ℝ)) (P:=(529257848869/500000000000:ℝ)) (Y:=(263607541/125000000000:ℝ)) (E:=(6131625021/500000000000:ℝ)) (C:=(414687664433/1000000000000:ℝ)) (L:=(218629591/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n58743 N d hb hSeed) (n58874 N d hb hSeed) (n55082 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n58883 : subboxTail N d hb 8 ![16,16,16]≤(14641468597/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(529257848869/500000000000:ℝ)) (E:=(14641468597/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n58875 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n59016 : subboxTail N d hb 8 ![8,8,10]≤(1458545713/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(16883015843/1000000000000:ℝ)) (B:=(1458545713/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55214 N d hb hSeed) (by norm_num)

private theorem n59017 : subboxRatio N d hb 5 ![8,8,10]≤(64609756937/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(64609756937/62500000000:ℝ)) (Y:=(1458545713/1000000000000:ℝ)) (E:=(16883015843/1000000000000:ℝ)) (C:=(3053514857/15625000000:ℝ)) (L:=(4453691/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n59016 N d hb hSeed) (n55214 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n59019 : subboxTail N d hb 5 ![8,8,10]≤(4220716567/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(64609756937/62500000000:ℝ)) (E:=(4220716567/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n59017 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n59176 : subboxTail N d hb 8 ![8,10,10]≤(45968561/20000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(11216679869/500000000000:ℝ)) (B:=(45968561/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55385 N d hb hSeed) (by norm_num)

private theorem n59177 : subboxRatio N d hb 5 ![8,10,10]≤(1044841508979/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(64609756937/62500000000:ℝ)) (P:=(1044841508979/1000000000000:ℝ)) (Y:=(45968561/20000000000:ℝ)) (E:=(11216679869/500000000000:ℝ)) (C:=(21895644253/100000000000:ℝ)) (L:=(503255629/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n59017 N d hb hSeed) (n59176 N d hb hSeed) (n55385 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n59180 : subboxTail N d hb 5 ![8,10,10]≤(2243203653/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1044841508979/1000000000000:ℝ)) (E:=(2243203653/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n59177 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n59441 : subboxTail N d hb 8 ![10,10,10]≤(3692968133/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30172390857/1000000000000:ℝ)) (B:=(3692968133/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n55669 N d hb hSeed) (by norm_num)

private theorem n59442 : subboxRatio N d hb 5 ![10,10,10]≤(53013800347/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1044841508979/1000000000000:ℝ)) (P:=(53013800347/50000000000:ℝ)) (Y:=(3692968133/1000000000000:ℝ)) (E:=(30172390857/1000000000000:ℝ)) (C:=(123257653147/500000000000:ℝ)) (L:=(91037317/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n59177 N d hb hSeed) (n59441 N d hb hSeed) (n55669 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n59446 : subboxTail N d hb 5 ![10,10,10]≤(15082713819/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(53013800347/50000000000:ℝ)) (E:=(15082713819/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n59442 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n59447 : subboxTail N d hb 6 ![10,10,10]≤(14976536309/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(15082713819/500000000000:ℝ)) (B:=(14976536309/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n59446 N d hb hSeed) (by norm_num)

private theorem n59448 : subboxRatio N d hb 6 ![10,10,10]≤(515088684629/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14976536309/1000000000000:ℝ)) (P:=(515088684629/500000000000:ℝ)) (n59447 N d hb hSeed) (by norm_num)

private theorem n59836 : subboxTail N d hb 10 ![10,10,12]≤(1331510041/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(4704859687/250000000000:ℝ)) (B:=(1331510041/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n56077 N d hb hSeed) (by norm_num)

private theorem n59837 : subboxRatio N d hb 6 ![10,10,12]≤(207521966333/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515088684629/500000000000:ℝ)) (P:=(207521966333/200000000000:ℝ)) (Y:=(1331510041/1000000000000:ℝ)) (E:=(4704859687/250000000000:ℝ)) (C:=(33249024063/125000000000:ℝ)) (L:=(14166851/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n59448 N d hb hSeed) (n59836 N d hb hSeed) (n56077 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n59839 : subboxTail N d hb 6 ![10,10,12]≤(9405785213/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(207521966333/200000000000:ℝ)) (E:=(9405785213/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n59837 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n60244 : subboxTail N d hb 10 ![10,12,12]≤(1942347343/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(2950571549/125000000000:ℝ)) (B:=(1942347343/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n56493 N d hb hSeed) (by norm_num)

private theorem n60245 : subboxRatio N d hb 6 ![10,12,12]≤(2045221271/1953125000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(207521966333/200000000000:ℝ)) (P:=(2045221271/1953125000:ℝ)) (Y:=(1942347343/1000000000000:ℝ)) (E:=(2950571549/125000000000:ℝ)) (C:=(57371390363/200000000000:ℝ)) (L:=(278587919/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n59837 N d hb hSeed) (n60244 N d hb hSeed) (n56493 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n60249 : subboxTail N d hb 6 ![10,12,12]≤(11794882619/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(2045221271/1953125000:ℝ)) (E:=(11794882619/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n60245 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n60776 : subboxTail N d hb 10 ![12,12,12]≤(2868594149/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(3728305383/125000000000:ℝ)) (B:=(2868594149/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n57033 N d hb hSeed) (by norm_num)

private theorem n60777 : subboxRatio N d hb 6 ![12,12,12]≤(1059543929853/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(2045221271/1953125000:ℝ)) (P:=(1059543929853/1000000000000:ℝ)) (Y:=(2868594149/1000000000000:ℝ)) (E:=(3728305383/125000000000:ℝ)) (C:=(62024577889/200000000000:ℝ)) (L:=(444808353/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n60245 N d hb hSeed) (n60776 N d hb hSeed) (n57033 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n60783 : subboxTail N d hb 6 ![12,12,12]≤(5959680157/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1059543929853/1000000000000:ℝ)) (E:=(5959680157/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n60777 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n60784 : subboxTail N d hb 7 ![12,12,12]≤(829586713/50000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(5959680157/200000000000:ℝ)) (B:=(829586713/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n60783 N d hb hSeed) (by norm_num)

private theorem n60785 : subboxRatio N d hb 7 ![12,12,12]≤(516729377083/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(829586713/50000000000:ℝ)) (P:=(516729377083/500000000000:ℝ)) (n60784 N d hb hSeed) (by norm_num)

private theorem n60790 : subboxTail N d hb 8 ![12,12,12]≤(4619134559/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(5959680157/200000000000:ℝ)) (B:=(4619134559/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n60783 N d hb hSeed) (by norm_num)

private theorem n60791 : subboxRatio N d hb 8 ![12,12,12]≤(1018561883853/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(4619134559/500000000000:ℝ)) (P:=(1018561883853/1000000000000:ℝ)) (n60790 N d hb hSeed) (by norm_num)

private theorem n61228 : subboxTail N d hb 12 ![12,12,14]≤(618368009/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11521738283/1000000000000:ℝ)) (B:=(618368009/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n57507 N d hb hSeed) (by norm_num)

private theorem n61229 : subboxRatio N d hb 7 ![12,12,14]≤(520110531009/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(516729377083/500000000000:ℝ)) (P:=(520110531009/500000000000:ℝ)) (Y:=(618368009/500000000000:ℝ)) (E:=(11521738283/1000000000000:ℝ)) (C:=(327626861537/1000000000000:ℝ)) (L:=(20259397/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n60785 N d hb hSeed) (n61228 N d hb hSeed) (n57507 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n61236 : subboxTail N d hb 12 ![12,12,16]≤(1552924977/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3352537611/250000000000:ℝ)) (B:=(1552924977/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n57860 N d hb hSeed) (by norm_num)

private theorem n61237 : subboxRatio N d hb 8 ![12,12,14]≤(1022999526827/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018561883853/1000000000000:ℝ)) (P:=(1022999526827/1000000000000:ℝ)) (Y:=(1552924977/1000000000000:ℝ)) (E:=(3352537611/250000000000:ℝ)) (C:=(340297228863/1000000000000:ℝ)) (L:=(264228033/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n60791 N d hb hSeed) (n61236 N d hb hSeed) (n57860 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n61239 : subboxTail N d hb 8 ![12,12,14]≤(11501284597/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1022999526827/1000000000000:ℝ)) (E:=(11501284597/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n61237 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n61581 : subboxRatio N d hb 8 ![12,12,16]≤(513381651813/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018561883853/1000000000000:ℝ)) (P:=(513381651813/500000000000:ℝ)) (Y:=(1552924977/1000000000000:ℝ)) (E:=(3352537611/250000000000:ℝ)) (C:=(28950550993/250000000000:ℝ)) (L:=(89916067/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n60791 N d hb hSeed) (n61236 N d hb hSeed) (n57860 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n61584 : subboxTail N d hb 8 ![12,12,16]≤(6692024453/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(513381651813/500000000000:ℝ)) (E:=(6692024453/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n61581 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n61687 : subboxTail N d hb 12 ![12,14,14]≤(1711479341/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(24329515979/1000000000000:ℝ)) (B:=(1711479341/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n57971 N d hb hSeed) (by norm_num)

private theorem n61688 : subboxRatio N d hb 7 ![12,14,14]≤(1048550492933/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(520110531009/500000000000:ℝ)) (P:=(1048550492933/1000000000000:ℝ)) (Y:=(1711479341/1000000000000:ℝ)) (E:=(24329515979/1000000000000:ℝ)) (C:=(172927985089/500000000000:ℝ)) (L:=(591925347/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n61229 N d hb hSeed) (n61687 N d hb hSeed) (n57971 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n61693 : subboxTail N d hb 7 ![12,14,14]≤(24289568453/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048550492933/1000000000000:ℝ)) (E:=(24289568453/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n61688 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62049 : subboxRatio N d hb 7 ![14,14,14]≤(26472171717/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048550492933/1000000000000:ℝ)) (P:=(26472171717/25000000000:ℝ)) (Y:=(2385346797/1000000000000:ℝ)) (E:=(14764148201/500000000000:ℝ)) (C:=(182765937747/500000000000:ℝ)) (L:=(27247509/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n61688 N d hb hSeed) (n58595 N d hb hSeed) (n58345 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62057 : subboxTail N d hb 7 ![14,14,14]≤(3683625459/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(26472171717/25000000000:ℝ)) (E:=(3683625459/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62049 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62058 : subboxTail N d hb 8 ![14,14,14]≤(1113226131/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(3683625459/125000000000:ℝ)) (B:=(1113226131/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62057 N d hb hSeed) (by norm_num)

private theorem n62059 : subboxRatio N d hb 8 ![14,14,14]≤(258985122483/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(1113226131/62500000000:ℝ)) (P:=(258985122483/250000000000:ℝ)) (n62058 N d hb hSeed) (by norm_num)

private theorem n62302 : subboxTail N d hb 12 ![14,14,14]≤(1188570827/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(3683625459/125000000000:ℝ)) (B:=(1188570827/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62057 N d hb hSeed) (by norm_num)

private theorem n62303 : subboxRatio N d hb 7 ![14,14,16]≤(534145510083/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048550492933/1000000000000:ℝ)) (P:=(534145510083/500000000000:ℝ)) (Y:=(1188570827/500000000000:ℝ)) (E:=(3683625459/125000000000:ℝ)) (C:=(66730087103/500000000000:ℝ)) (L:=(317253739/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n61688 N d hb hSeed) (n62302 N d hb hSeed) (n62057 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62306 : subboxTail N d hb 7 ![14,14,16]≤(34185413979/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(534145510083/500000000000:ℝ)) (E:=(34185413979/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62303 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62315 : subboxTail N d hb 14 ![14,14,16]≤(1168642529/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(34185413979/1000000000000:ℝ)) (B:=(1168642529/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62306 N d hb hSeed) (by norm_num)

private theorem n62316 : subboxRatio N d hb 8 ![14,14,16]≤(26052643709/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(258985122483/250000000000:ℝ)) (P:=(26052643709/25000000000:ℝ)) (Y:=(1168642529/1000000000000:ℝ)) (E:=(34185413979/1000000000000:ℝ)) (C:=(381151281131/1000000000000:ℝ)) (L:=(445429597/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n62059 N d hb hSeed) (n62315 N d hb hSeed) (n62306 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62318 : subboxTail N d hb 8 ![14,14,16]≤(2106221359/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(26052643709/25000000000:ℝ)) (E:=(2106221359/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62316 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62440 : subboxTail N d hb 14 ![14,16,16]≤(96999969/62500000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12409811699/500000000000:ℝ)) (B:=(96999969/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n58748 N d hb hSeed) (by norm_num)

private theorem n62441 : subboxRatio N d hb 8 ![14,16,16]≤(20989538147/20000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(26052643709/25000000000:ℝ)) (P:=(20989538147/20000000000:ℝ)) (Y:=(96999969/62500000000:ℝ)) (E:=(12409811699/500000000000:ℝ)) (C:=(396916174457/1000000000000:ℝ)) (L:=(123202741/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n62316 N d hb hSeed) (n62440 N d hb hSeed) (n58748 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62446 : subboxTail N d hb 8 ![14,16,16]≤(6188402987/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(20989538147/20000000000:ℝ)) (E:=(6188402987/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62441 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62568 : subboxTail N d hb 14 ![16,16,16]≤(207288693/100000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(14641468597/500000000000:ℝ)) (B:=(207288693/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n58883 N d hb hSeed) (by norm_num)

private theorem n62569 : subboxRatio N d hb 8 ![16,16,16]≤(105833840089/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(20989538147/20000000000:ℝ)) (P:=(105833840089/100000000000:ℝ)) (Y:=(207288693/100000000000:ℝ)) (E:=(14641468597/500000000000:ℝ)) (C:=(206834825097/500000000000:ℝ)) (L:=(857490411/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n62441 N d hb hSeed) (n62568 N d hb hSeed) (n58883 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62577 : subboxTail N d hb 8 ![16,16,16]≤(29194061157/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(105833840089/100000000000:ℝ)) (E:=(29194061157/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62569 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62710 : subboxTail N d hb 8 ![8,8,10]≤(1458525037/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(4220716567/250000000000:ℝ)) (B:=(1458525037/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n59019 N d hb hSeed) (by norm_num)

private theorem n62711 : subboxRatio N d hb 5 ![8,8,10]≤(516878044767/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(516878044767/500000000000:ℝ)) (Y:=(1458525037/1000000000000:ℝ)) (E:=(4220716567/250000000000:ℝ)) (C:=(195424258221/1000000000000:ℝ)) (L:=(285031173/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n62710 N d hb hSeed) (n59019 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62713 : subboxTail N d hb 5 ![8,8,10]≤(1688285553/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(516878044767/500000000000:ℝ)) (E:=(1688285553/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62711 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n62860 : subboxTail N d hb 8 ![8,10,10]≤(2298211141/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2243203653/100000000000:ℝ)) (B:=(2298211141/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n59180 N d hb hSeed) (by norm_num)

private theorem n62861 : subboxRatio N d hb 5 ![8,10,10]≤(522420630611/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(516878044767/500000000000:ℝ)) (P:=(522420630611/500000000000:ℝ)) (Y:=(2298211141/1000000000000:ℝ)) (E:=(2243203653/100000000000:ℝ)) (C:=(43790255291/200000000000:ℝ)) (L:=(251598131/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n62711 N d hb hSeed) (n62860 N d hb hSeed) (n59180 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n62864 : subboxTail N d hb 5 ![8,10,10]≤(1401994529/62500000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(522420630611/500000000000:ℝ)) (E:=(1401994529/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n62861 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n63108 : subboxTail N d hb 8 ![10,10,10]≤(3691604599/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(15082713819/500000000000:ℝ)) (B:=(3691604599/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n59446 N d hb hSeed) (by norm_num)

private theorem n63109 : subboxRatio N d hb 5 ![10,10,10]≤(1060274337231/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(522420630611/500000000000:ℝ)) (P:=(1060274337231/1000000000000:ℝ)) (Y:=(3691604599/1000000000000:ℝ)) (E:=(15082713819/500000000000:ℝ)) (C:=(12324627413/50000000000:ℝ)) (L:=(444313/488281250:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n62861 N d hb hSeed) (n63108 N d hb hSeed) (n59446 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n63113 : subboxTail N d hb 5 ![10,10,10]≤(15082295251/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1060274337231/1000000000000:ℝ)) (E:=(15082295251/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n63109 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n63114 : subboxTail N d hb 6 ![10,10,10]≤(2995207513/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(15082295251/500000000000:ℝ)) (B:=(2995207513/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n63113 N d hb hSeed) (by norm_num)

private theorem n63115 : subboxRatio N d hb 6 ![10,10,10]≤(32193011151/31250000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(2995207513/200000000000:ℝ)) (P:=(32193011151/31250000000:ℝ)) (n63114 N d hb hSeed) (by norm_num)

private theorem n63481 : subboxTail N d hb 10 ![10,10,12]≤(1330582339/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(9405785213/500000000000:ℝ)) (B:=(1330582339/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n59839 N d hb hSeed) (by norm_num)

private theorem n63482 : subboxRatio N d hb 6 ![10,10,12]≤(8106310637/7812500000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(32193011151/31250000000:ℝ)) (P:=(8106310637/7812500000:ℝ)) (Y:=(1330582339/1000000000000:ℝ)) (E:=(9405785213/500000000000:ℝ)) (C:=(265955117213/1000000000000:ℝ)) (L:=(353875181/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n63115 N d hb hSeed) (n63481 N d hb hSeed) (n59839 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n63484 : subboxTail N d hb 6 ![10,10,12]≤(9405267131/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(8106310637/7812500000:ℝ)) (E:=(9405267131/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n63482 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n63878 : subboxTail N d hb 10 ![10,12,12]≤(970158521/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(11794882619/500000000000:ℝ)) (B:=(970158521/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n60249 N d hb hSeed) (by norm_num)

private theorem n63879 : subboxRatio N d hb 6 ![10,12,12]≤(1047148968813/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(8106310637/7812500000:ℝ)) (P:=(1047148968813/1000000000000:ℝ)) (Y:=(970158521/500000000000:ℝ)) (E:=(11794882619/500000000000:ℝ)) (C:=(71699239351/250000000000:ℝ)) (L:=(17389907/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n63482 N d hb hSeed) (n63878 N d hb hSeed) (n60249 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n63883 : subboxTail N d hb 6 ![10,12,12]≤(23587600659/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1047148968813/1000000000000:ℝ)) (E:=(23587600659/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n63879 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n64407 : subboxTail N d hb 10 ![12,12,12]≤(1432050279/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(5959680157/200000000000:ℝ)) (B:=(1432050279/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n60783 N d hb hSeed) (by norm_num)

private theorem n64408 : subboxRatio N d hb 6 ![12,12,12]≤(1059534755131/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1047148968813/1000000000000:ℝ)) (P:=(1059534755131/1000000000000:ℝ)) (Y:=(1432050279/500000000000:ℝ)) (E:=(5959680157/200000000000:ℝ)) (C:=(310025668347/1000000000000:ℝ)) (L:=(887944689/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n63879 N d hb hSeed) (n64407 N d hb hSeed) (n60783 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n64414 : subboxTail N d hb 6 ![12,12,12]≤(3724225149/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1059534755131/1000000000000:ℝ)) (E:=(3724225149/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n64408 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n64415 : subboxTail N d hb 7 ![12,12,12]≤(3317749281/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(3724225149/125000000000:ℝ)) (B:=(3317749281/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n64414 N d hb hSeed) (by norm_num)

private theorem n64416 : subboxRatio N d hb 7 ![12,12,12]≤(516726339659/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(3317749281/200000000000:ℝ)) (P:=(516726339659/500000000000:ℝ)) (n64415 N d hb hSeed) (by norm_num)

private theorem n64421 : subboxTail N d hb 8 ![12,12,12]≤(1847273569/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(3724225149/125000000000:ℝ)) (B:=(1847273569/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n64414 N d hb hSeed) (by norm_num)

private theorem n64422 : subboxRatio N d hb 8 ![12,12,12]≤(1018558046181/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1847273569/200000000000:ℝ)) (P:=(1018558046181/1000000000000:ℝ)) (n64421 N d hb hSeed) (by norm_num)

private theorem n64859 : subboxTail N d hb 12 ![12,12,14]≤(308361063/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11501284597/1000000000000:ℝ)) (B:=(308361063/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n61239 N d hb hSeed) (by norm_num)

private theorem n64860 : subboxRatio N d hb 7 ![12,12,14]≤(1040211246419/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(516726339659/500000000000:ℝ)) (P:=(1040211246419/1000000000000:ℝ)) (Y:=(308361063/250000000000:ℝ)) (E:=(11501284597/1000000000000:ℝ)) (C:=(327481361783/1000000000000:ℝ)) (L:=(403930003/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n64416 N d hb hSeed) (n64859 N d hb hSeed) (n61239 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n64866 : subboxTail N d hb 12 ![12,12,16]≤(1548393261/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(6692024453/500000000000:ℝ)) (B:=(1548393261/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n61584 N d hb hSeed) (by norm_num)

private theorem n64867 : subboxRatio N d hb 8 ![12,12,14]≤(1022991468947/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018558046181/1000000000000:ℝ)) (P:=(1022991468947/1000000000000:ℝ)) (Y:=(1548393261/1000000000000:ℝ)) (E:=(6692024453/500000000000:ℝ)) (C:=(340131519153/1000000000000:ℝ)) (L:=(65832169/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n64422 N d hb hSeed) (n64866 N d hb hSeed) (n61584 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n64869 : subboxTail N d hb 8 ![12,12,14]≤(11497254059/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1022991468947/1000000000000:ℝ)) (E:=(11497254059/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n64867 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n65208 : subboxRatio N d hb 8 ![12,12,16]≤(513376334569/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018558046181/1000000000000:ℝ)) (P:=(513376334569/500000000000:ℝ)) (Y:=(1548393261/1000000000000:ℝ)) (E:=(6692024453/500000000000:ℝ)) (C:=(115689450321/1000000000000:ℝ)) (L:=(35826553/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n64422 N d hb hSeed) (n64866 N d hb hSeed) (n61584 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n65211 : subboxTail N d hb 8 ![12,12,16]≤(2675745761/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(513376334569/500000000000:ℝ)) (E:=(2675745761/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n65208 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n65314 : subboxTail N d hb 12 ![12,14,14]≤(853332391/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(24289568453/1000000000000:ℝ)) (B:=(853332391/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n61693 N d hb hSeed) (by norm_num)

private theorem n65315 : subboxRatio N d hb 7 ![12,14,14]≤(1048535105423/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1040211246419/1000000000000:ℝ)) (P:=(1048535105423/1000000000000:ℝ)) (Y:=(853332391/500000000000:ℝ)) (E:=(24289568453/1000000000000:ℝ)) (C:=(13827745013/40000000000:ℝ)) (L:=(117996627/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n64860 N d hb hSeed) (n65314 N d hb hSeed) (n61693 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n65320 : subboxTail N d hb 7 ![12,14,14]≤(12140930537/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048535105423/1000000000000:ℝ)) (E:=(12140930537/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n65315 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n65670 : subboxRatio N d hb 7 ![14,14,14]≤(1058862328361/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048535105423/1000000000000:ℝ)) (P:=(1058862328361/1000000000000:ℝ)) (Y:=(1188570827/500000000000:ℝ)) (E:=(3683625459/125000000000:ℝ)) (C:=(365322014401/1000000000000:ℝ)) (L:=(868422177/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n65315 N d hb hSeed) (n62302 N d hb hSeed) (n62057 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n65678 : subboxTail N d hb 7 ![14,14,14]≤(14728350761/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1058862328361/1000000000000:ℝ)) (E:=(14728350761/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n65670 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n65679 : subboxTail N d hb 8 ![14,14,14]≤(1112695029/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(14728350761/500000000000:ℝ)) (B:=(1112695029/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n65678 N d hb hSeed) (by norm_num)

private theorem n65680 : subboxRatio N d hb 8 ![14,14,14]≤(1035923192027/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(1112695029/62500000000:ℝ)) (P:=(1035923192027/1000000000000:ℝ)) (n65679 N d hb hSeed) (by norm_num)

private theorem n65694 : subboxTail N d hb 11 ![14,14,14]≤(1965179313/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=11) (Y:=(14728350761/500000000000:ℝ)) (B:=(1965179313/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n65678 N d hb hSeed) (by norm_num)

private theorem n65929 : subboxTail N d hb 14 ![14,14,16]≤(1164479969/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(2106221359/100000000000:ℝ)) (B:=(1164479969/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62318 N d hb hSeed) (by norm_num)

private theorem n65930 : subboxRatio N d hb 8 ![14,14,16]≤(1042082798263/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1035923192027/1000000000000:ℝ)) (P:=(1042082798263/1000000000000:ℝ)) (Y:=(1164479969/1000000000000:ℝ)) (E:=(2106221359/100000000000:ℝ)) (C:=(95239259913/250000000000:ℝ)) (L:=(443616841/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n65680 N d hb hSeed) (n65929 N d hb hSeed) (n62318 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n65932 : subboxTail N d hb 8 ![14,14,16]≤(21050723269/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1042082798263/1000000000000:ℝ)) (E:=(21050723269/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n65930 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n66052 : subboxTail N d hb 14 ![14,16,16]≤(154478311/100000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6188402987/250000000000:ℝ)) (B:=(154478311/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62446 N d hb hSeed) (by norm_num)

private theorem n66053 : subboxRatio N d hb 8 ![14,16,16]≤(1049445283553/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1042082798263/1000000000000:ℝ)) (P:=(1049445283553/1000000000000:ℝ)) (Y:=(154478311/100000000000:ℝ)) (E:=(6188402987/250000000000:ℝ)) (C:=(79330399313/200000000000:ℝ)) (L:=(76592663/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n65930 N d hb hSeed) (n66052 N d hb hSeed) (n62446 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n66058 : subboxTail N d hb 8 ![14,16,16]≤(12368885489/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1049445283553/1000000000000:ℝ)) (E:=(12368885489/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n66053 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n66180 : subboxTail N d hb 14 ![16,16,16]≤(412377911/200000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(29194061157/1000000000000:ℝ)) (B:=(412377911/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62577 N d hb hSeed) (by norm_num)

private theorem n66181 : subboxRatio N d hb 8 ![16,16,16]≤(105829417611/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1049445283553/1000000000000:ℝ)) (P:=(105829417611/100000000000:ℝ)) (Y:=(412377911/200000000000:ℝ)) (E:=(29194061157/1000000000000:ℝ)) (C:=(206677706109/500000000000:ℝ)) (L:=(426146603/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n66053 N d hb hSeed) (n66180 N d hb hSeed) (n62577 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n66189 : subboxTail N d hb 8 ![16,16,16]≤(29171892207/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(105829417611/100000000000:ℝ)) (E:=(29171892207/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n66181 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n66322 : subboxTail N d hb 8 ![8,8,10]≤(1458523553/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(1688285553/100000000000:ℝ)) (B:=(1458523553/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62713 N d hb hSeed) (by norm_num)

private theorem n66323 : subboxRatio N d hb 5 ![8,8,10]≤(516878043997/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(516878043997/500000000000:ℝ)) (Y:=(1458523553/1000000000000:ℝ)) (E:=(1688285553/100000000000:ℝ)) (C:=(97712104263/500000000000:ℝ)) (L:=(28503081/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n66322 N d hb hSeed) (n62713 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n66325 : subboxTail N d hb 5 ![8,8,10]≤(422071369/25000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(516878043997/500000000000:ℝ)) (E:=(422071369/25000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n66323 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n66464 : subboxTail N d hb 8 ![8,10,10]≤(574547701/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(1401994529/62500000000:ℝ)) (B:=(574547701/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n62864 N d hb hSeed) (by norm_num)

private theorem n66465 : subboxRatio N d hb 5 ![8,10,10]≤(261210309647/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(516878043997/500000000000:ℝ)) (P:=(261210309647/250000000000:ℝ)) (Y:=(574547701/250000000000:ℝ)) (E:=(1401994529/62500000000:ℝ)) (C:=(218950792087/1000000000000:ℝ)) (L:=(62898837/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n66323 N d hb hSeed) (n66464 N d hb hSeed) (n62864 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n66468 : subboxTail N d hb 5 ![8,10,10]≤(2243190113/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(261210309647/250000000000:ℝ)) (E:=(2243190113/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n66465 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n66700 : subboxTail N d hb 8 ![10,10,10]≤(922860171/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(15082295251/500000000000:ℝ)) (B:=(922860171/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n63113 N d hb hSeed) (by norm_num)

private theorem n66701 : subboxRatio N d hb 5 ![10,10,10]≤(42410965823/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(261210309647/250000000000:ℝ)) (P:=(42410965823/40000000000:ℝ)) (Y:=(922860171/250000000000:ℝ)) (E:=(15082295251/500000000000:ℝ)) (C:=(246489812011/1000000000000:ℝ)) (L:=(22747563/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n66465 N d hb hSeed) (n66700 N d hb hSeed) (n63113 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n66705 : subboxTail N d hb 5 ![10,10,10]≤(7541123603/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(42410965823/40000000000:ℝ)) (E:=(7541123603/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n66701 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n66706 : subboxTail N d hb 6 ![10,10,10]≤(14975980317/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(7541123603/250000000000:ℝ)) (B:=(14975980317/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n66705 N d hb hSeed) (by norm_num)

private theorem n66707 : subboxRatio N d hb 6 ![10,10,10]≤(1030176240621/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14975980317/1000000000000:ℝ)) (P:=(1030176240621/1000000000000:ℝ)) (n66706 N d hb hSeed) (by norm_num)

private theorem n67050 : subboxTail N d hb 10 ![10,10,12]≤(41576881/31250000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(9405267131/500000000000:ℝ)) (B:=(41576881/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n63484 N d hb hSeed) (by norm_num)

private theorem n67051 : subboxRatio N d hb 6 ![10,10,12]≤(129700938703/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1030176240621/1000000000000:ℝ)) (P:=(129700938703/125000000000:ℝ)) (Y:=(41576881/31250000000:ℝ)) (E:=(9405267131/500000000000:ℝ)) (C:=(26595023417/100000000000:ℝ)) (L:=(353836199/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n66707 N d hb hSeed) (n67050 N d hb hSeed) (n63484 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n67053 : subboxTail N d hb 6 ![10,10,12]≤(4702602043/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(129700938703/125000000000:ℝ)) (E:=(4702602043/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n67051 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n67062 : subboxTail N d hb 9 ![10,10,12]≤(2579867071/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=9) (Y:=(4702602043/250000000000:ℝ)) (B:=(2579867071/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67053 N d hb hSeed) (by norm_num)

private theorem n67426 : subboxTail N d hb 10 ![10,12,12]≤(388004063/200000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(23587600659/1000000000000:ℝ)) (B:=(388004063/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n63883 N d hb hSeed) (by norm_num)

private theorem n67427 : subboxRatio N d hb 6 ![10,12,12]≤(523574199237/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(129700938703/125000000000:ℝ)) (P:=(523574199237/500000000000:ℝ)) (Y:=(388004063/200000000000:ℝ)) (E:=(23587600659/1000000000000:ℝ)) (C:=(286788185091/1000000000000:ℝ)) (L:=(111274981/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n67051 N d hb hSeed) (n67426 N d hb hSeed) (n63883 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n67431 : subboxTail N d hb 6 ![10,12,12]≤(23587315013/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(523574199237/500000000000:ℝ)) (E:=(23587315013/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n67427 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n67442 : subboxTail N d hb 9 ![10,12,12]≤(3622578129/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=9) (Y:=(23587315013/1000000000000:ℝ)) (B:=(3622578129/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67431 N d hb hSeed) (by norm_num)

private theorem n67939 : subboxTail N d hb 10 ![12,12,12]≤(715840943/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(3724225149/125000000000:ℝ)) (B:=(715840943/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n64414 N d hb hSeed) (by norm_num)

private theorem n67940 : subboxRatio N d hb 6 ![12,12,12]≤(211906683737/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(523574199237/500000000000:ℝ)) (P:=(211906683737/200000000000:ℝ)) (Y:=(715840943/250000000000:ℝ)) (E:=(3724225149/125000000000:ℝ)) (C:=(62001943191/200000000000:ℝ)) (L:=(887670589/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n67427 N d hb hSeed) (n67939 N d hb hSeed) (n64414 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n67946 : subboxTail N d hb 6 ![12,12,12]≤(29793131187/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(211906683737/200000000000:ℝ)) (E:=(29793131187/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n67940 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n67947 : subboxTail N d hb 7 ![12,12,12]≤(16588311183/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(29793131187/1000000000000:ℝ)) (B:=(16588311183/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67946 N d hb hSeed) (by norm_num)

private theorem n67948 : subboxRatio N d hb 7 ![12,12,12]≤(516725897217/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(16588311183/1000000000000:ℝ)) (P:=(516725897217/500000000000:ℝ)) (n67947 N d hb hSeed) (by norm_num)

private theorem n67953 : subboxTail N d hb 8 ![12,12,12]≤(4618045451/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(29793131187/1000000000000:ℝ)) (B:=(4618045451/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67946 N d hb hSeed) (by norm_num)

private theorem n67954 : subboxRatio N d hb 8 ![12,12,12]≤(50927874359/50000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(4618045451/500000000000:ℝ)) (P:=(50927874359/50000000000:ℝ)) (n67953 N d hb hSeed) (by norm_num)

private theorem n68386 : subboxTail N d hb 12 ![12,12,14]≤(308198983/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11497254059/1000000000000:ℝ)) (B:=(308198983/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n64869 N d hb hSeed) (by norm_num)

private theorem n68387 : subboxRatio N d hb 7 ![12,12,14]≤(1040209679027/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(516725897217/500000000000:ℝ)) (P:=(1040209679027/1000000000000:ℝ)) (Y:=(308198983/250000000000:ℝ)) (E:=(11497254059/1000000000000:ℝ)) (C:=(327452667169/1000000000000:ℝ)) (L:=(100920579/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n67948 N d hb hSeed) (n68386 N d hb hSeed) (n64869 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n68393 : subboxTail N d hb 12 ![12,12,16]≤(1547470133/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(2675745761/200000000000:ℝ)) (B:=(1547470133/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n65211 N d hb hSeed) (by norm_num)

private theorem n68394 : subboxRatio N d hb 8 ![12,12,14]≤(511495044211/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(50927874359/50000000000:ℝ)) (P:=(511495044211/500000000000:ℝ)) (Y:=(1547470133/1000000000000:ℝ)) (E:=(2675745761/200000000000:ℝ)) (C:=(34009771387/100000000000:ℝ)) (L:=(263145527/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n67954 N d hb hSeed) (n68393 N d hb hSeed) (n65211 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n68396 : subboxTail N d hb 8 ![12,12,14]≤(11496563523/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(511495044211/500000000000:ℝ)) (E:=(11496563523/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n68394 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n68733 : subboxRatio N d hb 8 ![12,12,16]≤(12834385027/12500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(50927874359/50000000000:ℝ)) (P:=(12834385027/12500000000:ℝ)) (Y:=(1547470133/1000000000000:ℝ)) (E:=(2675745761/200000000000:ℝ)) (C:=(5783322749/50000000000:ℝ)) (L:=(11186899/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n67954 N d hb hSeed) (n68393 N d hb hSeed) (n65211 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n68736 : subboxTail N d hb 8 ![12,12,16]≤(6688897407/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(12834385027/12500000000:ℝ)) (E:=(6688897407/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n68733 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n68839 : subboxTail N d hb 12 ![12,14,14]≤(1705736523/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12140930537/500000000000:ℝ)) (B:=(1705736523/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n65320 N d hb hSeed) (by norm_num)

private theorem n68840 : subboxRatio N d hb 7 ![12,14,14]≤(262133130217/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1040209679027/1000000000000:ℝ)) (P:=(262133130217/250000000000:ℝ)) (Y:=(1705736523/1000000000000:ℝ)) (E:=(12140930537/500000000000:ℝ)) (C:=(172831140477/500000000000:ℝ)) (L:=(589608777/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n68387 N d hb hSeed) (n68839 N d hb hSeed) (n65320 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n68845 : subboxTail N d hb 7 ![12,14,14]≤(24280566509/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(262133130217/250000000000:ℝ)) (E:=(24280566509/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n68840 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69194 : subboxTail N d hb 12 ![14,14,14]≤(1187720357/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(14728350761/500000000000:ℝ)) (B:=(1187720357/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n65678 N d hb hSeed) (by norm_num)

private theorem n69195 : subboxRatio N d hb 7 ![14,14,14]≤(1058857954013/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(262133130217/250000000000:ℝ)) (P:=(1058857954013/1000000000000:ℝ)) (Y:=(1187720357/500000000000:ℝ)) (E:=(1965179313/500000000000:ℝ)) (C:=(18263921721/50000000000:ℝ)) (L:=(173539453/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n68840 N d hb hSeed) (n69194 N d hb hSeed) (n65694 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n69203 : subboxTail N d hb 7 ![14,14,14]≤(3681813581/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1058857954013/1000000000000:ℝ)) (E:=(3681813581/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n69195 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69204 : subboxTail N d hb 8 ![14,14,14]≤(17801605803/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(3681813581/125000000000:ℝ)) (B:=(17801605803/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69203 N d hb hSeed) (by norm_num)

private theorem n69205 : subboxRatio N d hb 8 ![14,14,14]≤(129490013597/125000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(17801605803/1000000000000:ℝ)) (P:=(129490013597/125000000000:ℝ)) (n69204 N d hb hSeed) (by norm_num)

private theorem n69454 : subboxTail N d hb 14 ![14,14,16]≤(1163368469/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(21050723269/1000000000000:ℝ)) (B:=(1163368469/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n65932 N d hb hSeed) (by norm_num)

private theorem n69455 : subboxRatio N d hb 8 ![14,14,16]≤(521039217713/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(129490013597/125000000000:ℝ)) (P:=(521039217713/500000000000:ℝ)) (Y:=(1163368469/1000000000000:ℝ)) (E:=(21050723269/1000000000000:ℝ)) (C:=(190452535989/500000000000:ℝ)) (L:=(8862659/20000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n69205 N d hb hSeed) (n69454 N d hb hSeed) (n65932 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n69457 : subboxTail N d hb 8 ![14,14,16]≤(21048538949/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(521039217713/500000000000:ℝ)) (E:=(21048538949/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n69455 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69577 : subboxTail N d hb 14 ![14,16,16]≤(771526757/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12368885489/500000000000:ℝ)) (B:=(771526757/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n66058 N d hb hSeed) (by norm_num)

private theorem n69578 : subboxRatio N d hb 8 ![14,16,16]≤(524719506633/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(521039217713/500000000000:ℝ)) (P:=(524719506633/500000000000:ℝ)) (Y:=(771526757/500000000000:ℝ)) (E:=(12368885489/500000000000:ℝ)) (C:=(396588522331/1000000000000:ℝ)) (L:=(9561833/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n69455 N d hb hSeed) (n69577 N d hb hSeed) (n66058 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n69583 : subboxTail N d hb 8 ![14,16,16]≤(989385203/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(524719506633/500000000000:ℝ)) (E:=(989385203/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n69578 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69705 : subboxTail N d hb 14 ![16,16,16]≤(1029575157/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(29171892207/1000000000000:ℝ)) (B:=(1029575157/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n66189 N d hb hSeed) (by norm_num)

private theorem n69706 : subboxRatio N d hb 8 ![16,16,16]≤(1058285011593/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(524719506633/500000000000:ℝ)) (P:=(1058285011593/1000000000000:ℝ)) (Y:=(1029575157/500000000000:ℝ)) (E:=(29171892207/1000000000000:ℝ)) (C:=(206638458999/500000000000:ℝ)) (L:=(170199859/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n69578 N d hb hSeed) (n69705 N d hb hSeed) (n66189 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n69714 : subboxTail N d hb 8 ![16,16,16]≤(14583649119/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1058285011593/1000000000000:ℝ)) (E:=(14583649119/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n69706 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69847 : subboxTail N d hb 8 ![8,8,10]≤(1458523447/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(422071369/25000000000:ℝ)) (B:=(1458523447/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n66325 N d hb hSeed) (by norm_num)

private theorem n69848 : subboxRatio N d hb 5 ![8,8,10]≤(1033756087883/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(1033756087883/1000000000000:ℝ)) (Y:=(1458523447/1000000000000:ℝ)) (E:=(422071369/25000000000:ℝ)) (C:=(195424204999/1000000000000:ℝ)) (L:=(57006157/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n69847 N d hb hSeed) (n66325 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n69850 : subboxTail N d hb 5 ![8,8,10]≤(1055178419/62500000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1033756087883/1000000000000:ℝ)) (E:=(1055178419/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n69848 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69980 : subboxTail N d hb 8 ![8,10,10]≤(1149094473/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2243190113/100000000000:ℝ)) (B:=(1149094473/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n66468 N d hb hSeed) (by norm_num)

private theorem n69981 : subboxRatio N d hb 5 ![8,10,10]≤(522420618279/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1033756087883/1000000000000:ℝ)) (P:=(522420618279/500000000000:ℝ)) (Y:=(1149094473/500000000000:ℝ)) (E:=(2243190113/100000000000:ℝ)) (C:=(21895074783/100000000000:ℝ)) (L:=(125797547/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n69848 N d hb hSeed) (n69980 N d hb hSeed) (n66468 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n69984 : subboxTail N d hb 5 ![8,10,10]≤(11215950057/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(522420618279/500000000000:ℝ)) (E:=(11215950057/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n69981 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n69985 : subboxTail N d hb 6 ![8,10,10]≤(328011671/31250000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=6) (Y:=(11215950057/500000000000:ℝ)) (B:=(328011671/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69984 N d hb hSeed) (by norm_num)

private theorem n70195 : subboxTail N d hb 8 ![10,10,10]≤(369142187/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(7541123603/250000000000:ℝ)) (B:=(369142187/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n66705 N d hb hSeed) (by norm_num)

private theorem n70196 : subboxRatio N d hb 5 ![10,10,10]≤(530137062149/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(522420618279/500000000000:ℝ)) (P:=(530137062149/500000000000:ℝ)) (Y:=(369142187/100000000000:ℝ)) (E:=(7541123603/250000000000:ℝ)) (C:=(6162237449/25000000000:ℝ)) (L:=(909896723/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n69981 N d hb hSeed) (n70195 N d hb hSeed) (n66705 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n70200 : subboxTail N d hb 5 ![10,10,10]≤(942640117/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(530137062149/500000000000:ℝ)) (E:=(942640117/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n70196 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n70201 : subboxTail N d hb 6 ![10,10,10]≤(14975973961/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(942640117/31250000000:ℝ)) (B:=(14975973961/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n70200 N d hb hSeed) (by norm_num)

private theorem n70202 : subboxRatio N d hb 6 ![10,10,10]≤(1030176227719/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14975973961/1000000000000:ℝ)) (P:=(1030176227719/1000000000000:ℝ)) (n70201 N d hb hSeed) (by norm_num)

private theorem n70524 : subboxTail N d hb 10 ![10,10,12]≤(83152833/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(4702602043/250000000000:ℝ)) (B:=(83152833/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67053 N d hb hSeed) (by norm_num)

private theorem n70525 : subboxRatio N d hb 6 ![10,10,12]≤(518803740233/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1030176227719/1000000000000:ℝ)) (P:=(518803740233/500000000000:ℝ)) (Y:=(83152833/62500000000:ℝ)) (E:=(2579867071/1000000000000:ℝ)) (C:=(132974820067/500000000000:ℝ)) (L:=(11057233/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n70202 N d hb hSeed) (n70524 N d hb hSeed) (n67062 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n70527 : subboxTail N d hb 6 ![10,10,12]≤(9405196789/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(518803740233/500000000000:ℝ)) (E:=(9405196789/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n70525 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n70884 : subboxTail N d hb 10 ![10,12,12]≤(1939981159/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(23587315013/1000000000000:ℝ)) (B:=(1939981159/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67431 N d hb hSeed) (by norm_num)

private theorem n70885 : subboxRatio N d hb 6 ![10,12,12]≤(523574164079/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(518803740233/500000000000:ℝ)) (P:=(523574164079/500000000000:ℝ)) (Y:=(1939981159/1000000000000:ℝ)) (E:=(3622578129/1000000000000:ℝ)) (C:=(143393513769/500000000000:ℝ)) (L:=(55636143/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n70525 N d hb hSeed) (n70884 N d hb hSeed) (n67442 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n70889 : subboxTail N d hb 6 ![10,12,12]≤(5896819949/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(523574164079/500000000000:ℝ)) (E:=(5896819949/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n70885 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n71365 : subboxTail N d hb 10 ![12,12,12]≤(1431628227/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(29793131187/1000000000000:ℝ)) (B:=(1431628227/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n67946 N d hb hSeed) (by norm_num)

private theorem n71366 : subboxRatio N d hb 6 ![12,12,12]≤(1059533239511/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(523574164079/500000000000:ℝ)) (P:=(1059533239511/1000000000000:ℝ)) (Y:=(1431628227/500000000000:ℝ)) (E:=(29793131187/1000000000000:ℝ)) (C:=(310007392119/1000000000000:ℝ)) (L:=(443815333/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n70885 N d hb hSeed) (n71365 N d hb hSeed) (n67946 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n71372 : subboxTail N d hb 6 ![12,12,12]≤(29793041361/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1059533239511/1000000000000:ℝ)) (E:=(29793041361/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n71366 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n71373 : subboxTail N d hb 7 ![12,12,12]≤(16588252833/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(29793041361/1000000000000:ℝ)) (B:=(16588252833/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n71372 N d hb hSeed) (by norm_num)

private theorem n71374 : subboxRatio N d hb 7 ![12,12,12]≤(1033451675799/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(16588252833/1000000000000:ℝ)) (P:=(1033451675799/1000000000000:ℝ)) (n71373 N d hb hSeed) (by norm_num)

private theorem n71379 : subboxTail N d hb 8 ![12,12,12]≤(9236053773/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(29793041361/1000000000000:ℝ)) (B:=(9236053773/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n71372 N d hb hSeed) (by norm_num)

private theorem n71380 : subboxRatio N d hb 8 ![12,12,12]≤(254639353059/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9236053773/1000000000000:ℝ)) (P:=(254639353059/250000000000:ℝ)) (n71379 N d hb hSeed) (by norm_num)

private theorem n71800 : subboxTail N d hb 12 ![12,12,14]≤(1232684869/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11496563523/1000000000000:ℝ)) (B:=(1232684869/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n68396 N d hb hSeed) (by norm_num)

private theorem n71801 : subboxRatio N d hb 7 ![12,12,14]≤(520104724607/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1033451675799/1000000000000:ℝ)) (P:=(520104724607/500000000000:ℝ)) (Y:=(1232684869/1000000000000:ℝ)) (E:=(11496563523/1000000000000:ℝ)) (C:=(65489550047/200000000000:ℝ)) (L:=(403639887/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n71374 N d hb hSeed) (n71800 N d hb hSeed) (n68396 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n71807 : subboxTail N d hb 12 ![12,12,16]≤(1547308089/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(6688897407/500000000000:ℝ)) (B:=(1547308089/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n68736 N d hb hSeed) (by norm_num)

private theorem n71808 : subboxRatio N d hb 8 ![12,12,14]≤(1022989873247/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(254639353059/250000000000:ℝ)) (P:=(1022989873247/1000000000000:ℝ)) (Y:=(1547308089/1000000000000:ℝ)) (E:=(6688897407/500000000000:ℝ)) (C:=(170045889027/500000000000:ℝ)) (L:=(526226759/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n71380 N d hb hSeed) (n71807 N d hb hSeed) (n68736 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n71810 : subboxTail N d hb 8 ![12,12,14]≤(11496455893/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1022989873247/1000000000000:ℝ)) (E:=(11496455893/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n71808 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n72140 : subboxRatio N d hb 8 ![12,12,16]≤(1026750505589/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(254639353059/250000000000:ℝ)) (P:=(1026750505589/1000000000000:ℝ)) (Y:=(1547308089/1000000000000:ℝ)) (E:=(6688897407/500000000000:ℝ)) (C:=(46264967/400000000:ℝ)) (L:=(89482697/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n71380 N d hb hSeed) (n71807 N d hb hSeed) (n68736 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n72143 : subboxTail N d hb 8 ![12,12,16]≤(13377646449/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1026750505589/1000000000000:ℝ)) (E:=(13377646449/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n72140 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n72246 : subboxTail N d hb 12 ![12,14,14]≤(170558063/100000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(24280566509/1000000000000:ℝ)) (B:=(170558063/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n68845 N d hb hSeed) (by norm_num)

private theorem n72247 : subboxRatio N d hb 7 ![12,14,14]≤(1048532126109/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(520104724607/500000000000:ℝ)) (P:=(1048532126109/1000000000000:ℝ)) (Y:=(170558063/100000000000:ℝ)) (E:=(24280566509/1000000000000:ℝ)) (C:=(10801781737/31250000000:ℝ)) (L:=(58954591/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n71801 N d hb hSeed) (n72246 N d hb hSeed) (n68845 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n72252 : subboxTail N d hb 7 ![12,14,14]≤(1214018439/50000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048532126109/1000000000000:ℝ)) (E:=(1214018439/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n72247 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n72601 : subboxTail N d hb 12 ![14,14,14]≤(593784393/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(3681813581/125000000000:ℝ)) (B:=(593784393/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69203 N d hb hSeed) (by norm_num)

private theorem n72602 : subboxRatio N d hb 7 ![14,14,14]≤(1058857252003/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048532126109/1000000000000:ℝ)) (P:=(1058857252003/1000000000000:ℝ)) (Y:=(593784393/250000000000:ℝ)) (E:=(3681813581/125000000000:ℝ)) (C:=(45658833091/125000000000:ℝ)) (L:=(867568079/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n72247 N d hb hSeed) (n72601 N d hb hSeed) (n69203 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n72610 : subboxTail N d hb 7 ![14,14,14]≤(3681769591/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1058857252003/1000000000000:ℝ)) (E:=(3681769591/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n72602 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n72611 : subboxTail N d hb 8 ![14,14,14]≤(17801362727/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(3681769591/125000000000:ℝ)) (B:=(17801362727/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72610 N d hb hSeed) (by norm_num)

private theorem n72612 : subboxRatio N d hb 8 ![14,14,14]≤(1035919613969/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(17801362727/1000000000000:ℝ)) (P:=(1035919613969/1000000000000:ℝ)) (n72611 N d hb hSeed) (by norm_num)

private theorem n72620 : subboxTail N d hb 9 ![14,14,14]≤(268967567/25000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=9) (Y:=(3681769591/125000000000:ℝ)) (B:=(268967567/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72610 N d hb hSeed) (by norm_num)

private theorem n72861 : subboxTail N d hb 14 ![14,14,16]≤(1163157223/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(21048538949/1000000000000:ℝ)) (B:=(1163157223/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69457 N d hb hSeed) (by norm_num)

private theorem n72862 : subboxRatio N d hb 8 ![14,14,16]≤(521038855533/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1035919613969/1000000000000:ℝ)) (P:=(521038855533/500000000000:ℝ)) (Y:=(1163157223/1000000000000:ℝ)) (E:=(21048538949/1000000000000:ℝ)) (C:=(190447595217/500000000000:ℝ)) (L:=(443040991/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n72612 N d hb hSeed) (n72861 N d hb hSeed) (n69457 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n72864 : subboxTail N d hb 8 ![14,14,16]≤(657755509/31250000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(521038855533/500000000000:ℝ)) (E:=(657755509/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n72862 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n72984 : subboxTail N d hb 14 ![14,16,16]≤(771355337/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(989385203/40000000000:ℝ)) (B:=(771355337/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69583 N d hb hSeed) (by norm_num)

private theorem n72985 : subboxRatio N d hb 8 ![14,16,16]≤(524718965997/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(521038855533/500000000000:ℝ)) (P:=(524718965997/500000000000:ℝ)) (Y:=(771355337/500000000000:ℝ)) (E:=(989385203/40000000000:ℝ)) (C:=(99143983321/250000000000:ℝ)) (L:=(24472077/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n72862 N d hb hSeed) (n72984 N d hb hSeed) (n69583 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n72990 : subboxTail N d hb 8 ![14,16,16]≤(12367044223/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(524718965997/500000000000:ℝ)) (E:=(12367044223/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n72985 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n73112 : subboxTail N d hb 14 ![16,16,16]≤(514645717/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(14583649119/500000000000:ℝ)) (B:=(514645717/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69714 N d hb hSeed) (by norm_num)

private theorem n73113 : subboxRatio N d hb 8 ![16,16,16]≤(132285420491/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(524718965997/500000000000:ℝ)) (P:=(132285420491/125000000000:ℝ)) (Y:=(514645717/250000000000:ℝ)) (E:=(14583649119/500000000000:ℝ)) (C:=(206630323171/500000000000:ℝ)) (L:=(425365643/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n72985 N d hb hSeed) (n73112 N d hb hSeed) (n69714 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n73121 : subboxTail N d hb 8 ![16,16,16]≤(29166472301/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(132285420491/125000000000:ℝ)) (E:=(29166472301/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n73113 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n73254 : subboxTail N d hb 8 ![8,8,10]≤(1458523439/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(1055178419/62500000000:ℝ)) (B:=(1458523439/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69850 N d hb hSeed) (by norm_num)

private theorem n73255 : subboxRatio N d hb 5 ![8,8,10]≤(8270048703/8000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1025653136983/1000000000000:ℝ)) (P:=(8270048703/8000000000:ℝ)) (Y:=(1458523439/1000000000000:ℝ)) (E:=(1055178419/62500000000:ℝ)) (C:=(195424204717/1000000000000:ℝ)) (L:=(285030783/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n46954 N d hb hSeed) (n73254 N d hb hSeed) (n69850 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n73370 : subboxTail N d hb 8 ![8,10,10]≤(114909439/50000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(11215950057/500000000000:ℝ)) (B:=(114909439/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n69984 N d hb hSeed) (by norm_num)

private theorem n73371 : subboxRatio N d hb 5 ![8,10,10]≤(522420618189/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(8270048703/8000000000:ℝ)) (P:=(522420618189/500000000000:ℝ)) (Y:=(114909439/50000000000:ℝ)) (E:=(328011671/31250000000:ℝ)) (C:=(109475371953/500000000000:ℝ)) (L:=(503190143/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n73255 N d hb hSeed) (n73370 N d hb hSeed) (n69985 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n73374 : subboxTail N d hb 5 ![8,10,10]≤(22431900023/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(522420618189/500000000000:ℝ)) (E:=(22431900023/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n73371 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n73567 : subboxTail N d hb 8 ![10,10,10]≤(3691419781/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(942640117/31250000000:ℝ)) (B:=(3691419781/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n70200 N d hb hSeed) (by norm_num)

private theorem n73568 : subboxRatio N d hb 5 ![10,10,10]≤(1060274121993/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(522420618189/500000000000:ℝ)) (P:=(1060274121993/1000000000000:ℝ)) (Y:=(3691419781/1000000000000:ℝ)) (E:=(942640117/31250000000:ℝ)) (C:=(246489463083/1000000000000:ℝ)) (L:=(909896079/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n73371 N d hb hSeed) (n73567 N d hb hSeed) (n70200 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n73572 : subboxTail N d hb 5 ![10,10,10]≤(30164482589/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1060274121993/1000000000000:ℝ)) (E:=(30164482589/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n73568 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n73573 : subboxTail N d hb 6 ![10,10,10]≤(14975973273/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30164482589/1000000000000:ℝ)) (B:=(14975973273/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n73572 N d hb hSeed) (by norm_num)

private theorem n73574 : subboxRatio N d hb 6 ![10,10,10]≤(515088113161/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14975973273/1000000000000:ℝ)) (P:=(515088113161/500000000000:ℝ)) (n73573 N d hb hSeed) (by norm_num)

private theorem n73865 : subboxTail N d hb 10 ![10,10,12]≤(1330443607/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(9405196789/500000000000:ℝ)) (B:=(1330443607/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n70527 N d hb hSeed) (by norm_num)

private theorem n73866 : subboxRatio N d hb 6 ![10,10,12]≤(129700934651/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515088113161/500000000000:ℝ)) (P:=(129700934651/125000000000:ℝ)) (Y:=(1330443607/1000000000000:ℝ)) (E:=(9405196789/500000000000:ℝ)) (C:=(265949571069/1000000000000:ℝ)) (L:=(176915453/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n73574 N d hb hSeed) (n73865 N d hb hSeed) (n70527 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n73868 : subboxTail N d hb 6 ![10,10,12]≤(18810391947/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(129700934651/125000000000:ℝ)) (E:=(18810391947/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n73866 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n74205 : subboxTail N d hb 10 ![10,12,12]≤(1939976331/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(5896819949/250000000000:ℝ)) (B:=(1939976331/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n70889 N d hb hSeed) (by norm_num)

private theorem n74206 : subboxRatio N d hb 6 ![10,12,12]≤(1047148319897/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(129700934651/125000000000:ℝ)) (P:=(1047148319897/1000000000000:ℝ)) (Y:=(1939976331/1000000000000:ℝ)) (E:=(5896819949/250000000000:ℝ)) (C:=(57357376929/200000000000:ℝ)) (L:=(69544971/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n73866 N d hb hSeed) (n74205 N d hb hSeed) (n70889 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n74210 : subboxTail N d hb 6 ![10,12,12]≤(23587275659/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1047148319897/1000000000000:ℝ)) (E:=(23587275659/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n74206 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n74661 : subboxTail N d hb 10 ![12,12,12]≤(1431621033/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(29793041361/1000000000000:ℝ)) (B:=(1431621033/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n71372 N d hb hSeed) (by norm_num)

private theorem n74662 : subboxRatio N d hb 6 ![12,12,12]≤(529766608453/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1047148319897/1000000000000:ℝ)) (P:=(529766608453/500000000000:ℝ)) (Y:=(1431621033/500000000000:ℝ)) (E:=(29793041361/1000000000000:ℝ)) (C:=(38750885069/125000000000:ℝ)) (L:=(887625313/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n74206 N d hb hSeed) (n74661 N d hb hSeed) (n71372 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n74668 : subboxTail N d hb 6 ![12,12,12]≤(29793030029/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(529766608453/500000000000:ℝ)) (E:=(29793030029/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n74662 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n74669 : subboxTail N d hb 7 ![12,12,12]≤(518382671/31250000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(29793030029/1000000000000:ℝ)) (B:=(518382671/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n74668 N d hb hSeed) (by norm_num)

private theorem n74670 : subboxRatio N d hb 7 ![12,12,12]≤(32295364401/31250000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(518382671/31250000000:ℝ)) (P:=(32295364401/31250000000:ℝ)) (n74669 N d hb hSeed) (by norm_num)

private theorem n74675 : subboxTail N d hb 8 ![12,12,12]≤(9236049089/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(29793030029/1000000000000:ℝ)) (B:=(9236049089/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n74668 N d hb hSeed) (by norm_num)

private theorem n74676 : subboxRatio N d hb 8 ![12,12,12]≤(1018557402781/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9236049089/1000000000000:ℝ)) (P:=(1018557402781/1000000000000:ℝ)) (n74675 N d hb hSeed) (by norm_num)

private theorem n75073 : subboxTail N d hb 12 ![12,12,14]≤(1232667559/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11496455893/1000000000000:ℝ)) (B:=(1232667559/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n71810 N d hb hSeed) (by norm_num)

private theorem n75074 : subboxRatio N d hb 7 ![12,12,14]≤(1040209417533/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(32295364401/31250000000:ℝ)) (P:=(1040209417533/1000000000000:ℝ)) (Y:=(1232667559/1000000000000:ℝ)) (E:=(11496455893/1000000000000:ℝ)) (C:=(327446983903/1000000000000:ℝ)) (L:=(201816637/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n74670 N d hb hSeed) (n75073 N d hb hSeed) (n71810 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n75080 : subboxTail N d hb 12 ![12,12,16]≤(1547282349/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13377646449/1000000000000:ℝ)) (B:=(1547282349/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72143 N d hb hSeed) (by norm_num)

private theorem n75081 : subboxRatio N d hb 8 ![12,12,14]≤(1022989841937/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018557402781/1000000000000:ℝ)) (P:=(1022989841937/1000000000000:ℝ)) (Y:=(1547282349/1000000000000:ℝ)) (E:=(13377646449/1000000000000:ℝ)) (C:=(170045417573/500000000000:ℝ)) (L:=(263108273/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n74676 N d hb hSeed) (n75080 N d hb hSeed) (n72143 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n75083 : subboxTail N d hb 8 ![12,12,14]≤(11496440231/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1022989841937/1000000000000:ℝ)) (E:=(11496440231/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n75081 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n75394 : subboxRatio N d hb 8 ![12,12,16]≤(1026750461773/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018557402781/1000000000000:ℝ)) (P:=(1026750461773/1000000000000:ℝ)) (Y:=(1547282349/1000000000000:ℝ)) (E:=(13377646449/1000000000000:ℝ)) (C:=(115661776151/1000000000000:ℝ)) (L:=(11185089/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n74676 N d hb hSeed) (n75080 N d hb hSeed) (n72143 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n75397 : subboxTail N d hb 8 ![12,12,16]≤(1337762453/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1026750461773/1000000000000:ℝ)) (E:=(1337762453/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n75394 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n75498 : subboxTail N d hb 12 ![12,14,14]≤(1705556819/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(1214018439/50000000000:ℝ)) (B:=(1705556819/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72252 N d hb hSeed) (by norm_num)

private theorem n75499 : subboxRatio N d hb 7 ![12,14,14]≤(262133017459/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1040209417533/1000000000000:ℝ)) (P:=(262133017459/250000000000:ℝ)) (Y:=(1705556819/1000000000000:ℝ)) (E:=(1214018439/50000000000:ℝ)) (C:=(345656211283/1000000000000:ℝ)) (L:=(147384077/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n75074 N d hb hSeed) (n75498 N d hb hSeed) (n72252 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n75504 : subboxTail N d hb 7 ![12,14,14]≤(12140170297/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(262133017459/250000000000:ℝ)) (E:=(12140170297/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n75499 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n75848 : subboxTail N d hb 12 ![14,14,14]≤(95003557/40000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(3681769591/125000000000:ℝ)) (B:=(95003557/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72610 N d hb hSeed) (by norm_num)

private theorem n75849 : subboxRatio N d hb 7 ![14,14,14]≤(1058857147683/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(262133017459/250000000000:ℝ)) (P:=(1058857147683/1000000000000:ℝ)) (Y:=(95003557/40000000000:ℝ)) (E:=(268967567/25000000000:ℝ)) (C:=(365269417871/1000000000000:ℝ)) (L:=(867547349/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n75499 N d hb hSeed) (n75848 N d hb hSeed) (n72620 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n75857 : subboxTail N d hb 7 ![14,14,14]≤(29454104433/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1058857147683/1000000000000:ℝ)) (E:=(29454104433/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n75849 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n75858 : subboxTail N d hb 8 ![14,14,14]≤(8900663303/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(29454104433/1000000000000:ℝ)) (B:=(8900663303/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n75857 N d hb hSeed) (by norm_num)

private theorem n75859 : subboxRatio N d hb 8 ![14,14,14]≤(1035919540441/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(8900663303/500000000000:ℝ)) (P:=(1035919540441/1000000000000:ℝ)) (n75858 N d hb hSeed) (by norm_num)

private theorem n76108 : subboxTail N d hb 14 ![14,14,16]≤(145390269/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(657755509/31250000000:ℝ)) (B:=(145390269/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72864 N d hb hSeed) (by norm_num)

private theorem n76109 : subboxRatio N d hb 8 ![14,14,16]≤(1042077600717/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1035919540441/1000000000000:ℝ)) (P:=(1042077600717/1000000000000:ℝ)) (Y:=(145390269/125000000000:ℝ)) (E:=(657755509/31250000000:ℝ)) (C:=(380893549781/1000000000000:ℝ)) (L:=(17721029/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n75859 N d hb hSeed) (n76108 N d hb hSeed) (n72864 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n76111 : subboxTail N d hb 8 ![14,14,16]≤(263101513/12500000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1042077600717/1000000000000:ℝ)) (E:=(263101513/12500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n76109 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n76231 : subboxTail N d hb 14 ![14,16,16]≤(385662889/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12367044223/500000000000:ℝ)) (B:=(385662889/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n72990 N d hb hSeed) (by norm_num)

private theorem n76232 : subboxRatio N d hb 8 ![14,16,16]≤(1049437762297/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1042077600717/1000000000000:ℝ)) (P:=(1049437762297/1000000000000:ℝ)) (Y:=(385662889/250000000000:ℝ)) (E:=(12367044223/500000000000:ℝ)) (C:=(198286881101/500000000000:ℝ)) (L:=(611775131/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n76109 N d hb hSeed) (n76231 N d hb hSeed) (n72990 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n76237 : subboxTail N d hb 8 ![14,16,16]≤(12367001721/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1049437762297/1000000000000:ℝ)) (E:=(12367001721/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n76232 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n76359 : subboxTail N d hb 14 ![16,16,16]≤(257310107/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(29166472301/1000000000000:ℝ)) (B:=(257310107/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n73121 N d hb hSeed) (by norm_num)

private theorem n76360 : subboxRatio N d hb 8 ![16,16,16]≤(264570774043/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1049437762297/1000000000000:ℝ)) (P:=(264570774043/250000000000:ℝ)) (Y:=(257310107/125000000000:ℝ)) (E:=(29166472301/1000000000000:ℝ)) (C:=(103314430183/250000000000:ℝ)) (L:=(425341553/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n76232 N d hb hSeed) (n76359 N d hb hSeed) (n73121 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n76368 : subboxTail N d hb 8 ![16,16,16]≤(29166338081/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(264570774043/250000000000:ℝ)) (E:=(29166338081/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n76360 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n76606 : subboxTail N d hb 8 ![8,10,10]≤(459637753/200000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(22431900023/1000000000000:ℝ)) (B:=(459637753/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n73374 N d hb hSeed) (by norm_num)

private theorem n76607 : subboxRatio N d hb 5 ![8,10,10]≤(261210309091/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(8270048703/8000000000:ℝ)) (P:=(261210309091/250000000000:ℝ)) (Y:=(459637753/200000000000:ℝ)) (E:=(22431900023/1000000000000:ℝ)) (C:=(218950743537/1000000000000:ℝ)) (L:=(251595069/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n73255 N d hb hSeed) (n76606 N d hb hSeed) (n73374 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n76610 : subboxTail N d hb 5 ![8,10,10]≤(1401993751/62500000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(261210309091/250000000000:ℝ)) (E:=(1401993751/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n76607 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n76773 : subboxTail N d hb 8 ![10,10,10]≤(738283911/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30164482589/1000000000000:ℝ)) (B:=(738283911/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n73572 N d hb hSeed) (by norm_num)

private theorem n76774 : subboxRatio N d hb 5 ![10,10,10]≤(4241096487/4000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(261210309091/250000000000:ℝ)) (P:=(4241096487/4000000000:ℝ)) (Y:=(738283911/200000000000:ℝ)) (E:=(30164482589/1000000000000:ℝ)) (C:=(123244729657/500000000000:ℝ)) (L:=(90989601/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n76607 N d hb hSeed) (n76773 N d hb hSeed) (n73572 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n76778 : subboxTail N d hb 5 ![10,10,10]≤(30164482467/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(4241096487/4000000000:ℝ)) (E:=(30164482467/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n76774 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n76779 : subboxTail N d hb 6 ![10,10,10]≤(14975973201/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30164482467/1000000000000:ℝ)) (B:=(14975973201/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n76778 N d hb hSeed) (by norm_num)

private theorem n76780 : subboxRatio N d hb 6 ![10,10,10]≤(8048251767/7812500000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14975973201/1000000000000:ℝ)) (P:=(8048251767/7812500000:ℝ)) (n76779 N d hb hSeed) (by norm_num)

private theorem n77035 : subboxTail N d hb 10 ![10,10,12]≤(266088683/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(18810391947/1000000000000:ℝ)) (B:=(266088683/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n73868 N d hb hSeed) (by norm_num)

private theorem n77036 : subboxRatio N d hb 6 ![10,10,12]≤(129700934607/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(8048251767/7812500000:ℝ)) (P:=(129700934607/125000000000:ℝ)) (Y:=(266088683/200000000000:ℝ)) (E:=(18810391947/1000000000000:ℝ)) (C:=(265949563409/1000000000000:ℝ)) (L:=(70766169/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n76780 N d hb hSeed) (n77035 N d hb hSeed) (n73868 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n77038 : subboxTail N d hb 6 ![10,10,12]≤(18810391771/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(129700934607/125000000000:ℝ)) (E:=(18810391771/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n77036 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n77343 : subboxTail N d hb 10 ![10,12,12]≤(484993941/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(23587275659/1000000000000:ℝ)) (B:=(484993941/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n74210 N d hb hSeed) (by norm_num)

private theorem n77344 : subboxRatio N d hb 6 ![10,12,12]≤(261787079741/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(129700934607/125000000000:ℝ)) (P:=(261787079741/250000000000:ℝ)) (Y:=(484993941/250000000000:ℝ)) (E:=(23587275659/1000000000000:ℝ)) (C:=(57357373577/200000000000:ℝ)) (L:=(556359573/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n77036 N d hb hSeed) (n77343 N d hb hSeed) (n74210 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n77348 : subboxTail N d hb 6 ![10,12,12]≤(23587275191/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(261787079741/250000000000:ℝ)) (E:=(23587275191/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n77344 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n77760 : subboxTail N d hb 10 ![12,12,12]≤(2863240251/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(29793030029/1000000000000:ℝ)) (B:=(2863240251/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n74668 N d hb hSeed) (by norm_num)

private theorem n77761 : subboxRatio N d hb 6 ![12,12,12]≤(1059533214187/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(261787079741/250000000000:ℝ)) (P:=(1059533214187/1000000000000:ℝ)) (Y:=(2863240251/1000000000000:ℝ)) (E:=(29793030029/1000000000000:ℝ)) (C:=(77501760313/250000000000:ℝ)) (L:=(443812319/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n77344 N d hb hSeed) (n77760 N d hb hSeed) (n74668 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n77767 : subboxTail N d hb 6 ![12,12,12]≤(5958605733/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1059533214187/1000000000000:ℝ)) (E:=(5958605733/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n77761 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n77768 : subboxTail N d hb 7 ![12,12,12]≤(8294122293/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(5958605733/200000000000:ℝ)) (B:=(8294122293/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n77767 N d hb hSeed) (by norm_num)

private theorem n77769 : subboxRatio N d hb 7 ![12,12,12]≤(1033451659031/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(8294122293/500000000000:ℝ)) (P:=(1033451659031/1000000000000:ℝ)) (n77768 N d hb hSeed) (by norm_num)

private theorem n77774 : subboxTail N d hb 8 ![12,12,12]≤(369441941/40000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(5958605733/200000000000:ℝ)) (B:=(369441941/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n77767 N d hb hSeed) (by norm_num)

private theorem n77775 : subboxRatio N d hb 8 ![12,12,12]≤(1018557401643/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(369441941/40000000000:ℝ)) (P:=(1018557401643/1000000000000:ℝ)) (n77774 N d hb hSeed) (by norm_num)

private theorem n78143 : subboxTail N d hb 12 ![12,12,14]≤(15408313/12500000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11496440231/1000000000000:ℝ)) (B:=(15408313/12500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n75083 N d hb hSeed) (by norm_num)

private theorem n78144 : subboxRatio N d hb 7 ![12,12,14]≤(208041882673/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1033451659031/1000000000000:ℝ)) (P:=(208041882673/200000000000:ℝ)) (Y:=(15408313/12500000000:ℝ)) (E:=(11496440231/1000000000000:ℝ)) (C:=(163723436187/500000000000:ℝ)) (L:=(50454039/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n77769 N d hb hSeed) (n78143 N d hb hSeed) (n75083 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n78150 : subboxTail N d hb 12 ![12,12,16]≤(773639273/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1337762453/100000000000:ℝ)) (B:=(773639273/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n75397 N d hb hSeed) (by norm_num)

private theorem n78151 : subboxRatio N d hb 8 ![12,12,14]≤(204597967523/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018557401643/1000000000000:ℝ)) (P:=(204597967523/200000000000:ℝ)) (Y:=(773639273/500000000000:ℝ)) (E:=(1337762453/100000000000:ℝ)) (C:=(170045347907/500000000000:ℝ)) (L:=(526215037/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n77775 N d hb hSeed) (n78150 N d hb hSeed) (n75397 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n78153 : subboxTail N d hb 8 ![12,12,14]≤(11496438069/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(204597967523/200000000000:ℝ)) (E:=(11496438069/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n78151 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n78451 : subboxRatio N d hb 8 ![12,12,16]≤(1026750455647/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018557401643/1000000000000:ℝ)) (P:=(1026750455647/1000000000000:ℝ)) (Y:=(773639273/500000000000:ℝ)) (E:=(1337762453/100000000000:ℝ)) (C:=(5783084069/50000000000:ℝ)) (L:=(89480419/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n77775 N d hb hSeed) (n78150 N d hb hSeed) (n75397 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n78454 : subboxTail N d hb 8 ![12,12,16]≤(2675524293/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1026750455647/1000000000000:ℝ)) (E:=(2675524293/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n78451 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n78548 : subboxTail N d hb 12 ![12,14,14]≤(68222137/40000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12140170297/500000000000:ℝ)) (B:=(68222137/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n75504 N d hb hSeed) (by norm_num)

private theorem n78549 : subboxRatio N d hb 7 ![12,14,14]≤(41941282489/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(208041882673/200000000000:ℝ)) (P:=(41941282489/40000000000:ℝ)) (Y:=(68222137/40000000000:ℝ)) (E:=(12140170297/500000000000:ℝ)) (C:=(43207012081/125000000000:ℝ)) (L:=(589534939/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n78144 N d hb hSeed) (n78548 N d hb hSeed) (n75504 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n78554 : subboxTail N d hb 7 ![12,14,14]≤(12140168391/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(41941282489/40000000000:ℝ)) (E:=(12140168391/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n78549 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n78883 : subboxTail N d hb 12 ![14,14,14]≤(74221303/31250000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(29454104433/1000000000000:ℝ)) (B:=(74221303/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n75857 N d hb hSeed) (by norm_num)

private theorem n78884 : subboxRatio N d hb 7 ![14,14,14]≤(529428566533/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(41941282489/40000000000:ℝ)) (P:=(529428566533/500000000000:ℝ)) (Y:=(74221303/31250000000:ℝ)) (E:=(29454104433/1000000000000:ℝ)) (C:=(7305384651/20000000000:ℝ)) (L:=(216886067/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n78549 N d hb hSeed) (n78883 N d hb hSeed) (n75857 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n78892 : subboxTail N d hb 7 ![14,14,14]≤(5890819421/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(529428566533/500000000000:ℝ)) (E:=(5890819421/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n78884 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n78893 : subboxTail N d hb 8 ![14,14,14]≤(2225165193/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(5890819421/200000000000:ℝ)) (B:=(2225165193/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n78892 N d hb hSeed) (by norm_num)

private theorem n78894 : subboxRatio N d hb 8 ![14,14,14]≤(1035919530137/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(2225165193/125000000000:ℝ)) (P:=(1035919530137/1000000000000:ℝ)) (n78893 N d hb hSeed) (by norm_num)

private theorem n79135 : subboxTail N d hb 14 ![14,14,16]≤(1163116809/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(263101513/12500000000:ℝ)) (B:=(1163116809/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n76111 N d hb hSeed) (by norm_num)

private theorem n79136 : subboxRatio N d hb 8 ![14,14,16]≤(521038792469/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1035919530137/1000000000000:ℝ)) (P:=(521038792469/500000000000:ℝ)) (Y:=(1163116809/1000000000000:ℝ)) (E:=(263101513/12500000000:ℝ)) (C:=(11902915619/31250000000:ℝ)) (L:=(443023399/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n78894 N d hb hSeed) (n79135 N d hb hSeed) (n76111 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n79138 : subboxTail N d hb 8 ![14,14,16]≤(1052405657/50000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(521038792469/500000000000:ℝ)) (E:=(1052405657/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n79136 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n79254 : subboxTail N d hb 14 ![14,16,16]≤(771321139/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12367001721/500000000000:ℝ)) (B:=(771321139/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n76237 N d hb hSeed) (by norm_num)

private theorem n79255 : subboxRatio N d hb 8 ![14,16,16]≤(262359434359/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(521038792469/500000000000:ℝ)) (P:=(262359434359/250000000000:ℝ)) (Y:=(771321139/500000000000:ℝ)) (E:=(12367001721/500000000000:ℝ)) (C:=(396573421463/1000000000000:ℝ)) (L:=(305885463/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n79136 N d hb hSeed) (n79254 N d hb hSeed) (n76237 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n79260 : subboxTail N d hb 8 ![14,16,16]≤(6183497747/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(262359434359/250000000000:ℝ)) (E:=(6183497747/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n79255 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n79382 : subboxTail N d hb 14 ![16,16,16]≤(2058464279/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(29166338081/1000000000000:ℝ)) (B:=(2058464279/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n76368 N d hb hSeed) (by norm_num)

private theorem n79383 : subboxRatio N d hb 8 ![16,16,16]≤(1058283055791/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(262359434359/250000000000:ℝ)) (P:=(1058283055791/1000000000000:ℝ)) (Y:=(2058464279/1000000000000:ℝ)) (E:=(29166338081/1000000000000:ℝ)) (C:=(206628622661/500000000000:ℝ)) (L:=(850675277/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n79255 N d hb hSeed) (n79382 N d hb hSeed) (n76368 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n79391 : subboxTail N d hb 8 ![16,16,16]≤(29166317839/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1058283055791/1000000000000:ℝ)) (E:=(29166317839/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n79383 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n79625 : subboxTail N d hb 8 ![8,10,10]≤(574547191/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(1401993751/62500000000:ℝ)) (B:=(574547191/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n76610 N d hb hSeed) (by norm_num)

private theorem n79626 : subboxRatio N d hb 5 ![8,10,10]≤(1044841236363/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(8270048703/8000000000:ℝ)) (P:=(1044841236363/1000000000000:ℝ)) (Y:=(574547191/250000000000:ℝ)) (E:=(1401993751/62500000000:ℝ)) (C:=(218950743519/1000000000000:ℝ)) (L:=(251595069/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n73255 N d hb hSeed) (n79625 N d hb hSeed) (n76610 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n79777 : subboxTail N d hb 8 ![10,10,10]≤(3691419531/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30164482467/1000000000000:ℝ)) (B:=(3691419531/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n76778 N d hb hSeed) (by norm_num)

private theorem n79778 : subboxRatio N d hb 5 ![10,10,10]≤(530137060863/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1044841236363/1000000000000:ℝ)) (P:=(530137060863/500000000000:ℝ)) (Y:=(3691419531/1000000000000:ℝ)) (E:=(30164482467/1000000000000:ℝ)) (C:=(246489458911/1000000000000:ℝ)) (L:=(454948001/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n79626 N d hb hSeed) (n79777 N d hb hSeed) (n76778 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n79782 : subboxTail N d hb 5 ![10,10,10]≤(6032896491/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(530137060863/500000000000:ℝ)) (E:=(6032896491/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n79778 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n79783 : subboxTail N d hb 6 ![10,10,10]≤(14975973193/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(6032896491/200000000000:ℝ)) (B:=(14975973193/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n79782 N d hb hSeed) (by norm_num)

private theorem n79784 : subboxRatio N d hb 6 ![10,10,10]≤(12877202827/12500000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14975973193/1000000000000:ℝ)) (P:=(12877202827/12500000000:ℝ)) (n79783 N d hb hSeed) (by norm_num)

private theorem n80016 : subboxTail N d hb 10 ![10,10,12]≤(665221697/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(18810391771/1000000000000:ℝ)) (B:=(665221697/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n77038 N d hb hSeed) (by norm_num)

private theorem n80017 : subboxRatio N d hb 6 ![10,10,12]≤(518803738409/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(12877202827/12500000000:ℝ)) (P:=(518803738409/500000000000:ℝ)) (Y:=(665221697/500000000000:ℝ)) (E:=(18810391771/1000000000000:ℝ)) (C:=(132974781277/500000000000:ℝ)) (L:=(176915419/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n79784 N d hb hSeed) (n80016 N d hb hSeed) (n77038 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n80019 : subboxTail N d hb 6 ![10,10,12]≤(2351298969/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(518803738409/500000000000:ℝ)) (E:=(2351298969/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n80017 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n80296 : subboxTail N d hb 10 ![10,12,12]≤(19399757/10000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(23587275191/1000000000000:ℝ)) (B:=(19399757/10000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n77348 N d hb hSeed) (by norm_num)

private theorem n80297 : subboxRatio N d hb 6 ![10,12,12]≤(1047148318861/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(518803738409/500000000000:ℝ)) (P:=(1047148318861/1000000000000:ℝ)) (Y:=(19399757/10000000000:ℝ)) (E:=(23587275191/1000000000000:ℝ)) (C:=(143393433/500000000:ℝ)) (L:=(556359551/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n80017 N d hb hSeed) (n80296 N d hb hSeed) (n77348 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n80301 : subboxTail N d hb 6 ![10,12,12]≤(1179363757/50000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1047148318861/1000000000000:ℝ)) (E:=(1179363757/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n80297 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n80675 : subboxTail N d hb 10 ![12,12,12]≤(89476251/31250000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(5958605733/200000000000:ℝ)) (B:=(89476251/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n77767 N d hb hSeed) (by norm_num)

private theorem n80676 : subboxRatio N d hb 6 ![12,12,12]≤(105953321387/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1047148318861/1000000000000:ℝ)) (P:=(105953321387/100000000000:ℝ)) (Y:=(89476251/31250000000:ℝ)) (E:=(5958605733/200000000000:ℝ)) (C:=(310007036493/1000000000000:ℝ)) (L:=(887624557/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n80297 N d hb hSeed) (n80675 N d hb hSeed) (n77767 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n80682 : subboxTail N d hb 6 ![12,12,12]≤(29793028507/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(105953321387/100000000000:ℝ)) (E:=(29793028507/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n80676 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n80683 : subboxTail N d hb 7 ![12,12,12]≤(4147061121/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(29793028507/1000000000000:ℝ)) (B:=(4147061121/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n80682 N d hb hSeed) (by norm_num)

private theorem n80684 : subboxRatio N d hb 7 ![12,12,12]≤(129181457353/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(4147061121/250000000000:ℝ)) (P:=(129181457353/125000000000:ℝ)) (n80683 N d hb hSeed) (by norm_num)

private theorem n80689 : subboxTail N d hb 8 ![12,12,12]≤(461802423/50000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(29793028507/1000000000000:ℝ)) (B:=(461802423/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n80682 N d hb hSeed) (by norm_num)

private theorem n80690 : subboxRatio N d hb 8 ![12,12,12]≤(127319675189/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(461802423/50000000000:ℝ)) (P:=(127319675189/125000000000:ℝ)) (n80689 N d hb hSeed) (by norm_num)

private theorem n81029 : subboxTail N d hb 12 ![12,12,14]≤(308166173/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11496438069/1000000000000:ℝ)) (B:=(308166173/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n78153 N d hb hSeed) (by norm_num)

private theorem n81030 : subboxRatio N d hb 7 ![12,12,14]≤(1040209412839/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(129181457353/125000000000:ℝ)) (P:=(1040209412839/1000000000000:ℝ)) (Y:=(308166173/250000000000:ℝ)) (E:=(11496438069/1000000000000:ℝ)) (C:=(327446856941/1000000000000:ℝ)) (L:=(403632179/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n80684 N d hb hSeed) (n81029 N d hb hSeed) (n78153 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n81036 : subboxTail N d hb 12 ![12,12,16]≤(773639007/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(2675524293/200000000000:ℝ)) (B:=(773639007/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n78454 N d hb hSeed) (by norm_num)

private theorem n81037 : subboxRatio N d hb 8 ![12,12,14]≤(1022989837043/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127319675189/125000000000:ℝ)) (P:=(1022989837043/1000000000000:ℝ)) (Y:=(773639007/500000000000:ℝ)) (E:=(2675524293/200000000000:ℝ)) (C:=(85022669077/250000000000:ℝ)) (L:=(263107413/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n80690 N d hb hSeed) (n81036 N d hb hSeed) (n78454 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n81039 : subboxTail N d hb 8 ![12,12,14]≤(11496437783/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1022989837043/1000000000000:ℝ)) (E:=(11496437783/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n81037 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n81314 : subboxRatio N d hb 8 ![12,12,16]≤(256687613707/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127319675189/125000000000:ℝ)) (P:=(256687613707/250000000000:ℝ)) (Y:=(773639007/500000000000:ℝ)) (E:=(2675524293/200000000000:ℝ)) (C:=(7228854257/62500000000:ℝ)) (L:=(44740189/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n80690 N d hb hSeed) (n81036 N d hb hSeed) (n78454 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n81317 : subboxTail N d hb 8 ![12,12,16]≤(2675524211/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(256687613707/250000000000:ℝ)) (E:=(2675524211/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n81314 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n81401 : subboxTail N d hb 12 ![12,14,14]≤(852776483/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12140168391/500000000000:ℝ)) (B:=(852776483/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n78554 N d hb hSeed) (by norm_num)

private theorem n81402 : subboxRatio N d hb 7 ![12,14,14]≤(1048532061239/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1040209412839/1000000000000:ℝ)) (P:=(1048532061239/1000000000000:ℝ)) (Y:=(852776483/500000000000:ℝ)) (E:=(12140168391/500000000000:ℝ)) (C:=(69131216229/200000000000:ℝ)) (L:=(294767377/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n81030 N d hb hSeed) (n81401 N d hb hSeed) (n78554 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n81407 : subboxTail N d hb 7 ![12,14,14]≤(758760509/31250000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048532061239/1000000000000:ℝ)) (E:=(758760509/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n81402 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n81712 : subboxTail N d hb 12 ![14,14,14]≤(2375080683/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(5890819421/200000000000:ℝ)) (B:=(2375080683/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n78892 N d hb hSeed) (by norm_num)

private theorem n81713 : subboxRatio N d hb 7 ![14,14,14]≤(1058857131113/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048532061239/1000000000000:ℝ)) (P:=(1058857131113/1000000000000:ℝ)) (Y:=(2375080683/1000000000000:ℝ)) (E:=(5890819421/200000000000:ℝ)) (C:=(45658650823/125000000000:ℝ)) (L:=(216885959/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n81402 N d hb hSeed) (n81712 N d hb hSeed) (n78892 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n81721 : subboxTail N d hb 7 ![14,14,14]≤(14727048063/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1058857131113/1000000000000:ℝ)) (E:=(14727048063/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n81713 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n81722 : subboxTail N d hb 8 ![14,14,14]≤(4450330217/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(14727048063/500000000000:ℝ)) (B:=(4450330217/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n81721 N d hb hSeed) (by norm_num)

private theorem n81723 : subboxRatio N d hb 8 ![14,14,14]≤(1035919528761/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(4450330217/250000000000:ℝ)) (P:=(1035919528761/1000000000000:ℝ)) (n81722 N d hb hSeed) (by norm_num)

private theorem n81953 : subboxTail N d hb 14 ![14,14,16]≤(232623209/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(1052405657/50000000000:ℝ)) (B:=(232623209/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n79138 N d hb hSeed) (by norm_num)

private theorem n81954 : subboxRatio N d hb 8 ![14,14,16]≤(521038791397/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1035919528761/1000000000000:ℝ)) (P:=(521038791397/500000000000:ℝ)) (Y:=(232623209/200000000000:ℝ)) (E:=(1052405657/50000000000:ℝ)) (C:=(5951457251/15625000000:ℝ)) (L:=(221511533/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n81723 N d hb hSeed) (n81953 N d hb hSeed) (n79138 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n81956 : subboxTail N d hb 8 ![14,14,16]≤(10524056033/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(521038791397/500000000000:ℝ)) (E:=(10524056033/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n81954 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n82066 : subboxTail N d hb 14 ![14,16,16]≤(1542640919/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6183497747/250000000000:ℝ)) (B:=(1542640919/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n79260 N d hb hSeed) (by norm_num)

private theorem n82067 : subboxRatio N d hb 8 ![14,16,16]≤(1049437733987/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(521038791397/500000000000:ℝ)) (P:=(1049437733987/1000000000000:ℝ)) (Y:=(1542640919/1000000000000:ℝ)) (E:=(6183497747/250000000000:ℝ)) (C:=(396573371569/1000000000000:ℝ)) (L:=(61177031/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n81954 N d hb hSeed) (n82066 N d hb hSeed) (n79260 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n82072 : subboxTail N d hb 8 ![14,16,16]≤(24733989261/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1049437733987/1000000000000:ℝ)) (E:=(24733989261/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n82067 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n82188 : subboxTail N d hb 14 ![16,16,16]≤(2058461779/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(29166317839/1000000000000:ℝ)) (B:=(2058461779/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n79391 N d hb hSeed) (by norm_num)

private theorem n82189 : subboxRatio N d hb 8 ![16,16,16]≤(1058283050047/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1049437733987/1000000000000:ℝ)) (P:=(1058283050047/1000000000000:ℝ)) (Y:=(2058461779/1000000000000:ℝ)) (E:=(29166317839/1000000000000:ℝ)) (C:=(3306057389/8000000000:ℝ)) (L:=(53167131/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n82067 N d hb hSeed) (n82188 N d hb hSeed) (n79391 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n82197 : subboxTail N d hb 8 ![16,16,16]≤(364578937/12500000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1058283050047/1000000000000:ℝ)) (E:=(364578937/12500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n82189 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n82574 : subboxTail N d hb 8 ![10,10,10]≤(461427441/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(6032896491/200000000000:ℝ)) (B:=(461427441/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n79782 N d hb hSeed) (by norm_num)

private theorem n82575 : subboxRatio N d hb 5 ![10,10,10]≤(1060274121723/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1044841236363/1000000000000:ℝ)) (P:=(1060274121723/1000000000000:ℝ)) (Y:=(461427441/125000000000:ℝ)) (E:=(6032896491/200000000000:ℝ)) (C:=(123244729421/500000000000:ℝ)) (L:=(909896001/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n79626 N d hb hSeed) (n82574 N d hb hSeed) (n79782 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n82579 : subboxTail N d hb 5 ![10,10,10]≤(30164482453/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1060274121723/1000000000000:ℝ)) (E:=(30164482453/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n82575 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n82580 : subboxTail N d hb 6 ![10,10,10]≤(1871996649/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30164482453/1000000000000:ℝ)) (B:=(1871996649/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n82579 N d hb hSeed) (by norm_num)

private theorem n82581 : subboxRatio N d hb 6 ![10,10,10]≤(515088113079/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(1871996649/125000000000:ℝ)) (P:=(515088113079/500000000000:ℝ)) (n82580 N d hb hSeed) (by norm_num)

private theorem n82794 : subboxTail N d hb 10 ![10,10,12]≤(10394089/7812500000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(2351298969/125000000000:ℝ)) (B:=(10394089/7812500000:ℝ)) (by decide) (by norm_num) (by norm_num) (n80019 N d hb hSeed) (by norm_num)

private theorem n82795 : subboxRatio N d hb 6 ![10,10,12]≤(1037607476813/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515088113079/500000000000:ℝ)) (P:=(1037607476813/1000000000000:ℝ)) (Y:=(10394089/7812500000:ℝ)) (E:=(2351298969/125000000000:ℝ)) (C:=(265949562489/1000000000000:ℝ)) (L:=(176915419/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n82581 N d hb hSeed) (n82794 N d hb hSeed) (n80019 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n83032 : subboxTail N d hb 10 ![10,12,12]≤(1939975693/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(1179363757/50000000000:ℝ)) (B:=(1939975693/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n80301 N d hb hSeed) (by norm_num)

private theorem n83033 : subboxRatio N d hb 6 ![10,12,12]≤(1047148318849/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1037607476813/1000000000000:ℝ)) (P:=(1047148318849/1000000000000:ℝ)) (Y:=(1939975693/1000000000000:ℝ)) (E:=(1179363757/50000000000:ℝ)) (C:=(286786865793/1000000000000:ℝ)) (L:=(139089887/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n82795 N d hb hSeed) (n83032 N d hb hSeed) (n80301 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n83037 : subboxTail N d hb 6 ![10,12,12]≤(11793637567/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1047148318849/1000000000000:ℝ)) (E:=(11793637567/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n83033 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n83368 : subboxTail N d hb 10 ![12,12,12]≤(2863240007/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(29793028507/1000000000000:ℝ)) (B:=(2863240007/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n80682 N d hb hSeed) (by norm_num)

private theorem n83369 : subboxRatio N d hb 6 ![12,12,12]≤(529766606917/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1047148318849/1000000000000:ℝ)) (P:=(529766606917/500000000000:ℝ)) (Y:=(2863240007/1000000000000:ℝ)) (E:=(29793028507/1000000000000:ℝ)) (C:=(310007035961/1000000000000:ℝ)) (L:=(887624547/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n83033 N d hb hSeed) (n83368 N d hb hSeed) (n80682 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n83375 : subboxTail N d hb 6 ![12,12,12]≤(3724128561/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(529766606917/500000000000:ℝ)) (E:=(3724128561/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n83369 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n83376 : subboxTail N d hb 7 ![12,12,12]≤(16588244471/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(3724128561/125000000000:ℝ)) (B:=(16588244471/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n83375 N d hb hSeed) (by norm_num)

private theorem n83377 : subboxRatio N d hb 7 ![12,12,12]≤(1033451658797/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(16588244471/1000000000000:ℝ)) (P:=(1033451658797/1000000000000:ℝ)) (n83376 N d hb hSeed) (by norm_num)

private theorem n83382 : subboxTail N d hb 8 ![12,12,12]≤(2309012113/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(3724128561/125000000000:ℝ)) (B:=(2309012113/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n83375 N d hb hSeed) (by norm_num)

private theorem n83383 : subboxRatio N d hb 8 ![12,12,12]≤(127319675187/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(2309012113/250000000000:ℝ)) (P:=(127319675187/125000000000:ℝ)) (n83382 N d hb hSeed) (by norm_num)

private theorem n83685 : subboxTail N d hb 12 ![12,12,14]≤(616332323/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11496437783/1000000000000:ℝ)) (B:=(616332323/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n81039 N d hb hSeed) (by norm_num)

private theorem n83686 : subboxRatio N d hb 7 ![12,12,14]≤(104020941277/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1033451658797/1000000000000:ℝ)) (P:=(104020941277/100000000000:ℝ)) (Y:=(616332323/500000000000:ℝ)) (E:=(11496437783/1000000000000:ℝ)) (C:=(65489370981/200000000000:ℝ)) (L:=(403632161/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n83377 N d hb hSeed) (n83685 N d hb hSeed) (n81039 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n83692 : subboxTail N d hb 12 ![12,12,16]≤(1547277943/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(2675524211/200000000000:ℝ)) (B:=(1547277943/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n81317 N d hb hSeed) (by norm_num)

private theorem n83693 : subboxRatio N d hb 8 ![12,12,14]≤(1022989836969/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127319675187/125000000000:ℝ)) (P:=(1022989836969/1000000000000:ℝ)) (Y:=(1547277943/1000000000000:ℝ)) (E:=(2675524211/200000000000:ℝ)) (C:=(85022668429/250000000000:ℝ)) (L:=(263107399/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n83383 N d hb hSeed) (n83692 N d hb hSeed) (n81317 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n83695 : subboxTail N d hb 8 ![12,12,14]≤(5748218873/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1022989836969/1000000000000:ℝ)) (E:=(5748218873/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n83693 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n83943 : subboxRatio N d hb 8 ![12,12,16]≤(3208595171/3125000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127319675187/125000000000:ℝ)) (P:=(3208595171/3125000000:ℝ)) (Y:=(1547277943/1000000000000:ℝ)) (E:=(2675524211/200000000000:ℝ)) (C:=(115661666349/1000000000000:ℝ)) (L:=(35792149/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n83383 N d hb hSeed) (n83692 N d hb hSeed) (n81317 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n83946 : subboxTail N d hb 8 ![12,12,16]≤(13377621001/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(3208595171/3125000000:ℝ)) (E:=(13377621001/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n83943 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n84024 : subboxTail N d hb 12 ![12,14,14]≤(1705552907/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(758760509/31250000000:ℝ)) (B:=(1705552907/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n81407 N d hb hSeed) (by norm_num)

private theorem n84025 : subboxRatio N d hb 7 ![12,14,14]≤(1048532061111/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(104020941277/100000000000:ℝ)) (P:=(1048532061111/1000000000000:ℝ)) (Y:=(1705552907/1000000000000:ℝ)) (E:=(758760509/31250000000:ℝ)) (C:=(43207009897/125000000000:ℝ)) (L:=(58953473/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n83686 N d hb hSeed) (n84024 N d hb hSeed) (n81407 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n84030 : subboxTail N d hb 7 ![12,14,14]≤(758760507/31250000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048532061111/1000000000000:ℝ)) (E:=(758760507/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n84025 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n84311 : subboxTail N d hb 12 ![14,14,14]≤(2375080547/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(14727048063/500000000000:ℝ)) (B:=(2375080547/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n81721 N d hb hSeed) (by norm_num)

private theorem n84312 : subboxRatio N d hb 7 ![14,14,14]≤(132357141357/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048532061111/1000000000000:ℝ)) (P:=(132357141357/125000000000:ℝ)) (Y:=(2375080547/1000000000000:ℝ)) (E:=(14727048063/500000000000:ℝ)) (C:=(182634601537/500000000000:ℝ)) (L:=(433771889/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n84025 N d hb hSeed) (n84311 N d hb hSeed) (n81721 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n84320 : subboxTail N d hb 7 ![14,14,14]≤(29454095997/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(132357141357/125000000000:ℝ)) (E:=(29454095997/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n84312 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n84321 : subboxTail N d hb 8 ![14,14,14]≤(17801320779/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(29454095997/1000000000000:ℝ)) (B:=(17801320779/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84320 N d hb hSeed) (by norm_num)

private theorem n84322 : subboxRatio N d hb 8 ![14,14,14]≤(51795976429/50000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(17801320779/1000000000000:ℝ)) (P:=(51795976429/50000000000:ℝ)) (n84321 N d hb hSeed) (by norm_num)

private theorem n84537 : subboxTail N d hb 14 ![14,14,16]≤(1163115941/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(10524056033/500000000000:ℝ)) (B:=(1163115941/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n81956 N d hb hSeed) (by norm_num)

private theorem n84538 : subboxRatio N d hb 8 ![14,14,16]≤(1042077582509/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(51795976429/50000000000:ℝ)) (P:=(1042077582509/1000000000000:ℝ)) (Y:=(1163115941/1000000000000:ℝ)) (E:=(10524056033/500000000000:ℝ)) (C:=(38089325919/100000000000:ℝ)) (L:=(443023021/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n84322 N d hb hSeed) (n84537 N d hb hSeed) (n81956 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n84540 : subboxTail N d hb 8 ![14,14,16]≤(5262027981/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1042077582509/1000000000000:ℝ)) (E:=(5262027981/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n84538 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n84544 : subboxTail N d hb 10 ![14,14,16]≤(8017083937/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=10) (Y:=(5262027981/250000000000:ℝ)) (B:=(8017083937/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84540 N d hb hSeed) (by norm_num)

private theorem n84642 : subboxTail N d hb 14 ![14,16,16]≤(1542640731/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(24733989261/1000000000000:ℝ)) (B:=(1542640731/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n82072 N d hb hSeed) (by norm_num)

private theorem n84643 : subboxRatio N d hb 8 ![14,16,16]≤(1049437733523/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1042077582509/1000000000000:ℝ)) (P:=(1049437733523/1000000000000:ℝ)) (Y:=(1542640731/1000000000000:ℝ)) (E:=(24733989261/1000000000000:ℝ)) (C:=(396573364689/1000000000000:ℝ)) (L:=(24470809/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n84538 N d hb hSeed) (n84642 N d hb hSeed) (n82072 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n84648 : subboxTail N d hb 8 ![14,16,16]≤(6183497257/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1049437733523/1000000000000:ℝ)) (E:=(6183497257/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n84643 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n84761 : subboxTail N d hb 14 ![16,16,16]≤(2058461423/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(364578937/12500000000:ℝ)) (B:=(2058461423/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n82197 N d hb hSeed) (by norm_num)

private theorem n84762 : subboxRatio N d hb 8 ![16,16,16]≤(52914152463/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1049437733523/1000000000000:ℝ)) (P:=(52914152463/50000000000:ℝ)) (Y:=(2058461423/1000000000000:ℝ)) (E:=(364578937/12500000000:ℝ)) (C:=(413257163399/1000000000000:ℝ)) (L:=(106334241/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n84643 N d hb hSeed) (n84761 N d hb hSeed) (n82197 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n84770 : subboxTail N d hb 8 ![16,16,16]≤(5833262913/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(52914152463/50000000000:ℝ)) (E:=(5833262913/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n84762 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n85543 : subboxTail N d hb 10 ![10,12,12]≤(484993923/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(11793637567/500000000000:ℝ)) (B:=(484993923/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n83037 N d hb hSeed) (by norm_num)

private theorem n85544 : subboxRatio N d hb 6 ![10,12,12]≤(8180846241/7812500000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1037607476813/1000000000000:ℝ)) (P:=(8180846241/7812500000:ℝ)) (Y:=(484993923/250000000000:ℝ)) (E:=(11793637567/500000000000:ℝ)) (C:=(57357373151/200000000000:ℝ)) (L:=(139089887/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n82795 N d hb hSeed) (n85543 N d hb hSeed) (n83037 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n85836 : subboxTail N d hb 10 ![12,12,12]≤(715810001/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(3724128561/125000000000:ℝ)) (B:=(715810001/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n83375 N d hb hSeed) (by norm_num)

private theorem n85837 : subboxRatio N d hb 6 ![12,12,12]≤(105953321383/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(8180846241/7812500000:ℝ)) (P:=(105953321383/100000000000:ℝ)) (Y:=(715810001/250000000000:ℝ)) (E:=(3724128561/125000000000:ℝ)) (C:=(155003517949/500000000000:ℝ)) (L:=(443812273/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n85544 N d hb hSeed) (n85836 N d hb hSeed) (n83375 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n85843 : subboxTail N d hb 6 ![12,12,12]≤(14896514243/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(105953321383/100000000000:ℝ)) (E:=(14896514243/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n85837 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n85844 : subboxTail N d hb 7 ![12,12,12]≤(1658824447/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(14896514243/500000000000:ℝ)) (B:=(1658824447/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n85843 N d hb hSeed) (by norm_num)

private theorem n85845 : subboxRatio N d hb 7 ![12,12,12]≤(206690331759/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(1658824447/100000000000:ℝ)) (P:=(206690331759/200000000000:ℝ)) (n85844 N d hb hSeed) (by norm_num)

private theorem n85850 : subboxTail N d hb 8 ![12,12,12]≤(9236048451/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(14896514243/500000000000:ℝ)) (B:=(9236048451/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n85843 N d hb hSeed) (by norm_num)

private theorem n85851 : subboxRatio N d hb 8 ![12,12,12]≤(1018557401493/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9236048451/1000000000000:ℝ)) (P:=(1018557401493/1000000000000:ℝ)) (n85850 N d hb hSeed) (by norm_num)

private theorem n86116 : subboxTail N d hb 12 ![12,12,14]≤(3852077/3125000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(5748218873/500000000000:ℝ)) (B:=(3852077/3125000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n83695 N d hb hSeed) (by norm_num)

private theorem n86117 : subboxRatio N d hb 7 ![12,12,14]≤(1040209412763/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(206690331759/200000000000:ℝ)) (P:=(1040209412763/1000000000000:ℝ)) (Y:=(3852077/3125000000:ℝ)) (E:=(5748218873/500000000000:ℝ)) (C:=(65489370927/200000000000:ℝ)) (L:=(403632159/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n85845 N d hb hSeed) (n86116 N d hb hSeed) (n83695 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n86123 : subboxTail N d hb 12 ![12,12,16]≤(773638967/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13377621001/1000000000000:ℝ)) (B:=(773638967/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n83946 N d hb hSeed) (by norm_num)

private theorem n86124 : subboxRatio N d hb 8 ![12,12,14]≤(511494918479/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1018557401493/1000000000000:ℝ)) (P:=(511494918479/500000000000:ℝ)) (Y:=(773638967/500000000000:ℝ)) (E:=(13377621001/1000000000000:ℝ)) (C:=(170045336707/500000000000:ℝ)) (L:=(263107397/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n85851 N d hb hSeed) (n86123 N d hb hSeed) (n83946 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n86126 : subboxTail N d hb 8 ![12,12,14]≤(11496437741/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(511494918479/500000000000:ℝ)) (E:=(11496437741/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n86124 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n86414 : subboxTail N d hb 12 ![12,14,14]≤(1705552899/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(758760507/31250000000:ℝ)) (B:=(1705552899/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84030 N d hb hSeed) (by norm_num)

private theorem n86415 : subboxRatio N d hb 7 ![12,14,14]≤(1048532061097/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1040209412763/1000000000000:ℝ)) (P:=(1048532061097/1000000000000:ℝ)) (Y:=(1705552899/1000000000000:ℝ)) (E:=(758760507/31250000000:ℝ)) (C:=(86414019723/250000000000:ℝ)) (L:=(589534727/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n86117 N d hb hSeed) (n86414 N d hb hSeed) (n84030 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n86420 : subboxTail N d hb 7 ![12,14,14]≤(24280336217/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1048532061097/1000000000000:ℝ)) (E:=(24280336217/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n86415 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n86436 : subboxTail N d hb 12 ![12,14,14]≤(852776449/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(24280336217/1000000000000:ℝ)) (B:=(852776449/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86420 N d hb hSeed) (by norm_num)

private theorem n86667 : subboxTail N d hb 12 ![14,14,14]≤(237508053/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(29454095997/1000000000000:ℝ)) (B:=(237508053/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84320 N d hb hSeed) (by norm_num)

private theorem n86668 : subboxRatio N d hb 7 ![14,14,14]≤(529428565413/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1048532061097/1000000000000:ℝ)) (P:=(529428565413/500000000000:ℝ)) (Y:=(237508053/100000000000:ℝ)) (E:=(29454095997/1000000000000:ℝ)) (C:=(91317300667/250000000000:ℝ)) (L:=(867543771/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n86415 N d hb hSeed) (n86667 N d hb hSeed) (n84320 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n86676 : subboxTail N d hb 7 ![14,14,14]≤(14727047991/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(529428565413/500000000000:ℝ)) (E:=(14727047991/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n86668 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n86677 : subboxTail N d hb 8 ![14,14,14]≤(17801320769/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(14727047991/500000000000:ℝ)) (B:=(17801320769/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86676 N d hb hSeed) (by norm_num)

private theorem n86678 : subboxRatio N d hb 8 ![14,14,14]≤(12948994107/12500000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(17801320769/1000000000000:ℝ)) (P:=(12948994107/12500000000:ℝ)) (n86677 N d hb hSeed) (by norm_num)

private theorem n86691 : subboxTail N d hb 11 ![14,14,14]≤(491226541/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=11) (Y:=(14727047991/500000000000:ℝ)) (B:=(491226541/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86676 N d hb hSeed) (by norm_num)

private theorem n86872 : subboxTail N d hb 14 ![14,14,16]≤(145389491/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(5262027981/250000000000:ℝ)) (B:=(145389491/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84540 N d hb hSeed) (by norm_num)

private theorem n86873 : subboxRatio N d hb 8 ![14,14,16]≤(260519395619/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(12948994107/12500000000:ℝ)) (P:=(260519395619/250000000000:ℝ)) (Y:=(145389491/125000000000:ℝ)) (E:=(8017083937/1000000000000:ℝ)) (C:=(380893258667/1000000000000:ℝ)) (L:=(55377877/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n86678 N d hb hSeed) (n86872 N d hb hSeed) (n84544 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n86875 : subboxTail N d hb 8 ![14,14,16]≤(21048111907/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(260519395619/250000000000:ℝ)) (E:=(21048111907/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n86873 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n86971 : subboxTail N d hb 14 ![14,16,16]≤(308528141/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6183497257/250000000000:ℝ)) (B:=(308528141/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84648 N d hb hSeed) (by norm_num)

private theorem n86972 : subboxRatio N d hb 8 ![14,16,16]≤(1049437733467/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(260519395619/250000000000:ℝ)) (P:=(1049437733467/1000000000000:ℝ)) (Y:=(308528141/200000000000:ℝ)) (E:=(6183497257/250000000000:ℝ)) (C:=(198286681853/500000000000:ℝ)) (L:=(611770213/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n86873 N d hb hSeed) (n86971 N d hb hSeed) (n84648 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n86977 : subboxTail N d hb 8 ![14,16,16]≤(24733989/1000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1049437733467/1000000000000:ℝ)) (E:=(24733989/1000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n86972 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n86993 : subboxTail N d hb 14 ![14,16,16]≤(771320351/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(24733989/1000000000:ℝ)) (B:=(771320351/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86977 N d hb hSeed) (by norm_num)

private theorem n87079 : subboxTail N d hb 14 ![16,16,16]≤(1029230687/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(5833262913/200000000000:ℝ)) (B:=(1029230687/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n84770 N d hb hSeed) (by norm_num)

private theorem n87080 : subboxRatio N d hb 8 ![16,16,16]≤(1058283049161/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1049437733467/1000000000000:ℝ)) (P:=(1058283049161/1000000000000:ℝ)) (Y:=(1029230687/500000000000:ℝ)) (E:=(5833262913/200000000000:ℝ)) (C:=(82651432397/200000000000:ℝ)) (L:=(170134781/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n86972 N d hb hSeed) (n87079 N d hb hSeed) (n84770 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n87088 : subboxTail N d hb 8 ![16,16,16]≤(5833262903/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1058283049161/1000000000000:ℝ)) (E:=(5833262903/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n87080 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n88378 : subboxTail N d hb 12 ![12,12,14]≤(1232664639/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11496437741/1000000000000:ℝ)) (B:=(1232664639/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86126 N d hb hSeed) (by norm_num)

private theorem n88379 : subboxRatio N d hb 7 ![12,12,14]≤(520104706381/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(206690331759/200000000000:ℝ)) (P:=(520104706381/500000000000:ℝ)) (Y:=(1232664639/1000000000000:ℝ)) (E:=(11496437741/1000000000000:ℝ)) (C:=(327446854573/1000000000000:ℝ)) (L:=(201816079/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n85845 N d hb hSeed) (n88378 N d hb hSeed) (n86126 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n88640 : subboxRatio N d hb 7 ![12,14,14]≤(209706412219/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(520104706381/500000000000:ℝ)) (P:=(209706412219/200000000000:ℝ)) (Y:=(852776449/500000000000:ℝ)) (E:=(24280336217/1000000000000:ℝ)) (C:=(6913121577/20000000000:ℝ)) (L:=(294767363/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n88379 N d hb hSeed) (n86436 N d hb hSeed) (n86420 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n88645 : subboxTail N d hb 7 ![12,14,14]≤(3035042027/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(209706412219/200000000000:ℝ)) (E:=(3035042027/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n88640 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n88858 : subboxTail N d hb 12 ![14,14,14]≤(148442533/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(14727047991/500000000000:ℝ)) (B:=(148442533/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86676 N d hb hSeed) (by norm_num)

private theorem n88859 : subboxRatio N d hb 7 ![14,14,14]≤(1058857130821/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(209706412219/200000000000:ℝ)) (P:=(1058857130821/1000000000000:ℝ)) (Y:=(148442533/62500000000:ℝ)) (E:=(491226541/125000000000:ℝ)) (C:=(365269202839/1000000000000:ℝ)) (L:=(867543771/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n88640 N d hb hSeed) (n88858 N d hb hSeed) (n86691 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n88867 : subboxTail N d hb 7 ![14,14,14]≤(1472704799/50000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1058857130821/1000000000000:ℝ)) (E:=(1472704799/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n88859 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n88868 : subboxTail N d hb 8 ![14,14,14]≤(17801320767/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(1472704799/50000000000:ℝ)) (B:=(17801320767/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n88867 N d hb hSeed) (by norm_num)

private theorem n88869 : subboxRatio N d hb 8 ![14,14,14]≤(258979882139/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(17801320767/1000000000000:ℝ)) (P:=(258979882139/250000000000:ℝ)) (n88868 N d hb hSeed) (by norm_num)

private theorem n89041 : subboxTail N d hb 14 ![14,14,16]≤(581557963/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(21048111907/1000000000000:ℝ)) (B:=(581557963/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n86875 N d hb hSeed) (by norm_num)

private theorem n89042 : subboxRatio N d hb 8 ![14,14,16]≤(104207758247/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(258979882139/250000000000:ℝ)) (P:=(104207758247/100000000000:ℝ)) (Y:=(581557963/500000000000:ℝ)) (E:=(21048111907/1000000000000:ℝ)) (C:=(23805828657/62500000000:ℝ)) (L:=(88604603/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n88869 N d hb hSeed) (n89041 N d hb hSeed) (n86875 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n89044 : subboxTail N d hb 8 ![14,14,16]≤(657753497/31250000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(104207758247/100000000000:ℝ)) (E:=(657753497/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n89042 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n89129 : subboxRatio N d hb 8 ![14,16,16]≤(1049437733457/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(104207758247/100000000000:ℝ)) (P:=(1049437733457/1000000000000:ℝ)) (Y:=(771320351/500000000000:ℝ)) (E:=(24733989/1000000000:ℝ)) (C:=(396573363599/1000000000000:ℝ)) (L:=(152942553/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n89042 N d hb hSeed) (n86993 N d hb hSeed) (n86977 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n89134 : subboxTail N d hb 8 ![14,16,16]≤(4946797799/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1049437733457/1000000000000:ℝ)) (E:=(4946797799/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n89129 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n89222 : subboxTail N d hb 14 ![16,16,16]≤(257307671/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(5833262903/200000000000:ℝ)) (B:=(257307671/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n87088 N d hb hSeed) (by norm_num)

private theorem n89223 : subboxRatio N d hb 8 ![16,16,16]≤(211656609829/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1049437733457/1000000000000:ℝ)) (P:=(211656609829/200000000000:ℝ)) (Y:=(257307671/125000000000:ℝ)) (E:=(5833262903/200000000000:ℝ)) (C:=(20662858091/50000000000:ℝ)) (L:=(425336951/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n89129 N d hb hSeed) (n89222 N d hb hSeed) (n87088 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n89231 : subboxTail N d hb 8 ![16,16,16]≤(29166314507/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(211656609829/200000000000:ℝ)) (E:=(29166314507/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n89223 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n90748 : subboxRatio N d hb 7 ![12,14,14]≤(524266030547/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(520104706381/500000000000:ℝ)) (P:=(524266030547/500000000000:ℝ)) (Y:=(852776449/500000000000:ℝ)) (E:=(3035042027/125000000000:ℝ)) (C:=(43207009857/125000000000:ℝ)) (L:=(589534727/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n88379 N d hb hSeed) (n86436 N d hb hSeed) (n88645 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n90938 : subboxTail N d hb 12 ![14,14,14]≤(2375080527/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(1472704799/50000000000:ℝ)) (B:=(2375080527/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n88867 N d hb hSeed) (by norm_num)

private theorem n90939 : subboxRatio N d hb 7 ![14,14,14]≤(52942856541/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(524266030547/500000000000:ℝ)) (P:=(52942856541/50000000000:ℝ)) (Y:=(2375080527/1000000000000:ℝ)) (E:=(1472704799/50000000000:ℝ)) (C:=(45658650321/125000000000:ℝ)) (L:=(86754377/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n90748 N d hb hSeed) (n90938 N d hb hSeed) (n88867 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n90947 : subboxTail N d hb 7 ![14,14,14]≤(29454095979/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(52942856541/50000000000:ℝ)) (E:=(29454095979/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n90939 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n91082 : subboxRatio N d hb 7 ![14,14,16]≤(1068263444593/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(524266030547/500000000000:ℝ)) (P:=(1068263444593/1000000000000:ℝ)) (Y:=(2375080527/1000000000000:ℝ)) (E:=(29454095979/1000000000000:ℝ)) (C:=(33355397587/250000000000:ℝ)) (L:=(316887021/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n90748 N d hb hSeed) (n90938 N d hb hSeed) (n90947 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n91161 : subboxRatio N d hb 7 ![14,16,16]≤(1079343992337/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(1068263444593/1000000000000:ℝ)) (P:=(1079343992337/1000000000000:ℝ)) (Y:=(581557963/500000000000:ℝ)) (E:=(657753497/31250000000:ℝ)) (C:=(38089325853/100000000000:ℝ)) (L:=(88604603/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n91082 N d hb hSeed) (n89041 N d hb hSeed) (n89044 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n91244 : subboxRatio N d hb 7 ![16,16,16]≤(1092437188531/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(1079343992337/1000000000000:ℝ)) (P:=(1092437188531/1000000000000:ℝ)) (Y:=(771320351/500000000000:ℝ)) (E:=(4946797799/200000000000:ℝ)) (C:=(198286681813/500000000000:ℝ)) (L:=(152942553/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n91161 N d hb hSeed) (n86993 N d hb hSeed) (n89134 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n91249 : subboxTail N d hb 14 ![16,16,16]≤(2058461367/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(29166314507/1000000000000:ℝ)) (B:=(2058461367/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n89231 N d hb hSeed) (by norm_num)

private theorem n91250 : subboxTail N d hb 7 ![16,16,16]≤(11568099197/250000000000:ℝ) :=
  tail_R3_cap N d hb ![16,16,16] (t:=7) (P:=(1092437188531/1000000000000:ℝ)) (E:=(11568099197/250000000000:ℝ)) (C:=(2058461367/1000000000000:ℝ)) (by norm_num) (by norm_num) (n91244 N d hb hSeed) (n91249 N d hb hSeed) (by norm_num)

private theorem n93276 : subboxRatio N d hb 8 ![16,16,16]≤(1058414148277/1000000000000:ℝ) :=
  ratio_final_sharp N d hb ![16,16,16] (m:=7) (n:=8) (P:=(1058414148277/1000000000000:ℝ)) (Y:=(29166314507/1000000000000:ℝ)) (E:=(11568099197/250000000000:ℝ)) (C:=(24915893939/1000000000000:ℝ)) (L:=(363352399/500000000000:ℝ)) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n89231 N d hb hSeed) (n91250 N d hb hSeed) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wide1_ratio : subboxRatio N d hb 8 ![16,16,16]≤(1058414148277/1000000000000:ℝ) :=
  n93276 N d hb hSeed

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
