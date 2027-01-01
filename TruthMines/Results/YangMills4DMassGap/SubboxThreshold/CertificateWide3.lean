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
  (hSeed:subboxRatio N d hb 4 ![8,8,8]≤(525875745661/500000000000:ℝ))

include hSeed
private theorem n139448 : subboxTail N d hb 4 ![8,8,8]≤(5178618823/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,8] (t:=4) (P:=(525875745661/500000000000:ℝ)) (E:=(5178618823/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n139449 : subboxTail N d hb 5 ![8,8,8]≤(2596689047/250000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=5) (Y:=(5178618823/200000000000:ℝ)) (B:=(2596689047/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n139448 N d hb hSeed) (by norm_num)

private theorem n139450 : subboxRatio N d hb 5 ![8,8,8]≤(1020881397081/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![8,8,8] (t:=5) (Y:=(2596689047/250000000000:ℝ)) (P:=(1020881397081/1000000000000:ℝ)) (n139449 N d hb hSeed) (by norm_num)

private theorem n139533 : subboxTail N d hb 8 ![8,8,8]≤(670452323/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=8) (Y:=(5178618823/200000000000:ℝ)) (B:=(670452323/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n139448 N d hb hSeed) (by norm_num)

private theorem n139534 : subboxRatio N d hb 4 ![8,8,10]≤(1065880248821/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![4,8,8]) (c₂:=![8,8,8])
    (A:=(525875745661/500000000000:ℝ)) (P:=(1065880248821/1000000000000:ℝ)) (Y:=(670452323/1000000000000:ℝ)) (E:=(5178618823/200000000000:ℝ)) (C:=(80456656221/500000000000:ℝ)) (L:=(3371397/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hSeed) (n139533 N d hb hSeed) (n139448 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n139535 : subboxTail N d hb 4 ![8,8,10]≤(16487971963/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=4) (P:=(1065880248821/1000000000000:ℝ)) (E:=(16487971963/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n139534 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n139538 : subboxTail N d hb 8 ![8,8,10]≤(543706439/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=4) (t:=8) (Y:=(16487971963/500000000000:ℝ)) (B:=(543706439/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n139535 N d hb hSeed) (by norm_num)

private theorem n139539 : subboxRatio N d hb 5 ![8,8,10]≤(64210105103/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(64210105103/62500000000:ℝ)) (Y:=(543706439/500000000000:ℝ)) (E:=(16487971963/500000000000:ℝ)) (C:=(181592797027/1000000000000:ℝ)) (L:=(98733173/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n139538 N d hb hSeed) (n139535 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n139541 : subboxTail N d hb 5 ![8,8,10]≤(3420850591/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(64210105103/62500000000:ℝ)) (E:=(3420850591/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n139539 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n139719 : subboxTail N d hb 8 ![8,8,10]≤(208420557/200000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(3420850591/250000000000:ℝ)) (B:=(208420557/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n139541 N d hb hSeed) (by norm_num)

private theorem n139720 : subboxRatio N d hb 4 ![8,10,10]≤(1084225557621/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![4,8,10]) (c₂:=![8,8,10])
    (A:=(1065880248821/1000000000000:ℝ)) (P:=(1084225557621/1000000000000:ℝ)) (Y:=(208420557/200000000000:ℝ)) (E:=(3420850591/250000000000:ℝ)) (C:=(35934171393/200000000000:ℝ)) (L:=(374471/2000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139534 N d hb hSeed) (n139719 N d hb hSeed) (n139541 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n139722 : subboxTail N d hb 4 ![8,10,10]≤(10546932833/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=4) (P:=(1084225557621/1000000000000:ℝ)) (E:=(10546932833/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n139720 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n139725 : subboxTail N d hb 8 ![8,10,10]≤(71192187/40000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=4) (t:=8) (Y:=(10546932833/250000000000:ℝ)) (B:=(71192187/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n139722 N d hb hSeed) (by norm_num)

private theorem n139726 : subboxRatio N d hb 5 ![8,10,10]≤(259060273219/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(64210105103/62500000000:ℝ)) (P:=(259060273219/250000000000:ℝ)) (Y:=(71192187/40000000000:ℝ)) (E:=(10546932833/250000000000:ℝ)) (C:=(51349130551/250000000000:ℝ)) (L:=(36556569/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139539 N d hb hSeed) (n139725 N d hb hSeed) (n139722 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n139729 : subboxTail N d hb 5 ![8,10,10]≤(18126500307/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(259060273219/250000000000:ℝ)) (E:=(18126500307/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n139726 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n139926 : subboxTail N d hb 8 ![8,10,10]≤(1634189217/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(18126500307/1000000000000:ℝ)) (B:=(1634189217/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n139729 N d hb hSeed) (by norm_num)

private theorem n139927 : subboxRatio N d hb 5 ![8,10,12]≤(1043806665359/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,8,10]) (b:=![8,10,12]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(64210105103/62500000000:ℝ)) (P:=(1043806665359/1000000000000:ℝ)) (Y:=(1634189217/1000000000000:ℝ)) (E:=(18126500307/1000000000000:ℝ)) (C:=(8085021257/200000000000:ℝ)) (L:=(1032223/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139539 N d hb hSeed) (n139926 N d hb hSeed) (n139729 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140017 : subboxRatio N d hb 4 ![10,10,10]≤(277066048913/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![4,10,10]) (c₂:=![8,10,10])
    (A:=(1084225557621/1000000000000:ℝ)) (P:=(277066048913/250000000000:ℝ)) (Y:=(1634189217/1000000000000:ℝ)) (E:=(18126500307/1000000000000:ℝ)) (C:=(201059956939/1000000000000:ℝ)) (L:=(328570013/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139720 N d hb hSeed) (n139926 N d hb hSeed) (n139729 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140020 : subboxTail N d hb 4 ![10,10,10]≤(54291656731/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=4) (P:=(277066048913/250000000000:ℝ)) (E:=(54291656731/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n140017 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n140023 : subboxTail N d hb 8 ![10,10,10]≤(2947583991/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=4) (t:=8) (Y:=(54291656731/1000000000000:ℝ)) (B:=(2947583991/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140020 N d hb hSeed) (by norm_num)

private theorem n140024 : subboxRatio N d hb 5 ![10,10,10]≤(1048638107927/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(259060273219/250000000000:ℝ)) (P:=(1048638107927/1000000000000:ℝ)) (Y:=(2947583991/1000000000000:ℝ)) (E:=(54291656731/1000000000000:ℝ)) (C:=(116502850543/500000000000:ℝ)) (L:=(343401937/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139726 N d hb hSeed) (n140023 N d hb hSeed) (n140020 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140028 : subboxTail N d hb 5 ![10,10,10]≤(24333453689/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1048638107927/1000000000000:ℝ)) (E:=(24333453689/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n140024 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n140029 : subboxTail N d hb 6 ![10,10,10]≤(11572961389/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(24333453689/1000000000000:ℝ)) (B:=(11572961389/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140028 N d hb hSeed) (by norm_num)

private theorem n140030 : subboxRatio N d hb 6 ![10,10,10]≤(511639928107/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11572961389/1000000000000:ℝ)) (P:=(511639928107/500000000000:ℝ)) (n140029 N d hb hSeed) (by norm_num)

private theorem n140452 : subboxTail N d hb 8 ![10,10,10]≤(523547393/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(24333453689/1000000000000:ℝ)) (B:=(523547393/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140028 N d hb hSeed) (by norm_num)

private theorem n140453 : subboxRatio N d hb 5 ![10,10,12]≤(264713528367/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(259060273219/250000000000:ℝ)) (P:=(264713528367/250000000000:ℝ)) (Y:=(523547393/200000000000:ℝ)) (E:=(24333453689/1000000000000:ℝ)) (C:=(3197739049/62500000000:ℝ)) (L:=(26786687/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139726 N d hb hSeed) (n140452 N d hb hSeed) (n140028 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140456 : subboxTail N d hb 5 ![10,10,12]≤(7363145843/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(264713528367/250000000000:ℝ)) (E:=(7363145843/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n140453 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n140460 : subboxTail N d hb 10 ![10,10,12]≤(216863667/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(7363145843/250000000000:ℝ)) (B:=(216863667/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140456 N d hb hSeed) (by norm_num)

private theorem n140461 : subboxRatio N d hb 6 ![10,10,12]≤(128606593927/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(511639928107/500000000000:ℝ)) (P:=(128606593927/125000000000:ℝ)) (Y:=(216863667/250000000000:ℝ)) (E:=(7363145843/250000000000:ℝ)) (C:=(244145856311/1000000000000:ℝ)) (L:=(105892731/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n140030 N d hb hSeed) (n140460 N d hb hSeed) (n140456 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140463 : subboxTail N d hb 6 ![10,10,12]≤(14429379381/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(128606593927/125000000000:ℝ)) (E:=(14429379381/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n140461 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n140902 : subboxTail N d hb 8 ![10,10,12]≤(3512881793/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(14429379381/1000000000000:ℝ)) (B:=(3512881793/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140463 N d hb hSeed) (by norm_num)

private theorem n140903 : subboxRatio N d hb 5 ![10,12,12]≤(42873022701/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,12]) (b:=![10,12,12]) (c₁:=![5,10,12]) (c₂:=![10,10,12])
    (A:=(1043806665359/1000000000000:ℝ)) (P:=(42873022701/40000000000:ℝ)) (Y:=(3512881793/1000000000000:ℝ)) (E:=(14429379381/1000000000000:ℝ)) (C:=(11853913773/200000000000:ℝ)) (L:=(208206989/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139927 N d hb hSeed) (n140902 N d hb hSeed) (n140463 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140908 : subboxTail N d hb 5 ![10,12,12]≤(8989805337/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=5) (P:=(42873022701/40000000000:ℝ)) (E:=(8989805337/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n140903 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n140912 : subboxTail N d hb 10 ![10,12,12]≤(404083/312500000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=5) (t:=10) (Y:=(8989805337/250000000000:ℝ)) (B:=(404083/312500000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140908 N d hb hSeed) (by norm_num)

private theorem n140913 : subboxRatio N d hb 6 ![10,12,12]≤(258993492079/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(128606593927/125000000000:ℝ)) (P:=(258993492079/250000000000:ℝ)) (Y:=(404083/312500000:ℝ)) (E:=(8989805337/250000000000:ℝ)) (C:=(264438150877/1000000000000:ℝ)) (L:=(85483969/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n140461 N d hb hSeed) (n140912 N d hb hSeed) (n140908 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n140917 : subboxTail N d hb 6 ![10,12,12]≤(3598561457/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(258993492079/250000000000:ℝ)) (E:=(3598561457/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n140913 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n141498 : subboxTail N d hb 10 ![10,12,12]≤(308867033/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(3598561457/200000000000:ℝ)) (B:=(308867033/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140917 N d hb hSeed) (by norm_num)

private theorem n141499 : subboxRatio N d hb 5 ![12,12,12]≤(1088057457259/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![5,12,12]) (c₂:=![10,12,12])
    (A:=(42873022701/40000000000:ℝ)) (P:=(1088057457259/1000000000000:ℝ)) (Y:=(308867033/250000000000:ℝ)) (E:=(3598561457/200000000000:ℝ)) (C:=(131019613491/500000000000:ℝ)) (L:=(161870557/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n140903 N d hb hSeed) (n141498 N d hb hSeed) (n140917 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n141505 : subboxTail N d hb 5 ![12,12,12]≤(22057206059/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=5) (P:=(1088057457259/1000000000000:ℝ)) (E:=(22057206059/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n141499 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n141510 : subboxTail N d hb 10 ![12,12,12]≤(1946081357/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=5) (t:=10) (Y:=(22057206059/500000000000:ℝ)) (B:=(1946081357/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n141505 N d hb hSeed) (by norm_num)

private theorem n141511 : subboxRatio N d hb 6 ![12,12,12]≤(65323490207/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(258993492079/250000000000:ℝ)) (P:=(65323490207/62500000000:ℝ)) (Y:=(1946081357/1000000000000:ℝ)) (E:=(22057206059/500000000000:ℝ)) (C:=(143483579591/500000000000:ℝ)) (L:=(279230719/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n140913 N d hb hSeed) (n141510 N d hb hSeed) (n141505 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n141517 : subboxTail N d hb 6 ![12,12,12]≤(2259945811/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(65323490207/62500000000:ℝ)) (E:=(2259945811/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n141511 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n141518 : subboxTail N d hb 7 ![12,12,12]≤(6008292047/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(2259945811/100000000000:ℝ)) (B:=(6008292047/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n141517 N d hb hSeed) (by norm_num)

private theorem n141519 : subboxRatio N d hb 7 ![12,12,12]≤(512088783241/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(6008292047/500000000000:ℝ)) (P:=(512088783241/500000000000:ℝ)) (n141518 N d hb hSeed) (by norm_num)

private theorem n141521 : subboxTail N d hb 8 ![12,12,12]≤(798682277/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(2259945811/100000000000:ℝ)) (B:=(798682277/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n141517 N d hb hSeed) (by norm_num)

private theorem n141522 : subboxRatio N d hb 8 ![12,12,12]≤(1012819741609/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(798682277/125000000000:ℝ)) (P:=(1012819741609/1000000000000:ℝ)) (n141521 N d hb hSeed) (by norm_num)

private theorem n142018 : subboxTail N d hb 10 ![12,12,12]≤(451616761/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(2259945811/100000000000:ℝ)) (B:=(451616761/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n141517 N d hb hSeed) (by norm_num)

private theorem n142019 : subboxRatio N d hb 6 ![12,12,14]≤(526614775947/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(258993492079/250000000000:ℝ)) (P:=(526614775947/500000000000:ℝ)) (Y:=(451616761/250000000000:ℝ)) (E:=(2259945811/100000000000:ℝ)) (C:=(79934086703/1000000000000:ℝ)) (L:=(144398293/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n140913 N d hb hSeed) (n142018 N d hb hSeed) (n141517 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142022 : subboxTail N d hb 6 ![12,12,14]≤(26633655181/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(526614775947/500000000000:ℝ)) (E:=(26633655181/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142019 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142028 : subboxTail N d hb 12 ![12,12,14]≤(709351589/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(26633655181/1000000000000:ℝ)) (B:=(709351589/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142022 N d hb hSeed) (by norm_num)

private theorem n142029 : subboxRatio N d hb 7 ![12,12,14]≤(1028896672507/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(512088783241/500000000000:ℝ)) (P:=(1028896672507/1000000000000:ℝ)) (Y:=(709351589/1000000000000:ℝ)) (E:=(26633655181/1000000000000:ℝ)) (C:=(149318492053/500000000000:ℝ)) (L:=(211838619/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n141519 N d hb hSeed) (n142028 N d hb hSeed) (n142022 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142031 : subboxTail N d hb 7 ![12,12,14]≤(3612838417/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(1028896672507/1000000000000:ℝ)) (E:=(3612838417/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142029 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142041 : subboxTail N d hb 11 ![12,12,14]≤(1283594033/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=11) (Y:=(3612838417/250000000000:ℝ)) (B:=(1283594033/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142031 N d hb hSeed) (by norm_num)

private theorem n142423 : subboxTail N d hb 12 ![12,12,14]≤(700740921/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(3612838417/250000000000:ℝ)) (B:=(700740921/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142031 N d hb hSeed) (by norm_num)

private theorem n142424 : subboxRatio N d hb 7 ![12,12,16]≤(1033266327899/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(512088783241/500000000000:ℝ)) (P:=(1033266327899/1000000000000:ℝ)) (Y:=(700740921/1000000000000:ℝ)) (E:=(3612838417/250000000000:ℝ)) (C:=(11102714517/125000000000:ℝ)) (L:=(62241011/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n141519 N d hb hSeed) (n142423 N d hb hSeed) (n142031 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142427 : subboxTail N d hb 7 ![12,12,16]≤(3327553653/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(1033266327899/1000000000000:ℝ)) (E:=(3327553653/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142424 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142432 : subboxTail N d hb 12 ![12,12,16]≤(446086107/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(3327553653/200000000000:ℝ)) (B:=(446086107/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142427 N d hb hSeed) (by norm_num)

private theorem n142433 : subboxRatio N d hb 8 ![12,12,16]≤(127281508811/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012819741609/1000000000000:ℝ)) (P:=(127281508811/125000000000:ℝ)) (Y:=(446086107/500000000000:ℝ)) (E:=(3327553653/200000000000:ℝ)) (C:=(96268210263/1000000000000:ℝ)) (L:=(42943911/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n141522 N d hb hSeed) (n142432 N d hb hSeed) (n142427 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142436 : subboxTail N d hb 8 ![12,12,16]≤(9126795429/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(127281508811/125000000000:ℝ)) (E:=(9126795429/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142433 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142548 : subboxRatio N d hb 6 ![12,14,14]≤(53150960299/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(526614775947/500000000000:ℝ)) (P:=(53150960299/50000000000:ℝ)) (Y:=(700740921/1000000000000:ℝ)) (E:=(1283594033/1000000000000:ℝ)) (C:=(59605944741/200000000000:ℝ)) (L:=(208841623/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142019 N d hb hSeed) (n142423 N d hb hSeed) (n142041 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142553 : subboxTail N d hb 6 ![12,14,14]≤(3942618717/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(53150960299/50000000000:ℝ)) (E:=(3942618717/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142548 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142559 : subboxTail N d hb 12 ![12,14,14]≤(994831511/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(3942618717/125000000000:ℝ)) (B:=(994831511/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142553 N d hb hSeed) (by norm_num)

private theorem n142560 : subboxRatio N d hb 7 ![12,14,14]≤(1034668063009/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1028896672507/1000000000000:ℝ)) (P:=(1034668063009/1000000000000:ℝ)) (Y:=(994831511/1000000000000:ℝ)) (E:=(3942618717/125000000000:ℝ)) (C:=(157977387139/500000000000:ℝ)) (L:=(62864353/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142029 N d hb hSeed) (n142559 N d hb hSeed) (n142553 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142565 : subboxTail N d hb 7 ![12,14,14]≤(1733924297/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1034668063009/1000000000000:ℝ)) (E:=(1733924297/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142560 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142566 : subboxTail N d hb 8 ![12,14,14]≤(9715451953/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=8) (Y:=(1733924297/100000000000:ℝ)) (B:=(9715451953/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142565 N d hb hSeed) (by norm_num)

private theorem n142567 : subboxRatio N d hb 8 ![12,14,14]≤(1019525293913/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,14,14] (t:=8) (Y:=(9715451953/1000000000000:ℝ)) (P:=(1019525293913/1000000000000:ℝ)) (n142566 N d hb hSeed) (by norm_num)

private theorem n142835 : subboxTail N d hb 12 ![12,14,14]≤(957622877/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(1733924297/100000000000:ℝ)) (B:=(957622877/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142565 N d hb hSeed) (by norm_num)

private theorem n142836 : subboxRatio N d hb 7 ![12,14,16]≤(51997079553/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1028896672507/1000000000000:ℝ)) (P:=(51997079553/50000000000:ℝ)) (Y:=(957622877/1000000000000:ℝ)) (E:=(1733924297/100000000000:ℝ)) (C:=(19713398443/200000000000:ℝ)) (L:=(47195003/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142029 N d hb hSeed) (n142835 N d hb hSeed) (n142565 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142839 : subboxTail N d hb 7 ![12,14,16]≤(1248672931/62500000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=7) (P:=(51997079553/50000000000:ℝ)) (E:=(1248672931/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142836 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142846 : subboxTail N d hb 14 ![12,14,16]≤(399151127/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=7) (t:=14) (Y:=(1248672931/62500000000:ℝ)) (B:=(399151127/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142839 N d hb hSeed) (by norm_num)

private theorem n142847 : subboxRatio N d hb 8 ![12,14,16]≤(102267849853/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![12,14,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1019525293913/1000000000000:ℝ)) (P:=(102267849853/100000000000:ℝ)) (Y:=(399151127/1000000000000:ℝ)) (E:=(1248672931/62500000000:ℝ)) (C:=(326925046599/1000000000000:ℝ)) (L:=(52197/400000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142567 N d hb hSeed) (n142846 N d hb hSeed) (n142839 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142849 : subboxTail N d hb 8 ![12,14,16]≤(90725661/8000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(102267849853/100000000000:ℝ)) (E:=(90725661/8000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142847 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142958 : subboxRatio N d hb 6 ![14,14,14]≤(537389351471/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![6,14,14]) (c₂:=![12,14,14])
    (A:=(53150960299/50000000000:ℝ)) (P:=(537389351471/500000000000:ℝ)) (Y:=(957622877/1000000000000:ℝ)) (E:=(1733924297/100000000000:ℝ)) (C:=(313953805861/1000000000000:ℝ)) (L:=(150324673/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142548 N d hb hSeed) (n142835 N d hb hSeed) (n142565 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142966 : subboxTail N d hb 6 ![14,14,14]≤(37441767077/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=6) (P:=(537389351471/500000000000:ℝ)) (E:=(37441767077/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142958 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142972 : subboxTail N d hb 12 ![14,14,14]≤(700942961/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=6) (t:=12) (Y:=(37441767077/1000000000000:ℝ)) (B:=(700942961/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142966 N d hb hSeed) (by norm_num)

private theorem n142973 : subboxRatio N d hb 7 ![14,14,14]≤(520887651841/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1034668063009/1000000000000:ℝ)) (P:=(520887651841/500000000000:ℝ)) (Y:=(700942961/500000000000:ℝ)) (E:=(37441767077/1000000000000:ℝ)) (C:=(334543127349/1000000000000:ℝ)) (L:=(4689913/10000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142560 N d hb hSeed) (n142972 N d hb hSeed) (n142966 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n142981 : subboxTail N d hb 7 ![14,14,14]≤(20896772959/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(520887651841/500000000000:ℝ)) (E:=(20896772959/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n142973 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n142982 : subboxTail N d hb 8 ![14,14,14]≤(2405030219/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(20896772959/1000000000000:ℝ)) (B:=(2405030219/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142981 N d hb hSeed) (by norm_num)

private theorem n142983 : subboxRatio N d hb 8 ![14,14,14]≤(1024194906449/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(2405030219/200000000000:ℝ)) (P:=(1024194906449/1000000000000:ℝ)) (n142982 N d hb hSeed) (by norm_num)

private theorem n142985 : subboxTail N d hb 9 ![14,14,14]≤(1729983131/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=9) (Y:=(20896772959/1000000000000:ℝ)) (B:=(1729983131/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142981 N d hb hSeed) (by norm_num)

private theorem n143258 : subboxTail N d hb 12 ![14,14,14]≤(26373381/20000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(20896772959/1000000000000:ℝ)) (B:=(26373381/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142981 N d hb hSeed) (by norm_num)

private theorem n143259 : subboxRatio N d hb 7 ![14,14,16]≤(1048177935883/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1034668063009/1000000000000:ℝ)) (P:=(1048177935883/1000000000000:ℝ)) (Y:=(26373381/20000000000:ℝ)) (E:=(1729983131/250000000000:ℝ)) (C:=(109659250003/1000000000000:ℝ)) (L:=(144604259/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142560 N d hb hSeed) (n143258 N d hb hSeed) (n142985 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143262 : subboxTail N d hb 7 ![14,14,16]≤(4820592499/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(1048177935883/1000000000000:ℝ)) (E:=(4820592499/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143259 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143269 : subboxTail N d hb 14 ![14,14,16]≤(290476401/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(4820592499/200000000000:ℝ)) (B:=(290476401/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143262 N d hb hSeed) (by norm_num)

private theorem n143270 : subboxRatio N d hb 8 ![14,14,16]≤(1028175111427/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1024194906449/1000000000000:ℝ)) (P:=(1028175111427/1000000000000:ℝ)) (Y:=(290476401/500000000000:ℝ)) (E:=(4820592499/200000000000:ℝ)) (C:=(172466365659/500000000000:ℝ)) (L:=(50097409/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n142983 N d hb hSeed) (n143269 N d hb hSeed) (n143262 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143272 : subboxTail N d hb 8 ![14,14,16]≤(1409035263/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1028175111427/1000000000000:ℝ)) (E:=(1409035263/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143270 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143403 : subboxTail N d hb 14 ![14,14,16]≤(576253079/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(1409035263/100000000000:ℝ)) (B:=(576253079/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143272 N d hb hSeed) (by norm_num)

private theorem n143404 : subboxRatio N d hb 7 ![14,16,16]≤(105573281039/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(1048177935883/1000000000000:ℝ)) (P:=(105573281039/100000000000:ℝ)) (Y:=(576253079/1000000000000:ℝ)) (E:=(1409035263/100000000000:ℝ)) (C:=(172266357149/500000000000:ℝ)) (L:=(198538037/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n143259 N d hb hSeed) (n143403 N d hb hSeed) (n143272 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143409 : subboxTail N d hb 7 ![14,16,16]≤(557761563/20000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(105573281039/100000000000:ℝ)) (E:=(557761563/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143404 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143416 : subboxTail N d hb 14 ![14,16,16]≤(777744903/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=14) (Y:=(557761563/20000000000:ℝ)) (B:=(777744903/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143409 N d hb hSeed) (by norm_num)

private theorem n143417 : subboxRatio N d hb 8 ![14,16,16]≤(516446554997/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1028175111427/1000000000000:ℝ)) (P:=(516446554997/500000000000:ℝ)) (Y:=(777744903/1000000000000:ℝ)) (E:=(557761563/20000000000:ℝ)) (C:=(359611757011/1000000000000:ℝ)) (L:=(279686211/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n143270 N d hb hSeed) (n143416 N d hb hSeed) (n143409 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143423 : subboxTail N d hb 8 ![14,16,16]≤(16451006021/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(516446554997/500000000000:ℝ)) (E:=(16451006021/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143417 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143550 : subboxTail N d hb 14 ![14,16,16]≤(15113561/20000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(16451006021/1000000000000:ℝ)) (B:=(15113561/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143423 N d hb hSeed) (by norm_num)

private theorem n143551 : subboxRatio N d hb 7 ![16,16,16]≤(532287530533/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(105573281039/100000000000:ℝ)) (P:=(532287530533/500000000000:ℝ)) (Y:=(15113561/20000000000:ℝ)) (E:=(16451006021/1000000000000:ℝ)) (C:=(71627222549/200000000000:ℝ)) (L:=(270635599/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n143404 N d hb hSeed) (n143550 N d hb hSeed) (n143423 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143559 : subboxTail N d hb 7 ![16,16,16]≤(646425203/20000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=7) (P:=(532287530533/500000000000:ℝ)) (E:=(646425203/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143551 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143566 : subboxTail N d hb 14 ![16,16,16]≤(522331929/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=7) (t:=14) (Y:=(646425203/20000000000:ℝ)) (B:=(522331929/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143559 N d hb hSeed) (by norm_num)

private theorem n143567 : subboxRatio N d hb 8 ![16,16,16]≤(1038511673557/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(516446554997/500000000000:ℝ)) (P:=(1038511673557/1000000000000:ℝ)) (Y:=(522331929/500000000000:ℝ)) (E:=(646425203/20000000000:ℝ)) (C:=(46886684441/125000000000:ℝ)) (L:=(391846597/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n143417 N d hb hSeed) (n143566 N d hb hSeed) (n143559 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143577 : subboxTail N d hb 8 ![16,16,16]≤(19262981897/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1038511673557/1000000000000:ℝ)) (E:=(19262981897/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143567 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143711 : subboxRatio N d hb 5 ![8,8,10]≤(513657033041/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(513657033041/500000000000:ℝ)) (Y:=(208420557/200000000000:ℝ)) (E:=(3420850591/250000000000:ℝ)) (C:=(35934171393/200000000000:ℝ)) (L:=(374471/2000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n139719 N d hb hSeed) (n139541 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143713 : subboxTail N d hb 5 ![8,8,10]≤(3414895307/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(513657033041/500000000000:ℝ)) (E:=(3414895307/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143711 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n143890 : subboxRatio N d hb 5 ![8,10,10]≤(51801555377/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(513657033041/500000000000:ℝ)) (P:=(51801555377/50000000000:ℝ)) (Y:=(1634189217/1000000000000:ℝ)) (E:=(18126500307/1000000000000:ℝ)) (C:=(201059956939/1000000000000:ℝ)) (L:=(328570013/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n143711 N d hb hSeed) (n139926 N d hb hSeed) (n139729 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n143893 : subboxTail N d hb 5 ![8,10,10]≤(180214047/10000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(51801555377/50000000000:ℝ)) (E:=(180214047/10000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n143890 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n144184 : subboxRatio N d hb 5 ![10,10,10]≤(1048040695313/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(51801555377/50000000000:ℝ)) (P:=(1048040695313/1000000000000:ℝ)) (Y:=(523547393/200000000000:ℝ)) (E:=(24333453689/1000000000000:ℝ)) (C:=(113097109583/500000000000:ℝ)) (L:=(74014621/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n143890 N d hb hSeed) (n140452 N d hb hSeed) (n140028 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n144188 : subboxTail N d hb 5 ![10,10,10]≤(1502138929/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1048040695313/1000000000000:ℝ)) (E:=(1502138929/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n144184 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n144189 : subboxTail N d hb 6 ![10,10,10]≤(11402395501/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(1502138929/62500000000:ℝ)) (B:=(11402395501/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n144188 N d hb hSeed) (by norm_num)

private theorem n144190 : subboxRatio N d hb 6 ![10,10,10]≤(511467402813/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11402395501/1000000000000:ℝ)) (P:=(511467402813/500000000000:ℝ)) (n144189 N d hb hSeed) (by norm_num)

private theorem n144607 : subboxTail N d hb 10 ![10,10,12]≤(171044619/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(14429379381/1000000000000:ℝ)) (B:=(171044619/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n140463 N d hb hSeed) (by norm_num)

private theorem n144608 : subboxRatio N d hb 6 ![10,10,12]≤(128553130871/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(511467402813/500000000000:ℝ)) (P:=(128553130871/125000000000:ℝ)) (Y:=(171044619/200000000000:ℝ)) (E:=(14429379381/1000000000000:ℝ)) (C:=(243453422387/1000000000000:ℝ)) (L:=(208206989/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n144190 N d hb hSeed) (n144607 N d hb hSeed) (n140463 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n144610 : subboxTail N d hb 6 ![10,10,12]≤(2843079103/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(128553130871/125000000000:ℝ)) (E:=(2843079103/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n144608 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n145044 : subboxRatio N d hb 6 ![10,12,12]≤(1035404549709/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(128553130871/125000000000:ℝ)) (P:=(1035404549709/1000000000000:ℝ)) (Y:=(308867033/250000000000:ℝ)) (E:=(3598561457/200000000000:ℝ)) (C:=(131019613491/500000000000:ℝ)) (L:=(161870557/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n144608 N d hb hSeed) (n141498 N d hb hSeed) (n140917 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n145048 : subboxTail N d hb 6 ![10,12,12]≤(8853912853/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1035404549709/1000000000000:ℝ)) (E:=(8853912853/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n145044 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n145610 : subboxRatio N d hb 6 ![12,12,12]≤(261090419217/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1035404549709/1000000000000:ℝ)) (P:=(261090419217/250000000000:ℝ)) (Y:=(451616761/250000000000:ℝ)) (E:=(2259945811/100000000000:ℝ)) (C:=(70681542279/250000000000:ℝ)) (L:=(255367753/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n145044 N d hb hSeed) (n142018 N d hb hSeed) (n141517 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n145616 : subboxTail N d hb 6 ![12,12,12]≤(22191761927/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(261090419217/250000000000:ℝ)) (E:=(22191761927/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n145610 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n145617 : subboxTail N d hb 7 ![12,12,12]≤(11764055971/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(22191761927/1000000000000:ℝ)) (B:=(11764055971/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n145616 N d hb hSeed) (by norm_num)

private theorem n145618 : subboxRatio N d hb 7 ![12,12,12]≤(204733300991/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(11764055971/1000000000000:ℝ)) (P:=(204733300991/200000000000:ℝ)) (n145617 N d hb hSeed) (by norm_num)

private theorem n145626 : subboxTail N d hb 8 ![12,12,12]≤(1559058417/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(22191761927/1000000000000:ℝ)) (B:=(1559058417/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n145616 N d hb hSeed) (by norm_num)

private theorem n145627 : subboxRatio N d hb 8 ![12,12,12]≤(1012511357947/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1559058417/250000000000:ℝ)) (P:=(1012511357947/1000000000000:ℝ)) (n145626 N d hb hSeed) (by norm_num)

private theorem n146083 : subboxTail N d hb 10 ![12,12,12]≤(1752479613/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(22191761927/1000000000000:ℝ)) (B:=(1752479613/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n145616 N d hb hSeed) (by norm_num)

private theorem n146084 : subboxRatio N d hb 6 ![12,12,14]≤(21046921907/20000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1035404549709/1000000000000:ℝ)) (P:=(21046921907/20000000000:ℝ)) (Y:=(1752479613/1000000000000:ℝ)) (E:=(22191761927/1000000000000:ℝ)) (C:=(78969827577/1000000000000:ℝ)) (L:=(34598253/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n145044 N d hb hSeed) (n146083 N d hb hSeed) (n145616 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146087 : subboxTail N d hb 6 ![12,12,14]≤(26191001563/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(21046921907/20000000000:ℝ)) (E:=(26191001563/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146084 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146097 : subboxTail N d hb 12 ![12,12,14]≤(685968563/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(26191001563/1000000000000:ℝ)) (B:=(685968563/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146087 N d hb hSeed) (by norm_num)

private theorem n146098 : subboxRatio N d hb 7 ![12,12,14]≤(514139015857/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(204733300991/200000000000:ℝ)) (P:=(514139015857/500000000000:ℝ)) (Y:=(685968563/1000000000000:ℝ)) (E:=(26191001563/1000000000000:ℝ)) (C:=(296973275333/1000000000000:ℝ)) (L:=(20371433/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n145618 N d hb hSeed) (n146097 N d hb hSeed) (n146087 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146106 : subboxTail N d hb 12 ![12,12,16]≤(217980419/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(9126795429/1000000000000:ℝ)) (B:=(217980419/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142436 N d hb hSeed) (by norm_num)

private theorem n146107 : subboxRatio N d hb 8 ![12,12,14]≤(507685144839/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012511357947/1000000000000:ℝ)) (P:=(507685144839/500000000000:ℝ)) (Y:=(217980419/250000000000:ℝ)) (E:=(9126795429/1000000000000:ℝ)) (C:=(30908617427/100000000000:ℝ)) (L:=(53899787/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n145627 N d hb hSeed) (n146106 N d hb hSeed) (n142436 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146109 : subboxTail N d hb 8 ![12,12,14]≤(7685598789/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(507685144839/500000000000:ℝ)) (E:=(7685598789/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146107 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146464 : subboxTail N d hb 12 ![12,12,14]≤(673777593/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(7685598789/1000000000000:ℝ)) (B:=(673777593/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146109 N d hb hSeed) (by norm_num)

private theorem n146465 : subboxRatio N d hb 7 ![12,12,16]≤(103254510213/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(204733300991/200000000000:ℝ)) (P:=(103254510213/100000000000:ℝ)) (Y:=(673777593/1000000000000:ℝ)) (E:=(7685598789/1000000000000:ℝ)) (C:=(87667546993/1000000000000:ℝ)) (L:=(14767107/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n145618 N d hb hSeed) (n146464 N d hb hSeed) (n146109 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146468 : subboxTail N d hb 7 ![12,12,16]≤(8138431127/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(103254510213/100000000000:ℝ)) (E:=(8138431127/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146465 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146475 : subboxTail N d hb 12 ![12,12,16]≤(859253243/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(8138431127/500000000000:ℝ)) (B:=(859253243/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146468 N d hb hSeed) (by norm_num)

private theorem n146476 : subboxRatio N d hb 8 ![12,12,16]≤(101779834657/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012511357947/1000000000000:ℝ)) (P:=(101779834657/100000000000:ℝ)) (Y:=(859253243/1000000000000:ℝ)) (E:=(8138431127/500000000000:ℝ)) (C:=(95069321277/1000000000000:ℝ)) (L:=(40844311/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n145627 N d hb hSeed) (n146475 N d hb hSeed) (n146468 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146479 : subboxTail N d hb 8 ![12,12,16]≤(889987817/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(101779834657/100000000000:ℝ)) (E:=(889987817/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146476 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146590 : subboxRatio N d hb 7 ![12,14,14]≤(258477899039/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(514139015857/500000000000:ℝ)) (P:=(258477899039/250000000000:ℝ)) (Y:=(957622877/1000000000000:ℝ)) (E:=(1733924297/100000000000:ℝ)) (C:=(313953805861/1000000000000:ℝ)) (L:=(150324673/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146098 N d hb hSeed) (n142835 N d hb hSeed) (n142565 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146595 : subboxTail N d hb 7 ![12,14,14]≤(848033783/50000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(258477899039/250000000000:ℝ)) (E:=(848033783/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146590 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146600 : subboxTail N d hb 12 ![12,14,16]≤(1207703239/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(90725661/8000000000:ℝ)) (B:=(1207703239/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n142849 N d hb hSeed) (by norm_num)

private theorem n146601 : subboxRatio N d hb 8 ![12,14,14]≤(1018987709341/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(507685144839/500000000000:ℝ)) (P:=(1018987709341/1000000000000:ℝ)) (Y:=(1207703239/1000000000000:ℝ)) (E:=(90725661/8000000000:ℝ)) (C:=(65266456487/200000000000:ℝ)) (L:=(197056277/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146107 N d hb hSeed) (n146600 N d hb hSeed) (n142849 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146844 : subboxTail N d hb 12 ![12,14,14]≤(461030533/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(848033783/50000000000:ℝ)) (B:=(461030533/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146595 N d hb hSeed) (by norm_num)

private theorem n146845 : subboxRatio N d hb 7 ![12,14,16]≤(41562542737/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(514139015857/500000000000:ℝ)) (P:=(41562542737/40000000000:ℝ)) (Y:=(461030533/500000000000:ℝ)) (E:=(848033783/50000000000:ℝ)) (C:=(97331457793/1000000000000:ℝ)) (L:=(89745547/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146098 N d hb hSeed) (n146844 N d hb hSeed) (n146595 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146848 : subboxTail N d hb 7 ![12,14,16]≤(2442405137/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=7) (P:=(41562542737/40000000000:ℝ)) (E:=(2442405137/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146845 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146857 : subboxTail N d hb 12 ![12,14,16]≤(235048491/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=7) (t:=12) (Y:=(2442405137/125000000000:ℝ)) (B:=(235048491/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146848 N d hb hSeed) (by norm_num)

private theorem n146858 : subboxRatio N d hb 8 ![12,14,16]≤(1022018784851/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(507685144839/500000000000:ℝ)) (P:=(1022018784851/1000000000000:ℝ)) (Y:=(235048491/200000000000:ℝ)) (E:=(2442405137/125000000000:ℝ)) (C:=(52764986133/500000000000:ℝ)) (L:=(124023303/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146107 N d hb hSeed) (n146857 N d hb hSeed) (n146848 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146861 : subboxTail N d hb 8 ![12,14,16]≤(5505363581/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1022018784851/1000000000000:ℝ)) (E:=(5505363581/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146858 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n146971 : subboxRatio N d hb 7 ![14,14,14]≤(1040819456697/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(258477899039/250000000000:ℝ)) (P:=(1040819456697/1000000000000:ℝ)) (Y:=(26373381/20000000000:ℝ)) (E:=(20896772959/1000000000000:ℝ)) (C:=(66229676121/200000000000:ℝ)) (L:=(5458439/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146590 N d hb hSeed) (n143258 N d hb hSeed) (n142981 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n146979 : subboxTail N d hb 7 ![14,14,14]≤(4083647451/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1040819456697/1000000000000:ℝ)) (E:=(4083647451/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n146971 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147238 : subboxTail N d hb 12 ![14,14,14]≤(50693049/40000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(4083647451/200000000000:ℝ)) (B:=(50693049/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146979 N d hb hSeed) (by norm_num)

private theorem n147239 : subboxRatio N d hb 7 ![14,14,16]≤(65443280361/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(258477899039/250000000000:ℝ)) (P:=(65443280361/62500000000:ℝ)) (Y:=(50693049/40000000000:ℝ)) (E:=(4083647451/200000000000:ℝ)) (C:=(108217162109/1000000000000:ℝ)) (L:=(137146447/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146590 N d hb hSeed) (n147238 N d hb hSeed) (n146979 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147242 : subboxTail N d hb 7 ![14,14,16]≤(23559312023/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(65443280361/62500000000:ℝ)) (E:=(23559312023/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147239 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147252 : subboxTail N d hb 12 ![14,14,16]≤(161965161/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=12) (Y:=(23559312023/1000000000000:ℝ)) (B:=(161965161/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147242 N d hb hSeed) (by norm_num)

private theorem n147253 : subboxRatio N d hb 8 ![14,14,16]≤(1027416284191/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018987709341/1000000000000:ℝ)) (P:=(1027416284191/1000000000000:ℝ)) (Y:=(161965161/100000000000:ℝ)) (E:=(23559312023/1000000000000:ℝ)) (C:=(58718804751/500000000000:ℝ)) (L:=(190208013/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n146601 N d hb hSeed) (n147252 N d hb hSeed) (n147242 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147256 : subboxTail N d hb 8 ![14,14,16]≤(2742143801/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1027416284191/1000000000000:ℝ)) (E:=(2742143801/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147253 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147266 : subboxTail N d hb 12 ![14,14,16]≤(1605426197/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(2742143801/200000000000:ℝ)) (B:=(1605426197/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147256 N d hb hSeed) (by norm_num)

private theorem n147375 : subboxTail N d hb 14 ![14,14,16]≤(549357937/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(2742143801/200000000000:ℝ)) (B:=(549357937/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147256 N d hb hSeed) (by norm_num)

private theorem n147376 : subboxRatio N d hb 7 ![14,16,16]≤(1054462180833/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=12) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(65443280361/62500000000:ℝ)) (P:=(1054462180833/1000000000000:ℝ)) (Y:=(549357937/1000000000000:ℝ)) (E:=(1605426197/1000000000000:ℝ)) (C:=(342188222683/1000000000000:ℝ)) (L:=(23497977/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n147239 N d hb hSeed) (n147375 N d hb hSeed) (n147266 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147381 : subboxTail N d hb 7 ![14,16,16]≤(53225221/1953125000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(1054462180833/1000000000000:ℝ)) (E:=(53225221/1953125000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147376 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147391 : subboxTail N d hb 14 ![14,16,16]≤(742634069/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=14) (Y:=(53225221/1953125000:ℝ)) (B:=(742634069/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147381 N d hb hSeed) (by norm_num)

private theorem n147392 : subboxRatio N d hb 8 ![14,16,16]≤(103199540493/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1027416284191/1000000000000:ℝ)) (P:=(103199540493/100000000000:ℝ)) (Y:=(742634069/1000000000000:ℝ)) (E:=(53225221/1953125000:ℝ)) (C:=(357246381413/1000000000000:ℝ)) (L:=(265303333/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n147253 N d hb hSeed) (n147391 N d hb hSeed) (n147381 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147398 : subboxTail N d hb 8 ![14,16,16]≤(8000899399/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(103199540493/100000000000:ℝ)) (E:=(8000899399/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147392 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147411 : subboxTail N d hb 13 ![14,16,16]≤(120718633/100000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=13) (Y:=(8000899399/500000000000:ℝ)) (B:=(120718633/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147398 N d hb hSeed) (by norm_num)

private theorem n147528 : subboxTail N d hb 14 ![16,16,16]≤(996015631/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(19262981897/1000000000000:ℝ)) (B:=(996015631/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143577 N d hb hSeed) (by norm_num)

private theorem n147529 : subboxRatio N d hb 8 ![16,16,16]≤(1037444140699/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(103199540493/100000000000:ℝ)) (P:=(1037444140699/1000000000000:ℝ)) (Y:=(996015631/1000000000000:ℝ)) (E:=(19262981897/1000000000000:ℝ)) (C:=(74509367177/200000000000:ℝ)) (L:=(371062471/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n147392 N d hb hSeed) (n147528 N d hb hSeed) (n143577 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147537 : subboxTail N d hb 8 ![16,16,16]≤(9364318669/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1037444140699/1000000000000:ℝ)) (E:=(9364318669/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147529 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147550 : subboxTail N d hb 13 ![16,16,16]≤(1558915383/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(9364318669/500000000000:ℝ)) (B:=(1558915383/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147537 N d hb hSeed) (by norm_num)

private theorem n147670 : subboxTail N d hb 8 ![8,8,10]≤(1039201623/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(3414895307/250000000000:ℝ)) (B:=(1039201623/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143713 N d hb hSeed) (by norm_num)

private theorem n147671 : subboxRatio N d hb 5 ![8,8,10]≤(1027311013461/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(1027311013461/1000000000000:ℝ)) (Y:=(1039201623/1000000000000:ℝ)) (E:=(3414895307/250000000000:ℝ)) (C:=(5610802423/31250000000:ℝ)) (L:=(186584159/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n147670 N d hb hSeed) (n143713 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147673 : subboxTail N d hb 5 ![8,8,10]≤(13658054063/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1027311013461/1000000000000:ℝ)) (E:=(13658054063/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147671 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n147678 : subboxTail N d hb 7 ![8,8,10]≤(24521349/10000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=7) (Y:=(13658054063/1000000000000:ℝ)) (B:=(24521349/10000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147673 N d hb hSeed) (by norm_num)

private theorem n147837 : subboxTail N d hb 8 ![8,10,10]≤(64762233/40000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(180214047/10000000000:ℝ)) (B:=(64762233/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n143893 N d hb hSeed) (by norm_num)

private theorem n147838 : subboxRatio N d hb 5 ![8,10,10]≤(518005813821/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027311013461/1000000000000:ℝ)) (P:=(518005813821/500000000000:ℝ)) (Y:=(64762233/40000000000:ℝ)) (E:=(180214047/10000000000:ℝ)) (C:=(25074106661/125000000000:ℝ)) (L:=(324771027/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n147671 N d hb hSeed) (n147837 N d hb hSeed) (n143893 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n147841 : subboxTail N d hb 5 ![8,10,10]≤(18011655263/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(518005813821/500000000000:ℝ)) (E:=(18011655263/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n147838 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n148109 : subboxTail N d hb 8 ![10,10,10]≤(160401399/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(1502138929/62500000000:ℝ)) (B:=(160401399/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n144188 N d hb hSeed) (by norm_num)

private theorem n148110 : subboxRatio N d hb 5 ![10,10,10]≤(1047964174361/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(518005813821/500000000000:ℝ)) (P:=(1047964174361/1000000000000:ℝ)) (Y:=(160401399/62500000000:ℝ)) (E:=(11402395501/1000000000000:ℝ)) (C:=(112538737311/500000000000:ℝ)) (L:=(577643869/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n147838 N d hb hSeed) (n148109 N d hb hSeed) (n144189 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n148114 : subboxTail N d hb 5 ![10,10,10]≤(1199794807/50000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1047964174361/1000000000000:ℝ)) (E:=(1199794807/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n148110 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n148115 : subboxTail N d hb 6 ![10,10,10]≤(11380579273/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(1199794807/50000000000:ℝ)) (B:=(11380579273/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n148114 N d hb hSeed) (by norm_num)

private theorem n148116 : subboxRatio N d hb 6 ![10,10,10]≤(1022890676131/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11380579273/1000000000000:ℝ)) (P:=(1022890676131/1000000000000:ℝ)) (n148115 N d hb hSeed) (by norm_num)

private theorem n148511 : subboxTail N d hb 10 ![10,10,12]≤(52136867/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(2843079103/200000000000:ℝ)) (B:=(52136867/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n144610 N d hb hSeed) (by norm_num)

private theorem n148512 : subboxRatio N d hb 6 ![10,10,12]≤(1028352175843/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1022890676131/1000000000000:ℝ)) (P:=(1028352175843/1000000000000:ℝ)) (Y:=(52136867/62500000000:ℝ)) (E:=(2843079103/200000000000:ℝ)) (C:=(121121987033/500000000000:ℝ)) (L:=(202077469/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n148116 N d hb hSeed) (n148511 N d hb hSeed) (n144610 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n148514 : subboxTail N d hb 6 ![10,10,12]≤(2835787583/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1028352175843/1000000000000:ℝ)) (E:=(2835787583/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n148512 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n148921 : subboxTail N d hb 10 ![10,12,12]≤(240605413/200000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(8853912853/500000000000:ℝ)) (B:=(240605413/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n145048 N d hb hSeed) (by norm_num)

private theorem n148922 : subboxRatio N d hb 6 ![10,12,12]≤(517643393443/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1028352175843/1000000000000:ℝ)) (P:=(517643393443/500000000000:ℝ)) (Y:=(240605413/200000000000:ℝ)) (E:=(8853912853/500000000000:ℝ)) (C:=(130324204893/500000000000:ℝ)) (L:=(313567091/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n148512 N d hb hSeed) (n148921 N d hb hSeed) (n145048 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n148926 : subboxTail N d hb 6 ![10,12,12]≤(8824444533/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(517643393443/500000000000:ℝ)) (E:=(8824444533/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n148922 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n149458 : subboxRatio N d hb 6 ![12,12,12]≤(1044170671389/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(517643393443/500000000000:ℝ)) (P:=(1044170671389/1000000000000:ℝ)) (Y:=(1752479613/1000000000000:ℝ)) (E:=(22191761927/1000000000000:ℝ)) (C:=(281015706993/1000000000000:ℝ)) (L:=(492474297/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n148922 N d hb hSeed) (n146083 N d hb hSeed) (n145616 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n149464 : subboxTail N d hb 6 ![12,12,12]≤(4419223721/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1044170671389/1000000000000:ℝ)) (E:=(4419223721/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n149458 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n149465 : subboxTail N d hb 7 ![12,12,12]≤(1463115701/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(4419223721/200000000000:ℝ)) (B:=(1463115701/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n149464 N d hb hSeed) (by norm_num)

private theorem n149466 : subboxRatio N d hb 7 ![12,12,12]≤(2047093713/2000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(1463115701/125000000000:ℝ)) (P:=(2047093713/2000000000:ℝ)) (n149465 N d hb hSeed) (by norm_num)

private theorem n149471 : subboxTail N d hb 8 ![12,12,12]≤(3100211533/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(4419223721/200000000000:ℝ)) (B:=(3100211533/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n149464 N d hb hSeed) (by norm_num)

private theorem n149472 : subboxRatio N d hb 8 ![12,12,12]≤(1012439291379/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(3100211533/500000000000:ℝ)) (P:=(1012439291379/1000000000000:ℝ)) (n149471 N d hb hSeed) (by norm_num)

private theorem n149917 : subboxRatio N d hb 7 ![12,12,14]≤(514063768333/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(2047093713/2000000000:ℝ)) (P:=(514063768333/500000000000:ℝ)) (Y:=(673777593/1000000000000:ℝ)) (E:=(7685598789/1000000000000:ℝ)) (C:=(14804352991/50000000000:ℝ)) (L:=(99748413/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n149466 N d hb hSeed) (n146464 N d hb hSeed) (n146109 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n149925 : subboxTail N d hb 12 ![12,12,16]≤(839607081/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(889987817/100000000000:ℝ)) (B:=(839607081/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146479 N d hb hSeed) (by norm_num)

private theorem n149926 : subboxRatio N d hb 8 ![12,12,14]≤(101525952229/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012439291379/1000000000000:ℝ)) (P:=(101525952229/100000000000:ℝ)) (Y:=(839607081/1000000000000:ℝ)) (E:=(889987817/100000000000:ℝ)) (C:=(153573407249/500000000000:ℝ)) (L:=(3223533/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n149472 N d hb hSeed) (n149925 N d hb hSeed) (n146479 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n149928 : subboxTail N d hb 8 ![12,12,14]≤(152604107/20000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(101525952229/100000000000:ℝ)) (E:=(152604107/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n149926 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n150277 : subboxRatio N d hb 8 ![12,12,16]≤(1017677646051/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012439291379/1000000000000:ℝ)) (P:=(1017677646051/1000000000000:ℝ)) (Y:=(839607081/1000000000000:ℝ)) (E:=(889987817/100000000000:ℝ)) (C:=(94339165657/1000000000000:ℝ)) (L:=(79207831/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n149472 N d hb hSeed) (n149925 N d hb hSeed) (n146479 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n150280 : subboxTail N d hb 8 ![12,12,16]≤(1767902733/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017677646051/1000000000000:ℝ)) (E:=(1767902733/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n150277 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n150281 : subboxTail N d hb 9 ![12,12,16]≤(1223691453/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=9) (Y:=(1767902733/200000000000:ℝ)) (B:=(1223691453/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n150280 N d hb hSeed) (by norm_num)

private theorem n150386 : subboxRatio N d hb 7 ![12,14,14]≤(258426407509/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(514063768333/500000000000:ℝ)) (P:=(258426407509/250000000000:ℝ)) (Y:=(461030533/500000000000:ℝ)) (E:=(848033783/50000000000:ℝ)) (C:=(155989949831/500000000000:ℝ)) (L:=(143832259/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n149917 N d hb hSeed) (n146844 N d hb hSeed) (n146595 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n150391 : subboxTail N d hb 7 ![12,14,14]≤(2107200529/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(258426407509/250000000000:ℝ)) (E:=(2107200529/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n150386 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n150396 : subboxTail N d hb 12 ![12,14,16]≤(288844439/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(5505363581/500000000000:ℝ)) (B:=(288844439/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n146861 N d hb hSeed) (by norm_num)

private theorem n150397 : subboxRatio N d hb 8 ![12,14,14]≤(203763222659/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(101525952229/100000000000:ℝ)) (P:=(203763222659/200000000000:ℝ)) (Y:=(288844439/250000000000:ℝ)) (E:=(5505363581/500000000000:ℝ)) (C:=(64786422071/200000000000:ℝ)) (L:=(187131977/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n149926 N d hb hSeed) (n150396 N d hb hSeed) (n146861 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n150407 : subboxTail N d hb 11 ![12,14,14]≤(1635069967/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=11) (Y:=(2107200529/125000000000:ℝ)) (B:=(1635069967/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n150391 N d hb hSeed) (by norm_num)

private theorem n150642 : subboxRatio N d hb 8 ![12,14,16]≤(255461486179/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(101525952229/100000000000:ℝ)) (P:=(255461486179/250000000000:ℝ)) (Y:=(288844439/250000000000:ℝ)) (E:=(5505363581/500000000000:ℝ)) (C:=(104932012119/1000000000000:ℝ)) (L:=(7577257/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n149926 N d hb hSeed) (n150396 N d hb hSeed) (n146861 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n150645 : subboxTail N d hb 8 ![12,14,16]≤(170691811/15625000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(255461486179/250000000000:ℝ)) (E:=(170691811/15625000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n150642 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n150752 : subboxRatio N d hb 7 ![14,14,14]≤(1040535876379/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(258426407509/250000000000:ℝ)) (P:=(1040535876379/1000000000000:ℝ)) (Y:=(50693049/40000000000:ℝ)) (E:=(4083647451/200000000000:ℝ)) (C:=(328963770207/1000000000000:ℝ)) (L:=(416904413/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n150386 N d hb hSeed) (n147238 N d hb hSeed) (n146979 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n150760 : subboxTail N d hb 7 ![14,14,14]≤(2027627089/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1040535876379/1000000000000:ℝ)) (E:=(2027627089/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n150752 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151010 : subboxTail N d hb 12 ![14,14,14]≤(1252258129/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(2027627089/100000000000:ℝ)) (B:=(1252258129/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n150760 N d hb hSeed) (by norm_num)

private theorem n151011 : subboxRatio N d hb 7 ![14,14,16]≤(130849454863/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(258426407509/250000000000:ℝ)) (P:=(130849454863/125000000000:ℝ)) (Y:=(1252258129/1000000000000:ℝ)) (E:=(2027627089/100000000000:ℝ)) (C:=(26946640509/250000000000:ℝ)) (L:=(67488299/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n150386 N d hb hSeed) (n151010 N d hb hSeed) (n150760 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151014 : subboxTail N d hb 7 ![14,14,16]≤(23410642819/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(130849454863/125000000000:ℝ)) (E:=(23410642819/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151011 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151023 : subboxTail N d hb 12 ![14,14,16]≤(1602169947/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=12) (Y:=(23410642819/1000000000000:ℝ)) (B:=(1602169947/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151014 N d hb hSeed) (by norm_num)

private theorem n151024 : subboxRatio N d hb 8 ![14,14,16]≤(1027164505789/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(203763222659/200000000000:ℝ)) (P:=(1027164505789/1000000000000:ℝ)) (Y:=(1602169947/1000000000000:ℝ)) (E:=(23410642819/1000000000000:ℝ)) (C:=(117013560359/1000000000000:ℝ)) (L:=(187475609/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n150397 N d hb hSeed) (n151023 N d hb hSeed) (n151014 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151027 : subboxTail N d hb 8 ![14,14,16]≤(13584759441/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1027164505789/1000000000000:ℝ)) (E:=(13584759441/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151024 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151156 : subboxTail N d hb 14 ![14,16,16]≤(359969259/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(8000899399/500000000000:ℝ)) (B:=(359969259/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147398 N d hb hSeed) (by norm_num)

private theorem n151157 : subboxRatio N d hb 8 ![14,16,16]≤(515844588371/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1027164505789/1000000000000:ℝ)) (P:=(515844588371/500000000000:ℝ)) (Y:=(359969259/500000000000:ℝ)) (E:=(120718633/100000000000:ℝ)) (C:=(177832938973/500000000000:ℝ)) (L:=(51211513/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n151024 N d hb hSeed) (n151156 N d hb hSeed) (n147411 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151162 : subboxTail N d hb 8 ![14,16,16]≤(15848568169/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(515844588371/500000000000:ℝ)) (E:=(15848568169/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151157 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151288 : subboxTail N d hb 14 ![16,16,16]≤(474084569/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(9364318669/500000000000:ℝ)) (B:=(474084569/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147537 N d hb hSeed) (by norm_num)

private theorem n151289 : subboxRatio N d hb 8 ![16,16,16]≤(1037056717007/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(515844588371/500000000000:ℝ)) (P:=(1037056717007/1000000000000:ℝ)) (Y:=(474084569/500000000000:ℝ)) (E:=(1558915383/1000000000000:ℝ)) (C:=(369935956693/1000000000000:ℝ)) (L:=(350761857/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n151157 N d hb hSeed) (n151288 N d hb hSeed) (n147550 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151297 : subboxTail N d hb 8 ![16,16,16]≤(9267361831/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1037056717007/1000000000000:ℝ)) (E:=(9267361831/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151289 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151310 : subboxTail N d hb 13 ![16,16,16]≤(766385787/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(9267361831/500000000000:ℝ)) (B:=(766385787/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151297 N d hb hSeed) (by norm_num)

private theorem n151430 : subboxTail N d hb 8 ![8,8,10]≤(519507867/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(13658054063/1000000000000:ℝ)) (B:=(519507867/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147673 N d hb hSeed) (by norm_num)

private theorem n151431 : subboxRatio N d hb 5 ![8,8,10]≤(1027310817851/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=7) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(1027310817851/1000000000000:ℝ)) (Y:=(519507867/500000000000:ℝ)) (E:=(24521349/10000000000:ℝ)) (C:=(179537647993/1000000000000:ℝ)) (L:=(186542441/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n151430 N d hb hSeed) (n147678 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151433 : subboxTail N d hb 5 ![8,8,10]≤(13657956203/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1027310817851/1000000000000:ℝ)) (E:=(13657956203/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151431 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151438 : subboxTail N d hb 7 ![8,8,10]≤(2452110303/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=7) (Y:=(13657956203/1000000000000:ℝ)) (B:=(2452110303/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151433 N d hb hSeed) (by norm_num)

private theorem n151589 : subboxTail N d hb 8 ![8,10,10]≤(808827309/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(18011655263/1000000000000:ℝ)) (B:=(808827309/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n147841 N d hb hSeed) (by norm_num)

private theorem n151590 : subboxRatio N d hb 5 ![8,10,10]≤(1036009933243/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027310817851/1000000000000:ℝ)) (P:=(1036009933243/1000000000000:ℝ)) (Y:=(808827309/500000000000:ℝ)) (E:=(18011655263/1000000000000:ℝ)) (C:=(1253433991/6250000000:ℝ)) (L:=(12976789/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n151431 N d hb hSeed) (n151589 N d hb hSeed) (n147841 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151593 : subboxTail N d hb 5 ![8,10,10]≤(9005403619/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1036009933243/1000000000000:ℝ)) (E:=(9005403619/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151590 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151848 : subboxTail N d hb 8 ![10,10,10]≤(51197547/20000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(1199794807/50000000000:ℝ)) (B:=(51197547/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n148114 N d hb hSeed) (by norm_num)

private theorem n151849 : subboxRatio N d hb 5 ![10,10,10]≤(5239777041/5000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1036009933243/1000000000000:ℝ)) (P:=(5239777041/5000000000:ℝ)) (Y:=(51197547/20000000000:ℝ)) (E:=(1199794807/50000000000:ℝ)) (C:=(4498676717/20000000000:ℝ)) (L:=(575803031/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n151590 N d hb hSeed) (n151848 N d hb hSeed) (n148114 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n151853 : subboxTail N d hb 5 ![10,10,10]≤(23991505483/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(5239777041/5000000000:ℝ)) (E:=(23991505483/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n151849 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n151854 : subboxTail N d hb 6 ![10,10,10]≤(71113003/6250000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(23991505483/1000000000000:ℝ)) (B:=(71113003/6250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151853 N d hb hSeed) (by norm_num)

private theorem n151855 : subboxRatio N d hb 6 ![10,10,10]≤(255721405419/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(71113003/6250000000:ℝ)) (P:=(255721405419/250000000000:ℝ)) (n151854 N d hb hSeed) (by norm_num)

private theorem n152231 : subboxTail N d hb 10 ![10,10,12]≤(415313619/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(2835787583/200000000000:ℝ)) (B:=(415313619/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n148514 N d hb hSeed) (by norm_num)

private theorem n152232 : subboxRatio N d hb 6 ![10,10,12]≤(4113370999/4000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(255721405419/250000000000:ℝ)) (P:=(4113370999/4000000000:ℝ)) (Y:=(415313619/500000000000:ℝ)) (E:=(2835787583/200000000000:ℝ)) (C:=(48407341201/200000000000:ℝ)) (L:=(5026057/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n151855 N d hb hSeed) (n152231 N d hb hSeed) (n148514 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n152234 : subboxTail N d hb 6 ![10,10,12]≤(7087111013/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(4113370999/4000000000:ℝ)) (E:=(7087111013/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n152232 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n152631 : subboxTail N d hb 10 ![10,12,12]≤(299090279/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(8824444533/500000000000:ℝ)) (B:=(299090279/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n148926 N d hb hSeed) (by norm_num)

private theorem n152632 : subboxRatio N d hb 6 ![10,12,12]≤(1035269284577/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(4113370999/4000000000:ℝ)) (P:=(1035269284577/1000000000000:ℝ)) (Y:=(299090279/250000000000:ℝ)) (E:=(8824444533/500000000000:ℝ)) (C:=(260358917947/1000000000000:ℝ)) (L:=(62296657/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n152232 N d hb hSeed) (n152631 N d hb hSeed) (n148926 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n152636 : subboxTail N d hb 6 ![10,12,12]≤(8820064867/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1035269284577/1000000000000:ℝ)) (E:=(8820064867/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n152632 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n153159 : subboxTail N d hb 10 ![12,12,12]≤(1739909479/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(4419223721/200000000000:ℝ)) (B:=(1739909479/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n149464 N d hb hSeed) (by norm_num)

private theorem n153160 : subboxRatio N d hb 6 ![12,12,12]≤(1044138186507/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1035269284577/1000000000000:ℝ)) (P:=(1044138186507/1000000000000:ℝ)) (Y:=(1739909479/1000000000000:ℝ)) (E:=(4419223721/200000000000:ℝ)) (C:=(280611413157/1000000000000:ℝ)) (L:=(488238457/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n152632 N d hb hSeed) (n153159 N d hb hSeed) (n149464 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n153166 : subboxTail N d hb 6 ![12,12,12]≤(2759981547/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1044138186507/1000000000000:ℝ)) (E:=(2759981547/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n153160 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n153167 : subboxTail N d hb 7 ![12,12,12]≤(11694873441/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(2759981547/125000000000:ℝ)) (B:=(11694873441/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n153166 N d hb hSeed) (by norm_num)

private theorem n153168 : subboxRatio N d hb 7 ![12,12,12]≤(1023526516947/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(11694873441/1000000000000:ℝ)) (P:=(1023526516947/1000000000000:ℝ)) (n153167 N d hb hSeed) (by norm_num)

private theorem n153173 : subboxTail N d hb 8 ![12,12,12]≤(6194337827/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(2759981547/125000000000:ℝ)) (B:=(6194337827/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n153166 N d hb hSeed) (by norm_num)

private theorem n153174 : subboxRatio N d hb 8 ![12,12,12]≤(253106761369/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(6194337827/1000000000000:ℝ)) (P:=(253106761369/250000000000:ℝ)) (n153173 N d hb hSeed) (by norm_num)

private theorem n153607 : subboxTail N d hb 12 ![12,12,14]≤(83313303/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(152604107/20000000000:ℝ)) (B:=(83313303/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n149928 N d hb hSeed) (by norm_num)

private theorem n153608 : subboxRatio N d hb 7 ![12,12,14]≤(514048782459/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1023526516947/1000000000000:ℝ)) (P:=(514048782459/500000000000:ℝ)) (Y:=(83313303/125000000000:ℝ)) (E:=(152604107/20000000000:ℝ)) (C:=(147776052457/500000000000:ℝ)) (L:=(12311711/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n153168 N d hb hSeed) (n153607 N d hb hSeed) (n149928 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n153614 : subboxTail N d hb 12 ![12,12,16]≤(831079477/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1767902733/200000000000:ℝ)) (B:=(831079477/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n150280 N d hb hSeed) (by norm_num)

private theorem n153615 : subboxRatio N d hb 8 ![12,12,14]≤(1015238202453/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=9) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(253106761369/250000000000:ℝ)) (P:=(1015238202453/1000000000000:ℝ)) (Y:=(831079477/1000000000000:ℝ)) (E:=(1223691453/250000000000:ℝ)) (C:=(306624669571/1000000000000:ℝ)) (L:=(25482947/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n153174 N d hb hSeed) (n153614 N d hb hSeed) (n150281 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n153617 : subboxTail N d hb 8 ![12,12,14]≤(7619543573/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1015238202453/1000000000000:ℝ)) (E:=(7619543573/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n153615 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n153957 : subboxRatio N d hb 8 ![12,12,16]≤(1017650762151/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(253106761369/250000000000:ℝ)) (P:=(1017650762151/1000000000000:ℝ)) (Y:=(831079477/1000000000000:ℝ)) (E:=(1767902733/200000000000:ℝ)) (C:=(47009343981/500000000000:ℝ)) (L:=(39068501/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n153174 N d hb hSeed) (n153614 N d hb hSeed) (n150280 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n153960 : subboxTail N d hb 8 ![12,12,16]≤(8826068569/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017650762151/1000000000000:ℝ)) (E:=(8826068569/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n153957 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n154062 : subboxTail N d hb 12 ![12,14,14]≤(228119007/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(2107200529/125000000000:ℝ)) (B:=(228119007/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n150391 N d hb hSeed) (by norm_num)

private theorem n154063 : subboxRatio N d hb 7 ![12,14,14]≤(516831263479/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(514048782459/500000000000:ℝ)) (P:=(516831263479/500000000000:ℝ)) (Y:=(228119007/250000000000:ℝ)) (E:=(1635069967/1000000000000:ℝ)) (C:=(155718513373/500000000000:ℝ)) (L:=(284178821/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n153608 N d hb hSeed) (n154062 N d hb hSeed) (n150407 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154072 : subboxTail N d hb 12 ![12,14,16]≤(285449311/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(170691811/15625000000:ℝ)) (B:=(285449311/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n150645 N d hb hSeed) (by norm_num)

private theorem n154073 : subboxRatio N d hb 8 ![12,14,14]≤(1018780251703/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015238202453/1000000000000:ℝ)) (P:=(1018780251703/1000000000000:ℝ)) (Y:=(285449311/250000000000:ℝ)) (E:=(170691811/15625000000:ℝ)) (C:=(161647193727/500000000000:ℝ)) (L:=(72097/195312500:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n153615 N d hb hSeed) (n154072 N d hb hSeed) (n150645 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154077 : subboxTail N d hb 8 ![12,14,14]≤(9390953967/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(1018780251703/1000000000000:ℝ)) (E:=(9390953967/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n154073 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n154312 : subboxRatio N d hb 8 ![12,14,16]≤(1021800790357/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015238202453/1000000000000:ℝ)) (P:=(1021800790357/1000000000000:ℝ)) (Y:=(285449311/250000000000:ℝ)) (E:=(170691811/15625000000:ℝ)) (C:=(653245381/6250000000:ℝ)) (L:=(29834951/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n153615 N d hb hSeed) (n154072 N d hb hSeed) (n150645 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154315 : subboxTail N d hb 8 ![12,14,16]≤(10901690657/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1021800790357/1000000000000:ℝ)) (E:=(10901690657/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n154312 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n154418 : subboxRatio N d hb 7 ![14,14,14]≤(260118249487/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(516831263479/500000000000:ℝ)) (P:=(260118249487/250000000000:ℝ)) (Y:=(1252258129/1000000000000:ℝ)) (E:=(2027627089/100000000000:ℝ)) (C:=(328308638381/1000000000000:ℝ)) (L:=(411127161/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n154063 N d hb hSeed) (n151010 N d hb hSeed) (n150760 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154426 : subboxTail N d hb 7 ![14,14,14]≤(20244792937/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(260118249487/250000000000:ℝ)) (E:=(20244792937/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n154418 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n154681 : subboxTail N d hb 12 ![14,14,16]≤(791676827/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(13584759441/1000000000000:ℝ)) (B:=(791676827/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151027 N d hb hSeed) (by norm_num)

private theorem n154682 : subboxRatio N d hb 8 ![14,14,16]≤(1027093580149/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018780251703/1000000000000:ℝ)) (P:=(1027093580149/1000000000000:ℝ)) (Y:=(791676827/500000000000:ℝ)) (E:=(13584759441/1000000000000:ℝ)) (C:=(14569209533/125000000000:ℝ)) (L:=(184545689/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n154073 N d hb hSeed) (n154681 N d hb hSeed) (n151027 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154685 : subboxTail N d hb 8 ![14,14,16]≤(6774638517/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1027093580149/1000000000000:ℝ)) (E:=(6774638517/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n154682 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n154808 : subboxTail N d hb 14 ![14,16,16]≤(14158347/20000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(15848568169/1000000000000:ℝ)) (B:=(14158347/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151162 N d hb hSeed) (by norm_num)

private theorem n154809 : subboxRatio N d hb 8 ![14,16,16]≤(257899658269/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1027093580149/1000000000000:ℝ)) (P:=(257899658269/250000000000:ℝ)) (Y:=(14158347/20000000000:ℝ)) (E:=(15848568169/1000000000000:ℝ)) (C:=(7096227067/20000000000:ℝ)) (L:=(251177113/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n154682 N d hb hSeed) (n154808 N d hb hSeed) (n151162 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154814 : subboxTail N d hb 8 ![14,16,16]≤(15803262309/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(257899658269/250000000000:ℝ)) (E:=(15803262309/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n154809 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n154936 : subboxTail N d hb 14 ![16,16,16]≤(116381973/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(9267361831/500000000000:ℝ)) (B:=(116381973/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151297 N d hb hSeed) (by norm_num)

private theorem n154937 : subboxRatio N d hb 8 ![16,16,16]≤(518469964691/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(257899658269/250000000000:ℝ)) (P:=(518469964691/500000000000:ℝ)) (Y:=(116381973/125000000000:ℝ)) (E:=(766385787/500000000000:ℝ)) (C:=(11530457817/31250000000:ℝ)) (L:=(171767991/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n154809 N d hb hSeed) (n154936 N d hb hSeed) (n151310 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n154945 : subboxTail N d hb 8 ![16,16,16]≤(1847626983/100000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(518469964691/500000000000:ℝ)) (E:=(1847626983/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n154937 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n155078 : subboxTail N d hb 8 ![8,8,10]≤(1039003823/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(13657956203/1000000000000:ℝ)) (B:=(1039003823/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151433 N d hb hSeed) (by norm_num)

private theorem n155079 : subboxRatio N d hb 5 ![8,8,10]≤(1027310805317/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=7) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(1027310805317/1000000000000:ℝ)) (Y:=(1039003823/1000000000000:ℝ)) (E:=(2452110303/1000000000000:ℝ)) (C:=(7181485339/40000000000:ℝ)) (L:=(23317471/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n155078 N d hb hSeed) (n151438 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n155081 : subboxTail N d hb 5 ![8,8,10]≤(3414487483/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1027310805317/1000000000000:ℝ)) (E:=(3414487483/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n155079 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n155227 : subboxTail N d hb 8 ![8,10,10]≤(40438319/25000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(9005403619/500000000000:ℝ)) (B:=(40438319/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151593 N d hb hSeed) (by norm_num)

private theorem n155228 : subboxRatio N d hb 5 ![8,10,10]≤(129501223941/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027310805317/1000000000000:ℝ)) (P:=(129501223941/125000000000:ℝ)) (Y:=(40438319/25000000000:ℝ)) (E:=(9005403619/500000000000:ℝ)) (C:=(200545661613/1000000000000:ℝ)) (L:=(324389177/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n155079 N d hb hSeed) (n155227 N d hb hSeed) (n151593 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n155231 : subboxTail N d hb 5 ![8,10,10]≤(2251342039/125000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(129501223941/125000000000:ℝ)) (E:=(2251342039/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n155228 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n155475 : subboxTail N d hb 8 ![10,10,10]≤(63978199/25000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(23991505483/1000000000000:ℝ)) (B:=(63978199/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n151853 N d hb hSeed) (by norm_num)

private theorem n155476 : subboxRatio N d hb 5 ![10,10,10]≤(523977235267/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(129501223941/125000000000:ℝ)) (P:=(523977235267/500000000000:ℝ)) (Y:=(63978199/25000000000:ℝ)) (E:=(23991505483/1000000000000:ℝ)) (C:=(224917372003/1000000000000:ℝ)) (L:=(115118467/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n155228 N d hb hSeed) (n155475 N d hb hSeed) (n151853 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n155480 : subboxTail N d hb 5 ![10,10,10]≤(74971987/3125000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(523977235267/500000000000:ℝ)) (E:=(74971987/3125000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n155476 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n155481 : subboxTail N d hb 6 ![10,10,10]≤(2844453301/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(74971987/3125000000:ℝ)) (B:=(2844453301/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n155480 N d hb hSeed) (by norm_num)

private theorem n155482 : subboxRatio N d hb 6 ![10,10,10]≤(511442540521/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(2844453301/250000000000:ℝ)) (P:=(511442540521/500000000000:ℝ)) (n155481 N d hb hSeed) (by norm_num)

private theorem n155843 : subboxTail N d hb 10 ![10,10,12]≤(830166847/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(7087111013/500000000000:ℝ)) (B:=(830166847/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n152234 N d hb hSeed) (by norm_num)

private theorem n155844 : subboxRatio N d hb 6 ![10,10,12]≤(205668333469/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(511442540521/500000000000:ℝ)) (P:=(205668333469/200000000000:ℝ)) (Y:=(830166847/1000000000000:ℝ)) (E:=(7087111013/500000000000:ℝ)) (C:=(7562808417/31250000000:ℝ)) (L:=(20090857/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n155482 N d hb hSeed) (n155843 N d hb hSeed) (n152234 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n155846 : subboxTail N d hb 6 ![10,10,12]≤(14173680497/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(205668333469/200000000000:ℝ)) (E:=(14173680497/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n155844 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n156228 : subboxTail N d hb 10 ![10,12,12]≤(298842917/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(8820064867/500000000000:ℝ)) (B:=(298842917/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n152636 N d hb hSeed) (by norm_num)

private theorem n156229 : subboxRatio N d hb 6 ![10,12,12]≤(258816767277/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(205668333469/200000000000:ℝ)) (P:=(258816767277/250000000000:ℝ)) (Y:=(298842917/250000000000:ℝ)) (E:=(8820064867/500000000000:ℝ)) (C:=(52063167561/200000000000:ℝ)) (L:=(311174177/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n155844 N d hb hSeed) (n156228 N d hb hSeed) (n152636 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n156233 : subboxTail N d hb 6 ![10,12,12]≤(3527804193/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(258816767277/250000000000:ℝ)) (E:=(3527804193/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n156229 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n156239 : subboxTail N d hb 8 ![10,12,12]≤(2295810157/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=8) (Y:=(3527804193/200000000000:ℝ)) (B:=(2295810157/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n156233 N d hb hSeed) (by norm_num)

private theorem n156744 : subboxTail N d hb 10 ![12,12,12]≤(217221907/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(2759981547/125000000000:ℝ)) (B:=(217221907/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n153166 N d hb hSeed) (by norm_num)

private theorem n156745 : subboxRatio N d hb 6 ![12,12,12]≤(261033396409/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(258816767277/250000000000:ℝ)) (P:=(261033396409/250000000000:ℝ)) (Y:=(217221907/125000000000:ℝ)) (E:=(2759981547/125000000000:ℝ)) (C:=(280542538127/1000000000000:ℝ)) (L:=(487519881/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n156229 N d hb hSeed) (n156744 N d hb hSeed) (n153166 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n156751 : subboxTail N d hb 6 ![12,12,12]≤(11038774287/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(261033396409/250000000000:ℝ)) (E:=(11038774287/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n156745 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n156752 : subboxTail N d hb 7 ![12,12,12]≤(5846724921/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(11038774287/500000000000:ℝ)) (B:=(5846724921/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n156751 N d hb hSeed) (by norm_num)

private theorem n156753 : subboxRatio N d hb 7 ![12,12,12]≤(511761818227/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(5846724921/500000000000:ℝ)) (P:=(511761818227/500000000000:ℝ)) (n156752 N d hb hSeed) (by norm_num)

private theorem n156758 : subboxTail N d hb 8 ![12,12,12]≤(619347609/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(11038774287/500000000000:ℝ)) (B:=(619347609/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n156751 N d hb hSeed) (by norm_num)

private theorem n156759 : subboxRatio N d hb 8 ![12,12,12]≤(1012425311327/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(619347609/100000000000:ℝ)) (P:=(1012425311327/1000000000000:ℝ)) (n156758 N d hb hSeed) (by norm_num)

private theorem n157185 : subboxTail N d hb 12 ![12,12,14]≤(41569371/62500000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(7619543573/1000000000000:ℝ)) (B:=(41569371/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n153617 N d hb hSeed) (by norm_num)

private theorem n157186 : subboxRatio N d hb 7 ![12,12,14]≤(1028093010311/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(511761818227/500000000000:ℝ)) (P:=(1028093010311/1000000000000:ℝ)) (Y:=(41569371/62500000000:ℝ)) (E:=(7619543573/1000000000000:ℝ)) (C:=(295448806139/1000000000000:ℝ)) (L:=(12281621/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n156753 N d hb hSeed) (n157185 N d hb hSeed) (n153617 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157192 : subboxTail N d hb 12 ![12,12,16]≤(414592031/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(8826068569/1000000000000:ℝ)) (B:=(414592031/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n153960 N d hb hSeed) (by norm_num)

private theorem n157193 : subboxRatio N d hb 8 ![12,12,14]≤(203046923717/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012425311327/1000000000000:ℝ)) (P:=(203046923717/200000000000:ℝ)) (Y:=(414592031/500000000000:ℝ)) (E:=(8826068569/1000000000000:ℝ)) (C:=(76627001773/250000000000:ℝ)) (L:=(127075777/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n156759 N d hb hSeed) (n157192 N d hb hSeed) (n153960 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157195 : subboxTail N d hb 8 ![12,12,14]≤(3808875663/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(203046923717/200000000000:ℝ)) (E:=(3808875663/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n157193 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n157202 : subboxTail N d hb 11 ![12,12,14]≤(1223240463/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=11) (Y:=(3808875663/500000000000:ℝ)) (B:=(1223240463/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n157195 N d hb hSeed) (by norm_num)

private theorem n157530 : subboxRatio N d hb 8 ![12,12,16]≤(508823055013/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012425311327/1000000000000:ℝ)) (P:=(508823055013/500000000000:ℝ)) (Y:=(414592031/500000000000:ℝ)) (E:=(8826068569/1000000000000:ℝ)) (C:=(23486789603/250000000000:ℝ)) (L:=(38949743/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n156759 N d hb hSeed) (n157192 N d hb hSeed) (n153960 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157533 : subboxTail N d hb 8 ![12,12,16]≤(8823741963/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(508823055013/500000000000:ℝ)) (E:=(8823741963/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n157530 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n157632 : subboxTail N d hb 12 ![12,14,14]≤(455024281/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(9390953967/1000000000000:ℝ)) (B:=(455024281/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n154077 N d hb hSeed) (by norm_num)

private theorem n157633 : subboxRatio N d hb 7 ![12,14,14]≤(1033655171023/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1028093010311/1000000000000:ℝ)) (P:=(1033655171023/1000000000000:ℝ)) (Y:=(455024281/500000000000:ℝ)) (E:=(9390953967/1000000000000:ℝ)) (C:=(155649393357/500000000000:ℝ)) (L:=(283297013/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n157186 N d hb hSeed) (n157632 N d hb hSeed) (n154077 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157640 : subboxTail N d hb 12 ![12,14,16]≤(227651637/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(10901690657/1000000000000:ℝ)) (B:=(227651637/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n154315 N d hb hSeed) (by norm_num)

private theorem n157641 : subboxRatio N d hb 8 ![12,14,14]≤(1018773213367/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(203046923717/200000000000:ℝ)) (P:=(1018773213367/1000000000000:ℝ)) (Y:=(227651637/200000000000:ℝ)) (E:=(10901690657/1000000000000:ℝ)) (C:=(323127160123/1000000000000:ℝ)) (L:=(183901067/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n157193 N d hb hSeed) (n157640 N d hb hSeed) (n154315 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157645 : subboxTail N d hb 8 ![12,14,14]≤(9387433869/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(1018773213367/1000000000000:ℝ)) (E:=(9387433869/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n157641 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n157874 : subboxRatio N d hb 8 ![12,14,16]≤(510895834257/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(203046923717/200000000000:ℝ)) (P:=(510895834257/500000000000:ℝ)) (Y:=(227651637/200000000000:ℝ)) (E:=(10901690657/1000000000000:ℝ)) (C:=(10441116161/100000000000:ℝ)) (L:=(118846859/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n157193 N d hb hSeed) (n157640 N d hb hSeed) (n154315 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157877 : subboxTail N d hb 8 ![12,14,16]≤(1089712811/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(510895834257/500000000000:ℝ)) (E:=(1089712811/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n157874 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n157979 : subboxTail N d hb 12 ![14,14,14]≤(1248927283/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(20244792937/1000000000000:ℝ)) (B:=(1248927283/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n154426 N d hb hSeed) (by norm_num)

private theorem n157980 : subboxRatio N d hb 7 ![14,14,14]≤(1040461647897/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1033655171023/1000000000000:ℝ)) (P:=(1040461647897/1000000000000:ℝ)) (Y:=(1248927283/1000000000000:ℝ)) (E:=(20244792937/1000000000000:ℝ)) (C:=(164081466839/500000000000:ℝ)) (L:=(409851641/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n157633 N d hb hSeed) (n157979 N d hb hSeed) (n154426 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n157988 : subboxTail N d hb 7 ![14,14,14]≤(5059777733/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1040461647897/1000000000000:ℝ)) (E:=(5059777733/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n157980 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n158236 : subboxTail N d hb 12 ![14,14,16]≤(1577154299/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(6774638517/500000000000:ℝ)) (B:=(1577154299/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n154685 N d hb hSeed) (by norm_num)

private theorem n158237 : subboxRatio N d hb 8 ![14,14,16]≤(1003004523/976562500:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018773213367/1000000000000:ℝ)) (P:=(1003004523/976562500:ℝ)) (Y:=(1577154299/1000000000000:ℝ)) (E:=(6774638517/500000000000:ℝ)) (C:=(58200680931/500000000000:ℝ)) (L:=(45895727/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n157641 N d hb hSeed) (n158236 N d hb hSeed) (n154685 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n158240 : subboxTail N d hb 8 ![14,14,16]≤(1354079807/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1003004523/976562500:ℝ)) (E:=(1354079807/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n158237 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n158360 : subboxTail N d hb 14 ![14,16,16]≤(704379667/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(15803262309/1000000000000:ℝ)) (B:=(704379667/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n154814 N d hb hSeed) (by norm_num)

private theorem n158361 : subboxRatio N d hb 8 ![14,16,16]≤(257894122361/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1003004523/976562500:ℝ)) (P:=(257894122361/250000000000:ℝ)) (Y:=(704379667/1000000000000:ℝ)) (E:=(15803262309/1000000000000:ℝ)) (C:=(354557508887/1000000000000:ℝ)) (L:=(2497431/10000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n158237 N d hb hSeed) (n158360 N d hb hSeed) (n154814 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n158366 : subboxTail N d hb 8 ![14,16,16]≤(15792182201/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(257894122361/250000000000:ℝ)) (E:=(15792182201/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n158361 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n158488 : subboxTail N d hb 14 ![16,16,16]≤(57870207/62500000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1847626983/100000000000:ℝ)) (B:=(57870207/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n154945 N d hb hSeed) (by norm_num)

private theorem n158489 : subboxRatio N d hb 8 ![16,16,16]≤(259227664337/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(257894122361/250000000000:ℝ)) (P:=(259227664337/250000000000:ℝ)) (Y:=(57870207/62500000000:ℝ)) (E:=(1847626983/100000000000:ℝ)) (C:=(368683391697/1000000000000:ℝ)) (L:=(341372547/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n158361 N d hb hSeed) (n158488 N d hb hSeed) (n154945 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n158497 : subboxTail N d hb 8 ![16,16,16]≤(18461618829/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(259227664337/250000000000:ℝ)) (E:=(18461618829/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n158489 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n158630 : subboxTail N d hb 8 ![8,8,10]≤(1039003059/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(3414487483/250000000000:ℝ)) (B:=(1039003059/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n155081 N d hb hSeed) (by norm_num)

private theorem n158631 : subboxRatio N d hb 5 ![8,8,10]≤(1027310804513/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(1027310804513/1000000000000:ℝ)) (Y:=(1039003059/1000000000000:ℝ)) (E:=(3414487483/250000000000:ℝ)) (C:=(89768550141/500000000000:ℝ)) (L:=(46634899/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n158630 N d hb hSeed) (n155081 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n158633 : subboxTail N d hb 5 ![8,8,10]≤(1365794953/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1027310804513/1000000000000:ℝ)) (E:=(1365794953/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n158631 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n158773 : subboxTail N d hb 8 ![8,10,10]≤(202190321/125000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2251342039/125000000000:ℝ)) (B:=(202190321/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n155231 N d hb hSeed) (by norm_num)

private theorem n158774 : subboxRatio N d hb 5 ![8,10,10]≤(1036009779983/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027310804513/1000000000000:ℝ)) (P:=(1036009779983/1000000000000:ℝ)) (Y:=(202190321/125000000000:ℝ)) (E:=(2251342039/125000000000:ℝ)) (C:=(200545345687/1000000000000:ℝ)) (L:=(162193311/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n158631 N d hb hSeed) (n158773 N d hb hSeed) (n155231 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n158777 : subboxTail N d hb 5 ![8,10,10]≤(9005365267/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1036009779983/1000000000000:ℝ)) (E:=(9005365267/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n158774 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n159002 : subboxTail N d hb 8 ![10,10,10]≤(2559047807/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(74971987/3125000000:ℝ)) (B:=(2559047807/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n155480 N d hb hSeed) (by norm_num)

private theorem n159003 : subboxRatio N d hb 5 ![10,10,10]≤(1047954374811/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1036009779983/1000000000000:ℝ)) (P:=(1047954374811/1000000000000:ℝ)) (Y:=(2559047807/1000000000000:ℝ)) (E:=(74971987/3125000000:ℝ)) (C:=(44983122171/200000000000:ℝ)) (L:=(2877849/5000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n158774 N d hb hSeed) (n159002 N d hb hSeed) (n155480 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n159007 : subboxTail N d hb 5 ![10,10,10]≤(2998873487/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1047954374811/1000000000000:ℝ)) (E:=(2998873487/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n159003 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n159008 : subboxTail N d hb 6 ![10,10,10]≤(11377785919/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(2998873487/125000000000:ℝ)) (B:=(11377785919/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n159007 N d hb hSeed) (by norm_num)

private theorem n159009 : subboxRatio N d hb 6 ![10,10,10]≤(1022885025851/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11377785919/1000000000000:ℝ)) (P:=(1022885025851/1000000000000:ℝ)) (n159008 N d hb hSeed) (by norm_num)

private theorem n159348 : subboxTail N d hb 10 ![10,10,12]≤(830113987/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(14173680497/1000000000000:ℝ)) (B:=(830113987/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n155846 N d hb hSeed) (by norm_num)

private theorem n159349 : subboxRatio N d hb 6 ![10,10,12]≤(1028341551369/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1022885025851/1000000000000:ℝ)) (P:=(1028341551369/1000000000000:ℝ)) (Y:=(830113987/1000000000000:ℝ)) (E:=(14173680497/1000000000000:ℝ)) (C:=(242006787363/1000000000000:ℝ)) (L:=(200893219/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n159009 N d hb hSeed) (n159348 N d hb hSeed) (n155846 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n159351 : subboxTail N d hb 6 ![10,10,12]≤(7086811237/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1028341551369/1000000000000:ℝ)) (E:=(7086811237/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n159349 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n159711 : subboxTail N d hb 10 ![10,12,12]≤(597623223/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(3527804193/200000000000:ℝ)) (B:=(597623223/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n156233 N d hb hSeed) (by norm_num)

private theorem n159712 : subboxRatio N d hb 6 ![10,12,12]≤(517633407051/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1028341551369/1000000000000:ℝ)) (P:=(517633407051/500000000000:ℝ)) (Y:=(597623223/500000000000:ℝ)) (E:=(2295810157/500000000000:ℝ)) (C:=(260310383757/1000000000000:ℝ)) (L:=(311135061/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n159349 N d hb hSeed) (n159711 N d hb hSeed) (n156239 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n159716 : subboxTail N d hb 6 ![10,12,12]≤(17638893343/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(517633407051/500000000000:ℝ)) (E:=(17638893343/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n159712 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n160202 : subboxTail N d hb 10 ![12,12,12]≤(1737473069/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(11038774287/500000000000:ℝ)) (B:=(1737473069/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n156751 N d hb hSeed) (by norm_num)

private theorem n160203 : subboxRatio N d hb 6 ![12,12,12]≤(261033251301/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(517633407051/500000000000:ℝ)) (P:=(261033251301/250000000000:ℝ)) (Y:=(1737473069/1000000000000:ℝ)) (E:=(11038774287/500000000000:ℝ)) (C:=(56106556117/200000000000:ℝ)) (L:=(487418151/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n159712 N d hb hSeed) (n160202 N d hb hSeed) (n156751 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n160209 : subboxTail N d hb 6 ![12,12,12]≤(22077257933/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(261033251301/250000000000:ℝ)) (E:=(22077257933/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n160203 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n160210 : subboxTail N d hb 7 ![12,12,12]≤(11693270247/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(22077257933/1000000000000:ℝ)) (B:=(11693270247/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n160209 N d hb hSeed) (by norm_num)

private theorem n160211 : subboxRatio N d hb 7 ![12,12,12]≤(127940409133/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(11693270247/1000000000000:ℝ)) (P:=(127940409133/125000000000:ℝ)) (n160210 N d hb hSeed) (by norm_num)

private theorem n160216 : subboxTail N d hb 8 ![12,12,12]≤(6193367377/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(22077257933/1000000000000:ℝ)) (B:=(6193367377/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n160209 N d hb hSeed) (by norm_num)

private theorem n160217 : subboxRatio N d hb 8 ![12,12,12]≤(506212546277/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(6193367377/1000000000000:ℝ)) (P:=(506212546277/500000000000:ℝ)) (n160216 N d hb hSeed) (by norm_num)

private theorem n160632 : subboxTail N d hb 12 ![12,12,14]≤(332437641/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(3808875663/500000000000:ℝ)) (B:=(332437641/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n157195 N d hb hSeed) (by norm_num)

private theorem n160633 : subboxRatio N d hb 7 ![12,12,14]≤(257023096583/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(127940409133/125000000000:ℝ)) (P:=(257023096583/250000000000:ℝ)) (Y:=(332437641/500000000000:ℝ)) (E:=(1223240463/1000000000000:ℝ)) (C:=(295431431021/1000000000000:ℝ)) (L:=(6138283/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n160211 N d hb hSeed) (n160632 N d hb hSeed) (n157202 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n160639 : subboxTail N d hb 12 ![12,12,16]≤(828856217/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(8823741963/1000000000000:ℝ)) (B:=(828856217/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n157533 N d hb hSeed) (by norm_num)

private theorem n160640 : subboxRatio N d hb 8 ![12,12,14]≤(1015234093637/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(506212546277/500000000000:ℝ)) (P:=(1015234093637/1000000000000:ℝ)) (Y:=(828856217/1000000000000:ℝ)) (E:=(8823741963/1000000000000:ℝ)) (C:=(2394435983/7812500000:ℝ)) (L:=(254034323/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n160217 N d hb hSeed) (n160639 N d hb hSeed) (n157533 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n160642 : subboxTail N d hb 8 ![12,12,14]≤(7617488807/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1015234093637/1000000000000:ℝ)) (E:=(7617488807/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n160640 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n160969 : subboxRatio N d hb 8 ![12,12,16]≤(1017645414139/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(506212546277/500000000000:ℝ)) (P:=(1017645414139/1000000000000:ℝ)) (Y:=(828856217/1000000000000:ℝ)) (E:=(8823741963/1000000000000:ℝ)) (C:=(93934775119/1000000000000:ℝ)) (L:=(38929211/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n160217 N d hb hSeed) (n160639 N d hb hSeed) (n157533 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n160972 : subboxTail N d hb 8 ![12,12,16]≤(4411696969/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017645414139/1000000000000:ℝ)) (E:=(4411696969/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n160969 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n161071 : subboxTail N d hb 12 ![12,14,14]≤(909536927/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(9387433869/1000000000000:ℝ)) (B:=(909536927/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n157645 N d hb hSeed) (by norm_num)

private theorem n161072 : subboxRatio N d hb 7 ![12,14,14]≤(1033654014681/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(257023096583/250000000000:ℝ)) (P:=(1033654014681/1000000000000:ℝ)) (Y:=(909536927/1000000000000:ℝ)) (E:=(9387433869/1000000000000:ℝ)) (C:=(311269610847/1000000000000:ℝ)) (L:=(56622241/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n160633 N d hb hSeed) (n161071 N d hb hSeed) (n157645 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161079 : subboxTail N d hb 12 ![12,14,16]≤(142192961/125000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1089712811/100000000000:ℝ)) (B:=(142192961/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n157877 N d hb hSeed) (by norm_num)

private theorem n161080 : subboxRatio N d hb 8 ![12,14,14]≤(1018772024823/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234093637/1000000000000:ℝ)) (P:=(1018772024823/1000000000000:ℝ)) (Y:=(142192961/125000000000:ℝ)) (E:=(1089712811/100000000000:ℝ)) (C:=(323093346159/1000000000000:ℝ)) (L:=(91883199/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n160640 N d hb hSeed) (n161079 N d hb hSeed) (n157877 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161084 : subboxTail N d hb 8 ![12,14,14]≤(9386839439/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(1018772024823/1000000000000:ℝ)) (E:=(9386839439/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n161080 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n161313 : subboxRatio N d hb 8 ![12,14,16]≤(1021790093361/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234093637/1000000000000:ℝ)) (P:=(1021790093361/1000000000000:ℝ)) (Y:=(142192961/125000000000:ℝ)) (E:=(1089712811/100000000000:ℝ)) (C:=(26097327583/250000000000:ℝ)) (L:=(118747401/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n160640 N d hb hSeed) (n161079 N d hb hSeed) (n157877 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161316 : subboxTail N d hb 8 ![12,14,16]≤(2724085063/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1021790093361/1000000000000:ℝ)) (E:=(2724085063/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n161313 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n161418 : subboxTail N d hb 12 ![14,14,14]≤(249665287/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(5059777733/250000000000:ℝ)) (B:=(249665287/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n157988 N d hb hSeed) (by norm_num)

private theorem n161419 : subboxRatio N d hb 7 ![14,14,14]≤(208091960149/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1033654014681/1000000000000:ℝ)) (P:=(208091960149/200000000000:ℝ)) (Y:=(249665287/200000000000:ℝ)) (E:=(5059777733/250000000000:ℝ)) (C:=(164068307861/500000000000:ℝ)) (L:=(409621611/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n161072 N d hb hSeed) (n161418 N d hb hSeed) (n157988 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161427 : subboxTail N d hb 7 ![14,14,14]≤(1011909311/50000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(208091960149/200000000000:ℝ)) (E:=(1011909311/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n161419 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n161443 : subboxTail N d hb 11 ![14,14,14]≤(1089531127/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=11) (Y:=(1011909311/50000000000:ℝ)) (B:=(1089531127/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161427 N d hb hSeed) (by norm_num)

private theorem n161675 : subboxTail N d hb 12 ![14,14,16]≤(787837043/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1354079807/100000000000:ℝ)) (B:=(787837043/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n158240 N d hb hSeed) (by norm_num)

private theorem n161676 : subboxRatio N d hb 8 ![14,14,16]≤(513536622961/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018772024823/1000000000000:ℝ)) (P:=(513536622961/500000000000:ℝ)) (Y:=(787837043/500000000000:ℝ)) (E:=(1354079807/100000000000:ℝ)) (C:=(116364934907/1000000000000:ℝ)) (L:=(45838303/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n161080 N d hb hSeed) (n161675 N d hb hSeed) (n158240 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161679 : subboxTail N d hb 8 ![14,14,16]≤(3384776081/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(513536622961/500000000000:ℝ)) (E:=(3384776081/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n161676 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n161799 : subboxTail N d hb 14 ![14,16,16]≤(351757819/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(15792182201/1000000000000:ℝ)) (B:=(351757819/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n158366 N d hb hSeed) (by norm_num)

private theorem n161800 : subboxRatio N d hb 8 ![14,16,16]≤(41262877853/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(513536622961/500000000000:ℝ)) (P:=(41262877853/40000000000:ℝ)) (Y:=(351757819/500000000000:ℝ)) (E:=(15792182201/1000000000000:ℝ)) (C:=(354495344859/1000000000000:ℝ)) (L:=(124696509/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n161676 N d hb hSeed) (n161799 N d hb hSeed) (n158366 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161805 : subboxTail N d hb 8 ![14,16,16]≤(15789908941/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(41262877853/40000000000:ℝ)) (E:=(15789908941/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n161800 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n161818 : subboxTail N d hb 13 ![14,16,16]≤(1181318191/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=13) (Y:=(15789908941/1000000000000:ℝ)) (B:=(1181318191/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161805 N d hb hSeed) (by norm_num)

private theorem n161927 : subboxTail N d hb 14 ![16,16,16]≤(231159701/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(18461618829/1000000000000:ℝ)) (B:=(231159701/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n158497 N d hb hSeed) (by norm_num)

private theorem n161928 : subboxRatio N d hb 8 ![16,16,16]≤(207380895709/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(41262877853/40000000000:ℝ)) (P:=(207380895709/200000000000:ℝ)) (Y:=(231159701/250000000000:ℝ)) (E:=(18461618829/1000000000000:ℝ)) (C:=(184305140951/500000000000:ℝ)) (L:=(34083137/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n161800 N d hb hSeed) (n161927 N d hb hSeed) (n158497 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n161936 : subboxTail N d hb 8 ![16,16,16]≤(4614631567/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(207380895709/200000000000:ℝ)) (E:=(4614631567/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n161928 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n162069 : subboxTail N d hb 8 ![8,8,10]≤(103900301/100000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(1365794953/100000000000:ℝ)) (B:=(103900301/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n158633 N d hb hSeed) (by norm_num)

private theorem n162070 : subboxRatio N d hb 5 ![8,8,10]≤(513655402231/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(513655402231/500000000000:ℝ)) (Y:=(103900301/100000000000:ℝ)) (E:=(1365794953/100000000000:ℝ)) (C:=(179537098161/1000000000000:ℝ)) (L:=(37307917/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n162069 N d hb hSeed) (n158633 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n162072 : subboxTail N d hb 5 ![8,8,10]≤(2731589901/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(513655402231/500000000000:ℝ)) (E:=(2731589901/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n162070 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n162205 : subboxTail N d hb 8 ![8,10,10]≤(808760869/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(9005365267/500000000000:ℝ)) (B:=(808760869/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n158777 N d hb hSeed) (by norm_num)

private theorem n162206 : subboxRatio N d hb 5 ![8,10,10]≤(1036009779061/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(513655402231/500000000000:ℝ)) (P:=(1036009779061/1000000000000:ℝ)) (Y:=(808760869/500000000000:ℝ)) (E:=(9005365267/500000000000:ℝ)) (C:=(100272659987/500000000000:ℝ)) (L:=(162193207/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n162070 N d hb hSeed) (n162205 N d hb hSeed) (n158777 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n162209 : subboxTail N d hb 5 ![8,10,10]≤(2251341259/125000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1036009779061/1000000000000:ℝ)) (E:=(2251341259/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n162206 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n162210 : subboxTail N d hb 6 ![8,10,10]≤(8065616731/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=6) (Y:=(2251341259/125000000000:ℝ)) (B:=(8065616731/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n162209 N d hb hSeed) (by norm_num)

private theorem n162422 : subboxTail N d hb 8 ![10,10,10]≤(20472317/8000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(2998873487/125000000000:ℝ)) (B:=(20472317/8000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n159007 N d hb hSeed) (by norm_num)

private theorem n162423 : subboxRatio N d hb 5 ![10,10,10]≤(1047954365363/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1036009779061/1000000000000:ℝ)) (P:=(1047954365363/1000000000000:ℝ)) (Y:=(20472317/8000000000:ℝ)) (E:=(2998873487/125000000000:ℝ)) (C:=(56228857773/250000000000:ℝ)) (L:=(230227/400000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n162206 N d hb hSeed) (n162422 N d hb hSeed) (n159007 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n162427 : subboxTail N d hb 5 ![10,10,10]≤(5997745791/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1047954365363/1000000000000:ℝ)) (E:=(5997745791/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n162423 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n162428 : subboxTail N d hb 6 ![10,10,10]≤(5688891613/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(5997745791/250000000000:ℝ)) (B:=(5688891613/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n162427 N d hb hSeed) (by norm_num)

private theorem n162429 : subboxRatio N d hb 6 ![10,10,10]≤(255721255101/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(5688891613/500000000000:ℝ)) (P:=(255721255101/250000000000:ℝ)) (n162428 N d hb hSeed) (by norm_num)

private theorem n162745 : subboxTail N d hb 10 ![10,10,12]≤(830108323/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(7086811237/500000000000:ℝ)) (B:=(830108323/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n159351 N d hb hSeed) (by norm_num)

private theorem n162746 : subboxRatio N d hb 6 ![10,10,12]≤(514170769753/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(255721255101/250000000000:ℝ)) (P:=(514170769753/500000000000:ℝ)) (Y:=(830108323/1000000000000:ℝ)) (E:=(7086811237/500000000000:ℝ)) (C:=(242006457089/1000000000000:ℝ)) (L:=(100445787/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n162429 N d hb hSeed) (n162745 N d hb hSeed) (n159351 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n162748 : subboxTail N d hb 6 ![10,10,12]≤(14173616539/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(514170769753/500000000000:ℝ)) (E:=(14173616539/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n162746 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n163086 : subboxTail N d hb 10 ![10,12,12]≤(1195232033/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(17638893343/1000000000000:ℝ)) (B:=(1195232033/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n159716 N d hb hSeed) (by norm_num)

private theorem n163087 : subboxRatio N d hb 6 ![10,12,12]≤(1035266786547/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(514170769753/500000000000:ℝ)) (P:=(1035266786547/1000000000000:ℝ)) (Y:=(1195232033/1000000000000:ℝ)) (E:=(17638893343/1000000000000:ℝ)) (C:=(260309755891/1000000000000:ℝ)) (L:=(155565279/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n162746 N d hb hSeed) (n163086 N d hb hSeed) (n159716 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n163091 : subboxTail N d hb 6 ![10,12,12]≤(17638879553/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1035266786547/1000000000000:ℝ)) (E:=(17638879553/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n163087 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n163551 : subboxTail N d hb 10 ![12,12,12]≤(1737434947/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(22077257933/1000000000000:ℝ)) (B:=(1737434947/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n160209 N d hb hSeed) (by norm_num)

private theorem n163552 : subboxRatio N d hb 6 ![12,12,12]≤(1044132937567/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1035266786547/1000000000000:ℝ)) (P:=(1044132937567/1000000000000:ℝ)) (Y:=(1737434947/1000000000000:ℝ)) (E:=(22077257933/1000000000000:ℝ)) (C:=(280531549517/1000000000000:ℝ)) (L:=(487405317/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163087 N d hb hSeed) (n163551 N d hb hSeed) (n160209 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n163558 : subboxTail N d hb 6 ![12,12,12]≤(4415444813/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1044132937567/1000000000000:ℝ)) (E:=(4415444813/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n163552 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n163559 : subboxTail N d hb 7 ![12,12,12]≤(11693249319/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(4415444813/200000000000:ℝ)) (B:=(11693249319/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n163558 N d hb hSeed) (by norm_num)

private theorem n163560 : subboxRatio N d hb 7 ![12,12,12]≤(511761615359/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(11693249319/1000000000000:ℝ)) (P:=(511761615359/500000000000:ℝ)) (n163559 N d hb hSeed) (by norm_num)

private theorem n163565 : subboxTail N d hb 8 ![12,12,12]≤(6193354709/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(4415444813/200000000000:ℝ)) (B:=(6193354709/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n163558 N d hb hSeed) (by norm_num)

private theorem n163566 : subboxRatio N d hb 8 ![12,12,12]≤(1012425067061/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(6193354709/1000000000000:ℝ)) (P:=(1012425067061/1000000000000:ℝ)) (n163565 N d hb hSeed) (by norm_num)

private theorem n163964 : subboxTail N d hb 12 ![12,12,14]≤(664840913/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(7617488807/1000000000000:ℝ)) (B:=(664840913/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n160642 N d hb hSeed) (by norm_num)

private theorem n163965 : subboxRatio N d hb 7 ![12,12,14]≤(128511538461/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(511761615359/500000000000:ℝ)) (P:=(128511538461/125000000000:ℝ)) (Y:=(664840913/1000000000000:ℝ)) (E:=(7617488807/1000000000000:ℝ)) (C:=(295428885589/1000000000000:ℝ)) (L:=(19641321/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163560 N d hb hSeed) (n163964 N d hb hSeed) (n160642 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n163971 : subboxTail N d hb 12 ![12,12,16]≤(41440359/50000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(4411696969/500000000000:ℝ)) (B:=(41440359/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n160972 N d hb hSeed) (by norm_num)

private theorem n163972 : subboxRatio N d hb 8 ![12,12,14]≤(126904252947/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012425067061/1000000000000:ℝ)) (P:=(126904252947/125000000000:ℝ)) (Y:=(41440359/50000000000:ℝ)) (E:=(4411696969/500000000000:ℝ)) (C:=(19155298979/62500000000:ℝ)) (L:=(254016789/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163566 N d hb hSeed) (n163971 N d hb hSeed) (n160972 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n163974 : subboxTail N d hb 8 ![12,12,14]≤(761745377/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(126904252947/125000000000:ℝ)) (E:=(761745377/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n163972 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n164291 : subboxRatio N d hb 8 ![12,12,16]≤(1017645319741/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1012425067061/1000000000000:ℝ)) (P:=(1017645319741/1000000000000:ℝ)) (Y:=(41440359/50000000000:ℝ)) (E:=(4411696969/500000000000:ℝ)) (C:=(46966461309/500000000000:ℝ)) (L:=(1946307/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163566 N d hb hSeed) (n163971 N d hb hSeed) (n160972 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n164294 : subboxTail N d hb 8 ![12,12,16]≤(1102918341/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017645319741/1000000000000:ℝ)) (E:=(1102918341/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n164291 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n164389 : subboxTail N d hb 12 ![12,14,14]≤(454725269/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(9386839439/1000000000000:ℝ)) (B:=(454725269/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161084 N d hb hSeed) (by norm_num)

private theorem n164390 : subboxRatio N d hb 7 ![12,14,14]≤(64603365673/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(128511538461/125000000000:ℝ)) (P:=(64603365673/62500000000:ℝ)) (Y:=(454725269/500000000000:ℝ)) (E:=(9386839439/1000000000000:ℝ)) (C:=(311264683189/1000000000000:ℝ)) (L:=(283079833/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163965 N d hb hSeed) (n164389 N d hb hSeed) (n161084 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n164397 : subboxTail N d hb 12 ![12,14,16]≤(45496813/40000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(2724085063/250000000000:ℝ)) (B:=(45496813/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161316 N d hb hSeed) (by norm_num)

private theorem n164398 : subboxRatio N d hb 8 ![12,14,14]≤(1018771843697/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(126904252947/125000000000:ℝ)) (P:=(1018771843697/1000000000000:ℝ)) (Y:=(45496813/40000000000:ℝ)) (E:=(2724085063/250000000000:ℝ)) (C:=(16154375311/50000000000:ℝ)) (L:=(45935787/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163972 N d hb hSeed) (n164397 N d hb hSeed) (n161316 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n164402 : subboxTail N d hb 8 ![12,14,14]≤(2346687213/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(1018771843697/1000000000000:ℝ)) (E:=(2346687213/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n164398 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n164623 : subboxRatio N d hb 8 ![12,14,16]≤(63861865563/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(126904252947/125000000000:ℝ)) (P:=(63861865563/62500000000:ℝ)) (Y:=(45496813/40000000000:ℝ)) (E:=(2724085063/250000000000:ℝ)) (C:=(26096384169/250000000000:ℝ)) (L:=(118730231/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n163972 N d hb hSeed) (n164397 N d hb hSeed) (n161316 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n164626 : subboxTail N d hb 8 ![12,14,16]≤(681013627/62500000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(63861865563/62500000000:ℝ)) (E:=(681013627/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n164623 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n164633 : subboxTail N d hb 11 ![12,14,16]≤(400206557/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=11) (Y:=(681013627/62500000000:ℝ)) (B:=(400206557/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n164626 N d hb hSeed) (by norm_num)

private theorem n164726 : subboxTail N d hb 12 ![14,14,14]≤(624114331/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(1011909311/50000000000:ℝ)) (B:=(624114331/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161427 N d hb hSeed) (by norm_num)

private theorem n164727 : subboxRatio N d hb 7 ![14,14,14]≤(520229764323/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(64603365673/62500000000:ℝ)) (P:=(520229764323/500000000000:ℝ)) (Y:=(624114331/500000000000:ℝ)) (E:=(1089531127/500000000000:ℝ)) (C:=(164066166247/500000000000:ℝ)) (L:=(204792091/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n164390 N d hb hSeed) (n164726 N d hb hSeed) (n161443 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n164735 : subboxTail N d hb 7 ![14,14,14]≤(20238050003/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(520229764323/500000000000:ℝ)) (E:=(20238050003/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n164727 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n164981 : subboxTail N d hb 12 ![14,14,16]≤(196922307/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(3384776081/250000000000:ℝ)) (B:=(196922307/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161679 N d hb hSeed) (by norm_num)

private theorem n164982 : subboxRatio N d hb 8 ![14,14,16]≤(205414529069/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018771843697/1000000000000:ℝ)) (P:=(205414529069/200000000000:ℝ)) (Y:=(196922307/125000000000:ℝ)) (E:=(3384776081/250000000000:ℝ)) (C:=(4654306277/40000000000:ℝ)) (L:=(36661469/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n164398 N d hb hSeed) (n164981 N d hb hSeed) (n161679 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n164985 : subboxTail N d hb 8 ![14,14,16]≤(1353880387/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(205414529069/200000000000:ℝ)) (E:=(1353880387/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n164982 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n165105 : subboxTail N d hb 14 ![14,16,16]≤(351669213/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(15789908941/1000000000000:ℝ)) (B:=(351669213/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161805 N d hb hSeed) (by norm_num)

private theorem n165106 : subboxRatio N d hb 8 ![14,16,16]≤(1031571122211/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(205414529069/200000000000:ℝ)) (P:=(1031571122211/1000000000000:ℝ)) (Y:=(351669213/500000000000:ℝ)) (E:=(1181318191/1000000000000:ℝ)) (C:=(70896517487/200000000000:ℝ)) (L:=(9972849/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n164982 N d hb hSeed) (n165105 N d hb hSeed) (n161818 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n165111 : subboxTail N d hb 8 ![14,16,16]≤(61677721/3906250000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1031571122211/1000000000000:ℝ)) (E:=(61677721/3906250000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n165106 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n165233 : subboxTail N d hb 14 ![16,16,16]≤(184873553/200000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(4614631567/250000000000:ℝ)) (B:=(184873553/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n161936 N d hb hSeed) (by norm_num)

private theorem n165234 : subboxRatio N d hb 8 ![16,16,16]≤(103690332929/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1031571122211/1000000000000:ℝ)) (P:=(103690332929/100000000000:ℝ)) (Y:=(184873553/200000000000:ℝ)) (E:=(4614631567/250000000000:ℝ)) (C:=(73718968829/200000000000:ℝ)) (L:=(42589649/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165106 N d hb hSeed) (n165233 N d hb hSeed) (n161936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n165242 : subboxTail N d hb 8 ![16,16,16]≤(18457951053/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(103690332929/100000000000:ℝ)) (E:=(18457951053/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n165234 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n165375 : subboxTail N d hb 8 ![8,8,10]≤(1039003007/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(2731589901/200000000000:ℝ)) (B:=(1039003007/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n162072 N d hb hSeed) (by norm_num)

private theorem n165376 : subboxRatio N d hb 5 ![8,8,10]≤(1027310804459/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1020881397081/1000000000000:ℝ)) (P:=(1027310804459/1000000000000:ℝ)) (Y:=(1039003007/1000000000000:ℝ)) (E:=(2731589901/200000000000:ℝ)) (C:=(89768549017/500000000000:ℝ)) (L:=(2914681/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n139450 N d hb hSeed) (n165375 N d hb hSeed) (n162072 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n165494 : subboxTail N d hb 8 ![8,10,10]≤(202190209/125000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2251341259/125000000000:ℝ)) (B:=(202190209/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n162209 N d hb hSeed) (by norm_num)

private theorem n165495 : subboxRatio N d hb 5 ![8,10,10]≤(1036009778989/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027310804459/1000000000000:ℝ)) (P:=(1036009778989/1000000000000:ℝ)) (Y:=(202190209/125000000000:ℝ)) (E:=(8065616731/1000000000000:ℝ)) (C:=(100272658989/500000000000:ℝ)) (L:=(162193199/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165376 N d hb hSeed) (n165494 N d hb hSeed) (n162210 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n165498 : subboxTail N d hb 5 ![8,10,10]≤(4502682509/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1036009778989/1000000000000:ℝ)) (E:=(4502682509/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n165495 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n165693 : subboxTail N d hb 8 ![10,10,10]≤(2559038817/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(5997745791/250000000000:ℝ)) (B:=(2559038817/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n162427 N d hb hSeed) (by norm_num)

private theorem n165694 : subboxRatio N d hb 5 ![10,10,10]≤(523977182227/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1036009778989/1000000000000:ℝ)) (P:=(523977182227/500000000000:ℝ)) (Y:=(2559038817/1000000000000:ℝ)) (E:=(5997745791/250000000000:ℝ)) (C:=(224915413323/1000000000000:ℝ)) (L:=(575567273/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165495 N d hb hSeed) (n165693 N d hb hSeed) (n162427 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n165698 : subboxTail N d hb 5 ![10,10,10]≤(5997745677/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(523977182227/500000000000:ℝ)) (E:=(5997745677/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n165694 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n165699 : subboxTail N d hb 6 ![10,10,10]≤(11377782967/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(5997745677/250000000000:ℝ)) (B:=(11377782967/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n165698 N d hb hSeed) (by norm_num)

private theorem n165700 : subboxRatio N d hb 6 ![10,10,10]≤(25572125497/25000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11377782967/1000000000000:ℝ)) (P:=(25572125497/25000000000:ℝ)) (n165699 N d hb hSeed) (by norm_num)

private theorem n165990 : subboxTail N d hb 10 ![10,10,12]≤(25940867/31250000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(14173616539/1000000000000:ℝ)) (B:=(25940867/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n162748 N d hb hSeed) (by norm_num)

private theorem n165991 : subboxRatio N d hb 6 ![10,10,12]≤(257085384583/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(25572125497/25000000000:ℝ)) (P:=(257085384583/250000000000:ℝ)) (Y:=(25940867/31250000000:ℝ)) (E:=(14173616539/1000000000000:ℝ)) (C:=(121003211679/500000000000:ℝ)) (L:=(100445703/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165700 N d hb hSeed) (n165990 N d hb hSeed) (n162748 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n165993 : subboxTail N d hb 6 ![10,10,12]≤(885850997/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(257085384583/250000000000:ℝ)) (E:=(885850997/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n165991 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n166306 : subboxTail N d hb 10 ![10,12,12]≤(47809219/40000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(17638879553/1000000000000:ℝ)) (B:=(47809219/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n163091 N d hb hSeed) (by norm_num)

private theorem n166307 : subboxRatio N d hb 6 ![10,12,12]≤(1035266783699/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(257085384583/250000000000:ℝ)) (P:=(1035266783699/1000000000000:ℝ)) (Y:=(47809219/40000000000:ℝ)) (E:=(17638879553/1000000000000:ℝ)) (C:=(260309687987/1000000000000:ℝ)) (L:=(38891259/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165991 N d hb hSeed) (n166306 N d hb hSeed) (n163091 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n166311 : subboxTail N d hb 6 ![10,12,12]≤(1102429883/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1035266783699/1000000000000:ℝ)) (E:=(1102429883/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n166307 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n166745 : subboxTail N d hb 10 ![12,12,12]≤(347486101/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(4415444813/200000000000:ℝ)) (B:=(347486101/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n163558 N d hb hSeed) (by norm_num)

private theorem n166746 : subboxRatio N d hb 6 ![12,12,12]≤(261033232531/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1035266783699/1000000000000:ℝ)) (P:=(261033232531/250000000000:ℝ)) (Y:=(347486101/200000000000:ℝ)) (E:=(4415444813/200000000000:ℝ)) (C:=(70132851521/250000000000:ℝ)) (L:=(243701911/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n166307 N d hb hSeed) (n166745 N d hb hSeed) (n163558 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n166752 : subboxTail N d hb 6 ![12,12,12]≤(11038610169/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(261033232531/250000000000:ℝ)) (E:=(11038610169/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n166746 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n166753 : subboxTail N d hb 7 ![12,12,12]≤(1461655877/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(11038610169/500000000000:ℝ)) (B:=(1461655877/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n166752 N d hb hSeed) (by norm_num)

private theorem n166754 : subboxRatio N d hb 7 ![12,12,12]≤(511761613029/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(1461655877/125000000000:ℝ)) (P:=(511761613029/500000000000:ℝ)) (n166753 N d hb hSeed) (by norm_num)

private theorem n166759 : subboxTail N d hb 8 ![12,12,12]≤(1238670663/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(11038610169/500000000000:ℝ)) (B:=(1238670663/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n166752 N d hb hSeed) (by norm_num)

private theorem n166760 : subboxRatio N d hb 8 ![12,12,12]≤(15819141629/15625000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1238670663/200000000000:ℝ)) (P:=(15819141629/15625000000:ℝ)) (n166759 N d hb hSeed) (by norm_num)

private theorem n167127 : subboxTail N d hb 12 ![12,12,14]≤(332418163/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(761745377/100000000000:ℝ)) (B:=(332418163/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n163974 N d hb hSeed) (by norm_num)

private theorem n167128 : subboxRatio N d hb 7 ![12,12,14]≤(514046149177/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(511761613029/500000000000:ℝ)) (P:=(514046149177/500000000000:ℝ)) (Y:=(332418163/500000000000:ℝ)) (E:=(761745377/100000000000:ℝ)) (C:=(147714272933/500000000000:ℝ)) (L:=(196411629/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n166754 N d hb hSeed) (n167127 N d hb hSeed) (n163974 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167134 : subboxTail N d hb 12 ![12,12,16]≤(51800033/62500000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1102918341/125000000000:ℝ)) (B:=(51800033/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n164294 N d hb hSeed) (by norm_num)

private theorem n167135 : subboxRatio N d hb 8 ![12,12,14]≤(1015234014837/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(15819141629/15625000000:ℝ)) (P:=(1015234014837/1000000000000:ℝ)) (Y:=(51800033/62500000000:ℝ)) (E:=(1102918341/125000000000:ℝ)) (C:=(30648437367/100000000000:ℝ)) (L:=(25401441/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n166760 N d hb hSeed) (n167134 N d hb hSeed) (n164294 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167137 : subboxTail N d hb 8 ![12,12,14]≤(38087247/5000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1015234014837/1000000000000:ℝ)) (E:=(38087247/5000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n167135 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n167437 : subboxRatio N d hb 8 ![12,12,16]≤(1017645307811/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(15819141629/15625000000:ℝ)) (P:=(1017645307811/1000000000000:ℝ)) (Y:=(51800033/62500000000:ℝ)) (E:=(1102918341/125000000000:ℝ)) (C:=(11741583913/125000000000:ℝ)) (L:=(77851447/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n166760 N d hb hSeed) (n167134 N d hb hSeed) (n164294 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167440 : subboxTail N d hb 8 ![12,12,16]≤(8823340761/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017645307811/1000000000000:ℝ)) (E:=(8823340761/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n167437 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n167444 : subboxTail N d hb 10 ![12,12,16]≤(2704215609/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=10) (Y:=(8823340761/1000000000000:ℝ)) (B:=(2704215609/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n167440 N d hb hSeed) (by norm_num)

private theorem n167528 : subboxTail N d hb 12 ![12,14,14]≤(909437373/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(2346687213/250000000000:ℝ)) (B:=(909437373/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n164402 N d hb hSeed) (by norm_num)

private theorem n167529 : subboxRatio N d hb 7 ![12,14,14]≤(516826914449/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(514046149177/500000000000:ℝ)) (P:=(516826914449/500000000000:ℝ)) (Y:=(909437373/1000000000000:ℝ)) (E:=(2346687213/250000000000:ℝ)) (C:=(311263932201/1000000000000:ℝ)) (L:=(70768763/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n167128 N d hb hSeed) (n167528 N d hb hSeed) (n164402 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167536 : subboxTail N d hb 12 ![12,14,16]≤(284350297/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(681013627/62500000000:ℝ)) (B:=(284350297/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n164626 N d hb hSeed) (by norm_num)

private theorem n167537 : subboxRatio N d hb 8 ![12,14,14]≤(254692954523/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234014837/1000000000000:ℝ)) (P:=(254692954523/250000000000:ℝ)) (Y:=(284350297/250000000000:ℝ)) (E:=(400206557/200000000000:ℝ)) (C:=(323086600467/1000000000000:ℝ)) (L:=(367479083/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n167135 N d hb hSeed) (n167536 N d hb hSeed) (n164633 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167541 : subboxTail N d hb 8 ![12,14,14]≤(9386736047/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(254692954523/250000000000:ℝ)) (E:=(9386736047/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n167537 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n167754 : subboxRatio N d hb 8 ![12,14,16]≤(25544745349/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234014837/1000000000000:ℝ)) (P:=(25544745349/25000000000:ℝ)) (Y:=(284350297/250000000000:ℝ)) (E:=(681013627/62500000000:ℝ)) (C:=(104384951243/1000000000000:ℝ)) (L:=(118727567/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n167135 N d hb hSeed) (n167536 N d hb hSeed) (n164626 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167757 : subboxTail N d hb 8 ![12,14,16]≤(5448100251/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(25544745349/25000000000:ℝ)) (E:=(5448100251/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n167754 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n167852 : subboxTail N d hb 12 ![14,14,14]≤(1248214259/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(20238050003/1000000000000:ℝ)) (B:=(1248214259/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n164735 N d hb hSeed) (by norm_num)

private theorem n167853 : subboxRatio N d hb 7 ![14,14,14]≤(260114872809/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(516826914449/500000000000:ℝ)) (P:=(260114872809/250000000000:ℝ)) (Y:=(1248214259/1000000000000:ℝ)) (E:=(20238050003/1000000000000:ℝ)) (C:=(5127057829/15625000000:ℝ)) (L:=(102394667/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n167529 N d hb hSeed) (n167852 N d hb hSeed) (n164735 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n167861 : subboxTail N d hb 7 ![14,14,14]≤(809521251/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(260114872809/250000000000:ℝ)) (E:=(809521251/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n167853 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n168096 : subboxTail N d hb 12 ![14,14,16]≤(1575326017/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1353880387/100000000000:ℝ)) (B:=(1575326017/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n164985 N d hb hSeed) (by norm_num)

private theorem n168097 : subboxRatio N d hb 8 ![14,14,16]≤(513536273791/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(254692954523/250000000000:ℝ)) (P:=(513536273791/500000000000:ℝ)) (Y:=(1575326017/1000000000000:ℝ)) (E:=(1353880387/100000000000:ℝ)) (C:=(7272272869/62500000000:ℝ)) (L:=(18329921/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n167537 N d hb hSeed) (n168096 N d hb hSeed) (n164985 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n168100 : subboxTail N d hb 8 ![14,14,16]≤(6769377481/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(513536273791/500000000000:ℝ)) (E:=(6769377481/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n168097 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n168218 : subboxTail N d hb 14 ![14,16,16]≤(703306281/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(61677721/3906250000:ℝ)) (B:=(703306281/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n165111 N d hb hSeed) (by norm_num)

private theorem n168219 : subboxRatio N d hb 8 ![14,16,16]≤(1031570985553/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(513536273791/500000000000:ℝ)) (P:=(1031570985553/1000000000000:ℝ)) (Y:=(703306281/1000000000000:ℝ)) (E:=(61677721/3906250000:ℝ)) (C:=(2215501703/6250000000:ℝ)) (L:=(124654101/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n168097 N d hb hSeed) (n168218 N d hb hSeed) (n165111 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n168224 : subboxTail N d hb 8 ![14,16,16]≤(3947357049/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1031570985553/1000000000000:ℝ)) (E:=(3947357049/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n168219 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n168346 : subboxTail N d hb 14 ![16,16,16]≤(231079339/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(18457951053/1000000000000:ℝ)) (B:=(231079339/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n165242 N d hb hSeed) (by norm_num)

private theorem n168347 : subboxRatio N d hb 8 ![16,16,16]≤(129612891829/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1031570985553/1000000000000:ℝ)) (P:=(129612891829/125000000000:ℝ)) (Y:=(231079339/250000000000:ℝ)) (E:=(18457951053/1000000000000:ℝ)) (C:=(184295986283/500000000000:ℝ)) (L:=(340695957/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n168219 N d hb hSeed) (n168346 N d hb hSeed) (n165242 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n168355 : subboxTail N d hb 8 ![16,16,16]≤(147662829/8000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(129612891829/125000000000:ℝ)) (E:=(147662829/8000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n168347 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n168362 : subboxTail N d hb 11 ![16,16,16]≤(826093381/200000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=11) (Y:=(147662829/8000000000:ℝ)) (B:=(826093381/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168355 N d hb hSeed) (by norm_num)

private theorem n168597 : subboxTail N d hb 8 ![8,10,10]≤(1617521667/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(4502682509/250000000000:ℝ)) (B:=(1617521667/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n165498 N d hb hSeed) (by norm_num)

private theorem n168598 : subboxRatio N d hb 5 ![8,10,10]≤(129501222373/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027310804459/1000000000000:ℝ)) (P:=(129501222373/125000000000:ℝ)) (Y:=(1617521667/1000000000000:ℝ)) (E:=(4502682509/250000000000:ℝ)) (C:=(200545317803/1000000000000:ℝ)) (L:=(81096599/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165376 N d hb hSeed) (n168597 N d hb hSeed) (n165498 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n168601 : subboxTail N d hb 5 ![8,10,10]≤(9005365017/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(129501222373/125000000000:ℝ)) (E:=(9005365017/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n168598 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n168779 : subboxTail N d hb 8 ![10,10,10]≤(127951937/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(5997745677/250000000000:ℝ)) (B:=(127951937/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n165698 N d hb hSeed) (by norm_num)

private theorem n168780 : subboxRatio N d hb 5 ![10,10,10]≤(104795436437/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(129501222373/125000000000:ℝ)) (P:=(104795436437/100000000000:ℝ)) (Y:=(127951937/50000000000:ℝ)) (E:=(5997745677/250000000000:ℝ)) (C:=(224915411661/1000000000000:ℝ)) (L:=(575567251/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n168598 N d hb hSeed) (n168779 N d hb hSeed) (n165698 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n168784 : subboxTail N d hb 5 ![10,10,10]≤(11995491333/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(104795436437/100000000000:ℝ)) (E:=(11995491333/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n168780 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n168785 : subboxTail N d hb 6 ![10,10,10]≤(11377782943/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(11995491333/500000000000:ℝ)) (B:=(11377782943/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168784 N d hb hSeed) (by norm_num)

private theorem n168786 : subboxRatio N d hb 6 ![10,10,10]≤(1022885019831/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11377782943/1000000000000:ℝ)) (P:=(1022885019831/1000000000000:ℝ)) (n168785 N d hb hSeed) (by norm_num)

private theorem n169050 : subboxTail N d hb 10 ![10,10,12]≤(415053843/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(885850997/62500000000:ℝ)) (B:=(415053843/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n165993 N d hb hSeed) (by norm_num)

private theorem n169051 : subboxRatio N d hb 6 ![10,10,12]≤(1028341538219/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1022885019831/1000000000000:ℝ)) (P:=(1028341538219/1000000000000:ℝ)) (Y:=(415053843/500000000000:ℝ)) (E:=(885850997/62500000000:ℝ)) (C:=(121003209957/500000000000:ℝ)) (L:=(200891389/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n168786 N d hb hSeed) (n169050 N d hb hSeed) (n165993 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n169053 : subboxTail N d hb 6 ![10,10,12]≤(2834723179/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1028341538219/1000000000000:ℝ)) (E:=(2834723179/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n169051 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n169062 : subboxTail N d hb 9 ![10,10,12]≤(1687411439/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=9) (Y:=(2834723179/200000000000:ℝ)) (B:=(1687411439/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n169053 N d hb hSeed) (by norm_num)

private theorem n169343 : subboxTail N d hb 10 ![10,12,12]≤(597615157/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(1102429883/62500000000:ℝ)) (B:=(597615157/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n166311 N d hb hSeed) (by norm_num)

private theorem n169344 : subboxRatio N d hb 6 ![10,12,12]≤(207053356683/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1028341538219/1000000000000:ℝ)) (P:=(207053356683/200000000000:ℝ)) (Y:=(597615157/500000000000:ℝ)) (E:=(1102429883/62500000000:ℝ)) (C:=(26030968097/100000000000:ℝ)) (L:=(311130021/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n169051 N d hb hSeed) (n169343 N d hb hSeed) (n166311 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n169348 : subboxTail N d hb 6 ![10,12,12]≤(3527775597/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(207053356683/200000000000:ℝ)) (E:=(3527775597/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n169344 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n169752 : subboxTail N d hb 10 ![12,12,12]≤(1696709/976562500:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(11038610169/500000000000:ℝ)) (B:=(1696709/976562500:ℝ)) (by decide) (by norm_num) (by norm_num) (n166752 N d hb hSeed) (by norm_num)

private theorem n169753 : subboxRatio N d hb 6 ![12,12,12]≤(1044132929341/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(207053356683/200000000000:ℝ)) (P:=(1044132929341/1000000000000:ℝ)) (Y:=(1696709/976562500:ℝ)) (E:=(11038610169/500000000000:ℝ)) (C:=(140265695143/500000000000:ℝ)) (L:=(487403657/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n169344 N d hb hSeed) (n169752 N d hb hSeed) (n166752 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n169759 : subboxTail N d hb 6 ![12,12,12]≤(11038609973/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1044132929341/1000000000000:ℝ)) (E:=(11038609973/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n169753 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n169760 : subboxTail N d hb 7 ![12,12,12]≤(5846623387/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(11038609973/500000000000:ℝ)) (B:=(5846623387/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n169759 N d hb hSeed) (by norm_num)

private theorem n169761 : subboxRatio N d hb 7 ![12,12,12]≤(1023523225569/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(5846623387/500000000000:ℝ)) (P:=(1023523225569/1000000000000:ℝ)) (n169760 N d hb hSeed) (by norm_num)

private theorem n169766 : subboxTail N d hb 8 ![12,12,12]≤(6193353169/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(11038609973/500000000000:ℝ)) (B:=(6193353169/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n169759 N d hb hSeed) (by norm_num)

private theorem n169767 : subboxRatio N d hb 8 ![12,12,12]≤(506212531981/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(6193353169/1000000000000:ℝ)) (P:=(506212531981/500000000000:ℝ)) (n169766 N d hb hSeed) (by norm_num)

private theorem n170110 : subboxTail N d hb 12 ![12,12,14]≤(332417877/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(38087247/5000000000:ℝ)) (B:=(332417877/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n167137 N d hb hSeed) (by norm_num)

private theorem n170111 : subboxRatio N d hb 7 ![12,12,14]≤(1028092297299/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1023523225569/1000000000000:ℝ)) (P:=(1028092297299/1000000000000:ℝ)) (Y:=(332417877/500000000000:ℝ)) (E:=(38087247/5000000000:ℝ)) (C:=(295428503519/1000000000000:ℝ)) (L:=(196411431/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n169761 N d hb hSeed) (n170110 N d hb hSeed) (n167137 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170117 : subboxTail N d hb 12 ![12,12,16]≤(828799687/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(8823340761/1000000000000:ℝ)) (B:=(828799687/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n167440 N d hb hSeed) (by norm_num)

private theorem n170118 : subboxRatio N d hb 8 ![12,12,14]≤(507617006901/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(506212531981/500000000000:ℝ)) (P:=(507617006901/500000000000:ℝ)) (Y:=(828799687/1000000000000:ℝ)) (E:=(2704215609/1000000000000:ℝ)) (C:=(76621080457/250000000000:ℝ)) (L:=(25401411/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n169767 N d hb hSeed) (n170117 N d hb hSeed) (n167444 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170120 : subboxTail N d hb 8 ![12,12,14]≤(3808724441/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(507617006901/500000000000:ℝ)) (E:=(3808724441/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n170118 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n170398 : subboxRatio N d hb 8 ![12,12,16]≤(63602831649/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(506212531981/500000000000:ℝ)) (P:=(63602831649/62500000000:ℝ)) (Y:=(828799687/1000000000000:ℝ)) (E:=(8823340761/1000000000000:ℝ)) (C:=(93932639513/1000000000000:ℝ)) (L:=(38925671/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n169767 N d hb hSeed) (n170117 N d hb hSeed) (n167440 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170401 : subboxTail N d hb 8 ![12,12,16]≤(551458753/62500000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(63602831649/62500000000:ℝ)) (E:=(551458753/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n170398 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n170479 : subboxTail N d hb 12 ![12,14,14]≤(113679439/125000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(9386736047/1000000000000:ℝ)) (B:=(113679439/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n167541 N d hb hSeed) (by norm_num)

private theorem n170480 : subboxRatio N d hb 7 ![12,14,14]≤(1033653826117/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1028092297299/1000000000000:ℝ)) (P:=(1033653826117/1000000000000:ℝ)) (Y:=(113679439/125000000000:ℝ)) (E:=(9386736047/1000000000000:ℝ)) (C:=(155631913017/500000000000:ℝ)) (L:=(35384297/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n170111 N d hb hSeed) (n170479 N d hb hSeed) (n167541 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170487 : subboxTail N d hb 12 ![12,14,16]≤(1137398443/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(5448100251/500000000000:ℝ)) (B:=(1137398443/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n167757 N d hb hSeed) (by norm_num)

private theorem n170488 : subboxRatio N d hb 8 ![12,14,14]≤(254692953669/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(507617006901/500000000000:ℝ)) (P:=(254692953669/250000000000:ℝ)) (Y:=(1137398443/1000000000000:ℝ)) (E:=(5448100251/500000000000:ℝ)) (C:=(323086470247/1000000000000:ℝ)) (L:=(11483689/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n170118 N d hb hSeed) (n170487 N d hb hSeed) (n167757 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170492 : subboxTail N d hb 8 ![12,14,14]≤(4693367169/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(254692953669/250000000000:ℝ)) (E:=(4693367169/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n170488 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n170496 : subboxTail N d hb 10 ![12,14,14]≤(2921750711/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=10) (Y:=(4693367169/500000000000:ℝ)) (B:=(2921750711/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n170492 N d hb hSeed) (by norm_num)

private theorem n170692 : subboxRatio N d hb 8 ![12,14,16]≤(510894904613/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(507617006901/500000000000:ℝ)) (P:=(510894904613/500000000000:ℝ)) (Y:=(1137398443/1000000000000:ℝ)) (E:=(5448100251/500000000000:ℝ)) (C:=(104384867257/1000000000000:ℝ)) (L:=(23745437/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n170118 N d hb hSeed) (n170487 N d hb hSeed) (n167757 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170695 : subboxTail N d hb 8 ![12,14,16]≤(5448099067/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(510894904613/500000000000:ℝ)) (E:=(5448099067/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n170692 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n170784 : subboxTail N d hb 12 ![14,14,14]≤(1248212279/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(809521251/40000000000:ℝ)) (B:=(1248212279/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n167861 N d hb hSeed) (by norm_num)

private theorem n170785 : subboxRatio N d hb 7 ![14,14,14]≤(520229743179/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1033653826117/1000000000000:ℝ)) (P:=(520229743179/500000000000:ℝ)) (Y:=(1248212279/1000000000000:ℝ)) (E:=(809521251/40000000000:ℝ)) (C:=(164065807157/500000000000:ℝ)) (L:=(40957791/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n170480 N d hb hSeed) (n170784 N d hb hSeed) (n167861 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n170793 : subboxTail N d hb 7 ![14,14,14]≤(20238028833/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(520229743179/500000000000:ℝ)) (E:=(20238028833/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n170785 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n171022 : subboxTail N d hb 12 ![14,14,16]≤(39382937/25000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(6769377481/500000000000:ℝ)) (B:=(39382937/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168100 N d hb hSeed) (by norm_num)

private theorem n171023 : subboxRatio N d hb 8 ![14,14,16]≤(513536266339/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(254692953669/250000000000:ℝ)) (P:=(513536266339/500000000000:ℝ)) (Y:=(39382937/25000000000:ℝ)) (E:=(6769377481/500000000000:ℝ)) (C:=(4654246227/40000000000:ℝ)) (L:=(36659577/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n170488 N d hb hSeed) (n171022 N d hb hSeed) (n168100 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n171026 : subboxTail N d hb 8 ![14,14,16]≤(6769373753/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(513536266339/500000000000:ℝ)) (E:=(6769373753/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n171023 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n171139 : subboxTail N d hb 14 ![14,16,16]≤(703300951/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3947357049/250000000000:ℝ)) (B:=(703300951/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168224 N d hb hSeed) (by norm_num)

private theorem n171140 : subboxRatio N d hb 8 ![14,16,16]≤(1031570964393/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(513536266339/500000000000:ℝ)) (P:=(1031570964393/1000000000000:ℝ)) (Y:=(703300951/1000000000000:ℝ)) (E:=(3947357049/250000000000:ℝ)) (C:=(177239944361/500000000000:ℝ)) (L:=(124653021/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171023 N d hb hSeed) (n171139 N d hb hSeed) (n168224 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n171145 : subboxTail N d hb 8 ![14,16,16]≤(1973677201/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1031570964393/1000000000000:ℝ)) (E:=(1973677201/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n171140 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n171264 : subboxTail N d hb 14 ![16,16,16]≤(462154409/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(147662829/8000000000:ℝ)) (B:=(462154409/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168355 N d hb hSeed) (by norm_num)

private theorem n171265 : subboxRatio N d hb 8 ![16,16,16]≤(1036903103943/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1031570964393/1000000000000:ℝ)) (P:=(1036903103943/1000000000000:ℝ)) (Y:=(462154409/500000000000:ℝ)) (E:=(826093381/200000000000:ℝ)) (C:=(184295743139/500000000000:ℝ)) (L:=(340692361/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171140 N d hb hSeed) (n171264 N d hb hSeed) (n168362 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n171273 : subboxTail N d hb 8 ![16,16,16]≤(2307229783/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1036903103943/1000000000000:ℝ)) (E:=(2307229783/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n171265 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n171510 : subboxTail N d hb 8 ![8,10,10]≤(808760833/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(9005365017/500000000000:ℝ)) (B:=(808760833/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168601 N d hb hSeed) (by norm_num)

private theorem n171511 : subboxRatio N d hb 5 ![8,10,10]≤(1036009778983/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1027310804459/1000000000000:ℝ)) (P:=(1036009778983/1000000000000:ℝ)) (Y:=(808760833/500000000000:ℝ)) (E:=(9005365017/500000000000:ℝ)) (C:=(40109063547/200000000000:ℝ)) (L:=(81096599/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n165376 N d hb hSeed) (n171510 N d hb hSeed) (n168601 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n171674 : subboxTail N d hb 8 ![10,10,10]≤(639759683/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(11995491333/500000000000:ℝ)) (B:=(639759683/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n168784 N d hb hSeed) (by norm_num)

private theorem n171675 : subboxRatio N d hb 5 ![10,10,10]≤(1047954364361/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1036009778983/1000000000000:ℝ)) (P:=(1047954364361/1000000000000:ℝ)) (Y:=(639759683/250000000000:ℝ)) (E:=(11995491333/500000000000:ℝ)) (C:=(44983082291/200000000000:ℝ)) (L:=(575567249/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171511 N d hb hSeed) (n171674 N d hb hSeed) (n168784 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n171679 : subboxTail N d hb 5 ![10,10,10]≤(11995491331/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1047954364361/1000000000000:ℝ)) (E:=(11995491331/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n171675 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n171680 : subboxTail N d hb 6 ![10,10,10]≤(11377782941/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(11995491331/500000000000:ℝ)) (B:=(11377782941/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n171679 N d hb hSeed) (by norm_num)

private theorem n171681 : subboxRatio N d hb 6 ![10,10,10]≤(1022885019827/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(11377782941/1000000000000:ℝ)) (P:=(1022885019827/1000000000000:ℝ)) (n171680 N d hb hSeed) (by norm_num)

private theorem n171898 : subboxTail N d hb 10 ![10,10,12]≤(830107681/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(2834723179/200000000000:ℝ)) (B:=(830107681/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n169053 N d hb hSeed) (by norm_num)

private theorem n171899 : subboxRatio N d hb 6 ![10,10,12]≤(1028341538209/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1022885019827/1000000000000:ℝ)) (P:=(1028341538209/1000000000000:ℝ)) (Y:=(830107681/1000000000000:ℝ)) (E:=(1687411439/1000000000000:ℝ)) (C:=(242006419937/1000000000000:ℝ)) (L:=(50222847/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171681 N d hb hSeed) (n171898 N d hb hSeed) (n169062 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n172150 : subboxTail N d hb 10 ![10,12,12]≤(597615149/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(3527775597/200000000000:ℝ)) (B:=(597615149/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n169348 N d hb hSeed) (by norm_num)

private theorem n172151 : subboxRatio N d hb 6 ![10,12,12]≤(258816695847/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1028341538209/1000000000000:ℝ)) (P:=(258816695847/250000000000:ℝ)) (Y:=(597615149/500000000000:ℝ)) (E:=(3527775597/200000000000:ℝ)) (C:=(260309680283/1000000000000:ℝ)) (L:=(9722813/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171899 N d hb hSeed) (n172150 N d hb hSeed) (n169348 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n172155 : subboxTail N d hb 6 ![10,12,12]≤(4409719493/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(258816695847/250000000000:ℝ)) (E:=(4409719493/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n172151 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n172515 : subboxTail N d hb 10 ![12,12,12]≤(347485993/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(11038609973/500000000000:ℝ)) (B:=(347485993/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n169759 N d hb hSeed) (by norm_num)

private theorem n172516 : subboxRatio N d hb 6 ![12,12,12]≤(522066464631/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(258816695847/250000000000:ℝ)) (P:=(522066464631/500000000000:ℝ)) (Y:=(347485993/200000000000:ℝ)) (E:=(11038609973/500000000000:ℝ)) (C:=(280531388659/1000000000000:ℝ)) (L:=(12185091/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172151 N d hb hSeed) (n172515 N d hb hSeed) (n169759 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n172522 : subboxTail N d hb 6 ![12,12,12]≤(22077219907/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(522066464631/500000000000:ℝ)) (E:=(22077219907/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n172516 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n172523 : subboxTail N d hb 7 ![12,12,12]≤(46772987/4000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(22077219907/1000000000000:ℝ)) (B:=(46772987/4000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n172522 N d hb hSeed) (by norm_num)

private theorem n172524 : subboxRatio N d hb 7 ![12,12,12]≤(12794040319/12500000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(46772987/4000000000:ℝ)) (P:=(12794040319/12500000000:ℝ)) (n172523 N d hb hSeed) (by norm_num)

private theorem n172529 : subboxTail N d hb 8 ![12,12,12]≤(3096676577/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(22077219907/1000000000000:ℝ)) (B:=(3096676577/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n172522 N d hb hSeed) (by norm_num)

private theorem n172530 : subboxRatio N d hb 8 ![12,12,12]≤(253106265983/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(3096676577/500000000000:ℝ)) (P:=(253106265983/250000000000:ℝ)) (n172529 N d hb hSeed) (by norm_num)

private theorem n172840 : subboxTail N d hb 12 ![12,12,14]≤(332417843/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(3808724441/500000000000:ℝ)) (B:=(332417843/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n170120 N d hb hSeed) (by norm_num)

private theorem n172841 : subboxRatio N d hb 7 ![12,12,14]≤(32127884287/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(12794040319/12500000000:ℝ)) (P:=(32127884287/31250000000:ℝ)) (Y:=(332417843/500000000000:ℝ)) (E:=(3808724441/500000000000:ℝ)) (C:=(36928562307/125000000000:ℝ)) (L:=(12275713/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172524 N d hb hSeed) (n172840 N d hb hSeed) (n170120 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n172847 : subboxTail N d hb 12 ![12,12,16]≤(828799587/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(551458753/62500000000:ℝ)) (B:=(828799587/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n170401 N d hb hSeed) (by norm_num)

private theorem n172848 : subboxRatio N d hb 8 ![12,12,14]≤(203046802737/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(253106265983/250000000000:ℝ)) (P:=(203046802737/200000000000:ℝ)) (Y:=(828799587/1000000000000:ℝ)) (E:=(551458753/62500000000:ℝ)) (C:=(3064843157/10000000000:ℝ)) (L:=(127007037/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172530 N d hb hSeed) (n172847 N d hb hSeed) (n170401 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n172850 : subboxTail N d hb 8 ![12,12,14]≤(952181103/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(203046802737/200000000000:ℝ)) (E:=(952181103/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n172848 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173107 : subboxRatio N d hb 8 ![12,12,16]≤(1017645306221/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(253106265983/250000000000:ℝ)) (P:=(1017645306221/1000000000000:ℝ)) (Y:=(828799587/1000000000000:ℝ)) (E:=(551458753/62500000000:ℝ)) (C:=(9393263577/100000000000:ℝ)) (L:=(77851329/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172530 N d hb hSeed) (n172847 N d hb hSeed) (n170401 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173110 : subboxTail N d hb 8 ![12,12,16]≤(4411669983/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017645306221/1000000000000:ℝ)) (E:=(4411669983/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173107 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173183 : subboxTail N d hb 12 ![12,14,14]≤(7104963/7812500000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(4693367169/500000000000:ℝ)) (B:=(7104963/7812500000:ℝ)) (by decide) (by norm_num) (by norm_num) (n170492 N d hb hSeed) (by norm_num)

private theorem n173184 : subboxRatio N d hb 7 ![12,14,14]≤(41346153031/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=10) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(32127884287/31250000000:ℝ)) (P:=(41346153031/40000000000:ℝ)) (Y:=(7104963/7812500000:ℝ)) (E:=(2921750711/1000000000000:ℝ)) (C:=(155631905997/500000000000:ℝ)) (L:=(283074287/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172841 N d hb hSeed) (n173183 N d hb hSeed) (n170496 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173191 : subboxTail N d hb 12 ![12,14,16]≤(142174759/125000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(5448099067/500000000000:ℝ)) (B:=(142174759/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n170695 N d hb hSeed) (by norm_num)

private theorem n173192 : subboxRatio N d hb 8 ![12,14,14]≤(1018771814241/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(203046802737/200000000000:ℝ)) (P:=(1018771814241/1000000000000:ℝ)) (Y:=(142174759/125000000000:ℝ)) (E:=(5448099067/500000000000:ℝ)) (C:=(161543226331/500000000000:ℝ)) (L:=(91869477/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172848 N d hb hSeed) (n173191 N d hb hSeed) (n170695 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173196 : subboxTail N d hb 8 ![12,14,14]≤(9386734121/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(1018771814241/1000000000000:ℝ)) (E:=(9386734121/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173192 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173383 : subboxRatio N d hb 8 ![12,14,16]≤(1021789808617/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(203046802737/200000000000:ℝ)) (P:=(1021789808617/1000000000000:ℝ)) (Y:=(142174759/125000000000:ℝ)) (E:=(5448099067/500000000000:ℝ)) (C:=(52192427947/500000000000:ℝ)) (L:=(118727133/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n172848 N d hb hSeed) (n173191 N d hb hSeed) (n170695 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173386 : subboxTail N d hb 8 ![12,14,16]≤(1089619783/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1021789808617/1000000000000:ℝ)) (E:=(1089619783/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173383 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173476 : subboxTail N d hb 12 ![14,14,14]≤(1248212021/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(20238028833/1000000000000:ℝ)) (B:=(1248212021/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n170793 N d hb hSeed) (by norm_num)

private theorem n173477 : subboxRatio N d hb 7 ![14,14,14]≤(1040459485747/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(41346153031/40000000000:ℝ)) (P:=(1040459485747/1000000000000:ℝ)) (Y:=(1248212021/1000000000000:ℝ)) (E:=(20238028833/1000000000000:ℝ)) (C:=(164065801511/500000000000:ℝ)) (L:=(409577811/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n173184 N d hb hSeed) (n173476 N d hb hSeed) (n170793 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173485 : subboxTail N d hb 7 ![14,14,14]≤(1264876783/62500000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1040459485747/1000000000000:ℝ)) (E:=(1264876783/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173477 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173699 : subboxTail N d hb 12 ![14,14,16]≤(1575316179/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(6769373753/500000000000:ℝ)) (B:=(1575316179/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n171026 N d hb hSeed) (by norm_num)

private theorem n173700 : subboxRatio N d hb 8 ![14,14,16]≤(1027072530521/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018771814241/1000000000000:ℝ)) (P:=(1027072530521/1000000000000:ℝ)) (Y:=(1575316179/1000000000000:ℝ)) (E:=(6769373753/500000000000:ℝ)) (C:=(5817806183/50000000000:ℝ)) (L:=(45824421/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n173192 N d hb hSeed) (n173699 N d hb hSeed) (n171026 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173703 : subboxTail N d hb 8 ![14,14,16]≤(13538746427/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1027072530521/1000000000000:ℝ)) (E:=(13538746427/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173700 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173710 : subboxTail N d hb 11 ![14,14,16]≤(2697244863/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=11) (Y:=(13538746427/1000000000000:ℝ)) (B:=(2697244863/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173703 N d hb hSeed) (by norm_num)

private theorem n173810 : subboxTail N d hb 14 ![14,16,16]≤(351650063/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1973677201/125000000000:ℝ)) (B:=(351650063/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n171145 N d hb hSeed) (by norm_num)

private theorem n173811 : subboxRatio N d hb 8 ![14,16,16]≤(103157096129/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1027072530521/1000000000000:ℝ)) (P:=(103157096129/100000000000:ℝ)) (Y:=(351650063/500000000000:ℝ)) (E:=(1973677201/125000000000:ℝ)) (C:=(7089596587/20000000000:ℝ)) (L:=(62326427/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n173700 N d hb hSeed) (n173810 N d hb hSeed) (n171145 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173816 : subboxTail N d hb 8 ![14,16,16]≤(3157883211/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(103157096129/100000000000:ℝ)) (E:=(3157883211/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173811 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n173931 : subboxTail N d hb 14 ![16,16,16]≤(924307471/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(2307229783/125000000000:ℝ)) (B:=(924307471/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n171273 N d hb hSeed) (by norm_num)

private theorem n173932 : subboxRatio N d hb 8 ![16,16,16]≤(259225774843/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(103157096129/100000000000:ℝ)) (P:=(259225774843/250000000000:ℝ)) (Y:=(924307471/1000000000000:ℝ)) (E:=(2307229783/125000000000:ℝ)) (C:=(368591409379/1000000000000:ℝ)) (L:=(340691793/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n173811 N d hb hSeed) (n173931 N d hb hSeed) (n171273 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n173940 : subboxTail N d hb 8 ![16,16,16]≤(2307229497/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(259225774843/250000000000:ℝ)) (E:=(2307229497/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n173932 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n174741 : subboxTail N d hb 10 ![10,12,12]≤(1195230297/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(4409719493/250000000000:ℝ)) (B:=(1195230297/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n172155 N d hb hSeed) (by norm_num)

private theorem n174742 : subboxRatio N d hb 6 ![10,12,12]≤(1035266783387/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1028341538209/1000000000000:ℝ)) (P:=(1035266783387/1000000000000:ℝ)) (Y:=(1195230297/1000000000000:ℝ)) (E:=(4409719493/250000000000:ℝ)) (C:=(26030968027/100000000000:ℝ)) (L:=(9722813/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171899 N d hb hSeed) (n174741 N d hb hSeed) (n172155 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n174745 : subboxTail N d hb 6 ![10,12,12]≤(17638877971/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1035266783387/1000000000000:ℝ)) (E:=(17638877971/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n174742 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n175059 : subboxTail N d hb 10 ![12,12,12]≤(43435749/25000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(22077219907/1000000000000:ℝ)) (B:=(43435749/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n172522 N d hb hSeed) (by norm_num)

private theorem n175060 : subboxRatio N d hb 6 ![12,12,12]≤(130516616157/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1035266783387/1000000000000:ℝ)) (P:=(130516616157/125000000000:ℝ)) (Y:=(43435749/25000000000:ℝ)) (E:=(22077219907/1000000000000:ℝ)) (C:=(280531388503/1000000000000:ℝ)) (L:=(487403639/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n174742 N d hb hSeed) (n175059 N d hb hSeed) (n172522 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175066 : subboxTail N d hb 6 ![12,12,12]≤(344956561/15625000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(130516616157/125000000000:ℝ)) (E:=(344956561/15625000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n175060 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n175067 : subboxTail N d hb 7 ![12,12,12]≤(2923311687/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(344956561/15625000000:ℝ)) (B:=(2923311687/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175066 N d hb hSeed) (by norm_num)

private theorem n175068 : subboxRatio N d hb 7 ![12,12,12]≤(255880806379/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(2923311687/250000000000:ℝ)) (P:=(255880806379/250000000000:ℝ)) (n175067 N d hb hSeed) (by norm_num)

private theorem n175073 : subboxTail N d hb 8 ![12,12,12]≤(6193353153/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(344956561/15625000000:ℝ)) (B:=(6193353153/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175066 N d hb hSeed) (by norm_num)

private theorem n175074 : subboxRatio N d hb 8 ![12,12,12]≤(101242506393/100000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(6193353153/1000000000000:ℝ)) (P:=(101242506393/100000000000:ℝ)) (n175073 N d hb hSeed) (by norm_num)

private theorem n175342 : subboxTail N d hb 12 ![12,12,14]≤(664835679/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(952181103/125000000000:ℝ)) (B:=(664835679/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n172850 N d hb hSeed) (by norm_num)

private theorem n175343 : subboxRatio N d hb 7 ![12,12,14]≤(1028092297173/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(255880806379/250000000000:ℝ)) (P:=(1028092297173/1000000000000:ℝ)) (Y:=(664835679/1000000000000:ℝ)) (E:=(952181103/125000000000:ℝ)) (C:=(11817139921/40000000000:ℝ)) (L:=(98205703/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175068 N d hb hSeed) (n175342 N d hb hSeed) (n172850 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175349 : subboxTail N d hb 12 ![12,12,16]≤(33151983/40000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(4411669983/500000000000:ℝ)) (B:=(33151983/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173110 N d hb hSeed) (by norm_num)

private theorem n175350 : subboxRatio N d hb 8 ![12,12,14]≤(507617006837/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(101242506393/100000000000:ℝ)) (P:=(507617006837/500000000000:ℝ)) (Y:=(33151983/40000000000:ℝ)) (E:=(4411669983/500000000000:ℝ)) (C:=(61296862981/200000000000:ℝ)) (L:=(254014069/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175074 N d hb hSeed) (n175349 N d hb hSeed) (n173110 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175352 : subboxTail N d hb 8 ![12,12,14]≤(3808724409/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(507617006837/500000000000:ℝ)) (E:=(3808724409/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n175350 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n175576 : subboxRatio N d hb 8 ![12,12,16]≤(1017645306203/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(101242506393/100000000000:ℝ)) (P:=(1017645306203/1000000000000:ℝ)) (Y:=(33151983/40000000000:ℝ)) (E:=(4411669983/500000000000:ℝ)) (C:=(93932635283/1000000000000:ℝ)) (L:=(1216427/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175074 N d hb hSeed) (n175349 N d hb hSeed) (n173110 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175579 : subboxTail N d hb 8 ![12,12,16]≤(8823339957/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1017645306203/1000000000000:ℝ)) (E:=(8823339957/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n175576 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n175645 : subboxTail N d hb 12 ![12,14,14]≤(28419851/31250000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(9386734121/1000000000000:ℝ)) (B:=(28419851/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173196 N d hb hSeed) (by norm_num)

private theorem n175646 : subboxRatio N d hb 7 ![12,14,14]≤(129206728217/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1028092297173/1000000000000:ℝ)) (P:=(129206728217/125000000000:ℝ)) (Y:=(28419851/31250000000:ℝ)) (E:=(9386734121/1000000000000:ℝ)) (C:=(311263810051/1000000000000:ℝ)) (L:=(11322971/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175343 N d hb hSeed) (n175645 N d hb hSeed) (n173196 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175653 : subboxTail N d hb 12 ![12,14,16]≤(45495921/40000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1089619783/100000000000:ℝ)) (B:=(45495921/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173386 N d hb hSeed) (by norm_num)

private theorem n175654 : subboxRatio N d hb 8 ![12,14,14]≤(101877181419/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(507617006837/500000000000:ℝ)) (P:=(101877181419/100000000000:ℝ)) (Y:=(45495921/40000000000:ℝ)) (E:=(1089619783/100000000000:ℝ)) (C:=(323086450493/1000000000000:ℝ)) (L:=(36747789/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175350 N d hb hSeed) (n175653 N d hb hSeed) (n173386 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175658 : subboxTail N d hb 8 ![12,14,14]≤(1877346819/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(101877181419/100000000000:ℝ)) (E:=(1877346819/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n175654 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n175821 : subboxRatio N d hb 8 ![12,14,16]≤(204357961709/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(507617006837/500000000000:ℝ)) (P:=(204357961709/200000000000:ℝ)) (Y:=(45495921/40000000000:ℝ)) (E:=(1089619783/100000000000:ℝ)) (C:=(26096213623/250000000000:ℝ)) (L:=(118727127/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175350 N d hb hSeed) (n175653 N d hb hSeed) (n173386 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175824 : subboxTail N d hb 8 ![12,14,16]≤(5448098897/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(204357961709/200000000000:ℝ)) (E:=(5448098897/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n175821 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n175898 : subboxTail N d hb 12 ![14,14,14]≤(1248211989/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(1264876783/62500000000:ℝ)) (B:=(1248211989/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173485 N d hb hSeed) (by norm_num)

private theorem n175899 : subboxRatio N d hb 7 ![14,14,14]≤(520229742837/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(129206728217/125000000000:ℝ)) (P:=(520229742837/500000000000:ℝ)) (Y:=(1248211989/1000000000000:ℝ)) (E:=(1264876783/62500000000:ℝ)) (C:=(65626320327/200000000000:ℝ)) (L:=(409577799/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175646 N d hb hSeed) (n175898 N d hb hSeed) (n173485 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n175907 : subboxTail N d hb 7 ![14,14,14]≤(20238028491/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(520229742837/500000000000:ℝ)) (E:=(20238028491/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n175899 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n176105 : subboxTail N d hb 12 ![14,14,16]≤(1575315991/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(13538746427/1000000000000:ℝ)) (B:=(1575315991/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173703 N d hb hSeed) (by norm_num)

private theorem n176106 : subboxRatio N d hb 8 ![14,14,16]≤(41082901209/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(101877181419/100000000000:ℝ)) (P:=(41082901209/40000000000:ℝ)) (Y:=(1575315991/1000000000000:ℝ)) (E:=(2697244863/1000000000000:ℝ)) (C:=(58178059563/500000000000:ℝ)) (L:=(36659531/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175654 N d hb hSeed) (n176105 N d hb hSeed) (n173710 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n176109 : subboxTail N d hb 8 ![14,14,16]≤(13538746279/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(41082901209/40000000000:ℝ)) (E:=(13538746279/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n176106 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n176116 : subboxTail N d hb 11 ![14,14,16]≤(1348622411/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=11) (Y:=(13538746279/1000000000000:ℝ)) (B:=(1348622411/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n176109 N d hb hSeed) (by norm_num)

private theorem n176205 : subboxTail N d hb 14 ![14,16,16]≤(140660001/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3157883211/200000000000:ℝ)) (B:=(140660001/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173816 N d hb hSeed) (by norm_num)

private theorem n176206 : subboxRatio N d hb 8 ![14,16,16]≤(515785480429/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(41082901209/40000000000:ℝ)) (P:=(515785480429/500000000000:ℝ)) (Y:=(140660001/200000000000:ℝ)) (E:=(3157883211/200000000000:ℝ)) (C:=(354479820643/1000000000000:ℝ)) (L:=(249305659/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n176106 N d hb hSeed) (n176205 N d hb hSeed) (n173816 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n176211 : subboxTail N d hb 8 ![14,16,16]≤(15789415839/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(515785480429/500000000000:ℝ)) (E:=(15789415839/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n176206 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n176316 : subboxTail N d hb 14 ![16,16,16]≤(924307271/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(2307229497/125000000000:ℝ)) (B:=(924307271/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n173940 N d hb hSeed) (by norm_num)

private theorem n176317 : subboxRatio N d hb 8 ![16,16,16]≤(518451549363/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(515785480429/500000000000:ℝ)) (P:=(518451549363/500000000000:ℝ)) (Y:=(924307271/1000000000000:ℝ)) (E:=(2307229497/125000000000:ℝ)) (C:=(46073924753/125000000000:ℝ)) (L:=(340691709/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n176206 N d hb hSeed) (n176316 N d hb hSeed) (n173940 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n176325 : subboxTail N d hb 8 ![16,16,16]≤(18457835653/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(518451549363/500000000000:ℝ)) (E:=(18457835653/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n176317 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n177100 : subboxTail N d hb 10 ![10,12,12]≤(149403787/125000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(17638877971/1000000000000:ℝ)) (B:=(149403787/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n174745 N d hb hSeed) (by norm_num)

private theorem n177101 : subboxRatio N d hb 6 ![10,12,12]≤(517633391693/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1028341538209/1000000000000:ℝ)) (P:=(517633391693/500000000000:ℝ)) (Y:=(149403787/125000000000:ℝ)) (E:=(17638877971/1000000000000:ℝ)) (C:=(32538710021/125000000000:ℝ)) (L:=(9722813/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n171899 N d hb hSeed) (n177100 N d hb hSeed) (n174745 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n177389 : subboxTail N d hb 10 ![12,12,12]≤(1737429959/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(344956561/15625000000:ℝ)) (B:=(1737429959/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175066 N d hb hSeed) (by norm_num)

private theorem n177390 : subboxRatio N d hb 6 ![12,12,12]≤(522066464627/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(517633391693/500000000000:ℝ)) (P:=(522066464627/500000000000:ℝ)) (Y:=(1737429959/1000000000000:ℝ)) (E:=(344956561/15625000000:ℝ)) (C:=(280531388441/1000000000000:ℝ)) (L:=(243701819/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177101 N d hb hSeed) (n177389 N d hb hSeed) (n175066 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n177396 : subboxTail N d hb 6 ![12,12,12]≤(22077219903/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(522066464627/500000000000:ℝ)) (E:=(22077219903/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n177390 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n177397 : subboxTail N d hb 7 ![12,12,12]≤(11693246747/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(22077219903/1000000000000:ℝ)) (B:=(11693246747/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n177396 N d hb hSeed) (by norm_num)

private theorem n177398 : subboxRatio N d hb 7 ![12,12,12]≤(511761612757/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(11693246747/1000000000000:ℝ)) (P:=(511761612757/500000000000:ℝ)) (n177397 N d hb hSeed) (by norm_num)

private theorem n177640 : subboxTail N d hb 12 ![12,12,14]≤(332417839/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(3808724409/500000000000:ℝ)) (B:=(332417839/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175352 N d hb hSeed) (by norm_num)

private theorem n177641 : subboxRatio N d hb 7 ![12,12,14]≤(102809229717/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(511761612757/500000000000:ℝ)) (P:=(102809229717/100000000000:ℝ)) (Y:=(332417839/500000000000:ℝ)) (E:=(3808724409/500000000000:ℝ)) (C:=(295428497919/1000000000000:ℝ)) (L:=(39282281/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177398 N d hb hSeed) (n177640 N d hb hSeed) (n175352 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n177646 : subboxTail N d hb 12 ![12,12,16]≤(414399787/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(8823339957/1000000000000:ℝ)) (B:=(414399787/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175579 N d hb hSeed) (by norm_num)

private theorem n177647 : subboxRatio N d hb 8 ![12,12,14]≤(1015234013673/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(101242506393/100000000000:ℝ)) (P:=(1015234013673/1000000000000:ℝ)) (Y:=(414399787/500000000000:ℝ)) (E:=(8823339957/1000000000000:ℝ)) (C:=(76621078719/250000000000:ℝ)) (L:=(254014069/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n175074 N d hb hSeed) (n177646 N d hb hSeed) (n175579 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n177910 : subboxTail N d hb 12 ![12,14,14]≤(909435229/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(1877346819/200000000000:ℝ)) (B:=(909435229/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175658 N d hb hSeed) (by norm_num)

private theorem n177911 : subboxRatio N d hb 7 ![12,14,14]≤(103365382573/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(102809229717/100000000000:ℝ)) (P:=(103365382573/100000000000:ℝ)) (Y:=(909435229/1000000000000:ℝ)) (E:=(1877346819/200000000000:ℝ)) (C:=(19453988123/62500000000:ℝ)) (L:=(141537137/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177641 N d hb hSeed) (n177910 N d hb hSeed) (n175658 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n177918 : subboxTail N d hb 12 ![12,14,16]≤(1137398019/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(5448098897/500000000000:ℝ)) (B:=(1137398019/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175824 N d hb hSeed) (by norm_num)

private theorem n177919 : subboxRatio N d hb 8 ![12,14,14]≤(127346476773/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234013673/1000000000000:ℝ)) (P:=(127346476773/125000000000:ℝ)) (Y:=(1137398019/1000000000000:ℝ)) (E:=(5448098897/500000000000:ℝ)) (C:=(12923458007/40000000000:ℝ)) (L:=(2870921/7812500000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177647 N d hb hSeed) (n177918 N d hb hSeed) (n175824 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178071 : subboxRatio N d hb 8 ![12,14,16]≤(127723726067/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234013673/1000000000000:ℝ)) (P:=(127723726067/125000000000:ℝ)) (Y:=(1137398019/1000000000000:ℝ)) (E:=(5448098897/500000000000:ℝ)) (C:=(104384854287/1000000000000:ℝ)) (L:=(59363563/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177647 N d hb hSeed) (n177918 N d hb hSeed) (n175824 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178074 : subboxTail N d hb 8 ![12,14,16]≤(10896197789/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(127723726067/125000000000:ℝ)) (E:=(10896197789/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n178071 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n178075 : subboxTail N d hb 9 ![12,14,16]≤(6193474449/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=9) (Y:=(10896197789/1000000000000:ℝ)) (B:=(6193474449/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178074 N d hb hSeed) (by norm_num)

private theorem n178142 : subboxTail N d hb 12 ![14,14,14]≤(249642397/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(20238028491/1000000000000:ℝ)) (B:=(249642397/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n175907 N d hb hSeed) (by norm_num)

private theorem n178143 : subboxRatio N d hb 7 ![14,14,14]≤(208091897133/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(103365382573/100000000000:ℝ)) (P:=(208091897133/200000000000:ℝ)) (Y:=(249642397/200000000000:ℝ)) (E:=(20238028491/1000000000000:ℝ)) (C:=(164065800727/500000000000:ℝ)) (L:=(409577797/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177911 N d hb hSeed) (n178142 N d hb hSeed) (n175907 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178151 : subboxTail N d hb 7 ![14,14,14]≤(20238028487/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(208091897133/200000000000:ℝ)) (E:=(20238028487/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n178143 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n178321 : subboxTail N d hb 12 ![14,14,14]≤(78013249/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(20238028487/1000000000000:ℝ)) (B:=(78013249/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178151 N d hb hSeed) (by norm_num)

private theorem n178322 : subboxRatio N d hb 7 ![14,14,16]≤(523360330391/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(103365382573/100000000000:ℝ)) (P:=(523360330391/500000000000:ℝ)) (Y:=(78013249/62500000000:ℝ)) (E:=(20238028487/1000000000000:ℝ)) (C:=(107670347821/1000000000000:ℝ)) (L:=(67197709/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177911 N d hb hSeed) (n178321 N d hb hSeed) (n178151 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178331 : subboxTail N d hb 12 ![14,14,16]≤(315063193/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(13538746279/1000000000000:ℝ)) (B:=(315063193/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n176109 N d hb hSeed) (by norm_num)

private theorem n178332 : subboxRatio N d hb 8 ![14,14,16]≤(513536265093/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(127346476773/125000000000:ℝ)) (P:=(513536265093/500000000000:ℝ)) (Y:=(315063193/200000000000:ℝ)) (E:=(1348622411/500000000000:ℝ)) (C:=(116356118519/1000000000000:ℝ)) (L:=(183297651/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177919 N d hb hSeed) (n178331 N d hb hSeed) (n176116 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178335 : subboxTail N d hb 8 ![14,14,16]≤(13538746259/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(513536265093/500000000000:ℝ)) (E:=(13538746259/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n178332 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n178412 : subboxTail N d hb 14 ![14,14,16]≤(537356227/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(13538746259/1000000000000:ℝ)) (B:=(537356227/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178335 N d hb hSeed) (by norm_num)

private theorem n178413 : subboxRatio N d hb 7 ![14,16,16]≤(263506186739/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(523360330391/500000000000:ℝ)) (P:=(263506186739/250000000000:ℝ)) (Y:=(537356227/1000000000000:ℝ)) (E:=(13538746259/1000000000000:ℝ)) (C:=(341110126433/1000000000000:ℝ)) (L:=(3665953/20000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n178322 N d hb hSeed) (n178412 N d hb hSeed) (n178335 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178423 : subboxTail N d hb 14 ![14,16,16]≤(175824997/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(15789415839/1000000000000:ℝ)) (B:=(175824997/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n176211 N d hb hSeed) (by norm_num)

private theorem n178424 : subboxRatio N d hb 8 ![14,16,16]≤(1031570960801/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(513536265093/500000000000:ℝ)) (P:=(1031570960801/1000000000000:ℝ)) (Y:=(175824997/250000000000:ℝ)) (E:=(15789415839/1000000000000:ℝ)) (C:=(88619954851/250000000000:ℝ)) (L:=(62326413/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n178332 N d hb hSeed) (n178423 N d hb hSeed) (n176211 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178429 : subboxTail N d hb 8 ![14,16,16]≤(1578941581/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1031570960801/1000000000000:ℝ)) (E:=(1578941581/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n178424 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n178436 : subboxTail N d hb 11 ![14,16,16]≤(1666185457/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=11) (Y:=(1578941581/100000000000:ℝ)) (B:=(1666185457/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178429 N d hb hSeed) (by norm_num)

private theorem n178525 : subboxTail N d hb 14 ![16,16,16]≤(924307243/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(18457835653/1000000000000:ℝ)) (B:=(924307243/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n176325 N d hb hSeed) (by norm_num)

private theorem n178526 : subboxRatio N d hb 8 ![16,16,16]≤(12961288733/12500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1031570960801/1000000000000:ℝ)) (P:=(12961288733/12500000000:ℝ)) (Y:=(924307243/1000000000000:ℝ)) (E:=(18457835653/1000000000000:ℝ)) (C:=(92147849113/250000000000:ℝ)) (L:=(340691697/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n178424 N d hb hSeed) (n178525 N d hb hSeed) (n176325 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n178534 : subboxTail N d hb 8 ![16,16,16]≤(1845783561/100000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(12961288733/12500000000:ℝ)) (E:=(1845783561/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n178526 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n178546 : subboxTail N d hb 13 ![16,16,16]≤(38061313/25000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(1845783561/100000000000:ℝ)) (B:=(38061313/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178534 N d hb hSeed) (by norm_num)

private theorem n180079 : subboxTail N d hb 12 ![12,14,16]≤(568699009/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(10896197789/1000000000000:ℝ)) (B:=(568699009/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178074 N d hb hSeed) (by norm_num)

private theorem n180080 : subboxRatio N d hb 8 ![12,14,14]≤(1018771814183/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=9) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1015234013673/1000000000000:ℝ)) (P:=(1018771814183/1000000000000:ℝ)) (Y:=(568699009/500000000000:ℝ)) (E:=(6193474449/1000000000000:ℝ)) (C:=(80771612529/250000000000:ℝ)) (L:=(2870921/7812500000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n177647 N d hb hSeed) (n180079 N d hb hSeed) (n178075 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n180454 : subboxTail N d hb 12 ![14,14,16]≤(1575315961/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(13538746259/1000000000000:ℝ)) (B:=(1575315961/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178335 N d hb hSeed) (by norm_num)

private theorem n180455 : subboxRatio N d hb 8 ![14,14,16]≤(51353626509/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1018771814183/1000000000000:ℝ)) (P:=(51353626509/50000000000:ℝ)) (Y:=(1575315961/1000000000000:ℝ)) (E:=(13538746259/1000000000000:ℝ)) (C:=(4654244731/40000000000:ℝ)) (L:=(3665953/20000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n180080 N d hb hSeed) (n180454 N d hb hSeed) (n178335 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n180537 : subboxTail N d hb 14 ![14,16,16]≤(351649993/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1578941581/100000000000:ℝ)) (B:=(351649993/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178429 N d hb hSeed) (by norm_num)

private theorem n180538 : subboxRatio N d hb 8 ![14,16,16]≤(1031570960791/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(51353626509/50000000000:ℝ)) (P:=(1031570960791/1000000000000:ℝ)) (Y:=(351649993/500000000000:ℝ)) (E:=(1666185457/500000000000:ℝ)) (C:=(354479819387/1000000000000:ℝ)) (L:=(62326413/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n180455 N d hb hSeed) (n180537 N d hb hSeed) (n178436 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n180543 : subboxTail N d hb 8 ![14,16,16]≤(3157883161/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1031570960791/1000000000000:ℝ)) (E:=(3157883161/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n180538 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n180617 : subboxTail N d hb 14 ![14,16,16]≤(140659997/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3157883161/200000000000:ℝ)) (B:=(140659997/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n180543 N d hb hSeed) (by norm_num)

private theorem n180618 : subboxRatio N d hb 7 ![16,16,16]≤(1062565964923/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(263506186739/250000000000:ℝ)) (P:=(1062565964923/1000000000000:ℝ)) (Y:=(140659997/200000000000:ℝ)) (E:=(3157883161/200000000000:ℝ)) (C:=(177239909577/500000000000:ℝ)) (L:=(249305651/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n178413 N d hb hSeed) (n180617 N d hb hSeed) (n180543 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n180625 : subboxTail N d hb 14 ![16,16,16]≤(924307239/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1845783561/100000000000:ℝ)) (B:=(924307239/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n178534 N d hb hSeed) (by norm_num)

private theorem n180626 : subboxTail N d hb 7 ![16,16,16]≤(15642342699/500000000000:ℝ) :=
  tail_R3_cap N d hb ![16,16,16] (t:=7) (P:=(1062565964923/1000000000000:ℝ)) (E:=(15642342699/500000000000:ℝ)) (C:=(924307239/1000000000000:ℝ)) (by norm_num) (by norm_num) (n180618 N d hb hSeed) (n180625 N d hb hSeed) (by norm_num)

private theorem n180630 : subboxRatio N d hb 8 ![16,16,16]≤(8295224789/8000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1031570960791/1000000000000:ℝ)) (P:=(8295224789/8000000000:ℝ)) (Y:=(924307239/1000000000000:ℝ)) (E:=(38061313/25000000000:ℝ)) (C:=(368591396563/1000000000000:ℝ)) (L:=(21293231/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n180538 N d hb hSeed) (n180625 N d hb hSeed) (n178546 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n180638 : subboxTail N d hb 8 ![16,16,16]≤(18457835603/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(8295224789/8000000000:ℝ)) (E:=(18457835603/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n180630 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n184761 : subboxRatio N d hb 8 ![16,16,16]≤(518487670213/500000000000:ℝ) :=
  ratio_final_sharp N d hb ![16,16,16] (m:=7) (n:=8) (P:=(518487670213/500000000000:ℝ)) (Y:=(18457835603/1000000000000:ℝ)) (E:=(15642342699/500000000000:ℝ)) (C:=(3670556057/250000000000:ℝ)) (L:=(271002081/1000000000000:ℝ)) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n180638 N d hb hSeed) (n180626 N d hb hSeed) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wide3_ratio : subboxRatio N d hb 8 ![16,16,16]≤(518487670213/500000000000:ℝ) :=
  n184761 N d hb hSeed

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
